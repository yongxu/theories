import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Observation
import Dao.Core.Meta
import Dao.Analysis.Dynamics.ContractionAndTracking
import Dao.Analysis.Dynamics.DescentAndInvariance
import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Probability.Divergences
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Attention Mixing, Bigram Wall and In-Context Learning

**Main theorem.** `positionBlindAttentionBigramWall`: any position-blind softmax readout maps permutation-equivalent contexts `![a, b, c, b]` and `![c, b, a, b]` (`a ≠ c`) to identical outputs, creating a `FiberSplit` on bigram continuation.

**Main theorem.** `linearAttentionEqOneStepGd`: unnormalized linear attention readout equals the inner product of the query with one gradient-descent step on squared loss from zero initialization.

Mathlib-backed distillation of attention dynamics and in-context learning over
`Dao.Core.Kernel.{Observation,Boundaries}` and `Dao.Analysis.{Geometry,Probability,Dynamics}`:

1. **`fixedKernelPowerTvMixing`** (older name `softmaxDobrushinRankCollapse`):
   Any bounded-logit softmax Markov transition kernel admits a uniform positive entry lower bound
   `ε > 0`, giving Dobrushin contraction coefficient `ρ = 1 - N * ε < 1`. Iterating a fixed
   softmax kernel `K` contracts token-distribution total variation geometrically
   (`tvDist ≤ ρ^n * tvDist₀ → 0`) via `dobrushinContraction` (asymptotic
   TV mixing; finite powers `K^n` may still remain full rank). Separately, if attention writes zero
   on coordinate `0`, a residual stack keeps two inputs at least as far apart, at every depth, as
   they were on that coordinate.
2. **`positionBlindAttentionBigramWall`** (older name `singleLayerBigramWall`):
   Any **position-blind** softmax readout (`singleLayerPosBlindOut`) maps permutation-equivalent
   contexts `![a, b, c, b]` and `![c, b, a, b]` (`a ≠ c`) to identical outputs, inducing
   `FiberSplit` on contextual bigram continuation and refuting every position-blind closed
   certificate and decoder (obstruction due to missing positional information, not layer count
   alone).
3. **`twoLayerInductionCopyHead`** (`@[pillar P3 construction]`):
   Two attention layers whose scores are set by hand, not learned (Layer 1 attends to the previous
   token `i - 1`, Layer 2 matches the query against shifted keys via one-hot `eucDot`). If exactly
   one context position comes right after an occurrence of the last token, and position `0` does not
   hold that token, then as `β → +∞` the output converges to the token at that one position, and
   `CE → 0`.
4. **`linearAttentionEqOneStepGd`** (`@[pillar P4 construction]`):
   Linear unnormalized attention readout `∑ i, y i * eucDot (x i) q` computes the exact inner
   product `eucDot (gdOneStepWeights x y 1) q` of one gradient-descent step on squared loss
   from zero initialization (verified via exact Fréchet derivative `HasFDerivAt`), and scaling by `η`
   gives `η`-step GD equivalence.
5. **`highBetaSoftmaxGradientSuffocation`** (`@[pillar P2 obstruction]`):
   Exact Fréchet derivative `HasFDerivAt` of softmax-weighted expectation together with exponential
   decay of both off-target weights (`p j ≤ exp (-β Δ)`) and directional Jacobian sensitivities
   (`p i * (1 - p i) ≤ (N - 1) * exp (-β Δ) → 0` as `β → +∞`).
6. **`inductionHeadPrefixBlindness` & `linearAttentionIclSignSymmetry`**:
   Causal two-layer induction-head prefix monitors miss late trigger tokens (`验 ⊭`), and
   one-step linear-attention GD dynamics are sign-symmetric under label negation (`独 ⊭`).
7. **`singleWinnerAttentionGradBound` & `singleWinnerDiscreteGDWakeupWall`**:
   If one slot leads all others by a margin `Δ`, and values, keys and the downstream gradient are
   bounded, the key and query gradients are at most a constant times `β * exp (-β Δ)`. If the gap
   shrinks at each step by at most `η * β * C * exp (-β Δ)`, closing it takes at least
   `(exp (β Δ₀) - 1) / (η β² C)` steps. That gradient descent meets this rate is a premise.
-/

namespace Dao.Learning.Neural.AttentionAndICL

open scoped BigOperators Topology
open Classical
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Dynamics.DescentAndInvariance
open Dao.Analysis.Dynamics.ContractionAndTracking

/-! ## 1. Softmax Distribution, Concentration & Total-Variation Mixing -/

/-- Continuous softmax weight `exp (z t) / ∑ s, exp (z s)` on `Fin T`. -/
noncomputable def softmaxWeight {T : ℕ} (z : Fin T → ℝ) (t : Fin T) : ℝ :=
  Real.exp (z t) / ∑ s : Fin T, Real.exp (z s)

theorem softmaxDenomPos {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) :
    0 < ∑ s : Fin T, Real.exp (z s) :=
  Finset.sum_pos (fun s _ => Real.exp_pos (z s)) ⟨⟨0, hT⟩, Finset.mem_univ _⟩

theorem softmaxWeightPos {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) (t : Fin T) :
    0 < softmaxWeight z t :=
  div_pos (Real.exp_pos (z t)) (softmaxDenomPos hT z)

theorem softmaxWeightSumOne {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) :
    ∑ t : Fin T, softmaxWeight z t = 1 := by
  unfold softmaxWeight
  rw [← Finset.sum_div]
  exact div_self (softmaxDenomPos hT z).ne'

theorem softmaxWeightLeOne {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) (t : Fin T) :
    softmaxWeight z t ≤ 1 := by
  calc softmaxWeight z t
      ≤ ∑ s : Fin T, softmaxWeight z s :=
        Finset.single_le_sum (fun s _ => (softmaxWeightPos hT z s).le) (Finset.mem_univ t)
    _ = 1 := softmaxWeightSumOne hT z

/-- Softmax packaged as a `FinDist (Fin N)` for `1 ≤ N`. -/
noncomputable def softmaxFinDist {N : ℕ} (hN : 1 ≤ N) (z : Fin N → ℝ) : FinDist (Fin N) where
  w := softmaxWeight z
  nonneg t := (softmaxWeightPos hN z t).le
  sumEqOne := softmaxWeightSumOne hN z

/-- Softmax Markov attention kernel induced by row logits `logits : Fin N → Fin N → ℝ`. -/
noncomputable def softmaxAttentionKernel {N : ℕ} (hN : 1 ≤ N)
    (logits : Fin N → Fin N → ℝ) : FinKernel (Fin N) (Fin N) :=
  fun i => softmaxFinDist hN (logits i)

/-- Residual skip step: sends a token vector `x` to `x + γ • attn x` on `Fin d → ℝ`. If `attn`
writes zero on a coordinate, the step leaves that coordinate as it is. That condition is not part
of the definition. -/
noncomputable def residualTokenStep {d : ℕ} (γ : ℝ) (attn : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) : Fin d → ℝ :=
  x + γ • attn x

/-- Multi-step residual token trajectory `x_{n+1} = x_n + γ • attn n x_n`. -/
noncomputable def residualTokenTraj {d : ℕ} (γ : ℝ)
    (attn : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) : ℕ → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, u => u
  | n + 1, u => residualTokenStep γ (attn n) (residualTokenTraj γ attn n u)

/-- Auxiliary TV identity `tvDist μ ν = 1 - ∑ a, min (μ.w a) (ν.w a)`. -/
theorem tvDistEqOneSubSumMin {α : Type*} [Fintype α] (μ ν : FinDist α) :
    tvDist μ ν = 1 - ∑ a : α, min (μ.w a) (ν.w a) := by
  have hAbs : ∀ a : α, |μ.w a - ν.w a| = μ.w a + ν.w a - 2 * min (μ.w a) (ν.w a) := by
    intro a
    rcases le_total (μ.w a) (ν.w a) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
      ring
  unfold tvDist
  simp_rw [hAbs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    μ.sumEqOne, ν.sumEqOne]
  ring

/-- Uniform entry lower bound for softmax weights under bounded logits `|z i| ≤ B`. -/
theorem softmaxWeightLowerBound {N : ℕ} (hN : 1 ≤ N) {B : ℝ} (z : Fin N → ℝ)
    (hz : ∀ i : Fin N, -B ≤ z i ∧ z i ≤ B) (t : Fin N) :
    Real.exp (-2 * B) / (N : ℝ) ≤ softmaxWeight z t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNum : Real.exp (-B) ≤ Real.exp (z t) := Real.exp_le_exp.mpr (hz t).1
  have hDen : ∑ s : Fin N, Real.exp (z s) ≤ (N : ℝ) * Real.exp B := by
    calc ∑ s : Fin N, Real.exp (z s)
        ≤ ∑ _s : Fin N, Real.exp B :=
          Finset.sum_le_sum fun s _ => Real.exp_le_exp.mpr (hz s).2
      _ = (N : ℝ) * Real.exp B := by simp
  have hDenPos : 0 < ∑ s : Fin N, Real.exp (z s) := softmaxDenomPos hN z
  have hExpBPos : 0 < Real.exp B := Real.exp_pos B
  have hDiv : Real.exp (-B) / ((N : ℝ) * Real.exp B) ≤ softmaxWeight z t := by
    unfold softmaxWeight
    exact div_le_div₀ (Real.exp_pos (z t)).le hNum hDenPos hDen
  have hExpEq : Real.exp (-B) / ((N : ℝ) * Real.exp B) = Real.exp (-2 * B) / (N : ℝ) := by
    have h1 : Real.exp (-2 * B) = Real.exp (-B) * Real.exp (-B) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h1, Real.exp_neg]
    field_simp [hNpos.ne', hExpBPos.ne']
  linarith

/-- **Softmax Dobrushin TV Mixing (`fixedKernelPowerTvMixing`, P2 obstruction):**
refines `Dao.Analysis.Dynamics.ContractionAndTracking.dobrushinContraction`:
For any bounded-logit softmax attention matrix `K := softmaxAttentionKernel hN logits` on `Fin N`
(`1 ≤ N`, `∀ i j, -B ≤ logits i j ≤ B`), setting `ε := Real.exp (-2 * B) / N` and
`ρ := 1 - (N : ℝ) * ε`:
1. `0 < ε`, `0 ≤ ρ`, `ρ < 1`, and `∀ a a', tvDist (K a) (K a') ≤ ρ`.
2. Iterating the fixed kernel `K` contracts total-variation distance geometrically via
   `Dao.Analysis.Dynamics.ContractionAndTracking.dobrushinContraction`:
   `tvDist (iterKernel K n μ₀) (iterKernel K n ν₀) ≤ ρ ^ n * tvDist μ₀ ν₀` and
   `Filter.Tendsto (fun n => tvDist (iterKernel K n μ₀) (iterKernel K n ν₀)) Filter.atTop (𝓝 0)`.
   *Scope note:* this proves geometric total-variation mixing / asymptotic rank-1 collapse as
   `n → ∞`, NOT finite-step rank deficiency (e.g., a positive matrix with diagonal `3/4` and
   off-diagonal `1/4` satisfies the bound while every finite power `K^n` remains full rank).
3. Separately, if attention writes zero on coordinate `0` (`_hOrth`), then at every depth `n` the
   distance between two residual trajectories is at least their initial gap on that coordinate. -/
@[pillar P2 obstruction, refines Dao.Analysis.Dynamics.ContractionAndTracking.dobrushinContraction]
theorem fixedKernelPowerTvMixing {N : ℕ} (hN : 1 ≤ N) {B : ℝ}
    (logits : Fin N → Fin N → ℝ) (hB : ∀ i j : Fin N, -B ≤ logits i j ∧ logits i j ≤ B) :
    let K : FinKernel (Fin N) (Fin N) := softmaxAttentionKernel hN logits
    let ε : ℝ := Real.exp (-2 * B) / (N : ℝ)
    let ρ : ℝ := 1 - (N : ℝ) * ε
    0 < ε ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    (∀ a a' : Fin N, tvDist (K a) (K a') ≤ ρ) ∧
    (∀ (n : ℕ) (μ₀ ν₀ : FinDist (Fin N)),
      tvDist (iterKernel K n μ₀) (iterKernel K n ν₀) ≤ ρ ^ n * tvDist μ₀ ν₀) ∧
    (∀ (μ₀ ν₀ : FinDist (Fin N)),
      Filter.Tendsto (fun n : ℕ => tvDist (iterKernel K n μ₀) (iterKernel K n ν₀))
        Filter.atTop (𝓝 0)) ∧
    (∀ {d : ℕ} (γ : ℝ) (attn : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (hd : 0 < d)
      (_hOrth : ∀ t x, attn t x ⟨0, hd⟩ = 0) (x y : Fin d → ℝ),
      ∀ n : ℕ, |x ⟨0, hd⟩ - y ⟨0, hd⟩| ≤
        eucNorm (residualTokenTraj γ attn n x - residualTokenTraj γ attn n y)) := by
  intro K ε ρ
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hEpsPos : 0 < ε := div_pos (Real.exp_pos (-2 * B)) hNpos
  have hNEpsPos : 0 < (N : ℝ) * ε := mul_pos hNpos hEpsPos
  have hLower : ∀ a b : Fin N, ε ≤ (K a).w b := fun a b =>
    softmaxWeightLowerBound hN (logits a) (hB a) b
  have hNEpsLe1 : (N : ℝ) * ε ≤ 1 := by
    have hSum : (N : ℝ) * ε ≤ ∑ b : Fin N, (K ⟨0, hN⟩).w b := by
      calc (N : ℝ) * ε
          = ∑ _b : Fin N, ε := by simp
        _ ≤ ∑ b : Fin N, (K ⟨0, hN⟩).w b := Finset.sum_le_sum fun b _ => hLower ⟨0, hN⟩ b
    rwa [(K ⟨0, hN⟩).sumEqOne] at hSum
  have hRho0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hRho1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hDob : ∀ a a' : Fin N, tvDist (K a) (K a') ≤ ρ := by
    intro a a'
    rw [tvDistEqOneSubSumMin]
    have hMinSum : (N : ℝ) * ε ≤ ∑ b : Fin N, min ((K a).w b) ((K a').w b) := by
      calc (N : ℝ) * ε
          = ∑ _b : Fin N, ε := by simp
        _ ≤ ∑ b : Fin N, min ((K a).w b) ((K a').w b) :=
          Finset.sum_le_sum fun b _ => le_min (hLower a b) (hLower a' b)
    dsimp only [ρ]
    linarith
  have hGeom : ∀ (n : ℕ) (μ₀ ν₀ : FinDist (Fin N)),
      tvDist (iterKernel K n μ₀) (iterKernel K n ν₀) ≤ ρ ^ n * tvDist μ₀ ν₀ :=
    dobrushinContraction.{0, 0, 0, 0}.2.1 K hRho0 hDob
  have hTend : ∀ (μ₀ ν₀ : FinDist (Fin N)),
      Filter.Tendsto (fun n : ℕ => tvDist (iterKernel K n μ₀) (iterKernel K n ν₀))
        Filter.atTop (𝓝 0) := by
    intro μ₀ ν₀
    have hPow : Filter.Tendsto (fun n : ℕ => ρ ^ n * tvDist μ₀ ν₀) Filter.atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hRho0 hRho1).mul_const (tvDist μ₀ ν₀)
      simpa using h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hPow
      (Filter.Eventually.of_forall fun n => tvDistNonneg _ _)
      (Filter.Eventually.of_forall fun n => hGeom n μ₀ ν₀)
  refine ⟨hEpsPos, hRho0, hRho1, hDob, hGeom, hTend, ?_⟩
  intro d γ attn hd hOrth x y n
  have hCoord : ∀ (m : ℕ) (u : Fin d → ℝ),
      (residualTokenTraj γ attn m u) ⟨0, hd⟩ = u ⟨0, hd⟩ := by
    intro m u
    induction m with
    | zero => rfl
    | succ k ih =>
      show (residualTokenStep γ (attn k) (residualTokenTraj γ attn k u)) ⟨0, hd⟩ = u ⟨0, hd⟩
      unfold residualTokenStep
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hz0 : attn k (residualTokenTraj γ attn k u) ⟨0, hd⟩ = 0 :=
        hOrth k (residualTokenTraj γ attn k u)
      rw [hz0, mul_zero, add_zero, ih]
  have hDiff0 : |(residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) ⟨0, hd⟩| =
      |x ⟨0, hd⟩ - y ⟨0, hd⟩| := by
    simp [Pi.sub_apply, hCoord n x, hCoord n y]
  have hSq : ((residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) ⟨0, hd⟩) ^ 2 ≤
      eucSqNorm (residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) := by
    unfold eucSqNorm eucDot
    have hSingle :
        (residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) ⟨0, hd⟩ *
          (residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) ⟨0, hd⟩ ≤
        ∑ i : Fin d,
          (residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) i *
            (residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) i :=
      Finset.single_le_sum (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ (⟨0, hd⟩ : Fin d))
    linarith [sq ((residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) ⟨0, hd⟩)]
  calc |x ⟨0, hd⟩ - y ⟨0, hd⟩|
      = |(residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) ⟨0, hd⟩| := hDiff0.symm
    _ = Real.sqrt (((residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) ⟨0, hd⟩) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (eucSqNorm (residualTokenTraj γ attn n x - residualTokenTraj γ attn n y)) :=
        Real.sqrt_le_sqrt hSq
    _ = eucNorm (residualTokenTraj γ attn n x - residualTokenTraj γ attn n y) := rfl

/-! ## 2. Softmax Concentration, Gradient Suffocation & Two-Layer Induction Head -/

/-- **Softmax Concentration Under Diverging Gap (`softmaxConcentratesOfGap`):**
If `logits β i₀ - logits β i → +∞` for every `i ≠ i₀`, then `softmaxWeight (logits β) i₀ → 1`
and `softmaxWeight (logits β) i → 0` for all `i ≠ i₀`. -/
theorem softmaxConcentratesOfGap {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n)
    (logits : ℝ → Fin n → ℝ)
    (hGap : ∀ i : Fin n, i ≠ i₀ →
      Filter.Tendsto (fun β => logits β i₀ - logits β i) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun β => softmaxWeight (logits β) i₀) Filter.atTop (𝓝 1) ∧
    (∀ i : Fin n, i ≠ i₀ →
      Filter.Tendsto (fun β => softmaxWeight (logits β) i) Filter.atTop (𝓝 0)) := by
  let invP : ℝ → ℝ := fun β =>
    1 + ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(logits β i₀ - logits β i))
  have hInvEq : ∀ β : ℝ, softmaxWeight (logits β) i₀ = (invP β)⁻¹ := by
    intro β
    unfold softmaxWeight
    have hExpPos : 0 < Real.exp (logits β i₀) := Real.exp_pos _
    have hSplit :
        (∑ i : Fin n, Real.exp (logits β i)) / Real.exp (logits β i₀) = invP β := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_div, div_self hExpPos.ne',
        Finset.sum_div]
      dsimp only [invP]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← hSplit, inv_div]
  have hSumZero : Filter.Tendsto
      (fun β => ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(logits β i₀ - logits β i)))
      Filter.atTop (𝓝 0) := by
    have hZeroEq : (0 : ℝ) = ∑ _ ∈ Finset.univ.erase i₀, (0 : ℝ) := by simp
    rw [hZeroEq]
    refine tendsto_finsetSum (Finset.univ.erase i₀) fun i hi => ?_
    have hNe : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr (hGap i hNe))
  have hInvTend : Filter.Tendsto invP Filter.atTop (𝓝 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add hSumZero using 1
    rw [add_zero]
  have hMain : Filter.Tendsto (fun β => softmaxWeight (logits β) i₀) Filter.atTop (𝓝 1) := by
    have hFunEq : (fun β => softmaxWeight (logits β) i₀) = fun β => (invP β)⁻¹ := funext hInvEq
    rw [hFunEq]
    simpa using hInvTend.inv₀ one_ne_zero
  refine ⟨hMain, fun i hi => ?_⟩
  have hUpperTend : Filter.Tendsto (fun β => 1 - softmaxWeight (logits β) i₀) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hMain
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend
    (Filter.Eventually.of_forall fun β => (softmaxWeightPos hn (logits β) i).le)
    (Filter.Eventually.of_forall fun β => ?_)
  have hEraseLe : softmaxWeight (logits β) i ≤
      ∑ s ∈ Finset.univ.erase i₀, softmaxWeight (logits β) s :=
    Finset.single_le_sum (fun s _ => (softmaxWeightPos hn (logits β) s).le)
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hSum1 := softmaxWeightSumOne hn (logits β)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hSum1
  linarith

/-- Softmax-weighted expectation `∑ t, softmaxWeight z t * v t`. -/
noncomputable def softmaxWeighted {T : ℕ} (z v : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, softmaxWeight z t * v t

/-- Exact Fréchet derivative of `z ↦ softmaxWeighted z v` at `z`:
`eucDotCLM (fun t => p_t * (v_t - softmaxWeighted z v))`. -/
theorem softmaxWeightedHasFDerivAt {T : ℕ} (hT : 1 ≤ T) (z v : Fin T → ℝ) :
    HasFDerivAt (fun u => softmaxWeighted u v)
      (eucDotCLM (fun t => softmaxWeight z t * (v t - softmaxWeighted z v))) z := by
  let Z : (Fin T → ℝ) → ℝ := fun u => ∑ s : Fin T, Real.exp (u s)
  let N : (Fin T → ℝ) → ℝ := fun u => ∑ s : Fin T, Real.exp (u s) * v s
  have hProj : ∀ s : Fin T,
      HasFDerivAt (fun u : Fin T → ℝ => u s)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) s) z :=
    fun s => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) s).hasFDerivAt
  have hZ : HasFDerivAt Z
      (∑ s ∈ (Finset.univ : Finset (Fin T)),
        Real.exp (z s) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) s) z :=
    HasFDerivAt.fun_sum fun s _ => (hProj s).exp
  have hN : HasFDerivAt N
      (∑ s ∈ (Finset.univ : Finset (Fin T)),
        (Real.exp (z s) * v s) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) s) z := by
    refine HasFDerivAt.fun_sum fun s _ => ?_
    convert ((hProj s).exp.mul_const (v s)) using 1
    ext h
    simp [smul_eq_mul]
    ring
  have hZpos : 0 < Z z := softmaxDenomPos hT z
  have hFunEq : (fun u => softmaxWeighted u v) = fun u => N u * (Z u)⁻¹ := by
    funext u
    unfold softmaxWeighted softmaxWeight
    dsimp only [N, Z]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, div_eq_mul_inv]
  rw [hFunEq]
  have hZInv := ((hasDerivAt_inv hZpos.ne').hasFDerivAt).comp z hZ
  convert hN.mul hZInv using 1
  ext h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, eucDotCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk]
  unfold eucDot softmaxWeighted softmaxWeight
  have hOutEq :
      (∑ t : Fin T, (Real.exp (z t) / ∑ s : Fin T, Real.exp (z s)) * v t) = N z / Z z := by
    dsimp only [N, Z]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have hZEq : (∑ s : Fin T, Real.exp (z s)) = Z z := rfl
  have hRHS :
      (∑ t : Fin T, (Real.exp (z t) / Z z) * (v t - N z / Z z) * h t) =
        (∑ t : Fin T, Real.exp (z t) * v t * h t) / Z z -
          (N z / Z z ^ 2) * ∑ t : Fin T, Real.exp (z t) * h t := by
    have hTerm : ∀ t : Fin T,
        (Real.exp (z t) / Z z) * (v t - N z / Z z) * h t =
          (Real.exp (z t) * v t * h t) / Z z - (N z / Z z ^ 2) * (Real.exp (z t) * h t) := by
      intro t
      field_simp [hZpos.ne']
    simp_rw [hTerm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [hOutEq]
  simp_rw [hZEq]
  rw [hRHS]
  simp_rw [← mul_assoc]
  field_simp [hZpos.ne']
  ring

/-- **High-Beta Softmax Gradient Suffocation (`highBetaSoftmaxGradientSuffocation`, P2 obstruction):**
For inverse-temperature-scaled softmax `p β := softmaxWeight (fun i => β * scores i)` with
unique maximum slot `i₀` separated by logit gap `Δ > 0` (`∀ j ≠ i₀, Δ ≤ scores i₀ - scores j`):
1. Every off-target attention weight decays exponentially: `∀ j ≠ i₀, β ≥ 0 → p β j ≤ exp (-β * Δ)`.
2. Every slot's exact directional derivative sensitivity (from `softmaxWeightedHasFDerivAt` on
   indicator `v_i`) satisfies `p β j * (1 - p β j) ≤ exp (-β * Δ)` for `j ≠ i₀`, and
   `p β i₀ * (1 - p β i₀) ≤ ((n : ℝ) - 1) * exp (-β * Δ)`.
3. Consequently `p β i * (1 - p β i) → 0` for EVERY `i : Fin n` as `β → +∞`. -/
@[pillar P2 obstruction]
theorem highBetaSoftmaxGradientSuffocation {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n)
    (scores : Fin n → ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hGap : ∀ j : Fin n, j ≠ i₀ → Δ ≤ scores i₀ - scores j) :
    let p : ℝ → Fin n → ℝ := fun β => softmaxWeight (fun i => β * scores i)
    (∀ β : ℝ, 0 ≤ β → ∀ j : Fin n, j ≠ i₀ → p β j ≤ Real.exp (-β * Δ)) ∧
    (∀ β : ℝ, 0 ≤ β → 1 - p β i₀ ≤ ((n : ℝ) - 1) * Real.exp (-β * Δ)) ∧
    (∀ β : ℝ, 0 ≤ β → ∀ j : Fin n, j ≠ i₀ →
      p β j * (1 - p β j) ≤ Real.exp (-β * Δ)) ∧
    (∀ β : ℝ, 0 ≤ β →
      p β i₀ * (1 - p β i₀) ≤ ((n : ℝ) - 1) * Real.exp (-β * Δ)) ∧
    (∀ i : Fin n, HasFDerivAt (fun u => softmaxWeighted u (fun k => if k = i then (1 : ℝ) else 0))
      (eucDotCLM (fun t => softmaxWeight (fun k => scores k) t *
        ((if t = i then (1 : ℝ) else 0) - softmaxWeight (fun k => scores k) i))) scores) ∧
    (∀ i : Fin n, Filter.Tendsto (fun β => p β i * (1 - p β i)) Filter.atTop (𝓝 0)) := by
  intro p
  have hOff : ∀ β : ℝ, 0 ≤ β → ∀ j : Fin n, j ≠ i₀ → p β j ≤ Real.exp (-β * Δ) := by
    intro β hβ j hj
    dsimp only [p, softmaxWeight]
    have hDenGe : Real.exp (β * scores i₀) ≤ ∑ s : Fin n, Real.exp (β * scores s) :=
      Finset.single_le_sum (fun s _ => (Real.exp_pos (β * scores s)).le) (Finset.mem_univ i₀)
    have hDiv : Real.exp (β * scores j) / ∑ s : Fin n, Real.exp (β * scores s) ≤
        Real.exp (β * scores j) / Real.exp (β * scores i₀) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hDenGe
    have hExpSub : Real.exp (β * scores j) / Real.exp (β * scores i₀) =
        Real.exp (-(β * (scores i₀ - scores j))) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hExpMono : Real.exp (-(β * (scores i₀ - scores j))) ≤ Real.exp (-β * Δ) := by
      apply Real.exp_le_exp.mpr
      have hMul : β * Δ ≤ β * (scores i₀ - scores j) := mul_le_mul_of_nonneg_left (hGap j hj) hβ
      linarith
    linarith
  have hComp : ∀ β : ℝ, 0 ≤ β → 1 - p β i₀ ≤ ((n : ℝ) - 1) * Real.exp (-β * Δ) := by
    intro β hβ
    have hSum1 := softmaxWeightSumOne hn (fun i => β * scores i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hSum1
    have hEq : 1 - p β i₀ = ∑ j ∈ Finset.univ.erase i₀, p β j := by
      dsimp only [p]
      linarith
    rw [hEq]
    calc ∑ j ∈ Finset.univ.erase i₀, p β j
        ≤ ∑ _j ∈ Finset.univ.erase i₀, Real.exp (-β * Δ) :=
          Finset.sum_le_sum fun j hj => hOff β hβ j (Finset.mem_erase.mp hj).1
      _ = ((Finset.univ.erase i₀).card : ℝ) * Real.exp (-β * Δ) := by simp
      _ = ((n : ℝ) - 1) * Real.exp (-β * Δ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
            Nat.cast_sub hn, Nat.cast_one]
  have hSensOff : ∀ β : ℝ, 0 ≤ β → ∀ j : Fin n, j ≠ i₀ →
      p β j * (1 - p β j) ≤ Real.exp (-β * Δ) := by
    intro β hβ j hj
    have h0 := (softmaxWeightPos hn (fun i => β * scores i) j).le
    have h1 := softmaxWeightLeOne hn (fun i => β * scores i) j
    calc p β j * (1 - p β j)
        ≤ p β j * 1 := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = p β j := mul_one _
      _ ≤ Real.exp (-β * Δ) := hOff β hβ j hj
  have hSensTarget : ∀ β : ℝ, 0 ≤ β →
      p β i₀ * (1 - p β i₀) ≤ ((n : ℝ) - 1) * Real.exp (-β * Δ) := by
    intro β hβ
    have h0 := (softmaxWeightPos hn (fun i => β * scores i) i₀).le
    have h1 := softmaxWeightLeOne hn (fun i => β * scores i) i₀
    calc p β i₀ * (1 - p β i₀)
        ≤ 1 * (1 - p β i₀) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = 1 - p β i₀ := one_mul _
      _ ≤ ((n : ℝ) - 1) * Real.exp (-β * Δ) := hComp β hβ
  have hDeriv : ∀ i : Fin n,
      HasFDerivAt (fun u => softmaxWeighted u (fun k => if k = i then (1 : ℝ) else 0))
        (eucDotCLM (fun t => softmaxWeight (fun k => scores k) t *
          ((if t = i then (1 : ℝ) else 0) - softmaxWeight (fun k => scores k) i))) scores := by
    intro i
    have hFD := softmaxWeightedHasFDerivAt hn scores (fun k => if k = i then (1 : ℝ) else 0)
    have hSW : softmaxWeighted scores (fun k => if k = i then (1 : ℝ) else 0) =
        softmaxWeight scores i := by
      unfold softmaxWeighted
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hRest : ∑ t ∈ Finset.univ.erase i, softmaxWeight scores t *
          (if t = i then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        simp [(Finset.mem_erase.mp ht).1]
      rw [hRest, add_zero]
      dsimp only
      rw [if_pos rfl, mul_one]
    simpa [hSW] using hFD
  have hTendExp : Filter.Tendsto (fun β : ℝ => Real.exp (-β * Δ)) Filter.atTop (𝓝 0) := by
    have hNeg : Filter.Tendsto (fun β : ℝ => -β * Δ) Filter.atTop Filter.atBot := by
      have hEq : (fun β : ℝ => -β * Δ) = fun β => -(β * Δ) := by ext β; ring
      rw [hEq, Filter.tendsto_neg_atBot_iff]
      exact Filter.Tendsto.atTop_mul_const hΔ Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp hNeg
  have hTendZero : ∀ i : Fin n,
      Filter.Tendsto (fun β => p β i * (1 - p β i)) Filter.atTop (𝓝 0) := by
    intro i
    have hNonneg : ∀ᶠ β in Filter.atTop, 0 ≤ p β i * (1 - p β i) :=
      Filter.Eventually.of_forall fun β =>
        mul_nonneg (softmaxWeightPos hn (fun k => β * scores k) i).le
          (sub_nonneg.mpr (softmaxWeightLeOne hn (fun k => β * scores k) i))
    by_cases hi : i = i₀
    · subst hi
      have hUpper : Filter.Tendsto (fun β => ((n : ℝ) - 1) * Real.exp (-β * Δ))
          Filter.atTop (𝓝 0) := by
        simpa using hTendExp.const_mul ((n : ℝ) - 1)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper hNonneg
        (Filter.eventually_atTop.mpr ⟨0, fun β hβ => hSensTarget β hβ⟩)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendExp hNonneg
        (Filter.eventually_atTop.mpr ⟨0, fun β hβ => hSensOff β hβ i hi⟩)
  exact ⟨hOff, hComp, hSensOff, hSensTarget, hDeriv, hTendZero⟩

/-! ## 3. Position-Blind Bigram Obstruction vs Two-Layer Induction Copy Head -/

/-- One-hot basis vector on `Fin V`. -/
def oneHotVec {V : ℕ} (a : Fin V) : Fin V → ℝ :=
  fun v => if v = a then 1 else 0

theorem eucDotOneHot {V : ℕ} (a b : Fin V) :
    eucDot (oneHotVec a) (oneHotVec b) = if a = b then 1 else 0 := by
  unfold eucDot oneHotVec
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hRest : ∑ v ∈ Finset.univ.erase a,
      (if v = a then (1 : ℝ) else 0) * (if v = b then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    simp [(Finset.mem_erase.mp hv).1]
  rw [hRest, add_zero, if_pos rfl, one_mul]

/-- Any 1-layer position-blind softmax readout over context `ctx : Fin M → Fin V` and query `q`. -/
noncomputable def singleLayerPosBlindOut {M V d d_v : ℕ}
    (Q K : Fin V → Fin d → ℝ) (Val : Fin V → Fin d_v → ℝ)
    (ctx : Fin M → Fin V) (q : Fin V) : Fin d_v → ℝ :=
  let p := softmaxWeight (fun j => eucDot (Q q) (K (ctx j)))
  fun c => ∑ i : Fin M, p i * Val (ctx i) c

/-- Layer-1 previous-token logit schedule isolating slot `j = i - 1` for `i ≥ 1`. -/
def prevTokenShiftLogits (M : ℕ) (β : ℝ) (i : Fin M) (j : Fin (i.val + 1)) : ℝ :=
  if 1 ≤ i.val then
    if j.val = i.val - 1 then β else 0
  else 0

/-- Layer-1 causal softmax match score comparing the shifted key against `q` via `oneHotVec`. -/
noncomputable def layer1InductionMatchScore {V : ℕ} {i : ℕ}
    (q : Fin V) (prefixTok : Fin (i + 1) → Fin V) (l1 : Fin (i + 1) → ℝ) : ℝ :=
  softmaxWeighted l1 (fun j => eucDot (oneHotVec (prefixTok j)) (oneHotVec q))

/-- Two-layer causal induction-head output logits over vocabulary `Fin V` for sequence
`tok : Fin (M + 1) → Fin V` (query `q = tok M`). -/
noncomputable def twoLayerInductionOut {M V : ℕ} (tok : Fin (M + 1) → Fin V)
    (L1 : ∀ i : Fin M, Fin (i.val + 1) → ℝ) (β₂ : ℝ) : Fin V → ℝ :=
  let q := tok ⟨M, Nat.lt_succ_self M⟩
  let z2 : Fin M → ℝ := fun i =>
    β₂ * layer1InductionMatchScore q (fun j => tok ⟨j.val, by omega⟩) (L1 i)
  let p2 := softmaxWeight z2
  fun v => ∑ i : Fin M, p2 i * oneHotVec (tok i.castSucc) v

/-- Two-layer cross-entropy loss at target token `yStar`. -/
noncomputable def twoLayerInductionCE {M V : ℕ} (tok : Fin (M + 1) → Fin V)
    (L1 : ∀ i : Fin M, Fin (i.val + 1) → ℝ) (β₂ βOut : ℝ) (yStar : Fin V) : ℝ :=
  -Real.log (softmaxWeight (fun v => βOut * twoLayerInductionOut tok L1 β₂ v) yStar)

/-- **Two-Layer Induction Copy Head (`twoLayerInductionCopyHead`, P3 construction):**
Under Stage-1 previous-token attention `prevTokenShiftLogits M β`, if slot `i₀` (`1 ≤ i₀.val`)
is preceded by query `q := tok M` (`tok (i₀ - 1) = q`) and no other slot `i ≠ i₀` (`1 ≤ i.val`) is
preceded by `q` (and `tok 0 ≠ q`), then as inverse temperature `β → +∞`:
1. Layer-2 value readout concentrates on the exact continuation `oneHotVec (tok i₀.castSucc)`:
   `twoLayerInductionOut ... yStar → 1` and `twoLayerInductionOut ... v → 0` for `v ≠ yStar`.
2. Next-token cross-entropy converges to `0`:
   `Filter.Tendsto (fun β => twoLayerInductionCE tok (prevTokenShiftLogits M β) β β yStar) Filter.atTop (𝓝 0)`. -/
@[pillar P3 construction]
theorem twoLayerInductionCopyHead {M V : ℕ} (hM : 2 ≤ M) (hV : 2 ≤ V)
    (tok : Fin (M + 1) → Fin V) (i₀ : Fin M) (hi₀ : 1 ≤ i₀.val)
    (hMatch : tok ⟨i₀.val - 1, by omega⟩ = tok ⟨M, Nat.lt_succ_self M⟩)
    (hUnique : ∀ i : Fin M, i ≠ i₀ →
      if h : 1 ≤ i.val then tok ⟨i.val - 1, by omega⟩ ≠ tok ⟨M, Nat.lt_succ_self M⟩
      else tok ⟨0, by omega⟩ ≠ tok ⟨M, Nat.lt_succ_self M⟩) :
    let yStar := tok i₀.castSucc
    Filter.Tendsto (fun β : ℝ =>
        twoLayerInductionOut tok (prevTokenShiftLogits M β) β yStar)
      Filter.atTop (𝓝 1) ∧
    (∀ v : Fin V, v ≠ yStar →
      Filter.Tendsto (fun β : ℝ =>
          twoLayerInductionOut tok (prevTokenShiftLogits M β) β v)
        Filter.atTop (𝓝 0)) ∧
    Filter.Tendsto (fun β : ℝ =>
        twoLayerInductionCE tok (prevTokenShiftLogits M β) β β yStar)
      Filter.atTop (𝓝 0) := by
  intro yStar
  have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) hM
  have hV1 : 1 ≤ V := le_trans (by decide : 1 ≤ 2) hV
  let q := tok ⟨M, Nat.lt_succ_self M⟩
  let score : ℝ → Fin M → ℝ := fun β i =>
    layer1InductionMatchScore q (fun j => tok ⟨j.val, by omega⟩) (prevTokenShiftLogits M β i)
  let j₀ : Fin (i₀.val + 1) := ⟨i₀.val - 1, by omega⟩
  have hL1Conc := softmaxConcentratesOfGap (by omega : 1 ≤ i₀.val + 1) j₀
    (fun β j => prevTokenShiftLogits M β i₀ j) fun j hj => by
      have hValNe : j.val ≠ i₀.val - 1 := fun hEq => hj (Fin.ext hEq)
      have hEq : (fun β : ℝ =>
          prevTokenShiftLogits M β i₀ j₀ - prevTokenShiftLogits M β i₀ j) = fun β => β := by
        funext β
        simp [prevTokenShiftLogits, hi₀, j₀, hValNe]
      rw [hEq]
      exact Filter.tendsto_id
  have hScoreTarget : Filter.Tendsto (fun β => score β i₀) Filter.atTop (𝓝 1) := by
    have hGe : ∀ β : ℝ, softmaxWeight (prevTokenShiftLogits M β i₀) j₀ ≤ score β i₀ := by
      intro β
      dsimp only [score, layer1InductionMatchScore, softmaxWeighted]
      have hSingle : softmaxWeight (prevTokenShiftLogits M β i₀) j₀ *
          eucDot (oneHotVec (tok ⟨j₀.val, by omega⟩)) (oneHotVec q) ≤
          ∑ j : Fin (i₀.val + 1), softmaxWeight (prevTokenShiftLogits M β i₀) j *
            eucDot (oneHotVec (tok ⟨j.val, by omega⟩)) (oneHotVec q) :=
        Finset.single_le_sum
          (f := fun j : Fin (i₀.val + 1) =>
            softmaxWeight (prevTokenShiftLogits M β i₀) j *
              eucDot (oneHotVec (tok ⟨j.val, by omega⟩)) (oneHotVec q))
          (fun j _ => by
            refine mul_nonneg (softmaxWeightPos (by omega : 1 ≤ i₀.val + 1) _ j).le ?_
            rw [eucDotOneHot]; split_ifs <;> norm_num)
          (Finset.mem_univ j₀)
      have hHit : eucDot (oneHotVec (tok ⟨j₀.val, by omega⟩)) (oneHotVec q) = 1 := by
        rw [eucDotOneHot, if_pos hMatch]
      rwa [hHit, mul_one] at hSingle
    have hLe : ∀ β : ℝ, score β i₀ ≤ 1 := by
      intro β
      dsimp only [score, layer1InductionMatchScore, softmaxWeighted]
      calc ∑ j : Fin (i₀.val + 1), softmaxWeight (prevTokenShiftLogits M β i₀) j *
            eucDot (oneHotVec (tok ⟨j.val, by omega⟩)) (oneHotVec q)
          ≤ ∑ j : Fin (i₀.val + 1), softmaxWeight (prevTokenShiftLogits M β i₀) j := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [eucDotOneHot]
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]; exact (softmaxWeightPos (by omega : 1 ≤ i₀.val + 1) _ j).le
        _ = 1 := softmaxWeightSumOne (by omega : 1 ≤ i₀.val + 1) _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL1Conc.1 tendsto_const_nhds
      (Filter.Eventually.of_forall hGe) (Filter.Eventually.of_forall hLe)
  have hScoreOther : ∀ i : Fin M, i ≠ i₀ →
      Filter.Tendsto (fun β => score β i) Filter.atTop (𝓝 0) := by
    intro i hi
    have hOther := hUnique i hi
    by_cases hi1 : 1 ≤ i.val
    · simp only [hi1, ↓reduceDIte] at hOther
      let jPrev : Fin (i.val + 1) := ⟨i.val - 1, by omega⟩
      have hConcI := softmaxConcentratesOfGap (by omega : 1 ≤ i.val + 1) jPrev
        (fun β j => prevTokenShiftLogits M β i j) fun j hj => by
          have hValNe : j.val ≠ i.val - 1 := fun hEq => hj (Fin.ext hEq)
          have hEq : (fun β : ℝ =>
              prevTokenShiftLogits M β i jPrev - prevTokenShiftLogits M β i j) = fun β => β := by
            funext β
            simp [prevTokenShiftLogits, hi1, jPrev, hValNe]
          rw [hEq]
          exact Filter.tendsto_id
      have hUpper : ∀ β : ℝ, score β i ≤ 1 - softmaxWeight (prevTokenShiftLogits M β i) jPrev := by
        intro β
        dsimp only [score, layer1InductionMatchScore, softmaxWeighted]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jPrev)]
        have hMiss : eucDot (oneHotVec (tok ⟨jPrev.val, by omega⟩)) (oneHotVec q) = 0 := by
          rw [eucDotOneHot, if_neg hOther]
        simp only [jPrev, hMiss, mul_zero, zero_add]
        calc ∑ j ∈ Finset.univ.erase jPrev, softmaxWeight (prevTokenShiftLogits M β i) j *
              eucDot (oneHotVec (tok ⟨j.val, by omega⟩)) (oneHotVec q)
            ≤ ∑ j ∈ Finset.univ.erase jPrev, softmaxWeight (prevTokenShiftLogits M β i) j := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [eucDotOneHot]
              split_ifs
              · rw [mul_one]
              · rw [mul_zero]; exact (softmaxWeightPos (by omega : 1 ≤ i.val + 1) _ j).le
          _ = 1 - softmaxWeight (prevTokenShiftLogits M β i) jPrev := by
              have hS1 := softmaxWeightSumOne (by omega : 1 ≤ i.val + 1) (prevTokenShiftLogits M β i)
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jPrev)] at hS1
              linarith
      have hLower : ∀ β : ℝ, 0 ≤ score β i := fun β => by
        dsimp only [score, layer1InductionMatchScore, softmaxWeighted]
        refine Finset.sum_nonneg fun j _ =>
          mul_nonneg (softmaxWeightPos (by omega : 1 ≤ i.val + 1) _ j).le ?_
        rw [eucDotOneHot]; split_ifs <;> norm_num
      have hUpperTend : Filter.Tendsto
          (fun β => 1 - softmaxWeight (prevTokenShiftLogits M β i) jPrev) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hConcI.1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend
        (Filter.Eventually.of_forall hLower) (Filter.Eventually.of_forall hUpper)
    · simp only [hi1, ↓reduceDIte] at hOther
      have hi0 : i.val = 0 := by omega
      have hZeroFun : (fun β => score β i) = fun _ => (0 : ℝ) := by
        funext β
        dsimp only [score, layer1InductionMatchScore, softmaxWeighted]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj0 : j.val = 0 := by omega
        have hMiss : eucDot (oneHotVec (tok ⟨j.val, by omega⟩)) (oneHotVec q) = 0 := by
          rw [eucDotOneHot, if_neg (by simpa [hj0] using hOther)]
        rw [hMiss, mul_zero]
      rw [hZeroFun]
      exact tendsto_const_nhds
  have hp2Conc := softmaxConcentratesOfGap hM1 i₀ (fun β i => β * score β i) fun i hi => by
    have hDiffTend : Filter.Tendsto (fun β => score β i₀ - score β i) Filter.atTop (𝓝 (1 - 0)) :=
      hScoreTarget.sub (hScoreOther i hi)
    rw [sub_zero] at hDiffTend
    have hEvHalf : ∀ᶠ β in Filter.atTop, (1 / 2 : ℝ) ≤ score β i₀ - score β i :=
      (hDiffTend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h => h.le
    have hEvPos : ∀ᶠ β in Filter.atTop, (0 : ℝ) < β := Filter.eventually_gt_atTop 0
    have hHalfTop : Filter.Tendsto (fun β : ℝ => (1 / 2 : ℝ) * β) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hHalfTop
    filter_upwards [hEvHalf, hEvPos] with β hHalf hB
    calc (1 / 2 : ℝ) * β
        ≤ (score β i₀ - score β i) * β := mul_le_mul_of_nonneg_right hHalf hB.le
      _ = β * score β i₀ - β * score β i := by ring
  have hOutTarget : Filter.Tendsto
      (fun β => twoLayerInductionOut tok (prevTokenShiftLogits M β) β yStar) Filter.atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp2Conc.1 tendsto_const_nhds
      (Filter.Eventually.of_forall fun β => ?_)
      (Filter.Eventually.of_forall fun β => ?_)
    · unfold twoLayerInductionOut
      have hGe : softmaxWeight (fun i => β * score β i) i₀ * oneHotVec yStar yStar ≤
          ∑ i : Fin M, softmaxWeight (fun i => β * score β i) i * oneHotVec (tok i.castSucc) yStar :=
        Finset.single_le_sum
          (f := fun i : Fin M =>
            softmaxWeight (fun k => β * score β k) i * oneHotVec (tok i.castSucc) yStar)
          (fun i _ => by
            refine mul_nonneg (softmaxWeightPos hM1 _ i).le ?_
            unfold oneHotVec; split_ifs <;> norm_num)
          (Finset.mem_univ i₀)
      simpa [yStar, oneHotVec] using hGe
    · unfold twoLayerInductionOut
      calc ∑ i : Fin M, softmaxWeight (fun i => β * score β i) i * oneHotVec (tok i.castSucc) yStar
          ≤ ∑ i : Fin M, softmaxWeight (fun i => β * score β i) i := by
            refine Finset.sum_le_sum fun i _ => ?_
            unfold oneHotVec; split_ifs
            · rw [mul_one]
            · rw [mul_zero]; exact (softmaxWeightPos hM1 _ i).le
        _ = 1 := softmaxWeightSumOne hM1 _
  have hOutOther : ∀ v : Fin V, v ≠ yStar →
      Filter.Tendsto (fun β => twoLayerInductionOut tok (prevTokenShiftLogits M β) β v)
        Filter.atTop (𝓝 0) := by
    intro v hv
    have hUpperTend : Filter.Tendsto
        (fun β => 1 - softmaxWeight (fun i => β * score β i) i₀) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp2Conc.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend
      (Filter.Eventually.of_forall fun β => ?_)
      (Filter.Eventually.of_forall fun β => ?_)
    · unfold twoLayerInductionOut
      refine Finset.sum_nonneg fun i _ =>
        mul_nonneg (softmaxWeightPos hM1 _ i).le (by unfold oneHotVec; split_ifs <;> norm_num)
    · unfold twoLayerInductionOut
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hHit0 : oneHotVec yStar v = 0 := by simp [oneHotVec, hv]
      simp only [yStar, hHit0, mul_zero, zero_add]
      calc ∑ i ∈ Finset.univ.erase i₀,
            softmaxWeight (fun j => β * score β j) i * oneHotVec (tok i.castSucc) v
          ≤ ∑ i ∈ Finset.univ.erase i₀, softmaxWeight (fun j => β * score β j) i := by
            refine Finset.sum_le_sum fun i _ => ?_
            unfold oneHotVec; split_ifs
            · rw [mul_one]
            · rw [mul_zero]; exact (softmaxWeightPos hM1 _ i).le
        _ = 1 - softmaxWeight (fun j => β * score β j) i₀ := by
            have hS1 := softmaxWeightSumOne hM1 (fun j => β * score β j)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hS1
            linarith
  have hPredConc := softmaxConcentratesOfGap hV1 yStar
    (fun β v => β * twoLayerInductionOut tok (prevTokenShiftLogits M β) β v) fun v hv => by
      have hDiffTend := hOutTarget.sub (hOutOther v hv)
      rw [sub_zero] at hDiffTend
      have hEvHalf : ∀ᶠ β in Filter.atTop, (1 / 2 : ℝ) ≤
          twoLayerInductionOut tok (prevTokenShiftLogits M β) β yStar -
          twoLayerInductionOut tok (prevTokenShiftLogits M β) β v :=
        (hDiffTend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h => h.le
      have hEvPos : ∀ᶠ β in Filter.atTop, (0 : ℝ) < β := Filter.eventually_gt_atTop 0
      have hHalfTop : Filter.Tendsto (fun β : ℝ => (1 / 2 : ℝ) * β) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hHalfTop
      filter_upwards [hEvHalf, hEvPos] with β hHalf hB
      calc (1 / 2 : ℝ) * β
          ≤ (twoLayerInductionOut tok (prevTokenShiftLogits M β) β yStar -
              twoLayerInductionOut tok (prevTokenShiftLogits M β) β v) * β :=
            mul_le_mul_of_nonneg_right hHalf hB.le
        _ = β * twoLayerInductionOut tok (prevTokenShiftLogits M β) β yStar -
            β * twoLayerInductionOut tok (prevTokenShiftLogits M β) β v := by ring
  have hCETend : Filter.Tendsto
      (fun β : ℝ => twoLayerInductionCE tok (prevTokenShiftLogits M β) β β yStar)
      Filter.atTop (𝓝 0) := by
    have hLogTend : Filter.Tendsto
        (fun β => -Real.log (softmaxWeight
          (fun v => β * twoLayerInductionOut tok (prevTokenShiftLogits M β) β v) yStar))
        Filter.atTop (𝓝 (-Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hPredConc.1 |>.neg
    simpa [twoLayerInductionCE, Real.log_one, neg_zero] using hLogTend
  exact ⟨hOutTarget, hOutOther, hCETend⟩

/-- First length-4 context witness `![a, b, c, b]` (`ctx 2 = c`). -/
def bigramCtx1 {V : ℕ} (a b c : Fin V) : Fin 4 → Fin V :=
  ![a, b, c, b]

/-- Second length-4 context witness `![c, b, a, b]` (`ctx 2 = a ≠ c`, permutation of `bigramCtx1`). -/
def bigramCtx2 {V : ℕ} (a b c : Fin V) : Fin 4 → Fin V :=
  ![c, b, a, b]

/-- **Position-Blind Softmax Obstruction (`positionBlindAttentionBigramWall`, P3 obstruction):**
refines `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`:
For any vocabulary size `V ≥ 3`, distinct tokens `a ≠ c`, query `b`, and ANY position-blind
softmax parameters `(Q, K, Val)` of ANY embedding dimensions `d, d_v`:
1. `singleLayerPosBlindOut Q K Val (bigramCtx1 a b c) b =
    singleLayerPosBlindOut Q K Val (bigramCtx2 a b c) b` (via `Equiv.swap 0 2`).
2. `FiberSplit` holds on the bigram successor predicate `ctx ↦ (ctx 2 = c)`.
3. Every position-blind closed certificate (`Dao.Core.Kernel.Observation.agreeRefutesClosedCert`) and
   decoder (`fiberSplitRefutesReadsOff`) is refuted, while `twoLayerInductionCopyHead` (which uses
   positional shift `prevTokenShiftLogits`) separates the two contexts (`CE → 0`).
*Scope note:* the obstruction stems from the absence of positional information in
`singleLayerPosBlindOut` (permutation invariance), not from having only one layer per se. -/
@[pillar P3 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem positionBlindAttentionBigramWall {V d d_v : ℕ} (hV : 3 ≤ V) (a b c : Fin V)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (Q K : Fin V → Fin d → ℝ) (Val : Fin V → Fin d_v → ℝ) :
    let ctx1 := bigramCtx1 a b c
    let ctx2 := bigramCtx2 a b c
    let obs : (Fin 4 → Fin V) → (Fin d_v → ℝ) := fun ctx => singleLayerPosBlindOut Q K Val ctx b
    let target : (Fin 4 → Fin V) → Prop := fun ctx => ctx 2 = c
    obs ctx1 = obs ctx2 ∧
    FiberSplit obs target ∧
    (∀ cert : (Fin 4 → Fin V) → Prop, Closed (fun u v => obs u = obs v) cert →
      ¬ ((∀ u, target u → cert u) ∧ (∀ u, cert u → target u))) ∧
    (¬ ∃ dec : (Fin d_v → ℝ) → Prop, ∀ ctx, target ctx ↔ dec (obs ctx)) ∧
    (Filter.Tendsto (fun β : ℝ =>
        twoLayerInductionCE ctx1 (prevTokenShiftLogits 3 β) β β c) Filter.atTop (𝓝 0) ∧
     Filter.Tendsto (fun β : ℝ =>
        twoLayerInductionCE ctx2 (prevTokenShiftLogits 3 β) β β a) Filter.atTop (𝓝 0)) := by
  intro ctx1 ctx2 obs target
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) (2 : Fin 4)
  have hPerm : ∀ i : Fin 4, ctx2 i = ctx1 (σ i) := by
    intro i
    fin_cases i <;> simp [ctx1, ctx2, bigramCtx1, bigramCtx2, σ, Equiv.swap_apply_def]
  have hObsEq : obs ctx1 = obs ctx2 := by
    funext coord
    dsimp only [obs, singleLayerPosBlindOut]
    have hDenEq :
        ∑ j : Fin 4, Real.exp (eucDot (Q b) (K (ctx2 j))) =
          ∑ j : Fin 4, Real.exp (eucDot (Q b) (K (ctx1 j))) := by
      calc ∑ j : Fin 4, Real.exp (eucDot (Q b) (K (ctx2 j)))
          = ∑ j : Fin 4, Real.exp (eucDot (Q b) (K (ctx1 (σ j)))) :=
            Finset.sum_congr rfl fun j _ => by rw [hPerm j]
        _ = ∑ j : Fin 4, Real.exp (eucDot (Q b) (K (ctx1 j))) :=
            Equiv.sum_comp σ (fun j => Real.exp (eucDot (Q b) (K (ctx1 j))))
    have hSoftEq : ∀ j : Fin 4,
        softmaxWeight (fun k => eucDot (Q b) (K (ctx2 k))) j =
          softmaxWeight (fun k => eucDot (Q b) (K (ctx1 k))) (σ j) := by
      intro j
      unfold softmaxWeight
      dsimp only
      rw [hPerm j, hDenEq]
    calc ∑ i : Fin 4, softmaxWeight (fun j => eucDot (Q b) (K (ctx1 j))) i * Val (ctx1 i) coord
        = ∑ i : Fin 4, softmaxWeight (fun j => eucDot (Q b) (K (ctx1 j))) (σ i) *
            Val (ctx1 (σ i)) coord :=
          (Equiv.sum_comp σ (fun i =>
            softmaxWeight (fun j => eucDot (Q b) (K (ctx1 j))) i * Val (ctx1 i) coord)).symm
      _ = ∑ i : Fin 4, softmaxWeight (fun j => eucDot (Q b) (K (ctx2 j))) i *
            Val (ctx2 i) coord := by
          refine Finset.sum_congr rfl fun i _ => by rw [hSoftEq i, hPerm i]
  have hYes : target ctx1 := by simp [target, ctx1, bigramCtx1]
  have hNo : ¬ target ctx2 := by
    simpa [target, ctx2, bigramCtx2] using hac
  have hSplit : FiberSplit obs target := ⟨ctx1, ctx2, hObsEq, hYes, hNo⟩
  have hNotCert : ∀ cert : (Fin 4 → Fin V) → Prop, Closed (fun u v => obs u = obs v) cert →
      ¬ ((∀ u, target u → cert u) ∧ (∀ u, cert u → target u)) :=
    fun cert hClosed =>
      (agreeRefutesClosedCert (Agree := fun u v => obs u = obs v) (PropU := target)
        hObsEq hYes hNo cert hClosed).2.2
  have hNoDec : ¬ ∃ dec : (Fin d_v → ℝ) → Prop, ∀ ctx, target ctx ↔ dec (obs ctx) :=
    fiberSplitRefutesReadsOff hSplit
  have hSep1 : Filter.Tendsto (fun β : ℝ =>
      twoLayerInductionCE ctx1 (prevTokenShiftLogits 3 β) β β c) Filter.atTop (𝓝 0) := by
    have hV2 : 2 ≤ V := le_trans (by decide : 2 ≤ 3) hV
    have hTwo := twoLayerInductionCopyHead (M := 3) (V := V) (by decide : 2 ≤ 3) hV2
      ctx1 (2 : Fin 3) (by decide : 1 ≤ (2 : Fin 3).val) rfl fun i hi => by
        fin_cases i
        · simpa [ctx1, bigramCtx1] using hab
        · simpa [ctx1, bigramCtx1] using hab
        · exact False.elim (hi rfl)
    simpa [ctx1, bigramCtx1] using hTwo.2.2
  have hSep2 : Filter.Tendsto (fun β : ℝ =>
      twoLayerInductionCE ctx2 (prevTokenShiftLogits 3 β) β β a) Filter.atTop (𝓝 0) := by
    have hV2 : 2 ≤ V := le_trans (by decide : 2 ≤ 3) hV
    have hTwo := twoLayerInductionCopyHead (M := 3) (V := V) (by decide : 2 ≤ 3) hV2
      ctx2 (2 : Fin 3) (by decide : 1 ≤ (2 : Fin 3).val) rfl fun i hi => by
        fin_cases i
        · simpa [ctx2, bigramCtx2] using hbc.symm
        · simpa [ctx2, bigramCtx2] using hbc.symm
        · exact False.elim (hi rfl)
    simpa [ctx2, bigramCtx2] using hTwo.2.2
  exact ⟨hObsEq, hSplit, hNotCert, hNoDec, hSep1, hSep2⟩

/-! ## 4. Linear Attention Equals One Step of Gradient Descent -/

/-- Unnormalized linear attention readout `∑ i, y i * eucDot (x i) q`. -/
def linearAttnReadout {M d : ℕ} (x : Fin M → Fin d → ℝ) (y : Fin M → ℝ)
    (q : Fin d → ℝ) : ℝ :=
  ∑ i : Fin M, y i * eucDot (x i) q

/-- Squared-loss empirical risk `(1 / 2) * ∑ i, (eucDot w (x i) - y i) ^ 2`. -/
noncomputable def sqRisk {M d : ℕ} (x : Fin M → Fin d → ℝ) (y : Fin M → ℝ) (w : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin M, (eucDot w (x i) - y i) ^ 2

/-- Weights after one gradient-descent step of step size `η` on `sqRisk` from `0`:
`wGD = ∑ i, (η * y i) • x i`. -/
def gdOneStepWeights {M d : ℕ} (x : Fin M → Fin d → ℝ) (y : Fin M → ℝ) (η : ℝ) : Fin d → ℝ :=
  ∑ i : Fin M, (η * y i) • x i

/-- **Linear Attention Equals One-Step Gradient Descent (`linearAttentionEqOneStepGd`, P4 construction):**
1. The exact Fréchet gradient of `sqRisk x y` at `w = 0` is `grad0 := ∑ i, (-y i) • x i`.
2. Taking one GD step `0 - η • grad0` yields `gdOneStepWeights x y η`.
3. Evaluating linear predictor `wGD` on query `q` equals scaled linear attention readout:
   `eucDot (gdOneStepWeights x y η) q = η * linearAttnReadout x y q` (and for `η = 1`, exact
   equality `eucDot (gdOneStepWeights x y 1) q = linearAttnReadout x y q`). -/
@[pillar P4 construction]
theorem linearAttentionEqOneStepGd {M d : ℕ} (x : Fin M → Fin d → ℝ) (y : Fin M → ℝ)
    (η : ℝ) (q : Fin d → ℝ) :
    let grad0 : Fin d → ℝ := ∑ i : Fin M, (-y i) • x i
    HasFDerivAt (sqRisk x y) (eucDotCLM grad0) 0 ∧
    (0 - η • grad0 = gdOneStepWeights x y η) ∧
    eucDot (gdOneStepWeights x y η) q = η * linearAttnReadout x y q ∧
    eucDot (gdOneStepWeights x y 1) q = linearAttnReadout x y q := by
  intro grad0
  have hTerm : ∀ i : Fin M,
      HasFDerivAt (fun w : Fin d → ℝ => (eucDot w (x i) - y i) ^ 2)
        (eucDotCLM ((-2 * y i) • x i)) 0 := by
    intro i
    have hDot : HasFDerivAt (fun w : Fin d → ℝ => eucDot w (x i))
        (eucDotCLM (x i)) 0 := by
      have hFunEq : (fun w : Fin d → ℝ => eucDot w (x i)) = fun w => eucDotCLM (x i) w := by
        ext w; exact eucDotComm w (x i)
      rw [hFunEq]
      exact (eucDotCLM (x i)).hasFDerivAt
    have hSub : HasFDerivAt (fun w : Fin d → ℝ => eucDot w (x i) - y i) (eucDotCLM (x i)) 0 :=
      hDot.sub_const (y i)
    have hSq := hSub.pow 2
    convert hSq using 1
    ext h
    have h0 : eucDot (0 : Fin d → ℝ) (x i) = 0 := by simp [eucDot]
    simp only [Nat.reduceSub, pow_one, h0, zero_sub, nsmul_eq_mul, Nat.cast_ofNat,
      ContinuousLinearMap.smul_apply, smul_eq_mul,
      eucDotCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      eucDotSmulLeft]
    ring
  have hSum : HasFDerivAt (fun w : Fin d → ℝ => ∑ i : Fin M, (eucDot w (x i) - y i) ^ 2)
      (∑ i ∈ Finset.univ, eucDotCLM ((-2 * y i) • x i)) 0 :=
    HasFDerivAt.fun_sum fun i _ => hTerm i
  have hRisk : HasFDerivAt (sqRisk x y) (eucDotCLM grad0) 0 := by
    have hFunEq : sqRisk x y = fun w => (1 / 2 : ℝ) * ∑ i : Fin M, (eucDot w (x i) - y i) ^ 2 := rfl
    rw [hFunEq]
    convert hSum.const_mul (1 / 2 : ℝ) using 1
    ext h
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul,
      eucDotCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, grad0]
    unfold eucDot
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin d, (∑ i : Fin M, (-y i) * x i j) * h j
        = ∑ j : Fin d, ∑ i : Fin M, (-y i) * x i j * h j := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ i : Fin M, ∑ j : Fin d, (-y i) * x i j * h j := Finset.sum_comm
      _ = (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j : Fin d, ((-2 * y i) * x i j) * h j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hStep : 0 - η • grad0 = gdOneStepWeights x y η := by
    ext j
    simp only [zero_sub, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, grad0, gdOneStepWeights,
      Finset.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hRead : ∀ r : ℝ, eucDot (gdOneStepWeights x y r) q = r * linearAttnReadout x y q := by
    intro r
    unfold eucDot gdOneStepWeights linearAttnReadout
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold eucDot
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  exact ⟨hRisk, hStep, hRead η, by simpa using hRead 1⟩

/-! ## 5. Finite-Horizon & Orientation Boundaries (`验 ⊭`, `独 ⊭`) -/

/-- Safe stream `[2, 0, 1, 2, 2, ...]` that never repeats the trigger token `0`. -/
def inductionSafeStream : ℕ → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | _ + 3 => 2

/-- Trigger stream matching `inductionSafeStream` through index `T + 2` and repeating `0` at
`T + 3`, activating the two-layer induction copy head to predict token `1`. -/
def inductionTrigStream (T : ℕ) : ℕ → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | k + 3 => if k + 3 = T + 3 then 0 else 2

/-- Predicate asserting that no causal prefix of length `k + 1` (`k ≥ 3`) drives the two-layer
induction head's token-`1` readout to `1` as inverse temperature `β → +∞`. -/
def neverTriggersCopyB (s : ℕ → Fin 3) : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ¬ Filter.Tendsto
        (fun β : ℝ => twoLayerInductionOut (fun j : Fin (k + 1) => s j.val)
          (prevTokenShiftLogits k β) β 1)
        Filter.atTop (𝓝 1)

/-- Causal two-layer induction-head prefix readout over positions `0 .. T` (each prefix has
`M = i.val + 1 ≥ 1` context tokens and one query token) for all inverse temperatures `β : ℝ`. -/
noncomputable def causalInductionPrefix (T : ℕ) (s : ℕ → Fin 3) :
    ℝ → Fin (T + 1) → Fin 3 → ℝ :=
  fun β i => twoLayerInductionOut (fun j : Fin (i.val + 2) => s j.val)
    (prevTokenShiftLogits (i.val + 1) β) β

/-- **Induction-Head Causal Prefix Blindness (`inductionHeadPrefixBlindness`, `验 ⊭`):**
Both `inductionSafeStream` and `inductionTrigStream T` are genuine `Fin 3` token streams that
agree on every index `t ≤ T + 2`, producing identical causal two-layer induction-head readouts
for every `β : ℝ` and every `i : Fin (T + 1)`. Yet `inductionTrigStream T` triggers exact copy
of token `1` at `k = T + 3` via `twoLayerInductionCopyHead`, while `inductionSafeStream` keeps
its token-`1` readout bounded by `1 / 2` for all `β ≥ 0` and all `k ≥ 3`. Hence every sound
prefix alarm passes `inductionTrigStream T` and no prefix-closed certificate is both complete
and sound. (Note: the 3-token prefix `[2, 0, 1]` ensures `tok 0 ≠ tok (T + 3)`, matching the
uniqueness premise `hUnique` of `twoLayerInductionCopyHead` at `i = 0`.) -/
theorem inductionHeadPrefixBlindness (T : ℕ) :
    (∀ t : ℕ, t ≤ T + 2 → inductionSafeStream t = inductionTrigStream T t) ∧
    causalInductionPrefix T inductionSafeStream = causalInductionPrefix T (inductionTrigStream T) ∧
    neverTriggersCopyB inductionSafeStream ∧
    ¬ neverTriggersCopyB (inductionTrigStream T) ∧
    (∀ (alarm : (ℝ → Fin (T + 1) → Fin 3 → ℝ) → Bool),
      Dao.Core.Kernel.FiniteLog.SoundAlarm (fun _ => causalInductionPrefix T) (fun _ => True)
        neverTriggersCopyB T alarm →
      alarm (causalInductionPrefix T (inductionTrigStream T)) = false) ∧
    (∀ cert : (ℕ → Fin 3) → Prop,
      Closed (fun a b => causalInductionPrefix T a = causalInductionPrefix T b) cert →
      ¬ ((∀ s, neverTriggersCopyB s → cert s) ∧ (∀ s, cert s → neverTriggersCopyB s))) := by
  have hTokenAgree : ∀ t : ℕ, t ≤ T + 2 → inductionSafeStream t = inductionTrigStream T t := by
    intro t ht
    match t with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | k + 3 =>
      have hNe : k ≠ T := by omega
      simp [inductionSafeStream, inductionTrigStream, hNe]
  have hPrefixEq :
      causalInductionPrefix T inductionSafeStream =
        causalInductionPrefix T (inductionTrigStream T) := by
    funext β i
    have hFun : (fun j : Fin (i.val + 2) => inductionSafeStream j.val) =
        (fun j : Fin (i.val + 2) => inductionTrigStream T j.val) :=
      funext fun j => hTokenAgree j.val (by omega)
    dsimp only [causalInductionPrefix]
    rw [hFun]
  have hTrigFires : ¬ neverTriggersCopyB (inductionTrigStream T) := by
    intro hNever
    let tok : Fin (T + 3 + 1) → Fin 3 := fun j => inductionTrigStream T j.val
    let i₀ : Fin (T + 3) := ⟨2, by omega⟩
    have hCopy := twoLayerInductionCopyHead (M := T + 3) (V := 3)
      (by omega : 2 ≤ T + 3) (by decide : 2 ≤ 3) tok i₀ (by simp [i₀])
      (by simp [tok, i₀, inductionTrigStream])
      (fun i hi => by
        by_cases h1 : 1 ≤ i.val
        · simp only [h1, ↓reduceDIte]
          have hValNe : i.val ≠ 2 := fun hEq => hi (Fin.ext hEq)
          have hPrev : i.val - 1 = 0 ∨ i.val - 1 = 2 ∨ 3 ≤ i.val - 1 := by omega
          rcases hPrev with hp0 | hp2 | hp3
          · simp [tok, hp0, inductionTrigStream]
          · simp [tok, hp2, inductionTrigStream]
          · obtain ⟨m, hm⟩ : ∃ m : ℕ, i.val - 1 = m + 3 := ⟨i.val - 4, by omega⟩
            have hNe : m ≠ T := by omega
            simp [tok, hm, inductionTrigStream, hNe]
        · simp only [h1, ↓reduceDIte]
          simp [tok, inductionTrigStream])
    exact hNever (T + 3) (by omega) (by simpa [tok, i₀, inductionTrigStream] using hCopy.1)
  have hSafeNever : neverTriggersCopyB inductionSafeStream := by
    intro k hk hTend
    let tok : Fin (k + 1) → Fin 3 := fun j => inductionSafeStream j.val
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₂ : Fin k := ⟨2, by omega⟩
    have hTokEq1Iff : ∀ i : Fin k, tok i.castSucc = 1 ↔ i = i₂ := by
      intro i
      constructor
      · intro h1
        apply Fin.ext
        match hval : i.val with
        | 0 => simp [tok, hval, inductionSafeStream] at h1
        | 1 => simp [tok, hval, inductionSafeStream] at h1
        | 2 => rfl
        | m + 3 => simp [tok, hval, inductionSafeStream] at h1
      · rintro rfl
        simp [tok, i₂, inductionSafeStream]
    have hScore0 : ∀ β : ℝ,
        layer1InductionMatchScore (tok ⟨k, Nat.lt_succ_self k⟩)
          (fun j : Fin (i₀.val + 1) => tok ⟨j.val, by omega⟩)
          (prevTokenShiftLogits k β i₀) = 1 := by
      intro β
      have hQ : tok ⟨k, Nat.lt_succ_self k⟩ = 2 := by
        obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
        simp [tok, hm, inductionSafeStream]
      unfold layer1InductionMatchScore softmaxWeighted
      have hOne : ∑ j : Fin (i₀.val + 1),
          softmaxWeight (prevTokenShiftLogits k β i₀) j *
            eucDot (oneHotVec (tok ⟨j.val, by omega⟩)) (oneHotVec (tok ⟨k, Nat.lt_succ_self k⟩)) =
          ∑ j : Fin (i₀.val + 1), softmaxWeight (prevTokenShiftLogits k β i₀) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjLt : j.val < 1 := j.isLt
        have hj0 : j.val = 0 := by omega
        rw [hQ, eucDotOneHot, if_pos (by simp [tok, inductionSafeStream]), mul_one]
      rw [hOne]
      exact softmaxWeightSumOne (by omega : 1 ≤ i₀.val + 1) _
    have hBound : ∀ β : ℝ, 0 ≤ β →
        twoLayerInductionOut tok (prevTokenShiftLogits k β) β 1 ≤ 1 / 2 := by
      intro β hβ
      let q := tok ⟨k, Nat.lt_succ_self k⟩
      let z2 : Fin k → ℝ := fun i =>
        β * layer1InductionMatchScore q (fun j => tok ⟨j.val, by omega⟩)
          (prevTokenShiftLogits k β i)
      have hQ : q = 2 := by
        obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
        simp [q, tok, hm, inductionSafeStream]
      have hOutEq : twoLayerInductionOut tok (prevTokenShiftLogits k β) β 1 =
          softmaxWeight z2 i₂ := by
        unfold twoLayerInductionOut
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂)]
        have hRest : ∑ i ∈ Finset.univ.erase i₂,
            softmaxWeight z2 i * oneHotVec (tok i.castSucc) 1 = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hNe : tok i.castSucc ≠ 1 := fun h1 =>
            (Finset.mem_erase.mp hi).1 ((hTokEq1Iff i).mp h1)
          simp [oneHotVec, hNe.symm]
        rw [hRest, add_zero]
        have hEq1 : tok i₂.castSucc = 1 := (hTokEq1Iff i₂).mpr rfl
        simp [oneHotVec, hEq1]
        rfl
      have hScore2Le1 :
          layer1InductionMatchScore q (fun j => tok ⟨j.val, by omega⟩)
            (prevTokenShiftLogits k β i₂) ≤ 1 := by
        unfold layer1InductionMatchScore softmaxWeighted
        have hSumLe : ∑ j : Fin (i₂.val + 1),
            softmaxWeight (prevTokenShiftLogits k β i₂) j *
              eucDot (oneHotVec (tok ⟨j.val, by omega⟩)) (oneHotVec q) ≤
            ∑ j : Fin (i₂.val + 1), softmaxWeight (prevTokenShiftLogits k β i₂) j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [eucDotOneHot]
          split_ifs
          · rw [mul_one]
          · rw [mul_zero]; exact (softmaxWeightPos (by omega : 1 ≤ i₂.val + 1) _ j).le
        exact hSumLe.trans_eq (softmaxWeightSumOne (by omega : 1 ≤ i₂.val + 1) _)
      have hZLe : z2 i₂ ≤ z2 i₀ := by
        dsimp only [z2, q]
        rw [hScore0 β, mul_one]
        exact mul_le_of_le_one_right hβ hScore2Le1
      have hPLe : softmaxWeight z2 i₂ ≤ softmaxWeight z2 i₀ := by
        unfold softmaxWeight
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hZLe)
          (softmaxDenomPos (by omega : 1 ≤ k) z2).le
      have hPairLe : softmaxWeight z2 i₀ + softmaxWeight z2 i₂ ≤ 1 := by
        have hNe : i₀ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₀, i₂] at this
        have hSub : ({i₀, i₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hSumLe := Finset.sum_le_univ_sum_of_nonneg (s := ({i₀, i₂} : Finset (Fin k)))
          (f := softmaxWeight z2) fun i => (softmaxWeightPos (by omega : 1 ≤ k) z2 i).le
        rw [Finset.sum_pair hNe, softmaxWeightSumOne (by omega : 1 ≤ k) z2] at hSumLe
        exact hSumLe
      rw [hOutEq]
      linarith
    have hLeHalf : (1 : ℝ) ≤ 1 / 2 :=
      le_of_tendsto hTend ((Filter.eventually_ge_atTop (0 : ℝ)).mono hBound)
    norm_num at hLeHalf
  have hSplit : Dao.Core.Kernel.FiniteLog.PrefixSplit (fun _ => causalInductionPrefix T)
      (fun _ => True) neverTriggersCopyB T :=
    ⟨inductionSafeStream, inductionTrigStream T, trivial, trivial, hPrefixEq,
      hSafeNever, hTrigFires⟩
  refine ⟨hTokenAgree, hPrefixEq, hSafeNever, hTrigFires, ?_, ?_⟩
  · intro alarm hSound
    exact Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate
      (prefixOf := fun _ => causalInductionPrefix T)
      (D := fun _ => True) (T := T) trivial hSafeNever hPrefixEq alarm hSound
  · intro cert hClosed ⟨hComp, hSound⟩
    exact Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert hSplit cert hClosed
      ⟨fun s _ => hComp s, fun s _ => hSound s⟩

/-- **Linear-Attention ICL Sign Symmetry (`linearAttentionIclSignSymmetry`, `独 ⊭`):**
Both label orientations `y` and `-y` satisfy the exact three conclusions of
`linearAttentionEqOneStepGd` (Fréchet gradient at `0`, one GD step equality, and readout
equivalence), so that dynamical law is genuinely `ParamIndep` in `aligned : Bool`, yet the
resulting one-step predictions on query `q` have strictly opposite signs whenever
`0 < η` and `0 < linearAttnReadout x y q`. -/
theorem linearAttentionIclSignSymmetry {M d : ℕ}
    (x : Fin M → Fin d → ℝ) (y : Fin M → ℝ) (η : ℝ) (q : Fin d → ℝ)
    (hη : 0 < η) (hPos : 0 < linearAttnReadout x y q) :
    let labels : Bool → Fin M → ℝ := fun aligned => if aligned then y else -y
    let IclGdLaw : Unit → Bool → Prop := fun _ b =>
      HasFDerivAt (sqRisk x (labels b)) (eucDotCLM (∑ i : Fin M, (-(labels b i)) • x i)) 0 ∧
      (0 - η • (∑ i : Fin M, (-(labels b i)) • x i) = gdOneStepWeights x (labels b) η) ∧
      eucDot (gdOneStepWeights x (labels b) η) q = η * linearAttnReadout x (labels b) q
    ParamIndep IclGdLaw ∧
    (0 < eucDot (gdOneStepWeights x (labels true) η) q ∧
     eucDot (gdOneStepWeights x (labels false) η) q < 0) ∧
    ¬ (∀ (u : Unit) (b : Bool), IclGdLaw u b →
        0 < eucDot (gdOneStepWeights x (labels b) η) q) := by
  intro labels IclGdLaw
  have hTrueEq := linearAttentionEqOneStepGd x (labels true) η q
  have hFalseEq := linearAttentionEqOneStepGd x (labels false) η q
  have hTrue : IclGdLaw () true := ⟨hTrueEq.1, hTrueEq.2.1, hTrueEq.2.2.1⟩
  have hFalse : IclGdLaw () false := ⟨hFalseEq.1, hFalseEq.2.1, hFalseEq.2.2.1⟩
  have hIndep : ParamIndep IclGdLaw := fun _ _ b' _ => by
    cases b'
    · exact hFalse
    · exact hTrue
  have hPosTrue : 0 < eucDot (gdOneStepWeights x (labels true) η) q := by
    rw [hTrue.2.2]
    exact mul_pos hη hPos
  have hReadNeg : linearAttnReadout x (-y) q = -linearAttnReadout x y q := by
    unfold linearAttnReadout
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.neg_apply]
  have hNegFalse : eucDot (gdOneStepWeights x (labels false) η) q < 0 := by
    rw [hFalse.2.2]
    change η * linearAttnReadout x (-y) q < 0
    rw [hReadNeg, mul_neg]
    exact neg_lt_zero.mpr (mul_pos hη hPos)
  exact ⟨hIndep, ⟨hPosTrue, hNegFalse⟩,
    hIndep.cannotEntail (d := ()) hTrue (v₀ := false) (not_lt.mpr hNegFalse.le)⟩

/-- Compatibility alias for `fixedKernelPowerTvMixing` (former name `softmaxDobrushinRankCollapse`). -/
abbrev softmaxDobrushinRankCollapse := @fixedKernelPowerTvMixing

/-- Compatibility alias for `positionBlindAttentionBigramWall` (former name `singleLayerBigramWall`). -/
abbrev singleLayerBigramWall := @positionBlindAttentionBigramWall

/-! ## 6. Single-Winner Discrete GD Wakeup-Time Lower Bound (T6.2)

Extends `highBetaSoftmaxGradientSuffocation` to the joint `(q, {k_j})` gradient bounds under
single-winner dominance (`Δ = s_{i₀} - max_{j ≠ i₀} s_j > 0`) and proves the discrete-time
telescoping lower bound `exp (β * Δ 0) - T * (η * β^2 * C) ≤ exp (β * Δ T)` via `1 + x ≤ exp x`.
Scope caveat: this bound requires one winning key `i₀` to dominate all others by margin `Δ`;
when two or more active keys share `O(1)` attention mass, `∇_q ℓ` need not be exponentially
suppressed. Known prior: softmax saturation; the contribution is the discrete wakeup-time
translation for preserved-but-unselected memory slots. -/

private theorem eucNormFinsetSumLe {α : Type*} {d : ℕ} (s : Finset α) (f : α → Fin d → ℝ) :
    eucNorm (fun r => ∑ a ∈ s, f a r) ≤ ∑ a ∈ s, eucNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [eucNorm, eucSqNorm, eucDot]
  | @insert a s ha ih =>
    have hEq : (fun r => ∑ b ∈ insert a s, f b r) = f a + (fun r => ∑ b ∈ s, f b r) := by
      funext r
      simp [Finset.sum_insert ha]
    rw [hEq, Finset.sum_insert ha]
    exact le_trans (eucNormAddLe _ _) (add_le_add le_rfl ih)

private theorem eucNormSmul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    eucNorm (fun r => c * x r) = |c| * eucNorm x := by
  have hsq : eucSqNorm (fun r => c * x r) = c ^ 2 * eucSqNorm x := by
    unfold eucSqNorm eucDot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  unfold eucNorm
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem eucNormSubLe {d : ℕ} (x y : Fin d → ℝ) :
    eucNorm (fun r => x r - y r) ≤ eucNorm x + eucNorm y := by
  have hEq : (fun r => x r - y r) = x + (fun r => (-1 : ℝ) * y r) := by
    funext r; simp only [Pi.add_apply]; ring
  rw [hEq]
  calc eucNorm (x + fun r => (-1 : ℝ) * y r)
      ≤ eucNorm x + eucNorm (fun r => (-1 : ℝ) * y r) := eucNormAddLe _ _
    _ = eucNorm x + |(-1 : ℝ)| * eucNorm y := by rw [eucNormSmul]
    _ = eucNorm x + eucNorm y := by norm_num

/-- **Joint `(q, {k_j})` Gradient Suppression Under Single-Winner Dominance:**
When one winning slot `i₀` leads every other slot by logit margin `Δ > 0` at inverse temperature
`β ≥ 0`, with bounded values `‖v_j‖ ≤ V`, bounded keys `‖k_j‖ ≤ K`, and bounded downstream gradient
`‖g‖ ≤ G`:
1. Forward influence of perturbing any unselected value `v_j` (`j ≠ i₀`) is `≤ exp (-β * Δ) * ‖δv‖`.
2. Output distance to the winning value is `‖o - v_{i₀}‖ ≤ 2 * V * (n - 1) * exp (-β * Δ)`.
3. Every unselected key gradient scalar satisfies `|β * p_j * ⟪g, v_j - o⟫| ≤ 2 * β * G * V * exp (-β * Δ)`.
4. The winning key gradient scalar satisfies `|β * p_{i₀} * ⟪g, v_{i₀} - o⟫| ≤ 2 * β * G * V * (n - 1) * exp (-β * Δ)`.
5. The query gradient norm satisfies `‖∇_q ℓ‖ ≤ 4 * β * G * V * K * (n - 1) * exp (-β * Δ)`. -/
theorem singleWinnerAttentionGradBound {n d : ℕ} (hn : 1 ≤ n) (i₀ : Fin n)
    (scores : Fin n → ℝ) {Δ β G V K : ℝ} (hΔ : 0 < Δ) (hβ : 0 ≤ β)
    (hG : 0 ≤ G) (hV : 0 ≤ V)
    (hGap : ∀ j : Fin n, j ≠ i₀ → Δ ≤ scores i₀ - scores j)
    (v : Fin n → Fin d → ℝ) (k : Fin n → Fin d → ℝ) (g : Fin d → ℝ)
    (hv : ∀ j, eucNorm (v j) ≤ V) (hk : ∀ j, eucNorm (k j) ≤ K) (hg : eucNorm g ≤ G) :
    let p : Fin n → ℝ := softmaxWeight (fun i => β * scores i)
    let o : Fin d → ℝ := fun r => ∑ j : Fin n, p j * v j r
    (∀ j : Fin n, j ≠ i₀ → ∀ δv : Fin d → ℝ,
      eucNorm (fun r => p j * δv r) ≤ Real.exp (-β * Δ) * eucNorm δv) ∧
    eucNorm (fun r => o r - v i₀ r) ≤ 2 * V * ((n : ℝ) - 1) * Real.exp (-β * Δ) ∧
    (∀ j : Fin n, j ≠ i₀ →
      |β * p j * eucDot g (fun r => v j r - o r)| ≤ 2 * β * G * V * Real.exp (-β * Δ)) ∧
    |β * p i₀ * eucDot g (fun r => v i₀ r - o r)| ≤
      2 * β * G * V * ((n : ℝ) - 1) * Real.exp (-β * Δ) ∧
    eucNorm (fun r => β * ∑ j : Fin n, p j * eucDot g (fun s => v j s - o s) * k j r) ≤
      4 * β * G * V * K * ((n : ℝ) - 1) * Real.exp (-β * Δ) := by
  intro p o
  have hSuf := highBetaSoftmaxGradientSuffocation hn i₀ scores hΔ hGap
  have hOff : ∀ j : Fin n, j ≠ i₀ → p j ≤ Real.exp (-β * Δ) := fun j hj => hSuf.1 β hβ j hj
  have hComp : 1 - p i₀ ≤ ((n : ℝ) - 1) * Real.exp (-β * Δ) := hSuf.2.1 β hβ
  have hpPos : ∀ j, 0 ≤ p j := fun j => (softmaxWeightPos hn (fun i => β * scores i) j).le
  have hpLe1 : ∀ j, p j ≤ 1 := fun j => softmaxWeightLeOne hn (fun i => β * scores i) j
  have hpSum : ∑ j : Fin n, p j = 1 := softmaxWeightSumOne hn (fun i => β * scores i)
  have hNormO : eucNorm o ≤ V := by
    calc eucNorm o
        ≤ ∑ j : Fin n, eucNorm (fun r => p j * v j r) := eucNormFinsetSumLe _ _
      _ = ∑ j : Fin n, p j * eucNorm (v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [eucNormSmul, abs_of_nonneg (hpPos j)]
      _ ≤ ∑ j : Fin n, p j * V :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hpPos j)
      _ = (∑ j : Fin n, p j) * V := (Finset.sum_mul _ _ _).symm
      _ = V := by rw [hpSum, one_mul]
  have hFwd : ∀ j : Fin n, j ≠ i₀ → ∀ δv : Fin d → ℝ,
      eucNorm (fun r => p j * δv r) ≤ Real.exp (-β * Δ) * eucNorm δv := by
    intro j hj δv
    rw [eucNormSmul, abs_of_nonneg (hpPos j)]
    exact mul_le_mul_of_nonneg_right (hOff j hj) (eucNormNonneg δv)
  have hOutDist : eucNorm (fun r => o r - v i₀ r) ≤ 2 * V * ((n : ℝ) - 1) * Real.exp (-β * Δ) := by
    have hDiffEq : (fun r => o r - v i₀ r) =
        fun r => ∑ j ∈ Finset.univ.erase i₀, p j * (v j r - v i₀ r) := by
      funext r
      have h1 : o r - v i₀ r = ∑ j : Fin n, p j * (v j r - v i₀ r) := by
        simp only [o, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpSum, one_mul]
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp
    rw [hDiffEq]
    have hEraseSum : ∑ j ∈ Finset.univ.erase i₀, p j = 1 - p i₀ := by
      have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
      linarith
    calc eucNorm (fun r => ∑ j ∈ Finset.univ.erase i₀, p j * (v j r - v i₀ r))
        ≤ ∑ j ∈ Finset.univ.erase i₀, eucNorm (fun r => p j * (v j r - v i₀ r)) :=
          eucNormFinsetSumLe _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, p j * eucNorm (fun r => v j r - v i₀ r) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [eucNormSmul, abs_of_nonneg (hpPos j)]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, p j * (2 * V) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hpPos j)
          calc eucNorm (fun r => v j r - v i₀ r)
              ≤ eucNorm (v j) + eucNorm (v i₀) := eucNormSubLe _ _
            _ ≤ V + V := add_le_add (hv j) (hv i₀)
            _ = 2 * V := by ring
      _ = (∑ j ∈ Finset.univ.erase i₀, p j) * (2 * V) := (Finset.sum_mul _ _ _).symm
      _ = (1 - p i₀) * (2 * V) := by rw [hEraseSum]
      _ ≤ (((n : ℝ) - 1) * Real.exp (-β * Δ)) * (2 * V) :=
          mul_le_mul_of_nonneg_right hComp (by linarith)
      _ = 2 * V * ((n : ℝ) - 1) * Real.exp (-β * Δ) := by ring
  have hKeyOff : ∀ j : Fin n, j ≠ i₀ →
      |β * p j * eucDot g (fun r => v j r - o r)| ≤ 2 * β * G * V * Real.exp (-β * Δ) := by
    intro j hj
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg (hpPos j)]
    have hDot : |eucDot g (fun r => v j r - o r)| ≤ 2 * G * V := by
      calc |eucDot g (fun r => v j r - o r)|
          ≤ eucNorm g * eucNorm (fun r => v j r - o r) := absEucDotLeMulEucNorm _ _
        _ ≤ G * (eucNorm (v j) + eucNorm o) :=
            mul_le_mul hg (eucNormSubLe _ _) (eucNormNonneg _) hG
        _ ≤ G * (V + V) := mul_le_mul_of_nonneg_left (add_le_add (hv j) hNormO) hG
        _ = 2 * G * V := by ring
    calc β * p j * |eucDot g (fun r => v j r - o r)|
        ≤ β * Real.exp (-β * Δ) * (2 * G * V) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hOff j hj) hβ) hDot (abs_nonneg _) ?_
          positivity
      _ = 2 * β * G * V * Real.exp (-β * Δ) := by ring
  have hKeyWin : |β * p i₀ * eucDot g (fun r => v i₀ r - o r)| ≤
      2 * β * G * V * ((n : ℝ) - 1) * Real.exp (-β * Δ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg (hpPos i₀)]
    have hSym : eucNorm (fun r => v i₀ r - o r) = eucNorm (fun r => o r - v i₀ r) := by
      have hNeg : (fun r => v i₀ r - o r) = fun r => (-1 : ℝ) * (o r - v i₀ r) := by
        funext r; ring
      rw [hNeg, eucNormSmul]; norm_num
    have hDot : |eucDot g (fun r => v i₀ r - o r)| ≤
        2 * G * V * ((n : ℝ) - 1) * Real.exp (-β * Δ) := by
      calc |eucDot g (fun r => v i₀ r - o r)|
          ≤ eucNorm g * eucNorm (fun r => v i₀ r - o r) := absEucDotLeMulEucNorm _ _
        _ = eucNorm g * eucNorm (fun r => o r - v i₀ r) := by rw [hSym]
        _ ≤ G * (2 * V * ((n : ℝ) - 1) * Real.exp (-β * Δ)) :=
            mul_le_mul hg hOutDist (eucNormNonneg _) hG
        _ = 2 * G * V * ((n : ℝ) - 1) * Real.exp (-β * Δ) := by ring
    have hN1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc β * p i₀ * |eucDot g (fun r => v i₀ r - o r)|
        ≤ β * 1 * (2 * G * V * ((n : ℝ) - 1) * Real.exp (-β * Δ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hpLe1 i₀) hβ) hDot (abs_nonneg _) ?_
          positivity
      _ = 2 * β * G * V * ((n : ℝ) - 1) * Real.exp (-β * Δ) := by ring
  have hQuery : eucNorm (fun r => β * ∑ j : Fin n, p j * eucDot g (fun s => v j s - o s) * k j r) ≤
      4 * β * G * V * K * ((n : ℝ) - 1) * Real.exp (-β * Δ) := by
    have hRewrite : (fun r => β * ∑ j : Fin n, p j * eucDot g (fun s => v j s - o s) * k j r) =
        fun r => ∑ j : Fin n, (β * p j * eucDot g (fun s => v j s - o s)) * k j r := by
      funext r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hRewrite]
    have hTerm : ∀ j, eucNorm (fun r => (β * p j * eucDot g (fun s => v j s - o s)) * k j r) =
        |β * p j * eucDot g (fun s => v j s - o s)| * eucNorm (k j) :=
      fun j => eucNormSmul _ _
    have hCard : ((Finset.univ.erase i₀).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
        Nat.cast_sub hn, Nat.cast_one]
    calc eucNorm (fun r => ∑ j : Fin n, (β * p j * eucDot g (fun s => v j s - o s)) * k j r)
        ≤ ∑ j : Fin n, eucNorm (fun r => (β * p j * eucDot g (fun s => v j s - o s)) * k j r) :=
          eucNormFinsetSumLe _ _
      _ = ∑ j : Fin n, |β * p j * eucDot g (fun s => v j s - o s)| * eucNorm (k j) :=
          Finset.sum_congr rfl fun j _ => hTerm j
      _ = |β * p i₀ * eucDot g (fun s => v i₀ s - o s)| * eucNorm (k i₀) +
          ∑ j ∈ Finset.univ.erase i₀,
            |β * p j * eucDot g (fun s => v j s - o s)| * eucNorm (k j) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      _ ≤ (2 * β * G * V * ((n : ℝ) - 1) * Real.exp (-β * Δ)) * K +
          ∑ _j ∈ Finset.univ.erase i₀, (2 * β * G * V * Real.exp (-β * Δ)) * K := by
          refine add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)
          · exact mul_le_mul hKeyWin (hk i₀) (eucNormNonneg _) (by
              have : (0 : ℝ) ≤ (n : ℝ) - 1 := by
                have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                linarith
              positivity)
          · exact mul_le_mul (hKeyOff j (Finset.mem_erase.mp hj).1) (hk j) (eucNormNonneg _)
              (by positivity)
      _ = (2 * β * G * V * ((n : ℝ) - 1) * Real.exp (-β * Δ)) * K +
          ((Finset.univ.erase i₀).card : ℝ) * ((2 * β * G * V * Real.exp (-β * Δ)) * K) := by
          simp
      _ = 4 * β * G * V * K * ((n : ℝ) - 1) * Real.exp (-β * Δ) := by
          rw [hCard]; ring
  exact ⟨hFwd, hOutDist, hKeyOff, hKeyWin, hQuery⟩

/-- **Single-Step Exponential Gap Retention (`singleWinnerWakeupStepBound`):**
From `Δ_{t+1} ≥ Δ_t - c * exp (-β * Δ_t)` with `β ≥ 0`, `1 + x ≤ exp x` gives
`exp (β * Δ_{t+1}) ≥ exp (β * Δ_t) - β * c` without any ODE approximation. -/
theorem singleWinnerWakeupStepBound {β c Δ₀ Δ₁ : ℝ} (hβ : 0 ≤ β)
    (hstep : Δ₀ - c * Real.exp (-β * Δ₀) ≤ Δ₁) :
    Real.exp (β * Δ₀) - β * c ≤ Real.exp (β * Δ₁) := by
  have h1 : 1 - β * c * Real.exp (-β * Δ₀) ≤ Real.exp (-β * c * Real.exp (-β * Δ₀)) := by
    have := Real.add_one_le_exp (-β * c * Real.exp (-β * Δ₀))
    linarith
  have hpos : 0 < Real.exp (β * Δ₀) := Real.exp_pos _
  have hcancel : Real.exp (β * Δ₀) * Real.exp (-β * Δ₀) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (β * Δ₀) - β * c
      = Real.exp (β * Δ₀) * (1 - β * c * Real.exp (-β * Δ₀)) := by
        have : Real.exp (β * Δ₀) * (β * c * Real.exp (-β * Δ₀)) =
            β * c * (Real.exp (β * Δ₀) * Real.exp (-β * Δ₀)) := by ring
        rw [mul_sub, mul_one, this, hcancel, mul_one]
    _ ≤ Real.exp (β * Δ₀) * Real.exp (-β * c * Real.exp (-β * Δ₀)) :=
        mul_le_mul_of_nonneg_left h1 hpos.le
    _ = Real.exp (β * (Δ₀ - c * Real.exp (-β * Δ₀))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (β * Δ₁) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hstep hβ)

/-- **Discrete GD Wakeup-Time Lower Bound (`singleWinnerDiscreteGDWakeupWall`, T6.2):**
If a single-winner attention gap sequence satisfies `Δ (t + 1) ≥ Δ t - η * β * C * exp (-β * Δ t)`
for every `t < T` (with `β ≥ 0`), then:
1. `exp (β * Δ 0) - T * (η * β^2 * C) ≤ exp (β * Δ T)`.
2. Consequently, whenever `Δ T ≤ 0` (the gap closes) and `η * β^2 * C > 0`, the number of steps
   satisfies `T ≥ (exp (β * Δ 0) - 1) / (η * β^2 * C)`. -/
theorem singleWinnerDiscreteGDWakeupWall {β η C : ℝ} (hβ : 0 ≤ β) (Δ : ℕ → ℝ) (T : ℕ)
    (hsteps : ∀ t, t < T → Δ t - η * β * C * Real.exp (-β * Δ t) ≤ Δ (t + 1)) :
    Real.exp (β * Δ 0) - (T : ℝ) * (η * β ^ 2 * C) ≤ Real.exp (β * Δ T) ∧
    (0 < η * β ^ 2 * C → Δ T ≤ 0 →
      (Real.exp (β * Δ 0) - 1) / (η * β ^ 2 * C) ≤ (T : ℝ)) := by
  have hMain : ∀ k : ℕ, k ≤ T →
      Real.exp (β * Δ 0) - (k : ℝ) * (η * β ^ 2 * C) ≤ Real.exp (β * Δ k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hPrev := ih (Nat.le_of_succ_le hk)
      have hStep := singleWinnerWakeupStepBound (c := η * β * C) hβ (hsteps k hk)
      have hRate : β * (η * β * C) = η * β ^ 2 * C := by ring
      rw [hRate] at hStep
      push_cast
      linarith
  have hT := hMain T le_rfl
  refine ⟨hT, fun hpos hclose => ?_⟩
  have hExpLe : Real.exp (β * Δ T) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hβ hclose)
  rw [div_le_iff₀ hpos]
  linarith

end Dao.Learning.Neural.AttentionAndICL
