import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Observation
import Dao.Core.Meta
import Dao.Analysis.Dynamics.ContractionAndTracking
import Dao.Analysis.Dynamics.DescentAndInvariance
import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Geometry.EuclideanProjection
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Head Nullspace, Superposition, ReLU Kink and LoRA Rank

**Main theorem.** `lowRankHeadNullspaceFiberSplit`: whenever `dHead < dModel`, every linear head projection has a nonzero kernel vector `v`, creating shift invariance and a `FiberSplit` invisible to all `W`-closed certificates.

**Main theorem.** `loraRankDeficiencyFrobLowerBound`: approximating a target operator with singular floor `σMin` on a `k`-dimensional subspace using a rank-`r` update (`r < k`) incurs squared Frobenius error at least `(k - r) * σMin^2`.

Mathlib-backed geometry of Transformer superposition, non-smooth activations, and low-rank
LoRA adaptation over `Dao.Core.Kernel` and `Dao.Analysis.{Geometry,Dynamics}`:

1. **`lowRankHeadNullspaceFiberSplit`** (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]`):
   For `dHead < dModel`, every linear head projection `W : (Fin dModel → ℝ) →ₗ[ℝ] (Fin dHead → ℝ)`
   admits a nontrivial kernel direction `v ≠ 0` (`W v = 0`, `0 < eucSqNorm v`), inducing
   shift invariance `W (x + c • v) = W x`, `FiberSplit W (fun x => x = v)`,
   `FiberSplit W (fun x => 0 < eucDot x v)`, and refuting every `W`-closed certificate and decoder.
2. **`residualWelchFrameInterference`** (refines
   `Dao.Analysis.Geometry.EuclideanProjection.welchFrameLowerBound`):
   Directly instantiates `welchFrameLowerBound` for `1 ≤ d < M` unit
   feature directions in a `d`-dimensional residual stream: Frobenius Gram trace `M^2 / d`,
   distinct-pair squared interference `≥ (M - d) / (d * (M - 1)) > 0`, and coherent dictionary
   interference bounds (`superpose` vs sparse zero-distractor recovery).
3. **`reluNonSmoothKinkWall`** (`@[pillar P4 obstruction]`):
   ReLU `x ↦ max x 0` and biased ReLU squared loss `b ↦ (1 / 2) * (max b 0 - 1)^2` both fail
   differentiability at the kink `0` (left slope `0` vs right slope `1` / `-1`), refuting global
   differentiability / uniform `isDiffGrad` + `isBetaSmooth` across activation kinks.
4. **`loraTangentRankTwoRBound`** (`@[pillar P3 construction]`):
   Every LoRA weight increment `B * A` has rank `≤ r`, every first-order tangent update
   `B * dA + dB * A` has rank `≤ 2 * r`, projected residuals `(1 - P_B) * M * (1 - P_A)` are
   Frobenius-orthogonal to the full tangent space, and `loraRankDeficiencyFrobLowerBound` proves
   that approximating a target operator with singular floor `σ_min` on a `k`-dimensional subspace
   (`r < k`) incurs squared Frobenius residual `≥ (k - r) * σ_min^2`.
5. **`lowRankProbePrefixBlindness` & `loraTangentSignSymmetry`**:
   Constant-velocity nullspace drift `x ↦ x + v` (`v ∈ ker W`) stays invisible to low-rank head
   probes at every horizon (`验 ⊭`, horizon-independent fiber blindness), and LoRA's rank-`2r`
   tangent space is closed under negation, blocking sign entailment (`独 ⊭`).
-/

namespace Dao.Learning.Neural.SuperpositionAndLoRA

open scoped BigOperators RealInnerProductSpace Topology
open Classical
open Matrix
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Dynamics.DescentAndInvariance
open Dao.Analysis.Dynamics.ContractionAndTracking

/-! ## 1. Low-Rank Attention Head Nullspace FiberSplit -/

/-- **Low-Rank Head Nullspace FiberSplit (`lowRankHeadNullspaceFiberSplit`, P1 obstruction):**
refines `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`:
For any `dHead < dModel` and ANY linear head projection
`W : (Fin dModel → ℝ) →ₗ[ℝ] (Fin dHead → ℝ)`:
1. There exists `v ≠ 0` in `LinearMap.ker W` (`W v = 0` and `0 < eucSqNorm v`).
2. `W` is shift-invariant along `v`: `∀ x c, W (x + c • v) = W x`.
3. Both `fun x => x = v` and `fun x => 0 < eucDot x v` suffer `FiberSplit W`.
4. Every `W`-closed certificate (`Dao.Core.Kernel.Observation.agreeRefutesClosedCert`) and every
   `W`-decoder (`fiberSplitRefutesReadsOff`) is refuted on both predicates. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem lowRankHeadNullspaceFiberSplit {dModel dHead : ℕ} (hd : dHead < dModel)
    (W : (Fin dModel → ℝ) →ₗ[ℝ] (Fin dHead → ℝ)) :
    ∃ v : Fin dModel → ℝ,
      v ≠ 0 ∧
      W v = 0 ∧
      0 < eucSqNorm v ∧
      (∀ (x : Fin dModel → ℝ) (c : ℝ), W (x + c • v) = W x) ∧
      FiberSplit (fun x => W x) (fun x => x = v) ∧
      FiberSplit (fun x => W x) (fun x => 0 < eucDot x v) ∧
      (∀ cert : (Fin dModel → ℝ) → Prop, Closed (fun x y => W x = W y) cert →
        ¬ ((∀ x, (x = v) → cert x) ∧ (∀ x, cert x → (x = v))) ∧
        ¬ ((∀ x, 0 < eucDot x v → cert x) ∧ (∀ x, cert x → 0 < eucDot x v))) ∧
      (¬ ∃ dec : (Fin dHead → ℝ) → Prop, ∀ x, (x = v) ↔ dec (W x)) ∧
      (¬ ∃ dec : (Fin dHead → ℝ) → Prop, ∀ x, (0 < eucDot x v) ↔ dec (W x)) := by
  have hRankNull := LinearMap.finrank_range_add_finrank_ker W
  have hDom : Module.finrank ℝ (Fin dModel → ℝ) = dModel := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hCod : Module.finrank ℝ (Fin dHead → ℝ) = dHead := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hRangeLe : Module.finrank ℝ (LinearMap.range W) ≤ dHead :=
    (Submodule.finrank_le (LinearMap.range W)).trans_eq hCod
  have hKerPos : 0 < Module.finrank ℝ (LinearMap.ker W) := by omega
  have hKerNeBot : LinearMap.ker W ≠ ⊥ := by
    intro hBot
    rw [hBot, finrank_bot] at hKerPos
    exact Nat.lt_irrefl 0 hKerPos
  obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  have hWv : W v = 0 := LinearMap.mem_ker.mp hvMem
  have hPosSq : 0 < eucSqNorm v := by
    have hNe0 : eucSqNorm v ≠ 0 := fun h => hvNe ((eucSqNormEqZeroIff v).mp h)
    exact lt_of_le_of_ne (eucSqNormNonneg v) (Ne.symm hNe0)
  have hShift : ∀ (x : Fin dModel → ℝ) (c : ℝ), W (x + c • v) = W x := fun x c => by
    rw [map_add, map_smul, hWv, smul_zero, add_zero]
  have hAgree : W v = W 0 := by rw [hWv, map_zero]
  have hZeroNotEq : (0 : Fin dModel → ℝ) ≠ v := hvNe.symm
  have hZeroNotPos : ¬ (0 < eucDot (0 : Fin dModel → ℝ) v) := by
    simp [eucDot]
  have hSplitEq : FiberSplit (fun x => W x) (fun x => x = v) :=
    ⟨v, 0, hAgree, rfl, hZeroNotEq⟩
  have hSplitPos : FiberSplit (fun x => W x) (fun x => 0 < eucDot x v) :=
    ⟨v, 0, hAgree, hPosSq, hZeroNotPos⟩
  refine ⟨v, hvNe, hWv, hPosSq, hShift, hSplitEq, hSplitPos, ?_,
    fiberSplitRefutesReadsOff hSplitEq, fiberSplitRefutesReadsOff hSplitPos⟩
  intro cert hClosed
  exact ⟨(agreeRefutesClosedCert (Agree := fun x y => W x = W y) (PropU := fun x => x = v)
      hAgree (rfl : v = v) hZeroNotEq cert hClosed).2.2,
    (agreeRefutesClosedCert (Agree := fun x y => W x = W y) (PropU := fun x => 0 < eucDot x v)
      hAgree hPosSq hZeroNotPos cert hClosed).2.2⟩

/-! ## 2. Welch Frame Residual Interference Bound -/

/-- Unit-norm feature dictionary `D : Fin M → (Fin d → ℝ)` with pairwise coherence `≤ μ`. -/
def IsCoherentDictionary {M d : ℕ} (D : Fin M → (Fin d → ℝ)) (μ : ℝ) : Prop :=
  (∀ i : Fin M, eucSqNorm (D i) = 1) ∧
  (∀ i j : Fin M, i ≠ j → |eucDot (D i) (D j)| ≤ μ)

/-- Linear superposition `∑ j, a j • D j` in residual stream `Fin d → ℝ`. -/
def superpose {M d : ℕ} (D : Fin M → (Fin d → ℝ)) (a : Fin M → ℝ) : Fin d → ℝ :=
  ∑ j : Fin M, a j • D j

theorem eucDotSumRight {M d : ℕ} (x : Fin d → ℝ) (v : Fin M → (Fin d → ℝ)) :
    eucDot x (∑ j : Fin M, v j) = ∑ j : Fin M, eucDot x (v j) := by
  unfold eucDot
  have hApp : ∀ i : Fin d, (∑ j : Fin M, v j) i = ∑ j : Fin M, v j i := fun i => by
    simp [Finset.sum_apply]
  calc ∑ i : Fin d, x i * (∑ j : Fin M, v j) i
      = ∑ i : Fin d, x i * ∑ j : Fin M, v j i :=
        Finset.sum_congr rfl fun i _ => by rw [hApp i]
    _ = ∑ i : Fin d, ∑ j : Fin M, x i * v j i :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin M, ∑ i : Fin d, x i * v j i := Finset.sum_comm

theorem eucDotSuperpose {M d : ℕ} (D : Fin M → (Fin d → ℝ)) (a : Fin M → ℝ) (i : Fin M) :
    eucDot (D i) (superpose D a) =
      a i * eucSqNorm (D i) +
        ∑ j ∈ Finset.univ.erase i, a j * eucDot (D i) (D j) := by
  unfold superpose
  rw [eucDotSumRight]
  have hTerm : ∀ j : Fin M, eucDot (D i) (a j • D j) = a j * eucDot (D i) (D j) :=
    fun j => eucDotSmulRight (a j) (D i) (D j)
  rw [Finset.sum_congr rfl fun j _ => hTerm j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rfl

/-- **Residual Welch Frame Interference (`residualWelchFrameInterference`, P1 obstruction):**
refines `Dao.Analysis.Geometry.EuclideanProjection.welchFrameLowerBound`:
1. Directly invokes `Dao.Analysis.Geometry.EuclideanProjection.welchFrameLowerBound` for any `1 ≤ d < M` unit
   vectors `u : Fin M → Fin d → ℝ`:
   `M^2 / d ≤ ∑ i j, (eucDot (u i) (u j))^2`, and some distinct pair `i ≠ j` satisfies
   `((M - d) / (d * (M - 1))) ≤ (eucDot (u i) (u j))^2` with strict floor `> 0`.
2. For that forced pair `(i, j)`, firing feature `j` (`a_j := fun m => if m = j then 1 else 0`)
   induces squared cross-feature readout interference on detector `u i` at least the Welch floor:
   `((M - d) / (d * (M - 1))) ≤ (eucDot (u i) (superpose u a_j) - a_j i)^2`.
3. Under any bounded coherence `IsCoherentDictionary D μ`, linear superposition interference
   is controlled by `μ * ∑_{j ≠ i} |a j|` (exact `0` when all off-target activations vanish). -/
@[pillar P1 obstruction, refines Dao.Analysis.Geometry.EuclideanProjection.welchFrameLowerBound]
theorem residualWelchFrameInterference {M d : ℕ} (hd : 1 ≤ d) (hdM : d < M)
    (u : Fin M → Fin d → ℝ) (hu : ∀ i : Fin M, eucSqNorm (u i) = 1) :
    ((M : ℝ) ^ 2 / (d : ℝ) ≤ ∑ i : Fin M, ∑ j : Fin M, (eucDot (u i) (u j)) ^ 2) ∧
    (0 < ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1))) ∧
    (∃ i j : Fin M, i ≠ j ∧
      ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) ≤ (eucDot (u i) (u j)) ^ 2 ∧
      let a : Fin M → ℝ := fun m => if m = j then 1 else 0
      ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) ≤
        (eucDot (u i) (superpose u a) - a i) ^ 2) ∧
    (∀ (μ : ℝ), IsCoherentDictionary u μ → ∀ (a : Fin M → ℝ) (i : Fin M),
      |eucDot (u i) (superpose u a) - a i| ≤ μ * ∑ j ∈ Finset.univ.erase i, |a j|) ∧
    (∀ (a : Fin M → ℝ) (i : Fin M), (∀ j : Fin M, j ≠ i → a j = 0) →
      eucDot (u i) (superpose u a) = a i) := by
  have hWelch := welchFrameLowerBound hd hdM u hu
  rcases hWelch with ⟨hGram, _, ⟨i, j, hij, hPair⟩, hPos⟩
  refine ⟨hGram, hPos, ⟨i, j, hij, hPair, ?_⟩, ?_, ?_⟩
  · intro a
    have hDot : eucDot (u i) (superpose u a) - a i = eucDot (u i) (u j) := by
      rw [eucDotSuperpose, hu i, mul_one]
      have hAi : a i = 0 := by simp [a, hij]
      have hErase :
          ∑ m ∈ Finset.univ.erase i, a m * eucDot (u i) (u m) = eucDot (u i) (u j) := by
        have hjMem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hjMem]
        have hRest : ∑ m ∈ (Finset.univ.erase i).erase j, a m * eucDot (u i) (u m) = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
          simp [a, hmj]
        rw [hRest, add_zero]
        simp [a]
      linarith [hAi, hErase]
    rwa [hDot]
  · intro μ hCoh a i₀
    have hDec := eucDotSuperpose u a i₀
    rw [hCoh.1 i₀, mul_one] at hDec
    have hDiff : eucDot (u i₀) (superpose u a) - a i₀ =
        ∑ j ∈ Finset.univ.erase i₀, a j * eucDot (u i₀) (u j) := by linarith
    rw [hDiff]
    calc |∑ j ∈ Finset.univ.erase i₀, a j * eucDot (u i₀) (u j)|
        ≤ ∑ j ∈ Finset.univ.erase i₀, |a j * eucDot (u i₀) (u j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, |a j| * |eucDot (u i₀) (u j)| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |a j| * μ := by
          refine Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hCoh.2 i₀ j (Finset.mem_erase.mp hj).1.symm) (abs_nonneg _)
      _ = μ * ∑ j ∈ Finset.univ.erase i₀, |a j| := by rw [← Finset.sum_mul, mul_comm]
  · intro a i₀ hZero
    rw [eucDotSuperpose, hu i₀, mul_one]
    have hRest : ∑ j ∈ Finset.univ.erase i₀, a j * eucDot (u i₀) (u j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hZero j (Finset.mem_erase.mp hj).1, zero_mul]
    linarith

/-! ## 3. ReLU Non-Smooth Kink Wall -/

/-- **ReLU Non-Smooth Kink Wall (`reluNonSmoothKinkWall`, P4 obstruction):**
1. ReLU `fun x : ℝ => max x 0` is NOT differentiable at `0` (right slope `1 ≠ 0` left slope).
2. Biased ReLU squared loss `fun b : ℝ => (1 / 2 : ℝ) * (max b 0 - 1) ^ 2` is NOT
   differentiable at `0` (right slope `-1 ≠ 0` left slope), refuting any global `isDiffGrad` /
   uniform `L`-smoothness certificate over ReLU activation kinks. -/
@[pillar P4 obstruction]
theorem reluNonSmoothKinkWall :
    (¬ DifferentiableAt ℝ (fun x : ℝ => max x 0) 0) ∧
    (¬ DifferentiableAt ℝ (fun b : ℝ => (1 / 2 : ℝ) * (max b 0 - 1) ^ 2) 0) ∧
    (¬ ∃ (g : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      isDiffGrad (fun w : Fin 1 → ℝ => max (w 0) 0) g) := by
  have hNatPlus : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hSeqPlusZero : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
    hNatPlus.inv_tendsto_atTop
  have hSeqPlusWithin :
      Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSeqPlusZero
      (Filter.Eventually.of_forall fun n => ne_of_gt (by positivity))
  have hSeqMinusZero : Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using hSeqPlusZero.neg
  have hSeqMinusWithin :
      Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSeqMinusZero
      (Filter.Eventually.of_forall fun n => neg_ne_zero.mpr (by positivity))
  have hRelu : ¬ DifferentiableAt ℝ (fun x : ℝ => max x 0) 0 := by
    intro hDiff
    have hSlope := hDiff.hasDerivAt.tendsto_slope
    have hRight : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop
        (𝓝 (deriv (fun x : ℝ => max x 0) 0)) := by
      refine (hSlope.comp hSeqPlusWithin).congr fun n => ?_
      have hPos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      simp [slope_def_field, max_eq_left hPos.le, hPos.ne']
    have hLeft : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop
        (𝓝 (deriv (fun x : ℝ => max x 0) 0)) := by
      refine (hSlope.comp hSeqMinusWithin).congr fun n => ?_
      have hNeg : -((n : ℝ) + 1)⁻¹ ≤ (0 : ℝ) := by
        have hPos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      simp [slope_def_field, max_eq_right hNeg]
    have h1 := tendsto_nhds_unique hRight tendsto_const_nhds
    have h0 := tendsto_nhds_unique hLeft tendsto_const_nhds
    linarith
  have hLoss : ¬ DifferentiableAt ℝ (fun b : ℝ => (1 / 2 : ℝ) * (max b 0 - 1) ^ 2) 0 := by
    intro hDiff
    let L : ℝ → ℝ := fun b => (1 / 2 : ℝ) * (max b 0 - 1) ^ 2
    have hSlope := hDiff.hasDerivAt.tendsto_slope
    have hRight : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ - 1)
        Filter.atTop (𝓝 (deriv L 0)) := by
      refine (hSlope.comp hSeqPlusWithin).congr fun n => ?_
      have hPos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      dsimp only [Function.comp_apply]
      rw [slope_def_field, max_eq_left hPos.le, max_self, sub_zero]
      field_simp [hPos.ne']
      ring
    have hRightLim : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ - 1)
        Filter.atTop (𝓝 (-1 : ℝ)) := by
      have hLim := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hSeqPlusZero).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using hLim
    have hLeft : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 (deriv L 0)) := by
      refine (hSlope.comp hSeqMinusWithin).congr fun n => ?_
      have hNeg : -((n : ℝ) + 1)⁻¹ ≤ (0 : ℝ) := by
        have hPos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      simp [slope_def_field, max_eq_right hNeg]
    have hm1 : deriv L 0 = -1 := tendsto_nhds_unique hRight hRightLim
    have h0 : deriv L 0 = 0 := tendsto_nhds_unique hLeft tendsto_const_nhds
    linarith
  have hNoGrad : ¬ ∃ (g : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      isDiffGrad (fun w : Fin 1 → ℝ => max (w 0) 0) g := by
    rintro ⟨g, hg⟩
    have hF0 := hg 0
    let e : ℝ →L[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun t _ => t
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_pi fun _ => continuous_id }
    have hComp : HasFDerivAt ((fun w : Fin 1 → ℝ => max (w 0) 0) ∘ e)
        ((eucDotCLM (g 0)).comp e) 0 :=
      hF0.comp (0 : ℝ) e.hasFDerivAt
    change HasFDerivAt (fun t : ℝ => max t 0) ((eucDotCLM (g 0)).comp e) 0 at hComp
    exact hRelu hComp.differentiableAt
  exact ⟨hRelu, hLoss, hNoGrad⟩

/-! ## 4. LoRA Bilinear Tangent Space & Rank-Deficiency Lower Bound -/

/-- Frobenius inner product `∑ i j, M i j * N i j` on real matrices. -/
def frobDot {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j * N i j

/-- Squared Frobenius norm `frobDot M M`. -/
def frobSqNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  frobDot M M

theorem frobDotAddRight {m n : ℕ} (M N₁ N₂ : Matrix (Fin m) (Fin n) ℝ) :
    frobDot M (N₁ + N₂) = frobDot M N₁ + frobDot M N₂ := by
  unfold frobDot
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem frobDotEqTraceTransposeMul {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    frobDot M N = (Mᵀ * N).trace := by
  unfold frobDot Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobSqNormEqSumRows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobSqNorm M = ∑ i : Fin m, eucSqNorm (fun j => M i j) := by
  rfl

/-- Concrete bilinear LoRA parameterization `(W0, B, A)` with rank `r`. -/
structure LoRAParam (dOut dIn r : ℕ) where
  W0 : Matrix (Fin dOut) (Fin dIn) ℝ
  B  : Matrix (Fin dOut) (Fin r) ℝ
  A  : Matrix (Fin r) (Fin dIn) ℝ

/-- First-order LoRA tangent map `(dB, dA) ↦ B * dA + dB * A`. -/
def loraTangentMap {dOut dIn r : ℕ}
    (B : Matrix (Fin dOut) (Fin r) ℝ) (A : Matrix (Fin r) (Fin dIn) ℝ) :
    (Matrix (Fin dOut) (Fin r) ℝ × Matrix (Fin r) (Fin dIn) ℝ) →ₗ[ℝ]
      Matrix (Fin dOut) (Fin dIn) ℝ where
  toFun v := B * v.2 + v.1 * A
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul,
      smul_add]

theorem matrixRankAddLe {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    (M + N).rank ≤ M.rank + N.rank := by
  have hSub : LinearMap.range (M + N).mulVecLin ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hEq : (M + N).mulVecLin x = M.mulVecLin x + N.mulVecLin x := by simp
    rw [hEq]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self M.mulVecLin x)
      (LinearMap.mem_range_self N.mulVecLin x)
  have hMono := Submodule.finrank_mono hSub
  have hSup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  change Module.finrank ℝ (LinearMap.range (M + N).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range M.mulVecLin) +
      Module.finrank ℝ (LinearMap.range N.mulVecLin)
  omega

/-- Matrix Bessel inequality: for any orthonormal family `v` in `EuclideanSpace ℝ (Fin dIn)`,
`∑ j, eucSqNorm (E.mulVec (WithLp.ofLp (v j))) ≤ frobSqNorm E`. -/
theorem matrixFrobBesselIneq {dOut dIn m : ℕ} (E : Matrix (Fin dOut) (Fin dIn) ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin dIn)) (hv : Orthonormal ℝ v) :
    ∑ j : Fin m, eucSqNorm (E.mulVec (WithLp.ofLp (v j))) ≤ frobSqNorm E := by
  have hRowBessel : ∀ i : Fin dOut,
      ∑ j : Fin m, (E.mulVec (WithLp.ofLp (v j)) i) ^ 2 ≤ eucSqNorm (fun k => E i k) := by
    intro i
    let rowE : EuclideanSpace ℝ (Fin dIn) := WithLp.toLp 2 (fun k => E i k)
    have hInner : ∀ j : Fin m, (E.mulVec (WithLp.ofLp (v j)) i) ^ 2 = ‖⟪v j, rowE⟫‖ ^ 2 := by
      intro j
      have hDot : ⟪v j, rowE⟫ = E.mulVec (WithLp.ofLp (v j)) i := by
        have hEq := toLpInnerEqEucDot (WithLp.ofLp (v j)) (fun k => E i k)
        have hvj : WithLp.toLp 2 (WithLp.ofLp (v j)) = v j := rfl
        rw [hvj] at hEq
        rw [hEq]
        simp only [eucDot, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hDot, Real.norm_eq_abs, sq_abs]
    have hBess := hv.sum_inner_products_le (s := Finset.univ) (x := rowE)
    have hNormSq : ‖rowE‖ ^ 2 = eucSqNorm (fun k => E i k) := by
      rw [eucSpaceNormEqEucNorm, eucNormSq]
    rw [hNormSq] at hBess
    refine le_trans ?_ hBess
    exact le_of_eq (Finset.sum_congr rfl fun j _ => hInner j)
  calc ∑ j : Fin m, eucSqNorm (E.mulVec (WithLp.ofLp (v j)))
      = ∑ j : Fin m, ∑ i : Fin dOut, (E.mulVec (WithLp.ofLp (v j)) i) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [eucSqNorm, eucDot, sq]
    _ = ∑ i : Fin dOut, ∑ j : Fin m, (E.mulVec (WithLp.ofLp (v j)) i) ^ 2 := Finset.sum_comm
    _ ≤ ∑ i : Fin dOut, eucSqNorm (fun k => E i k) := Finset.sum_le_sum fun i _ => hRowBessel i
    _ = frobSqNorm E := (frobSqNormEqSumRows E).symm

/-- **Rank-Deficiency Frobenius Lower Bound (`loraRankDeficiencyFrobLowerBound`):**
If `M` has singular floor `σMin` on a `k`-dimensional subspace `S ⊆ EuclideanSpace ℝ (Fin dIn)`,
then any rank-`≤ r` approximation `ΔW` (in particular `B * A`) leaves squared Frobenius residual
`((k - r : ℕ) : ℝ) * σMin ^ 2 ≤ frobSqNorm (M - ΔW)`. -/
theorem loraRankDeficiencyFrobLowerBound {dOut dIn k r : ℕ}
    (M ΔW : Matrix (Fin dOut) (Fin dIn) ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin dIn))) {σMin : ℝ}
    (hDimS : Module.finrank ℝ S = k)
    (hFloor : ∀ x ∈ S, σMin ^ 2 * ‖x‖ ^ 2 ≤ eucSqNorm (M.mulVec (WithLp.ofLp x)))
    (hRank : ΔW.rank ≤ r) :
    ((k - r : ℕ) : ℝ) * σMin ^ 2 ≤ frobSqNorm (M - ΔW) := by
  let toEuc : (Fin dIn → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin dIn) :=
    (WithLp.linearEquiv 2 ℝ (Fin dIn → ℝ)).symm
  let fEuc : EuclideanSpace ℝ (Fin dIn) →ₗ[ℝ] (Fin dOut → ℝ) :=
    ΔW.mulVecLin.comp toEuc.symm.toLinearMap
  have hRangeEq : LinearMap.range fEuc = LinearMap.range ΔW.mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨toEuc.symm x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨toEuc x, by simp [fEuc]⟩
  have hRangeDim : Module.finrank ℝ (LinearMap.range fEuc) ≤ r := by
    rw [hRangeEq]; exact hRank
  have hRankNull := LinearMap.finrank_range_add_finrank_ker fEuc
  have hTopDim : Module.finrank ℝ (EuclideanSpace ℝ (Fin dIn)) = dIn := by simp
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin dIn)) := LinearMap.ker fEuc ⊓ S
  have hSupInf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker fEuc) S
  have hSupLe : Module.finrank ℝ ↥(LinearMap.ker fEuc ⊔ S) ≤ dIn := by
    have hLe := Submodule.finrank_le (LinearMap.ker fEuc ⊔ S)
    omega
  have hKDim : k - r ≤ Module.finrank ℝ K := by
    change k - r ≤ Module.finrank ℝ ↥(LinearMap.ker fEuc ⊓ S)
    omega
  let bK : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let v : Fin (Module.finrank ℝ K) → EuclideanSpace ℝ (Fin dIn) :=
    fun j => (bK j : EuclideanSpace ℝ (Fin dIn))
  have hvOrtho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hb := (orthonormal_iff_ite.mp bK.orthonormal) i j
    simpa [v] using hb
  have hTerm : ∀ j : Fin (Module.finrank ℝ K),
      σMin ^ 2 ≤ eucSqNorm ((M - ΔW).mulVec (WithLp.ofLp (v j))) := by
    intro j
    have hMem : v j ∈ K := (bK j).property
    have hKer : fEuc (v j) = 0 := LinearMap.mem_ker.mp hMem.1
    have hΔZero : ΔW.mulVec (WithLp.ofLp (v j)) = 0 := by
      simpa [fEuc, toEuc, Matrix.mulVecLin_apply] using hKer
    have hSubEq : (M - ΔW).mulVec (WithLp.ofLp (v j)) = M.mulVec (WithLp.ofLp (v j)) := by
      rw [Matrix.sub_mulVec, hΔZero, sub_zero]
    have hUnit : ‖v j‖ = 1 := hvOrtho.1 j
    have hFl := hFloor (v j) hMem.2
    rw [hUnit, one_pow, mul_one] at hFl
    rwa [hSubEq]
  have hBess := matrixFrobBesselIneq (M - ΔW) v hvOrtho
  have hSumLower :
      ((Module.finrank ℝ K : ℕ) : ℝ) * σMin ^ 2 ≤
        ∑ j : Fin (Module.finrank ℝ K), eucSqNorm ((M - ΔW).mulVec (WithLp.ofLp (v j))) := by
    calc ((Module.finrank ℝ K : ℕ) : ℝ) * σMin ^ 2
        = ∑ _j : Fin (Module.finrank ℝ K), σMin ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j : Fin (Module.finrank ℝ K), eucSqNorm ((M - ΔW).mulVec (WithLp.ofLp (v j))) :=
          Finset.sum_le_sum fun j _ => hTerm j
  have hCastLe : ((k - r : ℕ) : ℝ) ≤ ((Module.finrank ℝ K : ℕ) : ℝ) := Nat.cast_le.mpr hKDim
  have hScaled : ((k - r : ℕ) : ℝ) * σMin ^ 2 ≤ ((Module.finrank ℝ K : ℕ) : ℝ) * σMin ^ 2 :=
    mul_le_mul_of_nonneg_right hCastLe (sq_nonneg σMin)
  exact le_trans (le_trans hScaled hSumLower) hBess

/-- **LoRA Tangent Rank `2r` Bound & Rank-Deficiency Floor (`loraTangentRankTwoRBound`, P3 construction):**
For bilinear LoRA factors `(B, A)` of rank `r`:
1. `(B * A).rank ≤ r`.
2. Every first-order tangent update `V ∈ LinearMap.range (loraTangentMap B A)` satisfies
   `V.rank ≤ 2 * r` (in particular `(B * dA + dB * A).rank ≤ 2 * r`).
3. Any projected residual `(1 - P_B) * M * (1 - P_A)` (`P_Bᵀ = P_B`, `P_Aᵀ = P_A`, `P_B * B = B`,
   `A * P_A = A`) is Frobenius-orthogonal to the full tangent subspace `loraTangentMap B A`.
4. Rank-deficiency Frobenius Bessel floor (`loraRankDeficiencyFrobLowerBound`): approximating any
   operator `M` with singular floor `σMin` on a `k`-dimensional subspace (`r < k`) by `B * A`
   leaves squared Frobenius residual `((k - r : ℕ) : ℝ) * σMin ^ 2 ≤ frobSqNorm (M - B * A)`. -/
@[pillar P3 construction]
theorem loraTangentRankTwoRBound {dOut dIn r : ℕ}
    (B : Matrix (Fin dOut) (Fin r) ℝ) (A : Matrix (Fin r) (Fin dIn) ℝ) :
    (B * A).rank ≤ r ∧
    (∀ V : Matrix (Fin dOut) (Fin dIn) ℝ,
      V ∈ LinearMap.range (loraTangentMap B A) → V.rank ≤ 2 * r) ∧
    (∀ (P_B : Matrix (Fin dOut) (Fin dOut) ℝ) (P_A : Matrix (Fin dIn) (Fin dIn) ℝ),
      P_Bᵀ = P_B → P_Aᵀ = P_A → P_B * B = B → A * P_A = A →
      ∀ (M : Matrix (Fin dOut) (Fin dIn) ℝ) (dB : Matrix (Fin dOut) (Fin r) ℝ)
        (dA : Matrix (Fin r) (Fin dIn) ℝ),
      frobDot ((1 - P_B) * M * (1 - P_A)) (loraTangentMap B A (dB, dA)) = 0) ∧
    (∀ {k : ℕ} (M : Matrix (Fin dOut) (Fin dIn) ℝ)
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin dIn))) {σMin : ℝ},
      Module.finrank ℝ S = k →
      (∀ x ∈ S, σMin ^ 2 * ‖x‖ ^ 2 ≤ eucSqNorm (M.mulVec (WithLp.ofLp x))) →
      ((k - r : ℕ) : ℝ) * σMin ^ 2 ≤ frobSqNorm (M - B * A)) := by
  have hRankBA : (B * A).rank ≤ r :=
    (Matrix.rank_mul_le_left B A).trans (Matrix.rank_le_width B)
  refine ⟨hRankBA, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨⟨dB, dA⟩, rfl⟩ := hV
    change (B * dA + dB * A).rank ≤ 2 * r
    have h1 : (B * dA).rank ≤ r :=
      (Matrix.rank_mul_le_left B dA).trans (Matrix.rank_le_width B)
    have h2 : (dB * A).rank ≤ r :=
      (Matrix.rank_mul_le_right dB A).trans (Matrix.rank_le_height A)
    have hAdd := matrixRankAddLe (B * dA) (dB * A)
    omega
  · intro P_B P_A hPBsym hPAsym hPB hPA M dB dA
    have h1B : (1 - P_B) * B = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPB, sub_self]
    have h1BT : (1 - P_B)ᵀ = 1 - P_B := by rw [Matrix.transpose_sub, Matrix.transpose_one, hPBsym]
    have h1AT : (1 - P_A)ᵀ = 1 - P_A := by rw [Matrix.transpose_sub, Matrix.transpose_one, hPAsym]
    have hA1 : A * (1 - P_A) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPA, sub_self]
    have hTerm1 : frobDot ((1 - P_B) * M * (1 - P_A)) (B * dA) = 0 := by
      rw [frobDotEqTraceTransposeMul]
      have hProd : ((1 - P_B) * M * (1 - P_A))ᵀ * (B * dA) = 0 := by
        calc ((1 - P_B) * M * (1 - P_A))ᵀ * (B * dA)
            = (1 - P_A)ᵀ * Mᵀ * (1 - P_B)ᵀ * (B * dA) := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (1 - P_A) * Mᵀ * ((1 - P_B) * B) * dA := by
              rw [h1AT, h1BT]; simp [Matrix.mul_assoc]
          _ = 0 := by rw [h1B, Matrix.mul_zero, Matrix.zero_mul]
      rw [hProd, Matrix.trace_zero]
    have hTerm2 : frobDot ((1 - P_B) * M * (1 - P_A)) (dB * A) = 0 := by
      rw [frobDotEqTraceTransposeMul]
      have hCyc : (((1 - P_B) * M * (1 - P_A))ᵀ * (dB * A)).trace =
          (A * ((1 - P_B) * M * (1 - P_A))ᵀ * dB).trace := by
        calc (((1 - P_B) * M * (1 - P_A))ᵀ * (dB * A)).trace
            = ((((1 - P_B) * M * (1 - P_A))ᵀ * dB) * A).trace := by rw [← Matrix.mul_assoc]
          _ = (A * (((1 - P_B) * M * (1 - P_A))ᵀ * dB)).trace := Matrix.trace_mul_comm _ _
          _ = (A * ((1 - P_B) * M * (1 - P_A))ᵀ * dB).trace := by rw [← Matrix.mul_assoc]
      have hProd : A * ((1 - P_B) * M * (1 - P_A))ᵀ * dB = 0 := by
        calc A * ((1 - P_B) * M * (1 - P_A))ᵀ * dB
            = (A * (1 - P_A)ᵀ) * Mᵀ * (1 - P_B)ᵀ * dB := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (A * (1 - P_A)) * Mᵀ * (1 - P_B) * dB := by rw [h1AT, h1BT]
          _ = 0 := by rw [hA1, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      rw [hCyc, hProd, Matrix.trace_zero]
    change frobDot ((1 - P_B) * M * (1 - P_A)) (B * dA + dB * A) = 0
    rw [frobDotAddRight, hTerm1, hTerm2, add_zero]
  · intro k M S σMin hDimS hFloor
    exact loraRankDeficiencyFrobLowerBound M (B * A) S hDimS hFloor hRankBA

/-! ## 5. Finite-Horizon & Orientation Boundaries (`验 ⊭`, `独 ⊭`) -/

/-- **Low-Rank Head Probe Prefix Blindness (`lowRankProbePrefixBlindness`, `验 ⊭`):**
Using a nonzero nullspace vector `v ∈ ker W` from `lowRankHeadNullspaceFiberSplit`, compare the
stationary orbit `trSafe t = id^[t] x₀ = x₀` against the constant-velocity nullspace-drift orbit
`trDrift t = (fun x => x + v)^[t] x₀ = x₀ + (t : ℝ) • v`. Both trajectories remain inside the
exact head fiber `{x | W x = W x₀}` for all `t : ℕ`, so their finite-horizon probe prefixes
`i ↦ W (tr i.val)` coincide identically at every horizon `N : ℕ` (horizon-independent nullspace
blindness rather than a `T`-delayed jump). Yet `trDrift` accumulates unbounded linear drift
`eucDot (trDrift t - x₀) v = (t : ℝ) * eucSqNorm v` (`> 0` for all `t ≥ 1`), so every sound
finite-prefix alarm passes `trDrift` and no prefix-closed certificate is both complete and sound. -/
theorem lowRankProbePrefixBlindness {dModel dHead : ℕ} (hd : dHead < dModel)
    (W : (Fin dModel → ℝ) →ₗ[ℝ] (Fin dHead → ℝ)) (x₀ : Fin dModel → ℝ) (N : ℕ) :
    ∃ v : Fin dModel → ℝ,
      v ≠ 0 ∧ W v = 0 ∧ 0 < eucSqNorm v ∧
      let trSafe : ℕ → Fin dModel → ℝ := fun _ => x₀
      let trDrift : ℕ → Fin dModel → ℝ := fun t => (fun x => x + v)^[t] x₀
      let inKerFiber : (ℕ → Fin dModel → ℝ) → Prop := fun tr => ∀ t, W (tr t) = W x₀
      let probePrefix : ℕ → (ℕ → Fin dModel → ℝ) → (Fin (N + 1) → Fin dHead → ℝ) :=
        fun _ tr i => W (tr i.val)
      let noKerDrift : (ℕ → Fin dModel → ℝ) → Prop := fun tr => ∀ t, eucDot (tr t - x₀) v ≤ 0
      (∀ t : ℕ, trDrift t = x₀ + (t : ℝ) • v) ∧
      inKerFiber trSafe ∧ inKerFiber trDrift ∧
      probePrefix N trSafe = probePrefix N trDrift ∧
      (∀ t : ℕ, eucDot (trDrift t - x₀) v = (t : ℝ) * eucSqNorm v) ∧
      (∀ B : ℝ, ∃ t : ℕ, B < eucDot (trDrift t - x₀) v) ∧
      noKerDrift trSafe ∧ ¬ noKerDrift trDrift ∧
      (∀ alarm : (Fin (N + 1) → Fin dHead → ℝ) → Bool,
        Dao.Core.Kernel.FiniteLog.SoundAlarm probePrefix inKerFiber noKerDrift N alarm →
        alarm (probePrefix N trDrift) = false) ∧
      (∀ cert : (ℕ → Fin dModel → ℝ) → Prop,
        Closed (fun a b => probePrefix N a = probePrefix N b) cert →
        ¬ ((∀ tr, inKerFiber tr → noKerDrift tr → cert tr) ∧
           (∀ tr, inKerFiber tr → cert tr → noKerDrift tr))) := by
  obtain ⟨v, hvNe, hWv, hPosSq, hShift, _, _, _, _, _⟩ := lowRankHeadNullspaceFiberSplit hd W
  refine ⟨v, hvNe, hWv, hPosSq, ?_⟩
  dsimp only
  let trSafe : ℕ → Fin dModel → ℝ := fun _ => x₀
  let trDrift : ℕ → Fin dModel → ℝ := fun t => (fun x => x + v)^[t] x₀
  let inKerFiber : (ℕ → Fin dModel → ℝ) → Prop := fun tr => ∀ t, W (tr t) = W x₀
  let probePrefix : ℕ → (ℕ → Fin dModel → ℝ) → (Fin (N + 1) → Fin dHead → ℝ) :=
    fun _ tr i => W (tr i.val)
  let noKerDrift : (ℕ → Fin dModel → ℝ) → Prop := fun tr => ∀ t, eucDot (tr t - x₀) v ≤ 0
  have hDriftEq : ∀ t : ℕ, trDrift t = x₀ + (t : ℝ) • v := by
    intro t
    induction t with
    | zero => simp [trDrift]
    | succ k ih =>
      show (fun x => x + v)^[k + 1] x₀ = x₀ + ((k + 1 : ℕ) : ℝ) • v
      rw [Function.iterate_succ_apply']
      change trDrift k + v = x₀ + ((k + 1 : ℕ) : ℝ) • v
      rw [ih]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  have hAdmSafe : inKerFiber trSafe := fun _ => rfl
  have hAdmDrift : inKerFiber trDrift := fun t => by
    rw [hDriftEq t]
    exact hShift x₀ (t : ℝ)
  have hAgree : probePrefix N trSafe = probePrefix N trDrift := by
    funext i
    exact (hAdmDrift i.val).symm
  have hDotDrift : ∀ t : ℕ, eucDot (trDrift t - x₀) v = (t : ℝ) * eucSqNorm v := by
    intro t
    rw [hDriftEq t, add_sub_cancel_left]
    unfold eucSqNorm
    unfold eucDot
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hUnbounded : ∀ B : ℝ, ∃ t : ℕ, B < eucDot (trDrift t - x₀) v := by
    intro B
    obtain ⟨t, ht⟩ := exists_nat_gt (B / eucSqNorm v)
    refine ⟨t, ?_⟩
    rw [hDotDrift t]
    exact (div_lt_iff₀ hPosSq).mp ht
  have hSafe : noKerDrift trSafe := fun _ => by simp [trSafe, eucDot]
  have hNotSafe : ¬ noKerDrift trDrift := by
    intro hAll
    have h1 := hAll 1
    rw [hDotDrift 1, Nat.cast_one, one_mul] at h1
    linarith
  have hSplit : Dao.Core.Kernel.FiniteLog.PrefixSplit probePrefix inKerFiber noKerDrift N :=
    ⟨trSafe, trDrift, hAdmSafe, hAdmDrift, hAgree, hSafe, hNotSafe⟩
  refine ⟨hDriftEq, hAdmSafe, hAdmDrift, hAgree, hDotDrift, hUnbounded, hSafe, hNotSafe, ?_, ?_⟩
  · intro alarm hSound
    exact Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate hAdmSafe hSafe hAgree alarm hSound
  · intro cert hClosed ⟨hComp, hSound⟩
    exact Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert hSplit cert hClosed ⟨hComp, hSound⟩

/-- **LoRA Tangent Sign Symmetry (`loraTangentSignSymmetry`, `独 ⊭`):**
Both tangent updates `loraTangentMap B A (dB, dA)` and `loraTangentMap B A (-dB, -dA)` belong to
`LinearMap.range (loraTangentMap B A)` and satisfy the rank-`2r` bound from
`loraTangentRankTwoRBound`. The law is therefore genuinely `ParamIndep` over `aligned : Bool`, yet
the two updates have strictly opposite Frobenius alignment against `targetDir`. -/
theorem loraTangentSignSymmetry {dOut dIn r : ℕ}
    (B : Matrix (Fin dOut) (Fin r) ℝ) (A : Matrix (Fin r) (Fin dIn) ℝ)
    (dB : Matrix (Fin dOut) (Fin r) ℝ) (dA : Matrix (Fin r) (Fin dIn) ℝ)
    (targetDir : Matrix (Fin dOut) (Fin dIn) ℝ)
    (hPos : 0 < frobDot (loraTangentMap B A (dB, dA)) targetDir) :
    let upd : Bool → Matrix (Fin dOut) (Fin dIn) ℝ := fun aligned =>
      if aligned then loraTangentMap B A (dB, dA) else loraTangentMap B A (-dB, -dA)
    let LoraTangentLaw : Unit → Bool → Prop := fun _ b =>
      upd b ∈ LinearMap.range (loraTangentMap B A) ∧ (upd b).rank ≤ 2 * r
    ParamIndep LoraTangentLaw ∧
    upd false = -upd true ∧
    frobDot (upd false) targetDir < 0 ∧
    ¬ (∀ (u : Unit) (b : Bool), LoraTangentLaw u b → 0 < frobDot (upd b) targetDir) := by
  intro upd LoraTangentLaw
  have hRank := (loraTangentRankTwoRBound B A).2.1
  have hMemTrue : upd true ∈ LinearMap.range (loraTangentMap B A) := ⟨(dB, dA), rfl⟩
  have hMemFalse : upd false ∈ LinearMap.range (loraTangentMap B A) := ⟨(-dB, -dA), rfl⟩
  have hTrue : LoraTangentLaw () true := ⟨hMemTrue, hRank _ hMemTrue⟩
  have hFalse : LoraTangentLaw () false := ⟨hMemFalse, hRank _ hMemFalse⟩
  have hIndep : ParamIndep LoraTangentLaw := fun _ _ b' _ => by
    cases b'
    · exact hFalse
    · exact hTrue
  have hNeg : upd false = -upd true := by
    change loraTangentMap B A (-dB, -dA) = -loraTangentMap B A (dB, dA)
    exact (loraTangentMap B A).map_neg (dB, dA)
  have hFrobNeg : frobDot (upd false) targetDir < 0 := by
    rw [hNeg]
    have hEq : frobDot (-upd true) targetDir = -frobDot (upd true) targetDir := by
      unfold frobDot
      simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    rw [hEq]
    exact neg_lt_zero.mpr hPos
  exact ⟨hIndep, hNeg, hFrobNeg,
    hIndep.cannotEntail (d := ()) hTrue (v₀ := false) (not_lt.mpr hFrobNeg.le)⟩

end Dao.Learning.Neural.SuperpositionAndLoRA
