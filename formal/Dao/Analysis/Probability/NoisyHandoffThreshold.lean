import Dao.Core.Kernel.FiniteLog
import Dao.Analysis.Probability.Divergences
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Noisy Handoff Thresholds: Serial Chain Contraction, Broadcast Tree Reconstruction, and Deletion Blindness

This module formalizes exact information-retention and collapse thresholds across three discrete
channel topologies over `Dao.Analysis.Probability.Divergences` and `Dao.Core.Kernel.FiniteLog`:

1. **Binary Symmetric Channel (BSC) Exact TV Contraction and Serial Chain Decay:**
   For bit-flip noise `ε ∈ [0, 1 / 2]` (edge retention `θ = 1 - 2 * ε ∈ [0, 1]`), one hop through
   `bscKernel` contracts total variation distance identically by `1 - 2 * ε`, and `L` serial hops
   via `iterKernel` contract total variation identically to `(1 - 2 * ε) ^ L * tvDist P Q`.
   Whenever `0 < ε ≤ 1 / 2`, distinguishability decays exponentially to `0`; at `ε = 1 / 2` and
   depth `L ≥ 1`, all input laws collapse to the identical uniform law, inducing a deterministic
   `Dao.Core.Kernel.FiniteLog.PrefixSplit` on output laws and zero advantage for every randomized
   decoder.
2. **Exact Kesten–Stigum Linear-Estimator SNR Recursion and Broadcast Tree Survival:**
   On a complete `b`-ary broadcast tree of depth `L` constructed from `bscKernel` and independent
   product laws (`treeBroadcastLaw`), the leaf-sum statistic `leafSum` has exact conditional mean
   `± (b * θ) ^ L` (`ksMean`) and exact conditional variance `ksVar` satisfying
   `V_{L+1} = b * (V_L + (1 - θ ^ 2) * μ_L ^ 2)`. Its inverse signal-to-noise ratio
   `varRatio b θ L = V_L / μ_L ^ 2` equals `(1 - θ ^ 2) * ∑_{j < L} (1 / (b * θ ^ 2)) ^ (j + 1)`,
   yielding a sharp threshold at `b * θ ^ 2 = 1`:
   - **Supercritical (`b * θ ^ 2 > 1`, `0 < θ < 1`):** `varRatio b θ L < (1 - θ ^ 2) / (b * θ ^ 2 - 1)`
     uniformly for every depth `L : ℕ`, and via a Cauchy–Schwarz mean-variance total variation
     lower bound (`tvDistLowerBoundOfMeanVar`), the actual leaf-distribution total variation
     distance satisfies `(b * θ ^ 2 - 1) / ((b - 1) * θ ^ 2) < tvDist (law true) (law false)`
     uniformly at every depth `L : ℕ`.
   - **Critical (`b * θ ^ 2 = 1`):** `varRatio b θ L = L * (1 - θ ^ 2)` grows linearly in `L`.
   - **Subcritical (`b * θ ^ 2 < 1`, `0 < θ < 1`):** `varRatio b θ L ≥ (1 - θ ^ 2) / (b * θ ^ 2) ^ L`
     for all `L ≥ 1`, so linear-estimator SNR `ksSnr b θ L ≤ (b * θ ^ 2) ^ L / (1 - θ ^ 2)` decays
     exponentially in `L`.
   - **Sharp witness (`b = 2`):** compares `θ = 1 / 2` (`b * θ ^ 2 = 1 / 2 < 1`) against
     `θ = 3 / 4` (`b * θ ^ 2 = 9 / 8 > 1`, uniform `varRatio < 7 / 2` and leaf `tvDist > 2 / 9`).
3. **Deletion-Channel Indistinguishability Witness:**
   Under single-symbol deletion (`deleteAtPos`), the distinct binary words `[true, false]` and
   `[false, true]` both emit `[true]` (and symmetrically `[false]`), producing an explicit
   `Dao.Core.Kernel.FiniteLog.PrefixSplit` at every prefix horizon `T` that blinds every
   deterministic `Dao.Core.Kernel.FiniteLog.SoundAlarm` and refutes
   `Dao.Core.Kernel.FiniteLog.ExactPrefixCert`. Under uniform random single-symbol deletion
   (`uniformSingleDeletionKernel`), both words induce the exact same output law (`tvDist = 0`).

**Main theorem.** `bscTvContractionExact`: one binary symmetric channel hop with flip rate
`ε ∈ [0, 1 / 2]` contracts total variation distance identically by `1 - 2 * ε`.

**Main theorem.** `serialChainTvDecay`: an `L`-hop binary symmetric serial chain contracts total
variation distance identically to `(1 - 2 * ε) ^ L * tvDist P Q` (with exponential extinction in
`serialChainExponentialExtinction` for `0 < ε ≤ 1 / 2` and complete `PrefixSplit` collapse in
`serialChainHalfNoiseCollapse` and `serialChainHalfNoisePrefixSplit` at `ε = 1 / 2` for `L ≥ 1`).

**Main theorem.** `kestenStigumSnrRecursion`: realizes the exact conditional mean and variance
recursion of `leafSum` on a `b`-ary broadcast tree, proves its exact geometric-sum and closed-form
`varRatio`, separates supercritical uniform `varRatio` boundedness and uniform positive
leaf-distribution total variation distance at `b * θ ^ 2 > 1` from critical linear growth at
`b * θ ^ 2 = 1` and subcritical exponential `ksSnr` decay (converging to `0`) at `b * θ ^ 2 < 1`.

**Main theorem.** `kestenStigumSharpWitness`: on the binary broadcast tree (`b = 2`), contrasts
subcritical `θ = 1 / 2` (`ksSnr ≤ (4 / 3) * (1 / 2) ^ L ≤ 4 * (1 / 2) ^ L`) with supercritical
`θ = 3 / 4` (`varRatio < 7 / 2` and actual leaf `tvDist > 2 / 9` uniformly for every depth `L`).

**Main theorem.** `deletionChannelPrefixSplit`: single-symbol deletion maps `[true, false]` and
`[false, true]` to the same output `[true]`, yielding an explicit `PrefixSplit` at every horizon
`T` that blinds every deterministic `SoundAlarm` and refutes `ExactPrefixCert`.

**Source -> Transformation -> Cost ledger:**
- **Source:** Initial root bit distinction (`diracDist true` vs. `diracDist false`, `tvDist = 1`),
  per-edge noise `ε ∈ [0, 1 / 2]` (`θ = 1 - 2 * ε`), branching fanout `b : ℕ`, or single-symbol
  deletion index `idx`.
- **Transformation:** Serial Markov composition `iterKernel (bscKernel ε ...)` along a chain,
  `b`-fold independent branching `piProdDist` composed with `bscKernel` along a depth-`L` tree,
  or positional erasure `deleteAtPos`.
- **Cost:** Along a serial chain (`b = 1`), no redundancy is added and total variation pays the
  exact multiplicative loss `(1 - 2 * ε) ^ L` per hop. On a `b`-ary broadcast tree, surviving
  across unbounded depth requires exponential leaf count `b ^ L` with fanout exceeding the noise
  threshold `b * θ ^ 2 > 1`; below it, the linear leaf-sum estimator loses SNR exponentially.
  Under deletion, erasing index positions destroys order information even after a single erasure.

**Honest scope.** For `b = 1` serial chains, `serialChainTvDecay` proves exact total-variation
extinction against all decoders. For `b ≥ 2` trees in the supercritical regime `b * θ ^ 2 > 1`,
`supercriticalTreeTvLowerBound` proves uniform positive total variation distance for the true
leaf distribution at all depths. In the subcritical regime `b * θ ^ 2 < 1` (and critical
`b * θ ^ 2 = 1`), this module proves SNR decay specifically for the linear leaf-sum estimator
`leafSum`; it does not formalize the Evans–Kenyon–Peres–Schulman converse that all nonlinear
decoders fail on symmetric binary trees when `b * θ ^ 2 ≤ 1`. Likewise, the deletion section
establishes exact single-deletion indistinguishability on length-2 words rather than asymptotic
multi-trace reconstruction sample complexity.
-/

namespace Dao.Analysis.Probability.NoisyHandoffThreshold

open scoped BigOperators
open Classical
open Dao.Core.Kernel.FiniteLog
open Dao.Analysis.Probability.Divergences

/-! ## 1. Binary Symmetric Channel Exact TV Contraction & Serial Chain Decay -/

section SerialChain

/-- Total variation distance on `Bool` equals the absolute difference of `true` weights. -/
theorem tvDistBoolEqAbs (P Q : FinDist Bool) :
    tvDist P Q = |P.w true - Q.w true| := by
  have hP : P.w true + P.w false = 1 := by
    simpa [Fintype.sum_bool] using P.sumEqOne
  have hQ : Q.w true + Q.w false = 1 := by
    simpa [Fintype.sum_bool] using Q.sumEqOne
  have hFalse : P.w false - Q.w false = -(P.w true - Q.w true) := by linarith
  unfold tvDist
  rw [Fintype.sum_bool, hFalse, abs_neg]
  ring

/-- Binary symmetric channel kernel on `Bool` with bit-flip probability `ε ∈ [0, 1 / 2]`
and retention `θ = 1 - 2 * ε ∈ [0, 1]`. -/
def bscKernel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) : FinKernel Bool Bool :=
  fun a =>
    { w := fun b => if b = a then 1 - ε else ε
      nonneg := fun b => by split_ifs <;> linarith
      sumEqOne := by
        rw [Fintype.sum_bool]
        cases a <;> simp }

/-- Output weight on `true` after one `bscKernel` hop is `(1 - 2 * ε) * P.w true + ε`. -/
theorem pushKernelBscTrue {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (P : FinDist Bool) :
    (pushKernel (bscKernel ε hε0 hε1) P).w true = (1 - 2 * ε) * P.w true + ε := by
  have hP : P.w true + P.w false = 1 := by
    simpa [Fintype.sum_bool] using P.sumEqOne
  have hF : P.w false = 1 - P.w true := by linarith
  dsimp only [pushKernel, bscKernel]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.true_eq_false]
  rw [hF]
  ring

/-- **Exact BSC Total-Variation Contraction (`bscTvContractionExact`):**
one hop through `bscKernel ε` (`0 ≤ ε ≤ 1 / 2`) contracts total variation distance identically
by the retention factor `1 - 2 * ε`. -/
theorem bscTvContractionExact {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (P Q : FinDist Bool) :
    tvDist (pushKernel (bscKernel ε hε0 hε1) P) (pushKernel (bscKernel ε hε0 hε1) Q) =
      (1 - 2 * ε) * tvDist P Q := by
  rw [tvDistBoolEqAbs, tvDistBoolEqAbs, pushKernelBscTrue, pushKernelBscTrue]
  have hSub :
      ((1 - 2 * ε) * P.w true + ε) - ((1 - 2 * ε) * Q.w true + ε) =
        (1 - 2 * ε) * (P.w true - Q.w true) := by ring
  rw [hSub, abs_mul, abs_of_nonneg (by linarith)]

/-- **Serial Chain Exact TV Decay (`serialChainTvDecay`):**
`L` composed hops of `bscKernel ε` contract total variation distance identically to
`(1 - 2 * ε) ^ L * tvDist P Q`. -/
theorem serialChainTvDecay {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (L : ℕ) (P Q : FinDist Bool) :
    tvDist (iterKernel (bscKernel ε hε0 hε1) L P) (iterKernel (bscKernel ε hε0 hε1) L Q) =
      (1 - 2 * ε) ^ L * tvDist P Q := by
  induction L with
  | zero =>
    simp [iterKernel]
  | succ L ih =>
    dsimp only [iterKernel]
    rw [bscTvContractionExact hε0 hε1, ih, pow_succ']
    ring

/-- Every randomized decoder applied after `L` serial BSC hops has distinguishing advantage
bounded by `(1 - 2 * ε) ^ L * tvDist P Q`. -/
theorem serialChainDecoderAdvantageLe {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (L : ℕ) (P Q : FinDist Bool) (dec : FinKernel Bool Bool) :
    |(pushKernel dec (iterKernel (bscKernel ε hε0 hε1) L P)).w true -
      (pushKernel dec (iterKernel (bscKernel ε hε0 hε1) L Q)).w true| ≤
      (1 - 2 * ε) ^ L * tvDist P Q := by
  rw [← tvDistBoolEqAbs, ← serialChainTvDecay hε0 hε1 L P Q]
  exact tvDistDpi dec _ _

/-- Exponential extinction along a noisy serial chain: whenever `0 < ε ≤ 1 / 2`, for every
target tolerance `δ > 0`, there exists a depth `L₀` beyond which every pair of input laws has
output total variation distance strictly below `δ`. -/
theorem serialChainExponentialExtinction {ε : ℝ} (hεPos : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ P Q : FinDist Bool,
      tvDist (iterKernel (bscKernel ε hεPos.le hε1) L P)
        (iterKernel (bscKernel ε hεPos.le hε1) L Q) < δ := by
  have hθ0 : 0 ≤ 1 - 2 * ε := by linarith
  have hθ1 : 1 - 2 * ε < 1 := by linarith
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one hδ hθ1
  refine ⟨L₀, fun L hLL₀ P Q => ?_⟩
  rw [serialChainTvDecay hεPos.le hε1 L P Q]
  have hPowLe : (1 - 2 * ε) ^ L ≤ (1 - 2 * ε) ^ L₀ :=
    pow_le_pow_of_le_one hθ0 hθ1.le hLL₀
  have hTvLe : tvDist P Q ≤ 1 := tvDistLeOne P Q
  have hMul : (1 - 2 * ε) ^ L * tvDist P Q ≤ (1 - 2 * ε) ^ L₀ * 1 :=
    mul_le_mul hPowLe hTvLe (tvDistNonneg P Q) (pow_nonneg hθ0 L₀)
  linarith

/-- Complete one-hop collapse at `ε = 1 / 2`: for every depth `L ≥ 1`, any two input laws map
to the identical output law (`tvDist = 0`). -/
theorem serialChainHalfNoiseCollapse {L : ℕ} (hL : 1 ≤ L) (P Q : FinDist Bool) :
    tvDist (iterKernel (bscKernel (1 / 2) (by norm_num) (by norm_num)) L P)
      (iterKernel (bscKernel (1 / 2) (by norm_num) (by norm_num)) L Q) = 0 ∧
    iterKernel (bscKernel (1 / 2) (by norm_num) (by norm_num)) L P =
      iterKernel (bscKernel (1 / 2) (by norm_num) (by norm_num)) L Q := by
  have hTv :
      tvDist (iterKernel (bscKernel (1 / 2) (by norm_num) (by norm_num)) L P)
        (iterKernel (bscKernel (1 / 2) (by norm_num) (by norm_num)) L Q) = 0 := by
    rw [serialChainTvDecay (by norm_num) (by norm_num) L P Q]
    have hZero : (1 - 2 * (1 / 2 : ℝ)) ^ L = 0 := by
      have hSub : (1 - 2 * (1 / 2 : ℝ)) = 0 := by norm_num
      rw [hSub, zero_pow (Nat.one_le_iff_ne_zero.mp hL)]
    rw [hZero, zero_mul]
  exact ⟨hTv, (tvDistEqZeroIff _ _).mp hTv⟩

/-- At `ε = 1 / 2`, observing the output law after `T + 1` serial hops yields an explicit
`FiniteLog.PrefixSplit` between `diracDist true` and `diracDist false`, blinding every
deterministic `SoundAlarm` and refuting `ExactPrefixCert` on the root law. -/
theorem serialChainHalfNoisePrefixSplit (T : ℕ) :
    let readout : ℕ → FinDist Bool → FinDist Bool :=
      fun n P => iterKernel (bscKernel (1 / 2) (by norm_num) (by norm_num)) (n + 1) P
    let target : FinDist Bool → Prop := fun P => P = diracDist true
    PrefixSplit readout (fun _ => True) target T ∧
    (∀ alarm : FinDist Bool → Bool,
      SoundAlarm readout (fun _ => True) target T alarm →
        ∃ b : FinDist Bool, ¬ target b ∧ alarm (readout T b) = false) ∧
    ¬ ExactPrefixCert readout (fun _ => True) target T := by
  intro readout target
  have hNe : diracDist false ≠ diracDist true := by
    intro hEq
    have hW := congrArg (fun μ : FinDist Bool => μ.w true) hEq
    simp [diracDist] at hW
  have hEqOut : readout T (diracDist true) = readout T (diracDist false) :=
    (serialChainHalfNoiseCollapse (Nat.succ_le_succ (Nat.zero_le T))
      (diracDist true) (diracDist false)).2
  have hSplit : PrefixSplit readout (fun _ => True) target T :=
    ⟨diracDist true, diracDist false, trivial, trivial, hEqOut, rfl, hNe⟩
  refine ⟨hSplit, ?_, splitRefutesExactCert hSplit⟩
  intro alarm hSound
  obtain ⟨b, _, hBad, hSilent⟩ := splitPassesBad hSplit alarm hSound
  exact ⟨b, hBad, hSilent⟩

end SerialChain

/-! ## 2. Finite Expectation, Variance, Independent Products, and Cauchy–Schwarz TV Lower Bound -/

section MomentsAndProducts

/-- Expectation `E_μ[f]` of a real-valued observable `f` under a finite distribution `μ`. -/
noncomputable def finExpect {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ a : α, μ.w a * f a

/-- Variance `Var_μ(f) = E_μ[(f - E_μ[f])^2]` under a finite distribution `μ`. -/
noncomputable def finVar {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ a : α, μ.w a * (f a - finExpect μ f) ^ 2

theorem finExpectAdd {α : Type*} [Fintype α] (μ : FinDist α) (f g : α → ℝ) :
    finExpect μ (fun a => f a + g a) = finExpect μ f + finExpect μ g := by
  unfold finExpect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

theorem finExpectConst {α : Type*} [Fintype α] (μ : FinDist α) (c : ℝ) :
    finExpect μ (fun _ => c) = c := by
  unfold finExpect
  rw [← Finset.sum_mul, μ.sumEqOne, one_mul]

theorem finExpectDirac {α : Type*} [Fintype α] (a₀ : α) (f : α → ℝ) :
    finExpect (diracDist a₀) f = f a₀ := by
  unfold finExpect diracDist
  simp

theorem finExpectPushKernel {α β : Type*} [Fintype α] [Fintype β]
    (K : FinKernel α β) (μ : FinDist α) (f : β → ℝ) :
    finExpect (pushKernel K μ) f = ∑ a : α, μ.w a * finExpect (K a) f := by
  unfold finExpect pushKernel
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

theorem finVarEqSecondMomentSubSq {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) :
    finVar μ f = finExpect μ (fun a => (f a) ^ 2) - (finExpect μ f) ^ 2 := by
  let m : ℝ := finExpect μ f
  change ∑ a : α, μ.w a * (f a - m) ^ 2 = (∑ a : α, μ.w a * (f a) ^ 2) - m ^ 2
  have hTerm : ∀ a : α,
      μ.w a * (f a - m) ^ 2 = μ.w a * (f a) ^ 2 - 2 * m * (μ.w a * f a) + m ^ 2 * μ.w a :=
    fun a => by ring
  rw [Finset.sum_congr rfl fun a _ => hTerm a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, μ.sumEqOne]
  have hm : ∑ a : α, μ.w a * f a = m := rfl
  rw [hm]
  ring

theorem finVarDirac {α : Type*} [Fintype α] (a₀ : α) (f : α → ℝ) :
    finVar (diracDist a₀) f = 0 := by
  rw [finVarEqSecondMomentSubSq, finExpectDirac, finExpectDirac, sub_self]

/-- **Mean-Variance Cauchy–Schwarz TV Lower Bound (`tvDistLowerBoundOfMeanVar`):**
if a real statistic `f` has opposite conditional means `±μ` and equal conditional variances `V`
under distributions `P` and `Q`, then `μ ^ 2 / (V + μ ^ 2) ≤ tvDist P Q`. -/
theorem tvDistLowerBoundOfMeanVar {α : Type*} [Fintype α]
    (P Q : FinDist α) (f : α → ℝ) {μ V : ℝ}
    (hEP : finExpect P f = μ) (hEQ : finExpect Q f = -μ)
    (hVP : finVar P f = V) (hVQ : finVar Q f = V)
    (hDenPos : 0 < V + μ ^ 2) :
    μ ^ 2 / (V + μ ^ 2) ≤ tvDist P Q := by
  have hDiff : 2 * μ = ∑ a : α, f a * (P.w a - Q.w a) := by
    have hSub : finExpect P f - finExpect Q f = ∑ a : α, f a * (P.w a - Q.w a) := by
      unfold finExpect
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  let u : α → ℝ := fun a => |f a| * Real.sqrt |P.w a - Q.w a|
  let v : α → ℝ := fun a => Real.sqrt |P.w a - Q.w a|
  have hUV : ∀ a : α, u a * v a = |f a * (P.w a - Q.w a)| := fun a => by
    dsimp only [u, v]
    rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul]
  have hAbsLe : |2 * μ| ≤ ∑ a : α, u a * v a := by
    calc |2 * μ|
        = |∑ a : α, f a * (P.w a - Q.w a)| := by rw [hDiff]
      _ ≤ ∑ a : α, |f a * (P.w a - Q.w a)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, u a * v a := Finset.sum_congr rfl fun a _ => (hUV a).symm
  have hSqLe : (2 * μ) ^ 2 ≤ (∑ a : α, u a ^ 2) * (∑ a : α, v a ^ 2) := by
    have h1 : (2 * μ) ^ 2 ≤ (∑ a : α, u a * v a) ^ 2 := by
      rw [← sq_abs (2 * μ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hAbsLe 2
    exact h1.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)
  have hEP2 : finExpect P (fun a => (f a) ^ 2) = V + μ ^ 2 := by
    have h := finVarEqSecondMomentSubSq P f
    rw [hVP, hEP] at h
    linarith
  have hEQ2 : finExpect Q (fun a => (f a) ^ 2) = V + μ ^ 2 := by
    have h := finVarEqSecondMomentSubSq Q f
    rw [hVQ, hEQ] at h
    linarith
  have hSumU : ∑ a : α, u a ^ 2 ≤ 2 * (V + μ ^ 2) := by
    calc ∑ a : α, u a ^ 2
        = ∑ a : α, (f a) ^ 2 * |P.w a - Q.w a| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [u]
          rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
      _ ≤ ∑ a : α, (f a) ^ 2 * (P.w a + Q.w a) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg (f a))
          have hAbs := abs_sub (P.w a) (Q.w a)
          rw [abs_of_nonneg (P.nonneg a), abs_of_nonneg (Q.nonneg a)] at hAbs
          exact hAbs
      _ = finExpect P (fun a => (f a) ^ 2) + finExpect Q (fun a => (f a) ^ 2) := by
          unfold finExpect
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = 2 * (V + μ ^ 2) := by linarith
  have hSumV : ∑ a : α, v a ^ 2 = 2 * tvDist P Q := by
    have hEq : ∑ a : α, v a ^ 2 = ∑ a : α, |P.w a - Q.w a| :=
      Finset.sum_congr rfl fun a _ => Real.sq_sqrt (abs_nonneg _)
    rw [hEq]
    unfold tvDist
    ring
  have hBound : (2 * μ) ^ 2 ≤ (2 * (V + μ ^ 2)) * (2 * tvDist P Q) := by
    calc (2 * μ) ^ 2
        ≤ (∑ a : α, u a ^ 2) * (∑ a : α, v a ^ 2) := hSqLe
      _ = (∑ a : α, u a ^ 2) * (2 * tvDist P Q) := by rw [hSumV]
      _ ≤ (2 * (V + μ ^ 2)) * (2 * tvDist P Q) :=
          mul_le_mul_of_nonneg_right hSumU (mul_nonneg (by norm_num) (tvDistNonneg P Q))
  rw [div_le_iff₀ hDenPos]
  linarith

/-- Independent `b`-fold product distribution `μ^{⊗ b}` on `Fin b → α`. -/
noncomputable def piProdDist {α : Type*} [Fintype α] (b : ℕ) (μ : FinDist α) :
    FinDist (Fin b → α) where
  w x := ∏ i : Fin b, μ.w (x i)
  nonneg x := Finset.prod_nonneg fun i _ => μ.nonneg (x i)
  sumEqOne := by
    rw [← Fintype.prod_sum (fun (_ : Fin b) (a : α) => μ.w a)]
    simp [μ.sumEqOne]

/-- Marginal expectation of a single coordinate under `piProdDist b μ`. -/
theorem finExpectPiProdCoord {α : Type*} [Fintype α] (b : ℕ) (μ : FinDist α)
    (g : α → ℝ) (i : Fin b) :
    finExpect (piProdDist b μ) (fun x => g (x i)) = finExpect μ g := by
  let h : Fin b → α → ℝ := fun j a => if j = i then μ.w a * g a else μ.w a
  have hProdSum :
      ∏ j : Fin b, ∑ a : α, h j a = ∑ x : Fin b → α, ∏ j : Fin b, h j (x j) :=
    Fintype.prod_sum h
  have hLhs : ∏ j : Fin b, ∑ a : α, h j a = finExpect μ g := by
    rw [Finset.prod_eq_single i]
    · simp [h, finExpect]
    · intro j _ hne
      simp [h, hne, μ.sumEqOne]
    · intro hMem
      exact absurd (Finset.mem_univ i) hMem
  have hRhs :
      ∑ x : Fin b → α, ∏ j : Fin b, h j (x j) =
        finExpect (piProdDist b μ) (fun x => g (x i)) := by
    unfold finExpect piProdDist
    refine Finset.sum_congr rfl fun x _ => ?_
    have hFactor :
        ∀ j : Fin b, h j (x j) = μ.w (x j) * (if j = i then g (x j) else 1) := fun j => by
      dsimp only [h]
      split_ifs <;> ring
    simp_rw [hFactor, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hne
      simp [hne]
    · intro hMem
      exact absurd (Finset.mem_univ i) hMem
  linarith

/-- Product expectation of two distinct coordinates under `piProdDist b μ` factors. -/
theorem finExpectPiProdPair {α : Type*} [Fintype α] (b : ℕ) (μ : FinDist α)
    (g : α → ℝ) {i j : Fin b} (hij : i ≠ j) :
    finExpect (piProdDist b μ) (fun x => g (x i) * g (x j)) =
      finExpect μ g * finExpect μ g := by
  let h : Fin b → α → ℝ := fun k a => if k = i ∨ k = j then μ.w a * g a else μ.w a
  have hProdSum :
      ∏ k : Fin b, ∑ a : α, h k a = ∑ x : Fin b → α, ∏ k : Fin b, h k (x k) :=
    Fintype.prod_sum h
  have hLhs : ∏ k : Fin b, ∑ a : α, h k a = finExpect μ g * finExpect μ g := by
    have hSplit :
        ∏ k : Fin b, ∑ a : α, h k a =
          ∏ k ∈ ({i, j} : Finset (Fin b)), ∑ a : α, h k a := by
      refine (Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      have hki : k ≠ i := fun e => hk (by simp [e])
      have hkj : k ≠ j := fun e => hk (by simp [e])
      simp [h, hki, hkj, μ.sumEqOne]
    rw [hSplit, Finset.prod_pair hij]
    simp [h, finExpect]
  have hRhs :
      ∑ x : Fin b → α, ∏ k : Fin b, h k (x k) =
        finExpect (piProdDist b μ) (fun x => g (x i) * g (x j)) := by
    unfold finExpect piProdDist
    refine Finset.sum_congr rfl fun x _ => ?_
    have hFactor :
        ∀ k : Fin b, h k (x k) = μ.w (x k) * (if k = i ∨ k = j then g (x k) else 1) := fun k => by
      dsimp only [h]
      split_ifs <;> ring
    simp_rw [hFactor, Finset.prod_mul_distrib]
    congr 1
    have hSplit :
        ∏ k : Fin b, (if k = i ∨ k = j then g (x k) else 1) =
          ∏ k ∈ ({i, j} : Finset (Fin b)), (if k = i ∨ k = j then g (x k) else 1) := by
      refine (Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      have hki : k ≠ i := fun e => hk (by simp [e])
      have hkj : k ≠ j := fun e => hk (by simp [e])
      simp [hki, hkj]
    rw [hSplit, Finset.prod_pair hij]
    simp
  linarith

/-- Expectation of the coordinate sum under `piProdDist b μ` equals `b * finExpect μ g`. -/
theorem finExpectPiProdSum {α : Type*} [Fintype α] (b : ℕ) (μ : FinDist α) (g : α → ℝ) :
    finExpect (piProdDist b μ) (fun x => ∑ i : Fin b, g (x i)) = (b : ℝ) * finExpect μ g := by
  change (∑ x : Fin b → α, (piProdDist b μ).w x * ∑ i : Fin b, g (x i)) = (b : ℝ) * finExpect μ g
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hTerm : ∀ i : Fin b, ∑ x : Fin b → α, (piProdDist b μ).w x * g (x i) = finExpect μ g :=
    fun i => finExpectPiProdCoord b μ g i
  rw [Finset.sum_congr rfl fun i _ => hTerm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Variance of the coordinate sum under `piProdDist b μ` equals `b * finVar μ g`. -/
theorem finVarPiProdSum {α : Type*} [Fintype α] (b : ℕ) (μ : FinDist α) (g : α → ℝ) :
    finVar (piProdDist b μ) (fun x => ∑ i : Fin b, g (x i)) = (b : ℝ) * finVar μ g := by
  let m : ℝ := finExpect μ g
  let c : α → ℝ := fun a => g a - m
  have hEc : finExpect μ c = 0 := by
    have h : finExpect μ (fun a => g a + (-m)) = finExpect μ g + (-m) := by
      rw [finExpectAdd, finExpectConst]
    have hEq : finExpect μ c = finExpect μ (fun a => g a + (-m)) :=
      Finset.sum_congr rfl fun a _ => by dsimp only [c]; ring
    linarith
  have hDiff : ∀ x : Fin b → α,
      (∑ i : Fin b, g (x i)) - finExpect (piProdDist b μ) (fun y => ∑ i : Fin b, g (y i)) =
        ∑ i : Fin b, c (x i) := fun x => by
    rw [finExpectPiProdSum]
    dsimp only [c, m]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hVarC : finVar (piProdDist b μ) (fun x => ∑ i : Fin b, g (x i)) =
      ∑ i : Fin b, ∑ j : Fin b, finExpect (piProdDist b μ) (fun x => c (x i) * c (x j)) := by
    unfold finVar
    simp_rw [hDiff, sq, Finset.sum_mul, Finset.mul_sum]
    unfold finExpect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hVarC]
  have hInner : ∀ i : Fin b,
      ∑ j : Fin b, finExpect (piProdDist b μ) (fun x => c (x i) * c (x j)) = finVar μ g := by
    intro i
    rw [Finset.sum_eq_single i]
    · have hSq :
          finExpect (piProdDist b μ) (fun x => c (x i) * c (x i)) =
            finExpect μ (fun a => c a * c a) :=
        finExpectPiProdCoord b μ (fun a => c a * c a) i
      rw [hSq]
      unfold finExpect finVar
      refine Finset.sum_congr rfl fun a _ => by dsimp only [c, m]; ring
    · intro j _ hji
      rw [finExpectPiProdPair b μ c (Ne.symm hji), hEc, mul_zero]
    · intro hMem
      exact absurd (Finset.mem_univ i) hMem
  rw [Finset.sum_congr rfl fun i _ => hInner i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end MomentsAndProducts

/-! ## 3. Exact Kesten–Stigum Recursion & `b`-ary Broadcast Tree Reconstruction -/

section KestenStigum

/-- Leaf-spin configurations of a complete `b`-ary tree of depth `L`:
a single `Bool` at depth `0`, and a `b`-tuple of depth-`L` leaf configurations at depth `L + 1`. -/
def TreeLeaves (b : ℕ) : ℕ → Type
  | 0 => Bool
  | L + 1 => Fin b → TreeLeaves b L

/-- Finite-type instance for `TreeLeaves b L`. -/
instance treeLeavesFintype (b : ℕ) : ∀ L : ℕ, Fintype (TreeLeaves b L)
  | 0 => inferInstanceAs (Fintype Bool)
  | L + 1 => @Pi.instFintype (Fin b) (fun _ => TreeLeaves b L) _ _ (fun _ => treeLeavesFintype b L)

/-- Leaf-sum statistic `S_L = ∑_{leaf v} X_v` with spins `true ↦ +1`, `false ↦ -1`. -/
def leafSum (b : ℕ) : ∀ L : ℕ, TreeLeaves b L → ℝ
  | 0, x => match (x : Bool) with | true => 1 | false => -1
  | L + 1, x => ∑ i : Fin b, leafSum b L (x i)

/-- Complete `b`-ary broadcast tree Markov kernel from root spin `Bool` to depth-`L` leaf
configurations, where each edge applies an independent `bscKernel ε`. -/
noncomputable def treeBroadcastLaw (b : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ∀ L : ℕ, FinKernel Bool (TreeLeaves b L)
  | 0 => fun root => diracDist root
  | L + 1 => fun root =>
      piProdDist b (pushKernel (treeBroadcastLaw b ε hε0 hε1 L) (bscKernel ε hε0 hε1 root))

/-- Conditional mean of the leaf-sum statistic on a `b`-ary broadcast tree of depth `L`
with per-edge retention `θ` under root spin `true`: `μ_L = (b * θ) ^ L`. -/
def ksMean (b : ℕ) (θ : ℝ) (L : ℕ) : ℝ :=
  ((b : ℝ) * θ) ^ L

/-- Exact conditional variance recursion for the leaf-sum statistic on a `b`-ary broadcast tree:
`V_0 = 0`, `V_{L + 1} = b * (V_L + (1 - θ ^ 2) * μ_L ^ 2)`. -/
def ksVar (b : ℕ) (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | L + 1 => (b : ℝ) * (ksVar b θ L + (1 - θ ^ 2) * (ksMean b θ L) ^ 2)

/-- Inverse signal-to-noise ratio `varRatio b θ L = V_L / μ_L ^ 2` of the leaf-sum statistic. -/
noncomputable def varRatio (b : ℕ) (θ : ℝ) (L : ℕ) : ℝ :=
  ksVar b θ L / (ksMean b θ L) ^ 2

/-- Signal-to-noise ratio `ksSnr b θ L = μ_L ^ 2 / V_L` of the leaf-sum statistic. -/
noncomputable def ksSnr (b : ℕ) (θ : ℝ) (L : ℕ) : ℝ :=
  (ksMean b θ L) ^ 2 / ksVar b θ L

/-- Exact conditional mean and variance of `leafSum` under the actual `b`-ary broadcast tree
distribution `treeBroadcastLaw b ε hε0 hε1 L`:
`E[S_L | true] = ksMean b (1 - 2 * ε) L`, `E[S_L | false] = -ksMean b (1 - 2 * ε) L`,
and `Var(S_L | root) = ksVar b (1 - 2 * ε) L` for both roots. -/
theorem treeLeafSumMoments (b : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ∀ L : ℕ,
      finExpect (treeBroadcastLaw b ε hε0 hε1 L true) (leafSum b L) =
        ksMean b (1 - 2 * ε) L ∧
      finExpect (treeBroadcastLaw b ε hε0 hε1 L false) (leafSum b L) =
        -ksMean b (1 - 2 * ε) L ∧
      (∀ root : Bool,
        finVar (treeBroadcastLaw b ε hε0 hε1 L root) (leafSum b L) =
          ksVar b (1 - 2 * ε) L) := by
  intro L
  induction L with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [treeBroadcastLaw, leafSum, finExpectDirac, ksMean]
    · simp [treeBroadcastLaw, leafSum, finExpectDirac, ksMean]
    · intro root
      simp [treeBroadcastLaw, finVarDirac, ksVar]
  | succ L ih =>
    rcases ih with ⟨hMeanT, hMeanF, hVar⟩
    let K := treeBroadcastLaw b ε hε0 hε1 L
    let θ : ℝ := 1 - 2 * ε
    have hChildMeanT :
        finExpect (pushKernel K (bscKernel ε hε0 hε1 true)) (leafSum b L) =
          θ * ksMean b θ L := by
      rw [finExpectPushKernel, Fintype.sum_bool]
      dsimp only [K, bscKernel, θ]
      simp only [↓reduceIte, Bool.false_eq_true, hMeanT, hMeanF]
      ring
    have hChildMeanF :
        finExpect (pushKernel K (bscKernel ε hε0 hε1 false)) (leafSum b L) =
          -(θ * ksMean b θ L) := by
      rw [finExpectPushKernel, Fintype.sum_bool]
      dsimp only [K, bscKernel, θ]
      simp only [Bool.true_eq_false, ↓reduceIte, hMeanT, hMeanF]
      ring
    have hSubSq : ∀ c : Bool,
        finExpect (K c) (fun x => (leafSum b L x) ^ 2) =
          ksVar b θ L + (ksMean b θ L) ^ 2 := fun c => by
      have hEq := finVarEqSecondMomentSubSq (K c) (leafSum b L)
      rw [hVar c] at hEq
      cases c with
      | true =>
        rw [hMeanT] at hEq
        linarith
      | false =>
        rw [hMeanF] at hEq
        linarith
    have hChildVar : ∀ root : Bool,
        finVar (pushKernel K (bscKernel ε hε0 hε1 root)) (leafSum b L) =
          ksVar b θ L + (1 - θ ^ 2) * (ksMean b θ L) ^ 2 := fun root => by
      rw [finVarEqSecondMomentSubSq, finExpectPushKernel, Fintype.sum_bool]
      rw [hSubSq true, hSubSq false]
      cases root with
      | true =>
        rw [hChildMeanT]
        dsimp only [bscKernel, θ]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      | false =>
        rw [hChildMeanF]
        dsimp only [bscKernel, θ]
        simp only [Bool.true_eq_false, ↓reduceIte]
        ring
    refine ⟨?_, ?_, ?_⟩
    · change finExpect (piProdDist b (pushKernel K (bscKernel ε hε0 hε1 true)))
          (fun x => ∑ i : Fin b, leafSum b L (x i)) = ksMean b θ (L + 1)
      rw [finExpectPiProdSum, hChildMeanT]
      unfold ksMean
      rw [pow_succ']
      ring
    · change finExpect (piProdDist b (pushKernel K (bscKernel ε hε0 hε1 false)))
          (fun x => ∑ i : Fin b, leafSum b L (x i)) = -ksMean b θ (L + 1)
      rw [finExpectPiProdSum, hChildMeanF]
      unfold ksMean
      rw [pow_succ']
      ring
    · intro root
      change finVar (piProdDist b (pushKernel K (bscKernel ε hε0 hε1 root)))
          (fun x => ∑ i : Fin b, leafSum b L (x i)) = ksVar b θ (L + 1)
      rw [finVarPiProdSum, hChildVar root]
      rfl

theorem ksMeanPos {b : ℕ} {θ : ℝ} (hb : 1 ≤ b) (hθ : 0 < θ) (L : ℕ) :
    0 < ksMean b θ L := by
  unfold ksMean
  have hbPos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  exact pow_pos (mul_pos hbPos hθ) L

theorem ksVarNonneg {b : ℕ} {θ : ℝ} (hθ1 : θ ^ 2 ≤ 1) : ∀ L : ℕ, 0 ≤ ksVar b θ L
  | 0 => le_rfl
  | L + 1 => by
    dsimp only [ksVar]
    refine mul_nonneg (Nat.cast_nonneg b) ?_
    exact add_nonneg (ksVarNonneg hθ1 L) (mul_nonneg (by linarith) (sq_nonneg _))

theorem varRatioZero (b : ℕ) (θ : ℝ) : varRatio b θ 0 = 0 := by
  simp [varRatio, ksVar]

/-- One-step recursion for `varRatio`:
`varRatio b θ (L + 1) = (varRatio b θ L + (1 - θ ^ 2)) / (b * θ ^ 2)`. -/
theorem varRatioSucc {b : ℕ} {θ : ℝ} (hb : 1 ≤ b) (hθ : 0 < θ) (L : ℕ) :
    varRatio b θ (L + 1) = (varRatio b θ L + (1 - θ ^ 2)) / ((b : ℝ) * θ ^ 2) := by
  have hbPos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have hMeanNe : ksMean b θ L ≠ 0 := (ksMeanPos hb hθ L).ne'
  have hbNe : (b : ℝ) ≠ 0 := hbPos.ne'
  have hθNe : θ ≠ 0 := hθ.ne'
  have hMeanSucc : ksMean b θ (L + 1) = ((b : ℝ) * θ) * ksMean b θ L := by
    unfold ksMean
    rw [pow_succ']
  dsimp only [varRatio, ksVar]
  rw [hMeanSucc]
  field_simp [hbNe, hθNe, hMeanNe]

/-- Exact geometric-sum formula for `varRatio`:
`varRatio b θ L = (1 - θ ^ 2) * ∑ j ∈ range L, (1 / (b * θ ^ 2)) ^ (j + 1)`. -/
theorem varRatioEqGeomSum {b : ℕ} {θ : ℝ} (hb : 1 ≤ b) (hθ : 0 < θ) (L : ℕ) :
    varRatio b θ L =
      (1 - θ ^ 2) * ∑ j ∈ Finset.range L, (1 / ((b : ℝ) * θ ^ 2)) ^ (j + 1) := by
  induction L with
  | zero =>
    simp [varRatioZero]
  | succ L ih =>
    rw [varRatioSucc hb hθ L, ih, Finset.sum_range_succ']
    have hShift :
        (∑ j ∈ Finset.range L, (1 / ((b : ℝ) * θ ^ 2)) ^ (j + 1)) / ((b : ℝ) * θ ^ 2) =
          ∑ j ∈ Finset.range L, (1 / ((b : ℝ) * θ ^ 2)) ^ (j + 1 + 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      ring
    calc
      ((1 - θ ^ 2) * ∑ j ∈ Finset.range L, (1 / ((b : ℝ) * θ ^ 2)) ^ (j + 1) + (1 - θ ^ 2)) /
          ((b : ℝ) * θ ^ 2)
          = (1 - θ ^ 2) *
              ((∑ j ∈ Finset.range L, (1 / ((b : ℝ) * θ ^ 2)) ^ (j + 1)) / ((b : ℝ) * θ ^ 2) +
                (1 / ((b : ℝ) * θ ^ 2)) ^ (0 + 1)) := by
            ring
      _ = (1 - θ ^ 2) *
            ((∑ j ∈ Finset.range L, (1 / ((b : ℝ) * θ ^ 2)) ^ (j + 1 + 1)) +
              (1 / ((b : ℝ) * θ ^ 2)) ^ (0 + 1)) := by
            rw [hShift]

/-- Exact closed form for `varRatio` away from the critical threshold `b * θ ^ 2 = 1`. -/
theorem varRatioClosedForm {b : ℕ} {θ : ℝ} (hb : 1 ≤ b) (hθ : 0 < θ)
    (hNe : (b : ℝ) * θ ^ 2 ≠ 1) (L : ℕ) :
    varRatio b θ L =
      ((1 - θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1)) * (1 - 1 / ((b : ℝ) * θ ^ 2) ^ L) := by
  have hbPos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  set ρ : ℝ := (b : ℝ) * θ ^ 2
  have hρPos : 0 < ρ := mul_pos hbPos (sq_pos_of_pos hθ)
  have hρNe : ρ ≠ 0 := hρPos.ne'
  have hSubNe : ρ - 1 ≠ 0 := sub_ne_zero.mpr hNe
  induction L with
  | zero =>
    simp [varRatioZero]
  | succ L ih =>
    rw [varRatioSucc hb hθ L]
    change (varRatio b θ L + (1 - θ ^ 2)) / ρ =
      ((1 - θ ^ 2) / (ρ - 1)) * (1 - 1 / ρ ^ (L + 1))
    rw [ih, pow_succ ρ L]
    have hTerm :
        ((1 - θ ^ 2) / (ρ - 1) * (1 - 1 / ρ ^ L) + (1 - θ ^ 2)) / ρ =
          ((1 - θ ^ 2) / (ρ - 1)) * ((1 - 1 / ρ ^ L + (ρ - 1)) / ρ) := by
      have h2 : (1 - θ ^ 2) = ((1 - θ ^ 2) / (ρ - 1)) * (ρ - 1) :=
        (div_mul_cancel₀ (1 - θ ^ 2) hSubNe).symm
      conv_lhs =>
        arg 1
        arg 2
        rw [h2]
      ring
    rw [hTerm]
    congr 1
    rw [show 1 - 1 / ρ ^ L + (ρ - 1) = ρ - 1 / ρ ^ L by ring, sub_div, div_self hρNe]
    ring

/-- Critical linear growth at the exact Kesten–Stigum threshold `b * θ ^ 2 = 1`:
`varRatio b θ L = L * (1 - θ ^ 2)`. -/
theorem varRatioCritical {b : ℕ} {θ : ℝ} (hb : 1 ≤ b) (hθ : 0 < θ)
    (hCrit : (b : ℝ) * θ ^ 2 = 1) (L : ℕ) :
    varRatio b θ L = (L : ℝ) * (1 - θ ^ 2) := by
  rw [varRatioEqGeomSum hb hθ L, hCrit]
  simp [mul_comm]

/-- Supercritical uniform upper bound (`b * θ ^ 2 > 1`, `0 < θ < 1`):
`varRatio b θ L < (1 - θ ^ 2) / (b * θ ^ 2 - 1)` uniformly for every depth `L : ℕ`. -/
theorem varRatioSupercriticalLt {b : ℕ} {θ : ℝ} (hb : 1 ≤ b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hSup : 1 < (b : ℝ) * θ ^ 2) (L : ℕ) :
    varRatio b θ L < (1 - θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1) := by
  rw [varRatioClosedForm hb hθ0 (ne_of_gt hSup) L]
  have hNumPos : 0 < 1 - θ ^ 2 := by nlinarith
  have hDenPos : 0 < (b : ℝ) * θ ^ 2 - 1 := by linarith
  have hCoefPos : 0 < (1 - θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1) := div_pos hNumPos hDenPos
  have hPowPos : 0 < ((b : ℝ) * θ ^ 2) ^ L := pow_pos (by linarith) L
  have hFracPos : 0 < 1 / ((b : ℝ) * θ ^ 2) ^ L := div_pos one_pos hPowPos
  have hLtOne : 1 - 1 / ((b : ℝ) * θ ^ 2) ^ L < 1 := by linarith
  calc ((1 - θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1)) * (1 - 1 / ((b : ℝ) * θ ^ 2) ^ L)
      < ((1 - θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1)) * 1 := mul_lt_mul_of_pos_left hLtOne hCoefPos
    _ = (1 - θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1) := mul_one _

/-- Subcritical exponential growth of `varRatio` (`b * θ ^ 2 < 1`, `0 < θ < 1`):
for every depth `L ≥ 1`, `varRatio b θ L ≥ (1 - θ ^ 2) / (b * θ ^ 2) ^ L`. -/
theorem varRatioSubcriticalGe {b : ℕ} {θ : ℝ} (hb : 1 ≤ b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (L : ℕ) (hL : 1 ≤ L) :
    (1 - θ ^ 2) / ((b : ℝ) * θ ^ 2) ^ L ≤ varRatio b θ L := by
  rw [varRatioEqGeomSum hb hθ0 L]
  have hbPos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have hρPos : 0 < (b : ℝ) * θ ^ 2 := mul_pos hbPos (sq_pos_of_pos hθ0)
  have hNumNonneg : 0 ≤ 1 - θ ^ 2 := by nlinarith
  have hMem : L - 1 ∈ Finset.range L := Finset.mem_range.mpr (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hL) Nat.zero_lt_one)
  have hSingle :
      (1 / ((b : ℝ) * θ ^ 2)) ^ (L - 1 + 1) ≤
        ∑ j ∈ Finset.range L, (1 / ((b : ℝ) * θ ^ 2)) ^ (j + 1) :=
    Finset.single_le_sum (fun j _ => pow_nonneg (div_nonneg zero_le_one hρPos.le) (j + 1)) hMem
  have hIdx : L - 1 + 1 = L := Nat.sub_add_cancel hL
  rw [hIdx, one_div_pow] at hSingle
  calc (1 - θ ^ 2) / ((b : ℝ) * θ ^ 2) ^ L
      = (1 - θ ^ 2) * (1 / ((b : ℝ) * θ ^ 2) ^ L) := by ring
    _ ≤ (1 - θ ^ 2) * ∑ j ∈ Finset.range L, (1 / ((b : ℝ) * θ ^ 2)) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left hSingle hNumNonneg

/-- Subcritical exponential decay of linear-estimator SNR (`0 < θ < 1`, `L ≥ 1`):
`ksSnr b θ L ≤ (b * θ ^ 2) ^ L / (1 - θ ^ 2)`. -/
theorem ksSnrSubcriticalLe {b : ℕ} {θ : ℝ} (hb : 1 ≤ b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (L : ℕ) (hL : 1 ≤ L) :
    ksSnr b θ L ≤ ((b : ℝ) * θ ^ 2) ^ L / (1 - θ ^ 2) := by
  have hbPos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have hρPos : 0 < (b : ℝ) * θ ^ 2 := mul_pos hbPos (sq_pos_of_pos hθ0)
  have hPowPos : 0 < ((b : ℝ) * θ ^ 2) ^ L := pow_pos hρPos L
  have hNumPos : 0 < 1 - θ ^ 2 := by nlinarith
  have hMeanSqPos : 0 < (ksMean b θ L) ^ 2 := sq_pos_of_pos (ksMeanPos hb hθ0 L)
  have hRatioGe := varRatioSubcriticalGe hb hθ0 hθ1 L hL
  have hLowerPos : 0 < (1 - θ ^ 2) / ((b : ℝ) * θ ^ 2) ^ L := div_pos hNumPos hPowPos
  have hRatioPos : 0 < varRatio b θ L := lt_of_lt_of_le hLowerPos hRatioGe
  have hVarPos : 0 < ksVar b θ L := by
    unfold varRatio at hRatioPos
    exact (div_pos_iff_of_pos_right hMeanSqPos).mp hRatioPos
  have hSnrEq : ksSnr b θ L = 1 / varRatio b θ L := by
    unfold ksSnr varRatio
    field_simp [hMeanSqPos.ne', hVarPos.ne']
  rw [hSnrEq]
  have hInv := one_div_le_one_div_of_le hLowerPos hRatioGe
  have hInvSimp : 1 / ((1 - θ ^ 2) / ((b : ℝ) * θ ^ 2) ^ L) =
      ((b : ℝ) * θ ^ 2) ^ L / (1 - θ ^ 2) := by
    field_simp [hNumPos.ne', hPowPos.ne']
  linarith

/-- Subcritical SNR extinction: when `b * θ ^ 2 < 1` and `0 < θ < 1`, for every tolerance
`δ > 0` there exists `L₀ ≥ 1` beyond which `ksSnr b θ L < δ`. -/
theorem ksSnrSubcriticalExtinction {b : ℕ} {θ : ℝ} (hb : 1 ≤ b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hSub : (b : ℝ) * θ ^ 2 < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ksSnr b θ L < δ := by
  have hbPos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have hρPos : 0 < (b : ℝ) * θ ^ 2 := mul_pos hbPos (sq_pos_of_pos hθ0)
  have hNumPos : 0 < 1 - θ ^ 2 := by nlinarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos hδ hNumPos) hSub
  refine ⟨max N 1, le_max_right N 1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right N 1) hL
  have hLN : N ≤ L := le_trans (le_max_left N 1) hL
  have hPowLe : ((b : ℝ) * θ ^ 2) ^ L ≤ ((b : ℝ) * θ ^ 2) ^ N :=
    pow_le_pow_of_le_one hρPos.le hSub.le hLN
  have hSnrLe := ksSnrSubcriticalLe hb hθ0 hθ1 L hL1
  have hDivLt : ((b : ℝ) * θ ^ 2) ^ L / (1 - θ ^ 2) < δ :=
    (div_lt_iff₀ hNumPos).mpr (lt_of_le_of_lt hPowLe hN)
  exact lt_of_le_of_lt hSnrLe hDivLt

/-- **Supercritical Broadcast Tree Uniform TV Survival (`supercriticalTreeTvLowerBound`):**
whenever `0 < ε < 1 / 2` and `b * (1 - 2 * ε) ^ 2 > 1`, the uniform positive floor
`(b * θ ^ 2 - 1) / ((b - 1) * θ ^ 2) > 0` strictly lower-bounds the actual depth-`L` leaf
total variation distance `tvDist (treeBroadcastLaw ... L true) (treeBroadcastLaw ... L false)`
for every depth `L : ℕ`. -/
theorem supercriticalTreeTvLowerBound {b : ℕ} {ε : ℝ}
    (hb : 1 ≤ b) (hεPos : 0 < ε) (hεLt : ε < 1 / 2)
    (hSup : 1 < (b : ℝ) * (1 - 2 * ε) ^ 2) (L : ℕ) :
    0 < ((b : ℝ) * (1 - 2 * ε) ^ 2 - 1) / (((b : ℝ) - 1) * (1 - 2 * ε) ^ 2) ∧
    ((b : ℝ) * (1 - 2 * ε) ^ 2 - 1) / (((b : ℝ) - 1) * (1 - 2 * ε) ^ 2) <
      tvDist (treeBroadcastLaw b ε hεPos.le hεLt.le L true)
        (treeBroadcastLaw b ε hεPos.le hεLt.le L false) := by
  let θ : ℝ := 1 - 2 * ε
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  have hθSqLe : θ ^ 2 ≤ 1 := by nlinarith
  obtain ⟨hMeanT, hMeanF, hVar⟩ := treeLeafSumMoments b hεPos.le hεLt.le L
  have hMeanSqPos : 0 < (ksMean b θ L) ^ 2 := sq_pos_of_pos (ksMeanPos hb hθ0 L)
  have hVarNonneg : 0 ≤ ksVar b θ L := ksVarNonneg hθSqLe L
  have hDenPos : 0 < ksVar b θ L + (ksMean b θ L) ^ 2 := by linarith
  have hTvLb :
      (ksMean b θ L) ^ 2 / (ksVar b θ L + (ksMean b θ L) ^ 2) ≤
        tvDist (treeBroadcastLaw b ε hεPos.le hεLt.le L true)
          (treeBroadcastLaw b ε hεPos.le hεLt.le L false) :=
    tvDistLowerBoundOfMeanVar
      (treeBroadcastLaw b ε hεPos.le hεLt.le L true)
      (treeBroadcastLaw b ε hεPos.le hεLt.le L false)
      (leafSum b L) hMeanT hMeanF (hVar true) (hVar false) hDenPos
  have hRatioLt : varRatio b θ L < (1 - θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1) :=
    varRatioSupercriticalLt hb hθ0 hθ1 hSup L
  have hRatioNonneg : 0 ≤ varRatio b θ L := div_nonneg hVarNonneg hMeanSqPos.le
  have hOnePlusPos : 0 < 1 + varRatio b θ L := by linarith
  have hLbEq :
      (ksMean b θ L) ^ 2 / (ksVar b θ L + (ksMean b θ L) ^ 2) =
        1 / (1 + varRatio b θ L) := by
    unfold varRatio
    rw [one_add_div hMeanSqPos.ne', div_div_eq_mul_div, one_mul, add_comm]
  have hDenSupPos : 0 < (b : ℝ) * θ ^ 2 - 1 := by linarith
  have hRhsSum :
      1 + (1 - θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1) =
        (((b : ℝ) - 1) * θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1) := by
    rw [one_add_div hDenSupPos.ne']
    congr 1
    ring
  have hOnePlusLt :
      1 + varRatio b θ L < (((b : ℝ) - 1) * θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1) := by
    linarith
  have hRecipLt :
      1 / ((((b : ℝ) - 1) * θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1)) < 1 / (1 + varRatio b θ L) :=
    one_div_lt_one_div_of_lt hOnePlusPos hOnePlusLt
  have hBMinus1Pos : 0 < ((b : ℝ) - 1) * θ ^ 2 := by
    have h1 : 1 < (b : ℝ) * θ ^ 2 := hSup
    nlinarith
  have hSimp :
      1 / ((((b : ℝ) - 1) * θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1)) =
        ((b : ℝ) * θ ^ 2 - 1) / (((b : ℝ) - 1) * θ ^ 2) := by
    field_simp [hDenSupPos.ne', hBMinus1Pos.ne']
  rw [hSimp, ← hLbEq] at hRecipLt
  exact ⟨div_pos hDenSupPos hBMinus1Pos, lt_of_lt_of_le hRecipLt hTvLb⟩

/-- **Exact Kesten–Stigum Linear-Estimator SNR Recursion (`kestenStigumSnrRecursion`):**
bundles the broadcast-tree realization of `ksMean` and `ksVar`, the exact geometric-sum and
closed-form `varRatio`, the supercritical uniform variance-ratio bound and leaf-TV survival,
the critical linear growth, and the subcritical exponential SNR decay and extinction. -/
theorem kestenStigumSnrRecursion {b : ℕ} {ε : ℝ}
    (hb : 1 ≤ b) (hεPos : 0 < ε) (hεLt : ε < 1 / 2) :
    let θ : ℝ := 1 - 2 * ε
    (∀ L : ℕ,
      finExpect (treeBroadcastLaw b ε hεPos.le hεLt.le L true) (leafSum b L) = ksMean b θ L ∧
      finExpect (treeBroadcastLaw b ε hεPos.le hεLt.le L false) (leafSum b L) = -ksMean b θ L ∧
      (∀ root : Bool,
        finVar (treeBroadcastLaw b ε hεPos.le hεLt.le L root) (leafSum b L) = ksVar b θ L) ∧
      varRatio b θ L =
        (1 - θ ^ 2) * ∑ j ∈ Finset.range L, (1 / ((b : ℝ) * θ ^ 2)) ^ (j + 1) ∧
      ((b : ℝ) * θ ^ 2 ≠ 1 →
        varRatio b θ L =
          ((1 - θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1)) * (1 - 1 / ((b : ℝ) * θ ^ 2) ^ L))) ∧
    (1 < (b : ℝ) * θ ^ 2 →
      ∀ L : ℕ,
        varRatio b θ L < (1 - θ ^ 2) / ((b : ℝ) * θ ^ 2 - 1) ∧
        0 < ((b : ℝ) * θ ^ 2 - 1) / (((b : ℝ) - 1) * θ ^ 2) ∧
        ((b : ℝ) * θ ^ 2 - 1) / (((b : ℝ) - 1) * θ ^ 2) <
          tvDist (treeBroadcastLaw b ε hεPos.le hεLt.le L true)
            (treeBroadcastLaw b ε hεPos.le hεLt.le L false)) ∧
    ((b : ℝ) * θ ^ 2 = 1 →
      ∀ L : ℕ, varRatio b θ L = (L : ℝ) * (1 - θ ^ 2)) ∧
    ((b : ℝ) * θ ^ 2 < 1 →
      (∀ L : ℕ, 1 ≤ L →
        (1 - θ ^ 2) / ((b : ℝ) * θ ^ 2) ^ L ≤ varRatio b θ L ∧
        ksSnr b θ L ≤ ((b : ℝ) * θ ^ 2) ^ L / (1 - θ ^ 2)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ksSnr b θ L < δ)) := by
  intro θ
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L
    obtain ⟨hMT, hMF, hV⟩ := treeLeafSumMoments b hεPos.le hεLt.le L
    exact ⟨hMT, hMF, hV, varRatioEqGeomSum hb hθ0 L, fun hNe => varRatioClosedForm hb hθ0 hNe L⟩
  · intro hSup L
    obtain ⟨hFloorPos, hTvLt⟩ := supercriticalTreeTvLowerBound hb hεPos hεLt hSup L
    exact ⟨varRatioSupercriticalLt hb hθ0 hθ1 hSup L, hFloorPos, hTvLt⟩
  · intro hCrit L
    exact varRatioCritical hb hθ0 hCrit L
  · intro hSub
    exact ⟨fun L hL => ⟨varRatioSubcriticalGe hb hθ0 hθ1 L hL, ksSnrSubcriticalLe hb hθ0 hθ1 L hL⟩,
      fun δ hδ => ksSnrSubcriticalExtinction hb hθ0 hθ1 hSub hδ⟩

/-- **Sharp Binary-Tree Separation Witness (`kestenStigumSharpWitness`):**
on the same binary broadcast tree (`b = 2`):
- at `θ = 1 / 2` (`ε = 1 / 4`, `b * θ ^ 2 = 1 / 2 < 1`), linear-estimator SNR decays
  exponentially: `ksSnr 2 (1 / 2) L ≤ (4 / 3) * (1 / 2) ^ L ≤ 4 * (1 / 2) ^ L` for all `L ≥ 1`;
- at `θ = 3 / 4` (`ε = 1 / 8`, `b * θ ^ 2 = 9 / 8 > 1`), `varRatio 2 (3 / 4) L < 7 / 2` and
  the actual leaf-distribution total variation distance stays strictly above `2 / 9` uniformly
  for every depth `L : ℕ`. -/
theorem kestenStigumSharpWitness :
    (∀ L : ℕ, 1 ≤ L →
      (3 / 4 : ℝ) / (1 / 2 : ℝ) ^ L ≤ varRatio 2 (1 / 2) L ∧
      ksSnr 2 (1 / 2) L ≤ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ L ∧
      ksSnr 2 (1 / 2) L ≤ 4 * (1 / 2 : ℝ) ^ L) ∧
    (∀ L : ℕ,
      varRatio 2 (3 / 4) L < 7 / 2 ∧
      (2 / 9 : ℝ) <
        tvDist (treeBroadcastLaw 2 (1 / 8) (by norm_num) (by norm_num) L true)
          (treeBroadcastLaw 2 (1 / 8) (by norm_num) (by norm_num) L false)) := by
  constructor
  · intro L hL
    have hRat := varRatioSubcriticalGe (b := 2) (θ := 1 / 2)
      (by decide) (by norm_num) (by norm_num) L hL
    have hSnr := ksSnrSubcriticalLe (b := 2) (θ := 1 / 2)
      (by decide) (by norm_num) (by norm_num) L hL
    have hNum : (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
    have hRho : ((2 : ℝ) * (1 / 2 : ℝ) ^ 2) = 1 / 2 := by norm_num
    rw [Nat.cast_ofNat, hNum, hRho] at hRat hSnr
    have hSnrTight : ksSnr 2 (1 / 2) L ≤ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ L := by
      calc ksSnr 2 (1 / 2) L
          ≤ (1 / 2 : ℝ) ^ L / (3 / 4 : ℝ) := hSnr
        _ = (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ L := by ring
    have hPowNonneg : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
    refine ⟨hRat, hSnrTight, ?_⟩
    linarith
  · intro L
    have hSup : (1 : ℝ) < (2 : ℝ) * (3 / 4 : ℝ) ^ 2 := by norm_num
    have hRat := varRatioSupercriticalLt (b := 2) (θ := 3 / 4)
      (by decide) (by norm_num) (by norm_num) (by norm_num) L
    have hBoundEq : (1 - (3 / 4 : ℝ) ^ 2) / ((2 : ℝ) * (3 / 4 : ℝ) ^ 2 - 1) = 7 / 2 := by
      norm_num
    rw [Nat.cast_ofNat, hBoundEq] at hRat
    have hTv := (supercriticalTreeTvLowerBound (b := 2) (ε := 1 / 8)
      (by decide) (by norm_num) (by norm_num) (by norm_num) L).2
    have hTvEq :
        ((2 : ℝ) * (1 - 2 * (1 / 8 : ℝ)) ^ 2 - 1) /
          (((2 : ℝ) - 1) * (1 - 2 * (1 / 8 : ℝ)) ^ 2) = 2 / 9 := by
      norm_num
    rw [Nat.cast_ofNat, hTvEq] at hTv
    exact ⟨hRat, hTv⟩

end KestenStigum

/-! ## 4. Deletion-Channel Indistinguishability Witness -/

section DeletionChannel

/-- Delete the symbol at 0-based index `idx` from a finite binary word `xs`. -/
def deleteAtPos : ℕ → List Bool → List Bool
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: deleteAtPos k xs

/-- A single-symbol deletion trace pairs a source word with a valid deletion position. -/
def AdmittedSingleDeletion (t : List Bool × ℕ) : Prop :=
  t.2 < t.1.length

/-- Horizon-`T` prefix of the output word after deleting one symbol at index `t.2`. -/
def deletedPrefix (T : ℕ) (t : List Bool × ℕ) : List Bool :=
  (deleteAtPos t.2 t.1).take (T + 1)

/-- Source-word property distinguishing `[true, false]` from `[false, true]`:
whether the first symbol of the original word is `true`. -/
def startsWithTrue (t : List Bool × ℕ) : Prop :=
  t.1.head? = some true

/-- **Deletion-Channel Indistinguishability Witness (`deletionChannelPrefixSplit`):**
under single-symbol deletion, `[true, false]` (deleting position `1`) and `[false, true]`
(deleting position `0`) both emit `[true]` (and symmetrically deleting `0` vs. `1` both emit
`[false]`). Consequently, at every prefix horizon `T : ℕ`, there is an explicit
`FiniteLog.PrefixSplit` blinding every deterministic `SoundAlarm` and refuting
`ExactPrefixCert` on the source word's leading bit. -/
theorem deletionChannelPrefixSplit (T : ℕ) :
    deleteAtPos 1 [true, false] = [true] ∧
    deleteAtPos 0 [false, true] = [true] ∧
    deleteAtPos 0 [true, false] = [false] ∧
    deleteAtPos 1 [false, true] = [false] ∧
    PrefixSplit deletedPrefix AdmittedSingleDeletion startsWithTrue T ∧
    (∀ alarm : List Bool → Bool,
      SoundAlarm deletedPrefix AdmittedSingleDeletion startsWithTrue T alarm →
        ∃ b : List Bool × ℕ,
          AdmittedSingleDeletion b ∧ ¬ startsWithTrue b ∧ alarm (deletedPrefix T b) = false) ∧
    ¬ ExactPrefixCert deletedPrefix AdmittedSingleDeletion startsWithTrue T := by
  have hSplit : PrefixSplit deletedPrefix AdmittedSingleDeletion startsWithTrue T := by
    refine ⟨([true, false], 1), ([false, true], 0),
      by simp [AdmittedSingleDeletion], by simp [AdmittedSingleDeletion], ?_,
      rfl, by simp [startsWithTrue]⟩
    simp [deletedPrefix, deleteAtPos]
  refine ⟨rfl, rfl, rfl, rfl, hSplit, ?_, splitRefutesExactCert hSplit⟩
  intro alarm hSound
  exact splitPassesBad hSplit alarm hSound

/-- Uniform random single-symbol deletion kernel on 2-bit words `(b₀, b₁) : Bool × Bool`,
returning the surviving symbol `b₁` (index `0` deleted) or `b₀` (index `1` deleted) with equal
probability `1 / 2`. -/
noncomputable def uniformSingleDeletionKernel : FinKernel (Bool × Bool) Bool :=
  fun w =>
    { w := fun out =>
        ((if w.2 = out then (1 / 2 : ℝ) else 0) + (if w.1 = out then (1 / 2 : ℝ) else 0))
      nonneg := fun out => by split_ifs <;> norm_num
      sumEqOne := by
        rw [Fintype.sum_bool]
        cases w.1 <;> cases w.2 <;> norm_num }

/-- Probabilistic single-deletion collapse: under `uniformSingleDeletionKernel`, the distinct
2-bit words `(true, false)` and `(false, true)` induce the exact same output law (`tvDist = 0`),
giving zero distinguishing advantage to every randomized decoder. -/
theorem uniformSingleDeletionZeroTv :
    uniformSingleDeletionKernel (true, false) = uniformSingleDeletionKernel (false, true) ∧
    tvDist (uniformSingleDeletionKernel (true, false))
      (uniformSingleDeletionKernel (false, true)) = 0 ∧
    ∀ dec : FinKernel Bool Bool,
      (pushKernel dec (uniformSingleDeletionKernel (true, false))).w true =
        (pushKernel dec (uniformSingleDeletionKernel (false, true))).w true := by
  have hEq :
      uniformSingleDeletionKernel (true, false) = uniformSingleDeletionKernel (false, true) := by
    refine FinDist.ext fun out => ?_
    cases out <;> simp [uniformSingleDeletionKernel]
  refine ⟨hEq, by rw [hEq, tvDistSelf], fun dec => by rw [hEq]⟩

end DeletionChannel

end Dao.Analysis.Probability.NoisyHandoffThreshold
