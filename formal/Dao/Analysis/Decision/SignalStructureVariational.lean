import Dao.Analysis.Probability.RateDistortion
import Dao.Analysis.Decision.ListenerLoss
import Dao.Analysis.Decision.LearningCost
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Variational Laws for Signal Structure, Decoder Ledgers, and Channel Splitting

**Main theorem.** `splitPaysIff`: a symmetric two-component split centred at the mean strictly lowers the squared-error free energy at inverse price `β > 0` iff `1 < 2 * β * distVar μ x`.

Rank-1 Mathlib analysis module (`Dao.Analysis.Decision.SignalStructureVariational`) covering six
families of exact variational and information-theoretic results:

1. **Deterministic-annealing split threshold and valley barrier** (`splitFreeEnergy`, `splitLoss`,
   `splitFreeEnergySubEqSplitLoss`, `splitPaysIff`, `overheadBlocksSmallSplits`,
   `largeSplitOvercomesOverhead`):
   Splitting a pooled representation at the mean into symmetric points `±ε` under squared error
   and inverse information price `β > 0` changes the exact two-component soft-assignment free
   energy by `splitLoss`, which is strictly negative for some `ε` if and only if
   `1 < 2 * β * distVar μ x` (including strict non-profitability at `2 * β * distVar μ x = 1`).
   Only equal-weight splits centred at the mean are compared: on a skewed source an unequal,
   off-centre split can already pay below this threshold.
   Any fixed channel overhead `c₀ > 0` blocks all sufficiently small splits `|ε| < δ` (the proof
   constructs an explicit radius `δ`), while a concrete large-split witness strictly overcomes it.

2. **Signal-decoder information ledger and one-time-pad countermodel** (`condMutualInfo`,
   `readerLossSplit`, `embeddedBound`, `independentDecoderBound`, `oneTimePadCountermodel`,
   `averageMisreadingConservation`):
   Exact decomposition of expected log loss in terms of target entropy `H(Z)`, decoder-held mutual
   information `I(Z; D)`, conditional message information `I(Z; M | D)`, and misreading. (The
   algebraic split uses Lean's total `Real.log` where `Real.log 0 = 0`; its cross-entropy / KL
   interpretation requires support inclusion `AbsCont`.) When `D` depends on the source only
   through a regime variable `Θ`, and the reader rules out nothing the posterior allows
   (`AbsCont`), `loss + log |M| + I(Θ; D) ≥ H(Z)`. The one-time-pad countermodel
   shows `I(Z; M) = 0` and `I(Z; D) = 0` while `I(Z; M | D) = log 2`, confirming `I(Z; M)` alone
   is not the right ledger entry. Finally, the prior-weighted average cumulative KL misreading
   `LearningCost.misreading` over `n` steps equals exactly `I(Θ; Z^n)` (the average regret of
   the Bayes-mixture forecaster relative to the true rule over length-`n` trajectories).

3. **Fixed-reference multi-regime rate-distortion mismatch law** (`fixedRefMismatchLaw`,
   `fixedRefPositivePenaltyOfDisagree`, `amortizedTaskFamilyRateSplit`, `fixedRefGibbsGap`,
   `fixedRefPotentialGapBound`):
   Restates and iterates `RateDistortion.{rateSplit, rateOptimalIff, gibbsGap, lowerBound, gibbsAttains}` for
   task families sharing a fixed reference law `r`. (Note: fixed-reference KL mismatch measures
   distributional divergence relative to `r`, not program/description complexity; algebraic splits
   without `AbsCont` rely on total `Real.log`.)

4. **Exact diffusion (`L² / D`) versus directed propagation (`L / v + τ₀`) crossing and deadline
   windows** (`diffTime`, `dirTime`, `crossLen`, `crossLenPos`, `crossLenZero`,
   `diffVsDirTrichotomy`, `diffTimeLeIff`, `dirTimeLeIff`, `diffTimeLtIff`, `dirTimeLtIff`,
   `dirReachesFartherIff`, `fixedOverheadExcludesDir`, `deadlineWindowClassification`,
   `deadlineWindowClassificationLt`):
   Exact quadratic crossover length separating diffusive and directed regimes, and complete
   four-way feasibility classification under both weak (`≤ M`) and strict (`< M`, matching
   `Deadlines.CutAt`) hard deadlines.

5. **Parallel channel capacity splitting versus upkeep ceiling** (`splitCap`, `marginalRate`,
   `netSplitCap`, `hasDerivAtSplitCap`, `marginalRatePos`, `marginalRateStrictMonoOn`,
   `splitCapStrictMonoOn`, `splitCapStrictConcaveOn`, `splitCapSandwich`,
   `splitCapTendstoWideband`, `netSplitCapNegAboveCeiling`, `netSplitCapUniqueOpt`,
   `netSplitCapOptCeilingBounds`, `netSplitCapOptAntiCw`):
   *Precision scope:* `splitCap P N₀ d = (d / 2) * log (1 + P / (d * N₀))` models `d` independent
   real degrees of freedom sharing total power `P` equally, with noise variance `N₀` each, per use
   (it does NOT model splitting a fixed total bandwidth `W`, which preserves capacity identically).
   Any positive per-channel upkeep `c_w > 0` induces a unique finite real optimal specialization
   `dOpt > 0` (not constrained to be integer or `≥ 1`), strictly decreasing in `c_w` and bounded
   by explicit ceiling expressions.

6. **Self-consistent useless equilibrium (`xorCoupledObj`, `xorUselessEquilibrium`)**:
   For independent fair bits `W, Θ` with target `xor W Θ` and prices `λ, γ > 0`, `λ + γ < 1`, the
   uninformative profile is coordinate-wise optimal at value `log 2` over record-wise `AbsCont`
   admissible readers, while coordinated identity signaling (also record-wise `AbsCont` admissible)
   achieves `(λ + γ) * log 2 < log 2`.

-/

namespace Dao.Analysis.Decision.SignalStructureVariational

open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Coding
open Dao.Analysis.Probability.Recovery
open Dao.Analysis.Probability.RateDistortion
open Dao.Analysis.Decision.InformationGap
open Dao.Analysis.Decision.ListenerLoss
open Dao.Analysis.Decision.LearningCost
open Dao.Analysis.Decision.SequentialDetection
open Filter Topology
open Classical

noncomputable section

/-! ## 1. Deterministic-Annealing Split Threshold & Valley Barrier -/

section SplitThreshold

variable {X : Type*} [Fintype X]

/-- Mean of a real-valued coordinate `x` under a finite distribution `μ`. -/
def distMean (μ : FinDist X) (x : X → ℝ) : ℝ :=
  ∑ i, μ.w i * x i

/-- Variance of a real-valued coordinate `x` under a finite distribution `μ`. -/
def distVar (μ : FinDist X) (x : X → ℝ) : ℝ :=
  ∑ i, μ.w i * (x i - distMean μ x) ^ 2

theorem distVarNonneg (μ : FinDist X) (x : X → ℝ) : 0 ≤ distVar μ x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)

/-- Full symmetric two-point soft-assignment free energy at inverse information price `β` and
codebook offsets `distMean μ x ± ε`. -/
def splitFreeEnergy (β : ℝ) (μ : FinDist X) (x : X → ℝ) (ε : ℝ) : ℝ :=
  -(1 / β) * ∑ i, μ.w i * Real.log
    ((Real.exp (-β * (x i - distMean μ x - ε) ^ 2) +
      Real.exp (-β * (x i - distMean μ x + ε) ^ 2)) / 2)

/-- Symmetric split loss relative to pooling at the mean, at inverse information price `β` and
split half-offset `ε`. At `ε = 0` this vanishes identically. -/
def splitLoss (β : ℝ) (μ : FinDist X) (x : X → ℝ) (ε : ℝ) : ℝ :=
  ε ^ 2 - (1 / β) * ∑ i, μ.w i * Real.log (Real.cosh (2 * β * (x i - distMean μ x) * ε))

/-- Exact identity linking `splitLoss` to the full two-point soft-assignment free energy:
`splitFreeEnergy β μ x ε - splitFreeEnergy β μ x 0 = splitLoss β μ x ε`. -/
theorem splitFreeEnergySubEqSplitLoss {β : ℝ} (hβ : 0 < β) (μ : FinDist X) (x : X → ℝ) (ε : ℝ) :
    splitFreeEnergy β μ x ε - splitFreeEnergy β μ x 0 = splitLoss β μ x ε := by
  have hPoint : ∀ i : X,
      Real.log ((Real.exp (-β * (x i - distMean μ x - ε) ^ 2) +
          Real.exp (-β * (x i - distMean μ x + ε) ^ 2)) / 2) =
        (-β * (x i - distMean μ x) ^ 2 - β * ε ^ 2) +
          Real.log (Real.cosh (2 * β * (x i - distMean μ x) * ε)) := by
    intro i
    have hFactor :
        (Real.exp (-β * (x i - distMean μ x - ε) ^ 2) +
            Real.exp (-β * (x i - distMean μ x + ε) ^ 2)) / 2 =
          Real.exp (-β * (x i - distMean μ x) ^ 2 - β * ε ^ 2) *
            Real.cosh (2 * β * (x i - distMean μ x) * ε) := by
      rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring
    rw [hFactor, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
  have hF0 : splitFreeEnergy β μ x 0 = distVar μ x := by
    unfold splitFreeEnergy distVar
    have h0 : ∀ i : X,
        Real.log ((Real.exp (-β * (x i - distMean μ x - 0) ^ 2) +
            Real.exp (-β * (x i - distMean μ x + 0) ^ 2)) / 2) =
          -β * (x i - distMean μ x) ^ 2 := by
      intro i
      rw [sub_zero, add_zero, show ∀ a : ℝ, (a + a) / 2 = a from fun a => by ring, Real.log_exp]
    simp_rw [h0]
    rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hβ.ne']
  rw [hF0]
  unfold splitFreeEnergy splitLoss distVar
  simp_rw [hPoint, mul_add, Finset.sum_add_distrib]
  have hConst : ∑ i : X, μ.w i * (-β * (x i - distMean μ x) ^ 2 - β * ε ^ 2) =
      -β * (∑ i : X, μ.w i * (x i - distMean μ x) ^ 2) - β * ε ^ 2 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sumEqOne, one_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hConst]
  field_simp [hβ.ne']
  ring

@[simp]
theorem splitLossZero (β : ℝ) (μ : FinDist X) (x : X → ℝ) : splitLoss β μ x 0 = 0 := by
  simp [splitLoss]

private theorem hasDerivAtLogCosh (u : ℝ) :
    HasDerivAt (fun t => Real.log (Real.cosh t)) (Real.sinh u / Real.cosh u) u :=
  (Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne'

private theorem hasDerivAtTanh (u : ℝ) :
    HasDerivAt (fun t => Real.sinh t / Real.cosh t) (1 / Real.cosh u ^ 2) u := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc
  convert h using 1
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]

/-- Strict quadratic upper bound on `log cosh u` for every nonzero real `u`. -/
theorem logCoshLtHalfSq {u : ℝ} (hu : u ≠ 0) :
    Real.log (Real.cosh u) < u ^ 2 / 2 := by
  suffices hpos : ∀ t : ℝ, 0 < t → Real.log (Real.cosh t) < t ^ 2 / 2 by
    rcases lt_or_gt_of_ne hu with h | h
    · have := hpos (-u) (neg_pos.mpr h)
      simpa [Real.cosh_neg] using this
    · exact hpos u h
  intro t ht
  let p : ℝ → ℝ := fun s => s * Real.cosh s - Real.sinh s
  have hpDeriv : ∀ s : ℝ, HasDerivAt p (s * Real.sinh s) s := by
    intro s
    have h := ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
    convert h using 1
    simp only [id]
    ring
  have hpPos : ∀ s : ℝ, 0 < s → 0 < p s := by
    intro s hs
    have hCont : ContinuousOn p (Set.Icc 0 s) :=
      fun r _ => (hpDeriv r).continuousAt.continuousWithinAt
    have hDiff : DifferentiableOn ℝ p (Set.Ioo 0 s) :=
      fun r _ => (hpDeriv r).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope p (fun r => r * Real.sinh r) hs hCont
      (fun r _ => hpDeriv r)
    have hSinhPos : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc.1
    have hSlopePos : 0 < (p s - p 0) / (s - 0) := by
      rw [← hEq]
      exact mul_pos hc.1 hSinhPos
    have hp0 : p 0 = 0 := by simp [p]
    rw [hp0, sub_zero, sub_zero] at hSlopePos
    exact (div_pos_iff_of_pos_right hs).mp hSlopePos
  let q : ℝ → ℝ := fun s => s ^ 2 / 2 - Real.log (Real.cosh s)
  have hqDeriv : ∀ s : ℝ, HasDerivAt q (p s / Real.cosh s) s := by
    intro s
    have h1 : HasDerivAt (fun r => r ^ 2 / 2) s s := by
      convert ((hasDerivAt_pow 2 s).div_const 2) using 1
      ring
    have h := h1.sub (hasDerivAtLogCosh s)
    convert h using 1
    have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    dsimp only [p]
    field_simp [hc]
  have hContQ : ContinuousOn q (Set.Icc 0 t) :=
    fun r _ => (hqDeriv r).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope q (fun r => p r / Real.cosh r) ht hContQ
    (fun r _ => hqDeriv r)
  have hSlopePos : 0 < (q t - q 0) / (t - 0) := by
    rw [← hEq]
    exact div_pos (hpPos c hc.1) (Real.cosh_pos c)
  have hq0 : q 0 = 0 := by simp [q]
  rw [hq0, sub_zero, sub_zero] at hSlopePos
  have hqt : 0 < q t := (div_pos_iff_of_pos_right ht).mp hSlopePos
  dsimp only [q] at hqt
  linarith

/-- Non-strict quadratic upper bound `log cosh u ≤ u² / 2` for all real `u`. -/
theorem logCoshLeHalfSq (u : ℝ) : Real.log (Real.cosh u) ≤ u ^ 2 / 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (logCoshLtHalfSq hu).le

/-- Explicit global quadratic lower bound on `splitLoss` valid for all `ε : ℝ`. -/
theorem splitLossGeQuad {β : ℝ} (hβ : 0 < β) (μ : FinDist X) (x : X → ℝ) (ε : ℝ) :
    (1 - 2 * β * distVar μ x) * ε ^ 2 ≤ splitLoss β μ x ε := by
  unfold splitLoss distVar
  have hSum :
      ∑ i, μ.w i * Real.log (Real.cosh (2 * β * (x i - distMean μ x) * ε)) ≤
        ∑ i, μ.w i * ((2 * β * (x i - distMean μ x) * ε) ^ 2 / 2) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (logCoshLeHalfSq _) (μ.nonneg i)
  have hAlg :
      (1 / β) * ∑ i, μ.w i * ((2 * β * (x i - distMean μ x) * ε) ^ 2 / 2) =
        2 * β * (∑ i, μ.w i * (x i - distMean μ x) ^ 2) * ε ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hβ.ne']
  have hMul := mul_le_mul_of_nonneg_left hSum (one_div_nonneg.mpr hβ.le)
  rw [hAlg] at hMul
  linarith

/-- At or below the critical point `2 * β * distVar μ x ≤ 1`, every nonzero symmetric split
strictly increases `splitLoss`. -/
theorem splitLossPosOfLeOne {β : ℝ} (hβ : 0 < β) (μ : FinDist X) (x : X → ℝ)
    (hCrit : 2 * β * distVar μ x ≤ 1) {ε : ℝ} (hε : ε ≠ 0) :
    0 < splitLoss β μ x ε := by
  rcases (distVarNonneg μ x).eq_or_lt with hVar0 | hVarPos
  · have hAllZero : ∀ i, μ.w i = 0 ∨ x i - distMean μ x = 0 := by
      intro i
      have hTerm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (μ.nonneg j) (sq_nonneg (x j - distMean μ x)))).mp
        hVar0.symm i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hTerm with hw | hsq
      · exact Or.inl hw
      · exact Or.inr (sq_eq_zero_iff.mp hsq)
    have hSumZero :
        ∑ i, μ.w i * Real.log (Real.cosh (2 * β * (x i - distMean μ x) * ε)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases hAllZero i with hw | hx
      · simp [hw]
      · simp [hx]
    unfold splitLoss
    rw [hSumZero, mul_zero, sub_zero]
    exact sq_pos_of_ne_zero hε
  · have hExists : ∃ i, 0 < μ.w i ∧ x i - distMean μ x ≠ 0 := by
      by_contra hNo
      push Not at hNo
      have hZero : distVar μ x = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases (μ.nonneg i).eq_or_lt with hw | hw
        · simp [← hw]
        · simp [hNo i hw]
      linarith
    obtain ⟨i₀, hw₀, hx₀⟩ := hExists
    have hu₀ : 2 * β * (x i₀ - distMean μ x) * ε ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) hx₀) hε
    have hSumLt :
        ∑ i, μ.w i * Real.log (Real.cosh (2 * β * (x i - distMean μ x) * ε)) <
          ∑ i, μ.w i * ((2 * β * (x i - distMean μ x) * ε) ^ 2 / 2) :=
      Finset.sum_lt_sum
        (fun i _ => mul_le_mul_of_nonneg_left (logCoshLeHalfSq _) (μ.nonneg i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (logCoshLtHalfSq hu₀) hw₀⟩
    have hAlg :
        (1 / β) * ∑ i, μ.w i * ((2 * β * (x i - distMean μ x) * ε) ^ 2 / 2) =
          2 * β * distVar μ x * ε ^ 2 := by
      unfold distVar
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hβ.ne']
    have hMulLt := mul_lt_mul_of_pos_left hSumLt (one_div_pos.mpr hβ)
    rw [hAlg] at hMulLt
    unfold splitLoss
    have hLe : 2 * β * distVar μ x * ε ^ 2 ≤ ε ^ 2 := by
      nlinarith [sq_pos_of_ne_zero hε]
    linarith

/-- First derivative of `splitLoss β μ x` at `ε`. -/
private def splitLossDeriv (β : ℝ) (μ : FinDist X) (x : X → ℝ) (ε : ℝ) : ℝ :=
  2 * ε - 2 * ∑ i, μ.w i * (x i - distMean μ x) *
    (Real.sinh (2 * β * (x i - distMean μ x) * ε) / Real.cosh (2 * β * (x i - distMean μ x) * ε))

private theorem hasDerivAtSplitLoss {β : ℝ} (hβ : 0 < β) (μ : FinDist X) (x : X → ℝ) (ε : ℝ) :
    HasDerivAt (splitLoss β μ x) (splitLossDeriv β μ x ε) ε := by
  have h1 : HasDerivAt (fun t => t ^ 2) (2 * ε) ε := by
    convert hasDerivAt_pow 2 ε using 1
    ring
  have hTerm : ∀ i : X,
      HasDerivAt (fun t => μ.w i * Real.log (Real.cosh (2 * β * (x i - distMean μ x) * t)))
        (μ.w i * (Real.sinh (2 * β * (x i - distMean μ x) * ε) /
          Real.cosh (2 * β * (x i - distMean μ x) * ε) * (2 * β * (x i - distMean μ x)))) ε := by
    intro i
    have hLin : HasDerivAt (fun t => 2 * β * (x i - distMean μ x) * t)
        (2 * β * (x i - distMean μ x)) ε := by
      simpa using (hasDerivAt_id ε).const_mul (2 * β * (x i - distMean μ x))
    exact ((hasDerivAtLogCosh _).comp ε hLin).const_mul (μ.w i)
  have hSum : HasDerivAt
      (fun t => ∑ i, μ.w i * Real.log (Real.cosh (2 * β * (x i - distMean μ x) * t)))
      (∑ i, μ.w i * (Real.sinh (2 * β * (x i - distMean μ x) * ε) /
        Real.cosh (2 * β * (x i - distMean μ x) * ε) * (2 * β * (x i - distMean μ x)))) ε := by
    simpa [Finset.sum_apply] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTerm i)
  have hScaled := hSum.const_mul (1 / β)
  have hRes := h1.sub hScaled
  convert hRes using 1
  unfold splitLossDeriv
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hβ.ne']

private theorem hasDerivAtSplitLossDerivZero (β : ℝ) (μ : FinDist X) (x : X → ℝ) :
    HasDerivAt (splitLossDeriv β μ x) (2 * (1 - 2 * β * distVar μ x)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have hTerm : ∀ i : X,
      HasDerivAt
        (fun t => μ.w i * (x i - distMean μ x) *
          (Real.sinh (2 * β * (x i - distMean μ x) * t) /
            Real.cosh (2 * β * (x i - distMean μ x) * t)))
        (μ.w i * (x i - distMean μ x) * (2 * β * (x i - distMean μ x))) 0 := by
    intro i
    have hLin : HasDerivAt (fun t => 2 * β * (x i - distMean μ x) * t)
        (2 * β * (x i - distMean μ x)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * β * (x i - distMean μ x))
    have hComp := (hasDerivAtTanh (2 * β * (x i - distMean μ x) * 0)).comp 0 hLin
    have hComp' : HasDerivAt
        (fun t => Real.sinh (2 * β * (x i - distMean μ x) * t) /
          Real.cosh (2 * β * (x i - distMean μ x) * t))
        (2 * β * (x i - distMean μ x)) 0 := by
      convert hComp using 1
      simp
    exact hComp'.const_mul (μ.w i * (x i - distMean μ x))
  have hSum : HasDerivAt
      (fun t => ∑ i, μ.w i * (x i - distMean μ x) *
        (Real.sinh (2 * β * (x i - distMean μ x) * t) /
          Real.cosh (2 * β * (x i - distMean μ x) * t)))
      (∑ i, μ.w i * (x i - distMean μ x) * (2 * β * (x i - distMean μ x))) 0 := by
    simpa [Finset.sum_apply] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTerm i)
  have hRes := h1.sub (hSum.const_mul 2)
  convert hRes using 1
  unfold distVar
  rw [show 2 * (1 - 2 * β * ∑ i, μ.w i * (x i - distMean μ x) ^ 2) =
      2 - 2 * (2 * β * ∑ i, μ.w i * (x i - distMean μ x) ^ 2) by ring]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Deterministic-annealing split threshold (`splitPaysIff`).**
At inverse information price `β > 0`, splitting a pooled representation at the mean into two
symmetric points `±ε` of equal weight strictly reduces `splitLoss` if and only if
`1 < 2 * β * distVar μ x`. Unequal or off-centre splits are not covered. -/
theorem splitPaysIff {β : ℝ} (hβ : 0 < β) (μ : FinDist X) (x : X → ℝ) :
    (∃ ε : ℝ, splitLoss β μ x ε < splitLoss β μ x 0) ↔ 1 < 2 * β * distVar μ x := by
  constructor
  · rintro ⟨ε, hLt⟩
    rw [splitLossZero] at hLt
    by_contra hNot
    push Not at hNot
    by_cases hε : ε = 0
    · simp [hε] at hLt
    · exact (splitLossPosOfLeOne hβ μ x hNot hε).not_gt hLt
  · intro hGt
    rw [splitLossZero]
    have hD2 : 2 * (1 - 2 * β * distVar μ x) < 0 := by linarith
    have hDeriv0 := hasDerivAtSplitLossDerivZero β μ x
    have hLim := hDeriv0.tendsto_slope_zero_right
    have hEv : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (splitLossDeriv β μ x (0 + t) - splitLossDeriv β μ x 0) < 0 :=
      hLim.eventually (gt_mem_nhds hD2)
    obtain ⟨δ, hδ, hNeg⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hEv)
    have hDerivNeg : ∀ u : ℝ, 0 < u → u < δ → splitLossDeriv β μ x u < 0 := by
      intro u hu0 huδ
      have hDist : dist u 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
        exact huδ
      have hSlope := hNeg hDist hu0
      have hf0 : splitLossDeriv β μ x 0 = 0 := by simp [splitLossDeriv]
      rw [hf0, zero_add, sub_zero, smul_eq_mul] at hSlope
      nlinarith [inv_pos.mpr hu0]
    have hHalf : 0 < δ / 2 := half_pos hδ
    have hCont : ContinuousOn (splitLoss β μ x) (Set.Icc 0 (δ / 2)) :=
      fun r _ => (hasDerivAtSplitLoss hβ μ x r).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope (splitLoss β μ x) (splitLossDeriv β μ x)
      hHalf hCont (fun r _ => hasDerivAtSplitLoss hβ μ x r)
    have hcNeg : splitLossDeriv β μ x c < 0 := hDerivNeg c hc.1 (lt_trans hc.2 (half_lt_self hδ))
    rw [splitLossZero, sub_zero, sub_zero] at hEq
    refine ⟨δ / 2, ?_⟩
    have hSlopeLt : splitLoss β μ x (δ / 2) / (δ / 2) < 0 := by linarith
    exact (div_neg_iff.mp hSlopeLt).resolve_left (by intro h; linarith) |>.1

/-- **Fixed channel overhead blocks all small splits (`overheadBlocksSmallSplits`).**
For any positive overhead `c₀ > 0`, there exists `δ > 0` (computed directly in the proof from
`c₀`, `β`, and `distVar μ x`) such that no symmetric split with `|ε| < δ` overcomes `c₀`.
Existence of some `δ` already follows from continuity at `0`; the quantitative content is
`splitLossGeQuad`. -/
theorem overheadBlocksSmallSplits {β c₀ : ℝ} (hβ : 0 < β) (hc₀ : 0 < c₀)
    (μ : FinDist X) (x : X → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → splitLoss β μ x 0 ≤ splitLoss β μ x ε + c₀ := by
  rw [splitLossZero]
  by_cases hCrit : 2 * β * distVar μ x ≤ 1
  · refine ⟨1, zero_lt_one, fun ε _ => ?_⟩
    have hGe := splitLossGeQuad hβ μ x ε
    have hNonneg : 0 ≤ (1 - 2 * β * distVar μ x) * ε ^ 2 := mul_nonneg (by linarith) (sq_nonneg ε)
    linarith
  · push Not at hCrit
    let a : ℝ := 2 * β * distVar μ x - 1
    have ha : 0 < a := by dsimp only [a]; linarith
    refine ⟨Real.sqrt (c₀ / a), Real.sqrt_pos.mpr (div_pos hc₀ ha), fun ε hε => ?_⟩
    have hSq : ε ^ 2 < c₀ / a := by
      have hAbs : |ε| ^ 2 < Real.sqrt (c₀ / a) ^ 2 := by
        nlinarith [abs_nonneg ε, Real.sqrt_nonneg (c₀ / a)]
      rw [sq_abs, Real.sq_sqrt (div_pos hc₀ ha).le] at hAbs
      exact hAbs
    have hMul : a * ε ^ 2 < c₀ := by
      have := (lt_div_iff₀' ha).mp hSq
      linarith
    have hGe := splitLossGeQuad hβ μ x ε
    have hNegEq : (1 - 2 * β * distVar μ x) * ε ^ 2 = -(a * ε ^ 2) := by
      dsimp only [a]; ring
    rw [hNegEq] at hGe
    linarith

/-- **Concrete valley-barrier witness (`largeSplitOvercomesOverhead`).**
For a fair two-point source `±1` at `β = 1` and fixed overhead `c₀ = 1 / 4`, every small split
`|ε| < 1 / 2` is strictly blocked by the overhead, yet the large split `ε = 1` strictly overcomes
it. -/
theorem largeSplitOvercomesOverhead :
    let μ : FinDist Bool := uniformDist Bool
    let x : Bool → ℝ := fun b => if b then 1 else -1
    (∀ ε : ℝ, |ε| < 1 / 2 → splitLoss 1 μ x 0 < splitLoss 1 μ x ε + 1 / 4) ∧
    (splitLoss 1 μ x 1 + 1 / 4 < splitLoss 1 μ x 0) := by
  intro μ x
  have hMean : distMean μ x = 0 := by
    simp [distMean, μ, x, uniformDist]
  have hVar : distVar μ x = 1 := by
    unfold distVar
    rw [hMean]
    simp [μ, x, uniformDist]
  constructor
  · intro ε hε
    rw [splitLossZero]
    have hGe := splitLossGeQuad zero_lt_one μ x ε
    rw [hVar] at hGe
    have hSq : ε ^ 2 < 1 / 4 := by
      have hAbs : |ε| ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg ε]
      rw [sq_abs] at hAbs
      norm_num at hAbs
      exact hAbs
    linarith
  · rw [splitLossZero]
    have hLoss : splitLoss 1 μ x 1 = 1 - Real.log (Real.cosh 2) := by
      unfold splitLoss
      rw [hMean]
      simp [μ, x, uniformDist]
      ring
    rw [hLoss]
    have hCoshGt : Real.exp 2 / 2 < Real.cosh 2 := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-2)]
    have hLogGt : 2 - Real.log 2 < Real.log (Real.cosh 2) := by
      have h := Real.log_lt_log (div_pos (Real.exp_pos 2) (by norm_num)) hCoshGt
      rw [Real.log_div (Real.exp_pos 2).ne' (by norm_num), Real.log_exp] at h
      exact h
    have hLogTwoLt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
    linarith

end SplitThreshold

/-! ## 2. Signal-Decoder Information Ledger & One-Time-Pad Countermodel -/

section SignalDecoderLedger

/-- Conditional distribution of `(Z, M)` given a realized value `d` of `D`. If `d` has zero mass,
returns an arbitrary fixed fallback distribution `dflt`. -/
def condSlice {Z D M : Type*} [Fintype Z] [Fintype D] [Fintype M]
    (J : FinDist (Z × D × M)) (d : D) (dflt : FinDist (Z × M)) : FinDist (Z × M) :=
  let pd := (pushMap (fun t : Z × D × M => t.2.1) J).w d
  if h : 0 < pd then
    { w zm := J.w (zm.1, d, zm.2) / pd
      nonneg zm := div_nonneg (J.nonneg _) h.le
      sumEqOne := by
        rw [← Finset.sum_div]
        have hEq : ∑ zm : Z × M, J.w (zm.1, d, zm.2) = pd := by
          dsimp only [pd, pushMap]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          simp
        rw [hEq, div_self h.ne'] }
  else dflt

/-- Conditional mutual information `I(Z; M | D)` of a finite joint law `J` on `Z × D × M`,
defined as the `D`-marginal expectation of slice mutual information. -/
def condMutualInfo {Z D M : Type*} [Fintype Z] [Fintype D] [Fintype M]
    (J : FinDist (Z × D × M)) : ℝ :=
  if hNE : Nonempty (Z × M) then
    let dflt := uniformDist (Z × M)
    ∑ d : D, (pushMap (fun t : Z × D × M => t.2.1) J).w d * mutualInfo (condSlice J d dflt)
  else 0

theorem condMutualInfoNonneg {Z D M : Type*} [Fintype Z] [Fintype D] [Fintype M]
    (J : FinDist (Z × D × M)) : 0 ≤ condMutualInfo J := by
  unfold condMutualInfo
  split_ifs with hNE
  · exact Finset.sum_nonneg fun d _ =>
      mul_nonneg ((pushMap _ J).nonneg d) (mutualInfoNonneg _)
  · exact le_rfl

theorem condMutualInfoLeLogCard {Z D M : Type*} [Fintype Z] [Fintype D] [Fintype M]
    (J : FinDist (Z × D × M)) : condMutualInfo J ≤ Real.log (Fintype.card M) := by
  unfold condMutualInfo
  split_ifs with hNE
  · calc ∑ d : D, (pushMap (fun t : Z × D × M => t.2.1) J).w d *
            mutualInfo (condSlice J d (uniformDist (Z × M)))
        ≤ ∑ d : D, (pushMap (fun t : Z × D × M => t.2.1) J).w d * Real.log (Fintype.card M) := by
          refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ ((pushMap _ J).nonneg d)
          rw [mutualInfoEqEntropySub]
          have h1 : shannonEntropy (margFst (condSlice J d (uniformDist (Z × M)))) ≤
              shannonEntropy (condSlice J d (uniformDist (Z × M))) := by
            have := condEntropyNonneg (pushMap Prod.swap (condSlice J d (uniformDist (Z × M))))
            have hSwap : shannonEntropy (pushMap Prod.swap (condSlice J d (uniformDist (Z × M)))) =
                shannonEntropy (condSlice J d (uniformDist (Z × M))) :=
              shannonEntropyPushMapEqOfInjective Prod.swap Prod.swap_injective _
            have hMarg : margSnd (pushMap Prod.swap (condSlice J d (uniformDist (Z × M)))) =
                margFst (condSlice J d (uniformDist (Z × M))) := by
              rw [margSndEqPushMap, margFstEqPushMap, ← pushMapComp]; rfl
            rw [condEntropy, hSwap, hMarg] at this
            linarith
          have h2 : shannonEntropy (margSnd (condSlice J d (uniformDist (Z × M)))) ≤
              Real.log (Fintype.card M) := shannonEntropyLeLogCard _
          linarith
      _ = (∑ d : D, (pushMap (fun t : Z × D × M => t.2.1) J).w d) * Real.log (Fintype.card M) :=
          (Finset.sum_mul _ _ _).symm
      _ = Real.log (Fintype.card M) := by rw [(pushMap _ J).sumEqOne, one_mul]
  · have hEmpty : IsEmpty Z ∨ IsEmpty M := by
      rw [not_nonempty_iff] at hNE
      by_contra h
      push Not at h
      obtain ⟨z⟩ := h.1
      obtain ⟨m⟩ := h.2
      exact IsEmpty.false (z, m)
    have hZero : ∑ t : Z × D × M, J.w t = 0 := by
      rcases hEmpty with hZ | hM
      · haveI := hZ; exact Finset.sum_eq_zero fun t _ => (IsEmpty.false t.1).elim
      · haveI := hM; exact Finset.sum_eq_zero fun t _ => (IsEmpty.false t.2.2).elim
    linarith [J.sumEqOne]

/-- Universe-polymorphic helper: weighted conditional entropy of `A` given `D` equals
joint entropy minus marginal entropy of `D`. -/
private theorem condEntropyHelper {Z D M A : Type*} [Fintype Z] [Fintype D] [Fintype M] [Fintype A]
    (J : FinDist (Z × D × M)) (f : Z × D × M → A) (g : A × D → ℝ)
    (hg : ∀ d a, g (a, d) = ∑ t : Z × D × M, if f t = a ∧ t.2.1 = d then J.w t else 0) :
    let pD := pushMap (fun t : Z × D × M => t.2.1) J
    ∑ d : D, pD.w d * (-∑ a : A, (g (a, d) / pD.w d) * Real.log (g (a, d) / pD.w d)) =
      (-∑ a : A, ∑ d : D, g (a, d) * Real.log (g (a, d))) - shannonEntropy pD := by
  intro pD
  have hSumA : ∀ d : D, ∑ a : A, g (a, d) = pD.w d := by
    intro d
    simp_rw [hg]
    rw [Finset.sum_comm]
    dsimp only [pD, pushMap]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases htd : t.2.1 = d
    · simp [htd]
    · simp [htd]
  unfold shannonEntropy
  rw [sub_neg_eq_add]
  have hRhs :
      (-∑ a : A, ∑ d : D, g (a, d) * Real.log (g (a, d))) +
        ∑ d : D, pD.w d * Real.log (pD.w d) =
      ∑ d : D, (pD.w d * Real.log (pD.w d) - ∑ a : A, g (a, d) * Real.log (g (a, d))) := by
    rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a d => g (a, d) * Real.log (g (a, d)))]
    ring
  rw [hRhs]
  refine Finset.sum_congr rfl fun d _ => ?_
  rcases (pD.nonneg d).eq_or_lt with hd0 | hdPos
  · have hg0 : ∀ a : A, g (a, d) = 0 := fun a => by
      have hnn : ∀ b : A, 0 ≤ g (b, d) := fun b => by
        rw [hg]
        exact Finset.sum_nonneg fun t _ => by split_ifs; exact J.nonneg t; exact le_rfl
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn b)).mp
        ((hSumA d).trans hd0.symm) a (Finset.mem_univ a)
    simp [← hd0, hg0]
  · rw [mul_neg, Finset.mul_sum]
    have hTerm : ∀ a : A,
        pD.w d * (g (a, d) / pD.w d * Real.log (g (a, d) / pD.w d)) =
          g (a, d) * Real.log (g (a, d)) - g (a, d) * Real.log (pD.w d) := by
      intro a
      by_cases ha0 : g (a, d) = 0
      · simp [ha0]
      · rw [Real.log_div ha0 hdPos.ne']
        field_simp [hdPos.ne']
    simp_rw [hTerm, Finset.sum_sub_distrib, ← Finset.sum_mul, hSumA d]
    ring

/-- Exact entropy form of the conditional mutual information chain rule:
`I(Z; D, M) = I(Z; D) + I(Z; M | D)`. -/
theorem mutualInfoPairChain {Z D M : Type*} [Fintype Z] [Fintype D] [Fintype M]
    (J : FinDist (Z × D × M)) :
    mutualInfo (pushMap (fun t : Z × D × M => (t.1, t.2)) J) =
      mutualInfo (pushMap (fun t : Z × D × M => (t.1, t.2.1)) J) + condMutualInfo J := by
  by_cases hNE : Nonempty (Z × M)
  · haveI := hNE
    let dflt := uniformDist (Z × M)
    let pD := pushMap (fun t : Z × D × M => t.2.1) J
    have hSlice : ∀ d : D,
        pD.w d * mutualInfo (condSlice J d dflt) =
          pD.w d * (shannonEntropy (margFst (condSlice J d dflt)) +
            shannonEntropy (margSnd (condSlice J d dflt)) -
            shannonEntropy (condSlice J d dflt)) := fun d => by
      rw [mutualInfoEqEntropySub]
    -- Apply condEntropyHelper to Z, M, and (Z, M)
    have hZ : ∑ d : D, pD.w d * shannonEntropy (margFst (condSlice J d dflt)) =
        shannonEntropy (pushMap (fun t : Z × D × M => (t.1, t.2.1)) J) - shannonEntropy pD := by
      let gZ : Z × D → ℝ := fun zd => (pushMap (fun t : Z × D × M => (t.1, t.2.1)) J).w zd
      have hgZ : ∀ d z, gZ (z, d) = ∑ t : Z × D × M, if t.1 = z ∧ t.2.1 = d then J.w t else 0 := by
        intro d z
        dsimp only [gZ, pushMap]
        refine Finset.sum_congr rfl fun t _ => by simp [Prod.ext_iff]
      have hStep := condEntropyHelper J (fun t => t.1) gZ hgZ
      have hLhsEq : ∑ d : D, pD.w d * shannonEntropy (margFst (condSlice J d dflt)) =
          ∑ d : D, pD.w d * (-∑ z : Z, (gZ (z, d) / pD.w d) * Real.log (gZ (z, d) / pD.w d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rcases (pD.nonneg d).eq_or_lt with hd0 | hdPos
        · simp [← hd0]
        · congr 1
          have hSliceW : ∀ z : Z, (margFst (condSlice J d dflt)).w z = gZ (z, d) / pD.w d := by
            intro z
            dsimp only [margFst, condSlice]
            have hPos : 0 < (pushMap (fun t : Z × D × M => t.2.1) J).w d := hdPos
            simp only [hPos, ↓reduceDIte]
            have hSumEq : ∑ m : M, J.w (z, d, m) = gZ (z, d) := by
              rw [hgZ, Fintype.sum_prod_type]
              simp_rw [Fintype.sum_prod_type]
              symm
              refine (Finset.sum_eq_single z (fun z' _ hz' => by simp [hz'])
                (fun h => absurd (Finset.mem_univ z) h)).trans ?_
              refine (Finset.sum_eq_single d (fun d' _ hd' => by simp [hd'])
                (fun h => absurd (Finset.mem_univ d) h)).trans ?_
              simp
            rw [← Finset.sum_div, hSumEq]
          unfold shannonEntropy
          congr 1
          refine Finset.sum_congr rfl fun z _ => by rw [hSliceW z]
      rw [hLhsEq, hStep]
      congr 1
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
    have hM : ∑ d : D, pD.w d * shannonEntropy (margSnd (condSlice J d dflt)) =
        shannonEntropy (pushMap (fun t : Z × D × M => t.2) J) - shannonEntropy pD := by
      let gM : M × D → ℝ := fun md => (pushMap (fun t : Z × D × M => t.2) J).w (md.2, md.1)
      have hgM : ∀ d m, gM (m, d) = ∑ t : Z × D × M, if t.2.2 = m ∧ t.2.1 = d then J.w t else 0 := by
        intro d m
        dsimp only [gM, pushMap]
        refine Finset.sum_congr rfl fun t _ => by simp [Prod.ext_iff, and_comm]
      have hStep := condEntropyHelper J (fun t => t.2.2) gM hgM
      have hLhsEq : ∑ d : D, pD.w d * shannonEntropy (margSnd (condSlice J d dflt)) =
          ∑ d : D, pD.w d * (-∑ m : M, (gM (m, d) / pD.w d) * Real.log (gM (m, d) / pD.w d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rcases (pD.nonneg d).eq_or_lt with hd0 | hdPos
        · simp [← hd0]
        · congr 1
          have hSliceW : ∀ m : M, (margSnd (condSlice J d dflt)).w m = gM (m, d) / pD.w d := by
            intro m
            dsimp only [margSnd, condSlice]
            have hPos : 0 < (pushMap (fun t : Z × D × M => t.2.1) J).w d := hdPos
            simp only [hPos, ↓reduceDIte]
            have hSumEq : ∑ z : Z, J.w (z, d, m) = gM (m, d) := by
              rw [hgM, Fintype.sum_prod_type]
              simp_rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun z _ => ?_
              symm
              refine (Finset.sum_eq_single d (fun d' _ hd' => by simp [hd'])
                (fun h => absurd (Finset.mem_univ d) h)).trans ?_
              simp
            rw [← Finset.sum_div, hSumEq]
          unfold shannonEntropy
          congr 1
          refine Finset.sum_congr rfl fun m _ => by rw [hSliceW m]
      rw [hLhsEq, hStep]
      congr 1
      unfold shannonEntropy
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hZM : ∑ d : D, pD.w d * shannonEntropy (condSlice J d dflt) =
        shannonEntropy J - shannonEntropy pD := by
      let gZM : (Z × M) × D → ℝ := fun p => J.w (p.1.1, p.2, p.1.2)
      have hgZM : ∀ d zm, gZM (zm, d) =
          ∑ t : Z × D × M, if (t.1, t.2.2) = zm ∧ t.2.1 = d then J.w t else 0 := by
        intro d zm
        dsimp only [gZM]
        symm
        refine (Finset.sum_eq_single (zm.1, d, zm.2) (fun t _ ht => ?_)
          (fun h => absurd (Finset.mem_univ _) h)).trans (by simp)
        have hNe : ¬ ((t.1, t.2.2) = zm ∧ t.2.1 = d) := by
          rintro ⟨h1, h2⟩
          apply ht
          rcases t with ⟨tz, td, tm⟩
          rcases zm with ⟨zz, zm'⟩
          have h1' : tz = zz ∧ tm = zm' := by simpa [Prod.ext_iff] using h1
          exact Prod.ext h1'.1 (Prod.ext h2 h1'.2)
        exact if_neg hNe
      have hStep := condEntropyHelper J (fun t => (t.1, t.2.2)) gZM
        (fun d zm => (hgZM d zm).trans (Finset.sum_congr rfl fun t _ => by congr 1))
      have hLhsEq : ∑ d : D, pD.w d * shannonEntropy (condSlice J d dflt) =
          ∑ d : D, pD.w d * (-∑ zm : Z × M, (gZM (zm, d) / pD.w d) * Real.log (gZM (zm, d) / pD.w d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rcases (pD.nonneg d).eq_or_lt with hd0 | hdPos
        · simp [← hd0]
        · congr 1
          have hSliceW : ∀ zm : Z × M, (condSlice J d dflt).w zm = gZM (zm, d) / pD.w d := by
            intro zm
            dsimp only [condSlice, gZM]
            have hPos : 0 < (pushMap (fun t : Z × D × M => t.2.1) J).w d := hdPos
            simp only [hPos, ↓reduceDIte]
            rfl
          unfold shannonEntropy
          congr 1
          refine Finset.sum_congr rfl fun zm _ => by rw [hSliceW zm]
      rw [hLhsEq, hStep]
      congr 1
      unfold shannonEntropy
      congr 1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
    -- Combine the three conditional entropies with `mutualInfoEqEntropySub`
    have hCMI : condMutualInfo J =
        shannonEntropy (pushMap (fun t : Z × D × M => (t.1, t.2.1)) J) +
        shannonEntropy (pushMap (fun t : Z × D × M => t.2) J) -
        shannonEntropy J - shannonEntropy pD := by
      unfold condMutualInfo
      simp only [hNE, ↓reduceDIte]
      calc ∑ d : D, pD.w d * mutualInfo (condSlice J d dflt)
          = ∑ d : D, (pD.w d * shannonEntropy (margFst (condSlice J d dflt)) +
              pD.w d * shannonEntropy (margSnd (condSlice J d dflt)) -
              pD.w d * shannonEntropy (condSlice J d dflt)) := by
            refine Finset.sum_congr rfl fun d _ => by rw [hSlice d]; ring
        _ = (∑ d : D, pD.w d * shannonEntropy (margFst (condSlice J d dflt))) +
            (∑ d : D, pD.w d * shannonEntropy (margSnd (condSlice J d dflt))) -
            (∑ d : D, pD.w d * shannonEntropy (condSlice J d dflt)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = _ := by rw [hZ, hM, hZM]; ring
    have hIdMap : pushMap (fun t : Z × D × M => (t.1, t.2)) J = J := by
      have : (fun t : Z × D × M => (t.1, t.2)) = id := funext fun _ => rfl
      rw [this, pushMapId]
    have hH_ZDM : shannonEntropy (pushMap (fun t : Z × D × M => (t.1, t.2)) J) = shannonEntropy J :=
      congrArg shannonEntropy hIdMap
    have hMF_ZDM : margFst (pushMap (fun t : Z × D × M => (t.1, t.2)) J) =
        pushMap (fun t : Z × D × M => t.1) J := by
      rw [margFstEqPushMap, ← pushMapComp]; rfl
    have hMS_ZDM : margSnd (pushMap (fun t : Z × D × M => (t.1, t.2)) J) =
        pushMap (fun t : Z × D × M => t.2) J := by
      rw [margSndEqPushMap, ← pushMapComp]; rfl
    have hMF_ZD : margFst (pushMap (fun t : Z × D × M => (t.1, t.2.1)) J) =
        pushMap (fun t : Z × D × M => t.1) J := by
      rw [margFstEqPushMap, ← pushMapComp]; rfl
    have hMS_ZD : margSnd (pushMap (fun t : Z × D × M => (t.1, t.2.1)) J) = pD := by
      rw [margSndEqPushMap, ← pushMapComp]; rfl
    rw [mutualInfoEqEntropySub, mutualInfoEqEntropySub, hMF_ZDM, hMS_ZDM, hH_ZDM,
      hMF_ZD, hMS_ZD, hCMI]
    ring
  · have hEmpty : IsEmpty Z ∨ IsEmpty M := by
      rw [not_nonempty_iff] at hNE
      by_contra h
      push Not at h
      obtain ⟨z⟩ := h.1
      obtain ⟨m⟩ := h.2
      exact IsEmpty.false (z, m)
    have hZero : ∑ t : Z × D × M, J.w t = 0 := by
      rcases hEmpty with hZ | hM
      · haveI := hZ; exact Finset.sum_eq_zero fun t _ => (IsEmpty.false t.1).elim
      · haveI := hM; exact Finset.sum_eq_zero fun t _ => (IsEmpty.false t.2.2).elim
    linarith [J.sumEqOne]

/-- Helper: `undecided + I(W; Z) = H(Z)`. -/
theorem undecidedAddMutualInfoEqEntropy {W Z : Type*} [Fintype W] [Fintype Z]
    (μ : FinDist W) (P : FinKernel W Z) :
    undecided μ P + mutualInfo (jointOfKernel μ P) = shannonEntropy (pushKernel P μ) := by
  rw [← rateMatched]
  unfold undecided
  have hSub : ∀ w : W, μ.w w * klDiv (P w) (pushKernel P μ) =
      -(∑ z, μ.w w * (P w).w z * Real.log ((pushKernel P μ).w z)) - μ.w w * shannonEntropy (P w) := by
    intro w
    rw [klDivEqSubEntropy, mul_sub, mul_neg, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun z _ => by ring
  simp_rw [hSub, Finset.sum_sub_distrib, add_sub_cancel]
  rw [Finset.sum_neg_distrib]
  unfold shannonEntropy
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun w z => μ.w w * (P w).w z * Real.log ((pushKernel P μ).w z))]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul]
  rfl

/-- **Exact signal-decoder reader-loss split (`readerLossSplit`).**
For any source `μ : FinDist W`, target kernel `P : FinKernel W Z`, channel `KDM : FinKernel W (D × M)`,
and reader `q : FinKernel (D × M) Z`:
`loss = H(Z) - I(Z; D) - I(Z; M | D) + misread`.
(Note: holds algebraically for Lean's total `Real.log` where `Real.log 0 = 0`; the cross-entropy
and KL interpretation requires support inclusion `AbsCont (posterior μ P KDM dm) (q dm)`.) -/
theorem readerLossSplit {W D M Z : Type*} [Fintype W] [Fintype D] [Fintype M] [Fintype Z]
    (μ : FinDist W) (P : FinKernel W Z) (KDM : FinKernel W (D × M))
    (q : FinKernel (D × M) Z) :
    let J : FinDist (Z × D × M) :=
      pushMap (fun t : (D × M) × Z => (t.2, t.1))
        (jointOfKernel (pushKernel KDM μ) (posterior μ P KDM))
    loss μ P KDM q =
      shannonEntropy (pushKernel P μ)
        - mutualInfo (pushMap (fun t : Z × D × M => (t.1, t.2.1)) J)
        - condMutualInfo J
        + misread μ P KDM q := by
  intro J
  have hSwapMI :
      mutualInfo (jointOfKernel (pushKernel KDM μ) (posterior μ P KDM)) =
        mutualInfo (pushMap (fun t : Z × D × M => (t.1, t.2)) J) := by
    let Q := jointOfKernel (pushKernel KDM μ) (posterior μ P KDM)
    have hEq : pushMap (fun t : Z × D × M => (t.1, t.2)) J = pushMap Prod.swap Q := by
      dsimp only [J]
      rw [← pushMapComp]
      rfl
    rw [hEq, mutualInfoEqEntropySub, mutualInfoEqEntropySub]
    have hH : shannonEntropy (pushMap Prod.swap Q) = shannonEntropy Q :=
      shannonEntropyPushMapEqOfInjective Prod.swap Prod.swap_injective Q
    have hF : margFst (pushMap Prod.swap Q) = margSnd Q := by
      rw [margFstEqPushMap, margSndEqPushMap, ← pushMapComp]; rfl
    have hS : margSnd (pushMap Prod.swap Q) = margFst Q := by
      rw [margSndEqPushMap, margFstEqPushMap, ← pushMapComp]; rfl
    rw [hH, hF, hS, add_comm]
  rw [threeParts, gapEqInformationLoss, hSwapMI, mutualInfoPairChain J]
  linarith [undecidedAddMutualInfoEqEntropy μ P]

/-- Joint distribution of `(Θ, W, D)` where `W` and `D` are conditionally independent given `Θ`. -/
def regimeJoint {Θ W D : Type*} [Fintype Θ] [Fintype W] [Fintype D]
    (π : FinDist Θ) (KW : FinKernel Θ W) (KD : FinKernel Θ D) : FinDist (Θ × W × D) :=
  jointOfKernel π (fun θ =>
    { w wd := (KW θ).w wd.1 * (KD θ).w wd.2
      nonneg wd := mul_nonneg ((KW θ).nonneg wd.1) ((KD θ).nonneg wd.2)
      sumEqOne := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (KD θ).sumEqOne, mul_one, (KW θ).sumEqOne] })

/-- **Embedded-decoder lower bound (`embeddedBound`).**
When the decoder state `D` depends on `(Θ, W)` only through the regime `Θ` (conditional
independence `W ⊥ D | Θ`), the target `Z` depends on `(Θ, W, D)` only through `W`, the message
depends only on `(W, D)`, and the reader `q` rules out nothing the posterior allows at any record,
null records included:
`H(Z) ≤ loss + log |M| + I(Θ; D)`.
So when `H(Z)` exceeds `log |M|` plus the loss, the decoder must already hold at least the
difference as information about the regime. Necessary, not sufficient; silent on its size. -/
theorem embeddedBound {Θ W D M Z : Type*}
    [Fintype Θ] [Fintype W] [Fintype D] [Fintype M] [Fintype Z]
    (π : FinDist Θ) (KW : FinKernel Θ W) (P : FinKernel W Z)
    (KD : FinKernel Θ D) (KM : FinKernel (W × D) M)
    (q : FinKernel (D × M) Z)
    (hSupp : ∀ dm, AbsCont
      (posterior (regimeJoint π KW KD) (fun t => P t.2.1)
        (fun t => pushMap (fun m => (t.2.2, m)) (KM t.2)) dm)
      (q dm)) :
    let μTWD := regimeJoint π KW KD
    let KDM : FinKernel (Θ × W × D) (D × M) :=
      fun t => pushMap (fun m => (t.2.2, m)) (KM t.2)
    shannonEntropy (pushKernel (fun t => P t.2.1) μTWD) ≤
      loss μTWD (fun t => P t.2.1) KDM q + Real.log (Fintype.card M) +
        mutualInfo (jointOfKernel π KD) := by
  intro μTWD KDM
  let J : FinDist (Z × D × M) :=
    pushMap (fun t : (D × M) × Z => (t.2, t.1))
      (jointOfKernel (pushKernel KDM μTWD) (posterior μTWD (fun t => P t.2.1) KDM))
  have hSplit := readerLossSplit μTWD (fun t => P t.2.1) KDM q
  have hMisNonneg : 0 ≤ misread μTWD (fun t => P t.2.1) KDM q := misreadNonneg hSupp
  have hCMI := condMutualInfoLeLogCard J
  have hDPI : mutualInfo (pushMap (fun t : Z × D × M => (t.1, t.2.1)) J) ≤
      mutualInfo (jointOfKernel π KD) := by
    let PT : FinKernel Θ Z := fun θ => pushKernel P (KW θ)
    have hGap := gapNonneg π KD PT
    rw [gapEqInformationLoss] at hGap
    have hEqLaw :
        pushMap (fun t : Z × D × M => (t.1, t.2.1)) J =
          jointOfKernel (pushKernel PT π) (posterior π KD PT) := by
      refine FinDist.ext fun zd => ?_
      change (pushMap (fun t : Z × D × M => (t.1, t.2.1))
          (pushMap (fun t : (D × M) × Z => (t.2, t.1))
            (jointOfKernel (pushKernel KDM μTWD) (posterior μTWD (fun t => P t.2.1) KDM)))).w zd =
        (pushKernel PT π).w zd.1 * (posterior π KD PT zd.1).w zd.2
      rw [← pushMapComp, posteriorJointIdentity]
      dsimp only [pushMap, Function.comp_def, jointOfKernel]
      have hSum :
          ∑ a : (D × M) × Z,
            (if (a.2, a.1.1) = zd then
              (pushKernel KDM μTWD).w a.1 * (posterior μTWD (fun t => P t.2.1) KDM a.1).w a.2
            else 0) =
          ∑ m : M,
            (pushKernel KDM μTWD).w (zd.2, m) *
              (posterior μTWD (fun t => P t.2.1) KDM (zd.2, m)).w zd.1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single zd.2]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single zd.1]
          · simp
          · intro z' _ hz'; simp [Prod.ext_iff, hz']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d' _ hd'
          refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun z' _ => ?_
          simp [Prod.ext_iff, hd']
        · intro h; exact absurd (Finset.mem_univ _) h
      refine (Finset.sum_congr rfl fun a _ => ?_).trans (hSum.trans ?_)
      · by_cases hEq : (a.2, a.1.1) = zd <;> simp [hEq]
      simp_rw [posteriorJointIdentity]
      rw [Finset.sum_comm]
      change ∑ t : Θ × W × D, ∑ m : M,
          μTWD.w t * (KDM t).w (zd.2, m) * (P t.2.1).w zd.1 =
        ∑ θ : Θ, π.w θ * (PT θ).w zd.1 * (KD θ).w zd.2
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Fintype.sum_prod_type]
      dsimp only [μTWD, regimeJoint, jointOfKernel, KDM, pushMap, PT, pushKernel]
      have hDecEq :
          ∑ w : W, ∑ d : D, ∑ m : M,
              (π.w θ * ((KW θ).w w * (KD θ).w d) *
                ∑ a : M, @ite ℝ (((θ, w, d).2.2, a) = (zd.2, m)) (Classical.propDecidable _)
                  ((KM (w, d)).w a) 0) * (P w).w zd.1 =
          ∑ w : W, ∑ d : D, ∑ m : M,
              (π.w θ * ((KW θ).w w * (KD θ).w d) *
                ∑ a : M, (if (d, a) = (zd.2, m) then (KM (w, d)).w a else 0)) * (P w).w zd.1 :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun m _ => by
            congr 2
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hEq : (d, a) = (zd.2, m) <;> simp [hEq]
      refine hDecEq.trans ?_
      calc ∑ w : W, ∑ d : D, ∑ m : M,
              π.w θ * ((KW θ).w w * (KD θ).w d) *
                (∑ m' : M, if (d, m') = (zd.2, m) then (KM (w, d)).w m' else 0) * (P w).w zd.1
          = ∑ w : W, ∑ m : M,
              π.w θ * ((KW θ).w w * (KD θ).w zd.2) * (KM (w, zd.2)).w m * (P w).w zd.1 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_eq_single zd.2]
            · refine Finset.sum_congr rfl fun m _ => ?_
              have hm : (∑ m' : M, if (zd.2, m') = (zd.2, m) then (KM (w, zd.2)).w m' else 0) =
                  (KM (w, zd.2)).w m := by simp
              rw [hm]
            · intro d' _ hd'
              refine Finset.sum_eq_zero fun m _ => ?_
              simp [Prod.ext_iff, hd']
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ w : W, (π.w θ * ((KW θ).w w * (P w).w zd.1) * (KD θ).w zd.2) *
              ∑ m : M, (KM (w, zd.2)).w m := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = π.w θ * (∑ w : W, (KW θ).w w * (P w).w zd.1) * (KD θ).w zd.2 := by
            simp_rw [(KM _).sumEqOne, mul_one]
            rw [Finset.mul_sum, Finset.sum_mul]
    rw [hEqLaw]
    linarith
  linarith

/-- When the decoder state `D` is independent of the regime `Θ`, `I(Θ; D) = 0`, so
`H(Z) ≤ loss + log |M|` regardless of how large `|D|` is. For a one-point `D` this is already in
`BelievableWords.fewWordsLeaveAGap`; what is added here is the decoder state. -/
theorem independentDecoderBound {Θ W D M Z : Type*}
    [Fintype Θ] [Fintype W] [Fintype D] [Fintype M] [Fintype Z]
    (π : FinDist Θ) (KW : FinKernel Θ W) (P : FinKernel W Z)
    (ν : FinDist D) (KM : FinKernel (W × D) M)
    (q : FinKernel (D × M) Z)
    (hSupp : ∀ dm, AbsCont
      (posterior (regimeJoint π KW (fun _ => ν)) (fun t => P t.2.1)
        (fun t => pushMap (fun m => (t.2.2, m)) (KM t.2)) dm)
      (q dm)) :
    let μTWD := regimeJoint π KW (fun _ => ν)
    let KDM : FinKernel (Θ × W × D) (D × M) :=
      fun t => pushMap (fun m => (t.2.2, m)) (KM t.2)
    shannonEntropy (pushKernel (fun t => P t.2.1) μTWD) ≤
      loss μTWD (fun t => P t.2.1) KDM q + Real.log (Fintype.card M) := by
  intro μTWD KDM
  have hB := embeddedBound π KW P (fun _ => ν) KM q hSupp
  have hZero : mutualInfo (jointOfKernel π (fun _ => ν)) = 0 := by
    rw [mutualInfoEqZeroIff, margFstJointOfKernel, margSndJointOfKernel]
    refine FinDist.ext fun p => ?_
    change π.w p.1 * ν.w p.2 = π.w p.1 * ∑ θ, π.w θ * ν.w p.2
    rw [← Finset.sum_mul, π.sumEqOne, one_mul]
  rw [hZero] at hB
  dsimp only at hB
  linarith

/-- **One-time-pad countermodel (`oneTimePadCountermodel`).**
With fair bit `Z`, independent fair decoder bit `D`, and signal `M = xor Z D`:
- `I(Z; M) = 0`,
- `I(Z; D) = 0`,
- yet `I(Z; M | D) = Real.log 2`!
Thus `I(Z; M)` alone cannot serve as the reader's information ledger entry. -/
theorem oneTimePadCountermodel :
    let J : FinDist (Bool × Bool × Bool) :=
      { w t := if t.2.2 = xor t.1 t.2.1 then (1 / 4 : ℝ) else 0
        nonneg t := by split_ifs <;> norm_num
        sumEqOne := by
          simp only [Fintype.sum_prod_type, Fintype.sum_bool]
          norm_num }
    mutualInfo (pushMap (fun t : Bool × Bool × Bool => (t.1, t.2.2)) J) = 0 ∧
    mutualInfo (pushMap (fun t : Bool × Bool × Bool => (t.1, t.2.1)) J) = 0 ∧
    condMutualInfo J = Real.log 2 := by
  intro J
  have hZM : pushMap (fun t : Bool × Bool × Bool => (t.1, t.2.2)) J =
      prodDist (uniformDist Bool) (uniformDist Bool) := by
    refine FinDist.ext fun p => ?_
    rcases p with ⟨z, m⟩
    cases z <;> cases m <;>
      simp [pushMap, J, prodDist, uniformDist, Fintype.sum_prod_type] <;>
      norm_num
  have hZD : pushMap (fun t : Bool × Bool × Bool => (t.1, t.2.1)) J =
      prodDist (uniformDist Bool) (uniformDist Bool) := by
    refine FinDist.ext fun p => ?_
    rcases p with ⟨z, d⟩
    cases z <;> cases d <;>
      simp [pushMap, J, prodDist, uniformDist, Fintype.sum_prod_type] <;>
      norm_num
  have hMI_ZM : mutualInfo (pushMap (fun t : Bool × Bool × Bool => (t.1, t.2.2)) J) = 0 := by
    rw [hZM, mutualInfoEqZeroIff, margFstProdDist, margSndProdDist]
  have hMI_ZD : mutualInfo (pushMap (fun t : Bool × Bool × Bool => (t.1, t.2.1)) J) = 0 := by
    rw [hZD, mutualInfoEqZeroIff, margFstProdDist, margSndProdDist]
  have hChain := mutualInfoPairChain J
  rw [hMI_ZD, zero_add] at hChain
  have hH_ZDM : shannonEntropy (pushMap (fun t : Bool × Bool × Bool => (t.1, t.2)) J) =
      2 * Real.log 2 := by
    rw [shannonEntropyPushMapEqOfInjective (fun t => (t.1, t.2)) (fun _ _ h => h) J]
    unfold shannonEntropy
    simp only [J, Fintype.sum_prod_type, Fintype.sum_bool]
    have h4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    norm_num [h4]
    ring
  have hMF : margFst (pushMap (fun t : Bool × Bool × Bool => (t.1, t.2)) J) = uniformDist Bool := by
    refine FinDist.ext fun z => ?_
    cases z <;>
      simp [margFst, pushMap, J, uniformDist, Fintype.sum_prod_type] <;>
      norm_num
  have hMS : margSnd (pushMap (fun t : Bool × Bool × Bool => (t.1, t.2)) J) =
      uniformDist (Bool × Bool) := by
    refine FinDist.ext fun dm => ?_
    rcases dm with ⟨d, m⟩
    cases d <;> cases m <;>
      simp [margSnd, pushMap, J, uniformDist]
  have hH_F : shannonEntropy (uniformDist Bool) = Real.log 2 := by
    rw [shannonEntropyUniformDist, Fintype.card_bool]; norm_num
  have hH_S : shannonEntropy (uniformDist (Bool × Bool)) = 2 * Real.log 2 := by
    rw [shannonEntropyUniformDist, Fintype.card_prod, Fintype.card_bool]
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [mutualInfoEqEntropySub, hMF, hMS, hH_F, hH_S, hH_ZDM] at hChain
  exact ⟨hMI_ZM, hMI_ZD, by linarith⟩

/-- Length-`n` trajectory type, represented as `Fin n → Z` (built-in `Fintype`, no recursive instance). -/
abbrev SeqPath (Z : Type*) (n : ℕ) : Type _ := Fin n → Z

private theorem sumSeqSucc {Z : Type*} [Fintype Z] {n : ℕ} (f : SeqPath Z (n + 1) → ℝ) :
    ∑ t : SeqPath Z (n + 1), f t = ∑ z : Z, ∑ t : SeqPath Z n, f (Fin.cons z t) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Z)
    (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm

/-- Appends a length-`n` trajectory onto a latest-first history `h`. -/
def seqHist {Z : Type*} (h : List Z) : {n : ℕ} → SeqPath Z n → List Z
  | 0, _ => h
  | _ + 1, t => seqHist (t 0 :: h) (Fin.tail t)

/-- Distribution over length-`n` trajectories induced by a rule `R` starting from history `h`. -/
def seqDist {Z : Type*} [Fintype Z] (R : Rule Z) : (n : ℕ) → List Z → FinDist (SeqPath Z n)
  | 0, _ =>
    { w _ := 1
      nonneg _ := zero_le_one
      sumEqOne := by simp }
  | n + 1, h =>
    { w t := (R h).w (t 0) * (seqDist R n (t 0 :: h)).w (Fin.tail t)
      nonneg t := mul_nonneg ((R h).nonneg (t 0)) ((seqDist R n (t 0 :: h)).nonneg (Fin.tail t))
      sumEqOne := by
        rw [sumSeqSucc]
        simp_rw [Fin.cons_zero, Fin.tail_cons]
        calc ∑ z : Z, ∑ t : SeqPath Z n, (R h).w z * (seqDist R n (z :: h)).w t
            = ∑ z : Z, (R h).w z * ∑ t : SeqPath Z n, (seqDist R n (z :: h)).w t :=
              Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ z : Z, (R h).w z := Finset.sum_congr rfl fun z _ => by
              rw [(seqDist R n (z :: h)).sumEqOne, mul_one]
          _ = 1 := (R h).sumEqOne }

theorem treeExpEqSeqSum {Z : Type*} [Fintype Z] (R : Rule Z) (f : List Z → ℝ) :
    ∀ (n : ℕ) (h : List Z),
      treeExp R f h n = ∑ t : SeqPath Z n, (seqDist R n h).w t * f (seqHist h t)
  | 0, h => by
    rw [treeExpZero]
    simp [seqDist, seqHist]
  | n + 1, h => by
    rw [treeExpSucc, sumSeqSucc]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [treeExpEqSeqSum R f n (z :: h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [seqDist, seqHist, Fin.cons_zero, Fin.tail_cons]
    ring

/-- Bayes belief after observing a length-`n` trajectory satisfies the exact joint identity,
unconditionally (including at zero-mass trajectories). -/
theorem seqBeliefJointIdentity {I Z : Type*} [Fintype I] [Fintype Z]
    (w : FinDist I) (S : I → Rule Z) :
    ∀ (n : ℕ) (h₀ : List Z) (t : SeqPath Z n) (i : I),
      (pushKernel (fun j => seqDist (S j) n h₀) (belief w S h₀)).w t *
        (belief w S (seqHist h₀ t)).w i =
      (belief w S h₀).w i * (seqDist (S i) n h₀).w t
  | 0, h₀, _, i => by
    simp only [seqDist, seqHist, pushKernel, mul_one]
    rw [(belief w S h₀).sumEqOne, one_mul]
  | n + 1, h₀, t, i => by
    let z := t 0
    let t' := Fin.tail t
    let b₀ := belief w S h₀
    let b₁ := belief w S (z :: h₀)
    let pz := (pushKernel (fun j => S j h₀) b₀).w z
    have hStep (j : I) : pz * b₁.w j = b₀.w j * (S j h₀).w z :=
      bayesRecoverJointIdentity b₀ (fun a => S a h₀) j z
    have hPush :
        (pushKernel (fun j => seqDist (S j) (n + 1) h₀) b₀).w t =
          pz * (pushKernel (fun j => seqDist (S j) n (z :: h₀)) b₁).w t' := by
      dsimp only [pushKernel, seqDist, z, t']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc b₀.w j * ((S j h₀).w (t 0) * (seqDist (S j) n (t 0 :: h₀)).w (Fin.tail t))
          = (b₀.w j * (S j h₀).w (t 0)) * (seqDist (S j) n (t 0 :: h₀)).w (Fin.tail t) := by ring
        _ = (pz * b₁.w j) * (seqDist (S j) n (t 0 :: h₀)).w (Fin.tail t) := by rw [← hStep j]
        _ = pz * (b₁.w j * (seqDist (S j) n (t 0 :: h₀)).w (Fin.tail t)) := by ring
    change (pushKernel (fun j => seqDist (S j) (n + 1) h₀) b₀).w t *
        (belief w S (seqHist (z :: h₀) t')).w i =
      b₀.w i * ((S i h₀).w z * (seqDist (S i) n (z :: h₀)).w t')
    rw [hPush, mul_assoc, seqBeliefJointIdentity w S n (z :: h₀) t' i, ← mul_assoc, hStep i]
    ring

/-- **Average predictive regret, as an exact identity (`averageMisreadingConservation`).**
The prior-weighted average of `LearningCost.misreading` over `n` steps equals exactly the mutual
information `I(Θ; Z^n)` between the rule index `Θ` and the length-`n` observation sequence. -/
theorem averageMisreadingConservation {I Z : Type*} [Fintype I] [Fintype Z]
    (w : FinDist I) (S : I → Rule Z) (n : ℕ) :
    ∑ i : I, w.w i * misreading w S i n =
      mutualInfo (jointOfKernel w (fun i => seqDist (S i) n [])) := by
  let K : FinKernel I (SeqPath Z n) := fun i => seqDist (S i) n []
  have hJoint : ∀ (i : I) (t : SeqPath Z n),
      (pushKernel K w).w t * (belief w S (seqHist [] t)).w i = w.w i * (K i).w t :=
    fun i t => seqBeliefJointIdentity w S n [] t i
  rw [mutualInfoEqSubCondEntropy, margFstJointOfKernel]
  have hSum : ∑ i : I, w.w i * misreading w S i n =
      shannonEntropy w -
        ∑ i : I, w.w i * treeExp (S i) (fun h => -Real.log ((belief w S h).w i)) [] n := by
    unfold shannonEntropy
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (w.nonneg i).eq_or_lt with hi0 | hiPos
    · simp [← hi0]
    · have hAcc := misreadingBecomesBelief (S := S) n [] hiPos
      change misreading w S i n + _ = -Real.log (w.w i) at hAcc
      linarith [congrArg (fun r => w.w i * r) hAcc]
  rw [hSum]
  congr 1
  -- Show expected posterior entropy equals `condEntropy (jointOfKernel w K)`
  have hExp :
      ∑ i : I, w.w i * treeExp (S i) (fun h => -Real.log ((belief w S h).w i)) [] n =
        ∑ t : SeqPath Z n, (pushKernel K w).w t * shannonEntropy (belief w S (seqHist [] t)) := by
    simp_rw [treeExpEqSeqSum _ _ n [], Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold shannonEntropy
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hj := hJoint i t
    calc w.w i * ((K i).w t * -Real.log ((belief w S (seqHist [] t)).w i))
        = -((w.w i * (K i).w t) * Real.log ((belief w S (seqHist [] t)).w i)) := by ring
      _ = -(((pushKernel K w).w t * (belief w S (seqHist [] t)).w i) *
            Real.log ((belief w S (seqHist [] t)).w i)) := by rw [hj]
      _ = -((pushKernel K w).w t *
            ((belief w S (seqHist [] t)).w i * Real.log ((belief w S (seqHist [] t)).w i))) := by
          ring
  rw [hExp]
  have hCond : condEntropy (jointOfKernel w K) =
      ∑ t : SeqPath Z n, (pushKernel K w).w t * shannonEntropy (belief w S (seqHist [] t)) := by
    unfold condEntropy
    rw [margSndJointOfKernel]
    unfold shannonEntropy
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases ((pushKernel K w).nonneg t).eq_or_lt with ht0 | htPos
    · have hRows0 : ∀ i : I, w.w i * (K i).w t = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (w.nonneg j) ((K j).nonneg t))).mp
          ht0.symm i (Finset.mem_univ i)
      simp [← ht0, jointOfKernel, hRows0]
    · rw [Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      have hTerm : ∀ i : I,
          w.w i * (K i).w t * Real.log (w.w i * (K i).w t) =
            (pushKernel K w).w t * ((belief w S (seqHist [] t)).w i *
              Real.log ((belief w S (seqHist [] t)).w i)) +
            (pushKernel K w).w t * ((belief w S (seqHist [] t)).w i *
              Real.log ((pushKernel K w).w t)) := by
        intro i
        have hj := hJoint i t
        rw [← hj]
        by_cases hb0 : (belief w S (seqHist [] t)).w i = 0
        · simp [hb0]
        · rw [Real.log_mul htPos.ne' hb0]
          ring
      dsimp only [jointOfKernel]
      have hSumT :
          ∑ i : I, -(w.w i * (K i).w t * Real.log (w.w i * (K i).w t)) =
            ∑ i : I, -((pushKernel K w).w t * ((belief w S (seqHist [] t)).w i *
                Real.log ((belief w S (seqHist [] t)).w i))) -
              (pushKernel K w).w t * Real.log ((pushKernel K w).w t) := by
        calc ∑ i : I, -(w.w i * (K i).w t * Real.log (w.w i * (K i).w t))
            = ∑ i : I, (-((pushKernel K w).w t * ((belief w S (seqHist [] t)).w i *
                Real.log ((belief w S (seqHist [] t)).w i))) -
                (pushKernel K w).w t * ((belief w S (seqHist [] t)).w i *
                  Real.log ((pushKernel K w).w t))) :=
              Finset.sum_congr rfl fun i _ => by rw [hTerm i]; ring
          _ = (∑ i : I, -((pushKernel K w).w t * ((belief w S (seqHist [] t)).w i *
                Real.log ((belief w S (seqHist [] t)).w i)))) -
              (pushKernel K w).w t * ((∑ i : I, (belief w S (seqHist [] t)).w i) *
                Real.log ((pushKernel K w).w t)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = _ := by rw [(belief w S (seqHist [] t)).sumEqOne, one_mul]
      rw [hSumT]
      ring
  exact hCond.symm

end SignalDecoderLedger

/-! ## 3. Fixed-Reference Multi-Regime Rate-Distortion Mismatch Law -/

section FixedRefMismatch

/-- **Fixed-reference mismatch law (`fixedRefMismatchLaw`).**
Using a fixed reference law `r` across regimes `θ ~ π` incurs exactly the irreducible regime
mutual information `I(Θ; Z)` plus the reducible marginal mismatch `D_KL(P̄ ‖ r)`. This is
`rateSplit` with `rateOptimalIff`, read with the regime as the source letter. -/
theorem fixedRefMismatchLaw {Θ Z : Type*} [Fintype Θ] [Fintype Z]
    (π : FinDist Θ) (P : FinKernel Θ Z) (r : FinDist Z)
    (hr : AbsCont (pushKernel P π) r) :
    (∑ θ, π.w θ * klDiv (P θ) r =
        mutualInfo (jointOfKernel π P) + klDiv (pushKernel P π) r) ∧
      mutualInfo (jointOfKernel π P) ≤ ∑ θ, π.w θ * klDiv (P θ) r ∧
      (∑ θ, π.w θ * klDiv (P θ) r = mutualInfo (jointOfKernel π P) ↔ pushKernel P π = r) :=
  ⟨rateSplit π P r, rateOptimalIff π P r hr⟩

/-- Any two positive-weight regimes with distinct target laws enforce a strictly positive
fixed-reference penalty. -/
theorem fixedRefPositivePenaltyOfDisagree {Θ Z : Type*} [Fintype Θ] [Fintype Z]
    (π : FinDist Θ) (P : FinKernel Θ Z) {θ₁ θ₂ : Θ}
    (h₁ : 0 < π.w θ₁) (h₂ : 0 < π.w θ₂) (hne : P θ₁ ≠ P θ₂) :
    0 < mutualInfo (jointOfKernel π P) ∧
      ∀ r : FinDist Z, AbsCont (pushKernel P π) r → 0 < ∑ θ, π.w θ * klDiv (P θ) r := by
  have hPos : 0 < mutualInfo (jointOfKernel π P) := by
    refine lt_of_le_of_ne (mutualInfoNonneg _) ?_
    intro hEq
    have hProd := (mutualInfoEqZeroIff (jointOfKernel π P)).mp hEq.symm
    rw [margFstJointOfKernel, margSndJointOfKernel] at hProd
    have hMatch : ∀ θ, 0 < π.w θ → P θ = pushKernel P π := by
      intro θ hθ
      refine FinDist.ext fun z => ?_
      have hW := congrArg (fun q : FinDist (Θ × Z) => q.w (θ, z)) hProd
      exact mul_left_cancel₀ hθ.ne' hW
    exact hne ((hMatch θ₁ h₁).trans (hMatch θ₂ h₂).symm)
  exact ⟨hPos, fun r hr => hPos.trans_le (rateOptimalIff π P r hr).1⟩

/-- **Amortized task-family rate split (`amortizedTaskFamilyRateSplit`).**
Three-term exact decomposition of average fixed-reference rate across tasks `θ ~ π`:
within-task mutual information + irreducible cross-task marginal diversity `I(Θ; Z)` +
reducible mismatch `D_KL(P̄ ‖ r)`.
(Note: holds algebraically for total `Real.log` where `Real.log 0 = 0`; the KL interpretation
requires support inclusion against `r`.) -/
theorem amortizedTaskFamilyRateSplit {Θ X Z : Type*} [Fintype Θ] [Fintype X] [Fintype Z]
    (π : FinDist Θ) (μ : Θ → FinDist X) (W : Θ → FinKernel X Z) (r : FinDist Z) :
    ∑ θ, π.w θ * rate (μ θ) (W θ) r =
      (∑ θ, π.w θ * mutualInfo (jointOfKernel (μ θ) (W θ))) +
        mutualInfo (jointOfKernel π (fun θ => pushKernel (W θ) (μ θ))) +
        klDiv (pushKernel (fun θ => pushKernel (W θ) (μ θ)) π) r := by
  have hInner : ∀ θ, rate (μ θ) (W θ) r =
      mutualInfo (jointOfKernel (μ θ) (W θ)) + klDiv (pushKernel (W θ) (μ θ)) r :=
    fun θ => rateSplit (μ θ) (W θ) r
  simp_rw [hInner, mul_add, Finset.sum_add_distrib]
  have hOuter := rateSplit π (fun θ => pushKernel (W θ) (μ θ)) r
  unfold rate at hOuter
  linarith

/-- Weighted Gibbs optimality gap across a multi-regime task family sharing reference `r`. -/
theorem fixedRefGibbsGap {Θ X Z : Type*} [Fintype Θ] [Fintype X] [Fintype Z]
    (π : FinDist Θ) (μ : Θ → FinDist X) (W : Θ → FinKernel X Z)
    (r : FinDist Z) (d : Θ → X → Z → ℝ) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ θ, 0 < π.w θ → AbsCont (pushKernel (W θ) (μ θ)) r) :
    ∑ θ, π.w θ * (distortion (μ θ) (W θ) (d θ) + (1 / β) * rate (μ θ) (W θ) r -
        potential (μ θ) r (d θ) β) =
      (1 / β) * ∑ θ, π.w θ * ∑ x, (μ θ).w x * klDiv (W θ x) (gibbs r (d θ) β x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rcases (π.nonneg θ).eq_or_lt with h0 | hPos
  · simp [← h0]
  · rw [gibbsGap (μ θ) (W θ) r (d θ) hβ (hr θ hPos)]
    ring

/-- Potential drop when replacing a fixed reference `r` by the induced Gibbs marginal `q`. -/
theorem fixedRefPotentialGapBound {X Z : Type*} [Fintype X] [Fintype Z]
    (μ : FinDist X) (r : FinDist Z) (d : X → Z → ℝ) {β : ℝ} (hβ : 0 < β) :
    let q := pushKernel (gibbs r d β) μ
    potential μ q d β + (1 / β) * klDiv q r ≤ potential μ r d β := by
  intro q
  have hAtt := gibbsAttains μ r d hβ
  rw [rateSplit] at hAtt
  have hLow := lowerBound μ (gibbs r d β) q d hβ (fun _ h => h)
  rw [rateSplit, klDivSelf, add_zero] at hLow
  linarith

end FixedRefMismatch

/-! ## 4. Diffusion (`L² / D`) vs Directed Propagation (`L / v + τ₀`) Crossing & Deadlines -/

section DiffusionVsDirected

/-- Diffusive travel time `L² / D`. -/
def diffTime (D L : ℝ) : ℝ := L ^ 2 / D

/-- Directed propagation travel time `L / v + τ₀`. -/
def dirTime (v τ₀ L : ℝ) : ℝ := L / v + τ₀

/-- Exact positive crossover length separating diffusive and directed regimes. -/
def crossLen (D v τ₀ : ℝ) : ℝ :=
  (D / v + Real.sqrt ((D / v) ^ 2 + 4 * D * τ₀)) / 2

theorem crossLenPos {D v τ₀ : ℝ} (hD : 0 < D) (hv : 0 < v) (hτ : 0 ≤ τ₀) :
    0 < crossLen D v τ₀ := by
  unfold crossLen
  have hDv : 0 < D / v := div_pos hD hv
  have hSq : 0 ≤ (D / v) ^ 2 + 4 * D * τ₀ := by positivity
  linarith [Real.sqrt_nonneg ((D / v) ^ 2 + 4 * D * τ₀)]

theorem crossLenZero {D v : ℝ} (hD : 0 < D) (hv : 0 < v) :
    crossLen D v 0 = D / v := by
  unfold crossLen
  have hDv : 0 < D / v := div_pos hD hv
  simp only [mul_zero, add_zero, Real.sqrt_sq hDv.le]
  ring

private theorem diffSubDirFactor {D v τ₀ L : ℝ} (hD : 0 < D) (hv : 0 < v) (hτ : 0 ≤ τ₀) :
    let rNeg := (D / v - Real.sqrt ((D / v) ^ 2 + 4 * D * τ₀)) / 2
    diffTime D L - dirTime v τ₀ L = (L - crossLen D v τ₀) * (L - rNeg) / D := by
  intro rNeg
  have hDisc : 0 ≤ (D / v) ^ 2 + 4 * D * τ₀ := by positivity
  have hProd : crossLen D v τ₀ * rNeg = -D * τ₀ := by
    unfold crossLen
    dsimp only [rNeg]
    nlinarith [Real.sq_sqrt hDisc]
  have hSum : crossLen D v τ₀ + rNeg = D / v := by
    unfold crossLen
    dsimp only [rNeg]
    ring
  have hExpand : (L - crossLen D v τ₀) * (L - rNeg) = L ^ 2 - D / v * L - D * τ₀ := by
    linear_combination -L * hSum + hProd
  rw [hExpand]
  unfold diffTime dirTime
  field_simp [hD.ne', hv.ne']
  ring

/-- Exact trichotomy between diffusion and directed propagation for any length `L > 0`. -/
theorem diffVsDirTrichotomy {D v τ₀ L : ℝ} (hD : 0 < D) (hv : 0 < v) (hτ : 0 ≤ τ₀) (hL : 0 < L) :
    (diffTime D L < dirTime v τ₀ L ↔ L < crossLen D v τ₀) ∧
    (diffTime D L = dirTime v τ₀ L ↔ L = crossLen D v τ₀) ∧
    (dirTime v τ₀ L < diffTime D L ↔ crossLen D v τ₀ < L) := by
  let rNeg := (D / v - Real.sqrt ((D / v) ^ 2 + 4 * D * τ₀)) / 2
  have hNegLe : rNeg ≤ 0 := by
    dsimp only [rNeg]
    have hDv : 0 ≤ D / v := (div_pos hD hv).le
    have hSqLe : (D / v) ^ 2 ≤ (D / v) ^ 2 + 4 * D * τ₀ := by linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hD.le) hτ]
    have hRoot := Real.le_sqrt_of_sq_le hSqLe
    linarith
  have hFactorPos : 0 < L - rNeg := by linarith
  have hEq := diffSubDirFactor (L := L) hD hv hτ
  dsimp only at hEq
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hProd : (L - crossLen D v τ₀) * (L - rNeg) < 0 := by
        have hDiv : (L - crossLen D v τ₀) * (L - rNeg) / D < 0 := by linarith
        exact (div_neg_iff.mp hDiv).resolve_left (fun c => by linarith) |>.1
      nlinarith
    · intro h
      have hProd : (L - crossLen D v τ₀) * (L - rNeg) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr h) hFactorPos
      have hDiv : (L - crossLen D v τ₀) * (L - rNeg) / D < 0 := div_neg_of_neg_of_pos hProd hD
      linarith
  · constructor
    · intro h
      have hDiv : (L - crossLen D v τ₀) * (L - rNeg) / D = 0 := by linarith
      have hProd : (L - crossLen D v τ₀) * (L - rNeg) = 0 := (div_eq_zero_iff.mp hDiv).resolve_right hD.ne'
      have hSub : L - crossLen D v τ₀ = 0 := (mul_eq_zero.mp hProd).resolve_right hFactorPos.ne'
      linarith
    · intro h
      have hZero : diffTime D L - dirTime v τ₀ L = 0 := by
        rw [hEq, h, sub_self, zero_mul, zero_div]
      linarith
  · constructor
    · intro h
      have hDiv : 0 < (L - crossLen D v τ₀) * (L - rNeg) / D := by linarith
      have hProd : 0 < (L - crossLen D v τ₀) * (L - rNeg) :=
        (div_pos_iff_of_pos_right hD).mp hDiv
      nlinarith
    · intro h
      have hProd : 0 < (L - crossLen D v τ₀) * (L - rNeg) :=
        mul_pos (sub_pos.mpr h) hFactorPos
      have hDiv : 0 < (L - crossLen D v τ₀) * (L - rNeg) / D := div_pos hProd hD
      linarith

theorem diffTimeLeIff {D L M : ℝ} (hD : 0 < D) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    diffTime D L ≤ M ↔ L ≤ Real.sqrt (D * M) := by
  unfold diffTime
  rw [div_le_iff₀ hD, mul_comm M D, ← Real.le_sqrt hL (mul_nonneg hD.le hM)]

theorem dirTimeLeIff {v τ₀ L M : ℝ} (hv : 0 < v) :
    dirTime v τ₀ L ≤ M ↔ L ≤ v * (M - τ₀) := by
  unfold dirTime
  constructor
  · intro h
    have : L / v ≤ M - τ₀ := by linarith
    rwa [div_le_iff₀ hv, mul_comm] at this
  · intro h
    have : L / v ≤ M - τ₀ := (div_le_iff₀ hv).mpr (by linarith)
    linarith

theorem dirReachesFartherIff {D v τ₀ M : ℝ} (hD : 0 < D) (hv : 0 < v) (hτ : 0 ≤ τ₀) (hM : 0 < M) :
    Real.sqrt (D * M) < v * (M - τ₀) ↔ crossLen D v τ₀ < Real.sqrt (D * M) := by
  let L := Real.sqrt (D * M)
  have hLPos : 0 < L := Real.sqrt_pos.mpr (mul_pos hD hM)
  have hDiffEq : diffTime D L = M := by
    unfold diffTime
    dsimp only [L]
    rw [Real.sq_sqrt (mul_pos hD hM).le]
    field_simp [hD.ne']
  have hTri := (diffVsDirTrichotomy hD hv hτ hLPos).2.2
  rw [← hTri, hDiffEq]
  unfold dirTime
  constructor
  · intro h
    have : L / v < M - τ₀ := (div_lt_iff₀ hv).mpr (by linarith)
    linarith
  · intro h
    have : L / v < M - τ₀ := by linarith
    have := (div_lt_iff₀ hv).mp this
    linarith

theorem fixedOverheadExcludesDir {v τ₀ L M : ℝ} (hv : 0 < v) (hL : 0 ≤ L) (hOver : M < τ₀) :
    M < dirTime v τ₀ L := by
  unfold dirTime
  linarith [div_nonneg hL hv.le]

/-- Complete four-way feasibility classification under a hard deadline `M`. -/
theorem deadlineWindowClassification {D v τ₀ L M : ℝ}
    (hD : 0 < D) (hv : 0 < v) (hτ : 0 ≤ τ₀) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    (diffTime D L ≤ M ∧ dirTime v τ₀ L ≤ M ↔ L ≤ Real.sqrt (D * M) ∧ L ≤ v * (M - τ₀)) ∧
    (diffTime D L ≤ M ∧ M < dirTime v τ₀ L ↔ L ≤ Real.sqrt (D * M) ∧ v * (M - τ₀) < L) ∧
    (M < diffTime D L ∧ dirTime v τ₀ L ≤ M ↔ Real.sqrt (D * M) < L ∧ L ≤ v * (M - τ₀)) ∧
    (M < diffTime D L ∧ M < dirTime v τ₀ L ↔ Real.sqrt (D * M) < L ∧ v * (M - τ₀) < L) := by
  have hd := diffTimeLeIff hD hL hM
  have hr := dirTimeLeIff (L := L) (M := M) (τ₀ := τ₀) hv
  refine ⟨⟨fun h => ⟨hd.mp h.1, hr.mp h.2⟩, fun h => ⟨hd.mpr h.1, hr.mpr h.2⟩⟩, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨hd.mp h.1, lt_of_not_ge (mt hr.mpr (not_le_of_gt h.2))⟩
    · intro h; exact ⟨hd.mpr h.1, lt_of_not_ge (mt hr.mp (not_le_of_gt h.2))⟩
  · constructor
    · intro h; exact ⟨lt_of_not_ge (mt hd.mpr (not_le_of_gt h.1)), hr.mp h.2⟩
    · intro h; exact ⟨lt_of_not_ge (mt hd.mp (not_le_of_gt h.1)), hr.mpr h.2⟩
  · constructor
    · intro h; exact ⟨lt_of_not_ge (mt hd.mpr (not_le_of_gt h.1)), lt_of_not_ge (mt hr.mpr (not_le_of_gt h.2))⟩
    · intro h; exact ⟨lt_of_not_ge (mt hd.mp (not_le_of_gt h.1)), lt_of_not_ge (mt hr.mp (not_le_of_gt h.2))⟩

/-- Strict-deadline version matching `Deadlines.CutAt` (`t < M`). -/
theorem diffTimeLtIff {D L M : ℝ} (hD : 0 < D) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    diffTime D L < M ↔ L < Real.sqrt (D * M) := by
  unfold diffTime
  rw [div_lt_iff₀ hD, mul_comm M D, Real.lt_sqrt hL]

/-- Strict-deadline version matching `Deadlines.CutAt` (`t < M`). -/
theorem dirTimeLtIff {v τ₀ L M : ℝ} (hv : 0 < v) :
    dirTime v τ₀ L < M ↔ L < v * (M - τ₀) := by
  unfold dirTime
  constructor
  · intro h
    have : L / v < M - τ₀ := by linarith
    rwa [div_lt_iff₀ hv, mul_comm] at this
  · intro h
    have : L / v < M - τ₀ := (div_lt_iff₀ hv).mpr (by linarith)
    linarith

/-- Complete four-way feasibility classification under a strict hard deadline (`t < M`, matching
`Deadlines.CutAt`). -/
theorem deadlineWindowClassificationLt {D v τ₀ L M : ℝ}
    (hD : 0 < D) (hv : 0 < v) (hτ : 0 ≤ τ₀) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    (diffTime D L < M ∧ dirTime v τ₀ L < M ↔ L < Real.sqrt (D * M) ∧ L < v * (M - τ₀)) ∧
    (diffTime D L < M ∧ M ≤ dirTime v τ₀ L ↔ L < Real.sqrt (D * M) ∧ v * (M - τ₀) ≤ L) ∧
    (M ≤ diffTime D L ∧ dirTime v τ₀ L < M ↔ Real.sqrt (D * M) ≤ L ∧ L < v * (M - τ₀)) ∧
    (M ≤ diffTime D L ∧ M ≤ dirTime v τ₀ L ↔ Real.sqrt (D * M) ≤ L ∧ v * (M - τ₀) ≤ L) := by
  have hd := diffTimeLtIff hD hL hM
  have hr := dirTimeLtIff (L := L) (M := M) (τ₀ := τ₀) hv
  refine ⟨⟨fun h => ⟨hd.mp h.1, hr.mp h.2⟩, fun h => ⟨hd.mpr h.1, hr.mpr h.2⟩⟩, ?_, ?_, ?_⟩
  · constructor
    · intro h; exact ⟨hd.mp h.1, le_of_not_gt (mt hr.mpr (not_lt_of_ge h.2))⟩
    · intro h; exact ⟨hd.mpr h.1, le_of_not_gt (mt hr.mp (not_lt_of_ge h.2))⟩
  · constructor
    · intro h; exact ⟨le_of_not_gt (mt hd.mpr (not_lt_of_ge h.1)), hr.mp h.2⟩
    · intro h; exact ⟨le_of_not_gt (mt hd.mp (not_lt_of_ge h.1)), hr.mpr h.2⟩
  · constructor
    · intro h; exact ⟨le_of_not_gt (mt hd.mpr (not_lt_of_ge h.1)), le_of_not_gt (mt hr.mpr (not_lt_of_ge h.2))⟩
    · intro h; exact ⟨le_of_not_gt (mt hd.mp (not_lt_of_ge h.1)), le_of_not_gt (mt hr.mp (not_lt_of_ge h.2))⟩

end DiffusionVsDirected

/-! ## 5. Parallel Channel Capacity Splitting vs Upkeep Ceiling -/

section ParallelChannelSplitting

/-- Total capacity (in nats per use) of `d` independent real degrees of freedom sharing total power
`P` equally, with noise variance `N₀` each. Note: this does NOT model splitting a fixed total
bandwidth `W` (which preserves capacity identically). -/
def splitCap (P N₀ d : ℝ) : ℝ :=
  (d / 2) * Real.log (1 + P / (d * N₀))

/-- Marginal capacity function expressed in terms of per-mode signal-to-noise ratio `u = P/(d N₀)`. -/
def marginalRate (u : ℝ) : ℝ :=
  (1 / 2) * (Real.log (1 + u) - u / (1 + u))

/-- Net capacity after subtracting linear per-channel upkeep `cw * d`. -/
def netSplitCap (P N₀ cw d : ℝ) : ℝ :=
  splitCap P N₀ d - cw * d

theorem hasDerivAtSplitCap {P N₀ d : ℝ} (hP : 0 < P) (hN : 0 < N₀) (hd : 0 < d) :
    HasDerivAt (splitCap P N₀) (marginalRate (P / (d * N₀))) d := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) d := (hasDerivAt_id d).div_const 2
  have hInnerPos : 0 < 1 + P / (d * N₀) := by positivity
  have hInv : HasDerivAt (fun t : ℝ => t⁻¹) (-(d ^ 2)⁻¹) d := hasDerivAt_inv hd.ne'
  have hFrac : HasDerivAt (fun t : ℝ => 1 + P / (t * N₀)) (-(P / (d ^ 2 * N₀))) d := by
    have hEq : (fun t : ℝ => 1 + P / (t * N₀)) = fun t => 1 + (P / N₀) * t⁻¹ := by
      funext t; field_simp
    rw [hEq]
    have h := (hInv.const_mul (P / N₀)).const_add 1
    convert h using 1
    field_simp [hN.ne', hd.ne']
  have hLog := hFrac.log hInnerPos.ne'
  have hProd := h1.mul hLog
  convert hProd using 1
  unfold marginalRate
  field_simp [hP.ne', hN.ne', hd.ne', hInnerPos.ne']
  ring

theorem marginalRatePos {u : ℝ} (hu : 0 < u) : 0 < marginalRate u := by
  unfold marginalRate
  have hPos : 0 < 1 / (1 + u) := by positivity
  have hNe : 1 / (1 + u) ≠ 1 := by
    intro h
    have : 1 + u = 1 := by field_simp at h; linarith
    linarith
  have hLog := Real.log_lt_sub_one_of_pos hPos hNe
  rw [one_div, Real.log_inv] at hLog
  have hAlg : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
  linarith

private theorem hasDerivAtMarginalRate {u : ℝ} (hu : 0 < u) :
    HasDerivAt marginalRate ((1 / 2) * (u / (1 + u) ^ 2)) u := by
  have hPos : 0 < 1 + u := by linarith
  have hLog : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + u)) u := by
    simpa using ((hasDerivAt_id u).const_add 1).log hPos.ne'
  have hFrac : HasDerivAt (fun t => t / (1 + t)) (1 / (1 + u) ^ 2) u := by
    have h := (hasDerivAt_id u).div ((hasDerivAt_id u).const_add 1) hPos.ne'
    convert h using 1
    simp only [id]
    ring
  have hRes := (hLog.sub hFrac).const_mul (1 / 2)
  convert hRes using 1
  field_simp [hPos.ne']
  ring

theorem marginalRateStrictMonoOn : StrictMonoOn marginalRate (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu => (hasDerivAtMarginalRate hu).continuousAt.continuousWithinAt)
    (fun u hu => by
      have hu' : 0 < u := by simpa [interior_Ioi] using hu
      rw [(hasDerivAtMarginalRate hu').deriv]
      positivity)

theorem splitCapStrictMonoOn {P N₀ : ℝ} (hP : 0 < P) (hN : 0 < N₀) :
    StrictMonoOn (splitCap P N₀) (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun d hd => (hasDerivAtSplitCap hP hN hd).continuousAt.continuousWithinAt)
    (fun d hd => by
      have hd' : 0 < d := by simpa [interior_Ioi] using hd
      rw [(hasDerivAtSplitCap hP hN hd').deriv]
      exact marginalRatePos (by positivity))

theorem splitCapStrictConcaveOn {P N₀ : ℝ} (hP : 0 < P) (hN : 0 < N₀) :
    StrictConcaveOn ℝ (Set.Ioi 0) (splitCap P N₀) :=
  StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
    (fun d hd => (hasDerivAtSplitCap hP hN hd).continuousAt.continuousWithinAt)
    (by
      intro a ha b hb hab
      have ha' : 0 < a := by simpa [interior_Ioi] using ha
      have hb' : 0 < b := by simpa [interior_Ioi] using hb
      rw [(hasDerivAtSplitCap hP hN ha').deriv, (hasDerivAtSplitCap hP hN hb').deriv]
      apply marginalRateStrictMonoOn (show 0 < P / (b * N₀) by positivity)
        (show 0 < P / (a * N₀) by positivity)
      exact div_lt_div_of_pos_left hP (mul_pos ha' hN) (mul_lt_mul_of_pos_right hab hN))

theorem splitCapSandwich {P N₀ d : ℝ} (hP : 0 < P) (hN : 0 < N₀) (hd : 0 < d) :
    P / (2 * (N₀ + P / d)) < splitCap P N₀ d ∧ splitCap P N₀ d < P / (2 * N₀) := by
  let u := P / (d * N₀)
  have hu : 0 < u := by positivity
  have hLow : u / (1 + u) < Real.log (1 + u) := by
    have := marginalRatePos hu
    unfold marginalRate at this
    linarith
  have hHigh : Real.log (1 + u) < u := by
    have hNe : 1 + u ≠ 1 := by linarith
    have := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + u) hNe
    linarith
  unfold splitCap
  constructor
  · have hMul := mul_lt_mul_of_pos_left hLow (half_pos hd)
    have hEq : d / 2 * (u / (1 + u)) = P / (2 * (N₀ + P / d)) := by
      dsimp only [u]
      field_simp [hN.ne', hd.ne']
    linarith
  · have hMul := mul_lt_mul_of_pos_left hHigh (half_pos hd)
    have hEq : d / 2 * u = P / (2 * N₀) := by
      dsimp only [u]
      field_simp [hN.ne', hd.ne']
    linarith

theorem splitCapTendstoWideband {P N₀ : ℝ} (hP : 0 < P) (hN : 0 < N₀) :
    Tendsto (splitCap P N₀) atTop (𝓝 (P / (2 * N₀))) := by
  have hLowLim : Tendsto (fun d : ℝ => P / (2 * (N₀ + P / d))) atTop (𝓝 (P / (2 * N₀))) := by
    have hDiv : Tendsto (fun d : ℝ => P / d) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hAdd : Tendsto (fun d : ℝ => 2 * (N₀ + P / d)) atTop (𝓝 (2 * (N₀ + 0))) :=
      (tendsto_const_nhds.add hDiv).const_mul 2
    rw [add_zero] at hAdd
    exact tendsto_const_nhds.div hAdd (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun d hd => (splitCapSandwich hP hN (by linarith)).1.le⟩)
    (eventually_atTop.mpr ⟨1, fun d hd => (splitCapSandwich hP hN (by linarith)).2.le⟩)

theorem netSplitCapNegAboveCeiling {P N₀ cw d : ℝ}
    (hP : 0 < P) (hN : 0 < N₀) (hcw : 0 < cw) (hCeil : P / (2 * N₀ * cw) ≤ d) :
    netSplitCap P N₀ cw d < 0 := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hCeil
  have hUp := (splitCapSandwich hP hN hd).2
  have hMul : P / (2 * N₀) ≤ cw * d := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * N₀ * cw)).mp hCeil
    have hDen : 0 < 2 * N₀ := by positivity
    rw [div_le_iff₀ hDen]
    linarith
  unfold netSplitCap
  linarith

private theorem marginalRateLeHalfSq {u : ℝ} (hu : 0 < u) :
    marginalRate u ≤ u ^ 2 / 2 := by
  unfold marginalRate
  have hLog : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith
  have hDiff : Real.log (1 + u) - u / (1 + u) ≤ u ^ 2 / (1 + u) := by
    have hEq : u - u / (1 + u) = u ^ 2 / (1 + u) := by field_simp; ring
    linarith
  have hBound : u ^ 2 / (1 + u) ≤ u ^ 2 := div_le_self (sq_nonneg u) (by linarith)
  linarith

/-- Unique finite optimal parallel specialization `dOpt` for any positive upkeep `cw > 0`. -/
theorem netSplitCapUniqueOpt {P N₀ cw : ℝ} (hP : 0 < P) (hN : 0 < N₀) (hcw : 0 < cw) :
    ∃! dOpt : ℝ,
      0 < dOpt ∧
      marginalRate (P / (dOpt * N₀)) = cw ∧
      (∀ d : ℝ, 0 < d → d ≠ dOpt → netSplitCap P N₀ cw d < netSplitCap P N₀ cw dOpt) ∧
      0 < netSplitCap P N₀ cw dOpt := by
  -- Find `uLo > 0` with `marginalRate uLo < cw` and `uHi > uLo` with `cw < marginalRate uHi`
  let uLo := Real.sqrt cw
  have huLo : 0 < uLo := Real.sqrt_pos.mpr hcw
  have hAtLo : marginalRate uLo < cw := by
    have := marginalRateLeHalfSq huLo
    dsimp only [uLo] at this
    rw [Real.sq_sqrt hcw.le] at this
    linarith
  let uHi := max (uLo + 1) (Real.exp (2 * cw + 1))
  have huHi : 0 < uHi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hLoLtHi : uLo < uHi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hAtHi : cw < marginalRate uHi := by
    unfold marginalRate
    have hExp : Real.exp (2 * cw + 1) ≤ uHi := le_max_right _ _
    have hLog : 2 * cw + 1 ≤ Real.log (1 + uHi) := by
      have h1 := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (2 * cw + 1) ≤ 1 + uHi)
      rwa [Real.log_exp] at h1
    have hFrac : uHi / (1 + uHi) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hCont : ContinuousOn marginalRate (Set.Icc uLo uHi) :=
    fun u hu => (hasDerivAtMarginalRate (lt_of_lt_of_le huLo hu.1)).continuousAt.continuousWithinAt
  have hMem : cw ∈ Set.Icc (marginalRate uLo) (marginalRate uHi) := ⟨hAtLo.le, hAtHi.le⟩
  obtain ⟨uOpt, huMem, hEq⟩ := intermediate_value_Icc hLoLtHi.le hCont hMem
  have huOptPos : 0 < uOpt := lt_of_lt_of_le huLo huMem.1
  let dOpt := P / (N₀ * uOpt)
  have hdOptPos : 0 < dOpt := by positivity
  have huEval : P / (dOpt * N₀) = uOpt := by
    dsimp only [dOpt]
    field_simp [hP.ne', hN.ne', huOptPos.ne']
  have hOptDeriv : marginalRate (P / (dOpt * N₀)) = cw := by rw [huEval, hEq]
  have hNetPos : 0 < netSplitCap P N₀ cw dOpt := by
    unfold netSplitCap splitCap
    rw [← hOptDeriv]
    unfold marginalRate
    have hAlg : dOpt / 2 * Real.log (1 + P / (dOpt * N₀)) -
        1 / 2 * (Real.log (1 + P / (dOpt * N₀)) - P / (dOpt * N₀) / (1 + P / (dOpt * N₀))) * dOpt =
        dOpt / 2 * (P / (dOpt * N₀) / (1 + P / (dOpt * N₀))) := by ring
    rw [hAlg]
    positivity
  have hStrictMax : ∀ d : ℝ, 0 < d → d ≠ dOpt → netSplitCap P N₀ cw d < netSplitCap P N₀ cw dOpt := by
    intro d hd hne
    have hNetDeriv : ∀ t : ℝ, 0 < t →
        HasDerivAt (netSplitCap P N₀ cw) (marginalRate (P / (t * N₀)) - cw) t := fun t ht =>
      (hasDerivAtSplitCap hP hN ht).sub (by simpa using (hasDerivAt_id t).const_mul cw)
    rcases lt_or_gt_of_ne hne with hLt | hGt
    · have hContNet : ContinuousOn (netSplitCap P N₀ cw) (Set.Icc d dOpt) :=
        fun t ht => (hNetDeriv t (lt_of_lt_of_le hd ht.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope (netSplitCap P N₀ cw)
        (fun t => marginalRate (P / (t * N₀)) - cw) hLt hContNet
        (fun t ht => hNetDeriv t (lt_trans hd ht.1))
      have hcPos : 0 < c := lt_trans hd hc.1
      have hUgt : P / (dOpt * N₀) < P / (c * N₀) :=
        div_lt_div_of_pos_left hP (mul_pos hcPos hN) (mul_lt_mul_of_pos_right hc.2 hN)
      have hDpos : 0 < marginalRate (P / (c * N₀)) - cw := by
        rw [← hOptDeriv]
        exact sub_pos.mpr (marginalRateStrictMonoOn (show 0 < P / (dOpt * N₀) by positivity)
          (show 0 < P / (c * N₀) by positivity) hUgt)
      rw [hSlope] at hDpos
      have := (div_pos_iff_of_pos_right (sub_pos.mpr hLt)).mp hDpos
      linarith
    · have hContNet : ContinuousOn (netSplitCap P N₀ cw) (Set.Icc dOpt d) :=
        fun t ht => (hNetDeriv t (lt_of_lt_of_le hdOptPos ht.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope (netSplitCap P N₀ cw)
        (fun t => marginalRate (P / (t * N₀)) - cw) hGt hContNet
        (fun t ht => hNetDeriv t (lt_trans hdOptPos ht.1))
      have hcPos : 0 < c := lt_trans hdOptPos hc.1
      have hUlt : P / (c * N₀) < P / (dOpt * N₀) :=
        div_lt_div_of_pos_left hP (mul_pos hdOptPos hN) (mul_lt_mul_of_pos_right hc.1 hN)
      have hDneg : marginalRate (P / (c * N₀)) - cw < 0 := by
        rw [← hOptDeriv]
        exact sub_neg.mpr (marginalRateStrictMonoOn (show 0 < P / (c * N₀) by positivity)
          (show 0 < P / (dOpt * N₀) by positivity) hUlt)
      rw [hSlope] at hDneg
      have := (div_neg_iff.mp hDneg).resolve_left (fun k => by linarith) |>.1
      linarith
  refine ⟨dOpt, ⟨hdOptPos, hOptDeriv, hStrictMax, hNetPos⟩, ?_⟩
  rintro d' ⟨hd'Pos, _, hMax', _⟩
  by_contra hne
  have h1 := hStrictMax d' hd'Pos hne
  have h2 := hMax' dOpt hdOptPos (Ne.symm hne)
  linarith

/-- Explicit upper ceiling bounds on the optimal specialization `dOpt`. -/
theorem netSplitCapOptCeilingBounds {P N₀ cw dOpt : ℝ}
    (hP : 0 < P) (hN : 0 < N₀) (hcw : 0 < cw) (hd : 0 < dOpt)
    (hOpt : marginalRate (P / (dOpt * N₀)) = cw) :
    dOpt < P / (2 * N₀ * cw) ∧ dOpt ≤ (P / N₀) / Real.sqrt (2 * cw) := by
  have hNetPos : 0 < netSplitCap P N₀ cw dOpt := by
    unfold netSplitCap splitCap
    rw [← hOpt]
    unfold marginalRate
    have hAlg : dOpt / 2 * Real.log (1 + P / (dOpt * N₀)) -
        1 / 2 * (Real.log (1 + P / (dOpt * N₀)) - P / (dOpt * N₀) / (1 + P / (dOpt * N₀))) * dOpt =
        dOpt / 2 * (P / (dOpt * N₀) / (1 + P / (dOpt * N₀))) := by ring
    rw [hAlg]
    positivity
  have hUp := (splitCapSandwich hP hN hd).2
  unfold netSplitCap at hNetPos
  constructor
  · rw [lt_div_iff₀ (by positivity : 0 < 2 * N₀ * cw)]
    have hMul : cw * dOpt < P / (2 * N₀) := by linarith
    have := (lt_div_iff₀ (by positivity : 0 < 2 * N₀)).mp hMul
    linarith
  · have hSq := marginalRateLeHalfSq (by positivity : 0 < P / (dOpt * N₀))
    rw [hOpt] at hSq
    have h2cw : 2 * cw ≤ (P / (dOpt * N₀)) ^ 2 := by linarith
    have hRoot : Real.sqrt (2 * cw) ≤ P / (dOpt * N₀) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h2cw⟩
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    rw [le_div_iff₀ (mul_pos hd hN)] at hRoot
    rw [le_div_iff₀ hN]
    calc dOpt * Real.sqrt (2 * cw) * N₀
        = Real.sqrt (2 * cw) * (dOpt * N₀) := by ring
      _ ≤ P := hRoot

/-- Higher per-channel upkeep strictly reduces the optimal number of parallel channels. -/
theorem netSplitCapOptAntiCw {P N₀ cw₁ cw₂ d₁ d₂ : ℝ}
    (hP : 0 < P) (hN : 0 < N₀) (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hLt : cw₁ < cw₂)
    (hOpt₁ : marginalRate (P / (d₁ * N₀)) = cw₁)
    (hOpt₂ : marginalRate (P / (d₂ * N₀)) = cw₂) :
    d₂ < d₁ := by
  by_contra hNot
  push Not at hNot
  have hU : P / (d₂ * N₀) ≤ P / (d₁ * N₀) :=
    div_le_div_of_nonneg_left hP.le (mul_pos h₁ hN) (mul_le_mul_of_nonneg_right hNot hN.le)
  have hMono : marginalRate (P / (d₂ * N₀)) ≤ marginalRate (P / (d₁ * N₀)) :=
    marginalRateStrictMonoOn.monotoneOn (show 0 < P / (d₂ * N₀) by positivity)
      (show 0 < P / (d₁ * N₀) by positivity) hU
  linarith

end ParallelChannelSplitting

/-! ## 6. Self-Consistent Useless Equilibrium (XOR Coordinate-Optimality Obstruction) -/

section XorObstruction

/-- Product channel induced by independent encoders `K` and `A`. -/
def xorPairChannel (K A : FinKernel Bool Bool) : FinKernel (Bool × Bool) (Bool × Bool) :=
  fun wt =>
    { w ms := (K wt.1).w ms.1 * (A wt.2).w ms.2
      nonneg ms := mul_nonneg ((K wt.1).nonneg ms.1) ((A wt.2).nonneg ms.2)
      sumEqOne := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (A wt.2).sumEqOne, mul_one, (K wt.1).sumEqOne] }

/-- Admissible reader condition: `q` assigns positive probability to every possible target
outcome given each received pair `(m, s)`. -/
def xorReaderAdmissible (K A : FinKernel Bool Bool) (q : FinKernel (Bool × Bool) Bool) : Prop :=
  ∀ ms, AbsCont
    (posterior (uniformDist (Bool × Bool)) (fun wt => diracDist (xor wt.1 wt.2))
      (xorPairChannel K A) ms)
    (q ms)

/-- Coupled two-channel objective for independent fair inputs `W, Θ : Bool` and target `xor W Θ`,
combining expected log loss under reader `q` with channel information prices `λ, γ`.
(Note: uses total `Real.log` where `Real.log 0 = 0`; the cross-entropy interpretation holds under
`xorReaderAdmissible K A q`.) -/
def xorCoupledObj (lam gam : ℝ) (K A : FinKernel Bool Bool)
    (q : FinKernel (Bool × Bool) Bool) : ℝ :=
  loss (uniformDist (Bool × Bool)) (fun wt => diracDist (xor wt.1 wt.2)) (xorPairChannel K A) q
    + lam * mutualInfo (jointOfKernel (uniformDist Bool) K)
    + gam * mutualInfo (jointOfKernel (uniformDist Bool) A)

/-- **Self-consistent useless equilibrium (`xorUselessEquilibrium`).**
For independent fair bits `W, Θ` with target `T = xor W Θ` and positive information prices
`λ, γ > 0` satisfying `λ + γ < 1`:
1. Both `(K₀, A₀, q₀)` and `(K₁, A₁, q₁)` satisfy the unified admissibility condition
   `xorReaderAdmissible`;
2. The uninformative profile `(K₀, A₀, q₀)` (uniform encoders and uniform reader) achieves
   value `log 2` and is **coordinate-wise optimal** against every single-component deviation
   (over all `xorReaderAdmissible` readers `q`);
3. Yet the coordinated identity profile `(K₁, A₁, q₁)` achieves value `(λ + γ) * log 2 < log 2`.
Hence coordinate-wise local optimality does not imply emergence of coordinated signaling. -/
theorem xorUselessEquilibrium {lam gam : ℝ} (hlam : 0 < lam) (hgam : 0 < gam)
    (hSum : lam + gam < 1) :
    let K0 : FinKernel Bool Bool := fun _ => uniformDist Bool
    let A0 : FinKernel Bool Bool := fun _ => uniformDist Bool
    let q0 : FinKernel (Bool × Bool) Bool := fun _ => uniformDist Bool
    let K1 : FinKernel Bool Bool := diracDist
    let A1 : FinKernel Bool Bool := diracDist
    let q1 : FinKernel (Bool × Bool) Bool := fun ms => diracDist (xor ms.1 ms.2)
    xorReaderAdmissible K0 A0 q0 ∧
    xorReaderAdmissible K1 A1 q1 ∧
    xorCoupledObj lam gam K0 A0 q0 = Real.log 2 ∧
    (∀ K : FinKernel Bool Bool, xorCoupledObj lam gam K0 A0 q0 ≤ xorCoupledObj lam gam K A0 q0) ∧
    (∀ A : FinKernel Bool Bool, xorCoupledObj lam gam K0 A0 q0 ≤ xorCoupledObj lam gam K0 A q0) ∧
    (∀ q : FinKernel (Bool × Bool) Bool, xorReaderAdmissible K0 A0 q →
      xorCoupledObj lam gam K0 A0 q0 ≤ xorCoupledObj lam gam K0 A0 q) ∧
    xorCoupledObj lam gam K1 A1 q1 = (lam + gam) * Real.log 2 ∧
    xorCoupledObj lam gam K1 A1 q1 < xorCoupledObj lam gam K0 A0 q0 := by
  intro K0 A0 q0 K1 A1 q1
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAdm0 : xorReaderAdmissible K0 A0 q0 := fun ms =>
    (uniformDistFullSupport Bool).absCont _
  have hAdm1 : xorReaderAdmissible K1 A1 q1 := by
    intro ms
    let μ : FinDist (Bool × Bool) := uniformDist (Bool × Bool)
    let P : FinKernel (Bool × Bool) Bool := fun wt => diracDist (xor wt.1 wt.2)
    have hPost1 : posterior μ P (xorPairChannel K1 A1) ms = q1 ms := by
      rcases ms with ⟨m, s⟩
      have hMass : (pushKernel (xorPairChannel K1 A1) μ).w (m, s) = 1 / 4 := by
        dsimp only [pushKernel, μ, xorPairChannel, K1, A1, uniformDist, diracDist]
        cases m <;> cases s <;>
          simp [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_bool] <;>
          norm_num
      refine FinDist.ext fun z => mul_left_cancel₀ (by linarith : (pushKernel (xorPairChannel K1 A1) μ).w (m, s) ≠ 0) ?_
      rw [posteriorJointIdentity, hMass]
      cases z <;> cases m <;> cases s <;>
        simp [μ, P, xorPairChannel, K1, A1, q1, uniformDist, diracDist,
          Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_bool] <;>
        norm_num
    rw [hPost1]
    exact fun _ h => h
  have hUnifBool : ∀ p : FinDist Bool, surprise p (uniformDist Bool) = Real.log 2 := by
    intro p
    unfold surprise reward uniformDist
    simp only [Fintype.card_bool, Nat.cast_ofNat, Real.log_inv, neg_neg]
    rw [← Finset.sum_mul, p.sumEqOne, one_mul]
  have hLossQ0 : ∀ (K A : FinKernel Bool Bool),
      loss (uniformDist (Bool × Bool)) (fun wt => diracDist (xor wt.1 wt.2))
        (xorPairChannel K A) q0 = Real.log 2 := by
    intro K A
    unfold loss xorPairChannel
    dsimp only [q0]
    simp_rw [hUnifBool]
    calc ∑ ms : Bool × Bool, ∑ wt : Bool × Bool,
            (uniformDist (Bool × Bool)).w wt * ((K wt.1).w ms.1 * (A wt.2).w ms.2) * Real.log 2
        = (∑ wt : Bool × Bool, (uniformDist (Bool × Bool)).w wt *
            ∑ ms : Bool × Bool, (K wt.1).w ms.1 * (A wt.2).w ms.2) * Real.log 2 := by
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun wt _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = Real.log 2 := by
          have h1 : ∀ wt : Bool × Bool,
              ∑ ms : Bool × Bool, (K wt.1).w ms.1 * (A wt.2).w ms.2 = 1 := fun wt => by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, (A wt.2).sumEqOne, mul_one, (K wt.1).sumEqOne]
          simp_rw [h1, mul_one, (uniformDist (Bool × Bool)).sumEqOne, one_mul]
  have hMI_K0 : mutualInfo (jointOfKernel (uniformDist Bool) K0) = 0 := by
    rw [mutualInfoEqZeroIff, margFstJointOfKernel, margSndJointOfKernel]
    refine FinDist.ext fun p => ?_
    change (uniformDist Bool).w p.1 * (uniformDist Bool).w p.2 =
      (uniformDist Bool).w p.1 * ∑ w : Bool, (uniformDist Bool).w w * (uniformDist Bool).w p.2
    rw [← Finset.sum_mul, (uniformDist Bool).sumEqOne, one_mul]
  have hBase : xorCoupledObj lam gam K0 A0 q0 = Real.log 2 := by
    unfold xorCoupledObj
    rw [hLossQ0 K0 A0, hMI_K0]
    ring
  have hDevK : ∀ K : FinKernel Bool Bool,
      xorCoupledObj lam gam K0 A0 q0 ≤ xorCoupledObj lam gam K A0 q0 := by
    intro K
    rw [hBase]
    unfold xorCoupledObj
    rw [hLossQ0 K A0, hMI_K0]
    linarith [mul_nonneg hlam.le (mutualInfoNonneg (jointOfKernel (uniformDist Bool) K))]
  have hDevA : ∀ A : FinKernel Bool Bool,
      xorCoupledObj lam gam K0 A0 q0 ≤ xorCoupledObj lam gam K0 A q0 := by
    intro A
    rw [hBase]
    unfold xorCoupledObj
    rw [hLossQ0 K0 A, hMI_K0]
    linarith [mul_nonneg hgam.le (mutualInfoNonneg (jointOfKernel (uniformDist Bool) A))]
  have hDevQ : ∀ q : FinKernel (Bool × Bool) Bool, xorReaderAdmissible K0 A0 q →
      xorCoupledObj lam gam K0 A0 q0 ≤ xorCoupledObj lam gam K0 A0 q := by
    intro q hAdm
    rw [hBase]
    unfold xorCoupledObj
    rw [hMI_K0, mul_zero, mul_zero, add_zero, add_zero]
    let μ : FinDist (Bool × Bool) := uniformDist (Bool × Bool)
    let P : FinKernel (Bool × Bool) Bool := fun wt => diracDist (xor wt.1 wt.2)
    rw [lossFromRecord μ P (xorPairChannel K0 A0) q]
    have hPostUnif : ∀ ms : Bool × Bool,
        posterior μ P (xorPairChannel K0 A0) ms = uniformDist Bool := by
      intro ms
      have hMass : (pushKernel (xorPairChannel K0 A0) μ).w ms = 1 / 4 := by
        dsimp only [pushKernel, μ, xorPairChannel, K0, A0, uniformDist]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool]
        norm_num
      refine FinDist.ext fun z => mul_left_cancel₀ (by linarith : (pushKernel (xorPairChannel K0 A0) μ).w ms ≠ 0) ?_
      rw [posteriorJointIdentity, hMass]
      cases z <;> cases ms.1 <;> cases ms.2 <;>
        simp [μ, P, xorPairChannel, K0, A0, uniformDist, diracDist,
          Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_bool] <;>
        norm_num
    have hGe : ∀ ms : Bool × Bool,
        Real.log 2 ≤ surprise (posterior μ P (xorPairChannel K0 A0) ms) (q ms) := by
      intro ms
      have hAc := hAdm ms
      rw [hPostUnif ms] at hAc ⊢
      rw [surpriseEq, shannonEntropyUniformDist, Fintype.card_bool]
      norm_num
      exact klDivNonneg _ _ hAc
    calc Real.log 2
        = (∑ ms : Bool × Bool, (pushKernel (xorPairChannel K0 A0) μ).w ms) * Real.log 2 := by
          rw [(pushKernel (xorPairChannel K0 A0) μ).sumEqOne, one_mul]
      _ = ∑ ms : Bool × Bool, (pushKernel (xorPairChannel K0 A0) μ).w ms * Real.log 2 :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ ms : Bool × Bool, (pushKernel (xorPairChannel K0 A0) μ).w ms *
            surprise (posterior μ P (xorPairChannel K0 A0) ms) (q ms) :=
          Finset.sum_le_sum fun ms _ =>
            mul_le_mul_of_nonneg_left (hGe ms) ((pushKernel (xorPairChannel K0 A0) μ).nonneg ms)
  have hMI_Dirac : mutualInfo (jointOfKernel (uniformDist Bool) diracDist) = Real.log 2 := by
    have hH1 : shannonEntropy (uniformDist Bool) = Real.log 2 := by
      rw [shannonEntropyUniformDist, Fintype.card_bool]; norm_num
    have hSnd : pushKernel (diracDist : FinKernel Bool Bool) (uniformDist Bool) = uniformDist Bool := by
      refine FinDist.ext fun b => ?_
      cases b <;> simp [pushKernel, uniformDist, diracDist]
    have hJ : shannonEntropy (jointOfKernel (uniformDist Bool) diracDist) = Real.log 2 := by
      unfold shannonEntropy
      simp [jointOfKernel, uniformDist, diracDist, Fintype.sum_prod_type]
    rw [mutualInfoEqEntropySub, margFstJointOfKernel, margSndJointOfKernel, hSnd, hH1, hJ]
    ring
  have hLossQ1 :
      loss (uniformDist (Bool × Bool)) (fun wt => diracDist (xor wt.1 wt.2))
        (xorPairChannel K1 A1) q1 = 0 := by
    unfold loss surprise reward xorPairChannel
    simp [K1, A1, q1, diracDist, Fintype.sum_prod_type]
  have hCoord : xorCoupledObj lam gam K1 A1 q1 = (lam + gam) * Real.log 2 := by
    unfold xorCoupledObj
    rw [hLossQ1, hMI_Dirac]
    ring
  refine ⟨hAdm0, hAdm1, hBase, hDevK, hDevA, hDevQ, hCoord, ?_⟩
  rw [hBase, hCoord]
  nlinarith

end XorObstruction

end

end Dao.Analysis.Decision.SignalStructureVariational
