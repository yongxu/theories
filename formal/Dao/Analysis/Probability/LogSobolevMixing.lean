import Dao.Core.Kernel.FiniteLog
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.Recovery
import Dao.Analysis.Probability.NoisyHandoffThreshold
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Discrete Modified Logarithmic Sobolev Contraction, Mixing Times, and Disconnected Chains

This module formalizes finite-state Markov relative-entropy contraction (discrete modified
logarithmic Sobolev inequality, MLSI), its exponential KL decay and Pinsker total-variation
mixing-time bounds, a general Doeblin minorization sufficiency criterion instantiated on the
two-state symmetric lazy chain, and a converse wall for disconnected zero-conductance chains:

1. **Modified Logarithmic Sobolev Contraction and Mixing-Time Bounds:**
   For a finite Markov kernel `K` with stationary law `π` (`IsStationary`) satisfying one-step
   relative-entropy contraction at rate `α ≤ 1` (`EntropyContraction`), iteration preserves
   absolute continuity (`absContIterKernel`) and contracts Kullback–Leibler divergence
   geometrically (`mlsiIteratedKlDecay`) and exponentially (`mlsiExpKlDecay`). Combining with
   Pinsker's inequality (`Dao.Analysis.Probability.Recovery.pinsker`) yields exponential
   total-variation decay (`mlsiPinskerTvDecay`, `mlsiExpTvDecay`) and an explicit mixing-time
   upper bound (`mlsiMixingTimeBound`), including the double-logarithmic point-mass bound
   `mlsiMixingTimeBoundDirac`.
2. **Doeblin Minorization and Two-State Symmetric Chain:**
   On any finite state space, pointwise Doeblin minorization `HasDoeblinMinorization` at rate
   `α ∈ [0, 1]` for a `π`-stationary kernel implies `EntropyContraction` at rate `α`
   (`doeblinMinorizationImpliesEntropyContraction`) via the convex-mixture KL attenuation
   `Dao.Analysis.Probability.Divergences.mixedKl` and KL data processing
   `Dao.Analysis.Probability.Divergences.klDivDpi`. Instantiating on the binary symmetric
   kernel `Dao.Analysis.Probability.NoisyHandoffThreshold.bscKernel` with stationary law
   `Dao.Analysis.Probability.Divergences.fairBool` establishes positive contraction at rate
   `2 * p` for `0 < p ≤ 1 / 2` (`twoStateSymmEntropyContraction`, `twoStateSymmMixingWitness`).
3. **Disconnected Zero-Conductance Mixing Wall:**
   At the zero-conductance boundary `idKernel` (which coincides with `bscKernel` at `p = 0`),
   every distribution is invariant (`iterKernelId`), preventing positive entropy contraction on
   any non-degenerate stationary law (`idKernelNoPositiveContraction`). On `Bool` with
   `fairBool`, the point mass `diracDist` at `true` maintains constant total variation `1 / 2`
   and constant KL divergence `log 2 > 0` at every horizon, refutes `EntropyContraction` for
   every `α > 0`, and induces a permanent `Dao.Core.Kernel.FiniteLog.PrefixSplit` under every
   component-blind readout—including the non-constant distance-to-equilibrium readout
   (`disconnectedChainNoMixingWall`).

**Main theorem.** `mlsiIteratedKlDecay`: under stationarity and one-step relative-entropy
contraction at rate `α ≤ 1`, `t` steps of `iterKernel` reduce KL divergence to at most
`(1 - α) ^ t * klDiv μ π`.

**Main theorem.** `mlsiPinskerTvDecay`: combining `mlsiIteratedKlDecay` with Pinsker's
inequality bounds `t`-step total variation distance to `π` by
`sqrt ((1 - α) ^ t * klDiv μ π / 2)`.

**Main theorem.** `mlsiMixingTimeBound`: for `0 < α ≤ 1` and `ε > 0`, once
`t ≥ log (klDiv μ π / (2 * ε ^ 2)) / α`, the `t`-step law lies within total variation `ε` of `π`.

**Main theorem.** `doeblinMinorizationImpliesEntropyContraction`: any `π`-stationary finite
Markov kernel satisfying Doeblin minorization `α * π.w y ≤ (K x).w y` with `0 ≤ α ≤ 1`
satisfies `EntropyContraction` at rate `α`.

**Main theorem.** `twoStateSymmEntropyContraction`: the two-state symmetric kernel `bscKernel`
with flip rate `p ∈ [0, 1 / 2]` preserves `fairBool` and satisfies relative-entropy contraction
at rate `2 * p`.

**Main theorem.** `disconnectedChainNoMixingWall`: on `Bool`, `idKernel` preserves `fairBool`
while leaving `diracDist` fixed with constant TV `1 / 2` and constant KL `log 2 > 0` at every
horizon `t`, refuting `EntropyContraction` for all `α > 0` and producing a `PrefixSplit` at
every horizon for every component-blind readout.

**Source -> Transformation -> Cost ledger:**
- **Source:** Initial discrepancy `klDiv μ π` (with `AbsCont μ π`), plus per-step transition
  overlap across states (quantified by Doeblin minorization rate `α` or discrete MLSI constant).
- **Transformation:** Iterated homogeneous Markov pushforward `iterKernel K t μ` and, for
  Doeblin kernels, decomposition `K = α • π + (1 - α) • R` followed by KL convexity and data
  processing.
- **Cost:** Driving total variation distance below `ε` requires horizon
  `t ≥ log (klDiv μ π / (2 * ε ^ 2)) / α`, scaling inversely in the contraction constant `α`
  and doubly logarithmically in the minimum stationary weight for point-mass starts; when
  inter-component conductance vanishes (`α = 0`, `idKernel`), mixing time diverges permanently
  and component-blind prefix observations remain split at every finite horizon.

**Honest scope.** Relative-entropy contraction is stated explicitly under `AbsCont μ π` because
`Dao.Analysis.Probability.Divergences.klDiv` totalizes `log 0 = 0`; when `IsFullSupport π`
holds (as for `fairBool`), `AbsCont μ π` is automatic for every law `μ`. For the two-state
symmetric chain `bscKernel`, Doeblin minorization proves the elementary contraction rate
`α = 2 * p`, rather than the sharper binary strong data-processing constant `4 * p * (1 - p)`
(retention factor `(1 - 2 * p) ^ 2`). The converse wall establishes permanent failure of mixing
for zero-conductance disconnected kernels (`idKernel`), not a quantitative Cheeger/conductance
lower bound on general finite graphs.
-/

namespace Dao.Analysis.Probability.LogSobolevMixing

open scoped BigOperators
open Classical
open Dao.Core.Kernel.FiniteLog
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Recovery
open Dao.Analysis.Probability.NoisyHandoffThreshold

/-! ## 1. Stationary Laws, Modified Log-Sobolev Contraction & Mixing Times -/

section EntropyContraction

variable {X : Type*} [Fintype X]

/-- A finite distribution `π` is stationary for Markov kernel `K` when `pushKernel K π = π`. -/
def IsStationary (K : FinKernel X X) (π : FinDist X) : Prop :=
  pushKernel K π = π

/-- Discrete modified logarithmic Sobolev (one-step relative-entropy contraction) inequality at
rate `α` with respect to reference law `π`, stated under support inclusion `AbsCont μ π`. -/
def EntropyContraction (K : FinKernel X X) (π : FinDist X) (α : ℝ) : Prop :=
  ∀ μ : FinDist X, AbsCont μ π → klDiv (pushKernel K μ) π ≤ (1 - α) * klDiv μ π

/-- A stationary Markov kernel preserves absolute continuity with respect to its stationary law. -/
theorem absContPushKernel {K : FinKernel X X} {π μ : FinDist X}
    (hStat : IsStationary K π) (hAc : AbsCont μ π) :
    AbsCont (pushKernel K μ) π := by
  intro y hπy
  have hPushπ : (pushKernel K π).w y = 0 := by rw [hStat, hπy]
  have hTermπ : ∀ x ∈ (Finset.univ : Finset X), π.w x * (K x).w y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (π.nonneg x) ((K x).nonneg y)).mp hPushπ
  dsimp only [pushKernel]
  refine Finset.sum_eq_zero fun x hx => ?_
  rcases mul_eq_zero.mp (hTermπ x hx) with hπx | hKxy
  · rw [hAc x hπx, zero_mul]
  · rw [hKxy, mul_zero]

/-- Iterating a stationary Markov kernel preserves absolute continuity at every horizon `t`. -/
theorem absContIterKernel {K : FinKernel X X} {π μ : FinDist X}
    (hStat : IsStationary K π) (hAc : AbsCont μ π) :
    ∀ t : ℕ, AbsCont (iterKernel K t μ) π
  | 0 => hAc
  | t + 1 => absContPushKernel hStat (absContIterKernel hStat hAc t)

/-- **Iterated KL Decay (`mlsiIteratedKlDecay`):**
under stationarity and one-step entropy contraction at rate `α ≤ 1`, `t` steps of `iterKernel`
reduce KL divergence by `(1 - α) ^ t`. -/
theorem mlsiIteratedKlDecay {K : FinKernel X X} {π μ : FinDist X} {α : ℝ}
    (hStat : IsStationary K π) (hCon : EntropyContraction K π α) (hα1 : α ≤ 1)
    (hAc : AbsCont μ π) :
    ∀ t : ℕ, klDiv (iterKernel K t μ) π ≤ (1 - α) ^ t * klDiv μ π
  | 0 => by simp [iterKernel]
  | t + 1 => by
    have ih := mlsiIteratedKlDecay hStat hCon hα1 hAc t
    have hAcT := absContIterKernel hStat hAc t
    have hStep := hCon (iterKernel K t μ) hAcT
    have hNonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    dsimp only [iterKernel]
    calc klDiv (pushKernel K (iterKernel K t μ)) π
        ≤ (1 - α) * klDiv (iterKernel K t μ) π := hStep
      _ ≤ (1 - α) * ((1 - α) ^ t * klDiv μ π) := mul_le_mul_of_nonneg_left ih hNonneg
      _ = (1 - α) ^ (t + 1) * klDiv μ π := by rw [pow_succ']; ring

/-- Exponential form of iterated KL decay using `1 - α ≤ exp (-α)`. -/
theorem mlsiExpKlDecay {K : FinKernel X X} {π μ : FinDist X} {α : ℝ}
    (hStat : IsStationary K π) (hCon : EntropyContraction K π α) (hα1 : α ≤ 1)
    (hAc : AbsCont μ π) (t : ℕ) :
    klDiv (iterKernel K t μ) π ≤ Real.exp (-(t : ℝ) * α) * klDiv μ π := by
  have hKl0 : 0 ≤ klDiv μ π := klDivNonneg μ π hAc
  have hBase : 1 - α ≤ Real.exp (-α) := by
    have h := Real.add_one_le_exp (-α)
    linarith
  have hPow : (1 - α) ^ t ≤ Real.exp (-(t : ℝ) * α) := by
    calc (1 - α) ^ t
        ≤ (Real.exp (-α)) ^ t := pow_le_pow_left₀ (sub_nonneg.mpr hα1) hBase t
      _ = Real.exp ((t : ℝ) * (-α)) := (Real.exp_nat_mul (-α) t).symm
      _ = Real.exp (-(t : ℝ) * α) := by congr 1; ring
  exact (mlsiIteratedKlDecay hStat hCon hα1 hAc t).trans
    (mul_le_mul_of_nonneg_right hPow hKl0)

/-- **Pinsker Total-Variation Decay (`mlsiPinskerTvDecay`):**
combining `mlsiIteratedKlDecay` with `Recovery.pinsker` (`2 * tvDist^2 ≤ klDiv`) bounds `t`-step
total variation distance by `sqrt ((1 - α) ^ t * klDiv μ π / 2)`. -/
theorem mlsiPinskerTvDecay {K : FinKernel X X} {π μ : FinDist X} {α : ℝ}
    (hStat : IsStationary K π) (hCon : EntropyContraction K π α) (hα1 : α ≤ 1)
    (hAc : AbsCont μ π) (t : ℕ) :
    tvDist (iterKernel K t μ) π ≤ Real.sqrt ((1 - α) ^ t * klDiv μ π / 2) := by
  have hPin := pinsker (iterKernel K t μ) π (absContIterKernel hStat hAc t)
  have hKl := mlsiIteratedKlDecay hStat hCon hα1 hAc t
  have hSq : (tvDist (iterKernel K t μ) π) ^ 2 ≤ (1 - α) ^ t * klDiv μ π / 2 := by
    linarith
  calc tvDist (iterKernel K t μ) π
      = Real.sqrt ((tvDist (iterKernel K t μ) π) ^ 2) :=
        (Real.sqrt_sq (tvDistNonneg _ _)).symm
    _ ≤ Real.sqrt ((1 - α) ^ t * klDiv μ π / 2) := Real.sqrt_le_sqrt hSq

/-- Exponential-rate Pinsker total-variation decay bound. -/
theorem mlsiExpTvDecay {K : FinKernel X X} {π μ : FinDist X} {α : ℝ}
    (hStat : IsStationary K π) (hCon : EntropyContraction K π α) (hα1 : α ≤ 1)
    (hAc : AbsCont μ π) (t : ℕ) :
    tvDist (iterKernel K t μ) π ≤ Real.sqrt (Real.exp (-(t : ℝ) * α) * klDiv μ π / 2) := by
  have hPin := pinsker (iterKernel K t μ) π (absContIterKernel hStat hAc t)
  have hKl := mlsiExpKlDecay hStat hCon hα1 hAc t
  have hSq : (tvDist (iterKernel K t μ) π) ^ 2 ≤ Real.exp (-(t : ℝ) * α) * klDiv μ π / 2 := by
    linarith
  calc tvDist (iterKernel K t μ) π
      = Real.sqrt ((tvDist (iterKernel K t μ) π) ^ 2) :=
        (Real.sqrt_sq (tvDistNonneg _ _)).symm
    _ ≤ Real.sqrt (Real.exp (-(t : ℝ) * α) * klDiv μ π / 2) := Real.sqrt_le_sqrt hSq

/-- **Explicit MLSI Mixing-Time Upper Bound (`mlsiMixingTimeBound`):**
for `0 < α ≤ 1`, `klDiv μ π > 0`, and target TV accuracy `ε > 0`, every horizon
`t ≥ log (klDiv μ π / (2 * ε ^ 2)) / α` achieves `tvDist (iterKernel K t μ) π ≤ ε`. -/
theorem mlsiMixingTimeBound {K : FinKernel X X} {π μ : FinDist X} {α ε : ℝ}
    (hStat : IsStationary K π) (hCon : EntropyContraction K π α)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hAc : AbsCont μ π)
    (hKlPos : 0 < klDiv μ π) (hε : 0 < ε)
    {t : ℕ} (ht : Real.log (klDiv μ π / (2 * ε ^ 2)) / α ≤ (t : ℝ)) :
    tvDist (iterKernel K t μ) π ≤ ε := by
  have hDenPos : 0 < 2 * ε ^ 2 := by positivity
  have hRatioPos : 0 < klDiv μ π / (2 * ε ^ 2) := div_pos hKlPos hDenPos
  have hLogLe : Real.log (klDiv μ π / (2 * ε ^ 2)) ≤ (t : ℝ) * α := by
    have hMul := mul_le_mul_of_nonneg_right ht hα0.le
    rwa [div_mul_cancel₀ _ hα0.ne'] at hMul
  have hExpLe : Real.exp (-(t : ℝ) * α) ≤ 2 * ε ^ 2 / klDiv μ π := by
    calc Real.exp (-(t : ℝ) * α)
        ≤ Real.exp (-Real.log (klDiv μ π / (2 * ε ^ 2))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (klDiv μ π / (2 * ε ^ 2))))⁻¹ := Real.exp_neg _
      _ = (klDiv μ π / (2 * ε ^ 2))⁻¹ := by rw [Real.exp_log hRatioPos]
      _ = 2 * ε ^ 2 / klDiv μ π := inv_div _ _
  have hInner : Real.exp (-(t : ℝ) * α) * klDiv μ π / 2 ≤ ε ^ 2 := by
    have hMul := mul_le_mul_of_nonneg_right hExpLe hKlPos.le
    have hEq : (2 * ε ^ 2 / klDiv μ π) * klDiv μ π = 2 * ε ^ 2 :=
      div_mul_cancel₀ _ hKlPos.ne'
    rw [hEq] at hMul
    linarith
  calc tvDist (iterKernel K t μ) π
      ≤ Real.sqrt (Real.exp (-(t : ℝ) * α) * klDiv μ π / 2) :=
        mlsiExpTvDecay hStat hCon hα1 hAc t
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hInner
    _ = ε := Real.sqrt_sq hε.le

/-- Exact relative entropy of a Dirac point mass with respect to any reference law `π`. -/
theorem klDivDirac (π : FinDist X) (x : X) :
    klDiv (diracDist x) π = Real.log (1 / π.w x) := by
  unfold klDiv klDivFinset
  rw [Finset.sum_eq_single x]
  · dsimp only [diracDist]
    rw [if_pos rfl, one_mul, Real.log_one, zero_sub, one_div, Real.log_inv]
  · intro y _ hne
    dsimp only [diracDist]
    rw [if_neg hne, zero_mul]
  · intro hMem
    exact absurd (Finset.mem_univ x) hMem

/-- **Double-Logarithmic Mixing-Time Bound for Point-Mass Starts (`mlsiMixingTimeBoundDirac`):**
starting from `diracDist x` with `0 < π.w x < 1`, MLSI gives
`t ≥ log (log (1 / π.w x) / (2 * ε ^ 2)) / α → tvDist (iterKernel K t (diracDist x)) π ≤ ε`. -/
theorem mlsiMixingTimeBoundDirac {K : FinKernel X X} {π : FinDist X} {α ε : ℝ}
    (hStat : IsStationary K π) (hCon : EntropyContraction K π α)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {x : X} (hπx0 : 0 < π.w x) (hπx1 : π.w x < 1)
    (hε : 0 < ε)
    {t : ℕ} (ht : Real.log (Real.log (1 / π.w x) / (2 * ε ^ 2)) / α ≤ (t : ℝ)) :
    tvDist (iterKernel K t (diracDist x)) π ≤ ε := by
  have hAc : AbsCont (diracDist x) π := by
    intro y hy
    dsimp only [diracDist]
    split_ifs with hEq
    · subst hEq
      exact absurd hy hπx0.ne'
    · rfl
  have hKlEq : klDiv (diracDist x) π = Real.log (1 / π.w x) := klDivDirac π x
  have hOneLt : 1 < 1 / π.w x := (one_lt_div hπx0).mpr hπx1
  have hKlPos : 0 < klDiv (diracDist x) π := by
    rw [hKlEq]
    exact Real.log_pos hOneLt
  rw [← hKlEq] at ht
  exact mlsiMixingTimeBound hStat hCon hα0 hα1 hAc hKlPos hε ht

end EntropyContraction

/-! ## 2. Doeblin Minorization & Concrete Two-State Symmetric Chain -/

section DoeblinAndTwoState

variable {X : Type*} [Fintype X]

/-- Pointwise Doeblin minorization of a Markov kernel `K` by `π` at rate `α`:
every transition row dominates `α * π.w y`. -/
def HasDoeblinMinorization (K : FinKernel X X) (π : FinDist X) (α : ℝ) : Prop :=
  ∀ x y : X, α * π.w y ≤ (K x).w y

/-- **Doeblin Minorization Implies Relative-Entropy Contraction
(`doeblinMinorizationImpliesEntropyContraction`):**
any `π`-stationary Markov kernel on any finite type `X` satisfying Doeblin minorization at rate
`α ∈ [0, 1]` satisfies `EntropyContraction K π α`. -/
theorem doeblinMinorizationImpliesEntropyContraction {K : FinKernel X X} {π : FinDist X} {α : ℝ}
    (hStat : IsStationary K π) (hDoeb : HasDoeblinMinorization K π α)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    EntropyContraction K π α := by
  intro μ hAc
  rcases eq_or_lt_of_le hα1 with rfl | hαLt
  · have hRowEq : ∀ x y : X, (K x).w y = π.w y := by
      intro x
      have hLe : ∀ y ∈ (Finset.univ : Finset X), π.w y ≤ (K x).w y := fun y _ => by
        simpa using hDoeb x y
      have hSumEq : ∑ y ∈ (Finset.univ : Finset X), π.w y =
          ∑ y ∈ (Finset.univ : Finset X), (K x).w y := by
        rw [π.sumEqOne, (K x).sumEqOne]
      have hAll := (Finset.sum_eq_sum_iff_of_le hLe).mp hSumEq
      intro y
      exact (hAll y (Finset.mem_univ y)).symm
    have hPushEq : pushKernel K μ = π := by
      refine FinDist.ext fun y => ?_
      dsimp only [pushKernel]
      calc ∑ x : X, μ.w x * (K x).w y
          = ∑ x : X, μ.w x * π.w y := Finset.sum_congr rfl fun x _ => by rw [hRowEq x y]
        _ = (∑ x : X, μ.w x) * π.w y := (Finset.sum_mul _ _ _).symm
        _ = π.w y := by rw [μ.sumEqOne, one_mul]
    rw [hPushEq, klDivSelf]
    ring_nf
    exact le_rfl
  · have hwPos : 0 < 1 - α := sub_pos.mpr hαLt
    have hwLe : 1 - α ≤ 1 := by linarith
    let R : FinKernel X X := fun x =>
      { w := fun y => ((K x).w y - α * π.w y) / (1 - α)
        nonneg := fun y => div_nonneg (sub_nonneg.mpr (hDoeb x y)) hwPos.le
        sumEqOne := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
            (K x).sumEqOne, π.sumEqOne, mul_one]
          exact div_self hwPos.ne' }
    have hStatR : IsStationary R π := by
      refine FinDist.ext fun y => ?_
      have hStatY : ∑ x : X, π.w x * (K x).w y = π.w y := congrArg (fun d => d.w y) hStat
      dsimp only [pushKernel, R]
      have hNum : ∑ x : X, π.w x * (((K x).w y - α * π.w y) / (1 - α)) =
          ((∑ x : X, π.w x * (K x).w y) - α * (∑ x : X, π.w x) * π.w y) / (1 - α) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div]
        congr 1
        have hSub : ∑ x : X, π.w x * ((K x).w y - α * π.w y) =
            (∑ x : X, π.w x * (K x).w y) - ∑ x : X, (α * π.w y) * π.w x := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hSub, ← Finset.mul_sum]
        ring
      rw [hNum, hStatY, π.sumEqOne]
      have hFactor : π.w y - α * 1 * π.w y = (1 - α) * π.w y := by ring
      rw [hFactor, mul_div_cancel_left₀ _ hwPos.ne']
    have hMixμ : Mixed (1 - α) π (pushKernel R μ) (pushKernel K μ) := by
      intro y
      dsimp only [pushKernel, R]
      have hSumR : (1 - α) * ∑ x : X, μ.w x * (((K x).w y - α * π.w y) / (1 - α)) =
          (∑ x : X, μ.w x * (K x).w y) - α * (∑ x : X, μ.w x) * π.w y := by
        rw [Finset.mul_sum]
        have hTerm : ∀ x : X, (1 - α) * (μ.w x * (((K x).w y - α * π.w y) / (1 - α))) =
            μ.w x * (K x).w y - (α * π.w y) * μ.w x := by
          intro x
          have hCancel : (1 - α) * (((K x).w y - α * π.w y) / (1 - α)) =
              (K x).w y - α * π.w y := mul_div_cancel₀ _ hwPos.ne'
          calc (1 - α) * (μ.w x * (((K x).w y - α * π.w y) / (1 - α)))
              = μ.w x * ((1 - α) * (((K x).w y - α * π.w y) / (1 - α))) := by ring
            _ = μ.w x * ((K x).w y - α * π.w y) := by rw [hCancel]
            _ = μ.w x * (K x).w y - (α * π.w y) * μ.w x := by ring
        rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hSumR, μ.sumEqOne]
      ring
    have hMixπ : Mixed (1 - α) π π π := by
      intro y
      ring
    have hAcR : AbsCont (pushKernel R μ) π := absContPushKernel hStatR hAc
    have hMixKl : klDiv (pushKernel K μ) π ≤ (1 - α) * klDiv (pushKernel R μ) π :=
      mixedKl hwPos hwLe hMixμ hMixπ hAcR
    have hDpi : klDiv (pushKernel R μ) π ≤ klDiv μ π := by
      have h := klDivDpi R μ π hAc
      rwa [hStatR] at h
    exact hMixKl.trans (mul_le_mul_of_nonneg_left hDpi hwPos.le)

/-- The fair coin distribution `fairBool` has full support on `Bool`. -/
theorem fairBoolFullSupport : IsFullSupport fairBool := fun _ => by
  dsimp only [fairBool]
  norm_num

/-- `fairBool` is stationary for the two-state symmetric kernel `bscKernel p` (`0 ≤ p ≤ 1 / 2`). -/
theorem bscKernelStationary {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    IsStationary (bscKernel p hp0 hp1) fairBool := by
  refine FinDist.ext fun b => ?_
  dsimp only [pushKernel, bscKernel, fairBool]
  cases b <;> simp <;> ring

/-- `bscKernel p` (`0 ≤ p ≤ 1 / 2`) satisfies Doeblin minorization by `fairBool` at rate `2 * p`. -/
theorem bscKernelDoeblin {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    HasDoeblinMinorization (bscKernel p hp0 hp1) fairBool (2 * p) := by
  intro x y
  dsimp only [bscKernel, fairBool]
  split_ifs <;> linarith

/-- **Two-State Symmetric Chain Entropy Contraction (`twoStateSymmEntropyContraction`):**
on `Bool` with stationary law `fairBool` and symmetric transition kernel `bscKernel p`
(`0 ≤ p ≤ 1 / 2`), `fairBool` is stationary and relative entropy contracts at rate `2 * p`
for every input law `μ : FinDist Bool`. -/
theorem twoStateSymmEntropyContraction {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    IsStationary (bscKernel p hp0 hp1) fairBool ∧
    EntropyContraction (bscKernel p hp0 hp1) fairBool (2 * p) ∧
    (∀ μ : FinDist Bool,
      klDiv (pushKernel (bscKernel p hp0 hp1) μ) fairBool ≤ (1 - 2 * p) * klDiv μ fairBool) := by
  have hStat := bscKernelStationary hp0 hp1
  have hDoeb := bscKernelDoeblin hp0 hp1
  have hCon : EntropyContraction (bscKernel p hp0 hp1) fairBool (2 * p) :=
    doeblinMinorizationImpliesEntropyContraction hStat hDoeb (by linarith) (by linarith)
  exact ⟨hStat, hCon, fun μ => hCon μ (fairBoolFullSupport.absCont μ)⟩

/-- Exact KL divergence of `diracDist true` from `fairBool` equals `log 2`. -/
theorem klDivDiracTrueFairBool : klDiv (diracDist true) fairBool = Real.log 2 := by
  rw [klDivDirac fairBool true]
  dsimp only [fairBool]
  norm_num

/-- Exact KL divergence of `diracDist false` from `fairBool` equals `log 2`. -/
theorem klDivDiracFalseFairBool : klDiv (diracDist false) fairBool = Real.log 2 := by
  rw [klDivDirac fairBool false]
  dsimp only [fairBool]
  norm_num

/-- Concrete mixing-time witness for the two-state symmetric chain `bscKernel p` (`0 < p ≤ 1 / 2`)
starting from `diracDist true`. -/
theorem twoStateSymmMixingWitness {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    (∀ t : ℕ,
      klDiv (iterKernel (bscKernel p hp0.le hp1) t (diracDist true)) fairBool ≤
        (1 - 2 * p) ^ t * Real.log 2) ∧
    (∀ t : ℕ,
      tvDist (iterKernel (bscKernel p hp0.le hp1) t (diracDist true)) fairBool ≤
        Real.sqrt ((1 - 2 * p) ^ t * Real.log 2 / 2)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ t : ℕ,
      Real.log (Real.log 2 / (2 * ε ^ 2)) / (2 * p) ≤ (t : ℝ) →
      tvDist (iterKernel (bscKernel p hp0.le hp1) t (diracDist true)) fairBool ≤ ε) := by
  have hPair := twoStateSymmEntropyContraction hp0.le hp1
  have hStat := hPair.1
  have hCon := hPair.2.1
  have hAc : AbsCont (diracDist true) fairBool := fairBoolFullSupport.absCont _
  have hKlPos : 0 < klDiv (diracDist true) fairBool := by
    rw [klDivDiracTrueFairBool]
    exact Real.log_pos one_lt_two
  refine ⟨fun t => ?_, fun t => ?_, fun ε hε t ht => ?_⟩
  · simpa [klDivDiracTrueFairBool] using
      mlsiIteratedKlDecay hStat hCon (by linarith) hAc t
  · simpa [klDivDiracTrueFairBool] using
      mlsiPinskerTvDecay hStat hCon (by linarith) hAc t
  · rw [← klDivDiracTrueFairBool] at ht
    exact mlsiMixingTimeBound hStat hCon (by linarith) (by linarith) hAc hKlPos hε ht

end DoeblinAndTwoState

/-! ## 3. Converse: Disconnected Zero-Conductance Chain Wall & PrefixSplit Obstruction -/

section DisconnectedWall

variable {X : Type*} [Fintype X]

/-- Identity Markov kernel `x ↦ diracDist x`, with zero transition probability between distinct
states (disconnected singleton ergodic components). -/
noncomputable def idKernel (X : Type*) [Fintype X] : FinKernel X X :=
  fun x => diracDist x

/-- Pushforward through `idKernel` leaves every distribution unchanged. -/
theorem pushKernelId (μ : FinDist X) : pushKernel (idKernel X) μ = μ := by
  refine FinDist.ext fun y => ?_
  dsimp only [pushKernel, idKernel, diracDist]
  rw [Finset.sum_eq_single y]
  · rw [if_pos rfl, mul_one]
  · intro x _ hne
    rw [if_neg (Ne.symm hne), mul_zero]
  · intro hMem
    exact absurd (Finset.mem_univ y) hMem

/-- Iterating `idKernel` for any horizon `t` leaves every distribution unchanged. -/
theorem iterKernelId (t : ℕ) (μ : FinDist X) : iterKernel (idKernel X) t μ = μ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [iterKernel]
    rw [ih, pushKernelId]

/-- Every distribution `π` is stationary for `idKernel`. -/
theorem idKernelStationary (π : FinDist X) : IsStationary (idKernel X) π :=
  pushKernelId π

/-- The zero-flip boundary of `bscKernel` coincides identically with `idKernel Bool`. -/
theorem bscKernelZeroEqId : bscKernel 0 (by norm_num) (by norm_num) = idKernel Bool := by
  funext a
  refine FinDist.ext fun b => ?_
  dsimp only [bscKernel, idKernel, diracDist]
  split_ifs <;> norm_num

/-- On any finite state space, `idKernel` admits no positive relative-entropy contraction rate `α > 0`
for any stationary law `π` placing mass `0 < π.w x < 1` on some state `x`. -/
theorem idKernelNoPositiveContraction (π : FinDist X) {x : X}
    (hπx0 : 0 < π.w x) (hπx1 : π.w x < 1) (α : ℝ) (hα : 0 < α) :
    ¬ EntropyContraction (idKernel X) π α := by
  intro hCon
  have hAc : AbsCont (diracDist x) π := by
    intro y hy
    dsimp only [diracDist]
    split_ifs with hEq
    · subst hEq
      exact absurd hy hπx0.ne'
    · rfl
  have hStep := hCon (diracDist x) hAc
  rw [pushKernelId, klDivDirac π x] at hStep
  have hLogPos : 0 < Real.log (1 / π.w x) := Real.log_pos ((one_lt_div hπx0).mpr hπx1)
  nlinarith

/-- Total variation distance from `diracDist true` to `fairBool` equals `1 / 2`. -/
theorem tvDistDiracTrueFairBool : tvDist (diracDist true) fairBool = 1 / 2 := by
  rw [tvDistBoolEqAbs]
  dsimp only [diracDist, fairBool]
  norm_num

/-- Total variation distance from `diracDist false` to `fairBool` equals `1 / 2`. -/
theorem tvDistDiracFalseFairBool : tvDist (diracDist false) fairBool = 1 / 2 := by
  rw [tvDistBoolEqAbs]
  dsimp only [diracDist, fairBool]
  norm_num

/-- Any component-blind readout on `FinDist Bool` (identifying `diracDist true` and
`diracDist false`) induces a `Dao.Core.Kernel.FiniteLog.PrefixSplit` on the `t`-step trajectory
log of `idKernel Bool` at every horizon `t : ℕ`, blinding every sound alarm and refuting every
exact prefix certificate for membership in the `true` ergodic component. -/
theorem disconnectedChainPrefixSplit {Q : Type} (readout : FinDist Bool → Q)
    (hBlind : readout (diracDist true) = readout (diracDist false)) (t : ℕ) :
    let prefixOf : ℕ → FinDist Bool → List Q :=
      fun n μ => streamPrefix n (fun k => readout (iterKernel (idKernel Bool) k μ))
    let inTrueComponent : FinDist Bool → Prop := fun μ => μ.w true = 1
    PrefixSplit prefixOf (fun _ => True) inTrueComponent t ∧
    (∀ alarm : List Q → Bool,
      SoundAlarm prefixOf (fun _ => True) inTrueComponent t alarm →
      ∃ b : FinDist Bool, ¬ inTrueComponent b ∧ alarm (prefixOf t b) = false) ∧
    ¬ ExactPrefixCert prefixOf (fun _ => True) inTrueComponent t := by
  intro prefixOf inTrueComponent
  have hPrefEq : prefixOf t (diracDist true) = prefixOf t (diracDist false) := by
    dsimp only [prefixOf]
    refine streamPrefixEqOfAgree (fun k _ => ?_)
    rw [iterKernelId, iterKernelId]
    exact hBlind
  have hYes : inTrueComponent (diracDist true) := by
    dsimp only [inTrueComponent, diracDist]
    simp
  have hNo : ¬ inTrueComponent (diracDist false) := by
    dsimp only [inTrueComponent, diracDist]
    norm_num
  have hSplit : PrefixSplit prefixOf (fun _ => True) inTrueComponent t :=
    ⟨diracDist true, diracDist false, trivial, trivial, hPrefEq, hYes, hNo⟩
  refine ⟨hSplit, fun alarm hSound => ?_, splitRefutesExactCert hSplit⟩
  obtain ⟨b, _, hNot, hSilent⟩ := splitPassesBad hSplit alarm hSound
  exact ⟨b, hNot, hSilent⟩

/-- **Disconnected / Zero-Conductance Chain Mixing Wall (`disconnectedChainNoMixingWall`):**
on `Bool` with stationary law `fairBool` and identity kernel `idKernel Bool` (two disconnected
ergodic components `{true}` and `{false}`, coinciding with `bscKernel` at `p = 0`):
1. `fairBool` is stationary for `idKernel Bool`.
2. `iterKernel (idKernel Bool) t (diracDist true) = diracDist true` for every `t : ℕ`.
3. Total variation stays identically `1 / 2` and KL divergence stays identically `log 2 > 0`
   at every horizon `t : ℕ` (zero decay).
4. No positive entropy contraction rate `α > 0` holds (`¬ EntropyContraction (idKernel Bool) fairBool α`).
5. Every component-blind readout (including both the constant readout `fun _ => ()` and the
   non-constant distance-to-stationarity readout `fun μ => tvDist μ fairBool`) suffers a
   `Dao.Core.Kernel.FiniteLog.PrefixSplit` at every horizon `t : ℕ`, blinding every sound alarm
   and refuting every exact prefix certificate for ergodic-component membership. -/
theorem disconnectedChainNoMixingWall :
    IsStationary (idKernel Bool) fairBool ∧
    (∀ t : ℕ, iterKernel (idKernel Bool) t (diracDist true) = diracDist true) ∧
    (∀ t : ℕ,
      tvDist (iterKernel (idKernel Bool) t (diracDist true)) fairBool = 1 / 2 ∧
      klDiv (iterKernel (idKernel Bool) t (diracDist true)) fairBool = Real.log 2 ∧
      0 < Real.log 2) ∧
    (∀ α : ℝ, 0 < α → ¬ EntropyContraction (idKernel Bool) fairBool α) ∧
    (∀ {Q : Type} (readout : FinDist Bool → Q),
      readout (diracDist true) = readout (diracDist false) →
      ∀ t : ℕ,
        let prefixOf : ℕ → FinDist Bool → List Q :=
          fun n μ => streamPrefix n (fun k => readout (iterKernel (idKernel Bool) k μ))
        let inTrueComponent : FinDist Bool → Prop := fun μ => μ.w true = 1
        PrefixSplit prefixOf (fun _ => True) inTrueComponent t ∧
        (∀ alarm : List Q → Bool,
          SoundAlarm prefixOf (fun _ => True) inTrueComponent t alarm →
          ∃ b : FinDist Bool, ¬ inTrueComponent b ∧ alarm (prefixOf t b) = false) ∧
        ¬ ExactPrefixCert prefixOf (fun _ => True) inTrueComponent t) ∧
    (∀ t : ℕ,
      let prefixTv : ℕ → FinDist Bool → List ℝ :=
        fun n μ => streamPrefix n (fun k => tvDist (iterKernel (idKernel Bool) k μ) fairBool)
      let inTrueComponent : FinDist Bool → Prop := fun μ => μ.w true = 1
      PrefixSplit prefixTv (fun _ => True) inTrueComponent t ∧
      ¬ ExactPrefixCert prefixTv (fun _ => True) inTrueComponent t) := by
  have hStat : IsStationary (idKernel Bool) fairBool := idKernelStationary fairBool
  have hFix : ∀ t : ℕ, iterKernel (idKernel Bool) t (diracDist true) = diracDist true :=
    fun t => iterKernelId t (diracDist true)
  have hConst : ∀ t : ℕ,
      tvDist (iterKernel (idKernel Bool) t (diracDist true)) fairBool = 1 / 2 ∧
      klDiv (iterKernel (idKernel Bool) t (diracDist true)) fairBool = Real.log 2 ∧
      0 < Real.log 2 := by
    intro t
    rw [hFix t, tvDistDiracTrueFairBool, klDivDiracTrueFairBool]
    exact ⟨rfl, rfl, Real.log_pos one_lt_two⟩
  have hNoCon : ∀ α : ℝ, 0 < α → ¬ EntropyContraction (idKernel Bool) fairBool α :=
    fun α hα => idKernelNoPositiveContraction fairBool
      (fairBoolFullSupport true) (by dsimp only [fairBool]; norm_num) α hα
  have hTvBlind : tvDist (diracDist true) fairBool = tvDist (diracDist false) fairBool := by
    rw [tvDistDiracTrueFairBool, tvDistDiracFalseFairBool]
  refine ⟨hStat, hFix, hConst, hNoCon,
    fun readout hBlind t => disconnectedChainPrefixSplit readout hBlind t,
    fun t => ?_⟩
  have hTv := disconnectedChainPrefixSplit (fun μ => tvDist μ fairBool) hTvBlind t
  exact ⟨hTv.1, hTv.2.2⟩

end DisconnectedWall

end Dao.Analysis.Probability.LogSobolevMixing
