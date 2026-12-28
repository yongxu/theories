import Dao.Analysis.Dynamics.TimeVaryingDataRate
import Dao.Analysis.Probability.NoisyHandoffThreshold
import Dao.Analysis.Probability.Coding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-!
# Noisy Data-Rate Bridge: Randomized Conflict Walls, Birth–Death Balance, Survival Tails, Disturbed Plants, and Serial BSC Fano Bounds

This module extends deterministic conflict/data-rate walls to randomized decoders, non-uniform
priors, reversible and irreversible failure chains, bounded adversarial plant disturbances, and
finite-use serial binary symmetric channels.

**Main theorem.** `randomizedApproxConflictWall`: over `K` pairwise-conflicting scenarios
(`1 ≤ K`), any encoder `q : Fin K → Fin C` and any randomized decoder `π : Fin C → FinDist A`
achieve average success at most `C / K` and average error at least `1 - C / K`.

**Main theorem.** `nonUniformPriorMinEntropyBound`: for any prior `μ : FinDist (Fin K)`
(`1 ≤ K`), the success probability `1 - avgErr` is bounded by `C * max_i μ.w i` (exposing
equiprobability / min-entropy as load-bearing), contrasted by `nonUniformPriorSkewedWitness`
where a skewed prior survives with `C = 1`.

**Main theorem.** `birthDeathStationaryLaw`: on a non-absorbing birth–death chain on
`Fin (H + 1)` with up-rate `ε > 0`, down-rate `ρ > 0`, and `ε + ρ ≤ 1`, the exact stationary law
satisfies `π(d) = π(0) * (ε / ρ) ^ d`, with a sharp trichotomy at `r = ε / ρ` on the boundary
mass `π(H)`.

**Main theorem.** `irreversibleSurvivalTendstoZero`: if step failure rates `ε : ℕ → ℝ` satisfy
`0 ≤ ε t < 1` and cumulative survival stays above `1 - δ` (`0 ≤ δ < 1`) at every horizon `T`,
then `∑_{t < T} ε t ≤ -Real.log (1 - δ)`, `ε t → 0`, and any sequence pair obeying
`(1 - ε t) * K t ≤ C t` satisfies `(1 - η) * K t ≤ C t` eventually for every `η > 0`.

**Main theorem.** `tvDisturbedDataRateWall`: for a time-varying scalar linear plant
`x_{t+1} = α t * x_t + u_t + w_t` with `|w_t| ≤ W t` (`0 ≤ W t`, `0 < α t`, `1 ≤ M t`), any
horizon `T ≥ 1` where `(B - W (T - 1)) * ∏ M_i < P_T * δ + ∑_{s < T - 1} (P_T / P_{s+1}) * W s`
forces an indistinguishable pair separating beyond `2 * B` (handling `B < W (T - 1)` directly via
one-step disturbance escape even when `R = 0`).

**Main theorem.** `tvDisturbedQuantizerViable`: for `τ = 0`, whenever `0 ≤ δ ≤ B` and
`(α t / M t) * B + W t ≤ B` for every `t`, a static uniform quantizer certifies
`Dao.Core.Kernel.Fixpoint.ViabilityKernel` for all `t` and all `|w_t| ≤ W t` (with constant-case
corollary `tvDisturbedConstQuantizerViable`).

**Main theorem.** `serialBscConflictWall`: composes `L` hops of `bscKernel ε` (tracked via
`Dao.Analysis.Probability.NoisyHandoffThreshold.serialChainTvDecay`) into `bscCapacityLe` and
`Dao.Analysis.Probability.Coding.fanoInequality` over `K ≥ 2` uniform pairwise-conflicting
scenarios transmitted in `m` channel uses.

**Main theorem.** `noisyRateWallParamIndep`: the asymptotic disturbed data-rate overflow
predicate does not depend on the declared viability bound `B`, so by
`Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` it entails no choice of `B`.

## Source → Transformation → Cost Ledger

- **Source (external freedom):** Pairwise-conflicting scenarios `OK : Fin K → A → Prop`, prior
  `μ : FinDist (Fin K)`, transition rates `(ε, ρ)`, step failure rates `ε : ℕ → ℝ`, initial
  interval `[x₀ - δ, x₀ + δ]` plus bounded disturbances `|w_t| ≤ W t`, and channel flip rate
  `ε ∈ [0, 1 / 2]` over `L` serial hops and `m` uses.
- **Transformation:** Finite-alphabet encoding `q` and randomized decoding `π`; birth–death
  Markov kernel on `Fin (H + 1)`; survival product `∏ (1 - ε t)`; adaptive closed-loop control
  with causal policy `π`; static uniform bin quantization; and `m`-use memoryless `L`-hop BSC.
- **Cost:** Randomization provides zero gain over deterministic packing (`C / K`). Under
  non-uniform priors, the bound relaxes to `C * max_i μ.w i`. Boundary occupancy transitions
  sharply at `ε / ρ = 1`. Irreversible survival forces summable failure rates. Disturbances
  shrink the usable bound by `W (T - 1)` and inflate effective initial uncertainty by
  `∑ (P_T / P_{s+1}) * W s`. Serial BSC noise shrinks per-use capacity from `log 2` to
  `log 2 - binEntropy ((1 - (1 - 2 * ε) ^ L) / 2)`.

## Dumb-Baseline Dual Check

- Against uniform pairwise conflict, a randomized decoder achieves no better average success than
  a deterministic lookup table (`C / K`).
- Against a skewed prior with `μ(0) = 1 - ε`, the trivial constant decoder (`C = 1`) already
  achieves error `ε`, proving equiprobability is load-bearing.
- In the disturbed data-rate feasibility regime `(α t / M t) * B + W t ≤ B`, a memoryless static
  uniform quantizer with no adaptation or learning certifies `ViabilityKernel` for all `t`.

## Assumes / Does Not Prove

- Continuous-state differential entropy, Gaussian / Nair–Evans anytime capacity, and multi-step
  adaptive feedback coding over noisy channels are outside the scope of this module.
- `irreversibleSurvivalTendstoZero` assumes the multiplicative product lower bound
  `1 - δ ≤ ∏_{t < T} (1 - ε t)` (reflecting independence or conditional survival bounds
  `P(S_t | S_{<t}) ≥ 1 - ε t`); correlated failures can break the product law and avoid
  `ε t → 0`.
- `tvDisturbedQuantizerViable` follows the step-matched quantizer convention of
  `Dao.Analysis.Dynamics.TimeVaryingDataRate`: at step `s.t`, the transition uses the uniform
  quantization of `s.x` with `Fin (M s.t)` and any admissible disturbance `|w| ≤ W s.t`, without
  an additional pipeline lag.
- Does not prescribe which viability bound `B` ought to be chosen (see `noisyRateWallParamIndep`).
-/

namespace Dao.Analysis.Dynamics.NoisyDataRateBridge

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Dynamics.BandwidthDriftThreshold
open Dao.Analysis.Dynamics.TimeVaryingDataRate
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.NoisyHandoffThreshold
open Dao.Analysis.Probability.Coding

/-! ## 1. Randomized Decoders & Non-Uniform Prior Min-Entropy Bounds -/

/-- For pairwise-conflicting scenarios `OK`, the sum of success probabilities of any single
action distribution `μ : FinDist A` across all `K` scenarios is at most `1`. -/
private theorem sumSuccessLeOne {K : ℕ} {A : Type*} [Fintype A]
    (OK : Fin K → A → Prop)
    (hConf : ∀ i j : Fin K, i ≠ j → ∀ a : A, ¬ (OK i a ∧ OK j a))
    (μ : FinDist A) :
    (∑ i : Fin K, ∑ a : A, if OK i a then μ.w a else 0) ≤ 1 := by
  rw [Finset.sum_comm]
  calc
    (∑ a : A, ∑ i : Fin K, if OK i a then μ.w a else 0)
        ≤ ∑ a : A, μ.w a := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hEx : ∃ i₀ : Fin K, OK i₀ a
          · obtain ⟨i₀, hi₀⟩ := hEx
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro i _ hne
              have hNot : ¬ OK i a := fun hi => hConf i i₀ hne a ⟨hi, hi₀⟩
              simp [hNot]
            · intro hMem
              exact absurd (Finset.mem_univ i₀) hMem
          · push Not at hEx
            calc
              (∑ i : Fin K, if OK i a then μ.w a else 0) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                simp [hEx i]
              _ ≤ μ.w a := μ.nonneg a
    _ = 1 := μ.sumEqOne

/-- **Weighted sum bound across `C` codewords.** For any encoder `q : Fin K → Fin C` and
randomized decoder `π : Fin C → FinDist A` on pairwise-conflicting scenarios, the unweighted
sum of per-scenario success probabilities is at most `C`. -/
private theorem sumEncodedSuccessLeCard {K C : ℕ} {A : Type*} [Fintype A]
    (OK : Fin K → A → Prop)
    (hConf : ∀ i j : Fin K, i ≠ j → ∀ a : A, ¬ (OK i a ∧ OK j a))
    (q : Fin K → Fin C) (π : Fin C → FinDist A) :
    (∑ i : Fin K, ∑ a : A, if OK i a then (π (q i)).w a else 0) ≤ (C : ℝ) := by
  let succ : Fin K → ℝ := fun i => ∑ a : A, if OK i a then (π (q i)).w a else 0
  have hSuccNonneg : ∀ i : Fin K, 0 ≤ succ i := fun i =>
    Finset.sum_nonneg fun a _ => by split_ifs; exact (π (q i)).nonneg a; exact le_rfl
  calc
    (∑ i : Fin K, succ i)
        = ∑ c : Fin C, ∑ i ∈ Finset.univ.filter (fun i : Fin K => q i = c), succ i := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := q) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
    _ ≤ ∑ c : Fin C, ∑ i : Fin K, ∑ a : A, if OK i a then (π c).w a else 0 := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hEq :
              (∑ i ∈ Finset.univ.filter (fun i : Fin K => q i = c), succ i) =
                ∑ i ∈ Finset.univ.filter (fun i : Fin K => q i = c),
                  ∑ a : A, if OK i a then (π c).w a else 0 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hqi : q i = c := (Finset.mem_filter.mp hi).2
            simp [succ, hqi]
          rw [hEq]
          refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
          exact Finset.sum_nonneg fun a _ => by split_ifs; exact (π c).nonneg a; exact le_rfl
    _ ≤ ∑ _c : Fin C, (1 : ℝ) :=
          Finset.sum_le_sum fun c _ => sumSuccessLeOne OK hConf (π c)
    _ = (C : ℝ) := by simp

/-- **Randomized approximation conflict wall.** For `K ≥ 1` pairwise-conflicting scenarios,
randomizing the decoder `π : Fin C → FinDist A` provides zero advantage over deterministic
packing: average success is at most `C / K` and average error is at least `1 - C / K`. -/
theorem randomizedApproxConflictWall {K C : ℕ} {A : Type*} [Fintype A]
    (hK : 1 ≤ K)
    (OK : Fin K → A → Prop)
    (hConf : ∀ i j : Fin K, i ≠ j → ∀ a : A, ¬ (OK i a ∧ OK j a))
    (q : Fin K → Fin C) (π : Fin C → FinDist A) :
    let avgSucc : ℝ :=
      (∑ i : Fin K, ∑ a : A, if OK i a then (π (q i)).w a else 0) / (K : ℝ)
    let avgErr : ℝ :=
      (∑ i : Fin K, (1 - ∑ a : A, if OK i a then (π (q i)).w a else 0)) / (K : ℝ)
    avgSucc ≤ (C : ℝ) / (K : ℝ) ∧ 1 - (C : ℝ) / (K : ℝ) ≤ avgErr := by
  intro avgSucc avgErr
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hSumLe : (∑ i : Fin K, ∑ a : A, if OK i a then (π (q i)).w a else 0) ≤ (C : ℝ) :=
    sumEncodedSuccessLeCard OK hConf q π
  have hSuccLe : avgSucc ≤ (C : ℝ) / (K : ℝ) := div_le_div_of_nonneg_right hSumLe hKpos.le
  have hErrEq : avgErr = 1 - avgSucc := by
    dsimp only [avgErr, avgSucc]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_div, div_self hKpos.ne']
  exact ⟨hSuccLe, by linarith⟩

/-- **Non-uniform prior min-entropy bound.** Under an arbitrary prior `μ : FinDist (Fin K)`
(`1 ≤ K`), any encoder `q : Fin K → Fin C` and randomized decoder `π : Fin C → FinDist A`
satisfy `1 - avgErr ≤ C * max_i μ.w i`, exposing equiprobability / min-entropy as a load-bearing
premise of the uniform `C / K` wall. -/
theorem nonUniformPriorMinEntropyBound {K C : ℕ} {A : Type*} [Fintype A]
    (hK : 1 ≤ K)
    (OK : Fin K → A → Prop)
    (hConf : ∀ i j : Fin K, i ≠ j → ∀ a : A, ¬ (OK i a ∧ OK j a))
    (μ : FinDist (Fin K)) (q : Fin K → Fin C) (π : Fin C → FinDist A) :
    let hNe : (Finset.univ : Finset (Fin K)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hK⟩, Finset.mem_univ _⟩
    let pMax : ℝ := Finset.univ.sup' hNe μ.w
    let avgErr : ℝ :=
      ∑ i : Fin K, μ.w i * (1 - ∑ a : A, if OK i a then (π (q i)).w a else 0)
    1 - avgErr ≤ (C : ℝ) * pMax ∧ 1 - (C : ℝ) * pMax ≤ avgErr := by
  intro hNe pMax avgErr
  have hSuccNonneg : ∀ i : Fin K, 0 ≤ ∑ a : A, if OK i a then (π (q i)).w a else 0 := fun i =>
    Finset.sum_nonneg fun a _ => by split_ifs; exact (π (q i)).nonneg a; exact le_rfl
  have hpMaxNonneg : 0 ≤ pMax :=
    le_trans (μ.nonneg ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hK⟩)
      (Finset.le_sup' μ.w (Finset.mem_univ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hK⟩))
  have hOneSubEq :
      1 - avgErr =
        ∑ i : Fin K, μ.w i * ∑ a : A, if OK i a then (π (q i)).w a else 0 := by
    dsimp only [avgErr]
    have hDist :
        (∑ i : Fin K, μ.w i * (1 - ∑ a : A, if OK i a then (π (q i)).w a else 0)) =
          (∑ i : Fin K, μ.w i) -
            ∑ i : Fin K, μ.w i * ∑ a : A, if OK i a then (π (q i)).w a else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hDist, μ.sumEqOne]
    ring
  have hBound : 1 - avgErr ≤ (C : ℝ) * pMax := by
    rw [hOneSubEq]
    calc
      (∑ i : Fin K, μ.w i * ∑ a : A, if OK i a then (π (q i)).w a else 0)
          ≤ ∑ i : Fin K, pMax * ∑ a : A, if OK i a then (π (q i)).w a else 0 := by
            refine Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_right (Finset.le_sup' μ.w hi) (hSuccNonneg i)
      _ = pMax * ∑ i : Fin K, ∑ a : A, if OK i a then (π (q i)).w a else 0 := by
            rw [← Finset.mul_sum]
      _ ≤ pMax * (C : ℝ) :=
            mul_le_mul_of_nonneg_left (sumEncodedSuccessLeCard OK hConf q π) hpMaxNonneg
      _ = (C : ℝ) * pMax := mul_comm _ _
  exact ⟨hBound, by linarith⟩

/-- **Skewed-prior survival witness.** For any `K ≥ 2` and `ε ∈ [0, 1]`, the skewed prior placing
mass `1 - ε` on scenario `0` and `ε / (K - 1)` on each remaining scenario survives pairwise
conflict with a single codeword `C = 1` and exact error `ε`. -/
theorem nonUniformPriorSkewedWitness {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ (μ : FinDist (Fin K)) (q : Fin K → Fin 1) (π : Fin 1 → FinDist (Fin K)),
      let OK : Fin K → Fin K → Prop := fun i a => i = a
      (∀ i j : Fin K, i ≠ j → ∀ a : Fin K, ¬ (OK i a ∧ OK j a)) ∧
      μ.w ⟨0, by omega⟩ = 1 - ε ∧
      (∑ i : Fin K, μ.w i * (1 - ∑ a : Fin K, if OK i a then (π (q i)).w a else 0)) = ε := by
  let i0 : Fin K := ⟨0, by omega⟩
  have hKm1Pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K - 1)
  let μ : FinDist (Fin K) :=
    { w := fun i => if i = i0 then 1 - ε else ε / ((K - 1 : ℕ) : ℝ)
      nonneg := fun i => by
        split_ifs
        · linarith
        · exact div_nonneg hε0 hKm1Pos.le
      sumEqOne := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        have hTail :
            (∑ i ∈ Finset.univ.erase i0,
              (if i = i0 then 1 - ε else ε / ((K - 1 : ℕ) : ℝ))) =
              ((K - 1 : ℕ) : ℝ) * (ε / ((K - 1 : ℕ) : ℝ)) := by
          have hEq :
              (∑ i ∈ Finset.univ.erase i0,
                (if i = i0 then 1 - ε else ε / ((K - 1 : ℕ) : ℝ))) =
                ∑ _i ∈ Finset.univ.erase i0, (ε / ((K - 1 : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [(Finset.mem_erase.mp hi).1]
          rw [hEq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [↓reduceIte, hTail]
        field_simp [hKm1Pos.ne']
        ring }
  refine ⟨μ, fun _ => ⟨0, by decide⟩, fun _ => diracDist i0, ?_, ?_, ?_⟩
  · intro i j hij a ⟨hi, hj⟩
    exact hij (hi.trans hj.symm)
  · simp [μ, i0]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hHead : μ.w i0 * (1 - ∑ a : Fin K, if i0 = a then (diracDist i0).w a else 0) = 0 := by
      simp [diracDist]
    have hTail :
        (∑ i ∈ Finset.univ.erase i0,
          μ.w i * (1 - ∑ a : Fin K, if i = a then (diracDist i0).w a else 0)) = ε := by
      have hEq :
          (∑ i ∈ Finset.univ.erase i0,
            μ.w i * (1 - ∑ a : Fin K, if i = a then (diracDist i0).w a else 0)) =
            ∑ _i ∈ Finset.univ.erase i0, (ε / ((K - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have hSum0 : (∑ a : Fin K, if i = a then (diracDist i0).w a else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases ha : i = a
          · subst ha
            simp [diracDist, hne]
          · simp [ha]
        simp [μ, hne, hSum0]
      rw [hEq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hKm1Pos.ne']
    rw [hHead, zero_add, hTail]

/-! ## 2. Birth–Death Stationary Law & Sharp Trichotomy -/

/-- Reflecting (non-absorbing) birth–death Markov kernel on `Fin (H + 1)` with up-rate `ε`,
down-rate `ρ`, and self-loop holding probability `1 - ε - ρ` (with boundary reflections). -/
def birthDeathKernel (H : ℕ) (ε ρ : ℝ) (hε0 : 0 < ε) (hρ0 : 0 < ρ) (hSum : ε + ρ ≤ 1) :
    FinKernel (Fin (H + 1)) (Fin (H + 1)) :=
  fun d =>
    { w := fun d' =>
        (if d.val + 1 = d'.val then ε else 0) +
        (if d'.val + 1 = d.val then ρ else 0) +
        (if d = d' then
          1 - (if d.val < H then ε else 0) - (if 0 < d.val then ρ else 0)
        else 0)
      nonneg := fun d' => by
        have h1 : 0 ≤ (if d.val + 1 = d'.val then ε else 0) := by split_ifs <;> linarith
        have h2 : 0 ≤ (if d'.val + 1 = d.val then ρ else 0) := by split_ifs <;> linarith
        have h3 : 0 ≤ (if d = d' then
            1 - (if d.val < H then ε else 0) - (if 0 < d.val then ρ else 0) else 0) := by
          split_ifs <;> linarith
        linarith
      sumEqOne := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hUp :
            (∑ d' : Fin (H + 1), if d.val + 1 = d'.val then ε else 0) =
              if d.val < H then ε else 0 := by
          by_cases hd : d.val < H
          · rw [if_pos hd]
            rw [Finset.sum_eq_single ⟨d.val + 1, Nat.succ_lt_succ hd⟩]
            · simp
            · intro d' _ hne
              have : d.val + 1 ≠ d'.val := fun h => hne (Fin.ext h.symm)
              simp [this]
            · intro hMem
              exact absurd (Finset.mem_univ _) hMem
          · rw [if_neg hd]
            refine Finset.sum_eq_zero fun d' _ => ?_
            have : d.val + 1 ≠ d'.val := by omega
            simp [this]
        have hDn :
            (∑ d' : Fin (H + 1), if d'.val + 1 = d.val then ρ else 0) =
              if 0 < d.val then ρ else 0 := by
          by_cases hd : 0 < d.val
          · rw [if_pos hd]
            rw [Finset.sum_eq_single ⟨d.val - 1, by omega⟩]
            · simp [Nat.sub_add_cancel hd]
            · intro d' _ hne
              have : d'.val + 1 ≠ d.val := fun h => hne (Fin.ext (by
                change d'.val = d.val - 1; omega))
              simp [this]
            · intro hMem
              exact absurd (Finset.mem_univ _) hMem
          · rw [if_neg hd]
            refine Finset.sum_eq_zero fun d' _ => ?_
            have : d'.val + 1 ≠ d.val := by omega
            simp [this]
        have hSelf :
            (∑ d' : Fin (H + 1),
              if d = d' then
                1 - (if d.val < H then ε else 0) - (if 0 < d.val then ρ else 0)
              else 0) =
              1 - (if d.val < H then ε else 0) - (if 0 < d.val then ρ else 0) := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro d' _ hne
            simp [hne.symm]
          · intro hMem
            exact absurd (Finset.mem_univ d) hMem
        rw [hUp, hDn, hSelf]
        ring }

/-- Exact stationary distribution `π(d) = (ε / ρ)^d / ∑_{j ≤ H} (ε / ρ)^j` of
`birthDeathKernel H ε ρ`. -/
noncomputable def birthDeathStat (H : ℕ) (ε ρ : ℝ) (hε0 : 0 < ε) (hρ0 : 0 < ρ) :
    FinDist (Fin (H + 1)) :=
  let r : ℝ := ε / ρ
  let Z : ℝ := ∑ j : Fin (H + 1), r ^ j.val
  have hrPos : 0 < r := div_pos hε0 hρ0
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun j _ => pow_pos hrPos j.val)
      ⟨⟨0, Nat.zero_lt_succ H⟩, Finset.mem_univ _⟩
  { w := fun d => r ^ d.val / Z
    nonneg := fun d => div_nonneg (pow_nonneg hrPos.le d.val) hZpos.le
    sumEqOne := by
      change (∑ d : Fin (H + 1), r ^ d.val / Z) = 1
      rw [← Finset.sum_div]
      exact div_self hZpos.ne' }

/-- **Birth–death stationary law and sharp trichotomy at `r = ε / ρ`.**
Proves:
1. exact geometric form `π(d) = π(0) * (ε / ρ) ^ d`;
2. exact stationarity `pushKernel (birthDeathKernel H ε ρ ...) π = π`;
3. sharp boundary trichotomy:
   - `r < 1 ⇒ π(H) ≤ r ^ H`,
   - `r = 1 ⇒ π(H) = 1 / (H + 1)`,
   - `r > 1 ⇒ 1 - ρ / ε < π(H)`. -/
theorem birthDeathStationaryLaw (H : ℕ) {ε ρ : ℝ}
    (hε0 : 0 < ε) (hρ0 : 0 < ρ) (hSum : ε + ρ ≤ 1) :
    let K := birthDeathKernel H ε ρ hε0 hρ0 hSum
    let π := birthDeathStat H ε ρ hε0 hρ0
    let r : ℝ := ε / ρ
    let i0 : Fin (H + 1) := ⟨0, Nat.zero_lt_succ H⟩
    let iH : Fin (H + 1) := ⟨H, Nat.lt_succ_self H⟩
    (∀ d : Fin (H + 1), π.w d = π.w i0 * r ^ d.val) ∧
    pushKernel K π = π ∧
    (r < 1 → π.w iH ≤ r ^ H) ∧
    (r = 1 → π.w iH = 1 / ((H : ℝ) + 1)) ∧
    (1 < r → 1 - ρ / ε < π.w iH) := by
  intro K π r i0 iH
  have hrPos : 0 < r := div_pos hε0 hρ0
  let Z : ℝ := ∑ j : Fin (H + 1), r ^ j.val
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun j _ => pow_pos hrPos j.val) ⟨i0, Finset.mem_univ i0⟩
  have hGeom : ∀ d : Fin (H + 1), π.w d = π.w i0 * r ^ d.val := by
    intro d
    change r ^ d.val / Z = (r ^ 0 / Z) * r ^ d.val
    rw [pow_zero]
    ring
  have hBal : ∀ (d d' : Fin (H + 1)), d.val + 1 = d'.val → π.w d * ε = π.w d' * ρ := by
    intro d d' hstep
    change (r ^ d.val / Z) * ε = (r ^ d'.val / Z) * ρ
    rw [← hstep, pow_succ]
    dsimp only [r]
    field_simp [hρ0.ne', hZpos.ne']
  have hStat : pushKernel K π = π := by
    refine FinDist.ext fun d' => ?_
    change ∑ d : Fin (H + 1), π.w d * (K d).w d' = π.w d'
    dsimp only [K, birthDeathKernel]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hT1 :
        (∑ d : Fin (H + 1), π.w d * if d.val + 1 = d'.val then ε else 0) =
          if 0 < d'.val then π.w d' * ρ else 0 := by
      by_cases hd' : 0 < d'.val
      · rw [if_pos hd']
        let prev : Fin (H + 1) := ⟨d'.val - 1, by omega⟩
        rw [Finset.sum_eq_single prev]
        · have hstep : prev.val + 1 = d'.val := by dsimp [prev]; omega
          simp only [hstep, ↓reduceIte]
          exact hBal prev d' hstep
        · intro d _ hne
          have : d.val + 1 ≠ d'.val := fun h => hne (Fin.ext (by dsimp [prev]; omega))
          simp [this]
        · intro hMem
          exact absurd (Finset.mem_univ prev) hMem
      · rw [if_neg hd']
        refine Finset.sum_eq_zero fun d _ => ?_
        have : d.val + 1 ≠ d'.val := by omega
        simp [this]
    have hT2 :
        (∑ d : Fin (H + 1), π.w d * if d'.val + 1 = d.val then ρ else 0) =
          if d'.val < H then π.w d' * ε else 0 := by
      by_cases hd' : d'.val < H
      · rw [if_pos hd']
        let nxt : Fin (H + 1) := ⟨d'.val + 1, Nat.succ_lt_succ hd'⟩
        rw [Finset.sum_eq_single nxt]
        · have hstep : d'.val + 1 = nxt.val := rfl
          simp only [hstep, ↓reduceIte]
          exact (hBal d' nxt hstep).symm
        · intro d _ hne
          have : d'.val + 1 ≠ d.val := fun h => hne (Fin.ext (by dsimp [nxt]; omega))
          simp [this]
        · intro hMem
          exact absurd (Finset.mem_univ nxt) hMem
      · rw [if_neg hd']
        refine Finset.sum_eq_zero fun d _ => ?_
        have : d'.val + 1 ≠ d.val := by omega
        simp [this]
    have hT3 :
        (∑ d : Fin (H + 1), π.w d *
          if d = d' then
            1 - (if d.val < H then ε else 0) - (if 0 < d.val then ρ else 0)
          else 0) =
          π.w d' * (1 - (if d'.val < H then ε else 0) - (if 0 < d'.val then ρ else 0)) := by
      rw [Finset.sum_eq_single d']
      · simp
      · intro d _ hne
        simp [hne]
      · intro hMem
        exact absurd (Finset.mem_univ d') hMem
    rw [hT1, hT2, hT3]
    split_ifs <;> ring
  have hSub : r < 1 → π.w iH ≤ r ^ H := by
    intro _
    change r ^ H / Z ≤ r ^ H
    have hZge1 : 1 ≤ Z := by
      calc (1 : ℝ) = r ^ i0.val := by simp [i0]
        _ ≤ ∑ j : Fin (H + 1), r ^ j.val :=
            Finset.single_le_sum (fun j _ => pow_nonneg hrPos.le j.val) (Finset.mem_univ i0)
    exact div_le_self (pow_nonneg hrPos.le H) hZge1
  have hCrit : r = 1 → π.w iH = 1 / ((H : ℝ) + 1) := by
    intro hr1
    change r ^ H / Z = 1 / ((H : ℝ) + 1)
    have hZeq : Z = (H : ℝ) + 1 := by
      dsimp only [Z]
      simp [hr1]
    rw [hr1, one_pow, hZeq]
  have hSup : 1 < r → 1 - ρ / ε < π.w iH := by
    intro hr1
    change 1 - ρ / ε < r ^ H / Z
    have hZeq : Z = (r ^ (H + 1) - 1) / (r - 1) := by
      dsimp only [Z]
      rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j)]
      exact geom_sum_eq (ne_of_gt hr1) (H + 1)
    have hrSubPos : 0 < r - 1 := by linarith
    have hZlt : Z < r ^ (H + 1) / (r - 1) := by
      rw [hZeq]
      exact div_lt_div_of_pos_right (by linarith) hrSubPos
    have hPowHpos : 0 < r ^ H := pow_pos hrPos H
    have hDivLt :
        r ^ H / (r ^ (H + 1) / (r - 1)) < r ^ H / Z :=
      div_lt_div_of_pos_left hPowHpos hZpos hZlt
    have hLhsEq : r ^ H / (r ^ (H + 1) / (r - 1)) = 1 - ρ / ε := by
      rw [pow_succ]
      dsimp only [r]
      field_simp [hε0.ne', hρ0.ne', hPowHpos.ne', hrSubPos.ne']
    linarith
  exact ⟨hGeom, hStat, hSub, hCrit, hSup⟩

/-! ## 3. Irreversible Survival Tail Bound -/

/-- **Irreversible survival forces vanishing step failure rates.** If `0 ≤ ε t < 1`, `0 ≤ δ < 1`,
and cumulative survival obeys `1 - δ ≤ ∏_{t < T} (1 - ε t)` for every horizon `T` (requiring
independence or conditional survival lower bounds; correlated failures can violate the product
premise), then the cumulative failure sum is bounded by `-Real.log (1 - δ)`, `ε t → 0`, and any
pair `(K, C)` with `0 ≤ K t` and `(1 - ε t) * K t ≤ C t` satisfies `(1 - η) * K t ≤ C t`
eventually for every `η > 0`. -/
theorem irreversibleSurvivalTendstoZero {ε : ℕ → ℝ} {δ : ℝ}
    (hε0 : ∀ t, 0 ≤ ε t) (hε1 : ∀ t, ε t < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hSurv : ∀ T : ℕ, 1 - δ ≤ ∏ i : Fin T, (1 - ε i.val)) :
    (∀ T : ℕ, (∑ i : Fin T, ε i.val) ≤ -Real.log (1 - δ)) ∧
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    (∀ (K C : ℕ → ℝ), (∀ t, 0 ≤ K t) → (∀ t, (1 - ε t) * K t ≤ C t) →
      ∀ η : ℝ, 0 < η → ∀ᶠ t in Filter.atTop, (1 - η) * K t ≤ C t) := by
  have _ := hδ0
  have h1mδPos : 0 < 1 - δ := by linarith
  have hSumLe : ∀ T : ℕ, (∑ i : Fin T, ε i.val) ≤ -Real.log (1 - δ) := by
    intro T
    have hProdLe :
        (∏ i : Fin T, (1 - ε i.val)) ≤ ∏ i : Fin T, Real.exp (-ε i.val) := by
      refine Finset.prod_le_prod (fun i _ => by linarith [hε1 i.val]) (fun i _ => ?_)
      have h := Real.add_one_le_exp (-ε i.val)
      linarith
    have hExpEq :
        (∏ i : Fin T, Real.exp (-ε i.val)) = Real.exp (-(∑ i : Fin T, ε i.val)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hExpGe : 1 - δ ≤ Real.exp (-(∑ i : Fin T, ε i.val)) :=
      (hSurv T).trans (hProdLe.trans hExpEq.le)
    have hLogLe := Real.log_le_log h1mδPos hExpGe
    rw [Real.log_exp] at hLogLe
    linarith
  have hSummable : Summable ε :=
    summable_of_sum_range_le hε0 (fun T => by
      rw [← Fin.sum_univ_eq_sum_range]
      exact hSumLe T)
  have hTend : Filter.Tendsto ε Filter.atTop (nhds 0) := hSummable.tendsto_atTop_zero
  have hTight :
      ∀ (K C : ℕ → ℝ), (∀ t, 0 ≤ K t) → (∀ t, (1 - ε t) * K t ≤ C t) →
        ∀ η : ℝ, 0 < η → ∀ᶠ t in Filter.atTop, (1 - η) * K t ≤ C t := by
    intro K C hK hCK η hη
    have hEv : ∀ᶠ t in Filter.atTop, ε t < η := hTend.eventually (gt_mem_nhds hη)
    filter_upwards [hEv] with t ht
    calc
      (1 - η) * K t ≤ (1 - ε t) * K t := mul_le_mul_of_nonneg_right (by linarith) (hK t)
      _ ≤ C t := hCK t
  exact ⟨hSumLe, hTend, hTight⟩

/-! ## 4. Time-Varying Disturbed Data-Rate Wall & Static Quantizer Viability -/

/-- Closed-loop state history and dependent transcript for the disturbed scalar linear plant
`x_{t+1} = α t * x_t + u_t + w_t` with adaptive encoder `enc`, causal policy `π`, blackout `τ`,
initial state `x`, and disturbance sequence `w`. -/
noncomputable def closedLoopPairDist {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) (w : ℕ → ℝ) :
    (t : ℕ) → (Fin (t + 1) → ℝ) × ((i : Fin t) → Fin (M i.val))
  | 0 => (fun _ => x, fun i => Fin.elim0 i)
  | t + 1 =>
    let (xs, ws) := closedLoopPairDist α enc π τ x w t
    let σ : Fin (M t) := enc t xs
    let ws' : (i : Fin (t + 1)) → Fin (M i.val) :=
      Fin.lastCases (motive := fun i => Fin (M i.val)) σ (fun j => ws j)
    let u : ℝ := if t < τ then 0 else π t ws
    let xNext : ℝ := α t * xs ⟨t, Nat.lt_succ_self t⟩ + u + w t
    (Fin.snoc xs xNext, ws')

/-- Plant state `x_t` under disturbed time-varying closed-loop evolution. -/
noncomputable def stateAtDist {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) (w : ℕ → ℝ) (t : ℕ) : ℝ :=
  (closedLoopPairDist α enc π τ x w t).1 ⟨t, Nat.lt_succ_self t⟩

/-- Dependent symbol transcript `(σ_0, ..., σ_{T-1})` under disturbed closed-loop evolution. -/
noncomputable def transcriptDist {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (T : ℕ) (x : ℝ) (w : ℕ → ℝ) :
    (i : Fin T) → Fin (M i.val) :=
  (closedLoopPairDist α enc π τ x w T).2

@[simp]
theorem stateAtDistZero {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) (w : ℕ → ℝ) :
    stateAtDist α enc π τ x w 0 = x := by
  rfl

theorem stateAtDistSucc {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) (w : ℕ → ℝ) (t : ℕ) :
    stateAtDist α enc π τ x w (t + 1) =
      α t * stateAtDist α enc π τ x w t +
        (if t < τ then 0 else π t (transcriptDist α enc π τ t x w)) + w t := by
  simp only [stateAtDist, transcriptDist, closedLoopPairDist]
  exact Fin.snoc_last _ _

private theorem transcriptDistCastSucc {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (t : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : Fin t) :
    transcriptDist α enc π τ (t + 1) x w i.castSucc = transcriptDist α enc π τ t x w i := by
  simp [transcriptDist, closedLoopPairDist, Fin.lastCases_castSucc]

private theorem transcriptDistEqOfLe {M : ℕ → ℕ} {α : ℕ → ℝ} {enc : TimeVaryingEncoder M}
    {π : TimeVaryingPolicy M} {τ : ℕ} {x y : ℝ} {wx wy : ℕ → ℝ} :
    ∀ {t T : ℕ}, t ≤ T →
      transcriptDist α enc π τ T x wx = transcriptDist α enc π τ T y wy →
      transcriptDist α enc π τ t x wx = transcriptDist α enc π τ t y wy
  | t, T, hle, hEq => by
    induction T with
    | zero =>
      have ht : t = 0 := Nat.eq_zero_of_le_zero hle
      subst ht; rfl
    | succ T ih =>
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · have hPrev : transcriptDist α enc π τ T x wx = transcriptDist α enc π τ T y wy := by
          funext i
          have h := congrFun hEq i.castSucc
          rw [transcriptDistCastSucc, transcriptDistCastSucc] at h
          exact h
        exact ih (Nat.le_of_lt_succ hlt) hPrev
      · exact hEq

/-- The closed-loop pair up to step `t` depends only on disturbances `w s` with `s < t`. -/
private theorem closedLoopPairDistCongr {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) {w₁ w₂ : ℕ → ℝ} :
    ∀ {t : ℕ}, (∀ s : ℕ, s < t → w₁ s = w₂ s) →
      closedLoopPairDist α enc π τ x w₁ t = closedLoopPairDist α enc π τ x w₂ t
  | 0, _ => rfl
  | t + 1, hEq => by
    have hPrev := closedLoopPairDistCongr α enc π τ x (t := t)
      (fun s hs => hEq s (Nat.lt_succ_of_lt hs))
    have hw : w₁ t = w₂ t := hEq t (Nat.lt_succ_self t)
    simp only [closedLoopPairDist, hPrev, hw]

/-- Changing only the final disturbance `w (T - 1)` leaves the length-`T` transcript invariant. -/
private theorem transcriptDistUpdateLast {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) (w : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) (v : ℝ) :
    transcriptDist α enc π τ T x (Function.update w (T - 1) v) =
      transcriptDist α enc π τ T x w := by
  cases T with
  | zero => omega
  | succ k =>
    have hPrev := closedLoopPairDistCongr α enc π τ x (w₁ := Function.update w k v) (w₂ := w)
      (t := k) (fun s hs => Function.update_of_ne (Nat.ne_of_lt hs) v w)
    simp only [transcriptDist, closedLoopPairDist, Nat.add_sub_cancel, hPrev]

/-- Exact affine state divergence under identical `T`-step transcripts in the disturbed plant. -/
private theorem distStateDiffOfTranscriptEq {M : ℕ → ℕ} {α : ℕ → ℝ} (hα : ∀ t, 0 < α t)
    {enc : TimeVaryingEncoder M} {π : TimeVaryingPolicy M} {τ : ℕ}
    {x y : ℝ} {wx wy : ℕ → ℝ} :
    ∀ {T : ℕ},
      transcriptDist α enc π τ T x wx = transcriptDist α enc π τ T y wy →
      stateAtDist α enc π τ x wx T - stateAtDist α enc π τ y wy T =
        (∏ i : Fin T, α i.val) * (x - y) +
          ∑ s : Fin T,
            ((∏ i : Fin T, α i.val) / (∏ i : Fin (s.val + 1), α i.val)) *
              (wx s.val - wy s.val)
  | 0, _ => by simp [stateAtDistZero]
  | T + 1, hEq => by
    have hPrev : transcriptDist α enc π τ T x wx = transcriptDist α enc π τ T y wy :=
      transcriptDistEqOfLe (Nat.le_succ T) hEq
    have ih := distStateDiffOfTranscriptEq hα (T := T) hPrev
    have hProdSucc : (∏ i : Fin (T + 1), α i.val) = (∏ i : Fin T, α i.val) * α T := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    have hProdPos : 0 < ∏ i : Fin (T + 1), α i.val := Finset.prod_pos fun i _ => hα i.val
    rw [stateAtDistSucc, stateAtDistSucc, hPrev]
    have hStep :
        (α T * stateAtDist α enc π τ x wx T +
            (if T < τ then 0 else π T (transcriptDist α enc π τ T y wy)) + wx T) -
          (α T * stateAtDist α enc π τ y wy T +
            (if T < τ then 0 else π T (transcriptDist α enc π τ T y wy)) + wy T) =
          α T * (stateAtDist α enc π τ x wx T - stateAtDist α enc π τ y wy T) + (wx T - wy T) := by
      ring
    rw [hStep, ih, Fin.sum_univ_castSucc]
    have hLastTerm :
        ((∏ i : Fin (T + 1), α i.val) / (∏ i : Fin ((Fin.last T).val + 1), α i.val)) *
          (wx (Fin.last T).val - wy (Fin.last T).val) = wx T - wy T := by
      change ((∏ i : Fin (T + 1), α i.val) / (∏ i : Fin (T + 1), α i.val)) *
        (wx T - wy T) = wx T - wy T
      rw [div_self hProdPos.ne', one_mul]
    have hInitSum :
        (∑ s : Fin T,
          ((∏ i : Fin (T + 1), α i.val) / (∏ i : Fin (s.castSucc.val + 1), α i.val)) *
            (wx s.castSucc.val - wy s.castSucc.val)) =
          α T * ∑ s : Fin T,
            ((∏ i : Fin T, α i.val) / (∏ i : Fin (s.val + 1), α i.val)) *
              (wx s.val - wy s.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hDenNe : (∏ i : Fin (s.val + 1), α i.val) ≠ 0 :=
        (Finset.prod_pos fun i _ => hα i.val).ne'
      change ((∏ i : Fin (T + 1), α i.val) / (∏ i : Fin (s.val + 1), α i.val)) *
          (wx s.val - wy s.val) =
        α T * (((∏ i : Fin T, α i.val) / (∏ i : Fin (s.val + 1), α i.val)) *
          (wx s.val - wy s.val))
      rw [hProdSucc]
      field_simp [hDenNe]
    rw [hLastTerm, hInitSum, hProdSucc]
    ring

/-- **Time-varying disturbed data-rate impossibility wall.** For `x_{t+1} = α t * x_t + u_t + w_t`
with `|w_t| ≤ W t` (`0 ≤ W t`, `0 < α t`, `1 ≤ M t`), any horizon `T ≥ 1` and `δ ≥ 0` satisfying
`(B - W (T - 1)) * ∏ M_i < P_T * δ + ∑_{s < T - 1} (P_T / P_{s+1}) * W s` forces an
indistinguishable admissible pair separating beyond `2 * B`, so at least one escapes `[-B, B]`.
Handles `B < W (T - 1)` directly via one-step adversarial disturbance escape (even when `R = 0`). -/
theorem tvDisturbedDataRateWall {M : ℕ → ℕ} (hM : ∀ t, 1 ≤ M t)
    {α W : ℕ → ℝ} (hα : ∀ t, 0 < α t) (hW : ∀ t, 0 ≤ W t)
    (enc : TimeVaryingEncoder M) (π : TimeVaryingPolicy M) (τ T : ℕ) (hT : 1 ≤ T)
    (x₀ δ B : ℝ) (hδ : 0 ≤ δ)
    (hExceed :
      (B - W (T - 1)) * (∏ i : Fin T, (M i.val : ℝ)) <
        (∏ i : Fin T, α i.val) * δ +
          ∑ s : Fin (T - 1),
            ((∏ i : Fin T, α i.val) / (∏ i : Fin (s.val + 1), α i.val)) * W s.val) :
    ∃ (x y : ℝ) (wx wy : ℕ → ℝ),
      x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ x₀ - δ ≤ y ∧ y ≤ x₀ + δ ∧
      (∀ t, |wx t| ≤ W t) ∧ (∀ t, |wy t| ≤ W t) ∧
      transcriptDist α enc π τ T x wx = transcriptDist α enc π τ T y wy ∧
      2 * B < |stateAtDist α enc π τ x wx T - stateAtDist α enc π τ y wy T| ∧
      (B < |stateAtDist α enc π τ x wx T| ∨ B < |stateAtDist α enc π τ y wy T|) := by
  have hUpdateBound : ∀ (w : ℕ → ℝ) (v : ℝ),
      (∀ t, |w t| ≤ W t) → |v| ≤ W (T - 1) →
      ∀ t, |Function.update w (T - 1) v t| ≤ W t := by
    intro w v hw hv t
    by_cases ht : t = T - 1
    · subst ht; simpa using hv
    · simpa [Function.update_of_ne ht] using hw t
  have hStateUpdate : ∀ (x : ℝ) (w : ℕ → ℝ) (v : ℝ),
      stateAtDist α enc π τ x (Function.update w (T - 1) v) T =
        stateAtDist α enc π τ x w T + (v - w (T - 1)) := by
    intro x w v
    cases T with
    | zero => omega
    | succ k =>
      have hPrev := closedLoopPairDistCongr α enc π τ x (w₁ := Function.update w k v) (w₂ := w)
        (t := k) (fun s hs => Function.update_of_ne (Nat.ne_of_lt hs) v w)
      have hStatePrev :
          stateAtDist α enc π τ x (Function.update w k v) k =
            stateAtDist α enc π τ x w k := by
        simp [stateAtDist, hPrev]
      have hTrPrev :
          transcriptDist α enc π τ k x (Function.update w k v) =
            transcriptDist α enc π τ k x w := by
        simp [transcriptDist, hPrev]
      rw [Nat.add_sub_cancel, stateAtDistSucc, stateAtDistSucc, hStatePrev, hTrPrev,
        Function.update_self]
      ring
  by_cases hBW : B < W (T - 1)
  · let w0 : ℕ → ℝ := fun _ => 0
    let wPos : ℕ → ℝ := Function.update w0 (T - 1) (W (T - 1))
    let wNeg : ℕ → ℝ := Function.update w0 (T - 1) (-W (T - 1))
    have hw0 : ∀ t, |w0 t| ≤ W t := fun t => by simp [w0, hW t]
    have hWabs : |W (T - 1)| ≤ W (T - 1) := by rw [abs_of_nonneg (hW (T - 1))]
    have hNegWabs : |-W (T - 1)| ≤ W (T - 1) := by rw [abs_neg, abs_of_nonneg (hW (T - 1))]
    have hTrEq :
        transcriptDist α enc π τ T x₀ wPos = transcriptDist α enc π τ T x₀ wNeg :=
      (transcriptDistUpdateLast α enc π τ x₀ w0 hT (W (T - 1))).trans
        (transcriptDistUpdateLast α enc π τ x₀ w0 hT (-W (T - 1))).symm
    have hGap :
        2 * B < |stateAtDist α enc π τ x₀ wPos T - stateAtDist α enc π τ x₀ wNeg T| := by
      rw [hStateUpdate x₀ w0 (W (T - 1)), hStateUpdate x₀ w0 (-W (T - 1))]
      have hDiff :
          (stateAtDist α enc π τ x₀ w0 T + (W (T - 1) - w0 (T - 1))) -
            (stateAtDist α enc π τ x₀ w0 T + (-W (T - 1) - w0 (T - 1))) = 2 * W (T - 1) := by
        ring
      rw [hDiff, abs_of_nonneg (by linarith [hW (T - 1)])]
      linarith
    have hEsc :
        B < |stateAtDist α enc π τ x₀ wPos T| ∨ B < |stateAtDist α enc π τ x₀ wNeg T| := by
      by_contra hBoth
      push Not at hBoth
      have hTri := abs_sub (stateAtDist α enc π τ x₀ wPos T) (stateAtDist α enc π τ x₀ wNeg T)
      linarith
    exact ⟨x₀, x₀, wPos, wNeg, by linarith, by linarith, by linarith, by linarith,
      hUpdateBound w0 _ hw0 hWabs, hUpdateBound w0 _ hw0 hNegWabs, hTrEq, hGap, hEsc⟩
  · push Not at hBW
    let K : ℕ := ∏ i : Fin T, M i.val
    have hK : 1 ≤ K := Finset.one_le_prod' fun i _ => hM i.val
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
    have hKcast : (K : ℝ) = ∏ i : Fin T, (M i.val : ℝ) := by simp [K, Nat.cast_prod]
    let R : ℝ :=
      (∏ i : Fin T, α i.val) * δ +
        ∑ s : Fin (T - 1),
          ((∏ i : Fin T, α i.val) / (∏ i : Fin (s.val + 1), α i.val)) * W s.val
    have hRpos : 0 < R := by
      have hNonneg : 0 ≤ (B - W (T - 1)) * (K : ℝ) :=
        mul_nonneg (sub_nonneg.mpr hBW) hKpos.le
      rw [hKcast] at hNonneg
      exact lt_of_le_of_lt hNonneg hExceed
    let xOf : ℝ → ℝ := fun θ => x₀ + θ * δ
    let wOf : ℝ → ℕ → ℝ := fun θ s => if s < T - 1 then θ * W s else 0
    have hCardEq : Fintype.card ((i : Fin T) → Fin (M i.val)) = K := by
      simp [K, Fintype.card_pi]
    let equiv : ((i : Fin T) → Fin (M i.val)) ≃ Fin K := Fintype.equivFinOfCardEq hCardEq
    obtain ⟨θ₁, θ₂, hθ₁L, hθ₁R, hθ₂L, hθ₂R, hCol, hSep⟩ :=
      pigeonholeIntervalCover hK (by norm_num : (-1 : ℝ) ≤ 1)
        (fun θ => equiv (transcriptDist α enc π τ T (xOf θ) (wOf θ)))
    have hTrEq0 :
        transcriptDist α enc π τ T (xOf θ₁) (wOf θ₁) =
          transcriptDist α enc π τ T (xOf θ₂) (wOf θ₂) :=
      equiv.injective hCol
    have hDiff0 :
        stateAtDist α enc π τ (xOf θ₁) (wOf θ₁) T -
          stateAtDist α enc π τ (xOf θ₂) (wOf θ₂) T = (θ₁ - θ₂) * R := by
      rw [distStateDiffOfTranscriptEq hα hTrEq0]
      have hSumEq :
          (∑ s : Fin T,
            ((∏ i : Fin T, α i.val) / (∏ i : Fin (s.val + 1), α i.val)) *
              (wOf θ₁ s.val - wOf θ₂ s.val)) =
            (θ₁ - θ₂) * ∑ s : Fin (T - 1),
              ((∏ i : Fin T, α i.val) / (∏ i : Fin (s.val + 1), α i.val)) * W s.val := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
        rw [Fin.sum_univ_castSucc]
        have hLast0 : wOf θ₁ (Fin.last k).val - wOf θ₂ (Fin.last k).val = 0 := by
          simp [wOf]
        rw [hLast0, mul_zero, add_zero]
        have hInit :
            (∑ s : Fin k,
              ((∏ i : Fin (k + 1), α i.val) / (∏ i : Fin (s.castSucc.val + 1), α i.val)) *
                (wOf θ₁ s.castSucc.val - wOf θ₂ s.castSucc.val)) =
              (θ₁ - θ₂) * ∑ s : Fin k,
                ((∏ i : Fin (k + 1), α i.val) / (∏ i : Fin (s.val + 1), α i.val)) * W s.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hW1 : wOf θ₁ s.castSucc.val = θ₁ * W s.val := by
            dsimp only [wOf]
            have hlt : s.castSucc.val < k.succ - 1 := by
              change s.val < k; exact s.isLt
            rw [if_pos hlt]; rfl
          have hW2 : wOf θ₂ s.castSucc.val = θ₂ * W s.val := by
            dsimp only [wOf]
            have hlt : s.castSucc.val < k.succ - 1 := by
              change s.val < k; exact s.isLt
            rw [if_pos hlt]; rfl
          rw [hW1, hW2, Fin.val_castSucc]
          ring
        simpa [Nat.succ_sub_one] using hInit
      rw [hSumEq]
      dsimp only [xOf, R]
      ring
    let d : ℝ :=
      stateAtDist α enc π τ (xOf θ₁) (wOf θ₁) T -
        stateAtDist α enc π τ (xOf θ₂) (wOf θ₂) T
    have hdGt : 2 * (B - W (T - 1)) < |d| := by
      change 2 * (B - W (T - 1)) <
        |stateAtDist α enc π τ (xOf θ₁) (wOf θ₁) T -
          stateAtDist α enc π τ (xOf θ₂) (wOf θ₂) T|
      rw [hDiff0, abs_mul, abs_of_pos hRpos]
      have hMul : 2 * (B - W (T - 1)) * (K : ℝ) < 2 * R := by
        rw [hKcast]; linarith
      have hDiv : 2 * (B - W (T - 1)) < (2 / (K : ℝ)) * R := by
        have := (lt_div_iff₀ hKpos).mpr hMul
        calc
          2 * (B - W (T - 1)) < 2 * R / (K : ℝ) := this
          _ = (2 / (K : ℝ)) * R := by ring
      have hSep' : (2 : ℝ) / (K : ℝ) ≤ |θ₁ - θ₂| := by
        have h1 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
        rwa [h1] at hSep
      exact lt_of_lt_of_le hDiv (mul_le_mul_of_nonneg_right hSep' hRpos.le)
    let v₁ : ℝ := if 0 ≤ d then W (T - 1) else -W (T - 1)
    let v₂ : ℝ := if 0 ≤ d then -W (T - 1) else W (T - 1)
    let w₁ : ℕ → ℝ := Function.update (wOf θ₁) (T - 1) v₁
    let w₂ : ℕ → ℝ := Function.update (wOf θ₂) (T - 1) v₂
    have hwOfBound : ∀ θ : ℝ, -1 ≤ θ → θ ≤ 1 → ∀ t, |wOf θ t| ≤ W t := by
      intro θ hθL hθR t
      dsimp only [wOf]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hW t)]
        calc |θ| * W t ≤ 1 * W t := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hθL, hθR⟩) (hW t)
          _ = W t := one_mul _
      · simp [hW t]
    have hv₁Bound : |v₁| ≤ W (T - 1) := by
      dsimp only [v₁]; split_ifs <;> simp [abs_of_nonneg (hW (T - 1))]
    have hv₂Bound : |v₂| ≤ W (T - 1) := by
      dsimp only [v₂]; split_ifs <;> simp [abs_of_nonneg (hW (T - 1))]
    have hx₁Bounds : x₀ - δ ≤ xOf θ₁ ∧ xOf θ₁ ≤ x₀ + δ := by
      dsimp only [xOf]; constructor <;> nlinarith
    have hx₂Bounds : x₀ - δ ≤ xOf θ₂ ∧ xOf θ₂ ≤ x₀ + δ := by
      dsimp only [xOf]; constructor <;> nlinarith
    have hTrEq :
        transcriptDist α enc π τ T (xOf θ₁) w₁ = transcriptDist α enc π τ T (xOf θ₂) w₂ :=
      (transcriptDistUpdateLast α enc π τ (xOf θ₁) (wOf θ₁) hT v₁).trans
        (hTrEq0.trans (transcriptDistUpdateLast α enc π τ (xOf θ₂) (wOf θ₂) hT v₂).symm)
    have hWlastZero₁ : wOf θ₁ (T - 1) = 0 := by simp [wOf]
    have hWlastZero₂ : wOf θ₂ (T - 1) = 0 := by simp [wOf]
    have hNewDiff :
        stateAtDist α enc π τ (xOf θ₁) w₁ T - stateAtDist α enc π τ (xOf θ₂) w₂ T =
          d + (v₁ - v₂) := by
      rw [hStateUpdate (xOf θ₁) (wOf θ₁) v₁, hStateUpdate (xOf θ₂) (wOf θ₂) v₂,
        hWlastZero₁, hWlastZero₂]
      dsimp only [d]
      ring
    have hAbsNew : |d + (v₁ - v₂)| = |d| + 2 * W (T - 1) := by
      dsimp only [v₁, v₂]
      by_cases hd0 : 0 ≤ d
      · rw [if_pos hd0, if_pos hd0]
        rw [abs_of_nonneg (by linarith [hW (T - 1)]), abs_of_nonneg hd0]
        ring
      · rw [if_neg hd0, if_neg hd0]
        rw [abs_of_nonpos (by linarith [hW (T - 1)]), abs_of_neg (lt_of_not_ge hd0)]
        ring
    have hGap :
        2 * B < |stateAtDist α enc π τ (xOf θ₁) w₁ T - stateAtDist α enc π τ (xOf θ₂) w₂ T| := by
      rw [hNewDiff, hAbsNew]
      linarith
    have hEsc :
        B < |stateAtDist α enc π τ (xOf θ₁) w₁ T| ∨
          B < |stateAtDist α enc π τ (xOf θ₂) w₂ T| := by
      by_contra hBoth
      push Not at hBoth
      have hTri := abs_sub (stateAtDist α enc π τ (xOf θ₁) w₁ T)
        (stateAtDist α enc π τ (xOf θ₂) w₂ T)
      linarith
    exact ⟨xOf θ₁, xOf θ₂, w₁, w₂, hx₁Bounds.1, hx₁Bounds.2, hx₂Bounds.1, hx₂Bounds.2,
      hUpdateBound (wOf θ₁) v₁ (hwOfBound θ₁ hθ₁L hθ₁R) hv₁Bound,
      hUpdateBound (wOf θ₂) v₂ (hwOfBound θ₂ hθ₂L hθ₂R) hv₂Bound,
      hTrEq, hGap, hEsc⟩

/-- State of the step-matched static uniform quantizer under additive disturbances (`τ = 0`). -/
structure DisturbedQuantState where
  t : ℕ
  x : ℝ

/-- Action-labelled `Process` for the disturbed plant driven by a static uniform quantizer
(`τ = 0`), taking both the quantized symbol in `Fin (M s.t)` and any admissible disturbance
`|w| ≤ W s.t`. -/
noncomputable def tvDisturbedQuantizerProcess (α W : ℕ → ℝ) (M : ℕ → ℕ) (B : ℝ)
    (hM : ∀ t, 1 ≤ M t) :
    Process DisturbedQuantState (Σ t : ℕ, Fin (M t) × ℝ) where
  step s a s' :=
    ∃ ha1 : a.1 = s.t,
      |a.2.2| ≤ W s.t ∧
      a.2.1.val = (uniformBin (M s.t) (hM s.t) B s.x).val ∧
      s' = ⟨s.t + 1, α s.t * (s.x - binCenter (M s.t) B (ha1 ▸ a.2.1)) + a.2.2⟩

/-- **Constructive disturbed quantizer viability (`τ = 0`).** Whenever `0 ≤ δ ≤ B`, `0 < α t`,
`1 ≤ M t`, and `(α t / M t) * B + W t ≤ B` for every `t`, the static uniform quantizer certifies
`ViabilityKernel` for every `x₀` with `|x₀| ≤ δ`, and every admissible disturbance `|w| ≤ W s.t`
has an enabled transition staying inside `[-B, B]`. -/
theorem tvDisturbedQuantizerViable {α W : ℕ → ℝ} {M : ℕ → ℕ} {δ B : ℝ}
    (hM : ∀ t, 1 ≤ M t) (hα : ∀ t, 0 < α t)
    (hδ0 : 0 ≤ δ) (hδB : δ ≤ B)
    (hFeas : ∀ t, (α t / (M t : ℝ)) * B + W t ≤ B)
    {x₀ : ℝ} (hx₀ : |x₀| ≤ δ) :
    ViabilityKernel (tvDisturbedQuantizerProcess α W M B hM) (fun s => |s.x| ≤ B) ⟨0, x₀⟩ ∧
    (∀ s : DisturbedQuantState, |s.x| ≤ B → ∀ w : ℝ, |w| ≤ W s.t →
      ∃ s' : DisturbedQuantState,
        (tvDisturbedQuantizerProcess α W M B hM).step s
          ⟨s.t, uniformBin (M s.t) (hM s.t) B s.x, w⟩ s' ∧ |s'.x| ≤ B) := by
  have hB0 : 0 ≤ B := le_trans hδ0 hδB
  have hPreserve : ∀ (s : DisturbedQuantState) (w : ℝ), |s.x| ≤ B → |w| ≤ W s.t →
      |α s.t * (s.x - binCenter (M s.t) B (uniformBin (M s.t) (hM s.t) B s.x)) + w| ≤ B := by
    intro s w hs hw
    have hErr := uniformQuantizerError (hM s.t) hB0 hs
    calc
      |α s.t * (s.x - binCenter (M s.t) B (uniformBin (M s.t) (hM s.t) B s.x)) + w|
          ≤ |α s.t * (s.x - binCenter (M s.t) B (uniformBin (M s.t) (hM s.t) B s.x))| + |w| :=
            abs_add_le _ _
      _ = α s.t * |s.x - binCenter (M s.t) B (uniformBin (M s.t) (hM s.t) B s.x)| + |w| := by
            rw [abs_mul, abs_of_pos (hα s.t)]
      _ ≤ α s.t * (B / (M s.t : ℝ)) + W s.t :=
            add_le_add (mul_le_mul_of_nonneg_left hErr (hα s.t).le) hw
      _ = (α s.t / (M s.t : ℝ)) * B + W s.t := by ring
      _ ≤ B := hFeas s.t
  have hCert :
      ViabilityCert (tvDisturbedQuantizerProcess α W M B hM) (fun s => |s.x| ≤ B)
        (fun s => |s.x| ≤ B) := by
    refine ⟨fun _ h => h, ?_⟩
    intro s a s' hStep hInv
    obtain ⟨ha1, hw, hIdx, rfl⟩ := hStep
    have hBinEq :
        binCenter (M s.t) B (ha1 ▸ a.2.1) =
          binCenter (M s.t) B (uniformBin (M s.t) (hM s.t) B s.x) := by
      have hVal : (ha1 ▸ a.2.1 : Fin (M s.t)).val = a.2.1.val := by
        cases a with
        | mk t p =>
          dsimp only at ha1
          subst ha1
          rfl
      exact congrArg (binCenter (M s.t) B) (Fin.ext (hVal.trans hIdx))
    dsimp only
    rw [hBinEq]
    exact hPreserve s a.2.2 hInv hw
  refine ⟨hCert.kernel (le_trans hx₀ hδB), ?_⟩
  intro s hs w hw
  exact ⟨⟨s.t + 1, α s.t * (s.x - binCenter (M s.t) B (uniformBin (M s.t) (hM s.t) B s.x)) + w⟩,
    ⟨rfl, hw, rfl, rfl⟩, hPreserve s w hs hw⟩

/-- Constant-parameter corollary of `tvDisturbedQuantizerViable`: when `0 ≤ W < B` and
`α * B / (B - W) ≤ (M : ℝ)`, the static uniform quantizer certifies `ViabilityKernel`. -/
theorem tvDisturbedConstQuantizerViable {α W δ B : ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hα : 0 < α) (hW0 : 0 ≤ W) (hWB : W < B)
    (hδ0 : 0 ≤ δ) (hδB : δ ≤ B)
    (hRate : α * B / (B - W) ≤ (M : ℝ))
    {x₀ : ℝ} (hx₀ : |x₀| ≤ δ) :
    ViabilityKernel (tvDisturbedQuantizerProcess (fun _ => α) (fun _ => W) (fun _ => M) B
      (fun _ => hM)) (fun s => |s.x| ≤ B) ⟨0, x₀⟩ := by
  have _ := hW0
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hBWpos : 0 < B - W := sub_pos.mpr hWB
  have hMul : α * B ≤ (M : ℝ) * (B - W) := (div_le_iff₀ hBWpos).mp hRate
  have hFeas : (α / (M : ℝ)) * B + W ≤ B := by
    have hDiv : α * B / (M : ℝ) ≤ B - W := (div_le_iff₀ hMpos).mpr (by linarith)
    linarith [show (α / (M : ℝ)) * B = α * B / (M : ℝ) by ring]
  exact (tvDisturbedQuantizerViable (fun _ => hM) (fun _ => hα) hδ0 hδB (fun _ => hFeas) hx₀).1

/-! ## 5. Serial BSC Capacity Bound, Fano Conflict Wall & Evaluative Non-Entailment -/

/-- Exact entropy of a single `bscKernel` output row equals `Real.binEntropy ε`. -/
private theorem shannonEntropyBscRow {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (x : Bool) :
    shannonEntropy (bscKernel ε hε0 hε1 x) = Real.binEntropy ε := by
  unfold shannonEntropy bscKernel Real.binEntropy
  rw [Fintype.sum_bool]
  cases x <;> simp; ring

/-- Exact entropy chain rule for `jointOfKernel`. -/
private theorem shannonEntropyJointOfKernel {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : FinDist X) (K : FinKernel X Y) :
    shannonEntropy (jointOfKernel μ K) =
      shannonEntropy μ + ∑ x : X, μ.w x * shannonEntropy (K x) := by
  unfold shannonEntropy jointOfKernel
  rw [Fintype.sum_prod_type]
  have hRow : ∀ x : X,
      -(∑ y : Y, μ.w x * (K x).w y * Real.log (μ.w x * (K x).w y)) =
        -(μ.w x * Real.log (μ.w x)) + μ.w x * (-(∑ y : Y, (K x).w y * Real.log ((K x).w y))) := by
    intro x
    by_cases hx : μ.w x = 0
    · simp [hx]
    have hSplit :
        (∑ y : Y, μ.w x * (K x).w y * Real.log (μ.w x * (K x).w y)) =
          (∑ y : Y, μ.w x * (K x).w y * Real.log (μ.w x)) +
            ∑ y : Y, μ.w x * ((K x).w y * Real.log ((K x).w y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : (K x).w y = 0
      · simp [hy]
      rw [Real.log_mul hx hy]
      ring
    rw [hSplit]
    have hSum1 :
        (∑ y : Y, μ.w x * (K x).w y * Real.log (μ.w x)) = μ.w x * Real.log (μ.w x) := by
      calc
        (∑ y : Y, μ.w x * (K x).w y * Real.log (μ.w x))
            = (∑ y : Y, (K x).w y) * (μ.w x * Real.log (μ.w x)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => by ring
        _ = 1 * (μ.w x * Real.log (μ.w x)) := by rw [(K x).sumEqOne]
        _ = μ.w x * Real.log (μ.w x) := one_mul _
    rw [hSum1, ← Finset.mul_sum]
    ring
  calc
    -(∑ x : X, ∑ y : Y, μ.w x * (K x).w y * Real.log (μ.w x * (K x).w y))
        = ∑ x : X, -(∑ y : Y, μ.w x * (K x).w y * Real.log (μ.w x * (K x).w y)) := by
          rw [Finset.sum_neg_distrib]
    _ = ∑ x : X, (-(μ.w x * Real.log (μ.w x)) +
          μ.w x * (-(∑ y : Y, (K x).w y * Real.log ((K x).w y)))) :=
          Finset.sum_congr rfl fun x _ => hRow x
    _ = -(∑ x : X, μ.w x * Real.log (μ.w x)) +
          ∑ x : X, μ.w x * (-(∑ y : Y, (K x).w y * Real.log ((K x).w y))) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- Single-use binary symmetric channel mutual information bound:
`I(X; Y) ≤ Real.log 2 - Real.binEntropy p` for any input law `μ : FinDist Bool` and `0 ≤ p ≤ 1 / 2`. -/
theorem bscCapacityLe {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (μ : FinDist Bool) :
    mutualInfo (jointOfKernel μ (bscKernel p hp0 hp1)) ≤ Real.log 2 - Real.binEntropy p := by
  rw [mutualInfoEqEntropySub, margFstJointOfKernel, margSndJointOfKernel,
    shannonEntropyJointOfKernel]
  have hCond :
      (∑ x : Bool, μ.w x * shannonEntropy (bscKernel p hp0 hp1 x)) = Real.binEntropy p := by
    simp_rw [shannonEntropyBscRow hp0 hp1]
    rw [← Finset.sum_mul, μ.sumEqOne, one_mul]
  rw [hCond]
  have hCard : shannonEntropy (pushKernel (bscKernel p hp0 hp1) μ) ≤ Real.log 2 := by
    simpa [Fintype.card_bool] using shannonEntropyLeLogCard (pushKernel (bscKernel p hp0 hp1) μ)
  linarith

/-- Subadditivity of Shannon entropy across coordinates of a finite product `Fin m → α`. -/
private theorem shannonEntropyPiLeSum {m : ℕ} {α : Type*} [Fintype α] :
    ∀ (ν : FinDist (Fin m → α)),
      shannonEntropy ν ≤ ∑ i : Fin m, shannonEntropy (pushMap (fun x => x i) ν) := by
  induction m with
  | zero =>
    intro ν
    have hLe := shannonEntropyLeLogCard ν
    have hCard : Fintype.card (Fin 0 → α) = 1 := by simp
    rw [hCard, Nat.cast_one, Real.log_one] at hLe
    simpa using hLe
  | succ m ih =>
    intro ν
    let e : (Fin (m + 1) → α) ≃ α × (Fin m → α) :=
      { toFun := fun f => (f 0, fun j => f j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by
          ext <;> simp }
    have hEqEnt : shannonEntropy (pushMap e ν) = shannonEntropy ν :=
      shannonEntropyPushMapEqOfInjective e e.injective ν
    have hSub := entropySubadditive (pushMap e ν)
    have hFst : margFst (pushMap e ν) = pushMap (fun x => x 0) ν := by
      rw [margFstEqPushMap, ← pushMapComp]
      simp [e, Function.comp_def]
    have hSnd : margSnd (pushMap e ν) = pushMap (fun x (j : Fin m) => x j.succ) ν := by
      rw [margSndEqPushMap, ← pushMapComp]
      simp [e, Function.comp_def]
    have hTail := ih (margSnd (pushMap e ν))
    have hTailEq :
        (∑ j : Fin m, shannonEntropy (pushMap (fun y => y j) (margSnd (pushMap e ν)))) =
          ∑ j : Fin m, shannonEntropy (pushMap (fun x => x j.succ) ν) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hSnd, ← pushMapComp]
      rfl
    rw [Fin.sum_univ_succ, ← hEqEnt]
    rw [hFst] at hSub
    rw [hTailEq] at hTail
    linarith

/-- Memoryless `m`-use binary symmetric channel kernel with flip rate `p ∈ [0, 1 / 2]`. -/
noncomputable def memlessBscKernel (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    FinKernel (Fin m → Bool) (Fin m → Bool) :=
  fun x =>
    { w := fun y => ∏ i : Fin m, (bscKernel p hp0 hp1 (x i)).w (y i)
      nonneg := fun y => Finset.prod_nonneg fun i _ => (bscKernel p hp0 hp1 (x i)).nonneg (y i)
      sumEqOne := by
        rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => (bscKernel p hp0 hp1 (x i)).w b)]
        refine Finset.prod_eq_one fun i _ => (bscKernel p hp0 hp1 (x i)).sumEqOne }

/-- Single-coordinate marginal of `memlessBscKernel m p`. -/
private theorem pushMapCoordMemlessBsc (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (x : Fin m → Bool) (i : Fin m) :
    pushMap (fun y : Fin m → Bool => y i) (memlessBscKernel m p hp0 hp1 x) =
      bscKernel p hp0 hp1 (x i) := by
  refine FinDist.ext fun b => ?_
  dsimp only [pushMap, memlessBscKernel]
  let f : Fin m → Bool → ℝ :=
    fun j c => if j = i then (if c = b then (bscKernel p hp0 hp1 (x j)).w c else 0)
               else (bscKernel p hp0 hp1 (x j)).w c
  have hProdSum :
      ∏ j : Fin m, ∑ c : Bool, f j c = ∑ y : Fin m → Bool, ∏ j : Fin m, f j (y j) :=
    Fintype.prod_sum f
  have hLhs : ∏ j : Fin m, ∑ c : Bool, f j c = (bscKernel p hp0 hp1 (x i)).w b := by
    rw [Finset.prod_eq_single i]
    · simp [f]
    · intro j _ hne
      simp only [f, hne, ↓reduceIte]
      exact (bscKernel p hp0 hp1 (x j)).sumEqOne
    · intro hMem
      exact absurd (Finset.mem_univ i) hMem
  have hRhs :
      (∑ y : Fin m → Bool, ∏ j : Fin m, f j (y j)) =
        ∑ y : Fin m → Bool,
          if y i = b then ∏ j : Fin m, (bscKernel p hp0 hp1 (x j)).w (y j) else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y i = b
    · rw [if_pos hy]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [f]
      split_ifs with hji hcb
      · rfl
      · subst hji; exact absurd hy hcb
      · rfl
    · rw [if_neg hy]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [f, hy]
  refine (Finset.sum_congr rfl fun y _ => ?_).trans (hRhs.symm.trans (hProdSum.symm.trans hLhs))
  by_cases hy : y i = b <;> simp [hy]

/-- Exact output row entropy of `memlessBscKernel m p` equals `m * Real.binEntropy p`. -/
private theorem shannonEntropyMemlessBscRow (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (x : Fin m → Bool) :
    shannonEntropy (memlessBscKernel m p hp0 hp1 x) = (m : ℝ) * Real.binEntropy p := by
  have hMarg := pushMapCoordMemlessBsc m hp0 hp1 x
  have hLogSplit : ∀ y : Fin m → Bool,
      (memlessBscKernel m p hp0 hp1 x).w y * Real.log ((memlessBscKernel m p hp0 hp1 x).w y) =
        ∑ i : Fin m,
          (memlessBscKernel m p hp0 hp1 x).w y * Real.log ((bscKernel p hp0 hp1 (x i)).w (y i)) := by
    intro y
    by_cases hw : (memlessBscKernel m p hp0 hp1 x).w y = 0
    · simp [hw]
    have hFacNe : ∀ i : Fin m, (bscKernel p hp0 hp1 (x i)).w (y i) ≠ 0 := by
      intro i hi
      apply hw
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    change (memlessBscKernel m p hp0 hp1 x).w y *
        Real.log (∏ i : Fin m, (bscKernel p hp0 hp1 (x i)).w (y i)) = _
    rw [Real.log_prod (fun i _ => hFacNe i), Finset.mul_sum]
  unfold shannonEntropy
  rw [Finset.sum_congr rfl fun y _ => hLogSplit y, Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  have hTerm : ∀ i : Fin m,
      -(∑ y : Fin m → Bool,
          (memlessBscKernel m p hp0 hp1 x).w y * Real.log ((bscKernel p hp0 hp1 (x i)).w (y i))) =
        Real.binEntropy p := by
    intro i
    rw [← sumPushMapMul (fun y : Fin m → Bool => y i) (memlessBscKernel m p hp0 hp1 x)
      (fun b => Real.log ((bscKernel p hp0 hp1 (x i)).w b)), hMarg i]
    exact shannonEntropyBscRow hp0 hp1 (x i)
  rw [Finset.sum_congr rfl fun i _ => hTerm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Exact single-bit equivalence: `L` serial hops of `bscKernel ε` coincide with a single
`bscKernel` of effective flip probability `p_L = (1 - (1 - 2 * ε) ^ L) / 2`. -/
private theorem iterBscEqSingleBsc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ∀ L : ℕ,
      let pL : ℝ := (1 - (1 - 2 * ε) ^ L) / 2
      ∃ (hp0 : 0 ≤ pL) (hp1 : pL ≤ 1 / 2),
        ∀ b : Bool, iterKernel (bscKernel ε hε0 hε1) L (diracDist b) = bscKernel pL hp0 hp1 b
  | 0 => by
    refine ⟨by norm_num, by norm_num, fun b => ?_⟩
    refine FinDist.ext fun out => ?_
    cases b <;> cases out <;> simp [iterKernel, diracDist, bscKernel]
  | L + 1 => by
    obtain ⟨hp0, hp1, ih⟩ := iterBscEqSingleBsc hε0 hε1 L
    have hθ0 : 0 ≤ 1 - 2 * ε := by linarith
    have hθ1 : 1 - 2 * ε ≤ 1 := by linarith
    have hPow0 : 0 ≤ (1 - 2 * ε) ^ (L + 1) := pow_nonneg hθ0 (L + 1)
    have hPow1 : (1 - 2 * ε) ^ (L + 1) ≤ 1 := pow_le_one₀ hθ0 hθ1
    refine ⟨by linarith, by linarith, fun b => ?_⟩
    refine FinDist.ext fun out => ?_
    dsimp only [iterKernel]
    rw [ih b]
    have hTrue :
        (pushKernel (bscKernel ε hε0 hε1) (bscKernel ((1 - (1 - 2 * ε) ^ L) / 2) hp0 hp1 b)).w true =
          (bscKernel ((1 - (1 - 2 * ε) ^ (L + 1)) / 2) (by linarith) (by linarith) b).w true := by
      rw [pushKernelBscTrue]
      cases b <;> simp only [bscKernel, ↓reduceIte, Bool.true_eq_false] <;> rw [pow_succ] <;> ring
    cases out with
    | true => exact hTrue
    | false =>
      have h1 := (pushKernel (bscKernel ε hε0 hε1)
        (bscKernel ((1 - (1 - 2 * ε) ^ L) / 2) hp0 hp1 b)).sumEqOne
      have h2 := (bscKernel ((1 - (1 - 2 * ε) ^ (L + 1)) / 2)
        (by linarith) (by linarith) b).sumEqOne
      rw [Fintype.sum_bool] at h1 h2
      linarith

/-- **Serial BSC conflict wall (wires `serialChainTvDecay`, `bscCapacityLe`, and `fanoInequality`).**
For `K ≥ 2` uniform pairwise-conflicting scenarios encoded into `m` bits and transmitted across
an `L`-hop serial BSC with per-hop flip rate `ε ∈ [0, 1 / 2]`:
1. the `L`-hop effective flip probability is `p_L = (1 - tvDist_L) / 2 = (1 - (1 - 2 * ε) ^ L) / 2`,
   where `tvDist_L` is given exactly by `serialChainTvDecay`;
2. for ANY action decoder `actDec : (Fin m → Bool) → A`, there exists a scenario decoder `dec`
   with `decodeErrorProb P dec ≤ actErr` satisfying the Fano capacity lower bound
   `Real.log K - m * (Real.log 2 - Real.binEntropy p_L) ≤ Real.binEntropy e + e * Real.log (K - 1)`
   and the explicit action-error floor
   `Real.log K - m * (Real.log 2 - Real.binEntropy p_L) ≤ Real.log 2 + actErr * Real.log (K - 1)`. -/
theorem serialBscConflictWall {K m L : ℕ} {A : Type*} [Fintype A]
    (hK : 2 ≤ K)
    (OK : Fin K → A → Prop)
    (hConf : ∀ i j : Fin K, i ≠ j → ∀ a : A, ¬ (OK i a ∧ OK j a))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (enc : Fin K → (Fin m → Bool)) (actDec : (Fin m → Bool) → A) :
    let tvL : ℝ :=
      tvDist (iterKernel (bscKernel ε hε0 hε1) L (diracDist true))
        (iterKernel (bscKernel ε hε0 hε1) L (diracDist false))
    let pL : ℝ := (1 - tvL) / 2
    ∃ (hp0 : 0 ≤ pL) (hp1 : pL ≤ 1 / 2) (dec : (Fin m → Bool) → Fin K),
      let P : FinDist (Fin K × (Fin m → Bool)) :=
        jointOfKernel (@uniformDist (Fin K) _ ⟨⟨0, by omega⟩⟩)
          (fun i => memlessBscKernel m pL hp0 hp1 (enc i))
      let e : ℝ := decodeErrorProb P dec
      let actErr : ℝ :=
        ∑ p : Fin K × (Fin m → Bool), if OK p.1 (actDec p.2) then 0 else P.w p
      tvL = (1 - 2 * ε) ^ L ∧
      (∀ b : Bool, iterKernel (bscKernel ε hε0 hε1) L (diracDist b) = bscKernel pL hp0 hp1 b) ∧
      e ≤ actErr ∧
      Real.log (K : ℝ) - (m : ℝ) * (Real.log 2 - Real.binEntropy pL) ≤
        Real.binEntropy e + e * Real.log ((K : ℝ) - 1) ∧
      Real.log (K : ℝ) - (m : ℝ) * (Real.log 2 - Real.binEntropy pL) ≤
        Real.log 2 + actErr * Real.log ((K : ℝ) - 1) := by
  haveI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hTvOne : tvDist (diracDist true) (diracDist false) = 1 := by
    rw [tvDistBoolEqAbs]
    simp [diracDist]
  have hTvL :
      tvDist (iterKernel (bscKernel ε hε0 hε1) L (diracDist true))
        (iterKernel (bscKernel ε hε0 hε1) L (diracDist false)) = (1 - 2 * ε) ^ L := by
    rw [serialChainTvDecay hε0 hε1 L (diracDist true) (diracDist false), hTvOne, mul_one]
  intro tvL pL
  have hpEq : pL = (1 - (1 - 2 * ε) ^ L) / 2 := by
    dsimp only [pL, tvL]
    rw [hTvL]
  obtain ⟨hp0', hp1', hIterEq⟩ := iterBscEqSingleBsc hε0 hε1 L
  have hp0 : 0 ≤ pL := hpEq ▸ hp0'
  have hp1 : pL ≤ 1 / 2 := hpEq ▸ hp1'
  let P : FinDist (Fin K × (Fin m → Bool)) :=
    jointOfKernel (uniformDist (Fin K)) (fun i => memlessBscKernel m pL hp0 hp1 (enc i))
  let idxOf : A → Fin K := fun a =>
    if h : ∃ i : Fin K, OK i a then Classical.choose h else ⟨0, by omega⟩
  let dec : (Fin m → Bool) → Fin K := fun y => idxOf (actDec y)
  have hErrLe :
      decodeErrorProb P dec ≤
        ∑ p : Fin K × (Fin m → Bool), if OK p.1 (actDec p.2) then 0 else P.w p := by
    unfold decodeErrorProb
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hOk : OK p.1 (actDec p.2)
    · have hEx : ∃ i : Fin K, OK i (actDec p.2) := ⟨p.1, hOk⟩
      have hSpec : OK (Classical.choose hEx) (actDec p.2) := Classical.choose_spec hEx
      have hEqIdx : idxOf (actDec p.2) = p.1 := by
        dsimp only [idxOf]
        rw [dif_pos hEx]
        by_contra hne
        exact hConf (Classical.choose hEx) p.1 hne (actDec p.2) ⟨hSpec, hOk⟩
      simp [dec, hOk, hEqIdx]
    · simp only [hOk, ↓reduceIte]
      split_ifs <;> [exact le_rfl; exact P.nonneg p]
  have hFano := fanoInequality (X := Fin K) (by simpa using hK) P dec
  have hMargSndLe :
      shannonEntropy (margSnd P) ≤ (m : ℝ) * Real.log 2 := by
    have hSub := shannonEntropyPiLeSum (margSnd P)
    have hCoord : ∀ j : Fin m,
        shannonEntropy (pushMap (fun y : Fin m → Bool => y j) (margSnd P)) ≤ Real.log 2 := by
      intro j
      let μj : FinDist Bool :=
        pushMap (fun x : Fin m → Bool => x j) (pushMap enc (uniformDist (Fin K)))
      have hMargCoord :
          pushMap (fun y : Fin m → Bool => y j) (margSnd P) =
            pushKernel (bscKernel pL hp0 hp1) μj := by
        refine FinDist.ext fun b => ?_
        dsimp only [pushMap, margSnd, pushKernel, P, jointOfKernel, μj]
        have hLHS_eq :
            (∑ y : Fin m → Bool,
              if y j = b then
                ∑ i : Fin K, (uniformDist (Fin K)).w i * (memlessBscKernel m pL hp0 hp1 (enc i)).w y
              else 0) =
              ∑ i : Fin K, (uniformDist (Fin K)).w i *
                (bscKernel pL hp0 hp1 (enc i j)).w b := by
          have hPushIf : ∀ y : Fin m → Bool,
              (if y j = b then
                ∑ i : Fin K, (uniformDist (Fin K)).w i *
                  (memlessBscKernel m pL hp0 hp1 (enc i)).w y
               else 0) =
              ∑ i : Fin K, if y j = b then
                (uniformDist (Fin K)).w i * (memlessBscKernel m pL hp0 hp1 (enc i)).w y
              else 0 := fun y => by split_ifs <;> simp
          calc
            _ = ∑ y : Fin m → Bool, ∑ i : Fin K, if y j = b then
                  (uniformDist (Fin K)).w i * (memlessBscKernel m pL hp0 hp1 (enc i)).w y
                else 0 := Finset.sum_congr rfl fun y _ => hPushIf y
            _ = ∑ i : Fin K, ∑ y : Fin m → Bool, if y j = b then
                  (uniformDist (Fin K)).w i * (memlessBscKernel m pL hp0 hp1 (enc i)).w y
                else 0 := Finset.sum_comm
            _ = ∑ i : Fin K, (uniformDist (Fin K)).w i *
                  (pushMap (fun y : Fin m → Bool => y j)
                    (memlessBscKernel m pL hp0 hp1 (enc i))).w b := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp only [pushMap]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                split_ifs <;> ring
            _ = ∑ i : Fin K, (uniformDist (Fin K)).w i *
                  (bscKernel pL hp0 hp1 (enc i j)).w b := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [pushMapCoordMemlessBsc m hp0 hp1 (enc i) j]
        have hRHS_eq :
            (∑ a : Bool,
              (∑ x : Fin m → Bool,
                if x j = a then ∑ i : Fin K, if enc i = x then (uniformDist (Fin K)).w i else 0
                else 0) * (bscKernel pL hp0 hp1 a).w b) =
              ∑ i : Fin K, (uniformDist (Fin K)).w i *
                (bscKernel pL hp0 hp1 (enc i j)).w b := by
          have hInner : ∀ a : Bool,
              (∑ x : Fin m → Bool,
                (if x j = a then ∑ i : Fin K, if enc i = x then (uniformDist (Fin K)).w i else 0
                 else 0) * (bscKernel pL hp0 hp1 a).w b) =
                ∑ i : Fin K, if enc i j = a then
                  (uniformDist (Fin K)).w i * (bscKernel pL hp0 hp1 a).w b else 0 := by
            intro a
            have hDist : ∀ x : Fin m → Bool,
                (if x j = a then ∑ i : Fin K, if enc i = x then (uniformDist (Fin K)).w i else 0
                 else 0) * (bscKernel pL hp0 hp1 a).w b =
                ∑ i : Fin K, if x j = a ∧ enc i = x then
                  (uniformDist (Fin K)).w i * (bscKernel pL hp0 hp1 a).w b else 0 := by
              intro x
              by_cases hx : x j = a
              · simp only [hx, true_and, ↓reduceIte, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
              · simp [hx]
            calc
              _ = ∑ x : Fin m → Bool, ∑ i : Fin K, if x j = a ∧ enc i = x then
                    (uniformDist (Fin K)).w i * (bscKernel pL hp0 hp1 a).w b else 0 :=
                  Finset.sum_congr rfl fun x _ => hDist x
              _ = ∑ i : Fin K, ∑ x : Fin m → Bool, if x j = a ∧ enc i = x then
                    (uniformDist (Fin K)).w i * (bscKernel pL hp0 hp1 a).w b else 0 :=
                  Finset.sum_comm
              _ = ∑ i : Fin K, if enc i j = a then
                    (uniformDist (Fin K)).w i * (bscKernel pL hp0 hp1 a).w b else 0 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_eq_single (enc i)]
                  · simp
                  · intro x _ hne
                    have hNot : ¬ (x j = a ∧ enc i = x) := fun h => hne h.2.symm
                    simp [hNot]
                  · intro hMem; exact absurd (Finset.mem_univ _) hMem
          simp_rw [Finset.sum_mul]
          calc
            _ = ∑ a : Bool, ∑ i : Fin K, if enc i j = a then
                  (uniformDist (Fin K)).w i * (bscKernel pL hp0 hp1 a).w b else 0 :=
                Finset.sum_congr rfl fun a _ => hInner a
            _ = ∑ i : Fin K, ∑ a : Bool, if enc i j = a then
                  (uniformDist (Fin K)).w i * (bscKernel pL hp0 hp1 a).w b else 0 :=
                Finset.sum_comm
            _ = ∑ i : Fin K, (uniformDist (Fin K)).w i *
                  (bscKernel pL hp0 hp1 (enc i j)).w b := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single (enc i j)]
                · simp
                · intro a _ hne; simp [hne.symm]
                · intro hMem; exact absurd (Finset.mem_univ _) hMem
        refine (Finset.sum_congr rfl fun y _ => ?_).trans (hLHS_eq.trans (hRHS_eq.symm.trans ?_))
        · by_cases hy : y j = b <;> simp [hy]
        · refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x j = a
          · simp only [hx, ↓reduceIte]
            exact Finset.sum_congr rfl fun i _ => by by_cases hi : enc i = x <;> simp [hi]
          · simp [hx]
      -- Wire `bscCapacityLe` directly on each coordinate marginal
      have hCap := bscCapacityLe hp0 hp1 μj
      rw [mutualInfoEqEntropySub, margFstJointOfKernel, margSndJointOfKernel,
        shannonEntropyJointOfKernel] at hCap
      have hRow :
          (∑ a : Bool, μj.w a * shannonEntropy (bscKernel pL hp0 hp1 a)) = Real.binEntropy pL := by
        simp_rw [shannonEntropyBscRow hp0 hp1]
        rw [← Finset.sum_mul, μj.sumEqOne, one_mul]
      rw [hRow] at hCap
      have hBinNonneg : 0 ≤ Real.binEntropy pL := Real.binEntropy_nonneg hp0 (by linarith)
      rw [hMargCoord]
      linarith
    calc
      shannonEntropy (margSnd P)
          ≤ ∑ j : Fin m, shannonEntropy (pushMap (fun y : Fin m → Bool => y j) (margSnd P)) := hSub
      _ ≤ ∑ _j : Fin m, Real.log 2 := Finset.sum_le_sum fun j _ => hCoord j
      _ = (m : ℝ) * Real.log 2 := by simp
  have hCondEq :
      condEntropy P =
        Real.log (K : ℝ) + (m : ℝ) * Real.binEntropy pL - shannonEntropy (margSnd P) := by
    unfold condEntropy
    have hJoint := shannonEntropyJointOfKernel (uniformDist (Fin K))
      (fun i => memlessBscKernel m pL hp0 hp1 (enc i))
    have hRows :
        (∑ i : Fin K, (uniformDist (Fin K)).w i *
          shannonEntropy (memlessBscKernel m pL hp0 hp1 (enc i))) =
          (m : ℝ) * Real.binEntropy pL := by
      simp_rw [shannonEntropyMemlessBscRow m hp0 hp1]
      rw [← Finset.sum_mul, (uniformDist (Fin K)).sumEqOne, one_mul]
    rw [hJoint, hRows, shannonEntropyUniformDist]
    simp [Fintype.card_fin]
  have hLowerCond :
      Real.log (K : ℝ) - (m : ℝ) * (Real.log 2 - Real.binEntropy pL) ≤ condEntropy P := by
    rw [hCondEq]
    linarith
  have hMainFano :
      Real.log (K : ℝ) - (m : ℝ) * (Real.log 2 - Real.binEntropy pL) ≤
        Real.binEntropy (decodeErrorProb P dec) +
          decodeErrorProb P dec * Real.log ((K : ℝ) - 1) := by
    simpa [Fintype.card_fin] using hLowerCond.trans hFano
  have hLogKm1Nonneg : 0 ≤ Real.log ((K : ℝ) - 1) := by
    apply Real.log_nonneg
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hBinLeLog2 : Real.binEntropy (decodeErrorProb P dec) ≤ Real.log 2 :=
    Real.binEntropy_le_log_two
  have hActBound :
      Real.log (K : ℝ) - (m : ℝ) * (Real.log 2 - Real.binEntropy pL) ≤
        Real.log 2 +
          (∑ p : Fin K × (Fin m → Bool), if OK p.1 (actDec p.2) then 0 else P.w p) *
            Real.log ((K : ℝ) - 1) := by
    have hMulLe := mul_le_mul_of_nonneg_right hErrLe hLogKm1Nonneg
    linarith
  refine ⟨hp0, hp1, dec, hTvL, ?_, hErrLe, hMainFano, hActBound⟩
  intro b
  have h := hIterEq b
  convert h using 1
  congr 1

/-- **Evaluative non-entailment for the noisy data-rate wall.** The asymptotic disturbed
data-rate overflow predicate on `(α, W, M)` does not depend on the declared viability bound `B`,
so by `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` it cannot entail any choice of `B`. -/
theorem noisyRateWallParamIndep :
    ParamIndep (fun (p : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℕ)) (_ : ℝ) =>
      ∀ C : ℝ, ∃ T : ℕ, 1 ≤ T ∧
        C * (∏ i : Fin T, (p.2.2 i.val : ℝ)) <
          (∏ i : Fin T, p.1 i.val) +
            ∑ s : Fin (T - 1),
              ((∏ i : Fin T, p.1 i.val) / (∏ i : Fin (s.val + 1), p.1 i.val)) * p.2.1 s.val) ∧
    ¬ (∀ (p : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℕ)) (B : ℝ),
      (∀ C : ℝ, ∃ T : ℕ, 1 ≤ T ∧
        C * (∏ i : Fin T, (p.2.2 i.val : ℝ)) <
          (∏ i : Fin T, p.1 i.val) +
            ∑ s : Fin (T - 1),
              ((∏ i : Fin T, p.1 i.val) / (∏ i : Fin (s.val + 1), p.1 i.val)) * p.2.1 s.val) →
      B ≤ 1) := by
  let R : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℕ) → Prop :=
    fun p => ∀ C : ℝ, ∃ T : ℕ, 1 ≤ T ∧
      C * (∏ i : Fin T, (p.2.2 i.val : ℝ)) <
        (∏ i : Fin T, p.1 i.val) +
          ∑ s : Fin (T - 1),
            ((∏ i : Fin T, p.1 i.val) / (∏ i : Fin (s.val + 1), p.1 i.val)) * p.2.1 s.val
  have hInd : ParamIndep (fun p (_ : ℝ) => R p) := paramIndepOfDynamics R
  have hWitness : R (fun _ => (2 : ℝ), fun _ => (1 : ℝ), fun _ => 1) := by
    intro C
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
    refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
    have hSumNonneg :
        0 ≤ ∑ s : Fin (n + 1 - 1),
          ((∏ _i : Fin (n + 1), (2 : ℝ)) / (∏ _i : Fin (s.val + 1), (2 : ℝ))) * (1 : ℝ) :=
      Finset.sum_nonneg fun s _ => by positivity
    have hLhs : C * (∏ _i : Fin (n + 1), ((1 : ℕ) : ℝ)) = C := by simp
    have hPow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ n)
    have hRhs : (∏ _i : Fin (n + 1), (2 : ℝ)) = (2 : ℝ) ^ (n + 1) := by simp
    dsimp only
    rw [hLhs, hRhs]
    rw [hRhs] at hSumNonneg
    linarith
  exact ⟨hInd, hInd.cannotEntail (d := (fun _ => (2 : ℝ), fun _ => (1 : ℝ), fun _ => 1))
    (v := (1 : ℝ)) (v₀ := (10 : ℝ)) hWitness (by norm_num)⟩

end Dao.Analysis.Dynamics.NoisyDataRateBridge
