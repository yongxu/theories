import ProbabilityCore.RelativeEntropyDPI
import ProbabilityCore.DonskerVaradhan
import ProbabilityCore.ClassicalRecovery
import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.VilleSupermartingale
import ScopeOrderFormation.EndogenousOrder
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Stochastic Order-Formation Phase Boundary (`Item12ScopePhaseBoundary.StochasticOrderThreshold`)

Row `IT12` (Item 12 Endogenous Scope Phase Boundary, Pillar 2), `L2` Mathlib Std-3 module
(standard Lean foundations `propext`, `Classical.choice`, `Quot.sound` only; all declarations
public and constructive without unproved escapes or retired `M5` compat-alias shell imports).

Formalizes the stochastic signal-to-headroom phase law separating unavoidable sub-threshold
confusion from super-threshold endogenous self-concern emergence:

1. **KL-DPI & Pinsker Order-Formation Error Lower Bound
   (`kl_dpi_order_formation_error_lower_bound`, `adaptive_seq_order_formation_error_lower_bound`):**
   Joins `ProbabilityCore.RelativeEntropyDPI.divergence_push_le` and
   `ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq` (and, for adaptive sequential tests,
   `ConstructiveSynthesis.WaldChernoff.wald_chernoff_product_bound`) to prove that for ANY
   coarse/adaptive decision rule over headroom budget `T` with step separation `Δ` satisfying
   `KL ≤ T * Δ < 2`, total identification error `falseExoCollapse + falseEndoLock` satisfies the
   strict positive lower bound `0 < 1 - Real.sqrt ((T : ℝ) * Δ / 2) ≤ totalIdError`.
2. **Explicit LLR Updater & Super-Threshold Self-Concern Emergence
   (`stochastic_sprt_self_concern_emergence`):**
   Constructs an explicit stateful log-likelihood ratio updater (`SprtUpdaterState`,
   `stepSprtUpdater`, `runSprtUpdater`, `activeOrderPolicy`) that switches a formation's active
   `ChoicePolicy` from an arbitrary myopic baseline to `horizonViabilityPolicy F H` (satisfying
   `Becoming.Weighting.IncreasingInOwn` via `ScopeOrderFormation.EndogenousOrder`) once the LLR
   crosses `Real.log (2 / δ)`. Under any composite null `(K₀ h).w true ≤ p₀` (`Ville` e-process)
   and any composite depletion alternative `p₁ ≤ (K₁ h).w true`, when `(T : ℝ) * Δ ≥ 3 * Real.log (1 / δ)`
   with `Δ = bhattSep p₀ p₁ > 0` and `0 < δ ≤ 1 / 2`, BOTH false-switch and missed-switch failure
   probabilities are bounded by `δ / 2` (total error `≤ δ`) within reserve headroom `T` before floor
   breach (`reserve_headroom_survives_before_breach`).
3. **Sub-Threshold Noise Wall Witness (`subthreshold_noise_wall_witness`):**
   Concrete two-step finite witness (`p₀ = 1/2`, `p₁ = 5/8`, `T = 2`, `Δ = 1/4`, `T * Δ = 1/2 < 2`)
   proving `1 / 2 ≤ totalIdError` for EVERY decision rule and evaluating the explicit conjunctive rule
   (`falseExoCollapse = 39 / 64`, `falseEndoLock = 1 / 4`, `totalIdError = 55 / 64`).
4. **Non-Entailment Boundaries (`验 ⊭` & `独 ⊭`, `stochastic_threshold_boundary_separations`):**
   - `stochastic_prefix_noncertification` (`验 ⊭`): via `Becoming.FinitePrefixFirewall`, finite
     prefixes up to any horizon `T` never certify eternal regime persistence.
   - `stochastic_dynamics_evaluative_independence` (`独 ⊭`): via
     `Becoming.EvaluativeIndependence.Independent`, super-threshold stochastic dynamics on
     `clearingReserveFormation` (`p₀ = 1/5`, `p₁ = 4/5`, `δ = 1/4`, `T = 24`) stays independent of
     evaluative stances toward uncoupled one-way dependents.

## Limitations & Failure Walls
1. **Rule 2 Empirical Correspondence Boundary:** All theorems apply to finite-support probability
   laws, finite-horizon transition kernels `K : List Bool → ObservationalFidelity.FinDist Bool`, and
   discrete `ReserveFormation` trajectories; whether a real agent or physical environment satisfies
   stationarity, conditional Bernoulli separation, or headroom assumptions is an empirical question
   outside the proof (`experiments/item12-scope-phase-boundary-lab/`).
2. **Sub-Threshold Confusion Wall (`WALL_IT12_2`):** Whenever `T * Δ < 2`, no decision rule (coarse or
   adaptive) can eliminate confusion between endogenous depletion and exogenous noise
   (`kl_dpi_order_formation_error_lower_bound`, `subthreshold_noise_wall_witness`).
3. **Finite-Prefix Non-Certification (`验 ⊭`):** Even above threshold, Ville/SPRT bounds certify
   only bounded-horizon error `≤ δ`; finite prefix logs never certify eternal coupling or safety
   (`stochastic_prefix_noncertification`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
4. **Normative / One-Way Non-Entailment (`独 ⊭`):** Super-threshold endogenous emergence of
   `Weighting.IncreasingInOwn` never entails evaluative commitments toward uncoupled one-way
   dependents (`stochastic_dynamics_evaluative_independence`).
-/

namespace Item12ScopePhaseBoundary.StochasticOrderThreshold

open scoped BigOperators
open Classical

/-! ## Section 1: KL-DPI & Pinsker Error Lower Bounds Below Threshold -/

/-- False exogenous-collapse diagnosis rate: probability under endogenous law `q` that `rule`
returns `false` (remaining myopic / diagnosing exogenous noise). -/
noncomputable def falseExoCollapse {U : Type*} (S : Finset U) (rule : U → Bool)
    (q : U → ℝ) : ℝ :=
  ProbabilityCore.RelativeEntropyDPI.push S rule q false

/-- False endogenous-lock rate: probability under exogenous prior `π` that `rule` returns `true`
(false switch to endogenous regime). -/
noncomputable def falseEndoLock {U : Type*} (S : Finset U) (rule : U → Bool)
    (π : U → ℝ) : ℝ :=
  ProbabilityCore.RelativeEntropyDPI.push S rule π true

/-- Total identification error `falseExoCollapse + falseEndoLock` for binary decision rule `rule`. -/
noncomputable def totalIdError {U : Type*} (S : Finset U) (rule : U → Bool)
    (q π : U → ℝ) : ℝ :=
  falseExoCollapse S rule q + falseEndoLock S rule π

/-- Push-forward of a normalized weight function onto `Bool` sums to `1` across `{true, false}`. -/
theorem push_bool_true_add_false {U : Type*} (S : Finset U) (rule : U → Bool) (a : U → ℝ)
    (ha : ∑ u ∈ S, a u = 1) :
    ProbabilityCore.RelativeEntropyDPI.push S rule a true +
      ProbabilityCore.RelativeEntropyDPI.push S rule a false = 1 := by
  have hsum := ProbabilityCore.RelativeEntropyDPI.sum_push S (Finset.univ : Finset Bool)
    rule (fun _ _ => Finset.mem_univ _) a
  change (∑ w : Bool, ProbabilityCore.RelativeEntropyDPI.push S rule a w) = ∑ u ∈ S, a u at hsum
  rw [Fintype.sum_bool] at hsum
  exact hsum.trans ha

/-- **Universal KL-DPI + Pinsker Error Floor (`kl_dpi_pinsker_error_floor`):**
For any finite support `S`, full-support prior `π`, simplex distribution `q`, and binary decision
rule `rule : U → Bool`, `2 * (p₁ - p₀) ^ 2 ≤ klDiv S q π` where `p₁ = push S rule q true` and
`p₀ = push S rule π true`. -/
theorem kl_dpi_pinsker_error_floor {U : Type*} (S : Finset U) (rule : U → Bool) (π q : U → ℝ)
    (hπ : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior S π)
    (hq : ProbabilityCore.DonskerVaradhan.IsSimplexDist S q) :
    2 * (ProbabilityCore.RelativeEntropyDPI.push S rule q true -
        ProbabilityCore.RelativeEntropyDPI.push S rule π true) ^ 2 ≤
      ProbabilityCore.klDiv S q π := by
  set p₁ : ℝ := ProbabilityCore.RelativeEntropyDPI.push S rule q true
  set p₀ : ℝ := ProbabilityCore.RelativeEntropyDPI.push S rule π true
  have hmaps : ∀ u ∈ S, rule u ∈ (Finset.univ : Finset Bool) := fun _ _ => Finset.mem_univ _
  have hDPI := ProbabilityCore.RelativeEntropyDPI.divergence_push_le
    S (Finset.univ : Finset Bool) rule hmaps π q hπ hq
  have hqSim := ProbabilityCore.RelativeEntropyDPI.push_isSimplexDist hmaps hq
  have hπSim := ProbabilityCore.RelativeEntropyDPI.push_isSimplexDist hmaps
    (ProbabilityCore.DonskerVaradhan.isSimplexDist_of_isFullSupportPrior hπ)
  have hp₁0 : 0 ≤ p₁ := hqSim.1 true (Finset.mem_univ true)
  have hp₁F0 : 0 ≤ ProbabilityCore.RelativeEntropyDPI.push S rule q false :=
    hqSim.1 false (Finset.mem_univ false)
  have hsumQ : p₁ + ProbabilityCore.RelativeEntropyDPI.push S rule q false = 1 :=
    push_bool_true_add_false S rule q hq.2
  have hp₁1 : p₁ ≤ 1 := by linarith
  have hFalseQ : ProbabilityCore.RelativeEntropyDPI.push S rule q false = 1 - p₁ := by linarith
  have hp₀0 : 0 ≤ p₀ := hπSim.1 true (Finset.mem_univ true)
  have hp₀F0 : 0 ≤ ProbabilityCore.RelativeEntropyDPI.push S rule π false :=
    hπSim.1 false (Finset.mem_univ false)
  have hsumPi : p₀ + ProbabilityCore.RelativeEntropyDPI.push S rule π false = 1 :=
    push_bool_true_add_false S rule π hπ.2
  have hp₀1 : p₀ ≤ 1 := by linarith
  have hFalsePi : ProbabilityCore.RelativeEntropyDPI.push S rule π false = 1 - p₀ := by linarith
  have hac0 : 0 < p₁ → 0 < p₀ := by
    intro hp₁pos
    by_contra hp₀le
    have hp₀zero : p₀ = 0 := le_antisymm (not_lt.mp hp₀le) hp₀0
    change (∑ u ∈ S.filter (fun u => rule u = true), π u) = 0 at hp₀zero
    have hπzero : ∀ u ∈ S.filter (fun u => rule u = true), π u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun u hu => (hπ.1 u (Finset.mem_filter.mp hu).1).le)).mp hp₀zero
    have hp₁zero : p₁ = 0 := Finset.sum_eq_zero fun u hu => by
      exfalso
      exact (hπ.1 u (Finset.mem_filter.mp hu).1).ne' (hπzero u hu)
    linarith
  have hac1 : 0 < 1 - p₁ → 0 < 1 - p₀ := by
    intro h1p₁pos
    by_contra h1p₀le
    have h1p₀zero : 1 - p₀ = 0 := le_antisymm (not_lt.mp h1p₀le) (sub_nonneg.mpr hp₀1)
    have hπFzero : ProbabilityCore.RelativeEntropyDPI.push S rule π false = 0 := by linarith
    change (∑ u ∈ S.filter (fun u => rule u = false), π u) = 0 at hπFzero
    have hπzero : ∀ u ∈ S.filter (fun u => rule u = false), π u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun u hu => (hπ.1 u (Finset.mem_filter.mp hu).1).le)).mp hπFzero
    have hqFzero : ProbabilityCore.RelativeEntropyDPI.push S rule q false = 0 :=
      Finset.sum_eq_zero fun u hu => by
        exfalso
        exact (hπ.1 u (Finset.mem_filter.mp hu).1).ne' (hπzero u hu)
    linarith
  have hPinsker := ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq
    p₁ p₀ hp₁0 hp₁1 hp₀0 hp₀1 hac0 hac1
  have hKLBool : ProbabilityCore.klDiv (Finset.univ : Finset Bool)
      (ProbabilityCore.RelativeEntropyDPI.push S rule q)
      (ProbabilityCore.RelativeEntropyDPI.push S rule π) =
      p₁ * (Real.log p₁ - Real.log p₀) +
        (1 - p₁) * (Real.log (1 - p₁) - Real.log (1 - p₀)) := by
    unfold ProbabilityCore.klDiv
    change (∑ w : Bool, ProbabilityCore.RelativeEntropyDPI.push S rule q w *
        (Real.log (ProbabilityCore.RelativeEntropyDPI.push S rule q w) -
          Real.log (ProbabilityCore.RelativeEntropyDPI.push S rule π w))) = _
    rw [Fintype.sum_bool]
    rw [hFalseQ, hFalsePi]
  rw [hKLBool] at hDPI
  exact le_trans hPinsker hDPI

/-- **Deliverable 1 (`kl_dpi_order_formation_error_lower_bound`):**
Joins `ProbabilityCore.RelativeEntropyDPI.divergence_push_le` and Pinsker's inequality: for ANY
coarse decision rule `rule : U → Bool` over headroom budget `T : ℕ` with step separation `Δ`
satisfying `klDiv S q π ≤ T * Δ` and `T * Δ < 2`, total identification error
`falseExoCollapse S rule q + falseEndoLock S rule π` satisfies the strict positive lower bound
`0 < 1 - Real.sqrt ((T : ℝ) * Δ / 2) ≤ totalIdError S rule q π`. -/
theorem kl_dpi_order_formation_error_lower_bound {U : Type*}
    (S : Finset U) (rule : U → Bool) (π q : U → ℝ)
    (hπ : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior S π)
    (hq : ProbabilityCore.DonskerVaradhan.IsSimplexDist S q)
    (T : ℕ) (Δ : ℝ)
    (hKL : ProbabilityCore.klDiv S q π ≤ (T : ℝ) * Δ)
    (hSub : (T : ℝ) * Δ < 2) :
    0 < 1 - Real.sqrt ((T : ℝ) * Δ / 2) ∧
    1 - Real.sqrt ((T : ℝ) * Δ / 2) ≤ totalIdError S rule q π ∧
    0 < totalIdError S rule q π := by
  have hPinsker := kl_dpi_pinsker_error_floor S rule π q hπ hq
  have hKLnn : 0 ≤ ProbabilityCore.klDiv S q π :=
    ProbabilityCore.klDiv_nonneg S q π hq.1 hq.2
      (fun u hu => (hπ.1 u hu).le) hπ.2
      (fun u hu hz => absurd hz (hπ.1 u hu).ne')
  have hTDnn : 0 ≤ (T : ℝ) * Δ := le_trans hKLnn hKL
  have hHalfnn : 0 ≤ (T : ℝ) * Δ / 2 := div_nonneg hTDnn (by norm_num)
  have hSqLe : (ProbabilityCore.RelativeEntropyDPI.push S rule q true -
      ProbabilityCore.RelativeEntropyDPI.push S rule π true) ^ 2 ≤ (T : ℝ) * Δ / 2 := by
    linarith
  have hrnn : 0 ≤ Real.sqrt ((T : ℝ) * Δ / 2) := Real.sqrt_nonneg _
  have hrsq : Real.sqrt ((T : ℝ) * Δ / 2) ^ 2 = (T : ℝ) * Δ / 2 := Real.sq_sqrt hHalfnn
  have hDiffLe : ProbabilityCore.RelativeEntropyDPI.push S rule q true -
      ProbabilityCore.RelativeEntropyDPI.push S rule π true ≤
      Real.sqrt ((T : ℝ) * Δ / 2) := by
    rcases le_or_gt (ProbabilityCore.RelativeEntropyDPI.push S rule q true -
        ProbabilityCore.RelativeEntropyDPI.push S rule π true)
        (Real.sqrt ((T : ℝ) * Δ / 2)) with hle | hgt
    · exact hle
    · exfalso
      have hMul : 0 < ((ProbabilityCore.RelativeEntropyDPI.push S rule q true -
          ProbabilityCore.RelativeEntropyDPI.push S rule π true) -
          Real.sqrt ((T : ℝ) * Δ / 2)) *
          ((ProbabilityCore.RelativeEntropyDPI.push S rule q true -
          ProbabilityCore.RelativeEntropyDPI.push S rule π true) +
          Real.sqrt ((T : ℝ) * Δ / 2)) :=
        mul_pos (sub_pos.mpr hgt) (by linarith)
      have hAlg : (ProbabilityCore.RelativeEntropyDPI.push S rule q true -
          ProbabilityCore.RelativeEntropyDPI.push S rule π true) ^ 2 -
          Real.sqrt ((T : ℝ) * Δ / 2) ^ 2 =
          ((ProbabilityCore.RelativeEntropyDPI.push S rule q true -
          ProbabilityCore.RelativeEntropyDPI.push S rule π true) -
          Real.sqrt ((T : ℝ) * Δ / 2)) *
          ((ProbabilityCore.RelativeEntropyDPI.push S rule q true -
          ProbabilityCore.RelativeEntropyDPI.push S rule π true) +
          Real.sqrt ((T : ℝ) * Δ / 2)) := by ring
      linarith
  have hsumQ := push_bool_true_add_false S rule q hq.2
  have hErrEq : totalIdError S rule q π =
      1 - (ProbabilityCore.RelativeEntropyDPI.push S rule q true -
        ProbabilityCore.RelativeEntropyDPI.push S rule π true) := by
    unfold totalIdError falseExoCollapse falseEndoLock
    linarith
  have hErrGe : 1 - Real.sqrt ((T : ℝ) * Δ / 2) ≤ totalIdError S rule q π := by
    rw [hErrEq]
    linarith
  have hSqrtLt : Real.sqrt ((T : ℝ) * Δ / 2) < 1 := by
    rcases lt_or_ge (Real.sqrt ((T : ℝ) * Δ / 2)) 1 with hlt | hge
    · exact hlt
    · exfalso
      have hProd : 0 ≤ (Real.sqrt ((T : ℝ) * Δ / 2) - 1) *
          (Real.sqrt ((T : ℝ) * Δ / 2) + 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hAlg : Real.sqrt ((T : ℝ) * Δ / 2) ^ 2 - 1 =
          (Real.sqrt ((T : ℝ) * Δ / 2) - 1) * (Real.sqrt ((T : ℝ) * Δ / 2) + 1) := by ring
      linarith
  have hPos : 0 < 1 - Real.sqrt ((T : ℝ) * Δ / 2) := by linarith
  exact ⟨hPos, hErrGe, lt_of_lt_of_le hPos hErrGe⟩

/-- Expected stopping time within finite horizon `n` never exceeds `n`. -/
theorem expectedStop_le_horizon {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs)
    (test : ConstructiveSynthesis.WaldChernoff.SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs),
      ConstructiveSynthesis.WaldChernoff.expectedStop P test h n ≤ (n : ℝ)
  | 0, _ => by
    rw [ConstructiveSynthesis.WaldChernoff.expectedStop_zero]
    norm_num
  | n + 1, h => by
    rw [ConstructiveSynthesis.WaldChernoff.expectedStop_succ]
    split_ifs
    · positivity
    · have hsum : ∑ o : Obs, (P (test.act h)).w o *
          ConstructiveSynthesis.WaldChernoff.expectedStop P test (o :: h) n ≤
          ∑ o : Obs, (P (test.act h)).w o * (n : ℝ) :=
        Finset.sum_le_sum fun o _ =>
          mul_le_mul_of_nonneg_left (expectedStop_le_horizon P test n (o :: h))
            ((P (test.act h)).nonneg o)
      rw [← Finset.sum_mul, (P (test.act h)).sum_eq_one, one_mul] at hsum
      push_cast
      linarith

/-- **Adaptive Sequential Extension (`adaptive_seq_order_formation_error_lower_bound`):**
For ANY adaptive sequential test `test : SeqTest Act Obs` over headroom budget `T : ℕ` on
channels `P₁, P₀` with `ActionAbsCont P₁ P₀`, step separation `maxActionKL P₁ P₀ ≤ Δ`, and
`(T : ℝ) * Δ < 2`, total identification error `(1 - alarmProb P₁ test [] T) + alarmProb P₀ test [] T`
satisfies `0 < 1 - Real.sqrt ((T : ℝ) * Δ / 2) ≤ totalError`. -/
theorem adaptive_seq_order_formation_error_lower_bound {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ConstructiveSynthesis.WaldChernoff.ActionAbsCont P₁ P₀)
    (test : ConstructiveSynthesis.WaldChernoff.SeqTest Act Obs)
    (T : ℕ) (Δ : ℝ)
    (hSep : ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ ≤ Δ)
    (hSub : (T : ℝ) * Δ < 2) :
    0 < 1 - Real.sqrt ((T : ℝ) * Δ / 2) ∧
    1 - Real.sqrt ((T : ℝ) * Δ / 2) ≤
      (1 - ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T) +
        ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T ∧
    0 < (1 - ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T) +
        ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T := by
  set p₁ : ℝ := ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T
  set p₀ : ℝ := ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T
  have hp₁0 : 0 ≤ p₁ := ConstructiveSynthesis.WaldChernoff.alarmProb_nonneg P₁ test [] T
  have hp₁1 : p₁ ≤ 1 := ConstructiveSynthesis.WaldChernoff.alarmProb_le_one P₁ test [] T
  have hp₀0 : 0 ≤ p₀ := ConstructiveSynthesis.WaldChernoff.alarmProb_nonneg P₀ test [] T
  have hp₀1 : p₀ ≤ 1 := ConstructiveSynthesis.WaldChernoff.alarmProb_le_one P₀ test [] T
  have hac0 : 0 < p₁ → 0 < p₀ := by
    intro hp₁pos
    by_contra hp₀le
    have hp₀z : p₀ = 0 := le_antisymm (not_lt.mp hp₀le) hp₀0
    have hp₁z := ConstructiveSynthesis.WaldChernoff.alarmProb_zero_of_zero P₁ P₀ hAC test [] T hp₀z
    linarith
  have hac1 : 0 < 1 - p₁ → 0 < 1 - p₀ := by
    intro h1p₁pos
    by_contra h1p₀le
    have hp₀one : p₀ = 1 := by linarith
    have hp₁one := ConstructiveSynthesis.WaldChernoff.alarmProb_one_of_one P₁ P₀ hAC test [] T hp₀one
    linarith
  have hPinsker := ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq
    p₁ p₀ hp₁0 hp₁1 hp₀0 hp₀1 hac0 hac1
  have hWald := ConstructiveSynthesis.WaldChernoff.wald_chernoff_product_bound P₁ P₀ hAC test T
  have hStopLe := expectedStop_le_horizon P₁ test T []
  have hKLnn : 0 ≤ ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ :=
    ConstructiveSynthesis.WaldChernoff.maxActionKL_nonneg P₁ P₀ hAC
  have hStopNn : 0 ≤ ConstructiveSynthesis.WaldChernoff.expectedStop P₁ test [] T :=
    ConstructiveSynthesis.WaldChernoff.expectedStop_nonneg P₁ test T []
  have hBinEq : ProbabilityCore.binaryKL (1 - (1 - p₁)) p₀ =
      p₁ * (Real.log p₁ - Real.log p₀) +
        (1 - p₁) * (Real.log (1 - p₁) - Real.log (1 - p₀)) := by
    rw [show (1 - (1 - p₁) : ℝ) = p₁ by ring, ProbabilityCore.binaryKL_eq_sub]
  have hKLBound : 2 * (p₁ - p₀) ^ 2 ≤ (T : ℝ) * Δ := by
    have h1 : 2 * (p₁ - p₀) ^ 2 ≤ ProbabilityCore.binaryKL (1 - (1 - p₁)) p₀ := by
      rw [hBinEq]
      exact hPinsker
    have h2 : ConstructiveSynthesis.WaldChernoff.expectedStop P₁ test [] T *
        ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ ≤ (T : ℝ) * Δ :=
      mul_le_mul hStopLe hSep hKLnn (Nat.cast_nonneg T)
    exact le_trans h1 (le_trans (le_trans hWald.1 hWald.2) h2)
  have hTDnn : 0 ≤ (T : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg T) (le_trans hKLnn hSep)
  have hHalfnn : 0 ≤ (T : ℝ) * Δ / 2 := div_nonneg hTDnn (by norm_num)
  have hrnn : 0 ≤ Real.sqrt ((T : ℝ) * Δ / 2) := Real.sqrt_nonneg _
  have hrsq : Real.sqrt ((T : ℝ) * Δ / 2) ^ 2 = (T : ℝ) * Δ / 2 := Real.sq_sqrt hHalfnn
  have hDiffLe : p₁ - p₀ ≤ Real.sqrt ((T : ℝ) * Δ / 2) := by
    rcases le_or_gt (p₁ - p₀) (Real.sqrt ((T : ℝ) * Δ / 2)) with hle | hgt
    · exact hle
    · exfalso
      have hSqLe : (p₁ - p₀) ^ 2 ≤ (T : ℝ) * Δ / 2 := by linarith
      have hMul : 0 < ((p₁ - p₀) - Real.sqrt ((T : ℝ) * Δ / 2)) *
          ((p₁ - p₀) + Real.sqrt ((T : ℝ) * Δ / 2)) :=
        mul_pos (sub_pos.mpr hgt) (by linarith)
      have hAlg : (p₁ - p₀) ^ 2 - Real.sqrt ((T : ℝ) * Δ / 2) ^ 2 =
          ((p₁ - p₀) - Real.sqrt ((T : ℝ) * Δ / 2)) *
          ((p₁ - p₀) + Real.sqrt ((T : ℝ) * Δ / 2)) := by ring
      linarith
  have hErrGe : 1 - Real.sqrt ((T : ℝ) * Δ / 2) ≤ (1 - p₁) + p₀ := by linarith
  have hSqrtLt : Real.sqrt ((T : ℝ) * Δ / 2) < 1 := by
    rcases lt_or_ge (Real.sqrt ((T : ℝ) * Δ / 2)) 1 with hlt | hge
    · exact hlt
    · exfalso
      have hProd : 0 ≤ (Real.sqrt ((T : ℝ) * Δ / 2) - 1) *
          (Real.sqrt ((T : ℝ) * Δ / 2) + 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hAlg : Real.sqrt ((T : ℝ) * Δ / 2) ^ 2 - 1 =
          (Real.sqrt ((T : ℝ) * Δ / 2) - 1) * (Real.sqrt ((T : ℝ) * Δ / 2) + 1) := by ring
      linarith
  have hPos : 0 < 1 - Real.sqrt ((T : ℝ) * Δ / 2) := by linarith
  exact ⟨hPos, hErrGe, lt_of_lt_of_le hPos hErrGe⟩

/-! ## Section 2: Explicit LLR Updater & Super-Threshold Self-Concern Emergence -/

/-- Single-step log-likelihood ratio increment `log (p₁ / p₀)` on `true` and
`log ((1 - p₁) / (1 - p₀))` on `false`. -/
noncomputable def llrStep (p₀ p₁ : ℝ) : Bool → ℝ
  | true => Real.log (p₁ / p₀)
  | false => Real.log ((1 - p₁) / (1 - p₀))

/-- Cumulative log-likelihood ratio along reverse-chronological binary history `h`. -/
noncomputable def llrState (p₀ p₁ : ℝ) (h : List Bool) : ℝ :=
  List.rec 0 (fun o _ acc => acc + llrStep p₀ p₁ o) h

/-- Explicit sequential log-likelihood ratio updater state tracking cumulative LLR and sticky
regime-switch flag (`false` = myopic, `true` = switched to self-concerned wide policy). -/
structure SprtUpdaterState where
  llr : ℝ
  switched : Bool

/-- Initial SPRT updater state (`llr = 0`, `switched = false`). -/
noncomputable def initSprtUpdater : SprtUpdaterState :=
  ⟨0, false⟩

/-- Explicit one-step LLR updater advancing `llr` and latching `switched := true` once
`thresh ≤ llr'`. -/
noncomputable def stepSprtUpdater (p₀ p₁ thresh : ℝ) (st : SprtUpdaterState)
    (o : Bool) : SprtUpdaterState :=
  let llr' := st.llr + llrStep p₀ p₁ o
  ⟨llr', st.switched || decide (thresh ≤ llr')⟩

/-- Folded state of the explicit LLR updater along history `h`. -/
noncomputable def runSprtUpdater (p₀ p₁ thresh : ℝ) (h : List Bool) : SprtUpdaterState :=
  List.rec initSprtUpdater (fun o _ st => stepSprtUpdater p₀ p₁ thresh st o) h

/-- Active `ChoicePolicy` governed by the LLR updater: starts on `myopicPolicy` and switches
to `widePolicy` once `runSprtUpdater` crosses `thresh`. -/
noncomputable def activeOrderPolicy {X : Type}
    (myopicPolicy widePolicy : FrontierB.RevealedPreferenceCore.ChoicePolicy (X → Bool))
    (p₀ p₁ thresh : ℝ) (h : List Bool) :
    FrontierB.RevealedPreferenceCore.ChoicePolicy (X → Bool) :=
  if (runSprtUpdater p₀ p₁ thresh h).switched then widePolicy else myopicPolicy

/-- Exact agreement between `runSprtUpdater`'s LLR register and `llrState`. -/
theorem runSprtUpdater_llr (p₀ p₁ thresh : ℝ) (h : List Bool) :
    (runSprtUpdater p₀ p₁ thresh h).llr = llrState p₀ p₁ h := by
  induction h with
  | nil => rfl
  | cons o h ih =>
    show (stepSprtUpdater p₀ p₁ thresh (runSprtUpdater p₀ p₁ thresh h) o).llr =
      llrState p₀ p₁ h + llrStep p₀ p₁ o
    unfold stepSprtUpdater
    dsimp only
    rw [ih]

/-- For any positive threshold `0 < thresh`, `(runSprtUpdater p₀ p₁ thresh h).switched = true`
coincides with `ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) thresh h`. -/
theorem runSprtUpdater_switched_iff_crossed {p₀ p₁ thresh : ℝ} (hthresh : 0 < thresh)
    (h : List Bool) :
    (runSprtUpdater p₀ p₁ thresh h).switched = true ↔
      ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) thresh h := by
  induction h with
  | nil =>
    change false = true ↔ thresh ≤ (0 : ℝ)
    constructor
    · intro hf
      exact Bool.noConfusion hf
    · intro hle
      linarith
  | cons o h ih =>
    change ((runSprtUpdater p₀ p₁ thresh h).switched ||
        decide (thresh ≤ (runSprtUpdater p₀ p₁ thresh h).llr + llrStep p₀ p₁ o)) = true ↔
      ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) thresh h ∨
        thresh ≤ llrState p₀ p₁ h + llrStep p₀ p₁ o
    rw [Bool.or_eq_true, decide_eq_true_eq, runSprtUpdater_llr]
    exact or_congr ih Iff.rfl

/-- Exponential of `llrState p₀ p₁ h` equals `ConstructiveSynthesis.Ville.bernoulliEProcess`. -/
theorem exp_llrState_eq_bernoulliEProcess {p₀ p₁ : ℝ}
    (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) (hp₁ : p₁ < 1) (h : List Bool) :
    Real.exp (llrState p₀ p₁ h) =
      ConstructiveSynthesis.Ville.bernoulliEProcess p₀ (fun _ => p₁) h := by
  induction h with
  | nil =>
    simp [llrState, ConstructiveSynthesis.Ville.bernoulliEProcess]
  | cons o h ih =>
    rw [show llrState p₀ p₁ (o :: h) = llrState p₀ p₁ h + llrStep p₀ p₁ o from rfl,
      Real.exp_add, ih, ConstructiveSynthesis.Ville.bernoulliEProcess_cons]
    congr 1
    cases o with
    | true =>
      simp only [llrStep, ConstructiveSynthesis.Ville.bernoulliBetFactor]
      exact Real.exp_log (div_pos (lt_trans hp₀ hp₀₁) hp₀)
    | false =>
      simp only [llrStep, ConstructiveSynthesis.Ville.bernoulliBetFactor]
      exact Real.exp_log (div_pos (sub_pos.mpr hp₁) (sub_pos.mpr (lt_trans hp₀₁ hp₁)))

/-- **Anytime-Valid Type-I False-Switch Bound (`sprt_typeI_false_switch_bound`):**
Under ANY composite null kernel `K₀` with `(K₀ h).w true ≤ p₀`, the probability that `llrState`
crosses `Real.log (1 / α)` within any horizon `T : ℕ` is at most `α`. -/
theorem sprt_typeI_false_switch_bound
    (K₀ : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ p₁ α : ℝ} (hα : 0 < α) (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) (hp₁ : p₁ < 1)
    (hnull : ∀ h, (K₀ h).w true ≤ p₀) (T : ℕ) :
    ConstructiveSynthesis.Ville.treeProb K₀
      (ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (1 / α))) [] T ≤ α := by
  have hiff : ∀ h, Real.log (1 / α) ≤ llrState p₀ p₁ h ↔
      1 / α ≤ ConstructiveSynthesis.Ville.bernoulliEProcess p₀ (fun _ => p₁) h := by
    intro h
    rw [← exp_llrState_eq_bernoulliEProcess hp₀ hp₀₁ hp₁ h]
    constructor
    · intro hle
      have hexp := Real.exp_le_exp.mpr hle
      rwa [Real.exp_log (one_div_pos.mpr hα)] at hexp
    · intro hle
      have hlog := Real.log_le_log (one_div_pos.mpr hα) hle
      rwa [Real.log_exp] at hlog
  have hCon := ConstructiveSynthesis.Ville.treeProb_congr K₀
    (fun h => ConstructiveSynthesis.Ville.crossed_congr_iff hiff h) [] T
  rw [hCon]
  exact ConstructiveSynthesis.Ville.kt_bernoulli_eprocess_anytime_valid
    K₀ (fun _ => p₁) hα hp₀ (lt_trans hp₀₁ hp₁)
    (fun _ => ⟨hp₀₁.le, hp₁.le⟩) hnull T

/-- Bhattacharyya affinity between `Bern(p₀)` and `Bern(p₁)`. -/
noncomputable def bhattCoeff (p₀ p₁ : ℝ) : ℝ :=
  Real.sqrt (p₀ * p₁) + Real.sqrt ((1 - p₀) * (1 - p₁))

/-- Rényi-`1/2` / Bhattacharyya step separation `Δ = -log (bhattCoeff p₀ p₁)`. -/
noncomputable def bhattSep (p₀ p₁ : ℝ) : ℝ :=
  -Real.log (bhattCoeff p₀ p₁)

theorem bhattCoeff_pos {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) :
    0 < bhattCoeff p₀ p₁ := by
  unfold bhattCoeff
  have h1 : 0 < Real.sqrt (p₀ * p₁) := Real.sqrt_pos.mpr (mul_pos hp₀ (lt_trans hp₀ hp₀₁))
  have h2 : 0 ≤ Real.sqrt ((1 - p₀) * (1 - p₁)) := Real.sqrt_nonneg _
  linarith

theorem bhattCoeff_lt_one {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) (hp₁ : p₁ < 1) :
    bhattCoeff p₀ p₁ < 1 := by
  have hp₁pos : 0 < p₁ := lt_trans hp₀ hp₀₁
  have h1p₀nn : 0 ≤ 1 - p₀ := by linarith
  have h1p₁nn : 0 ≤ 1 - p₁ := by linarith
  have hsq0 : Real.sqrt p₀ ^ 2 = p₀ := Real.sq_sqrt hp₀.le
  have hsq1 : Real.sqrt p₁ ^ 2 = p₁ := Real.sq_sqrt hp₁pos.le
  have hsq10 : Real.sqrt (1 - p₀) ^ 2 = 1 - p₀ := Real.sq_sqrt h1p₀nn
  have hsq11 : Real.sqrt (1 - p₁) ^ 2 = 1 - p₁ := Real.sq_sqrt h1p₁nn
  have hmul1 : Real.sqrt (p₀ * p₁) = Real.sqrt p₀ * Real.sqrt p₁ := Real.sqrt_mul hp₀.le p₁
  have hmul2 : Real.sqrt ((1 - p₀) * (1 - p₁)) =
      Real.sqrt (1 - p₀) * Real.sqrt (1 - p₁) := Real.sqrt_mul h1p₀nn (1 - p₁)
  have hne : Real.sqrt p₀ ≠ Real.sqrt p₁ := by
    intro heq
    have hEq : p₀ = p₁ := by
      rw [← hsq0, heq, hsq1]
    linarith
  have hpos1 : 0 < (Real.sqrt p₁ - Real.sqrt p₀) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
  have hnn2 : 0 ≤ (Real.sqrt (1 - p₁) - Real.sqrt (1 - p₀)) ^ 2 := sq_nonneg _
  have hid : (Real.sqrt p₁ - Real.sqrt p₀) ^ 2 +
      (Real.sqrt (1 - p₁) - Real.sqrt (1 - p₀)) ^ 2 =
      2 - 2 * bhattCoeff p₀ p₁ := by
    unfold bhattCoeff
    rw [sub_sq, sub_sq, hsq0, hsq1, hsq10, hsq11, hmul1, hmul2]
    ring
  linarith

/-- Step separation `bhattSep p₀ p₁` is strictly positive whenever `0 < p₀ < p₁ < 1`. -/
theorem bhattSep_pos {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) (hp₁ : p₁ < 1) :
    0 < bhattSep p₀ p₁ := by
  unfold bhattSep
  exact neg_pos.mpr (Real.log_neg (bhattCoeff_pos hp₀ hp₀₁) (bhattCoeff_lt_one hp₀ hp₀₁ hp₁))

theorem exp_neg_half_llrStep {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) (hp₁ : p₁ < 1)
    (o : Bool) :
    Real.exp (-(1 / 2 : ℝ) * llrStep p₀ p₁ o) =
      if o then Real.sqrt (p₀ / p₁) else Real.sqrt ((1 - p₀) / (1 - p₁)) := by
  cases o with
  | true =>
    simp only [llrStep, ↓reduceIte]
    have hxPos : 0 < Real.exp (-(1 / 2 : ℝ) * Real.log (p₁ / p₀)) := Real.exp_pos _
    have hsq : Real.exp (-(1 / 2 : ℝ) * Real.log (p₁ / p₀)) ^ 2 = p₀ / p₁ := by
      rw [sq, ← Real.exp_add]
      have harg : -(1 / 2 : ℝ) * Real.log (p₁ / p₀) + -(1 / 2 : ℝ) * Real.log (p₁ / p₀) =
          -Real.log (p₁ / p₀) := by ring
      rw [harg, Real.exp_neg, Real.exp_log (div_pos (lt_trans hp₀ hp₀₁) hp₀), inv_div]
    rw [← Real.sqrt_sq hxPos.le, hsq]
  | false =>
    simp only [llrStep, Bool.false_eq_true, ↓reduceIte]
    have hxPos : 0 < Real.exp (-(1 / 2 : ℝ) * Real.log ((1 - p₁) / (1 - p₀))) := Real.exp_pos _
    have hsq : Real.exp (-(1 / 2 : ℝ) * Real.log ((1 - p₁) / (1 - p₀))) ^ 2 =
        (1 - p₀) / (1 - p₁) := by
      rw [sq, ← Real.exp_add]
      have harg : -(1 / 2 : ℝ) * Real.log ((1 - p₁) / (1 - p₀)) +
          -(1 / 2 : ℝ) * Real.log ((1 - p₁) / (1 - p₀)) =
          -Real.log ((1 - p₁) / (1 - p₀)) := by ring
      rw [harg, Real.exp_neg,
        Real.exp_log (div_pos (sub_pos.mpr hp₁) (sub_pos.mpr (lt_trans hp₀₁ hp₁))), inv_div]
    rw [← Real.sqrt_sq hxPos.le, hsq]

theorem weighted_root_ratio_local {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
  rw [Real.sqrt_div hb, Real.sqrt_mul ha.le]
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  calc a * (Real.sqrt b / Real.sqrt a)
      = (Real.sqrt a * Real.sqrt a) * (Real.sqrt b / Real.sqrt a) := by rw [hsq]
    _ = Real.sqrt a * Real.sqrt b := by
        field_simp [(Real.sqrt_pos.mpr ha).ne']

/-- Reverse Chernoff supermartingale tracking missed-detection risk under `H₁`. -/
noncomputable def revChernoffWealth (p₀ p₁ : ℝ) (h : List Bool) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * llrState p₀ p₁ h + (h.length : ℝ) * bhattSep p₀ p₁)

theorem revChernoffWealth_isNonnegSupermartingale
    (K₁ : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) (hp₁ : p₁ < 1)
    (halt : ∀ h, p₁ ≤ (K₁ h).w true) :
    ConstructiveSynthesis.Ville.IsNonnegSupermartingale K₁ (revChernoffWealth p₀ p₁) := by
  refine ⟨fun h => (Real.exp_pos _).le, fun h => ?_⟩
  have hCoeffPos : 0 < bhattCoeff p₀ p₁ := bhattCoeff_pos hp₀ hp₀₁
  have hStep : ∀ o : Bool, revChernoffWealth p₀ p₁ (o :: h) =
      revChernoffWealth p₀ p₁ h * (bhattCoeff p₀ p₁)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * llrStep p₀ p₁ o) := by
    intro o
    unfold revChernoffWealth
    rw [show llrState p₀ p₁ (o :: h) = llrState p₀ p₁ h + llrStep p₀ p₁ o from rfl,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    have hsplit : -(1 / 2 : ℝ) * (llrState p₀ p₁ h + llrStep p₀ p₁ o) +
        ((h.length : ℝ) + 1) * bhattSep p₀ p₁ =
        (-(1 / 2 : ℝ) * llrState p₀ p₁ h + (h.length : ℝ) * bhattSep p₀ p₁) +
          (bhattSep p₀ p₁ + -(1 / 2 : ℝ) * llrStep p₀ p₁ o) := by ring
    rw [hsplit, Real.exp_add, Real.exp_add]
    unfold bhattSep
    rw [Real.exp_add, Real.exp_neg, Real.exp_log hCoeffPos, ← mul_assoc]
  have hSumEq : ∑ o : Bool, (K₁ h).w o * revChernoffWealth p₀ p₁ (o :: h) =
      revChernoffWealth p₀ p₁ h * (bhattCoeff p₀ p₁)⁻¹ *
        ∑ o : Bool, (K₁ h).w o * Real.exp (-(1 / 2 : ℝ) * llrStep p₀ p₁ o) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [hStep o]
    ring
  have hRatioLe : p₀ / p₁ ≤ (1 - p₀) / (1 - p₁) := by
    rw [div_le_div_iff₀ (lt_trans hp₀ hp₀₁) (sub_pos.mpr hp₁)]
    nlinarith
  have hSqrtLe : Real.sqrt (p₀ / p₁) ≤ Real.sqrt ((1 - p₀) / (1 - p₁)) :=
    Real.sqrt_le_sqrt hRatioLe
  have hFalse : (K₁ h).w false = 1 - (K₁ h).w true := by
    have h1 : (K₁ h).w true + (K₁ h).w false = 1 := by
      simpa only [Fintype.sum_bool] using (K₁ h).sum_eq_one
    linarith
  have hExpSum : ∑ o : Bool, (K₁ h).w o * Real.exp (-(1 / 2 : ℝ) * llrStep p₀ p₁ o) ≤
      bhattCoeff p₀ p₁ := by
    rw [Fintype.sum_bool, exp_neg_half_llrStep hp₀ hp₀₁ hp₁ true,
      exp_neg_half_llrStep hp₀ hp₀₁ hp₁ false]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hFalse]
    have hMon : (K₁ h).w true * Real.sqrt (p₀ / p₁) +
        (1 - (K₁ h).w true) * Real.sqrt ((1 - p₀) / (1 - p₁)) ≤
        p₁ * Real.sqrt (p₀ / p₁) + (1 - p₁) * Real.sqrt ((1 - p₀) / (1 - p₁)) := by
      have hDiff : 0 ≤ ((K₁ h).w true - p₁) *
          (Real.sqrt ((1 - p₀) / (1 - p₁)) - Real.sqrt (p₀ / p₁)) :=
        mul_nonneg (sub_nonneg.mpr (halt h)) (sub_nonneg.mpr hSqrtLe)
      have hAlg : p₁ * Real.sqrt (p₀ / p₁) + (1 - p₁) * Real.sqrt ((1 - p₀) / (1 - p₁)) -
          ((K₁ h).w true * Real.sqrt (p₀ / p₁) +
            (1 - (K₁ h).w true) * Real.sqrt ((1 - p₀) / (1 - p₁))) =
          ((K₁ h).w true - p₁) *
            (Real.sqrt ((1 - p₀) / (1 - p₁)) - Real.sqrt (p₀ / p₁)) := by ring
      linarith
    have h1 : p₁ * Real.sqrt (p₀ / p₁) = Real.sqrt (p₀ * p₁) := by
      rw [weighted_root_ratio_local (lt_trans hp₀ hp₀₁) hp₀.le, mul_comm p₁ p₀]
    have h2 : (1 - p₁) * Real.sqrt ((1 - p₀) / (1 - p₁)) =
        Real.sqrt ((1 - p₀) * (1 - p₁)) := by
      rw [weighted_root_ratio_local (sub_pos.mpr hp₁) (by linarith), mul_comm (1 - p₁) (1 - p₀)]
    unfold bhattCoeff
    linarith
  rw [hSumEq]
  have hPreNn : 0 ≤ revChernoffWealth p₀ p₁ h * (bhattCoeff p₀ p₁)⁻¹ :=
    mul_nonneg (Real.exp_pos _).le (inv_pos.mpr hCoeffPos).le
  calc revChernoffWealth p₀ p₁ h * (bhattCoeff p₀ p₁)⁻¹ *
        ∑ o : Bool, (K₁ h).w o * Real.exp (-(1 / 2 : ℝ) * llrStep p₀ p₁ o)
      ≤ revChernoffWealth p₀ p₁ h * (bhattCoeff p₀ p₁)⁻¹ * bhattCoeff p₀ p₁ :=
        mul_le_mul_of_nonneg_left hExpSum hPreNn
    _ = revChernoffWealth p₀ p₁ h := by
        rw [mul_assoc, inv_mul_cancel₀ hCoeffPos.ne', mul_one]

theorem treeExp_le_of_length {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    {f g : List Obs → ℝ} :
    ∀ (n : ℕ) (h : List Obs),
      (∀ h', h'.length = h.length + n → f h' ≤ g h') →
      ConstructiveSynthesis.Ville.treeExp K f h n ≤
        ConstructiveSynthesis.Ville.treeExp K g h n
  | 0, h, hfg => by
    rw [ConstructiveSynthesis.Ville.treeExp_zero, ConstructiveSynthesis.Ville.treeExp_zero]
    exact hfg h (by simp)
  | n + 1, h, hfg => by
    rw [ConstructiveSynthesis.Ville.treeExp_succ, ConstructiveSynthesis.Ville.treeExp_succ]
    refine Finset.sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (treeExp_le_of_length K n (o :: h) fun h' hlen => hfg h' ?_)
        ((K h).nonneg o)
    simp only [List.length_cons] at hlen
    omega

/-- **Type-II Missed-Switch Bound (`sprt_typeII_missed_switch_bound`):**
Under ANY composite endogenous-depletion kernel `K₁` with `p₁ ≤ (K₁ h).w true`, whenever
`(3 : ℝ) * Real.log (1 / δ) ≤ (T : ℝ) * bhattSep p₀ p₁` (`0 < δ ≤ 1/2`), the probability that
the LLR updater fails to cross `Real.log (2 / δ)` by horizon `T` is at most `δ / 2`. -/
theorem sprt_typeII_missed_switch_bound
    (K₁ : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ p₁ δ : ℝ} (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) (hp₁ : p₁ < 1)
    (hδ0 : 0 < δ) (hδHalf : δ ≤ 1 / 2)
    (halt : ∀ h, p₁ ≤ (K₁ h).w true)
    (T : ℕ) (hThresh : (3 : ℝ) * Real.log (1 / δ) ≤ (T : ℝ) * bhattSep p₀ p₁) :
    ConstructiveSynthesis.Ville.treeProb K₁
      (fun h => ¬ ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (2 / δ)) h)
      [] T ≤ δ / 2 := by
  have h2le : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hLog2Le : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h2le
  have hLogEq : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [Real.log_div (by norm_num) hδ0.ne', one_div, Real.log_inv]
    ring
  have hLog2δLe : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by linarith
  have hThreeHalf : (3 / 2 : ℝ) * Real.log (2 / δ) ≤ (T : ℝ) * bhattSep p₀ p₁ := by
    linarith
  have hPoint : ∀ h' : List Bool, h'.length = ([] : List Bool).length + T →
      (2 / δ) * (if ¬ ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (2 / δ)) h'
          then (1 : ℝ) else 0) ≤
        revChernoffWealth p₀ p₁ h' := by
    intro h' hlen
    simp only [List.length_nil, zero_add] at hlen
    by_cases hnc : ¬ ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (2 / δ)) h'
    · rw [if_pos hnc, mul_one]
      have hlt : llrState p₀ p₁ h' < Real.log (2 / δ) := by
        by_contra hge
        exact hnc (ConstructiveSynthesis.Ville.crossed_of_ge
          (llrState p₀ p₁) (Real.log (2 / δ)) (not_lt.mp hge))
      have hexpArg : Real.log (2 / δ) ≤
          -(1 / 2 : ℝ) * llrState p₀ p₁ h' + (h'.length : ℝ) * bhattSep p₀ p₁ := by
        rw [hlen]
        linarith
      have hexp := Real.exp_le_exp.mpr hexpArg
      rwa [Real.exp_log (div_pos (by norm_num) hδ0)] at hexp
    · rw [if_neg hnc, mul_zero]
      exact (Real.exp_pos _).le
  have hsm := revChernoffWealth_isNonnegSupermartingale K₁ hp₀ hp₀₁ hp₁ halt
  have hTree : (2 / δ) * ConstructiveSynthesis.Ville.treeProb K₁
      (fun h => ¬ ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (2 / δ)) h)
      [] T ≤ revChernoffWealth p₀ p₁ [] := by
    calc (2 / δ) * ConstructiveSynthesis.Ville.treeProb K₁
          (fun h => ¬ ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (2 / δ)) h)
          [] T
        = ConstructiveSynthesis.Ville.treeExp K₁
            (fun h' => (2 / δ) *
              (if ¬ ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (2 / δ)) h'
                then (1 : ℝ) else 0)) [] T := by
          rw [ConstructiveSynthesis.Ville.treeProb, ← ConstructiveSynthesis.Ville.treeExp_smul]
          congr 1
          funext h'
          split_ifs <;> rfl
      _ ≤ ConstructiveSynthesis.Ville.treeExp K₁ (revChernoffWealth p₀ p₁) [] T :=
          treeExp_le_of_length K₁ T [] hPoint
      _ ≤ revChernoffWealth p₀ p₁ [] :=
          ConstructiveSynthesis.Ville.treeExp_le_of_supermartingale K₁
            (revChernoffWealth p₀ p₁) hsm.2 [] T
  have hInit : revChernoffWealth p₀ p₁ [] = 1 := by
    simp [revChernoffWealth, llrState]
  rw [hInit] at hTree
  have hHalfPos : 0 < δ / 2 := div_pos hδ0 (by norm_num)
  have hScaled := mul_le_mul_of_nonneg_left hTree hHalfPos.le
  have hEq : (δ / 2) * ((2 / δ) * ConstructiveSynthesis.Ville.treeProb K₁
      (fun h => ¬ ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (2 / δ)) h)
      [] T) =
      ConstructiveSynthesis.Ville.treeProb K₁
        (fun h => ¬ ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (2 / δ)) h)
        [] T := by
    field_simp [hδ0.ne']
  rw [hEq, mul_one] at hScaled
  exact hScaled

/-- **Reserve Headroom Before Floor Breach (`reserve_headroom_survives_before_breach`):**
If formation `F` uses `flooredReserveStep floor renew draw` with `F.floor = floor`,
`F.initRes = floor + T`, and per-step myopic deficit at most `1` (`draw c ≤ renew c + 1`), then
`F.floor ≤ F.orbit c t` holds for all steps `t ≤ T` (the headroom budget before floor breach). -/
theorem reserve_headroom_survives_before_breach {X : Type}
    (floor : Nat) (renew draw : (X → Bool) → Nat)
    (F : ScopeOrderFormation.EndogenousOrder.ReserveFormation X)
    (hStep : ∀ c r, F.step c r =
      ScopeOrderFormation.EndogenousOrder.flooredReserveStep floor renew draw c r)
    (hFloor : F.floor = floor)
    (T : Nat) (hInit : F.initRes = floor + T)
    {c : X → Bool} (hDeficit : draw c ≤ renew c + 1) :
    ∀ t : Nat, t ≤ T → F.floor ≤ F.orbit c t := by
  have hMarg : ∀ t : Nat, t ≤ T → floor + (T - t) ≤ F.orbit c t := by
    intro t ht
    induction t with
    | zero =>
      change floor + (T - 0) ≤ F.initRes
      omega
    | succ k ih =>
      have hk : k ≤ T := Nat.le_trans (Nat.le_succ k) ht
      have hPrev := ih hk
      have hFloorK : floor ≤ F.orbit c k := by omega
      change floor + (T - (k + 1)) ≤ F.step c (F.orbit c k)
      rw [hStep c (F.orbit c k)]
      unfold ScopeOrderFormation.EndogenousOrder.flooredReserveStep
      have hBle : Nat.ble floor (F.orbit c k) = true :=
        (Becoming.CoreHelpers.natBle_true_iff floor (F.orbit c k)).mpr hFloorK
      rw [hBle]
      dsimp only
      omega
  intro t ht
  rw [hFloor]
  exact Nat.le_trans (Nat.le_add_right floor (T - t)) (hMarg t ht)

/-- **Deliverable 2 (`stochastic_sprt_self_concern_emergence`):**
When headroom-separation `T * bhattSep p₀ p₁` exceeds the logarithmic Wald/Ville threshold
`3 * Real.log (1 / δ)` (`0 < p₀ < p₁ < 1`, `0 < δ ≤ 1/2`), the explicit LLR updater
`runSprtUpdater p₀ p₁ (Real.log (2 / δ))` switches `activeOrderPolicy` from `myopicPolicy` to
`horizonViabilityPolicy F H` (satisfying `Becoming.Weighting.IncreasingInOwn F.items endoScope`):
1. Under any composite null `(K₀ h).w true ≤ p₀`, false-switch probability within `T` is `≤ δ / 2`;
2. Under any composite depletion alternative `p₁ ≤ (K₁ h).w true`, missed-switch probability by `T`
   is `≤ δ / 2` (total error `≤ δ`), and on every switched history `activeOrderPolicy` satisfies
   `Becoming.Weighting.IncreasingInOwn`. -/
theorem stochastic_sprt_self_concern_emergence {X : Type}
    (F : ScopeOrderFormation.EndogenousOrder.ReserveFormation X)
    (recRel : X → X → Prop) (center : X) (H : ℕ)
    (endoScope : X → Bool)
    (hInd : ∀ x, x ∈ F.items →
      (endoScope x = true ↔ Becoming.EvaluativeIndependence.ReachesAlong recRel x center))
    (hRecip : F.ReciprocallyCoupledWithin recRel center H)
    (myopicPolicy : FrontierB.RevealedPreferenceCore.ChoicePolicy (X → Bool))
    {p₀ p₁ δ : ℝ} (hp₀ : 0 < p₀) (hp₀₁ : p₀ < p₁) (hp₁ : p₁ < 1)
    (hδ0 : 0 < δ) (hδHalf : δ ≤ 1 / 2)
    (T : ℕ) (hThresh : (3 : ℝ) * Real.log (1 / δ) ≤ (T : ℝ) * bhattSep p₀ p₁) :
    0 < bhattSep p₀ p₁ ∧
    (∀ (K₀ : List Bool → ObservationalFidelity.FinDist Bool)
       (K₁ : List Bool → ObservationalFidelity.FinDist Bool),
      (∀ h, (K₀ h).w true ≤ p₀) →
      (∀ h, p₁ ≤ (K₁ h).w true) →
      ConstructiveSynthesis.Ville.treeProb K₀
        (fun h => (runSprtUpdater p₀ p₁ (Real.log (2 / δ)) h).switched = true) [] T +
      ConstructiveSynthesis.Ville.treeProb K₁
        (fun h => (runSprtUpdater p₀ p₁ (Real.log (2 / δ)) h).switched = false) [] T ≤ δ) ∧
    (∀ h : List Bool,
      (runSprtUpdater p₀ p₁ (Real.log (2 / δ)) h).switched = true →
      Becoming.Weighting.IncreasingInOwn F.items endoScope
        (FrontierB.RevealedPreferenceCore.RevealedPref
          (activeOrderPolicy myopicPolicy
            (ScopeOrderFormation.EndogenousOrder.horizonViabilityPolicy F H)
            p₀ p₁ (Real.log (2 / δ)) h))) := by
  have hSepPos := bhattSep_pos hp₀ hp₀₁ hp₁
  have h2gt1 : (1 : ℝ) < 2 / δ := (one_lt_div hδ0).mpr (by linarith)
  have hThreshPos : 0 < Real.log (2 / δ) := Real.log_pos h2gt1
  have hHalfPos : 0 < δ / 2 := div_pos hδ0 (by norm_num)
  have hPol := ScopeOrderFormation.EndogenousOrder.endogenous_viability_policy_induces_increasingInOwn
    F recRel center H endoScope hInd hRecip
  have hInc : Becoming.Weighting.IncreasingInOwn F.items endoScope
      (FrontierB.RevealedPreferenceCore.RevealedPref
        (ScopeOrderFormation.EndogenousOrder.horizonViabilityPolicy F H)) :=
    hPol.2.2.2.2.1
  refine ⟨hSepPos, fun K₀ K₁ hnull halt => ?_, fun h hSw => ?_⟩
  · have hEqT : ConstructiveSynthesis.Ville.treeProb K₀
        (fun h => (runSprtUpdater p₀ p₁ (Real.log (2 / δ)) h).switched = true) [] T =
        ConstructiveSynthesis.Ville.treeProb K₀
          (ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (2 / δ))) [] T :=
      ConstructiveSynthesis.Ville.treeProb_congr K₀
        (fun h => runSprtUpdater_switched_iff_crossed hThreshPos h) [] T
    have hEqF : ConstructiveSynthesis.Ville.treeProb K₁
        (fun h => (runSprtUpdater p₀ p₁ (Real.log (2 / δ)) h).switched = false) [] T =
        ConstructiveSynthesis.Ville.treeProb K₁
          (fun h => ¬ ConstructiveSynthesis.Ville.crossed (llrState p₀ p₁) (Real.log (2 / δ)) h)
          [] T := by
      refine ConstructiveSynthesis.Ville.treeProb_congr K₁ (fun h => ?_) [] T
      rw [← runSprtUpdater_switched_iff_crossed hThreshPos h]
      cases (runSprtUpdater p₀ p₁ (Real.log (2 / δ)) h).switched <;> simp
    have hT1 := sprt_typeI_false_switch_bound K₀ hHalfPos hp₀ hp₀₁ hp₁ hnull T
    rw [show (1 / (δ / 2) : ℝ) = 2 / δ by field_simp [hδ0.ne']] at hT1
    have hT2 := sprt_typeII_missed_switch_bound K₁ hp₀ hp₀₁ hp₁ hδ0 hδHalf halt T hThresh
    rw [hEqT, hEqF]
    linarith
  · unfold activeOrderPolicy
    rw [if_pos hSw]
    exact hInc

/-! ## Section 3: Concrete Sub-Threshold Noise Wall Witness (`subthreshold_noise_wall_witness`) -/

/-- Two-step uniform exogenous-noise prior (`1/4` on each `(b₁, b₂) : Bool × Bool`). -/
noncomputable def exoTwoStepPrior : Bool × Bool → ℝ :=
  fun _ => (1 / 4 : ℝ)

/-- Two-step endogenous-depletion signal law (`Bern(5/8)^⊗2`). -/
noncomputable def endoTwoStepLaw58 : Bool × Bool → ℝ :=
  fun p => ProbabilityCore.bernWeight (5 / 8) p.1 * ProbabilityCore.bernWeight (5 / 8) p.2

/-- Concrete conjunctive decision rule on two observations: switches only on `(true, true)`. -/
def conjunctiveTwoStepRule (p : Bool × Bool) : Bool :=
  p.1 && p.2

theorem exoTwoStepPrior_isFullSupportPrior :
    ProbabilityCore.DonskerVaradhan.IsFullSupportPrior
      (Finset.univ : Finset (Bool × Bool)) exoTwoStepPrior := by
  refine ⟨fun _ _ => by norm_num [exoTwoStepPrior], ?_⟩
  change (∑ p : Bool × Bool, exoTwoStepPrior p) = 1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, exoTwoStepPrior]
  norm_num

theorem endoTwoStepLaw58_isSimplexDist :
    ProbabilityCore.DonskerVaradhan.IsSimplexDist
      (Finset.univ : Finset (Bool × Bool)) endoTwoStepLaw58 := by
  refine ⟨fun p _ => mul_nonneg
      (ProbabilityCore.bernWeight_nonneg (by norm_num) (by norm_num) p.1)
      (ProbabilityCore.bernWeight_nonneg (by norm_num) (by norm_num) p.2), ?_⟩
  change (∑ p : Bool × Bool, endoTwoStepLaw58 p) = 1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, endoTwoStepLaw58, ProbabilityCore.bernWeight]
  norm_num

theorem endoTwoStepLaw58_klDiv_le_half :
    ProbabilityCore.klDiv (Finset.univ : Finset (Bool × Bool))
      endoTwoStepLaw58 exoTwoStepPrior ≤ 1 / 2 := by
  have hTerm : ∀ p : Bool × Bool,
      endoTwoStepLaw58 p * (Real.log (endoTwoStepLaw58 p) - Real.log (exoTwoStepPrior p)) ≤
        endoTwoStepLaw58 p * (endoTwoStepLaw58 p / exoTwoStepPrior p - 1) := by
    intro p
    have hqPos : 0 < endoTwoStepLaw58 p := by
      rcases p with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> simp [endoTwoStepLaw58, ProbabilityCore.bernWeight] <;> norm_num
    have hpiPos : 0 < exoTwoStepPrior p := by norm_num [exoTwoStepPrior]
    rw [← Real.log_div hqPos.ne' hpiPos.ne']
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hqPos hpiPos)) hqPos.le
  have hSum : ProbabilityCore.klDiv (Finset.univ : Finset (Bool × Bool))
      endoTwoStepLaw58 exoTwoStepPrior ≤
      ∑ p : Bool × Bool, endoTwoStepLaw58 p * (endoTwoStepLaw58 p / exoTwoStepPrior p - 1) := by
    unfold ProbabilityCore.klDiv
    exact Finset.sum_le_sum fun p _ => hTerm p
  have hEval : (∑ p : Bool × Bool,
      endoTwoStepLaw58 p * (endoTwoStepLaw58 p / exoTwoStepPrior p - 1)) = 33 / 256 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, endoTwoStepLaw58, exoTwoStepPrior, ProbabilityCore.bernWeight]
    norm_num
  linarith

/-- **Deliverable 3 (`subthreshold_noise_wall_witness`):**
Concrete numeric sub-threshold confusion witness (`T = 2`, `Δ = 1 / 4`, `T * Δ = 1 / 2 < 2`):
1. For EVERY binary rule `rule : Bool × Bool → Bool`, total identification error satisfies
   `1 / 2 ≤ totalIdError Finset.univ rule endoTwoStepLaw58 exoTwoStepPrior`;
2. The explicit conjunctive rule incurs `falseExoCollapse = 39 / 64`, `falseEndoLock = 1 / 4`, and
   `totalIdError = 55 / 64 ≥ 1 / 2`. -/
theorem subthreshold_noise_wall_witness :
    (∀ rule : Bool × Bool → Bool,
      (1 / 2 : ℝ) ≤ totalIdError Finset.univ rule endoTwoStepLaw58 exoTwoStepPrior) ∧
    falseExoCollapse Finset.univ conjunctiveTwoStepRule endoTwoStepLaw58 = 39 / 64 ∧
    falseEndoLock Finset.univ conjunctiveTwoStepRule exoTwoStepPrior = 1 / 4 ∧
    totalIdError Finset.univ conjunctiveTwoStepRule endoTwoStepLaw58 exoTwoStepPrior = 55 / 64 := by
  have hAll : ∀ rule : Bool × Bool → Bool,
      (1 / 2 : ℝ) ≤ totalIdError Finset.univ rule endoTwoStepLaw58 exoTwoStepPrior := by
    intro rule
    have hBound := (kl_dpi_order_formation_error_lower_bound
      (Finset.univ : Finset (Bool × Bool)) rule exoTwoStepPrior endoTwoStepLaw58
      exoTwoStepPrior_isFullSupportPrior endoTwoStepLaw58_isSimplexDist
      2 (1 / 4) (endoTwoStepLaw58_klDiv_le_half.trans (by norm_num)) (by norm_num)).2.1
    have hSqrt : 1 - Real.sqrt ((2 : ℕ) * (1 / 4 : ℝ) / 2) = 1 / 2 := by
      have h14 : ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [h14, Real.sqrt_sq (by norm_num)]
      norm_num
    linarith
  have hExo : falseExoCollapse Finset.univ conjunctiveTwoStepRule endoTwoStepLaw58 = 39 / 64 := by
    unfold falseExoCollapse ProbabilityCore.RelativeEntropyDPI.push
    rw [Finset.sum_filter]
    change (∑ p : Bool × Bool,
        if conjunctiveTwoStepRule p = false then endoTwoStepLaw58 p else 0) = 39 / 64
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, conjunctiveTwoStepRule, endoTwoStepLaw58,
      ProbabilityCore.bernWeight]
    norm_num
  have hEndo : falseEndoLock Finset.univ conjunctiveTwoStepRule exoTwoStepPrior = 1 / 4 := by
    unfold falseEndoLock ProbabilityCore.RelativeEntropyDPI.push
    rw [Finset.sum_filter]
    change (∑ p : Bool × Bool,
        if conjunctiveTwoStepRule p = true then exoTwoStepPrior p else 0) = 1 / 4
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, conjunctiveTwoStepRule, exoTwoStepPrior]
    norm_num
  have hTot : totalIdError Finset.univ conjunctiveTwoStepRule endoTwoStepLaw58 exoTwoStepPrior =
      55 / 64 := by
    unfold totalIdError
    rw [hExo, hEndo]
    norm_num
  exact ⟨hAll, hExo, hEndo, hTot⟩

/-! ## Section 4: Non-Entailment Boundaries (`验 ⊭` & `独 ⊭`) -/

/-- Super-threshold stochastic order-formation configuration coupling a finite `ReserveFormation`
with a calibrated SPRT detector above the Wald/Ville threshold. -/
structure StochasticOrderConfig (X : Type) where
  formation : ScopeOrderFormation.EndogenousOrder.ReserveFormation X
  recRel : X → X → Prop
  center : X
  horizon : ℕ
  endoScope : X → Bool
  p₀ : ℝ
  p₁ : ℝ
  δ : ℝ
  headroom : ℕ

/-- Dynamical predicate stating that `cfg` is reciprocally coupled within `cfg.horizon` and
exceeds the Wald/Ville threshold `3 * log (1 / δ) ≤ headroom * bhattSep p₀ p₁`. -/
def StochasticThresholdHolds {X : Type} (cfg : StochasticOrderConfig X) : Prop :=
  (∀ x, x ∈ cfg.formation.items →
    (cfg.endoScope x = true ↔
      Becoming.EvaluativeIndependence.ReachesAlong cfg.recRel x cfg.center)) ∧
  cfg.formation.ReciprocallyCoupledWithin cfg.recRel cfg.center cfg.horizon ∧
  0 < cfg.p₀ ∧ cfg.p₀ < cfg.p₁ ∧ cfg.p₁ < 1 ∧
  0 < cfg.δ ∧ cfg.δ ≤ 1 / 2 ∧
  (3 : ℝ) * Real.log (1 / cfg.δ) ≤ (cfg.headroom : ℝ) * bhattSep cfg.p₀ cfg.p₁

/-- Concrete super-threshold configuration on `clearingReserveFormation` (`p₀ = 1/5`, `p₁ = 4/5`,
`δ = 1/4`, `T = 24`). -/
noncomputable def superThresholdWitness : StochasticOrderConfig Becoming.Clearing.Formation where
  formation := ScopeOrderFormation.EndogenousOrder.clearingReserveFormation
  recRel := FrontierB.RevealedPreferenceCore.clearingRefluxRel
  center := .clearer
  horizon := 1
  endoScope := OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
  p₀ := 1 / 5
  p₁ := 4 / 5
  δ := 1 / 4
  headroom := 24

theorem superThresholdWitness_holds : StochasticThresholdHolds superThresholdWitness := by
  refine ⟨fun x _ => FrontierB.RevealedPreferenceCore.clearingRefluxClosure_iff x,
    ScopeOrderFormation.EndogenousOrder.clearing_reserve_formation_witness.1,
    by norm_num [superThresholdWitness], by norm_num [superThresholdWitness],
    by norm_num [superThresholdWitness], by norm_num [superThresholdWitness],
    by norm_num [superThresholdWitness], ?_⟩
  have hbhatt : bhattCoeff (1 / 5) (4 / 5) = 4 / 5 := by
    unfold bhattCoeff
    rw [show (1 / 5 : ℝ) * (4 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (1 - 1 / 5 : ℝ) * (1 - 4 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsep : bhattSep (1 / 5) (4 / 5) = Real.log (5 / 4) := by
    unfold bhattSep
    rw [hbhatt, ← Real.log_inv]
    norm_num
  have hpow : (4 : ℝ) ≤ (5 / 4 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog := Real.log_le_log (by norm_num) hpow
  rw [Real.log_pow] at hlog
  have hlogCast : Real.log (4 : ℝ) ≤ 8 * Real.log (5 / 4) := by
    push_cast at hlog
    exact hlog
  change (3 : ℝ) * Real.log (1 / (1 / 4 : ℝ)) ≤ ((24 : ℕ) : ℝ) * bhattSep (1 / 5) (4 / 5)
  rw [hsep, show (1 / (1 / 4 : ℝ)) = 4 by norm_num]
  push_cast
  linarith

/-- Positive additive weights including the uncoupled one-way `.dweller` (`+1`) alongside
`.source` and `.clearer` (`+2`). -/
def clearingCareDwellerWeights : Becoming.Clearing.Formation → ℕ
  | .source => 2
  | .clearer => 2
  | .dweller => 1

/-- Two surviving policies on `clearingReserveFormation` holding opposite stances toward the
uncoupled one-way dependent `.dweller` while both satisfying `IncreasingInOwn`. -/
def clearingDropDweller :
    FrontierB.RevealedPreferenceCore.ChoicePolicy (Becoming.Clearing.Formation → Bool) :=
  ScopeOrderFormation.EndogenousOrder.horizonViabilityPolicy
    ScopeOrderFormation.EndogenousOrder.clearingReserveFormation 1

def clearingCareDweller :
    FrontierB.RevealedPreferenceCore.ChoicePolicy (Becoming.Clearing.Formation → Bool) :=
  FrontierB.RevealedPreferenceCore.scorePolicy
    (Becoming.Weighting.weighed OpenFrontier.ConcernMorphogenesis.clearingItems
      clearingCareDwellerWeights)

theorem clearingCareDweller_increasingInOwn :
    Becoming.Weighting.IncreasingInOwn OpenFrontier.ConcernMorphogenesis.clearingItems
      OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
      (FrontierB.RevealedPreferenceCore.RevealedPref clearingCareDweller) := by
  intro a b hWid _
  apply (FrontierB.RevealedPreferenceCore.scorePolicy_revealedPref_iff _ b a).mpr
  exact Becoming.Weighting.weighed_lt_of_widens (w := clearingCareDwellerWeights)
    (fun x _ => by cases x <;> decide) hWid

theorem clearingCareDweller_prefers_dweller :
    FrontierB.RevealedPreferenceCore.RevealedPref clearingCareDweller
      OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
      OpenFrontier.ConcernMorphogenesis.clearingAll :=
  (FrontierB.RevealedPreferenceCore.scorePolicy_revealedPref_iff _ _ _).mpr (by decide)

/-- **Standalone `验 ⊭` (`stochastic_prefix_noncertification`):**
Even when an SPRT updater achieves bounded-horizon failure `≤ δ`, for ANY finite prefix horizon
`T : ℕ`, `couplingPrefix T` cannot distinguish an eternally coupled/nominal trace from a trace
that shifts after `T`. Every sound finite-prefix refuter returns `false` on the post-horizon shift
trace, and no `couplingPrefix T`-closed certificate can be both sound and complete. -/
theorem stochastic_prefix_noncertification (T : ℕ) :
    (∀ refutes : List Bool → Bool,
      (∀ tr, ScopeOrderFormation.EndogenousOrder.EternallyReciprocal tr →
        refutes (ScopeOrderFormation.EndogenousOrder.couplingPrefix T tr) = false) →
      refutes (ScopeOrderFormation.EndogenousOrder.couplingPrefix T
        (ScopeOrderFormation.EndogenousOrder.decoupledAtTrace T)) = false) ∧
    (∀ cert : (Nat → Bool) → Prop,
      Becoming.Kernel.Modal.Closed
        (fun a b => ScopeOrderFormation.EndogenousOrder.couplingPrefix T a =
          ScopeOrderFormation.EndogenousOrder.couplingPrefix T b) cert →
      ¬ ((∀ tr, ScopeOrderFormation.EndogenousOrder.EternallyReciprocal tr → cert tr) ∧
         (∀ tr, cert tr → ScopeOrderFormation.EndogenousOrder.EternallyReciprocal tr))) := by
  have hAgree : ScopeOrderFormation.EndogenousOrder.couplingPrefix T
      ScopeOrderFormation.EndogenousOrder.eternallyCoupledTrace =
      ScopeOrderFormation.EndogenousOrder.couplingPrefix T
        (ScopeOrderFormation.EndogenousOrder.decoupledAtTrace T) :=
    ScopeOrderFormation.EndogenousOrder.couplingPrefix_agree_before T T (Nat.le_refl T)
  have hYes : ScopeOrderFormation.EndogenousOrder.EternallyReciprocal
      ScopeOrderFormation.EndogenousOrder.eternallyCoupledTrace := fun _ => rfl
  have hNo : ¬ ScopeOrderFormation.EndogenousOrder.EternallyReciprocal
      (ScopeOrderFormation.EndogenousOrder.decoupledAtTrace T) := by
    intro hAll
    have hAtT : Nat.blt T T = true := hAll T
    exact Nat.lt_irrefl T ((Becoming.CoreHelpers.natBlt_true_iff (a := T) (b := T)).mp hAtT)
  refine ⟨fun refutes hSound =>
      Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
        ScopeOrderFormation.EndogenousOrder.couplingPrefix T hAgree hYes refutes hSound,
    fun cert hClosed =>
      (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
        (Agree := fun a b => ScopeOrderFormation.EndogenousOrder.couplingPrefix T a =
          ScopeOrderFormation.EndogenousOrder.couplingPrefix T b)
        hAgree hYes hNo cert hClosed).2.2⟩

/-- **Standalone Non-Degenerate `独 ⊭` (`stochastic_dynamics_evaluative_independence`):**
`StochasticThresholdHolds` is `Becoming.EvaluativeIndependence.Independent` of any evaluative
parameter `V`, is constructively satisfied at `superThresholdWitness`, and therefore NEVER entails
any normative target `Target : V → Prop` refuted by a rival `v₀`; in particular, it never entails
that an `IncreasingInOwn`-consistent policy ranks keeping the uncoupled one-way `.dweller` above
omitting it (`clearingDropDweller` vs `clearingCareDweller`). -/
theorem stochastic_dynamics_evaluative_independence {V : Type}
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    Becoming.EvaluativeIndependence.Independent
      (fun (cfg : StochasticOrderConfig Becoming.Clearing.Formation) (_ : V) =>
        StochasticThresholdHolds cfg) ∧
    ¬ (∀ (cfg' : StochasticOrderConfig Becoming.Clearing.Formation) (v' : V),
        StochasticThresholdHolds cfg' → Target v') ∧
    ¬ (∀ (cfg' : StochasticOrderConfig Becoming.Clearing.Formation)
        (P : FrontierB.RevealedPreferenceCore.ChoicePolicy
          (Becoming.Clearing.Formation → Bool)),
        StochasticThresholdHolds cfg' →
        Becoming.Weighting.IncreasingInOwn OpenFrontier.ConcernMorphogenesis.clearingItems
          OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
          (FrontierB.RevealedPreferenceCore.RevealedPref P) →
        FrontierB.RevealedPreferenceCore.RevealedPref P
          OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
          OpenFrontier.ConcernMorphogenesis.clearingAll) := by
  have hIndV : Becoming.EvaluativeIndependence.Independent
      (fun (cfg : StochasticOrderConfig Becoming.Clearing.Formation) (_ : V) =>
        StochasticThresholdHolds cfg) :=
    Becoming.EvaluativeIndependence.independent_of_dynamics StochasticThresholdHolds
  have hIndP : Becoming.EvaluativeIndependence.Independent
      (fun (cfg : StochasticOrderConfig Becoming.Clearing.Formation)
           (_ : FrontierB.RevealedPreferenceCore.ChoicePolicy
             (Becoming.Clearing.Formation → Bool)) =>
        StochasticThresholdHolds cfg) :=
    Becoming.EvaluativeIndependence.independent_of_dynamics StochasticThresholdHolds
  have hFailDrop : ¬ (Becoming.Weighting.IncreasingInOwn
        OpenFrontier.ConcernMorphogenesis.clearingItems
        OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
        (FrontierB.RevealedPreferenceCore.RevealedPref clearingDropDweller) →
      FrontierB.RevealedPreferenceCore.RevealedPref clearingDropDweller
        OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
        OpenFrontier.ConcernMorphogenesis.clearingAll) := by
    intro hImp
    have hInc := ScopeOrderFormation.EndogenousOrder.clearing_reserve_formation_witness.2.2.2.2.1
    exact ScopeOrderFormation.EndogenousOrder.clearing_reserve_formation_witness.2.2.2.2.2.2
      (hImp hInc)
  refine ⟨hIndV,
    hIndV.cannot_entail (v := v₀) superThresholdWitness_holds hRival,
    hIndP.cannot_entail (v := clearingDropDweller) superThresholdWitness_holds hFailDrop⟩

/-- **Deliverable 4 (`stochastic_threshold_boundary_separations`):**
Combines the standalone finite-prefix non-certification wall (`验 ⊭`, `FinitePrefixFirewall`) and
non-degenerate parametric evaluative independence (`独 ⊭`, `EvaluativeIndependence.Independent`). -/
theorem stochastic_threshold_boundary_separations (T : ℕ) {V : Type}
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    (∀ refutes : List Bool → Bool,
      (∀ tr, ScopeOrderFormation.EndogenousOrder.EternallyReciprocal tr →
        refutes (ScopeOrderFormation.EndogenousOrder.couplingPrefix T tr) = false) →
      refutes (ScopeOrderFormation.EndogenousOrder.couplingPrefix T
        (ScopeOrderFormation.EndogenousOrder.decoupledAtTrace T)) = false) ∧
    (Becoming.EvaluativeIndependence.Independent
        (fun (cfg : StochasticOrderConfig Becoming.Clearing.Formation) (_ : V) =>
          StochasticThresholdHolds cfg) ∧
      ¬ (∀ (cfg' : StochasticOrderConfig Becoming.Clearing.Formation) (v' : V),
          StochasticThresholdHolds cfg' → Target v')) := by
  have hPre := (stochastic_prefix_noncertification T).1
  have hInd := stochastic_dynamics_evaluative_independence Target hRival
  exact ⟨hPre, hInd.1, hInd.2.1⟩

end Item12ScopePhaseBoundary.StochasticOrderThreshold
