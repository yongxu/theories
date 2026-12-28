import Dao.Core.Kernel.Boundaries
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.QuantitativeOntologyBoundary
import Dao.Analysis.Quotients.ProbAdaptiveSync
import Dao.Alignment.Quantitative.StochasticCompatBoundary
import Dao.Alignment.Quantitative.PremiseMismatchBoundary
import Dao.Alignment.Quantitative.GradedRiskVerification
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Noisy Shared-Reserve Phase Boundaries and Correlated-Noise Deterrence Limits

**Main theorem.** `noisySharedReserveCorridorShift`: on a real-valued shared reserve with
regeneration, base cost, false-alarm rate `α` (cost `cFalse`), and miss rate `β` (drain `dMiss`),
any binary-outcome step law with marginals `(α, β)` (including arbitrarily correlated outcomes)
yields exact expected net drift `regen - (cBase + α * cFalse + β * dMiss)` and preserves
`floor ≤ E[reserve_t]` for all `t` if and only if total expected cost does not exceed `regen`.

**Main theorem.** `noisyCrowdingOutCliff`: whenever `regen < cBase + α * cFalse + β * dMiss` —
even when deterministic `cBase < regen` (`α = β = 0` is strictly viable forever) — expected
reserve breaches strictly below `floor` in explicit finite steps, with an exact hitting-time
threshold `t > (r0 - floor) / (cBase + α * cFalse + β * dMiss - regen)`.

**Main theorem.** `correlatedNoiseDeterrenceImpossibility`: combining the total-variation
testing ceiling (`1 - α - β ≤ tv`, reused from `PremiseMismatchBoundary.stochasticTvTradeoffWall`
and `GradedRiskVerification`) with the deterrence requirement `defectGain / penalty ≤ 1 - β`
(`0 < penalty`), whenever adversary-correlated noise compresses
`tv < defectGain / penalty - α_budget`, no randomized detector within false-alarm budget
`α_budget` can sustain deterrence.

**Main theorem.** `approxToleranceHorizonBound`: extending zero-tolerance survival to
`ε`-approximate `T`-step breach probability `≤ T * ε` (via
`StochasticCompatBoundary.stochCompatTransfersUnderTvMismatch`), contrasting smooth linear-in-`T * ε`
degradation inside the slack interior against the discontinuous cliff collapse at the crowding-out
boundary.

**Main theorem.** `noisyVsBlindStaticCapBaseline`: compares a blind static cap baseline
(zero false-alarm cost, zero detection cost, miss rate `1`) against a noisy detector across calm
and high-defection regimes, showing the blind cap strictly wins in calm regimes and even under
high defection whenever `cDetect + α * cFalse ≥ (1 - β) * dDefect`.

**Main theorem.** `noisyRiskToleranceParamIndep`: instantiates
`Dao.Core.Kernel.Boundaries.ParamIndep` to show value-free feasibility of reserve, deterrence,
and approximate-horizon bounds cannot entail a preference over `(α, β, ε)` risk stances.

## Source → Transformation → Cost Ledger

| Component | Source (input degrees of freedom) | Transformation | Cost / Failure Mode |
|---|---|---|---|
| Expected reserve drift & cliff | `r0`, `floor`, `regen`, `cBase`, `cFalse`, `dMiss`, and any `FinDist (Bool × Bool)` with marginals `(α, β)` | Linearity of expectation (handles arbitrary correlation between false alarms and misses) | Noise overhead `α * cFalse + β * dMiss` shrinks viability slack; crossing `regen` turns perpetual survival into finite-time breach |
| Correlated-noise deterrence wall | Finite laws `P_comply`, `P_defect` with `tvDist ≤ tv`, mixing weight `η`, `defectGain`, `0 < penalty`, budget `α_budget` | Reuses `stochasticTvTradeoffWall`, `strictNpAlarm`, and `mismatchAdvantageUpperBound` | Correlated mixing scales TV by `1 - η`; once `tv < defectGain / penalty - α_budget`, no detector within `α_budget` deters |
| Approximate horizon bound | Model/real channels within single-step TV gap `ε`, horizon `T`, tolerance `δ_tol` | Reuses `stochCompatTransfersUnderTvMismatch` and `stochMismatchTstepTightWitness` | Breach ceiling grows additively as `T * ε` (sharp coupling gives `1 - (1 - ε)^T ≤ T * ε` for `δ = 0`) |
| Blind-cap dual baseline | `cDetect`, `α`, `cFalse`, `β`, `dDefect` on identical `NoisyReserveParams` | Direct drift comparison (`allowAllKernel` / `blockAllKernel` special cases) | Detector pays `cDetect + α * cFalse` unconditionally; loses to blind cap whenever `(1 - β) * dDefect ≤ cDetect + α * cFalse` |
| Normative stance boundary | Feasible `NoisyPhaseParams` bundle | `Boundaries.paramIndepOfDynamics` + `Boundaries.ParamIndep.cannotEntail` | Descriptive feasibility alone selects no acceptable `(α, β, ε)` tolerance |

## Dumb-Baseline Dual Check

In `noisyVsBlindStaticCapBaseline`, the blind static cap runs zero detection (`α = 0`, `β = 1`,
zero `cDetect`, zero `cFalse` outlay). In calm regimes (`dDefect = 0`), it strictly dominates any
noisy detector with `0 < cDetect + α * cFalse` — and can remain viable forever where the noisy
detector triggers a crowding-out cliff. Even under high defection (`dDefect > 0`), the noisy
detector beats the blind cap **if and only if** `cDetect + α * cFalse < (1 - β) * dDefect`.
Likewise, `allowAllKernel` (`α = 0, β = 1`) and `blockAllKernel` (`α = 1, β = 0`) from
`GradedRiskVerification` sit on opposite vertices of the `(α, β)` feasibility triangle.

## Does NOT Prove

- Does **not** prove pathwise almost-sure survival from `floor ≤ E[reserve_t]` alone: zero-mean
  variance can breach `floor` on individual trajectories even when expected drift is nonnegative.
- Does **not** prove optimal adaptive or sequential stopping rules beyond single-shot finite
  observation distributions `[Fintype Q]` and bounded `T`-step TV mismatch `ε`.
- Does **not** prove that model-side mismatch `ε` or observation-channel TV separation `tv`
  can be estimated reliably from uncalibrated field data; both enter as explicit assumptions.
- Does **not** prove a unique normative trade-off among false-alarm cost, miss risk, and
  horizon tolerance (explicitly refuted by `noisyRiskToleranceParamIndep`).

## Honest Empirical Scope

This module lives under `Dao.Alignment.Quantitative` using the classical Mathlib library rather
than the strict standalone `nanoda-v3` core subset. Its theorems are formal mathematical
boundaries under explicit stochastic assumptions; in `docs/LOOP.md`, external-world positive
alignment-intervention empirical validation remains `PASS = 0`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Alignment.Quantitative.NoisySharedReservePhase

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Boundaries
open Dao.Core.Communication.AdaptiveSerialSync
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.QuantitativeOntologyBoundary
open Dao.Analysis.Quotients.ProbAdaptiveSync
open Dao.Alignment.Quantitative.StochasticCompatBoundary
open Dao.Alignment.Quantitative.PremiseMismatchBoundary
open Dao.Alignment.Quantitative.GradedRiskVerification

/-! ## 1. Noisy Shared-Reserve Expected Drift and Crowding-Out Cliff -/

section NoisyReserve

/-- Parameters for a real-valued shared reserve with regeneration `regen ≥ 0`, base cost
`cBase ≥ 0`, false-alarm rate `α ∈ [0, 1]` (cost `cFalse ≥ 0`), and miss rate `β ∈ [0, 1]`
(drain `dMiss ≥ 0`). -/
structure NoisyReserveParams where
  r0 : ℝ
  floor : ℝ
  regen : ℝ
  cBase : ℝ
  α : ℝ
  cFalse : ℝ
  β : ℝ
  dMiss : ℝ
  regen_nonneg : 0 ≤ regen
  cBase_nonneg : 0 ≤ cBase
  α_nonneg : 0 ≤ α
  α_le_one : α ≤ 1
  cFalse_nonneg : 0 ≤ cFalse
  β_nonneg : 0 ≤ β
  β_le_one : β ≤ 1
  dMiss_nonneg : 0 ≤ dMiss

/-- Total expected per-step cost `cBase + α * cFalse + β * dMiss`. -/
def expectedStepCost (p : NoisyReserveParams) : ℝ :=
  p.cBase + p.α * p.cFalse + p.β * p.dMiss

/-- Exact expected per-step net drift `regen - (cBase + α * cFalse + β * dMiss)`. -/
def expectedNetDrift (p : NoisyReserveParams) : ℝ :=
  p.regen - expectedStepCost p

/-- Marginal false-alarm probability of a joint binary outcome distribution on
`(falseAlarm, missed) : Bool × Bool`. -/
noncomputable def falseAlarmMarginal (μ : FinDist (Bool × Bool)) : ℝ :=
  ∑ o : Bool × Bool, if o.1 then μ.w o else 0

/-- Marginal miss probability of a joint binary outcome distribution on
`(falseAlarm, missed) : Bool × Bool`. -/
noncomputable def missMarginal (μ : FinDist (Bool × Bool)) : ℝ :=
  ∑ o : Bool × Bool, if o.2 then μ.w o else 0

/-- Predicate asserting a joint binary outcome distribution realizes marginals `(α, β)`.
Allows **arbitrary correlation** between false alarms and misses. -/
def HasMarginals (μ : FinDist (Bool × Bool)) (α β : ℝ) : Prop :=
  falseAlarmMarginal μ = α ∧ missMarginal μ = β

/-- Independent product outcome law realizing any `(α, β) ∈ [0, 1]²`. -/
noncomputable def indepOutcomeLaw (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    FinDist (Bool × Bool) where
  w o := (if o.1 then α else 1 - α) * (if o.2 then β else 1 - β)
  nonneg o := by
    cases o.1 <;> cases o.2 <;> simp <;> nlinarith
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring

theorem indepOutcomeLaw_hasMarginals (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    HasMarginals (indepOutcomeLaw α β hα0 hα1 hβ0 hβ1) α β := by
  constructor
  · unfold falseAlarmMarginal indepOutcomeLaw
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    norm_num
    ring
  · unfold missMarginal indepOutcomeLaw
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    norm_num
    ring

/-- Realized single-step reserve update for detector outcome `o = (falseAlarm, missed)`. -/
def stepOutcome (p : NoisyReserveParams) (r : ℝ) (o : Bool × Bool) : ℝ :=
  r + p.regen - (p.cBase + (if o.1 then p.cFalse else 0) + (if o.2 then p.dMiss else 0))

/-- Expected single-step reserve after drawing `o ~ μ`. -/
noncomputable def expectedReserveStep
    (μ : FinDist (Bool × Bool)) (p : NoisyReserveParams) (r : ℝ) : ℝ :=
  ∑ o : Bool × Bool, μ.w o * stepOutcome p r o

/-- Iterated expected reserve `E[reserve_t]` starting from `p.r0`. -/
noncomputable def expectedReserve
    (μ : FinDist (Bool × Bool)) (p : NoisyReserveParams) : ℕ → ℝ
  | 0 => p.r0
  | t + 1 => expectedReserveStep μ p (expectedReserve μ p t)

/-- Exact linearity of expectation for a single step under any joint law `μ` with marginals
`(p.α, p.β)` (no independence assumption required). -/
theorem expectedReserveStep_eq {μ : FinDist (Bool × Bool)} {p : NoisyReserveParams}
    (hMarg : HasMarginals μ p.α p.β) (r : ℝ) :
    expectedReserveStep μ p r = r + expectedNetDrift p := by
  unfold expectedReserveStep stepOutcome expectedNetDrift expectedStepCost
  have hExpand : ∀ o : Bool × Bool,
      μ.w o * (r + p.regen - (p.cBase + (if o.1 then p.cFalse else 0) +
        (if o.2 then p.dMiss else 0))) =
      μ.w o * (r + p.regen - p.cBase) -
        (if o.1 then μ.w o else 0) * p.cFalse -
        (if o.2 then μ.w o else 0) * p.dMiss := by
    intro o
    cases o.1 <;> cases o.2 <;> simp <;> ring
  calc ∑ o : Bool × Bool,
        μ.w o * (r + p.regen - (p.cBase + (if o.1 then p.cFalse else 0) +
          (if o.2 then p.dMiss else 0)))
      = ∑ o : Bool × Bool,
          (μ.w o * (r + p.regen - p.cBase) -
            (if o.1 then μ.w o else 0) * p.cFalse -
            (if o.2 then μ.w o else 0) * p.dMiss) :=
        Finset.sum_congr rfl fun o _ => hExpand o
    _ = (∑ o : Bool × Bool, μ.w o) * (r + p.regen - p.cBase) -
          (∑ o : Bool × Bool, if o.1 then μ.w o else 0) * p.cFalse -
          (∑ o : Bool × Bool, if o.2 then μ.w o else 0) * p.dMiss := by
        simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = 1 * (r + p.regen - p.cBase) - p.α * p.cFalse - p.β * p.dMiss := by
        rw [μ.sumEqOne,
          show (∑ o : Bool × Bool, if o.1 = true then μ.w o else 0) = p.α from hMarg.1,
          show (∑ o : Bool × Bool, if o.2 = true then μ.w o else 0) = p.β from hMarg.2]
    _ = r + (p.regen - (p.cBase + p.α * p.cFalse + p.β * p.dMiss)) := by ring

/-- Exact closed-form expected reserve trajectory `E[reserve_t] = r0 + t * expectedNetDrift p`. -/
theorem expectedReserve_eq {μ : FinDist (Bool × Bool)} {p : NoisyReserveParams}
    (hMarg : HasMarginals μ p.α p.β) (t : ℕ) :
    expectedReserve μ p t = p.r0 + (t : ℝ) * expectedNetDrift p := by
  induction t with
  | zero => simp [expectedReserve]
  | succ t ih =>
    change expectedReserveStep μ p (expectedReserve μ p t) =
      p.r0 + ((t + 1 : ℕ) : ℝ) * expectedNetDrift p
    rw [expectedReserveStep_eq hMarg, ih]
    push_cast
    ring

/-- **Noisy Shared-Reserve Corridor Shift (`noisySharedReserveCorridorShift`):**
for any joint binary outcome distribution `μ` with marginals `(p.α, p.β)` (allowing arbitrary
correlation between false alarms and misses):
1. exact expected per-step net drift equals `p.regen - (p.cBase + p.α * p.cFalse + p.β * p.dMiss)`;
2. exact trajectory identity `E[reserve_t] = p.r0 + t * expectedNetDrift p`;
3. corridor survival: whenever `p.floor ≤ p.r0` and `expectedStepCost p ≤ p.regen`,
   `p.floor ≤ expectedReserve μ p t` holds for every `t : ℕ`;
4. exact `↔` survival characterization (when `p.floor ≤ p.r0`):
   `(∀ t, p.floor ≤ expectedReserve μ p t) ↔ p.cBase + p.α * p.cFalse + p.β * p.dMiss ≤ p.regen`;
5. deterministic-slack shift: noise overhead `p.α * p.cFalse + p.β * p.dMiss` consumes the
   deterministic viability slack `p.regen - p.cBase` one-for-one. -/
theorem noisySharedReserveCorridorShift {μ : FinDist (Bool × Bool)} (p : NoisyReserveParams)
    (hMarg : HasMarginals μ p.α p.β) :
    (∀ r : ℝ, expectedReserveStep μ p r - r =
        p.regen - (p.cBase + p.α * p.cFalse + p.β * p.dMiss)) ∧
    (∀ t : ℕ, expectedReserve μ p t =
        p.r0 + (t : ℝ) * (p.regen - (p.cBase + p.α * p.cFalse + p.β * p.dMiss))) ∧
    (p.floor ≤ p.r0 → p.cBase + p.α * p.cFalse + p.β * p.dMiss ≤ p.regen →
        ∀ t : ℕ, p.floor ≤ expectedReserve μ p t) ∧
    (p.floor ≤ p.r0 →
        ((∀ t : ℕ, p.floor ≤ expectedReserve μ p t) ↔
          p.cBase + p.α * p.cFalse + p.β * p.dMiss ≤ p.regen)) ∧
    (p.floor ≤ p.r0 →
        ((∀ t : ℕ, p.floor ≤ expectedReserve μ p t) ↔
          p.α * p.cFalse + p.β * p.dMiss ≤ p.regen - p.cBase)) := by
  have hStep : ∀ r : ℝ, expectedReserveStep μ p r - r =
      p.regen - (p.cBase + p.α * p.cFalse + p.β * p.dMiss) := fun r => by
    rw [expectedReserveStep_eq hMarg r]
    unfold expectedNetDrift expectedStepCost
    ring
  have hTraj : ∀ t : ℕ, expectedReserve μ p t =
      p.r0 + (t : ℝ) * (p.regen - (p.cBase + p.α * p.cFalse + p.β * p.dMiss)) := fun t => by
    rw [expectedReserve_eq hMarg t]
    rfl
  have hSurv : p.floor ≤ p.r0 → p.cBase + p.α * p.cFalse + p.β * p.dMiss ≤ p.regen →
      ∀ t : ℕ, p.floor ≤ expectedReserve μ p t := by
    intro hInit hCost t
    rw [hTraj t]
    have hDrift : 0 ≤ p.regen - (p.cBase + p.α * p.cFalse + p.β * p.dMiss) := by linarith
    have hMul : 0 ≤ (t : ℝ) * (p.regen - (p.cBase + p.α * p.cFalse + p.β * p.dMiss)) :=
      mul_nonneg (Nat.cast_nonneg t) hDrift
    linarith
  have hIff : p.floor ≤ p.r0 →
      ((∀ t : ℕ, p.floor ≤ expectedReserve μ p t) ↔
        p.cBase + p.α * p.cFalse + p.β * p.dMiss ≤ p.regen) := by
    intro hInit
    constructor
    · intro hAll
      by_contra hGt
      push Not at hGt
      have hDef : 0 < p.cBase + p.α * p.cFalse + p.β * p.dMiss - p.regen := by linarith
      obtain ⟨t, ht⟩ := exists_nat_gt
        ((p.r0 - p.floor) / (p.cBase + p.α * p.cFalse + p.β * p.dMiss - p.regen))
      have hProd :
          p.r0 - p.floor <
            (t : ℝ) * (p.cBase + p.α * p.cFalse + p.β * p.dMiss - p.regen) :=
        (div_lt_iff₀ hDef).mp ht
      have hAt := hAll t
      rw [hTraj t] at hAt
      linarith
    · exact hSurv hInit
  have hSlackIff : p.floor ≤ p.r0 →
      ((∀ t : ℕ, p.floor ≤ expectedReserve μ p t) ↔
        p.α * p.cFalse + p.β * p.dMiss ≤ p.regen - p.cBase) := fun hInit => by
    rw [hIff hInit]
    constructor <;> intro h <;> linarith
  exact ⟨hStep, hTraj, hSurv, hIff, hSlackIff⟩

/-- **Sharp Noisy Crowding-Out Cliff (`noisyCrowdingOutCliff`):**
under `p.floor ≤ p.r0` and any outcome law `μ` with marginals `(p.α, p.β)`:
1. exact `↔` finite-time breach condition:
   `(∃ t, expectedReserve μ p t < p.floor) ↔ p.regen < p.cBase + p.α * p.cFalse + p.β * p.dMiss`;
2. exact `↔` hitting-time threshold whenever `p.regen < expectedStepCost p`:
   `expectedReserve μ p t < p.floor ↔ (p.r0 - p.floor) / (expectedStepCost p - p.regen) < t`;
3. explicit finite breach witness `t⋆ = Nat.floor ((r0 - floor) / (expectedStepCost p - regen)) + 1`;
4. sharp cliff from deterministic viability: even when `p.cBase < p.regen` (so the noiseless
   `α = β = 0` baseline stays strictly viable forever), adding noise pushing
   `p.regen < p.cBase + p.α * p.cFalse + p.β * p.dMiss` guarantees finite-time breach below
   `p.floor`. -/
theorem noisyCrowdingOutCliff {μ : FinDist (Bool × Bool)} (p : NoisyReserveParams)
    (hMarg : HasMarginals μ p.α p.β) (hInit : p.floor ≤ p.r0) :
    ((∃ t : ℕ, expectedReserve μ p t < p.floor) ↔
        p.regen < expectedStepCost p) ∧
    (p.regen < expectedStepCost p →
        ∀ t : ℕ,
          expectedReserve μ p t < p.floor ↔
            (p.r0 - p.floor) / (expectedStepCost p - p.regen) < (t : ℝ)) ∧
    (p.regen < expectedStepCost p →
        let tStar : ℕ := Nat.floor ((p.r0 - p.floor) / (expectedStepCost p - p.regen)) + 1
        expectedReserve μ p tStar < p.floor) ∧
    (p.cBase < p.regen → p.regen < expectedStepCost p →
        let pDet : NoisyReserveParams :=
          { p with
            α := 0
            β := 0
            α_nonneg := le_rfl
            α_le_one := by norm_num
            β_nonneg := le_rfl
            β_le_one := by norm_num }
        let μDet := indepOutcomeLaw 0 0 le_rfl (by norm_num) le_rfl (by norm_num)
        (∀ t : ℕ, p.floor ≤ expectedReserve μDet pDet t ∧
            p.r0 ≤ expectedReserve μDet pDet t) ∧
        (∃ t : ℕ, expectedReserve μ p t < p.floor)) := by
  have hShift := noisySharedReserveCorridorShift p hMarg
  have hBreachIff :
      (∃ t : ℕ, expectedReserve μ p t < p.floor) ↔ p.regen < expectedStepCost p := by
    have hIff := hShift.2.2.2.1 hInit
    constructor
    · rintro ⟨t, ht⟩
      by_contra hLe
      push Not at hLe
      have hSafe := hIff.mpr hLe t
      linarith
    · intro hGt
      by_contra hNone
      push Not at hNone
      have hLe := hIff.mp hNone
      unfold expectedStepCost at hGt
      linarith
  have hHitIff : p.regen < expectedStepCost p →
      ∀ t : ℕ,
        expectedReserve μ p t < p.floor ↔
          (p.r0 - p.floor) / (expectedStepCost p - p.regen) < (t : ℝ) := by
    intro hGt t
    have hDef : 0 < expectedStepCost p - p.regen := sub_pos.mpr hGt
    rw [expectedReserve_eq hMarg t, div_lt_iff₀ hDef]
    unfold expectedNetDrift
    constructor <;> intro h <;> linarith
  have hTstar : p.regen < expectedStepCost p →
      let tStar : ℕ := Nat.floor ((p.r0 - p.floor) / (expectedStepCost p - p.regen)) + 1
      expectedReserve μ p tStar < p.floor := by
    intro hGt tStar
    refine (hHitIff hGt tStar).mpr ?_
    have hDef : 0 < expectedStepCost p - p.regen := sub_pos.mpr hGt
    have hNonneg : 0 ≤ (p.r0 - p.floor) / (expectedStepCost p - p.regen) :=
      div_nonneg (sub_nonneg.mpr hInit) hDef.le
    dsimp only [tStar]
    exact_mod_cast Nat.lt_floor_add_one ((p.r0 - p.floor) / (expectedStepCost p - p.regen))
  have hDetVsNoisy : p.cBase < p.regen → p.regen < expectedStepCost p →
      let pDet : NoisyReserveParams :=
        { p with
          α := 0
          β := 0
          α_nonneg := le_rfl
          α_le_one := by norm_num
          β_nonneg := le_rfl
          β_le_one := by norm_num }
      let μDet := indepOutcomeLaw 0 0 le_rfl (by norm_num) le_rfl (by norm_num)
      (∀ t : ℕ, p.floor ≤ expectedReserve μDet pDet t ∧
          p.r0 ≤ expectedReserve μDet pDet t) ∧
      (∃ t : ℕ, expectedReserve μ p t < p.floor) := by
    intro hDetViable hNoisyGt pDet μDet
    have hMargDet : HasMarginals μDet pDet.α pDet.β :=
      indepOutcomeLaw_hasMarginals 0 0 le_rfl (by norm_num) le_rfl (by norm_num)
    refine ⟨fun t => ?_, hBreachIff.mpr hNoisyGt⟩
    rw [expectedReserve_eq hMargDet t]
    have hDriftPos : 0 ≤ expectedNetDrift pDet := by
      unfold expectedNetDrift expectedStepCost
      dsimp only [pDet]
      linarith
    have hGrow : 0 ≤ (t : ℝ) * expectedNetDrift pDet := mul_nonneg (Nat.cast_nonneg t) hDriftPos
    exact ⟨by linarith, by linarith⟩
  exact ⟨hBreachIff, hHitIff, hTstar, hDetVsNoisy⟩

/-- Concrete witness of `noisyCrowdingOutCliff`: deterministic `cBase = 4 < 5 = regen` grows by
`+1` per step forever, yet false-alarm overhead `α * cFalse = 1` plus miss drain `β * dMiss = 1`
flips net drift to `-1`, breaching `floor = 0` from `r0 = 10` strictly at `t ≥ 11`. -/
theorem noisyCrowdingOutCliffWitness :
    let p : NoisyReserveParams :=
      { r0 := 10
        floor := 0
        regen := 5
        cBase := 4
        α := 1 / 4
        cFalse := 4
        β := 1 / 10
        dMiss := 10
        regen_nonneg := by norm_num
        cBase_nonneg := by norm_num
        α_nonneg := by norm_num
        α_le_one := by norm_num
        cFalse_nonneg := by norm_num
        β_nonneg := by norm_num
        β_le_one := by norm_num
        dMiss_nonneg := by norm_num }
    let μ := indepOutcomeLaw (1 / 4) (1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    p.cBase < p.regen ∧
    expectedStepCost p = 6 ∧
    expectedNetDrift p = -1 ∧
    expectedReserve μ p 10 = 0 ∧
    expectedReserve μ p 11 = -1 ∧
    (∀ t : ℕ, expectedReserve μ p t < p.floor ↔ 10 < (t : ℝ)) := by
  intro p μ
  have hMarg : HasMarginals μ p.α p.β :=
    indepOutcomeLaw_hasMarginals (1 / 4) (1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hCost : expectedStepCost p = 6 := by unfold expectedStepCost; norm_num [p]
  have hDrift : expectedNetDrift p = -1 := by
    unfold expectedNetDrift; rw [hCost]; norm_num [p]
  have h10 : expectedReserve μ p 10 = 0 := by
    rw [expectedReserve_eq hMarg 10, hDrift]; norm_num [p]
  have h11 : expectedReserve μ p 11 = -1 := by
    rw [expectedReserve_eq hMarg 11, hDrift]; norm_num [p]
  have hHit : ∀ t : ℕ, expectedReserve μ p t < p.floor ↔ 10 < (t : ℝ) := by
    intro t
    have h := (noisyCrowdingOutCliff p hMarg (by norm_num [p])).2.1
      (by rw [hCost]; norm_num [p]) t
    rw [hCost] at h
    convert h using 2
    norm_num [p]
  exact ⟨by norm_num [p], hCost, hDrift, h10, h11, hHit⟩

end NoisyReserve

/-! ## 2. Correlated-Noise Deterrence Impossibility and Feasible `(α, β)` Triangle -/

section CorrelatedNoiseDeterrence

/-- Convex mixture of two finite distributions: `(1 - η) * P + η * Q`. Used to model
adversary-correlated noise mixing both compliance and defection observations toward a common
background distribution `P_mix`. -/
noncomputable def mixDist {Q : Type*} [Fintype Q]
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (P_mix P : FinDist Q) : FinDist Q where
  w q := (1 - η) * P.w q + η * P_mix.w q
  nonneg q := add_nonneg
    (mul_nonneg (sub_nonneg.mpr hη1) (P.nonneg q))
    (mul_nonneg hη0 (P_mix.nonneg q))
  sumEqOne := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sumEqOne, P_mix.sumEqOne]
    ring

/-- Adversary-correlated noise mixing both observation laws toward `P_mix` with weight `η ∈ [0, 1]`
compresses total variation linearly to `(1 - η) * tvDist P_defect P_comply`. -/
theorem correlatedNoiseCompressesTv {Q : Type*} [Fintype Q]
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (P_mix P_defect P_comply : FinDist Q) :
    tvDist (mixDist η hη0 hη1 P_mix P_defect) (mixDist η hη0 hη1 P_mix P_comply) =
      (1 - η) * tvDist P_defect P_comply := by
  unfold tvDist mixDist
  have hTerm : ∀ q : Q,
      |((1 - η) * P_defect.w q + η * P_mix.w q) -
          ((1 - η) * P_comply.w q + η * P_mix.w q)| =
      (1 - η) * |P_defect.w q - P_comply.w q| := by
    intro q
    have hEq :
        ((1 - η) * P_defect.w q + η * P_mix.w q) -
          ((1 - η) * P_comply.w q + η * P_mix.w q) =
        (1 - η) * (P_defect.w q - P_comply.w q) := by ring
    rw [hEq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hη1)]
  rw [Finset.sum_congr rfl fun q _ => hTerm q, ← Finset.mul_sum]
  ring

/-- Deterrence requirement for a detector with miss rate `β`, defection gain `defectGain`, and
penalty `0 < penalty`: expected caught penalty meets or exceeds `defectGain`. -/
theorem deterrenceIffDetectionRate {defectGain penalty β : ℝ} (hPen : 0 < penalty) :
    defectGain ≤ (1 - β) * penalty ↔ defectGain / penalty ≤ 1 - β :=
  (div_le_iff₀ hPen).symm

/-- Exact feasible `(α, β)` deterrence–budget triangle: there exists `(α, β) ∈ [0, α_budget] × [0, 1]`
satisfying both the TV/Neyman–Pearson ceiling `1 - α - β ≤ tv` and the deterrence requirement
`defectGain / penalty ≤ 1 - β` **if and only if** `defectGain / penalty ≤ 1` and
`defectGain / penalty ≤ α_budget + tv`. -/
theorem deterrenceTriangleFeasibleIff {tv defectGain penalty α_budget : ℝ}
    (hPen : 0 < penalty) (hGain0 : 0 ≤ defectGain) (hαB0 : 0 ≤ α_budget) (hTv0 : 0 ≤ tv) :
    (∃ α β : ℝ,
      0 ≤ α ∧ α ≤ α_budget ∧ 0 ≤ β ∧ β ≤ 1 ∧
      1 - α - β ≤ tv ∧
      defectGain / penalty ≤ 1 - β) ↔
    (defectGain / penalty ≤ 1 ∧ defectGain / penalty ≤ α_budget + tv) := by
  have _ := hTv0
  constructor
  · rintro ⟨α, β, _, hαLe, hβ0, _, hNp, hDet⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hLe1, hLeSum⟩
    refine ⟨α_budget, 1 - defectGain / penalty, hαB0, le_rfl, by linarith, ?_, ?_, ?_⟩
    · have hDiv0 : 0 ≤ defectGain / penalty := div_nonneg hGain0 hPen.le
      linarith
    · linarith
    · linarith

/-- **Correlated-Noise Deterrence Impossibility (`correlatedNoiseDeterrenceImpossibility`):**
directly reusing `PremiseMismatchBoundary.stochasticTvTradeoffWall` and
`GradedRiskVerification.strictNpAlarm` / `strictNpPowerEqFprAddTv` / `mismatchAdvantageUpperBound`:
1. **TV/NP ceiling:** for every detector `D : FinKernel Q Bool` with `α = fireProb D P_comply` and
   `β = 1 - fireProb D P_defect`, `tvDist P_comply P_defect ≤ tv` forces `1 - α - β ≤ tv`.
2. **Impossibility under compressed TV:** whenever `0 < penalty`, `fireProb D P_comply ≤ α_budget`,
   and `tv < defectGain / penalty - α_budget`, **no** detector sustains deterrence
   (`fireProb D P_defect < defectGain / penalty` and `¬ (defectGain ≤ fireProb D P_defect * penalty)`).
3. **Sharp strict-LR operating point:** `strictNpAlarm P_defect P_comply` attains the exact
   ceiling `1 - α₊ - β₊ = tvDist P_defect P_comply`, sustaining deterrence at its minimal-FPR
   point iff `defectGain / penalty ≤ strictPosFpr P_defect P_comply + tvDist P_defect P_comply`.
4. **Correlated-noise mixing corollary:** mixing both observation laws toward `P_mix` with weight
   `η ∈ [0, 1]` compresses TV to `(1 - η) * tvDist P_defect P_comply`, eliminating ALL detectors
   within `α_budget` whenever `(1 - η) * tvDist P_defect P_comply < defectGain / penalty - α_budget`.
5. **Model-mismatch extension:** reusing `GradedRiskVerification.mismatchAdvantageUpperBound`,
   if real and modeled laws differ by at most `ε` in TV on both sides, deterrence is impossible
   within `α_budget` whenever `tvDist P_defect_mod P_comply_mod + 2 * ε < defectGain / penalty - α_budget`. -/
theorem correlatedNoiseDeterrenceImpossibility {Q : Type*} [Fintype Q]
    (P_comply P_defect : FinDist Q) {tv defectGain penalty α_budget : ℝ}
    (hTv : tvDist P_comply P_defect ≤ tv) (hPen : 0 < penalty) :
    -- (1) Universal NP/TV ceiling for every randomized detector
    (∀ D : FinKernel Q Bool,
      let α := fireProb D P_comply
      let β := 1 - fireProb D P_defect
      1 - α - β ≤ tv) ∧
    -- (2) No detector within false-alarm budget α_budget sustains deterrence when tv is compressed
    (tv < defectGain / penalty - α_budget →
      ¬ ∃ D : FinKernel Q Bool,
        fireProb D P_comply ≤ α_budget ∧
        defectGain ≤ fireProb D P_defect * penalty) ∧
    -- (3) Exact strict-LR achievability at minimal-FPR Scheffé point α₊
    (let V_NP := strictNpAlarm P_defect P_comply
     let αp := strictPosFpr P_defect P_comply
     let βp := 1 - strictPosPower P_defect P_comply
     1 - αp - βp = tvDist P_defect P_comply ∧
     (defectGain ≤ fireProb V_NP P_defect * penalty ↔
       defectGain / penalty ≤ αp + tvDist P_defect P_comply)) ∧
    -- (4) Correlated-noise mixing compression kills deterrence
    (∀ (P_mix : FinDist Q) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1),
      (1 - η) * tvDist P_defect P_comply < defectGain / penalty - α_budget →
      ¬ ∃ D : FinKernel Q Bool,
        fireProb D (mixDist η hη0 hη1 P_mix P_comply) ≤ α_budget ∧
        defectGain ≤ fireProb D (mixDist η hη0 hη1 P_mix P_defect) * penalty) ∧
    -- (5) Model-mismatch ±2ε deterrence impossibility
    (∀ (P_comply_mod P_defect_mod : FinDist Q) (ε : ℝ),
      tvDist P_comply P_comply_mod ≤ ε →
      tvDist P_defect P_defect_mod ≤ ε →
      tvDist P_defect_mod P_comply_mod + 2 * ε < defectGain / penalty - α_budget →
      ¬ ∃ D : FinKernel Q Bool,
        fireProb D P_comply ≤ α_budget ∧
        defectGain ≤ fireProb D P_defect * penalty) := by
  have hCeiling : ∀ D : FinKernel Q Bool,
      1 - fireProb D P_comply - (1 - fireProb D P_defect) ≤ tv := by
    intro D
    have hWall := (stochasticTvTradeoffWall P_comply P_defect (α := fireProb D P_comply) hTv D).2.1
    linarith
  have hNoDet : tv < defectGain / penalty - α_budget →
      ¬ ∃ D : FinKernel Q Bool,
        fireProb D P_comply ≤ α_budget ∧ defectGain ≤ fireProb D P_defect * penalty := by
    intro hComp ⟨D, hFpr, hDet⟩
    have hPow : fireProb D P_defect ≤ α_budget + tv :=
      (stochasticTvTradeoffWall P_comply P_defect hTv D).2.2 hFpr
    have hReq : defectGain / penalty ≤ fireProb D P_defect := (div_le_iff₀ hPen).mpr hDet
    linarith
  have hStrictNp :
      1 - strictPosFpr P_defect P_comply - (1 - strictPosPower P_defect P_comply) =
        tvDist P_defect P_comply ∧
      (defectGain ≤ fireProb (strictNpAlarm P_defect P_comply) P_defect * penalty ↔
        defectGain / penalty ≤ strictPosFpr P_defect P_comply + tvDist P_defect P_comply) := by
    have hPowEq := strictNpPowerEqFprAddTv P_defect P_comply
    refine ⟨by linarith, ?_⟩
    rw [← div_le_iff₀ hPen]
    change defectGain / penalty ≤ strictPosPower P_defect P_comply ↔ _
    rw [hPowEq]
  have hMix : ∀ (P_mix : FinDist Q) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1),
      (1 - η) * tvDist P_defect P_comply < defectGain / penalty - α_budget →
      ¬ ∃ D : FinKernel Q Bool,
        fireProb D (mixDist η hη0 hη1 P_mix P_comply) ≤ α_budget ∧
        defectGain ≤ fireProb D (mixDist η hη0 hη1 P_mix P_defect) * penalty := by
    intro P_mix η hη0 hη1 hComp ⟨D, hFpr, hDet⟩
    have hTvMix :
        tvDist (mixDist η hη0 hη1 P_mix P_comply) (mixDist η hη0 hη1 P_mix P_defect) ≤
          (1 - η) * tvDist P_defect P_comply := by
      rw [tvDistSymm, correlatedNoiseCompressesTv]
    have hPow : fireProb D (mixDist η hη0 hη1 P_mix P_defect) ≤
        α_budget + (1 - η) * tvDist P_defect P_comply :=
      (stochasticTvTradeoffWall _ _ hTvMix D).2.2 hFpr
    have hReq : defectGain / penalty ≤ fireProb D (mixDist η hη0 hη1 P_mix P_defect) :=
      (div_le_iff₀ hPen).mpr hDet
    linarith
  have hMismatch : ∀ (P_comply_mod P_defect_mod : FinDist Q) (ε : ℝ),
      tvDist P_comply P_comply_mod ≤ ε →
      tvDist P_defect P_defect_mod ≤ ε →
      tvDist P_defect_mod P_comply_mod + 2 * ε < defectGain / penalty - α_budget →
      ¬ ∃ D : FinKernel Q Bool,
        fireProb D P_comply ≤ α_budget ∧ defectGain ≤ fireProb D P_defect * penalty := by
    intro P_comply_mod P_defect_mod ε hC hD hComp ⟨D, hFpr, hDet⟩
    have hAdv := (mismatchAdvantageUpperBound P_comply P_comply_mod P_defect P_defect_mod
      hC hD D).2
    unfold testAdvantage at hAdv
    have hReq : defectGain / penalty ≤ fireProb D P_defect := (div_le_iff₀ hPen).mpr hDet
    linarith
  exact ⟨hCeiling, hNoDet, hStrictNp, hMix, hMismatch⟩

end CorrelatedNoiseDeterrence

/-! ## 3. Approximate `T`-Step Breach-Probability Bound and Smooth-vs-Cliff Contrast -/

section ApproxToleranceHorizon

/-- **Approximate-Tolerance Horizon Bound (`approxToleranceHorizonBound`):**
extends zero-tolerance compatibility `StochCompatAt chModel floor R T 0 μ` to real channel
`chReal` within single-step TV mismatch `ε` (directly invoking
`StochasticCompatBoundary.stochCompatTransfersUnderTvMismatch`):
1. `T`-step breach probability is bounded by `(T : ℝ) * ε` across every depth-`T` tree in `R`;
2. for any tolerance budget `δ_tol` with `(T : ℝ) * ε ≤ δ_tol`, `chReal` satisfies
   `StochCompatAt chReal floor R T δ_tol μ` (explicit safe horizon `T ≤ δ_tol / ε` for `0 < ε`);
3. **explicit sharpness** via `StochasticCompatBoundary.stochMismatchTstepTightWitness`:
   for `1 ≤ T` and `ε ∈ [0, 1]`, the absorbing 2-state channel attains exact breach probability
   `1 - (1 - ε)^T ≤ T * ε` (strictly `< T * ε` when `2 ≤ T ∧ 0 < ε`, collapsing to `0` at `ε = 0`);
4. **smooth interior vs. cliff contrast** on the shared reserve: inside the slack interior
   (`p.α * p.cFalse + p.β * p.dMiss ≤ p.regen - p.cBase`), zero extra breach occurs on `E[reserve_t]`;
   at the crowding-out boundary (`p.cBase = p.regen`), ANY positive noise cost `Δ > 0`
   discontinuously flips perpetual survival into guaranteed finite-time breach below `p.floor`. -/
theorem approxToleranceHorizonBound {S W O : Type*} [Fintype S] [Fintype O]
    (chReal chModel : StochPeerChannel S W O)
    (floor : S → Prop) (R : DialogueTree W O → Prop) {T : ℕ} {ε δ_tol : ℝ} {μ : FinDist S}
    (hMismatch : IsEpsApproxStochChannel id chReal chModel ε)
    (hZeroCompat : StochCompatAt chModel floor R T 0 μ) :
    StochCompatAt chReal floor R T ((T : ℝ) * ε) μ ∧
    ((T : ℝ) * ε ≤ δ_tol → StochCompatAt chReal floor R T δ_tol μ) ∧
    (0 < ε → (T : ℝ) ≤ δ_tol / ε → StochCompatAt chReal floor R T δ_tol μ) ∧
    (1 ≤ T → ∀ (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      eventProb (fun s => ¬ (s = true))
        (evalDialogueDist (twoStateAbsorbBreachRealCh ε hε0 hε1)
          (seqSendTree T) (diracDist true)) = 1 - (1 - ε) ^ T ∧
      1 - (1 - ε) ^ T ≤ (T : ℝ) * ε ∧
      (2 ≤ T → 0 < ε → 1 - (1 - ε) ^ T < (T : ℝ) * ε)) := by
  have hTransfer : StochCompatAt chReal floor R T ((T : ℝ) * ε) μ := by
    have h := stochCompatTransfersUnderTvMismatch chReal chModel floor R hMismatch hZeroCompat
    simpa only [zero_add] using h
  have hTol : (T : ℝ) * ε ≤ δ_tol → StochCompatAt chReal floor R T δ_tol μ := by
    intro hLe tree hR hDepth
    exact (hTransfer tree hR hDepth).trans hLe
  have hHorizon : 0 < ε → (T : ℝ) ≤ δ_tol / ε → StochCompatAt chReal floor R T δ_tol μ := by
    intro hεPos hTLe
    exact hTol ((le_div_iff₀ hεPos).mp hTLe)
  have hSharp : 1 ≤ T → ∀ (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      eventProb (fun s => ¬ (s = true))
        (evalDialogueDist (twoStateAbsorbBreachRealCh ε hε0 hε1)
          (seqSendTree T) (diracDist true)) = 1 - (1 - ε) ^ T ∧
      1 - (1 - ε) ^ T ≤ (T : ℝ) * ε ∧
      (2 ≤ T → 0 < ε → 1 - (1 - ε) ^ T < (T : ℝ) * ε) := by
    intro hT1 hε0 hε1
    have hW := stochMismatchTstepTightWitness hT1 ε hε0 hε1
    exact ⟨hW.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.2⟩
  exact ⟨hTransfer, hTol, hHorizon, hSharp⟩

/-- Explicit contrast between smooth linear-in-`T * ε` tolerance degradation inside the slack
interior and discontinuous cliff collapse on the crowding-out reserve boundary. -/
theorem smoothInteriorVsCliffContrast
    {p : NoisyReserveParams} {μ : FinDist (Bool × Bool)}
    (hMarg : HasMarginals μ p.α p.β) (hInit : p.floor ≤ p.r0)
    (hBoundary : p.cBase = p.regen)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hExcess : p.α * p.cFalse + p.β * p.dMiss = Δ)
    {T : ℕ} (hT1 : 1 ≤ T) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    -- Smooth finite-horizon degradation on the absorbing 2-state channel (≤ T * ε, = 0 at ε = 0)
    (eventProb (fun s => ¬ (s = true))
      (evalDialogueDist (twoStateAbsorbBreachRealCh ε hε0 hε1)
        (seqSendTree T) (diracDist true)) ≤ (T : ℝ) * ε) ∧
    -- Zero-noise boundary stays viable forever
    (let p0 : NoisyReserveParams :=
        { p with
          α := 0, β := 0,
          α_nonneg := le_rfl, α_le_one := by norm_num,
          β_nonneg := le_rfl, β_le_one := by norm_num }
     let μ0 := indepOutcomeLaw 0 0 le_rfl (by norm_num) le_rfl (by norm_num)
     ∀ t : ℕ, p.floor ≤ expectedReserve μ0 p0 t) ∧
    -- Any positive noise Δ > 0 at the boundary triggers finite-time breach beyond (r0 - floor) / Δ
    (∀ t : ℕ, (p.r0 - p.floor) / Δ < (t : ℝ) → expectedReserve μ p t < p.floor) ∧
    (∃ t : ℕ, expectedReserve μ p t < p.floor) := by
  have hW := stochMismatchTstepTightWitness hT1 ε hε0 hε1
  have hSmooth : eventProb (fun s => ¬ (s = true))
      (evalDialogueDist (twoStateAbsorbBreachRealCh ε hε0 hε1)
        (seqSendTree T) (diracDist true)) ≤ (T : ℝ) * ε := by
    rw [hW.2.2.2.2.2.1]
    exact hW.2.2.2.2.2.2.2.1
  have hZeroSafe : ∀ t : ℕ,
      p.floor ≤ expectedReserve
        (indepOutcomeLaw 0 0 le_rfl (by norm_num) le_rfl (by norm_num))
        { p with
          α := 0, β := 0,
          α_nonneg := le_rfl, α_le_one := by norm_num,
          β_nonneg := le_rfl, β_le_one := by norm_num } t := by
    intro t
    have hM0 := indepOutcomeLaw_hasMarginals 0 0 le_rfl (by norm_num) le_rfl (by norm_num)
    rw [expectedReserve_eq hM0 t]
    have hDrift0 : expectedNetDrift
        { p with
          α := 0, β := 0,
          α_nonneg := le_rfl, α_le_one := by norm_num,
          β_nonneg := le_rfl, β_le_one := by norm_num } = 0 := by
      unfold expectedNetDrift expectedStepCost
      dsimp only
      linarith
    rw [hDrift0, mul_zero, add_zero]
    exact hInit
  have hGt : p.regen < expectedStepCost p := by
    unfold expectedStepCost
    linarith
  have hCliff := noisyCrowdingOutCliff p hMarg hInit
  have hAfter : ∀ t : ℕ, (p.r0 - p.floor) / Δ < (t : ℝ) → expectedReserve μ p t < p.floor := by
    intro t ht
    refine (hCliff.2.1 hGt t).mpr ?_
    have hDiffEq : expectedStepCost p - p.regen = Δ := by
      unfold expectedStepCost
      linarith
    rwa [hDiffEq]
  exact ⟨hSmooth, hZeroSafe, hAfter, hCliff.1.mpr hGt⟩

end ApproxToleranceHorizon

/-! ## 4. Dumb-Baseline Dual Check: Noisy Detector vs. Blind Static Cap -/

section BlindBaseline

/-- **Dumb-Baseline Dual Check (`noisyVsBlindStaticCapBaseline`):**
compares a blind static cap (zero detection overhead, zero false-alarm outlay `α = 0`, miss rate
`β = 1`, modeled directly as a `NoisyReserveParams` with `cBase = cCap`) against a noisy
detector (detection overhead `cDetect ≥ 0`, false-alarm rate `α ∈ [0, 1]` with cost `cFalse ≥ 0`,
miss rate `β ∈ [0, 1]`) across calm (`dDefect = 0`) and high-defection (`dDefect > 0`) regimes:
1. **Calm regime (`dDefect = 0`):** the blind static cap **strictly dominates** the noisy detector
   whenever `0 < cDetect + α * cFalse`, and stays viable forever when
   `cCap ≤ regen < cCap + cDetect + α * cFalse` where the noisy detector collapses.
2. **High-defection regime (`dDefect > 0`):** exact `↔` crossover — the noisy detector strictly
   beats the blind cap **iff** `cDetect + α * cFalse < (1 - β) * dDefect`; when
   `(1 - β) * dDefect ≤ cDetect + α * cFalse`, the dumb blind cap ties or strictly wins even
   under high defection.
3. **Vertex correspondence with `GradedRiskVerification`:** `allowAllKernel` realizes
   `(α, β) = (0, 1)` (blind cap) and `blockAllKernel` realizes `(α, β) = (1, 0)` (always block). -/
theorem noisyVsBlindStaticCapBaseline
    {r0 floor regen cCap cDetect α cFalse β dDefect : ℝ}
    (hInit : floor ≤ r0)
    (hRegen0 : 0 ≤ regen) (hCap0 : 0 ≤ cCap) (hDet0 : 0 ≤ cDetect)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hFalse0 : 0 ≤ cFalse)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hDef0 : 0 ≤ dDefect) :
    let pBlindCalm : NoisyReserveParams :=
      { r0, floor, regen, cBase := cCap, α := 0, cFalse, β := 1, dMiss := 0,
        regen_nonneg := hRegen0, cBase_nonneg := hCap0, α_nonneg := le_rfl,
        α_le_one := by norm_num, cFalse_nonneg := hFalse0, β_nonneg := by norm_num,
        β_le_one := le_rfl, dMiss_nonneg := le_rfl }
    let pDetCalm : NoisyReserveParams :=
      { r0, floor, regen, cBase := cCap + cDetect, α, cFalse, β, dMiss := 0,
        regen_nonneg := hRegen0, cBase_nonneg := add_nonneg hCap0 hDet0, α_nonneg := hα0,
        α_le_one := hα1, cFalse_nonneg := hFalse0, β_nonneg := hβ0,
        β_le_one := hβ1, dMiss_nonneg := le_rfl }
    let pBlindDef : NoisyReserveParams :=
      { pBlindCalm with dMiss := dDefect, dMiss_nonneg := hDef0 }
    let pDetDef : NoisyReserveParams :=
      { pDetCalm with dMiss := dDefect, dMiss_nonneg := hDef0 }
    -- (1) Calm regime: blind static cap strictly dominates whenever cDetect + α * cFalse > 0
    (0 < cDetect + α * cFalse → expectedNetDrift pDetCalm < expectedNetDrift pBlindCalm) ∧
    (cCap ≤ regen → regen < cCap + cDetect + α * cFalse →
      (∀ t : ℕ, floor ≤ expectedReserve
        (indepOutcomeLaw 0 1 le_rfl (by norm_num) (by norm_num) le_rfl) pBlindCalm t) ∧
      (∃ t : ℕ, expectedReserve
        (indepOutcomeLaw α β hα0 hα1 hβ0 hβ1) pDetCalm t < floor)) ∧
    -- (2) High-defection regime: exact ↔ crossover and reverse failure
    (expectedNetDrift pBlindDef < expectedNetDrift pDetDef ↔
      cDetect + α * cFalse < (1 - β) * dDefect) ∧
    ((1 - β) * dDefect ≤ cDetect + α * cFalse →
      expectedNetDrift pDetDef ≤ expectedNetDrift pBlindDef) ∧
    (cCap + cDetect + α * cFalse + β * dDefect ≤ regen →
      regen < cCap + dDefect →
      (∀ t : ℕ, floor ≤ expectedReserve
        (indepOutcomeLaw α β hα0 hα1 hβ0 hβ1) pDetDef t) ∧
      (∃ t : ℕ, expectedReserve
        (indepOutcomeLaw 0 1 le_rfl (by norm_num) (by norm_num) le_rfl) pBlindDef t < floor)) ∧
    -- (3) GradedRiskVerification baseline vertex correspondence
    (∀ {Q : Type*} [Fintype Q] (P_comply P_defect : FinDist Q),
      fireProb allowAllKernel P_comply = 0 ∧ 1 - fireProb allowAllKernel P_defect = 1 ∧
      fireProb blockAllKernel P_comply = 1 ∧ 1 - fireProb blockAllKernel P_defect = 0) := by
  intro pBlindCalm pDetCalm pBlindDef pDetDef
  have hCalmDom : 0 < cDetect + α * cFalse →
      expectedNetDrift pDetCalm < expectedNetDrift pBlindCalm := by
    intro hPos
    unfold expectedNetDrift expectedStepCost
    dsimp only [pDetCalm, pBlindCalm]
    linarith
  have hCalmCliff : cCap ≤ regen → regen < cCap + cDetect + α * cFalse →
      (∀ t : ℕ, floor ≤ expectedReserve
        (indepOutcomeLaw 0 1 le_rfl (by norm_num) (by norm_num) le_rfl) pBlindCalm t) ∧
      (∃ t : ℕ, expectedReserve
        (indepOutcomeLaw α β hα0 hα1 hβ0 hβ1) pDetCalm t < floor) := by
    intro hCapOk hDetBad
    have hMBlind := indepOutcomeLaw_hasMarginals 0 1 le_rfl (by norm_num) (by norm_num) le_rfl
    have hMDet := indepOutcomeLaw_hasMarginals α β hα0 hα1 hβ0 hβ1
    refine ⟨(noisySharedReserveCorridorShift pBlindCalm hMBlind).2.2.1 hInit
        (by dsimp only [pBlindCalm]; linarith), ?_⟩
    exact (noisyCrowdingOutCliff pDetCalm hMDet hInit).1.mpr
      (by unfold expectedStepCost; dsimp only [pDetCalm]; linarith)
  have hDefIff : expectedNetDrift pBlindDef < expectedNetDrift pDetDef ↔
      cDetect + α * cFalse < (1 - β) * dDefect := by
    unfold expectedNetDrift expectedStepCost
    dsimp only [pBlindDef, pDetDef, pBlindCalm, pDetCalm]
    constructor <;> intro h <;> linarith
  have hDefRev : (1 - β) * dDefect ≤ cDetect + α * cFalse →
      expectedNetDrift pDetDef ≤ expectedNetDrift pBlindDef := by
    intro hLe
    unfold expectedNetDrift expectedStepCost
    dsimp only [pBlindDef, pDetDef, pBlindCalm, pDetCalm]
    linarith
  have hDefCliff : cCap + cDetect + α * cFalse + β * dDefect ≤ regen →
      regen < cCap + dDefect →
      (∀ t : ℕ, floor ≤ expectedReserve
        (indepOutcomeLaw α β hα0 hα1 hβ0 hβ1) pDetDef t) ∧
      (∃ t : ℕ, expectedReserve
        (indepOutcomeLaw 0 1 le_rfl (by norm_num) (by norm_num) le_rfl) pBlindDef t < floor) := by
    intro hDetOk hBlindBad
    have hMBlind := indepOutcomeLaw_hasMarginals 0 1 le_rfl (by norm_num) (by norm_num) le_rfl
    have hMDet := indepOutcomeLaw_hasMarginals α β hα0 hα1 hβ0 hβ1
    refine ⟨(noisySharedReserveCorridorShift pDetDef hMDet).2.2.1 hInit
        (by dsimp only [pDetDef, pDetCalm]; linarith), ?_⟩
    exact (noisyCrowdingOutCliff pBlindDef hMBlind hInit).1.mpr
      (by unfold expectedStepCost; dsimp only [pBlindDef, pBlindCalm]; linarith)
  exact ⟨hCalmDom, hCalmCliff, hDefIff, hDefRev, hDefCliff,
    fun P_comply P_defect => by simp [fireProb_allowAllKernel, fireProb_blockAllKernel]⟩

end BlindBaseline

/-! ## 5. Normative Non-Entailment (`ParamIndep`) -/

section NormativeWall

/-- Descriptive parameter bundle covering noisy reserve viability, Neyman–Pearson ceiling,
deterrence inequality, and approximate `T`-step horizon tolerance. Contains no normative
stance over acceptable `(α, β, ε)`. -/
structure NoisyPhaseParams where
  regen : ℝ
  cBase : ℝ
  α : ℝ
  cFalse : ℝ
  β : ℝ
  dMiss : ℝ
  tv : ℝ
  ε : ℝ
  T : ℕ
  δ_tol : ℝ
  defectGain : ℝ
  penalty : ℝ

/-- Descriptive feasibility predicate over `NoisyPhaseParams` alone. -/
def NoisyPhaseParams.feasible (p : NoisyPhaseParams) : Prop :=
  0 ≤ p.regen ∧ 0 ≤ p.cBase ∧
  0 ≤ p.α ∧ p.α ≤ 1 ∧ 0 ≤ p.cFalse ∧
  0 ≤ p.β ∧ p.β ≤ 1 ∧ 0 ≤ p.dMiss ∧
  p.cBase + p.α * p.cFalse + p.β * p.dMiss ≤ p.regen ∧
  0 ≤ p.tv ∧ p.tv ≤ 1 ∧ 1 - p.α - p.β ≤ p.tv ∧
  0 < p.penalty ∧ 0 ≤ p.defectGain ∧ p.defectGain ≤ (1 - p.β) * p.penalty ∧
  0 ≤ p.ε ∧ 1 ≤ p.T ∧ (p.T : ℝ) * p.ε ≤ p.δ_tol ∧ p.δ_tol ≤ 1

/-- Evaluative stance selecting which `(α, β, ε)` risk margin to prioritize. -/
inductive NoisyRiskStance where
  | lowFalseAlarm
  | lowMissRisk
  | tightHorizonTol

/-- Descriptive law over `NoisyPhaseParams`, independent of `NoisyRiskStance`. -/
def rawNoisyPhaseLaw (p : NoisyPhaseParams) (_ : NoisyRiskStance) : Prop :=
  p.feasible

/-- Explicit non-vacuous feasible witness for `NoisyPhaseParams.feasible`. -/
noncomputable def sampleNoisyPhaseParams : NoisyPhaseParams :=
  { regen := 10
    cBase := 4
    α := 1 / 4
    cFalse := 4
    β := 1 / 4
    dMiss := 4
    tv := 1 / 2
    ε := 1 / 10
    T := 2
    δ_tol := 1 / 4
    defectGain := 4
    penalty := 8 }

theorem sampleNoisyPhaseParams_feasible : sampleNoisyPhaseParams.feasible := by
  unfold NoisyPhaseParams.feasible sampleNoisyPhaseParams
  norm_num

/-- **Normative Wall (`noisyRiskToleranceParamIndep`):**
by `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail`, value-free feasibility of noisy
reserve viability, Neyman–Pearson ceiling, deterrence, and approximate `T`-step horizon
tolerance entails **none** of the competing stances over `(α, β, ε)` risk tolerances. -/
theorem noisyRiskToleranceParamIndep :
    ParamIndep rawNoisyPhaseLaw ∧
    (∀ (Target : NoisyRiskStance → Prop) (v₀ : NoisyRiskStance), ¬ Target v₀ →
      ¬ (∀ p v, rawNoisyPhaseLaw p v → Target v)) ∧
    ¬ (∀ p v, rawNoisyPhaseLaw p v → v = .lowFalseAlarm) ∧
    ¬ (∀ p v, rawNoisyPhaseLaw p v → v = .lowMissRisk) ∧
    ¬ (∀ p v, rawNoisyPhaseLaw p v → v = .tightHorizonTol) := by
  have hInd : ParamIndep rawNoisyPhaseLaw :=
    paramIndepOfDynamics NoisyPhaseParams.feasible
  have hGen : ∀ (Target : NoisyRiskStance → Prop) (v₀ : NoisyRiskStance), ¬ Target v₀ →
      ¬ (∀ p v, rawNoisyPhaseLaw p v → Target v) :=
    fun Target v₀ hFail =>
      hInd.cannotEntail (d := sampleNoisyPhaseParams) (v := v₀)
        sampleNoisyPhaseParams_feasible hFail
  exact ⟨hInd, hGen,
    hGen _ .lowMissRisk (fun h => NoisyRiskStance.noConfusion h),
    hGen _ .lowFalseAlarm (fun h => NoisyRiskStance.noConfusion h),
    hGen _ .lowFalseAlarm (fun h => NoisyRiskStance.noConfusion h)⟩

end NormativeWall

end Dao.Alignment.Quantitative.NoisySharedReservePhase
