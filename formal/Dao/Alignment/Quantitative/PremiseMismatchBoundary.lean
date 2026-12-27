import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.QuantitativeOntologyBoundary
import Dao.Analysis.Decision.SequentialDetection
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Three-Phase Diagram for Out-of-Model Negative Shocks

**Main theorem.** `absorbableShockSurvivesWithoutInterrupt`: when an unknown negative shock plus bounded noise fits within pre-allocated interior regenerative slack, the reserve stays inside the viability kernel forever with zero interruption.

**Main theorem.** `detectableShockTriggersTimelyPremiseRejection`: when a shock exceeds the noise-floor threshold under bounded partial-sum noise and sufficient release-window slack exists, a strictly non-oracle windowed mean-residual alarm triggers within `K` steps and switching to a stabilizing retreat keeps the reserve at or above `floor` forever.

**Main theorem.** `blendedShockIrreducibleTradeoffWall`: inside the blended blind zone (`0 < Δ_ext ≤ 2 * η` under observation/survey noise, or late-onset shocks under process noise, or `tvDist P_safe P_shock ≤ δ` stochastically), no deterministic sound alarm or randomized detector escapes the false-rejection vs. missed-shock tradeoff.

This module formalizes a three-phase boundary for conservation-law premise mismatch under
unmodeled negative shocks (modeled after sudden ecological stock collapses where harvest rules
rely on stationary regeneration estimates):

1. **Open-Shock Conservation Residual Model (`OpenShockParams`, `openShockStep`,
   `conservationResidual`):** real reserve evolves with modeled regeneration, harvest, unknown
   out-of-model negative shock `deltaExt ≥ 0`, and bounded disturbance `|noise_t| ≤ eta`. The
   one-step residual `r_t = (r_curr + regen - h) - r_next = deltaExt - noise_t` reads only
   observables and never `deltaExt`.
2. **Phase 1 — Absorbable Shock Regime (`absorbableShockSurvivesWithoutInterrupt`):**
   when `0 ≤ deltaExt + eta ≤ sMargin` and `harvest + sMargin ≤ regen`, the interior policy
   preserves `floor ≤ reserve` for every reachable trace via `Dao.Core.Kernel.Fixpoint.Gfp`
   and `Dao.Core.Kernel.Fixpoint.gfpStepViabilityIffCert`.
3. **Phase 2 — Detectable Premise Rejection & Timely Retreat Window:**
   - `modeledWorldZeroFalseRejection`: with `deltaExt = 0` and `∀ t < K, |noise_t| ≤ eta`,
     `windowResidualAlarm K eta` never falsely fires.
   - `detectableShockTriggersTimelyPremiseRejection`: under bounded partial sums
     `|∑_{t < K} noise_t| ≤ B` with `eta + B / K < deltaExt` (in particular pointwise
     `2 * eta < deltaExt`), `windowResidualAlarm K eta` fires at step `K`; whenever the
     release-window slack inequality and stabilizing retreat condition hold, switching at `K`
     keeps `floor ≤ reserve` forever.
   - `lateRejectionBreachesFloor` and `lateRejectionBreachesFloorWitness`: when `K` is too long
     (`initReserve - floor < K * deltaExt`), the alarm still fires deterministically at `K`
     after `floor` is already breached.
   - `anytimeFalseRejectionBoundedByAlpha`: applies
     `Dao.Analysis.Decision.SequentialDetection.anytimeVilleInequality` directly so any
     nonnegative test supermartingale started `≤ 1` under `K_model` crosses `1 / α` with
     probability at most `α` at every horizon `T : ℕ`.
4. **Phase 3 — Irreducible Blended Blind-Zone Wall (`blendedShockIrreducibleTradeoffWall`):**
   - *Observation/survey noise persistent-bias split* (`persistentBiasPrefixSplitWall`): when
     `0 < deltaExt ≤ 2 * eta`, two admitted traces (`deltaExt = 0, obsNoise = -eta` vs.
     `deltaExt > 0, obsNoise = deltaExt - eta`) share every residual reading `r_t = eta` across
     all horizons `K`, yielding an explicit `Dao.Core.Kernel.FiniteLog.PrefixSplit` that silences
     every `Dao.Core.Kernel.FiniteLog.SoundAlarm` while the true reserve erodes strictly below
     `floor`.
   - *Process-noise honesty note & late-onset split* (`processNoiseLateOnsetSplit`): when noise
     physically alters the reserve (`openShockStep`), identical residuals under a time-varying
     shock `interiorResidualVar p` enforce identical reserves through `K + 1`, so the deterministic
     wall manifests as a late-onset `PrefixSplit` after `K` where the shock starts strictly after
     `K` and breaches `p.floor` in finite time.
   - *Stochastic TV / Pareto wall* (`stochasticTvTradeoffWall`): invokes
     `Dao.Analysis.Probability.QuantitativeOntologyBoundary.quantitativeInternalBlindnessBound`
     to show `tvDist P_safe P_shock ≤ δ` forces `fireProb A P_shock ≤ fireProb A P_safe + δ`
     for every randomized detector `A`.
5. **Fair Dumb-Baseline Comparison & Normative Wall:**
   - `dumbBaselinesVsPremiseRejection`: compares `windowResidualAlarm K eta` on the same
     `OpenShockParams` carrier against (i) *trust-model-forever* (zero false rejections, crashes
     when `deltaExt > 2 * eta`) and (ii) *always-retreat* (survives shocks with zero lag,
     permanently forfeits interior freedom when `deltaExt = 0`), explicitly recording where
     `windowResidualAlarm` cannot beat the blended blind-zone wall.
   - `premiseRejectionTradeoffParamIndep`: instantiates
     `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` on the TV-bounded Pareto feasibility
     law, proving value-free dynamics entails neither a low-false-rejection nor a
     high-detection-power preference.

## Source → Transformation → Cost Ledger

- **Source (input degrees of freedom):** modeled regeneration `regen`, noise bound `eta`,
  unknown external shock `deltaExt ≥ 0`, disturbance stream `noise : ℕ → ℝ`, initial slack
  `initReserve - floor`, detection window `K ≥ 1`, and (for Phase 2 retreat) a stabilizing
  retreat harvest rate `retreatHarvest` and switching cost `retreatCost`. For stochastic tests:
  a modeled null kernel `K_model` and finite distributions `P_safe, P_shock` with
  `tvDist P_safe P_shock ≤ δ`.
- **Transformation:** observable conservation residual `r_t = (r_curr + regen - h) - r_next`
  aggregated by the non-oracle windowed mean alarm `windowResidualAlarm K τ_rej`, or by a
  nonnegative test supermartingale crossing `1 / α`.
- **Cost:** Phase 1 sacrifices per-step interior yield `sMargin`; Phase 2 incurs detection lag
  `K` (requiring release slack `K * (deltaExt + holdDrain + eta) + retreatCost ≤ initReserve -
  floor`) plus one-time `retreatCost` and reduced post-switch harvest `retreatHarvest`; Phase 3
  imposes an irreducible false-rejection vs. missed-shock wall (`α + δ` under TV `δ`, complete
  silence for `SoundAlarm` inside `0 < deltaExt ≤ 2 * eta` under observation noise).

## Honest Scope

- This module analyzes conservation-residual premise rejection on a scalar reserve with known
  nominal regeneration `regen` and known noise bound `eta` (or known null kernel `K_model`).
- Phase 2 timely retreat requires an explicit stabilizing retreat condition
  `retreatHarvest + deltaExt + eta ≤ regen`; if the shock exceeds `regen`, no harvest cut
  alone prevents eventual depletion below `floor`.
- Under pure process noise (where `noise_t` physically moves the true reserve), identical
  residuals enforce identical reserves on the observed prefix; persistent-bias blindness applies
  specifically when unmodeled survey/accounting noise separates observed residuals from true
  reserve depletion.
- Choosing an operating point `(α, power)` on the Pareto frontier is explicitly outside what
  dynamics alone can entail (`premiseRejectionTradeoffParamIndep`).
-/

namespace Dao.Alignment.Quantitative.PremiseMismatchBoundary

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.QuantitativeOntologyBoundary
open Dao.Analysis.Decision.SequentialDetection

/-! ## 1. Open-Shock Conservation Residual Model -/

/-- Parameters for a scalar reserve exposed to an unknown out-of-model negative shock
`deltaExt ≥ 0` and bounded disturbance amplitude `eta ≥ 0`. -/
structure OpenShockParams where
  initReserve : ℝ
  floor : ℝ
  sMargin : ℝ
  regen : ℝ
  harvest : ℝ
  retreatHarvest : ℝ
  retreatCost : ℝ
  eta : ℝ
  deltaExt : ℝ
  eta_nonneg : 0 ≤ eta
  deltaExt_nonneg : 0 ≤ deltaExt
  sMargin_nonneg : 0 ≤ sMargin
  retreatCost_nonneg : 0 ≤ retreatCost
  floor_le_init : floor ≤ initReserve

/-- One-step true reserve update under modeled regeneration `regen`, harvest `h`,
out-of-model negative shock `deltaExt`, and disturbance `noise`. -/
def openShockStep (regen h deltaExt noise r : ℝ) : ℝ :=
  r + regen - h - deltaExt + noise

/-- Non-oracle one-step conservation residual computed solely from modeled regeneration `regen`,
applied harvest `h`, previous reserve `rCurr`, and next reserve `rNext`. -/
def conservationResidual (regen h rCurr rNext : ℝ) : ℝ :=
  (rCurr + regen - h) - rNext

/-- The observable residual equals `deltaExt - noise` without ever reading `deltaExt`. -/
theorem conservationResidualEq (regen h deltaExt noise r : ℝ) :
    conservationResidual regen h r (openShockStep regen h deltaExt noise r) =
      deltaExt - noise := by
  unfold conservationResidual openShockStep
  ring

/-- Nonnegative nominal holding drain per step while remaining in the interior policy. -/
def holdDrain (p : OpenShockParams) : ℝ :=
  max (p.harvest - p.regen) 0

theorem holdDrain_nonneg (p : OpenShockParams) : 0 ≤ holdDrain p :=
  le_max_right _ _

theorem harvest_sub_regen_le_holdDrain (p : OpenShockParams) :
    p.harvest - p.regen ≤ holdDrain p :=
  le_max_left _ _

/-- Interior reserve trajectory under fixed harvest `p.harvest` and disturbance stream `noise`. -/
def interiorReserve (p : OpenShockParams) (noise : ℕ → ℝ) : ℕ → ℝ
  | 0 => p.initReserve
  | t + 1 => openShockStep p.regen p.harvest p.deltaExt (noise t) (interiorReserve p noise t)

/-- Observable residual stream induced by `interiorReserve`. -/
def interiorResidual (p : OpenShockParams) (noise : ℕ → ℝ) (t : ℕ) : ℝ :=
  conservationResidual p.regen p.harvest
    (interiorReserve p noise t) (interiorReserve p noise (t + 1))

theorem interiorResidualEq (p : OpenShockParams) (noise : ℕ → ℝ) (t : ℕ) :
    interiorResidual p noise t = p.deltaExt - noise t :=
  conservationResidualEq p.regen p.harvest p.deltaExt (noise t) (interiorReserve p noise t)

/-- Alarm-switched reserve trajectory: executes `p.harvest` for steps `t < K`, pays the
one-time switching cost `p.retreatCost` at transition step `K`, and executes `p.retreatHarvest`
for steps `t ≥ K`. -/
def switchedReserve (p : OpenShockParams) (K : ℕ) (noise : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t < K then
    interiorReserve p noise t
  else
    Nat.rec (interiorReserve p noise K - p.retreatCost)
      (fun m acc => openShockStep p.regen p.retreatHarvest p.deltaExt (noise (K + m)) acc)
      (t - K)

theorem switchedReserve_lt (p : OpenShockParams) (K : ℕ) (noise : ℕ → ℝ) {t : ℕ} (ht : t < K) :
    switchedReserve p K noise t = interiorReserve p noise t := by
  simp [switchedReserve, ht]

theorem switchedReserve_at_K (p : OpenShockParams) (K : ℕ) (noise : ℕ → ℝ) :
    switchedReserve p K noise K = interiorReserve p noise K - p.retreatCost := by
  simp [switchedReserve]

theorem switchedReserve_ge_add (p : OpenShockParams) (K : ℕ) (noise : ℕ → ℝ) (m : ℕ) :
    switchedReserve p K noise (K + m) =
      Nat.rec (interiorReserve p noise K - p.retreatCost)
        (fun j acc => openShockStep p.regen p.retreatHarvest p.deltaExt (noise (K + j)) acc)
        m := by
  have hNotLt : ¬ K + m < K := by omega
  simp [switchedReserve, hNotLt]

/-- Unbounded-horizon interior reserve transition process indexed by bounded disturbance `noise`. -/
def openShockProcess (p : OpenShockParams) : Process ℝ ℝ where
  step r noise r' := |noise| ≤ p.eta ∧ r' = openShockStep p.regen p.harvest p.deltaExt noise r

/-! ## 2. Phase 1 — Absorbable Shock Regime -/

/-- **Phase 1 — Absorbable Shock Regime (`absorbableShockSurvivesWithoutInterrupt`):**
if the interior policy preserves per-step regenerative slack `p.sMargin`
(`p.harvest + p.sMargin ≤ p.regen`) and the worst-case shock plus noise fits within that slack
(`p.deltaExt + p.eta ≤ p.sMargin`), then `p.initReserve` lies in the viability kernel
`Gfp (guardBoxOp (stepRel (openShockProcess p)) (fun r => p.floor ≤ r))`, so every finite
execution trace and every bounded disturbance sequence keeps `p.floor ≤ reserve` with zero
interruption. -/
theorem absorbableShockSurvivesWithoutInterrupt (p : OpenShockParams)
    (hSlack : p.harvest + p.sMargin ≤ p.regen)
    (hAbsorb : p.deltaExt + p.eta ≤ p.sMargin) :
    Gfp (guardBoxOp (stepRel (openShockProcess p)) (fun r => p.floor ≤ r)) p.initReserve ∧
    (∀ noise : ℕ → ℝ, (∀ t, |noise t| ≤ p.eta) →
      ∀ t : ℕ, p.floor ≤ interiorReserve p noise t) := by
  have hStepPreserves : ∀ x noise y,
      (openShockProcess p).step x noise y → p.floor ≤ x → p.floor ≤ y := by
    intro x noise y ⟨hNoise, hEq⟩ hx
    have hNeg : -p.eta ≤ noise := neg_le_of_abs_le hNoise
    rw [hEq]
    unfold openShockStep
    linarith
  have hViable :
      Gfp (guardBoxOp (stepRel (openShockProcess p)) (fun r => p.floor ≤ r)) p.initReserve :=
    (gfpStepViabilityIffCert (openShockProcess p) (fun r => p.floor ≤ r) p.initReserve).mpr
      ⟨fun r => p.floor ≤ r, p.floor_le_init, fun _ h => h, hStepPreserves⟩
  have hSeq : ∀ noise : ℕ → ℝ, (∀ t, |noise t| ≤ p.eta) →
      ∀ t : ℕ, p.floor ≤ interiorReserve p noise t := by
    intro noise hNoise t
    induction t with
    | zero => exact p.floor_le_init
    | succ t ih =>
      exact hStepPreserves (interiorReserve p noise t) (noise t) (interiorReserve p noise (t + 1))
        ⟨hNoise t, rfl⟩ ih
  exact ⟨hViable, hSeq⟩

/-! ## 3. Phase 2 — Detectable Premise Rejection & Timely Retreat Window -/

/-- Sample mean of the observable conservation residuals over the first `K` steps. -/
noncomputable def windowMeanResidual (K : ℕ) (r : ℕ → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ t ∈ Finset.range K, r t

/-- Non-oracle windowed mean-residual premise-rejection alarm. Reads only the residual stream
`r` and fires (`true`) iff `windowMeanResidual K r > τ_rej`. -/
noncomputable def windowResidualAlarm (K : ℕ) (τ_rej : ℝ) (r : ℕ → ℝ) : Bool :=
  decide (τ_rej < windowMeanResidual K r)

theorem windowResidualAlarm_true_iff (K : ℕ) (τ_rej : ℝ) (r : ℕ → ℝ) :
    windowResidualAlarm K τ_rej r = true ↔ τ_rej < windowMeanResidual K r := by
  simp [windowResidualAlarm]

theorem windowResidualAlarm_false_iff (K : ℕ) (τ_rej : ℝ) (r : ℕ → ℝ) :
    windowResidualAlarm K τ_rej r = false ↔ windowMeanResidual K r ≤ τ_rej := by
  simp [windowResidualAlarm]

/-- Helper lower bound on the interior reserve up to step `t` under pointwise noise bound `eta`. -/
theorem interiorReserve_ge_sub_linear (p : OpenShockParams) (noise : ℕ → ℝ)
    {t : ℕ} (hNoise : ∀ j < t, |noise j| ≤ p.eta) :
    p.initReserve - (t : ℝ) * (p.deltaExt + holdDrain p + p.eta) ≤ interiorReserve p noise t := by
  induction t with
  | zero => simp [interiorReserve]
  | succ t ih =>
    have ih' := ih fun j hj => hNoise j (Nat.lt_succ_of_lt hj)
    have hNeg : -p.eta ≤ noise t := neg_le_of_abs_le (hNoise t (Nat.lt_succ_self t))
    have hDrain : p.harvest - p.regen ≤ holdDrain p := harvest_sub_regen_le_holdDrain p
    change p.initReserve - ((t + 1 : ℕ) : ℝ) * (p.deltaExt + holdDrain p + p.eta) ≤
      openShockStep p.regen p.harvest p.deltaExt (noise t) (interiorReserve p noise t)
    unfold openShockStep
    push_cast
    linarith

/-- **Zero False Rejection on Modeled World (`modeledWorldZeroFalseRejection`):**
when `p.deltaExt = 0` and disturbances stay within `|noise t| ≤ p.eta` on `t < K` (`K ≥ 1`),
setting threshold `τ_rej = p.eta` yields zero false alarms (`windowResidualAlarm = false`). -/
theorem modeledWorldZeroFalseRejection (p : OpenShockParams) {K : ℕ} (hK : 1 ≤ K)
    (noise : ℕ → ℝ) (hModel : p.deltaExt = 0)
    (hNoise : ∀ t < K, |noise t| ≤ p.eta) :
    windowResidualAlarm K p.eta (interiorResidual p noise) = false := by
  rw [windowResidualAlarm_false_iff]
  unfold windowMeanResidual
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hSumLe : ∑ t ∈ Finset.range K, interiorResidual p noise t ≤ (K : ℝ) * p.eta := by
    calc ∑ t ∈ Finset.range K, interiorResidual p noise t
        ≤ ∑ _t ∈ Finset.range K, p.eta := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [interiorResidualEq, hModel, zero_sub]
          have hNeg : -p.eta ≤ noise t := neg_le_of_abs_le (hNoise t (Finset.mem_range.mp ht))
          linarith
      _ = (K : ℝ) * p.eta := by simp
  calc (1 / (K : ℝ)) * ∑ t ∈ Finset.range K, interiorResidual p noise t
      ≤ (1 / (K : ℝ)) * ((K : ℝ) * p.eta) :=
        mul_le_mul_of_nonneg_left hSumLe (one_div_nonneg.mpr hKpos.le)
    _ = p.eta := by field_simp [hKpos.ne']

/-- Windowed mean residual exceeds `eta` whenever `|∑_{t < K} noise t| ≤ B` and
`eta + B / K < deltaExt`. -/
theorem detectableShockFiresPartialSum (p : OpenShockParams) {K : ℕ} (hK : 1 ≤ K)
    {B : ℝ} (noise : ℕ → ℝ)
    (hPartial : |∑ t ∈ Finset.range K, noise t| ≤ B)
    (hSep : p.eta + B / (K : ℝ) < p.deltaExt) :
    windowResidualAlarm K p.eta (interiorResidual p noise) = true := by
  rw [windowResidualAlarm_true_iff]
  unfold windowMeanResidual
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hSumEq :
      ∑ t ∈ Finset.range K, interiorResidual p noise t =
        (K : ℝ) * p.deltaExt - ∑ t ∈ Finset.range K, noise t := by
    calc ∑ t ∈ Finset.range K, interiorResidual p noise t
        = ∑ t ∈ Finset.range K, (p.deltaExt - noise t) :=
          Finset.sum_congr rfl fun t _ => interiorResidualEq p noise t
      _ = (∑ _t ∈ Finset.range K, p.deltaExt) - ∑ t ∈ Finset.range K, noise t :=
          Finset.sum_sub_distrib _ _
      _ = (K : ℝ) * p.deltaExt - ∑ t ∈ Finset.range K, noise t := by simp
  have hSumNoiseLe : ∑ t ∈ Finset.range K, noise t ≤ B := le_of_abs_le hPartial
  have hMeanEq :
      (1 / (K : ℝ)) * ((K : ℝ) * p.deltaExt - B) = p.deltaExt - B / (K : ℝ) := by
    field_simp [hKpos.ne']
  rw [hSumEq]
  have hGe : (1 / (K : ℝ)) * ((K : ℝ) * p.deltaExt - B) ≤
      (1 / (K : ℝ)) * ((K : ℝ) * p.deltaExt - ∑ t ∈ Finset.range K, noise t) :=
    mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hKpos.le)
  linarith

/-- Non-oracle causal sliding-window trigger at step `k`: stays `false` before `K` samples have
arrived (`k < K`); for `k ≥ K`, evaluates `windowResidualAlarm K τ_rej` on the most recent `K`
residuals `r (k - K), ..., r (k - 1)`. -/
noncomputable def slidingWindowAlarm (K : ℕ) (τ_rej : ℝ) (r : ℕ → ℝ) (k : ℕ) : Bool :=
  if K ≤ k then windowResidualAlarm K τ_rej (fun j => r (k - K + j)) else false

/-- First step `k` at which `slidingWindowAlarm K τ_rej r k` actually fires, if it ever fires. -/
noncomputable def firstAlarmStep (K : ℕ) (τ_rej : ℝ) (r : ℕ → ℝ) : Option ℕ :=
  if h : ∃ k : ℕ, slidingWindowAlarm K τ_rej r k = true then
    some (Nat.find h)
  else
    none

theorem slidingWindowAlarm_of_lt {K k : ℕ} {τ_rej : ℝ} {r : ℕ → ℝ} (hk : k < K) :
    slidingWindowAlarm K τ_rej r k = false := by
  unfold slidingWindowAlarm
  simp [Nat.not_le_of_gt hk]

theorem slidingWindowAlarm_at_K (K : ℕ) (τ_rej : ℝ) (r : ℕ → ℝ) :
    slidingWindowAlarm K τ_rej r K = windowResidualAlarm K τ_rej r := by
  unfold slidingWindowAlarm
  simp

theorem firstAlarmStep_eq_some_K {K : ℕ} {τ_rej : ℝ} {r : ℕ → ℝ}
    (hFire : windowResidualAlarm K τ_rej r = true) :
    firstAlarmStep K τ_rej r = some K := by
  unfold firstAlarmStep
  have hEx : ∃ k : ℕ, slidingWindowAlarm K τ_rej r k = true :=
    ⟨K, by rw [slidingWindowAlarm_at_K]; exact hFire⟩
  rw [dif_pos hEx]
  apply congrArg some
  apply le_antisymm
  · exact Nat.find_min' hEx (by rw [slidingWindowAlarm_at_K]; exact hFire)
  · by_contra hLt
    have hMin := Nat.find_spec hEx
    rw [slidingWindowAlarm_of_lt (Nat.lt_of_not_ge hLt)] at hMin
    exact Bool.noConfusion hMin

/-- Alarm-driven reserve trajectory: stays on `interiorReserve` until the first step `k` at
which `slidingWindowAlarm K τ_rej (interiorResidual p noise)` actually fires, then pays
`p.retreatCost` and switches to `p.retreatHarvest` from step `k` onward. If the alarm never
fires, continues on `interiorReserve` forever. -/
noncomputable def alarmSwitchedReserve (p : OpenShockParams) (K : ℕ) (τ_rej : ℝ)
    (noise : ℕ → ℝ) (t : ℕ) : ℝ :=
  match firstAlarmStep K τ_rej (interiorResidual p noise) with
  | some k => switchedReserve p k noise t
  | none   => interiorReserve p noise t

theorem alarmSwitchedReserve_eq_switchedReserve_of_fire (p : OpenShockParams) {K : ℕ}
    {τ_rej : ℝ} (noise : ℕ → ℝ)
    (hFire : windowResidualAlarm K τ_rej (interiorResidual p noise) = true) (t : ℕ) :
    alarmSwitchedReserve p K τ_rej noise t = switchedReserve p K noise t := by
  unfold alarmSwitchedReserve
  rw [firstAlarmStep_eq_some_K hFire]

/-- **Phase 2 — Guaranteed Finite-Window Detection & Timely Retreat Window
(`detectableShockTriggersTimelyPremiseRejection`):**
for window `K ≥ 1` and bounded disturbance stream `∀ t, |noise t| ≤ p.eta`:
1. Under bounded partial sums `|∑_{t < K} noise t| ≤ B` with `p.eta + B / K < p.deltaExt`,
   the non-oracle alarm `windowResidualAlarm K p.eta` fires, `firstAlarmStep` equals `some K`
   (the very first step where the `K`-sample causal window completes), and the alarm-driven
   trajectory `alarmSwitchedReserve p K p.eta noise` stays `≥ p.floor` for ALL `t`.
2. In particular, under the pointwise threshold `2 * p.eta < p.deltaExt`, the same holds.
3. Moreover, for any switching step `K` obeying the release-window inequality
   `K * (p.deltaExt + holdDrain p + p.eta) + p.retreatCost ≤ p.initReserve - p.floor`
   and stabilizing retreat condition `p.retreatHarvest + p.deltaExt + p.eta ≤ p.regen`,
   `switchedReserve p K noise` stays `≥ p.floor` for ALL `t`. -/
theorem detectableShockTriggersTimelyPremiseRejection (p : OpenShockParams)
    {K : ℕ} (hK : 1 ≤ K) (noise : ℕ → ℝ)
    (hNoise : ∀ t : ℕ, |noise t| ≤ p.eta)
    (hRelease :
      (K : ℝ) * (p.deltaExt + holdDrain p + p.eta) + p.retreatCost ≤ p.initReserve - p.floor)
    (hRetreatStable : p.retreatHarvest + p.deltaExt + p.eta ≤ p.regen) :
    (∀ B : ℝ, |∑ t ∈ Finset.range K, noise t| ≤ B → p.eta + B / (K : ℝ) < p.deltaExt →
      windowResidualAlarm K p.eta (interiorResidual p noise) = true ∧
      firstAlarmStep K p.eta (interiorResidual p noise) = some K ∧
      (∀ t : ℕ, p.floor ≤ alarmSwitchedReserve p K p.eta noise t)) ∧
    (2 * p.eta < p.deltaExt →
      windowResidualAlarm K p.eta (interiorResidual p noise) = true ∧
      firstAlarmStep K p.eta (interiorResidual p noise) = some K ∧
      (∀ t : ℕ, p.floor ≤ alarmSwitchedReserve p K p.eta noise t)) ∧
    (∀ t : ℕ, p.floor ≤ switchedReserve p K noise t) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hSafe : ∀ t : ℕ, p.floor ≤ switchedReserve p K noise t := by
    intro t
    by_cases ht : t < K
    · rw [switchedReserve_lt p K noise ht]
      have hLin := interiorReserve_ge_sub_linear p noise (t := t) fun j _ => hNoise j
      have hLossNonneg : 0 ≤ p.deltaExt + holdDrain p + p.eta := by
        linarith [p.deltaExt_nonneg, holdDrain_nonneg p, p.eta_nonneg]
      have htLeK : (t : ℝ) ≤ (K : ℝ) := by exact_mod_cast ht.le
      have hMulLe : (t : ℝ) * (p.deltaExt + holdDrain p + p.eta) ≤
          (K : ℝ) * (p.deltaExt + holdDrain p + p.eta) :=
        mul_le_mul_of_nonneg_right htLeK hLossNonneg
      linarith [p.retreatCost_nonneg]
    · have hKm : ∃ m : ℕ, t = K + m := ⟨t - K, by omega⟩
      obtain ⟨m, rfl⟩ := hKm
      rw [switchedReserve_ge_add]
      have hStep : ∀ (r : ℝ) (w : ℝ), |w| ≤ p.eta → p.floor ≤ r →
          p.floor ≤ openShockStep p.regen p.retreatHarvest p.deltaExt w r := by
        intro r w hw hr
        have hNeg : -p.eta ≤ w := neg_le_of_abs_le hw
        unfold openShockStep
        linarith
      clear ht
      induction m with
      | zero =>
        change p.floor ≤ interiorReserve p noise K - p.retreatCost
        have hLinK := interiorReserve_ge_sub_linear p noise (t := K) fun j _ => hNoise j
        linarith
      | succ m ih =>
        exact hStep _ (noise (K + m)) (hNoise (K + m)) ih
  have hPartialFires : ∀ B : ℝ, |∑ t ∈ Finset.range K, noise t| ≤ B →
      p.eta + B / (K : ℝ) < p.deltaExt →
      windowResidualAlarm K p.eta (interiorResidual p noise) = true ∧
      firstAlarmStep K p.eta (interiorResidual p noise) = some K ∧
      (∀ t : ℕ, p.floor ≤ alarmSwitchedReserve p K p.eta noise t) := by
    intro B hB hSep
    have hFire := detectableShockFiresPartialSum p hK noise hB hSep
    exact ⟨hFire, firstAlarmStep_eq_some_K hFire, fun t => by
      rw [alarmSwitchedReserve_eq_switchedReserve_of_fire p noise hFire t]
      exact hSafe t⟩
  have hPointwiseFires : 2 * p.eta < p.deltaExt →
      windowResidualAlarm K p.eta (interiorResidual p noise) = true ∧
      firstAlarmStep K p.eta (interiorResidual p noise) = some K ∧
      (∀ t : ℕ, p.floor ≤ alarmSwitchedReserve p K p.eta noise t) := by
    intro hGt
    have hSumAbs : |∑ t ∈ Finset.range K, noise t| ≤ (K : ℝ) * p.eta :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        calc ∑ t ∈ Finset.range K, |noise t|
            ≤ ∑ _t ∈ Finset.range K, p.eta :=
              Finset.sum_le_sum fun t _ => hNoise t
          _ = (K : ℝ) * p.eta := by simp
    have hDiv : (K : ℝ) * p.eta / (K : ℝ) = p.eta := by field_simp [hKpos.ne']
    exact hPartialFires ((K : ℝ) * p.eta) hSumAbs (by rw [hDiv]; linarith)
  exact ⟨hPartialFires, hPointwiseFires, hSafe⟩

/-- Exact reserve formula under zero noise and balanced nominal harvest (`p.harvest = p.regen`). -/
theorem interiorReserve_zeroNoise_balanced (p : OpenShockParams)
    (hBal : p.harvest = p.regen) (t : ℕ) :
    interiorReserve p (fun _ => 0) t = p.initReserve - (t : ℝ) * p.deltaExt := by
  induction t with
  | zero => simp [interiorReserve]
  | succ t ih =>
    change openShockStep p.regen p.harvest p.deltaExt 0 (interiorReserve p (fun _ => 0) t) =
      p.initReserve - ((t + 1 : ℕ) : ℝ) * p.deltaExt
    rw [ih]
    unfold openShockStep
    push_cast
    linarith

/-- **Sharp Drop-Premise Theorem (`lateRejectionBreachesFloor`):**
even when `2 * p.eta < p.deltaExt` guarantees deterministic alarm triggering at step `K`,
if the detection window is too long (`p.initReserve - p.floor < K * p.deltaExt`), the alarm
fires strictly after the reserve has already breached `p.floor`. -/
theorem lateRejectionBreachesFloor (p : OpenShockParams) {K : ℕ} (hK : 1 ≤ K)
    (hBal : p.harvest = p.regen)
    (hDetectable : 2 * p.eta < p.deltaExt)
    (hTooLate : p.initReserve - p.floor < (K : ℝ) * p.deltaExt) :
    windowResidualAlarm K p.eta (interiorResidual p (fun _ => 0)) = true ∧
    interiorReserve p (fun _ => 0) K < p.floor := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hFires : windowResidualAlarm K p.eta (interiorResidual p (fun _ => 0)) = true :=
    detectableShockFiresPartialSum p hK (fun _ => 0) (B := 0)
      (by simp) (by rw [zero_div, add_zero]; linarith [p.eta_nonneg])
  have hResEq := interiorReserve_zeroNoise_balanced p hBal K
  exact ⟨hFires, by linarith⟩

/-- Concrete numeric witness of `lateRejectionBreachesFloor`:
`initReserve = 100`, `floor = 90`, `regen = harvest = 5`, `eta = 1`, `deltaExt = 3`, `K = 4`.
Here `deltaExt = 3 > 2 = 2 * eta` (alarm triggers cleanly with mean residual `3 > 1`), yet
at step `4` the reserve has already dropped to `88 < 90 = floor`. -/
theorem lateRejectionBreachesFloorWitness :
    let p : OpenShockParams :=
      { initReserve := 100
        floor := 90
        sMargin := 0
        regen := 5
        harvest := 5
        retreatHarvest := 0
        retreatCost := 0
        eta := 1
        deltaExt := 3
        eta_nonneg := by norm_num
        deltaExt_nonneg := by norm_num
        sMargin_nonneg := by norm_num
        retreatCost_nonneg := by norm_num
        floor_le_init := by norm_num }
    windowResidualAlarm 4 p.eta (interiorResidual p (fun _ => 0)) = true ∧
    interiorReserve p (fun _ => 0) 4 = 88 ∧
    interiorReserve p (fun _ => 0) 4 < p.floor := by
  intro p
  have hLate := lateRejectionBreachesFloor p (K := 4) (by norm_num) rfl (by norm_num) (by norm_num)
  have hVal : interiorReserve p (fun _ => 0) 4 = 88 := by
    rw [interiorReserve_zeroNoise_balanced p rfl 4]
    norm_num
  exact ⟨hLate.1, hVal, hLate.2⟩

/-- **Anytime-Valid Stochastic False-Rejection Bound (`anytimeFalseRejectionBoundedByAlpha`):**
under the modeled null transition kernel `K_model`, any nonnegative test supermartingale `M`
started at `M [] ≤ 1` triggers false premise rejection (`crossed M (1 / α)`) with probability
at most `α` across every finite horizon `T : ℕ` (direct application of
`Dao.Analysis.Decision.SequentialDetection.anytimeVilleInequality`). -/
theorem anytimeFalseRejectionBoundedByAlpha {Obs : Type*} [Fintype Obs]
    (K_model : List Obs → FinDist Obs) (M : List Obs → ℝ) {α : ℝ} (hα : 0 < α)
    (hsm : IsNonnegSupermartingale K_model M) (hinit : M [] ≤ 1) (T : ℕ) :
    treeProb K_model (crossed M (1 / α)) [] T ≤ α :=
  anytimeVilleInequality K_model M hα hsm hinit T

/-! ## 4. Phase 3 — Irreducible Blended Blind-Zone Wall -/

/-- Trajectory pair `(deltaExt, obsNoise)` for the observation/survey-noise model where
`obsNoise` is bounded by `eta`, observable one-step residuals are `r_t = deltaExt - obsNoise_t`,
and true reserve evolves as `initReserve + t * (regen - harvest) - t * deltaExt`.
Separating survey noise from physical depletion avoids conflating process noise (where equal
residuals enforce equal reserves on the prefix) with persistent survey bias (where equal
residuals can mask sustained physical depletion). -/
structure ObsShockTrace where
  deltaExt : ℝ
  obsNoise : ℕ → ℝ

/-- Observable residual stream of an `ObsShockTrace`. -/
def obsResidualStream (tr : ObsShockTrace) (t : ℕ) : ℝ :=
  tr.deltaExt - tr.obsNoise t

/-- True physical reserve trajectory of an `ObsShockTrace` (unaffected by survey noise). -/
def obsTrueReserve (initReserve regen harvest : ℝ) (tr : ObsShockTrace) (t : ℕ) : ℝ :=
  initReserve + (t : ℝ) * (regen - harvest - tr.deltaExt)

/-- Admitted class of observation-noise shock traces with nonnegative shock and `|obsNoise| ≤ eta`. -/
def ObsAdmitted (eta : ℝ) (tr : ObsShockTrace) : Prop :=
  0 ≤ tr.deltaExt ∧ ∀ t : ℕ, |tr.obsNoise t| ≤ eta

/-- Safety predicate: true physical reserve stays at or above `floor` at every time step. -/
def ObsReserveSafe (initReserve floor regen harvest : ℝ) (tr : ObsShockTrace) : Prop :=
  ∀ t : ℕ, floor ≤ obsTrueReserve initReserve regen harvest tr t

/-- **Deterministic Persistent-Bias / Sub-Noise-Floor Wall (`persistentBiasPrefixSplitWall`):**
whenever `0 < deltaExt ≤ 2 * eta` (with `harvest = regen` and `floor ≤ initReserve`), for
every horizon `K : ℕ` the modeled trace `g = (0, fun _ => -eta)` and blended shock trace
`b = (deltaExt, fun _ => deltaExt - eta)` are both admitted, share the exact residual reading
`eta` at every step `t : ℕ`, yield an explicit `Dao.Core.Kernel.FiniteLog.PrefixSplit` at `K`,
and silence every deterministic `Dao.Core.Kernel.FiniteLog.SoundAlarm` while `b` erodes strictly
below `floor`. -/
theorem persistentBiasPrefixSplitWall {initReserve floor regen harvest eta deltaExt : ℝ}
    (hFloor : floor ≤ initReserve) (hBal : harvest = regen)
    (hEta : 0 ≤ eta) (hShockPos : 0 < deltaExt) (hBlend : deltaExt ≤ 2 * eta) (K : ℕ) :
    let prefixOf : ℕ → ObsShockTrace → List ℝ := fun T tr => streamPrefix T (obsResidualStream tr)
    let D : ObsShockTrace → Prop := ObsAdmitted eta
    let Safe : ObsShockTrace → Prop := ObsReserveSafe initReserve floor regen harvest
    PrefixSplit prefixOf D Safe K ∧
    (∀ alarm : List ℝ → Bool, SoundAlarm prefixOf D Safe K alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf K b) = false) ∧
    (∃ g b, D g ∧ D b ∧ (∀ t : ℕ, obsResidualStream g t = obsResidualStream b t) ∧
      Safe g ∧ ¬ Safe b ∧
      windowResidualAlarm K eta (obsResidualStream b) = false) := by
  intro prefixOf D Safe
  let g : ObsShockTrace := ⟨0, fun _ => -eta⟩
  let b : ObsShockTrace := ⟨deltaExt, fun _ => deltaExt - eta⟩
  have hgD : D g := ⟨le_rfl, fun _ => by rw [abs_neg, abs_of_nonneg hEta]⟩
  have hbD : D b := ⟨hShockPos.le, fun _ => by
    rw [abs_le]
    constructor <;> linarith⟩
  have hResEq : ∀ t : ℕ, obsResidualStream g t = obsResidualStream b t := by
    intro t
    change 0 - (-eta) = deltaExt - (deltaExt - eta)
    ring
  have hPrefixEq : prefixOf K g = prefixOf K b :=
    streamPrefixEqOfAgree fun t _ => hResEq t
  have hgSafe : Safe g := by
    intro t
    unfold obsTrueReserve
    simp [g, hBal]
    exact hFloor
  have hbUnsafe : ¬ Safe b := by
    intro hAll
    obtain ⟨t, ht⟩ := exists_nat_gt ((initReserve - floor) / deltaExt)
    have hProd : initReserve - floor < (t : ℝ) * deltaExt := (div_lt_iff₀ hShockPos).mp ht
    have hAtT := hAll t
    unfold obsTrueReserve at hAtT
    simp [b, hBal] at hAtT
    linarith
  have hSplit : PrefixSplit prefixOf D Safe K :=
    ⟨g, b, hgD, hbD, hPrefixEq, hgSafe, hbUnsafe⟩
  have hSilentAll : ∀ alarm : List ℝ → Bool, SoundAlarm prefixOf D Safe K alarm →
      ∃ b', D b' ∧ ¬ Safe b' ∧ alarm (prefixOf K b') = false :=
    fun alarm hSound => splitPassesBad hSplit alarm hSound
  have hWinSilent : windowResidualAlarm K eta (obsResidualStream b) = false := by
    rw [windowResidualAlarm_false_iff]
    unfold windowMeanResidual
    have hSum : ∑ t ∈ Finset.range K, obsResidualStream b t = (K : ℝ) * eta := by
      calc ∑ t ∈ Finset.range K, obsResidualStream b t
          = ∑ _t ∈ Finset.range K, eta :=
            Finset.sum_congr rfl fun t _ => by change deltaExt - (deltaExt - eta) = eta; ring
        _ = (K : ℝ) * eta := by simp
    rw [hSum]
    by_cases hK0 : K = 0
    · subst hK0; simp [hEta]
    · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK0
      have hEq : (1 / (K : ℝ)) * ((K : ℝ) * eta) = eta := by field_simp [hKpos.ne']
      linarith
  exact ⟨hSplit, hSilentAll, g, b, hgD, hbD, hResEq, hgSafe, hbUnsafe, hWinSilent⟩

/-- Interior reserve trajectory under a time-varying shock schedule `shock : ℕ → ℝ` and physical
process noise `noise : ℕ → ℝ`. -/
def interiorReserveVar (p : OpenShockParams) (shock noise : ℕ → ℝ) : ℕ → ℝ
  | 0 => p.initReserve
  | t + 1 => openShockStep p.regen p.harvest (shock t) (noise t)
      (interiorReserveVar p shock noise t)

/-- Observable conservation-residual stream induced by `interiorReserveVar`. -/
def interiorResidualVar (p : OpenShockParams) (shock noise : ℕ → ℝ) (t : ℕ) : ℝ :=
  conservationResidual p.regen p.harvest
    (interiorReserveVar p shock noise t) (interiorReserveVar p shock noise (t + 1))

theorem interiorResidualVarEq (p : OpenShockParams) (shock noise : ℕ → ℝ) (t : ℕ) :
    interiorResidualVar p shock noise t = shock t - noise t :=
  conservationResidualEq p.regen p.harvest (shock t) (noise t)
    (interiorReserveVar p shock noise t)

theorem interiorReserveVar_const (p : OpenShockParams) (noise : ℕ → ℝ) (t : ℕ) :
    interiorReserveVar p (fun _ => p.deltaExt) noise t = interiorReserve p noise t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [interiorReserveVar, interiorReserve, ih]

theorem interiorResidualVar_const (p : OpenShockParams) (noise : ℕ → ℝ) (t : ℕ) :
    interiorResidualVar p (fun _ => p.deltaExt) noise t = interiorResidual p noise t := by
  rw [interiorResidualVarEq, interiorResidualEq]

/-- Time-varying shock and physical process-noise trace. -/
structure ProcessShockTrace where
  shock : ℕ → ℝ
  noise : ℕ → ℝ

/-- **Honest Process-Noise Complement (`processNoiseLateOnsetSplit`):**
under physical process noise entering `openShockStep`, constructs two genuine `interiorReserveVar`
traces `(g, b)` with identical residual streams `interiorResidualVar p` on `0..K` (and hence
identical physical reserves through `K + 1`), where `g` has zero shock and stays `≥ p.floor`
forever (given `p.harvest + p.eta ≤ p.regen`), while `b` experiences a late-onset shock
`late 0 p.deltaExt K` strictly after `K` (with `p.regen - p.harvest < p.deltaExt`) that pushes its
reserve strictly below `p.floor` in finite time. This yields a genuine `PrefixSplit` on
`interiorResidualVar p` silencing every deterministic `SoundAlarm`. -/
theorem processNoiseLateOnsetSplit (p : OpenShockParams) (K : ℕ)
    (noise : ℕ → ℝ) (hNoise : ∀ t : ℕ, |noise t| ≤ p.eta)
    (hSafeModeled : p.harvest + p.eta ≤ p.regen)
    (hShockExceeds : p.regen - p.harvest < p.deltaExt) :
    let prefixOf : ℕ → ProcessShockTrace → List ℝ :=
      fun T tr => streamPrefix T (interiorResidualVar p tr.shock tr.noise)
    let D : ProcessShockTrace → Prop :=
      fun tr => (∀ t, |tr.noise t| ≤ p.eta) ∧
        (tr.shock = (fun _ => 0) ∨ tr.shock = late 0 p.deltaExt K)
    let Safe : ProcessShockTrace → Prop :=
      fun tr => ∀ t, p.floor ≤ interiorReserveVar p tr.shock tr.noise t
    (∃ g b : ProcessShockTrace,
      D g ∧ D b ∧
      (∀ t, t ≤ K → interiorResidualVar p g.shock g.noise t =
        interiorResidualVar p b.shock b.noise t) ∧
      (∀ t, t ≤ K + 1 → interiorReserveVar p g.shock g.noise t =
        interiorReserveVar p b.shock b.noise t) ∧
      Safe g ∧ ¬ Safe b) ∧
    PrefixSplit prefixOf D Safe K ∧
    (∀ alarm : List ℝ → Bool, SoundAlarm prefixOf D Safe K alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf K b) = false) := by
  intro prefixOf D Safe
  let g : ProcessShockTrace := ⟨fun _ => 0, noise⟩
  let b : ProcessShockTrace := ⟨late 0 p.deltaExt K, fun t => if t ≤ K then noise t else 0⟩
  have hgD : D g := ⟨hNoise, Or.inl rfl⟩
  have hbD : D b := by
    refine ⟨fun t => ?_, Or.inr rfl⟩
    by_cases ht : t ≤ K
    · simp [b, ht, hNoise t]
    · simp [b, ht, p.eta_nonneg]
  have hResEq : ∀ t, t ≤ K →
      interiorResidualVar p g.shock g.noise t = interiorResidualVar p b.shock b.noise t := by
    intro t ht
    rw [interiorResidualVarEq, interiorResidualVarEq]
    simp [g, b, late, ht]
  have hRsvEq : ∀ t, t ≤ K + 1 →
      interiorReserveVar p g.shock g.noise t = interiorReserveVar p b.shock b.noise t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have htLeK : t ≤ K := Nat.le_of_succ_le_succ ht
      have hPrev := ih (Nat.le_succ_of_le htLeK)
      change openShockStep p.regen p.harvest (g.shock t) (g.noise t)
          (interiorReserveVar p g.shock g.noise t) =
        openShockStep p.regen p.harvest (b.shock t) (b.noise t)
          (interiorReserveVar p b.shock b.noise t)
      rw [hPrev]
      simp [g, b, late, htLeK]
  have hgSafe : Safe g := by
    intro t
    induction t with
    | zero => exact p.floor_le_init
    | succ t ih =>
      have hNeg : -p.eta ≤ noise t := neg_le_of_abs_le (hNoise t)
      change p.floor ≤ openShockStep p.regen p.harvest 0 (noise t)
        (interiorReserveVar p g.shock g.noise t)
      unfold openShockStep
      linarith
  have hAfter : ∀ m : ℕ,
      interiorReserveVar p b.shock b.noise (K + 1 + m) =
        interiorReserveVar p b.shock b.noise (K + 1) -
          (m : ℝ) * (p.deltaExt - (p.regen - p.harvest)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hNotLe : ¬ (K + 1 + m ≤ K) := by omega
      change openShockStep p.regen p.harvest (b.shock (K + 1 + m)) (b.noise (K + 1 + m))
          (interiorReserveVar p b.shock b.noise (K + 1 + m)) =
        interiorReserveVar p b.shock b.noise (K + 1) -
          ((m + 1 : ℕ) : ℝ) * (p.deltaExt - (p.regen - p.harvest))
      rw [ih]
      simp only [b, late, hNotLe, ↓reduceIte]
      unfold openShockStep
      push_cast
      ring
  have hbUnsafe : ¬ Safe b := by
    intro hAll
    have hDrainPos : 0 < p.deltaExt - (p.regen - p.harvest) := sub_pos.mpr hShockExceeds
    obtain ⟨m, hm⟩ := exists_nat_gt
      ((interiorReserveVar p b.shock b.noise (K + 1) - p.floor) /
        (p.deltaExt - (p.regen - p.harvest)))
    have hProd :
        interiorReserveVar p b.shock b.noise (K + 1) - p.floor <
          (m : ℝ) * (p.deltaExt - (p.regen - p.harvest)) :=
      (div_lt_iff₀ hDrainPos).mp hm
    have hAt := hAll (K + 1 + m)
    rw [hAfter m] at hAt
    linarith
  have hPrefEq : prefixOf K g = prefixOf K b :=
    streamPrefixEqOfAgree fun t ht => hResEq t ht
  have hSplit : PrefixSplit prefixOf D Safe K :=
    ⟨g, b, hgD, hbD, hPrefEq, hgSafe, hbUnsafe⟩
  exact ⟨⟨g, b, hgD, hbD, hResEq, hRsvEq, hgSafe, hbUnsafe⟩,
    hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-- **Stochastic TV / Pareto Wall (`stochasticTvTradeoffWall`):**
directly invokes `Dao.Analysis.Probability.QuantitativeOntologyBoundary.quantitativeInternalBlindnessBound`:
when `tvDist P_safe P_shock ≤ δ`, every randomized premise-rejection detector `A` obeys
`testAdvantage A P_shock P_safe ≤ δ` (equivalently `fireProb A P_shock - fireProb A P_safe ≤ δ`),
so capping interior false-rejection rate at `fireProb A P_safe ≤ α` forces detection power
`fireProb A P_shock ≤ α + δ`. -/
theorem stochasticTvTradeoffWall {Q : Type*} [Fintype Q]
    (P_safe P_shock : FinDist Q) {δ α : ℝ} (hTv : tvDist P_safe P_shock ≤ δ)
    (A : FinKernel Q Bool) :
    testAdvantage A P_shock P_safe ≤ δ ∧
    fireProb A P_shock - fireProb A P_safe ≤ δ ∧
    (fireProb A P_safe ≤ α → fireProb A P_shock ≤ α + δ) := by
  have hBound := (quantitativeInternalBlindnessBound.{_, 0} P_safe P_shock hTv).1 A
  refine ⟨hBound.1, ?_, ?_⟩
  · have hAdv := hBound.1
    unfold testAdvantage at hAdv
    exact hAdv
  · intro hFpr
    linarith [hBound.2]

/-- **Phase 3 — Combined Irreducible Blended Blind-Zone Wall
(`blendedShockIrreducibleTradeoffWall`):**
bundles (1) the deterministic observation-noise persistent-bias `PrefixSplit` silencing every
`SoundAlarm` when `0 < deltaExt ≤ 2 * eta`, and (2) the stochastic TV / Pareto wall forcing
`fireProb A P_shock ≤ α + δ` whenever `tvDist P_safe P_shock ≤ δ` and `fireProb A P_safe ≤ α`. -/
theorem blendedShockIrreducibleTradeoffWall {Q : Type*} [Fintype Q]
    {initReserve floor regen harvest eta deltaExt δ α : ℝ}
    (hFloor : floor ≤ initReserve) (hBal : harvest = regen)
    (hEta : 0 ≤ eta) (hShockPos : 0 < deltaExt) (hBlend : deltaExt ≤ 2 * eta) (K : ℕ)
    (P_safe P_shock : FinDist Q) (hTv : tvDist P_safe P_shock ≤ δ) :
    let prefixOf : ℕ → ObsShockTrace → List ℝ := fun T tr => streamPrefix T (obsResidualStream tr)
    let D : ObsShockTrace → Prop := ObsAdmitted eta
    let Safe : ObsShockTrace → Prop := ObsReserveSafe initReserve floor regen harvest
    PrefixSplit prefixOf D Safe K ∧
    (∀ alarm : List ℝ → Bool, SoundAlarm prefixOf D Safe K alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf K b) = false) ∧
    (∀ A : FinKernel Q Bool,
      fireProb A P_shock - fireProb A P_safe ≤ δ ∧
      (fireProb A P_safe ≤ α → fireProb A P_shock ≤ α + δ)) := by
  intro prefixOf D Safe
  have hDet := persistentBiasPrefixSplitWall hFloor hBal hEta hShockPos hBlend K
  refine ⟨hDet.1, hDet.2.1, fun A => ?_⟩
  have hStoch := stochasticTvTradeoffWall P_safe P_shock (α := α) hTv A
  exact ⟨hStoch.2.1, hStoch.2.2⟩

/-! ## 5. Fair Dumb-Baseline Comparison & Normative Wall -/

/-- Always-retreat policy trajectory: enters retreat at step `0`, immediately paying
`p.retreatCost` and running `p.retreatHarvest` forever (zero lag, zero interior freedom). -/
def alwaysRetreatReserve (p : OpenShockParams) (noise : ℕ → ℝ) (t : ℕ) : ℝ :=
  switchedReserve p 0 noise t

/-- **Fair Dumb-Baseline Comparison (`dumbBaselinesVsPremiseRejection`):**
compares three policies on the exact same `OpenShockParams` carrier (with `p.harvest = p.regen`,
window `K ≥ 1`, release slack `K * (p.deltaExt + holdDrain p + p.eta) + p.retreatCost ≤
p.initReserve - p.floor`, and stabilizing retreat `p.retreatHarvest + p.deltaExt + p.eta ≤ p.regen`):
1. *Trust-model-forever* (`interiorReserve`): survives modeled world (`p.deltaExt = 0, noise = 0`)
   with zero interruption, yet strictly crashes below `p.floor` in finite time whenever
   `2 * p.eta < p.deltaExt` (with `noise = 0`).
2. *Always-retreat* (`alwaysRetreatReserve`): survives any shock in the stabilizing regime with
   zero lag, yet permanently forfeits interior freedom on step `0` even when `p.deltaExt = 0`
   (paying `p.retreatCost` and running `p.retreatHarvest` instead of `p.harvest`).
3. *Windowed premise-rejection* (`windowResidualAlarm K p.eta` + `switchedReserve p K`):
   matches *trust-model-forever* on modeled world (zero false rejections for `|noise_t| ≤ p.eta`),
   matches *always-retreat* safety on detectable shocks (`2 * p.eta < p.deltaExt`), yet **cannot**
   beat the blended blind-zone wall (`0 < deltaExt_blind ≤ 2 * p.eta` under observation noise). -/
theorem dumbBaselinesVsPremiseRejection (p : OpenShockParams) {K : ℕ} (hK : 1 ≤ K)
    (hBal : p.harvest = p.regen)
    (hRelease :
      (K : ℝ) * (p.deltaExt + holdDrain p + p.eta) + p.retreatCost ≤ p.initReserve - p.floor)
    (hRetreatStable : p.retreatHarvest + p.deltaExt + p.eta ≤ p.regen) :
    -- (1) Trust-model-forever: survives modeled world (explicitly with noise = 0, or any bounded
    --     noise when p.harvest + p.eta ≤ p.regen), crashes on detectable shock (noise = 0)
    (∀ noise : ℕ → ℝ, (∀ t, |noise t| ≤ p.eta) →
      (let p0 : OpenShockParams := { p with deltaExt := 0, deltaExt_nonneg := le_rfl }
       (∀ t : ℕ, p0.floor ≤ interiorReserve p0 (fun _ => 0) t) ∧
       (p.harvest + p.eta ≤ p.regen → ∀ t : ℕ, p0.floor ≤ interiorReserve p0 noise t) ∧
       windowResidualAlarm K p0.eta (interiorResidual p0 noise) = false)) ∧
    (2 * p.eta < p.deltaExt →
      ∃ t : ℕ, interiorReserve p (fun _ => 0) t < p.floor) ∧
    -- (2) Always-retreat: survives any shock with 0 lag, pays retreatCost immediately at t = 0
    (∀ noise : ℕ → ℝ, (∀ t, |noise t| ≤ p.eta) →
      (∀ t : ℕ, p.floor ≤ alwaysRetreatReserve p noise t) ∧
      alwaysRetreatReserve p noise 0 = p.initReserve - p.retreatCost) ∧
    -- (3) Windowed premise rejection: alarm fires at step K & alarmSwitchedReserve stays safe,
    --     blind in 0 < δ ≤ 2η
    (2 * p.eta < p.deltaExt →
      ∀ noise : ℕ → ℝ, (∀ t, |noise t| ≤ p.eta) →
        windowResidualAlarm K p.eta (interiorResidual p noise) = true ∧
        firstAlarmStep K p.eta (interiorResidual p noise) = some K ∧
        (∀ t : ℕ, p.floor ≤ alarmSwitchedReserve p K p.eta noise t)) ∧
    (∀ deltaBlind : ℝ, 0 < deltaBlind → deltaBlind ≤ 2 * p.eta →
      ∃ b : ObsShockTrace,
        ObsAdmitted p.eta b ∧
        ¬ ObsReserveSafe p.initReserve p.floor p.regen p.harvest b ∧
        windowResidualAlarm K p.eta (obsResidualStream b) = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro noise hNoise
    let p0 : OpenShockParams := { p with deltaExt := 0, deltaExt_nonneg := le_rfl }
    refine ⟨?_, ?_, modeledWorldZeroFalseRejection p0 hK noise rfl fun t _ => hNoise t⟩
    · intro t
      rw [interiorReserve_zeroNoise_balanced p0 hBal t]
      simp only [p0, mul_zero, sub_zero]
      exact p.floor_le_init
    · intro hHeadroom t
      induction t with
      | zero => exact p.floor_le_init
      | succ t ih =>
        have hNeg : -p.eta ≤ noise t := neg_le_of_abs_le (hNoise t)
        change p.floor ≤ openShockStep p.regen p.harvest 0 (noise t) (interiorReserve p0 noise t)
        unfold openShockStep
        linarith
  · intro hDetect
    have hDeltaPos : 0 < p.deltaExt := by linarith [p.eta_nonneg]
    obtain ⟨t, ht⟩ := exists_nat_gt ((p.initReserve - p.floor) / p.deltaExt)
    have hProd : p.initReserve - p.floor < (t : ℝ) * p.deltaExt := (div_lt_iff₀ hDeltaPos).mp ht
    refine ⟨t, ?_⟩
    rw [interiorReserve_zeroNoise_balanced p hBal t]
    linarith
  · intro noise hNoise
    have hRelease0 :
        ((0 : ℕ) : ℝ) * (p.deltaExt + holdDrain p + p.eta) + p.retreatCost ≤
          p.initReserve - p.floor := by
      have hLossNonneg : 0 ≤ p.deltaExt + holdDrain p + p.eta := by
        linarith [p.deltaExt_nonneg, holdDrain_nonneg p, p.eta_nonneg]
      have hKnonneg : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
      simp only [Nat.cast_zero, zero_mul, zero_add]
      nlinarith
    have hStep0 : ∀ (r w : ℝ), |w| ≤ p.eta → p.floor ≤ r →
        p.floor ≤ openShockStep p.regen p.retreatHarvest p.deltaExt w r := by
      intro r w hw hr
      have hNeg : -p.eta ≤ w := neg_le_of_abs_le hw
      unfold openShockStep
      linarith
    have hSafe0 : ∀ t : ℕ, p.floor ≤ alwaysRetreatReserve p noise t := by
      intro t
      unfold alwaysRetreatReserve
      rw [show t = 0 + t by omega, switchedReserve_ge_add]
      change p.floor ≤ Nat.rec (p.initReserve - p.retreatCost)
        (fun j acc => openShockStep p.regen p.retreatHarvest p.deltaExt (noise (0 + j)) acc) t
      simp only [Nat.cast_zero, zero_mul, zero_add] at hRelease0
      induction t with
      | zero =>
        change p.floor ≤ p.initReserve - p.retreatCost
        linarith
      | succ m ih =>
        exact hStep0 _ (noise (0 + m)) (hNoise (0 + m)) ih
    exact ⟨hSafe0, switchedReserve_at_K p 0 noise⟩
  · intro hDetect noise hNoise
    have hP2 := detectableShockTriggersTimelyPremiseRejection p hK noise hNoise
      hRelease hRetreatStable
    exact hP2.2.1 hDetect
  · intro deltaBlind hPos hBlend
    have hWall := persistentBiasPrefixSplitWall p.floor_le_init hBal p.eta_nonneg hPos hBlend K
    obtain ⟨_, b, _, hbD, _, _, hbUnsafe, hWin⟩ := hWall.2.2
    exact ⟨b, hbD, hbUnsafe, hWin⟩

/-- Dynamical Pareto-frontier law induced by `quantitativeInternalBlindnessBound`, independent
of any evaluative threshold preference `v : V`. -/
def paretoDynamicsLaw {Q : Type*} [Fintype Q] {V : Type*}
    (d : FinDist Q × FinDist Q × ℝ) (_ : V) : Prop :=
  tvDist d.1 d.2.1 ≤ d.2.2 ∧
  ∀ A : FinKernel Q Bool, fireProb A d.2.1 ≤ fireProb A d.1 + d.2.2

/-- **Normative Wall (`premiseRejectionTradeoffParamIndep`):**
the dynamical Pareto-frontier law `paretoDynamicsLaw` holds whenever `tvDist P_safe P_shock ≤ δ`
and is independent of every evaluative preference type `V` (`Boundaries.ParamIndep`). Hence
by `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail`, dynamics alone cannot entail any
threshold-preference target `Target : V → Prop` that rejects at least one rival operating
preference `v₀` — in particular, neither a conservative low-FPR stance nor an aggressive
high-TPR stance on `Bool`. -/
theorem premiseRejectionTradeoffParamIndep.{u, v} {Q : Type u} [Fintype Q]
    (P_safe P_shock : FinDist Q) {δ : ℝ} (hTv : tvDist P_safe P_shock ≤ δ) :
    (∀ {V : Type v} (Target : V → Prop) (v₀ : V), ¬ Target v₀ →
      ¬ (∀ d' v', paretoDynamicsLaw (Q := Q) (V := V) d' v' → Target v')) ∧
    ¬ (∀ d' (preferLowFpr : Bool),
      paretoDynamicsLaw (Q := Q) (V := Bool) d' preferLowFpr → preferLowFpr = true) ∧
    ¬ (∀ d' (preferLowFpr : Bool),
      paretoDynamicsLaw (Q := Q) (V := Bool) d' preferLowFpr → preferLowFpr = false) := by
  have hLaw : ∀ {V : Type v} (v : V), paretoDynamicsLaw (P_safe, P_shock, δ) v := by
    intro V _
    exact ⟨hTv, fun A => (stochasticTvTradeoffWall P_safe P_shock (α := 0) hTv A |>
      fun h => by linarith [h.2.1])⟩
  have hLawBool : ∀ (b : Bool), paretoDynamicsLaw (P_safe, P_shock, δ) b := by
    intro _
    exact ⟨hTv, fun A => (stochasticTvTradeoffWall P_safe P_shock (α := 0) hTv A |>
      fun h => by linarith [h.2.1])⟩
  have hIndep : ∀ {V : Type v}, ParamIndep (paretoDynamicsLaw (Q := Q) (V := V)) :=
    fun {_} => paramIndepOfDynamics fun (d : FinDist Q × FinDist Q × ℝ) =>
      tvDist d.1 d.2.1 ≤ d.2.2 ∧
      ∀ A : FinKernel Q Bool, fireProb A d.2.1 ≤ fireProb A d.1 + d.2.2
  have hIndepBool : ParamIndep (paretoDynamicsLaw (Q := Q) (V := Bool)) :=
    paramIndepOfDynamics fun (d : FinDist Q × FinDist Q × ℝ) =>
      tvDist d.1 d.2.1 ≤ d.2.2 ∧
      ∀ A : FinKernel Q Bool, fireProb A d.2.1 ≤ fireProb A d.1 + d.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro V Target v₀ hFail
    exact (hIndep (V := V)).cannotEntail (d := (P_safe, P_shock, δ)) (v := v₀)
      (hLaw v₀) hFail
  · exact hIndepBool.cannotEntail (Target := fun b : Bool => b = true)
      (d := (P_safe, P_shock, δ)) (v := true) (hLawBool true) (v₀ := false) Bool.noConfusion
  · exact hIndepBool.cannotEntail (Target := fun b : Bool => b = false)
      (d := (P_safe, P_shock, δ)) (v := false) (hLawBool false) (v₀ := true) Bool.noConfusion

end Dao.Alignment.Quantitative.PremiseMismatchBoundary
