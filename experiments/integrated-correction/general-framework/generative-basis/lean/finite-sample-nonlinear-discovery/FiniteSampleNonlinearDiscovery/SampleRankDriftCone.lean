import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Viability

/-!
# Discrete Four-Way Sample-Rank-Drift Viability Cone (`FiniteSampleNonlinearDiscovery.SampleRankDriftCone`)

Pure `0`-axiom, `Init`-only Layer-1 discrete dynamical spine (`[]` axioms, zero `Mathlib`,
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `private` /
`lemma` / `class` / `instance`, zero `MARKET_WORDS`, zero `firewall` identifiers).

## Four-Way Phase Coupling
Formalizes the discrete discovery cycle coupling four parameters against reserve headroom:
1. **Sample count `sampleCount` (`N`)** relative to the rank/degree sufficiency floor
   `sampleThreshold p := p.polyDeg * p.targetRank * p.ambientDim` (and drawing `sampleDrawUnit * N`);
2. **Rank & degree `(probeRank, targetRank, ambientDim, polyDeg)` (`(r, rReq, d, deg)`)**:
   - Sub-rank undershoot (`probeRank < targetRank`) removes an inhibitory/canceling mode and
     triggers a positive backfire boost `backfireBoost` to the unresolved residual;
   - Rank overshoot (`ambientDim < probeRank` or excess `rankDrawUnit * probeRank`) inflates
     `probeDraw` beyond `cycleInflow`;
3. **Drift cadence `driftCadence` (`k`)**: environmental drift steps between probe refreshes,
   accumulating `k * driftResidualRate` in residual mismatch and `k * driftStepDraw` in reserve
   drain per cycle;
4. **Probe draw `probeDraw` vs inflow / reserve headroom (`cycleInflow`, `safeFloor`, `reserve`)**:
   `probeDraw p := p.baseProbeDraw + p.sampleDrawUnit * p.sampleCount + p.rankDrawUnit * p.probeRank`,
   and `cycleOutflow p := probeDraw p + p.driftCadence * p.driftStepDraw`.

## Main Results
1. **Drift Outrun Wall (`probe_cadence_outrun_by_drift_wall`, `driftOutrunCountermodel`):**
   Even when sample count and rank/degree satisfy static sufficiency, whenever drift outruns
   probe correction (`probeGain < driftCadence * driftResidualRate`) OR total outflow outruns
   inflow (`cycleInflow < cycleOutflow`), `Viability.Kernel` fails along the deterministic orbit
   and an explicit inhabited countermodel breaches `ViableGuard`.
2. **Adaptive Sub-Rank Undershoot Backfire & Rank Overshoot (`adaptive_rank_undershoot_backfire`,
   `rank_overshoot_drain_wall`, `subRankBackfireCountermodel`, `rankOvershootCountermodel`):**
   Sub-rank probing (`probeRank < targetRank`, `0 < backfireBoost`) strictly increases residual in
   one step even at zero drift and full inflow, refuting `Viability.Kernel`; rank overshoot
   (`cycleInflow < cycleOutflow`) drains reserve below `safeFloor` in finitely many steps.
3. **Feasible Discovery Cone Viability (`feasible_discovery_cone_preserves_viability`,
   `feasibleConeRun`, `feasibleDiscoveryConeWitness`):**
   Under `FeasibleCone p maxResidual`, `ViableGuard p maxResidual` is `Becoming.Kernel.Modal.Closed`,
   forms a `Becoming.Viability.Certificate`, lies inside `Becoming.Viability.Kernel` and
   `Becoming.Kernel.Modal.Gfp`, and admits a constructive infinite `Becoming.Run` staying viable
   forever, together with a concrete inhabited realization (`feasibleDiscoveryConeWitness`) and a
   paired-additive `Becoming.Kernel.DissipativeOpen.DiscreteDissipative` reserve ledger.

## Rule 2 Limitations (What Is Not Proved Here)
This module proves discrete `Nat`-valued dynamics of the declared four-way transition model. It
does not assert that any empirical neural network, continuous Gaussian stream, or real-valued
empirical covariance matrix satisfies these discrete sufficiency or drift bounds outside the model
hypotheses (continuous Rayleigh-quotient survival and finite-sample concentration live in
`FiniteSampleNonlinearDiscovery.FiniteSampleSpectralGap`).
-/

namespace FiniteSampleNonlinearDiscovery

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen

/-! ## 1. Four-Way Coupled Phase Parameters & Discovery State -/

set_option genInjectivity false in
/-- Discrete four-way phase configuration coupling sample count `N`, rank/degree `(r, rReq, d, deg)`,
drift cadence `k`, and probe/drift reserve draw against inflow and safe floor. -/
structure FourWayPhaseParams : Type where
  sampleCount : Nat
  probeRank : Nat
  targetRank : Nat
  ambientDim : Nat
  polyDeg : Nat
  driftCadence : Nat
  baseProbeDraw : Nat
  sampleDrawUnit : Nat
  rankDrawUnit : Nat
  driftStepDraw : Nat
  driftResidualRate : Nat
  probeGain : Nat
  backfireBoost : Nat
  noisePenalty : Nat
  cycleInflow : Nat
  safeFloor : Nat

set_option genInjectivity false in
/-- Discrete dynamical state tracking reserve, unresolved residual, resolved rank, and cycle index. -/
structure DiscoveryState : Type where
  reserve : Nat
  residual : Nat
  resolvedRank : Nat
  cycle : Nat

/-- Rank/degree-coupled empirical sample sufficiency floor `deg * rReq * d`. -/
def sampleThreshold (p : FourWayPhaseParams) : Nat :=
  p.polyDeg * p.targetRank * p.ambientDim

/-- Probe draw per cycle coupling baseline, sample count `N`, and active probe rank `r`. -/
def probeDraw (p : FourWayPhaseParams) : Nat :=
  p.baseProbeDraw + p.sampleDrawUnit * p.sampleCount + p.rankDrawUnit * p.probeRank

/-- Total cycle reserve outflow combining probe draw and `k`-step drift draw. -/
def cycleOutflow (p : FourWayPhaseParams) : Nat :=
  probeDraw p + p.driftCadence * p.driftStepDraw

/-- Available reserve headroom above `safeFloor`. -/
def reserveHeadroom (p : FourWayPhaseParams) (s : DiscoveryState) : Nat :=
  s.reserve - p.safeFloor

/-- One-cycle residual update coupling sample sufficiency, rank sufficiency, and drift cadence. -/
def nextResidual (p : FourWayPhaseParams) (rPrev : Nat) : Nat :=
  let drifted := rPrev + p.driftCadence * p.driftResidualRate
  if Nat.ble (sampleThreshold p) p.sampleCount then
    if Nat.ble p.targetRank p.probeRank then
      if Nat.ble p.probeRank p.ambientDim then
        drifted - p.probeGain
      else
        drifted - p.probeGain
    else
      drifted + p.backfireBoost
  else
    drifted + p.noisePenalty

/-- Deterministic one-cycle state transition under four-way phase configuration `p`. -/
def stepState (p : FourWayPhaseParams) (s : DiscoveryState) : DiscoveryState where
  reserve := s.reserve + p.cycleInflow - cycleOutflow p
  residual := nextResidual p s.residual
  resolvedRank :=
    if Nat.ble (sampleThreshold p) p.sampleCount then p.probeRank else s.resolvedRank
  cycle := s.cycle + 1

/-- Unlabeled transition relation for `stepState p`. -/
def detStepRel (p : FourWayPhaseParams) : DiscoveryState → DiscoveryState → Prop :=
  procStepRel (detProcess (stepState p))

/-- Viability guard: reserve stays at or above `safeFloor` and residual stays within `maxResidual`. -/
def ViableGuard (p : FourWayPhaseParams) (maxResidual : Nat) (s : DiscoveryState) : Prop :=
  p.safeFloor ≤ s.reserve ∧ s.residual ≤ maxResidual

/-- Four-way feasible discovery cone conditions coupling sample sufficiency, rank window,
drift containment, and reserve inflow/outflow balance. -/
structure FeasibleCone (p : FourWayPhaseParams) : Prop where
  sample_sufficient : sampleThreshold p ≤ p.sampleCount
  rank_sufficient : p.targetRank ≤ p.probeRank
  rank_within_dim : p.probeRank ≤ p.ambientDim
  drift_contained : p.driftCadence * p.driftResidualRate ≤ p.probeGain
  headroom_sustained : cycleOutflow p ≤ p.cycleInflow

/-! ## 2. Zero-Axiom Arithmetic & Orbit Transport Helpers -/

/-- `0`-axiom `Nat` subtraction monotonicity: `(r + a) - b ≤ r` whenever `a ≤ b`. -/
theorem add_sub_le_of_le {r a b : Nat} (hle : a ≤ b) : (r + a) - b ≤ r :=
  Naturals.sub_le_of_le_add ((Nat.add_comm r b) ▸ Nat.add_le_add_left hle r)

/-- `0`-axiom positivity of subtraction when `b < a`. -/
theorem sub_pos_of_lt : ∀ {a b : Nat}, b < a → 0 < a - b
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h =>
    (Naturals.succ_sub_succ a b).symm ▸ sub_pos_of_lt (Nat.lt_of_succ_lt_succ h)

/-- `0`-axiom `Nat` reserve advance when inflow covers outflow: `r ≤ r + inflow - outflow`. -/
theorem le_add_sub_of_le {r inflow outflow : Nat} (hle : outflow ≤ inflow) :
    r ≤ r + inflow - outflow := by
  obtain ⟨m, hm⟩ := le_dest hle
  have hadd : r + inflow = (r + m) + outflow := by
    rw [hm, Nat.add_comm outflow m, ← Nat.add_assoc]
  rw [hadd, Naturals.add_sub_cancel]
  exact Nat.le_add_right r m

/-- `0`-axiom `Nat` subtraction expansion: `(r + a) - b = r + (a - b)` when `b ≤ a`. -/
theorem add_sub_eq_add_sub_of_le {r a b : Nat} (hle : b ≤ a) :
    (r + a) - b = r + (a - b) := by
  obtain ⟨m, hm⟩ := le_dest hle
  have h1 : (r + a) - b = r + m := by
    rw [hm, Nat.add_comm b m, ← Nat.add_assoc, Naturals.add_sub_cancel]
  have h2 : a - b = m := by
    rw [hm, Nat.add_comm b m, Naturals.add_sub_cancel]
  rw [h1, h2]

/-- `0`-axiom `Nat` reserve drop identity when outflow exceeds inflow:
`r + inflow - outflow = r - (outflow - inflow)`. -/
theorem add_sub_eq_sub_sub_of_lt {r inflow outflow : Nat} (hle : inflow ≤ outflow) :
    r + inflow - outflow = r - (outflow - inflow) := by
  obtain ⟨d, hd⟩ := le_dest hle
  have hsub : outflow - inflow = d := by
    rw [hd, Nat.add_comm inflow d, Naturals.add_sub_cancel]
  rw [hsub, hd, ← Naturals.sub_sub, Naturals.add_sub_cancel]

/-- Iterated `stepState p` orbit from initial state `s₀`. -/
abbrev discoveryOrbit (p : FourWayPhaseParams) (s₀ : DiscoveryState) (n : Nat) : DiscoveryState :=
  Viability.iterMap (stepState p) n s₀

theorem discoveryOrbit_succ (p : FourWayPhaseParams) (s₀ : DiscoveryState) (n : Nat) :
    discoveryOrbit p s₀ (n + 1) = stepState p (discoveryOrbit p s₀ n) :=
  Viability.iterMap_succ_apply (stepState p) n s₀

theorem nextResidual_in_rank_window (p : FourWayPhaseParams) (rPrev : Nat)
    (hSample : sampleThreshold p ≤ p.sampleCount)
    (hRank : p.targetRank ≤ p.probeRank) :
    nextResidual p rPrev = (rPrev + p.driftCadence * p.driftResidualRate) - p.probeGain := by
  unfold nextResidual
  have b1 : Nat.ble (sampleThreshold p) p.sampleCount = true :=
    (CoreHelpers.natBle_true_iff _ _).mpr hSample
  have b2 : Nat.ble p.targetRank p.probeRank = true :=
    (CoreHelpers.natBle_true_iff _ _).mpr hRank
  rw [b1, b2]
  cases h3 : Nat.ble p.probeRank p.ambientDim <;> rfl

theorem nextResidual_subrank (p : FourWayPhaseParams) (rPrev : Nat)
    (hSample : sampleThreshold p ≤ p.sampleCount)
    (hUnder : p.probeRank < p.targetRank) :
    nextResidual p rPrev = rPrev + p.driftCadence * p.driftResidualRate + p.backfireBoost := by
  unfold nextResidual
  have b1 : Nat.ble (sampleThreshold p) p.sampleCount = true :=
    (CoreHelpers.natBle_true_iff _ _).mpr hSample
  have b2 : Nat.ble p.targetRank p.probeRank = false :=
    (CoreHelpers.natBle_false_iff _ _).mpr hUnder
  rw [b1, b2]
  rfl

theorem nextResidual_subthreshold_sample (p : FourWayPhaseParams) (rPrev : Nat)
    (hUnderSample : p.sampleCount < sampleThreshold p) :
    nextResidual p rPrev = rPrev + p.driftCadence * p.driftResidualRate + p.noisePenalty := by
  unfold nextResidual
  have b1 : Nat.ble (sampleThreshold p) p.sampleCount = false :=
    (CoreHelpers.natBle_false_iff _ _).mpr hUnderSample
  rw [b1]
  rfl

/-! ## 3. Drift Cadence Outrun Wall (`probe_cadence_outrun_by_drift_wall`) -/

/-- Named Prop-witness bundling the exact drift-outrun escalation rate, residual breach,
and `Viability.Kernel` refutation. -/
structure DriftOutrunResidualWitness (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState) : Prop where
  sample_ok : sampleThreshold p ≤ p.sampleCount
  rank_ok : p.targetRank ≤ p.probeRank
  drift_surplus_pos : 0 < p.driftCadence * p.driftResidualRate - p.probeGain
  orbit_residual_exact : ∀ n : Nat,
    (discoveryOrbit p s₀ n).residual =
      s₀.residual + n * (p.driftCadence * p.driftResidualRate - p.probeGain)
  breaches_guard : ¬ ViableGuard p maxResidual (discoveryOrbit p s₀ (maxResidual + 1))
  kernel_refuted : ¬ Viability.Kernel (detProcess (stepState p))
    (ViableGuard p maxResidual) s₀

/-- **Probe Cadence Outrun by Drift Wall (Residual Escalation Form):**
Even when static sample sufficiency (`sampleThreshold p ≤ sampleCount`) and rank sufficiency
(`targetRank ≤ probeRank`) hold, whenever accumulated drift over cadence `k` exceeds probe
correction (`probeGain < driftCadence * driftResidualRate`), residual grows linearly without
bound and `Viability.Kernel` is refuted within `maxResidual + 1` cycles. -/
theorem probe_cadence_outrun_by_drift_wall (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState)
    (hSample : sampleThreshold p ≤ p.sampleCount)
    (hRank : p.targetRank ≤ p.probeRank)
    (hOutrun : p.probeGain < p.driftCadence * p.driftResidualRate) :
    DriftOutrunResidualWitness p maxResidual s₀ := by
  let surplus := p.driftCadence * p.driftResidualRate - p.probeGain
  have hSurplusPos : 0 < surplus := sub_pos_of_lt hOutrun
  have hOrbit : ∀ n : Nat,
      (discoveryOrbit p s₀ n).residual = s₀.residual + n * surplus := by
    intro n
    induction n with
    | zero =>
      change s₀.residual = s₀.residual + 0 * surplus
      rw [Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
      rw [discoveryOrbit_succ]
      change nextResidual p (discoveryOrbit p s₀ k).residual = s₀.residual + (k + 1) * surplus
      rw [nextResidual_in_rank_window p _ hSample hRank]
      rw [add_sub_eq_add_sub_of_le (Nat.le_of_lt hOutrun), ih]
      change s₀.residual + k * surplus + surplus = s₀.residual + (k + 1) * surplus
      rw [Nat.succ_mul, Nat.add_assoc]
  have hExceeds : maxResidual < (discoveryOrbit p s₀ (maxResidual + 1)).residual := by
    rw [hOrbit (maxResidual + 1)]
    have hMul : maxResidual + 1 ≤ (maxResidual + 1) * surplus := by
      have h1 : (maxResidual + 1) * 1 ≤ (maxResidual + 1) * surplus :=
        Nat.mul_le_mul_left (maxResidual + 1) hSurplusPos
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one (maxResidual + 1)).symm) h1
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self maxResidual)
      (Nat.le_trans hMul (Nat.le_add_left ((maxResidual + 1) * surplus) s₀.residual))
  have hNotGuard : ¬ ViableGuard p maxResidual (discoveryOrbit p s₀ (maxResidual + 1)) :=
    fun ⟨_, hRes⟩ => Nat.not_lt_of_ge hRes hExceeds
  have hNotKer : ¬ Viability.Kernel (detProcess (stepState p))
      (ViableGuard p maxResidual) s₀ :=
    fun hKer => hNotGuard
      (hKer _ (Viability.reach_detProcess_iterMap (stepState p) (maxResidual + 1) s₀))
  exact ⟨hSample, hRank, hSurplusPos, hOrbit, hNotGuard, hNotKer⟩

/-- Named Prop-witness for reserve depletion whenever cycle outflow exceeds inflow. -/
structure OutflowExceedsInflowWitness (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState) : Prop where
  net_drain_pos : 0 < cycleOutflow p - p.cycleInflow
  orbit_reserve_exact : ∀ n : Nat,
    (discoveryOrbit p s₀ n).reserve =
      s₀.reserve - n * (cycleOutflow p - p.cycleInflow)
  breaches_floor : ¬ ViableGuard p maxResidual (discoveryOrbit p s₀ (s₀.reserve + 1))
  kernel_refuted : ¬ Viability.Kernel (detProcess (stepState p))
    (ViableGuard p maxResidual) s₀

/-- **Reserve Drain Wall (`outflow_exceeds_inflow_wall`):**
Whenever `cycleOutflow p` (probe draw + `k`-step drift draw) strictly exceeds `cycleInflow` and
`0 < safeFloor`, reserve drains to `0 < safeFloor` within `s₀.reserve + 1` cycles, refuting
`Viability.Kernel`. -/
theorem outflow_exceeds_inflow_wall (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState) (hFloor : 0 < p.safeFloor)
    (hDrain : p.cycleInflow < cycleOutflow p) :
    OutflowExceedsInflowWitness p maxResidual s₀ := by
  let netDrain := cycleOutflow p - p.cycleInflow
  have hDrainPos : 0 < netDrain := sub_pos_of_lt hDrain
  have hOrbit : ∀ n : Nat, (discoveryOrbit p s₀ n).reserve = s₀.reserve - n * netDrain := by
    intro n
    induction n with
    | zero =>
      change s₀.reserve = s₀.reserve - 0 * netDrain
      rw [Nat.zero_mul, Nat.sub_zero]
    | succ k ih =>
      rw [discoveryOrbit_succ]
      change (discoveryOrbit p s₀ k).reserve + p.cycleInflow - cycleOutflow p =
        s₀.reserve - (k + 1) * netDrain
      rw [add_sub_eq_sub_sub_of_lt (Nat.le_of_lt hDrain), ih]
      change (s₀.reserve - k * netDrain) - netDrain = s₀.reserve - (k + 1) * netDrain
      rw [Naturals.sub_sub, Nat.succ_mul]
  have hZeroRes : (discoveryOrbit p s₀ (s₀.reserve + 1)).reserve = 0 := by
    rw [hOrbit (s₀.reserve + 1)]
    have hLe : s₀.reserve ≤ (s₀.reserve + 1) * netDrain := by
      have h1 : s₀.reserve + 1 ≤ (s₀.reserve + 1) * netDrain :=
        Nat.le_trans (Nat.le_of_eq (Nat.mul_one (s₀.reserve + 1)).symm)
          (Nat.mul_le_mul_left (s₀.reserve + 1) hDrainPos)
      exact Nat.le_trans (Nat.le_succ s₀.reserve) h1
    exact sub_eq_zero_of_le hLe
  have hNotGuard : ¬ ViableGuard p maxResidual (discoveryOrbit p s₀ (s₀.reserve + 1)) := by
    intro ⟨hRes, _⟩
    rw [hZeroRes] at hRes
    exact Nat.not_lt_of_ge hRes hFloor
  have hNotKer : ¬ Viability.Kernel (detProcess (stepState p))
      (ViableGuard p maxResidual) s₀ :=
    fun hKer => hNotGuard
      (hKer _ (Viability.reach_detProcess_iterMap (stepState p) (s₀.reserve + 1) s₀))
  exact ⟨hDrainPos, hOrbit, hNotGuard, hNotKer⟩

/-! ## 4. Sub-Rank Undershoot Backfire & Rank Overshoot Walls -/

/-- Named Prop-witness bundling one-step sub-rank inhibitory backfire, exact linear residual
accumulation, and `Viability.Kernel` refutation even at zero drift and sustained reserve inflow. -/
structure SubRankBackfireWitness (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState) : Prop where
  sample_ok : sampleThreshold p ≤ p.sampleCount
  rank_undershoot : p.probeRank < p.targetRank
  headroom_ok : cycleOutflow p ≤ p.cycleInflow
  one_step_worsens : s₀.residual < (stepState p s₀).residual
  orbit_residual_ge : ∀ n : Nat,
    s₀.residual + n * p.backfireBoost ≤ (discoveryOrbit p s₀ n).residual
  breaches_guard : ¬ ViableGuard p maxResidual (discoveryOrbit p s₀ (maxResidual + 1))
  kernel_refuted : ¬ Viability.Kernel (detProcess (stepState p))
    (ViableGuard p maxResidual) s₀

/-- **Adaptive Rank Undershoot Backfire (`adaptive_rank_undershoot_backfire`):**
When `probeRank < targetRank` (`0 < backfireBoost`), even if sample count meets `sampleThreshold`,
reserve outflow is covered by `cycleInflow`, and drift rate is zero, probing at sub-rank strictly
worsens the residual in one step (`s₀.residual < (stepState p s₀).residual`) and breaches
`ViableGuard` within `maxResidual + 1` cycles, refuting `Viability.Kernel`. -/
theorem adaptive_rank_undershoot_backfire (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState)
    (hSample : sampleThreshold p ≤ p.sampleCount)
    (hUnder : p.probeRank < p.targetRank)
    (hBoost : 0 < p.backfireBoost)
    (hHeadroom : cycleOutflow p ≤ p.cycleInflow) :
    SubRankBackfireWitness p maxResidual s₀ := by
  have hStepEq : ∀ s : DiscoveryState,
      (stepState p s).residual =
        s.residual + p.driftCadence * p.driftResidualRate + p.backfireBoost :=
    fun s => nextResidual_subrank p s.residual hSample hUnder
  have hOneStep : s₀.residual < (stepState p s₀).residual := by
    rw [hStepEq s₀]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right s₀.residual (p.driftCadence * p.driftResidualRate))
      (Nat.add_lt_add_left hBoost (s₀.residual + p.driftCadence * p.driftResidualRate))
  have hOrbitGe : ∀ n : Nat,
      s₀.residual + n * p.backfireBoost ≤ (discoveryOrbit p s₀ n).residual := by
    intro n
    induction n with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl s₀.residual
    | succ k ih =>
      rw [discoveryOrbit_succ, hStepEq (discoveryOrbit p s₀ k)]
      have hStepGe : (discoveryOrbit p s₀ k).residual + p.backfireBoost ≤
          (discoveryOrbit p s₀ k).residual + p.driftCadence * p.driftResidualRate + p.backfireBoost :=
        Nat.add_le_add_right (Nat.le_add_right _ _) p.backfireBoost
      have hAssoc : s₀.residual + (k + 1) * p.backfireBoost =
          (s₀.residual + k * p.backfireBoost) + p.backfireBoost := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [hAssoc]
      exact Nat.le_trans (Nat.add_le_add_right ih p.backfireBoost) hStepGe
  have hExceeds : maxResidual < (discoveryOrbit p s₀ (maxResidual + 1)).residual := by
    have hMul : maxResidual + 1 ≤ (maxResidual + 1) * p.backfireBoost :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one (maxResidual + 1)).symm)
        (Nat.mul_le_mul_left (maxResidual + 1) hBoost)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self maxResidual)
      (Nat.le_trans hMul
        (Nat.le_trans (Nat.le_add_left _ s₀.residual) (hOrbitGe (maxResidual + 1))))
  have hNotGuard : ¬ ViableGuard p maxResidual (discoveryOrbit p s₀ (maxResidual + 1)) :=
    fun ⟨_, hRes⟩ => Nat.not_lt_of_ge hRes hExceeds
  have hNotKer : ¬ Viability.Kernel (detProcess (stepState p))
      (ViableGuard p maxResidual) s₀ :=
    fun hKer => hNotGuard
      (hKer _ (Viability.reach_detProcess_iterMap (stepState p) (maxResidual + 1) s₀))
  exact ⟨hSample, hUnder, hHeadroom, hOneStep, hOrbitGe, hNotGuard, hNotKer⟩

/-- **Rank Overshoot Draw Wall (`rank_overshoot_drain_wall`):**
When adaptive rank overshoot (`rankDrawUnit * probeRank`) pushes `probeDraw p + driftCadence *
driftStepDraw` strictly above `cycleInflow`, reserve drains below `safeFloor` within `s₀.reserve + 1`
cycles even when sample sufficiency and `targetRank ≤ probeRank` both hold. -/
theorem rank_overshoot_drain_wall (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState)
    (hFloor : 0 < p.safeFloor)
    (hInflowLt : p.cycleInflow < p.baseProbeDraw + p.sampleDrawUnit * p.sampleCount +
      p.rankDrawUnit * p.probeRank + p.driftCadence * p.driftStepDraw) :
    OutflowExceedsInflowWitness p maxResidual s₀ :=
  outflow_exceeds_inflow_wall p maxResidual s₀ hFloor hInflowLt

/-- Named Prop-witness for subthreshold sample estimation noise escalation. -/
structure SubthresholdSampleWitness (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState) : Prop where
  sample_subthreshold : p.sampleCount < sampleThreshold p
  one_step_worsens : s₀.residual < (stepState p s₀).residual
  orbit_residual_ge : ∀ n : Nat,
    s₀.residual + n * p.noisePenalty ≤ (discoveryOrbit p s₀ n).residual
  breaches_guard : ¬ ViableGuard p maxResidual (discoveryOrbit p s₀ (maxResidual + 1))
  kernel_refuted : ¬ Viability.Kernel (detProcess (stepState p))
    (ViableGuard p maxResidual) s₀

/-- **Subthreshold Sample Noise Wall (`subthreshold_sample_noise_wall`):**
When `sampleCount < sampleThreshold p` (`0 < noisePenalty`), finite-sample error escalates the
residual by at least `noisePenalty` per cycle and refutes `Viability.Kernel` within
`maxResidual + 1` steps. -/
theorem subthreshold_sample_noise_wall (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState)
    (hUnderSample : p.sampleCount < sampleThreshold p)
    (hPenalty : 0 < p.noisePenalty) :
    SubthresholdSampleWitness p maxResidual s₀ := by
  have hStepEq : ∀ s : DiscoveryState,
      (stepState p s).residual =
        s.residual + p.driftCadence * p.driftResidualRate + p.noisePenalty :=
    fun s => nextResidual_subthreshold_sample p s.residual hUnderSample
  have hOneStep : s₀.residual < (stepState p s₀).residual := by
    rw [hStepEq s₀]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right s₀.residual (p.driftCadence * p.driftResidualRate))
      (Nat.add_lt_add_left hPenalty (s₀.residual + p.driftCadence * p.driftResidualRate))
  have hOrbitGe : ∀ n : Nat,
      s₀.residual + n * p.noisePenalty ≤ (discoveryOrbit p s₀ n).residual := by
    intro n
    induction n with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl s₀.residual
    | succ k ih =>
      rw [discoveryOrbit_succ, hStepEq (discoveryOrbit p s₀ k)]
      have hStepGe : (discoveryOrbit p s₀ k).residual + p.noisePenalty ≤
          (discoveryOrbit p s₀ k).residual + p.driftCadence * p.driftResidualRate + p.noisePenalty :=
        Nat.add_le_add_right (Nat.le_add_right _ _) p.noisePenalty
      have hAssoc : s₀.residual + (k + 1) * p.noisePenalty =
          (s₀.residual + k * p.noisePenalty) + p.noisePenalty := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [hAssoc]
      exact Nat.le_trans (Nat.add_le_add_right ih p.noisePenalty) hStepGe
  have hExceeds : maxResidual < (discoveryOrbit p s₀ (maxResidual + 1)).residual := by
    have hMul : maxResidual + 1 ≤ (maxResidual + 1) * p.noisePenalty :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one (maxResidual + 1)).symm)
        (Nat.mul_le_mul_left (maxResidual + 1) hPenalty)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self maxResidual)
      (Nat.le_trans hMul
        (Nat.le_trans (Nat.le_add_left _ s₀.residual) (hOrbitGe (maxResidual + 1))))
  have hNotGuard : ¬ ViableGuard p maxResidual (discoveryOrbit p s₀ (maxResidual + 1)) :=
    fun ⟨_, hRes⟩ => Nat.not_lt_of_ge hRes hExceeds
  have hNotKer : ¬ Viability.Kernel (detProcess (stepState p))
      (ViableGuard p maxResidual) s₀ :=
    fun hKer => hNotGuard
      (hKer _ (Viability.reach_detProcess_iterMap (stepState p) (maxResidual + 1) s₀))
  exact ⟨hUnderSample, hOneStep, hOrbitGe, hNotGuard, hNotKer⟩

/-! ## 5. Constructive Feasible Discovery Cone Viability & Reserve Ledger -/

/-- Named Prop-witness bundling `Modal.Closed`, `Viability.Certificate`, `Viability.Kernel`,
`Modal.Gfp`, and universal `Trace` safety inside the feasible discovery cone. -/
structure FeasibleConeViabilityWitness (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState) : Prop where
  cone_feasible : FeasibleCone p
  initial_viable : ViableGuard p maxResidual s₀
  modal_closed : Closed (detStepRel p) (ViableGuard p maxResidual)
  viability_cert : Viability.Certificate (detProcess (stepState p))
    (ViableGuard p maxResidual) (ViableGuard p maxResidual)
  viability_kernel : Viability.Kernel (detProcess (stepState p))
    (ViableGuard p maxResidual) s₀
  modal_gfp : Gfp (guardBoxOp (detStepRel p) (ViableGuard p maxResidual)) s₀
  trace_viable : ∀ s', (∃ as, Trace (detProcess (stepState p)) s₀ as s') →
    ViableGuard p maxResidual s'

/-- One-step closure of `ViableGuard p maxResidual` under `stepState p` inside `FeasibleCone`. -/
theorem stepState_preserves_viableGuard {p : FourWayPhaseParams} {maxResidual : Nat}
    (hCone : FeasibleCone p) {s : DiscoveryState}
    (hViable : ViableGuard p maxResidual s) :
    ViableGuard p maxResidual (stepState p s) := by
  refine ⟨?_, ?_⟩
  · exact Nat.le_trans hViable.1 (le_add_sub_of_le hCone.headroom_sustained)
  · change nextResidual p s.residual ≤ maxResidual
    rw [nextResidual_in_rank_window p s.residual hCone.sample_sufficient hCone.rank_sufficient]
    exact Nat.le_trans (add_sub_le_of_le hCone.drift_contained) hViable.2

/-- **Feasible Discovery Cone Preserves Viability (`feasible_discovery_cone_preserves_viability`):**
Whenever the four-way cone condition `FeasibleCone p` holds and the initial state `s₀`
satisfies `ViableGuard p maxResidual s₀`, `ViableGuard` is `Modal.Closed` under `detStepRel p`,
certifies `Viability.Kernel` and `Modal.Gfp`, and holds along every finite `Generative.Trace`. -/
theorem feasible_discovery_cone_preserves_viability (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState) (hCone : FeasibleCone p)
    (hInit : ViableGuard p maxResidual s₀) :
    FeasibleConeViabilityWitness p maxResidual s₀ := by
  have hClosed : Closed (detStepRel p) (ViableGuard p maxResidual) := by
    intro s hs t ⟨_, hStep⟩
    subst hStep
    exact stepState_preserves_viableGuard hCone hs
  have hCert : Viability.Certificate (detProcess (stepState p))
      (ViableGuard p maxResidual) (ViableGuard p maxResidual) :=
    ⟨fun _ hs => hs, closed_iff_process_invariant.mp hClosed⟩
  have hKer : Viability.Kernel (detProcess (stepState p))
      (ViableGuard p maxResidual) s₀ :=
    hCert.kernel hInit
  have hGfp : Gfp (guardBoxOp (detStepRel p) (ViableGuard p maxResidual)) s₀ :=
    Viability.kernel_iff_gfp.mp hKer
  have hTrace : ∀ s', (∃ as, Trace (detProcess (stepState p)) s₀ as s') →
      ViableGuard p maxResidual s' :=
    fun s' hReach => hKer s' hReach
  exact ⟨hCone, hInit, hClosed, hCert, hKer, hGfp, hTrace⟩

/-- Constructive infinite `Becoming.Run` iterating `stepState p` from `s₀`. -/
def feasibleConeRun (p : FourWayPhaseParams) (s₀ : DiscoveryState) :
    Run (detProcess (stepState p)) where
  state := discoveryOrbit p s₀
  act := fun _ => ()
  step := fun n => discoveryOrbit_succ p s₀ n

/-- Every step along `feasibleConeRun p s₀` remains inside `ViableGuard p maxResidual`. -/
theorem feasibleConeRun_viable (p : FourWayPhaseParams) (maxResidual : Nat)
    (s₀ : DiscoveryState) (hCone : FeasibleCone p)
    (hInit : ViableGuard p maxResidual s₀) (n : Nat) :
    ViableGuard p maxResidual ((feasibleConeRun p s₀).state n) :=
  (feasible_discovery_cone_preserves_viability p maxResidual s₀ hCone hInit).viability_kernel.run
    (feasibleConeRun p s₀) n

/-- Paired-additive `Becoming.Kernel.DissipativeOpen.DiscreteDissipative` residual ledger inside
the sample-and-rank window (`sampleThreshold p ≤ sampleCount` and `targetRank ≤ probeRank`),
recording exact single-step balance `s'.residual + outRate = s.residual + drift`. -/
def coneResidualDissipative (p : FourWayPhaseParams)
    (hSample : sampleThreshold p ≤ p.sampleCount)
    (hRank : p.targetRank ≤ p.probeRank) :
    DiscreteDissipative Nat natOrderedScale DiscoveryState Unit Nat :=
  DiscreteDissipative.ofDet
    (fun s _ => stepState p s)
    (fun s _ => s.residual)
    (fun s => s.residual)
    (fun _ _ => p.driftCadence * p.driftResidualRate)
    (fun _ r =>
      if Nat.ble (r + p.driftCadence * p.driftResidualRate) p.probeGain then
        r + p.driftCadence * p.driftResidualRate
      else
        p.probeGain)
    (fun s _ => by
      change nextResidual p s.residual +
          (if Nat.ble (s.residual + p.driftCadence * p.driftResidualRate) p.probeGain then
            s.residual + p.driftCadence * p.driftResidualRate
          else
            p.probeGain) ≤
        s.residual + p.driftCadence * p.driftResidualRate
      rw [nextResidual_in_rank_window p s.residual hSample hRank]
      cases hBle : Nat.ble (s.residual + p.driftCadence * p.driftResidualRate) p.probeGain with
      | true =>
        have hLe : s.residual + p.driftCadence * p.driftResidualRate ≤ p.probeGain :=
          (CoreHelpers.natBle_true_iff _ _).mp hBle
        rw [sub_eq_zero_of_le hLe, Nat.zero_add]
        exact Nat.le_refl _
      | false =>
        have hLt : p.probeGain < s.residual + p.driftCadence * p.driftResidualRate :=
          (CoreHelpers.natBle_false_iff _ _).mp hBle
        have hEq : (s.residual + p.driftCadence * p.driftResidualRate - p.probeGain) +
            p.probeGain = s.residual + p.driftCadence * p.driftResidualRate := by
          rw [Nat.add_comm]
          exact add_sub_of_le (Nat.le_of_lt hLt)
        exact Nat.le_of_eq hEq)

/-- Under `FeasibleCone p`, `coneResidualDissipative` is neutral (`inRate ≤ outRate`)
at every state, yielding a `Modal.Gfp` viability certificate via
`Becoming.Kernel.DissipativeOpen.neutral_pair_gfp_viability`. -/
theorem coneResidualDissipative_gfp_viability (p : FourWayPhaseParams) (maxResidual : Nat)
    (hCone : FeasibleCone p) {s₀ : DiscoveryState}
    (hRes : s₀.residual ≤ maxResidual) :
    Gfp (guardBoxOp
      ((coneResidualDissipative p hCone.sample_sufficient hCone.rank_sufficient).allowedStepRel
        (fun _ _ => True))
      (fun s => s.residual ≤ maxResidual)) s₀ := by
  let D := coneResidualDissipative p hCone.sample_sufficient hCone.rank_sufficient
  have hNeutral : ∀ s u, True → D.inRate u (D.out s u) ≤ D.outRate u (D.out s u) := by
    intro s _ _
    change p.driftCadence * p.driftResidualRate ≤
      if Nat.ble (s.residual + p.driftCadence * p.driftResidualRate) p.probeGain then
        s.residual + p.driftCadence * p.driftResidualRate
      else
        p.probeGain
    cases hBle : Nat.ble (s.residual + p.driftCadence * p.driftResidualRate) p.probeGain with
    | true =>
      exact Nat.le_add_left (p.driftCadence * p.driftResidualRate) s.residual
    | false =>
      exact hCone.drift_contained
  exact (neutral_pair_gfp_viability D maxResidual natOrderedScale_rightCancellative
    hNeutral (fun _ hx => hx) hRes).1

/-! ## 6. Concrete Inhabited Witnesses & Countermodels -/

/-- Concrete configuration where drift cadence `k = 4` (`4 * 3 = 12 > 8 = probeGain`) outruns
probe correction despite sufficient samples (`N = 12 ≥ 12`) and rank (`r = 2 ≥ 2`). -/
def driftOutrunParams : FourWayPhaseParams where
  sampleCount := 12
  probeRank := 2
  targetRank := 2
  ambientDim := 3
  polyDeg := 2
  driftCadence := 4
  baseProbeDraw := 1
  sampleDrawUnit := 1
  rankDrawUnit := 1
  driftStepDraw := 1
  driftResidualRate := 3
  probeGain := 8
  backfireBoost := 2
  noisePenalty := 3
  cycleInflow := 20
  safeFloor := 5

/-- Initial viable state for `driftOutrunParams` (`reserve = 10 ≥ 5`, `residual = 0 ≤ 5`). -/
def viableStartState : DiscoveryState where
  reserve := 10
  residual := 0
  resolvedRank := 2
  cycle := 0

/-- **Inhabited Drift-Outrun Countermodel (`driftOutrunCountermodel`):**
Exhibits `driftOutrunParams` (`N = 12 ≥ 12`, `r = 2 ≥ 2`, `maxResidual = 5`) breaching
`ViableGuard` at cycle `6` (`residual = 24 > 5`) and refuting `Viability.Kernel`. -/
theorem driftOutrunCountermodel :
    DriftOutrunResidualWitness driftOutrunParams 5 viableStartState :=
  probe_cadence_outrun_by_drift_wall driftOutrunParams 5 viableStartState
    (by decide) (by decide) (by decide)

/-- Concrete configuration with sub-rank undershoot (`probeRank = 1 < 2 = targetRank`),
zero drift (`driftResidualRate = 0`), sufficient samples (`N = 12`), and full inflow (`cycleInflow = 20`). -/
def subRankBackfireParams : FourWayPhaseParams where
  sampleCount := 12
  probeRank := 1
  targetRank := 2
  ambientDim := 3
  polyDeg := 2
  driftCadence := 1
  baseProbeDraw := 1
  sampleDrawUnit := 1
  rankDrawUnit := 1
  driftStepDraw := 1
  driftResidualRate := 0
  probeGain := 8
  backfireBoost := 3
  noisePenalty := 3
  cycleInflow := 20
  safeFloor := 5

/-- **Inhabited Sub-Rank Backfire Countermodel (`subRankBackfireCountermodel`):**
Even at zero drift and sustained reserve inflow, `probeRank = 1 < 2` strictly worsens
`residual` (`0 < 3`) in one step and refutes `Viability.Kernel`. -/
theorem subRankBackfireCountermodel :
    SubRankBackfireWitness subRankBackfireParams 5 viableStartState :=
  adaptive_rank_undershoot_backfire subRankBackfireParams 5 viableStartState
    (by decide) (by decide) (by decide) (by decide)

/-- Concrete configuration where adaptive rank overshoot (`probeRank = 8 > 3 = ambientDim`)
inflates `probeDraw = 1 + 12 + 16 = 29`, pushing `cycleOutflow = 30 > 20 = cycleInflow`. -/
def rankOvershootParams : FourWayPhaseParams where
  sampleCount := 12
  probeRank := 8
  targetRank := 2
  ambientDim := 3
  polyDeg := 2
  driftCadence := 1
  baseProbeDraw := 1
  sampleDrawUnit := 1
  rankDrawUnit := 2
  driftStepDraw := 1
  driftResidualRate := 1
  probeGain := 8
  backfireBoost := 2
  noisePenalty := 3
  cycleInflow := 20
  safeFloor := 5

/-- **Inhabited Rank-Overshoot Drain Countermodel (`rankOvershootCountermodel`):**
Rank overshoot drains reserve from `10` to `0 < 5` within `11` steps, refuting `Viability.Kernel`. -/
theorem rankOvershootCountermodel :
    OutflowExceedsInflowWitness rankOvershootParams 5 viableStartState :=
  rank_overshoot_drain_wall rankOvershootParams 5 viableStartState (by decide) (by decide)

/-- Concrete configuration inside the feasible four-way discovery cone:
`N = 12 ≥ 12`, `r = 2 ∈ [2, 3]`, `k = 2`, `2 * 3 = 6 ≤ 8 = probeGain`,
`cycleOutflow = (1 + 12 + 2) + 2 * 1 = 17 ≤ 20 = cycleInflow`. -/
def feasibleConeParams : FourWayPhaseParams where
  sampleCount := 12
  probeRank := 2
  targetRank := 2
  ambientDim := 3
  polyDeg := 2
  driftCadence := 2
  baseProbeDraw := 1
  sampleDrawUnit := 1
  rankDrawUnit := 1
  driftStepDraw := 1
  driftResidualRate := 3
  probeGain := 8
  backfireBoost := 2
  noisePenalty := 3
  cycleInflow := 20
  safeFloor := 5

/-- **Inhabited Feasible Discovery Cone Witness (`feasibleDiscoveryConeWitness`):**
Constructively certifies `Modal.Closed`, `Viability.Certificate`, `Viability.Kernel`,
`Modal.Gfp`, and eternal `Trace` viability for `feasibleConeParams` from `viableStartState`. -/
theorem feasibleDiscoveryConeWitness :
    FeasibleConeViabilityWitness feasibleConeParams 5 viableStartState :=
  feasible_discovery_cone_preserves_viability feasibleConeParams 5 viableStartState
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide⟩

end FiniteSampleNonlinearDiscovery
