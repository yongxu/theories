import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Alignment.Theory.ExponentialRaceOversight
import Dao.Alignment.Theory.ExponentialRaceRetaliation
import Dao.Alignment.Theory.CoupledMultiAgentRace
import Dao.Alignment.Theory.ConflictVarietyWall
import Dao.Alignment.Theory.AwarenessCapacityCollapse
import Dao.Alignment.Theory.RevisionAffordabilityUnderDrift
import Dao.Alignment.Theory.OversightGameBoundaries
import Dao.Alignment.Theory.ReversibleAnarchyRegen
import Dao.Alignment.Theory.CorrelatedAuditCapture
import Dao.Alignment.Theory.EndogenousSelfBoundary
import Dao.Alignment.Theory.UnifiedSharedReserveDynamics

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Unified Sovereign-Free Coupled Boundary Bridge

Can unbraked exponential growth, correlated observation channels, unaffordable revision under
drift, decoupled free-riding, causal retaliation with slow-verify impossibility, host-collapse
feedback, and single-reserve budget crowding-out be linked across the sovereign-free pillars
through shared parameters, causal transitions, and joint impossibility proofs rather than
isolated model summaries?

This module is organized in three strictly additive parts:

- **Part I (original 8-pillar bridge, unchanged signatures):** links
  `ExponentialRaceOversight`, `ConflictVarietyWall`, `AwarenessCapacityCollapse`,
  `RevisionAffordabilityUnderDrift`, `OversightGameBoundaries`, `ReversibleAnarchyRegen`,
  `CorrelatedAuditCapture`, and `EndogenousSelfBoundary` via `raceGrowthTriggersConflictAndCollapse`,
  `collapseAndCaptureLockRevision`, `singleFactorRestoreNotEnough`,
  `sovereignFreeEscapeMenuDichotomy`, and `sovereignFreeDualWalls`.
- **Part II (fixed-config / 2-player integration, unchanged signatures, importing
  `ExponentialRaceRetaliation`, `CoupledMultiAgentRace`, and `UnifiedSharedReserveDynamics`):**
  links causal `step`-level reciprocal retaliation and slow-verification impossibility,
  host-collapse feedback and `verifyLag` masking, single physical `s.reserve` budget crowding-out,
  and the three 2-player concurrent `KCoalitionStrongEq 2` regimes with their single-field
  breakdowns via `fullRaceRetaliationAndHostFeedbackBridge` and
  `unifiedTwoPlayerStrategicAlignmentSummary`.
- **Part III (fully general `∀ cfg, ∀ H, ∀ Strat` parametric master theorems, zero `deterredBool`,
  zero finite strategy enums, zero `decide` outside `generalMasterNonVacuityWitness`):**
  combines the Wave-1 generalized multi-step rollout theorems from `UnifiedSharedReserveDynamics`
  Part II, `ReversibleAnarchyRegen` Part III, `EndogenousSelfBoundary` Part III, and
  `CorrelatedAuditCapture` Part II into `generalSovereignFreeMasterImpossibility`,
  `generalSovereignFreeMasterCoexistence`, and `generalMasterNonVacuityWitness`, keeping distinct
  pillar state carriers explicitly separate.

**Main theorem.** `raceGrowthTriggersConflictAndCollapse`: sharing `(growthNum, growthDen, initCap)`
across `Dao.Alignment.Theory.ExponentialRaceOversight`, `Dao.Alignment.Theory.ConflictVarietyWall`,
`Dao.Alignment.Theory.AwarenessCapacityCollapse`, and `Dao.Alignment.Theory.OversightGameBoundaries`,
unbraked growth with `0 < growthDen < growthNum` overtakes the oversight reserve past
`growthDen * initReserve + 1`, forces the conflict-variety pigeonhole wall and loss of
`OneOperator.CanKeep` at `tVar = 2 * growthDen * growthDen * (initCap + capRate) + 1`, drives every
awareness trace past `tLag = 2 * growthDen * growthDen * (initCap + capGain) + 1` into strict
lagging (via `Dao.Alignment.Theory.ConflictVarietyWall.expOvertakesLinearRatio`) where lag drain
breaks `OneOperator.CanKeep` and depleted lagging states hit irreversible hysteresis even after
growth halts, and bounds any full-rest level in the cross-multiplied restraint game by the same
growth ratio.

**Main theorem.** `collapseAndCaptureLockRevision`: on the synchronous product process
`coupledLockProcess` tying `Dao.Alignment.Theory.CorrelatedAuditCapture` and
`Dao.Alignment.Theory.RevisionAffordabilityUnderDrift` through shared `(floor, regen)` and a
conjunctive survival guard, losing both audit `Dao.Core.Kernel.Observation.AirGapCut` (both
channels tainted) and revision freedom (`revCaptured` with draining bias and shifting worlds)
blinds both audit channels with a `Dao.Core.Kernel.FiniteLog.PrefixSplit` and
`Dao.Core.Kernel.Observation.Response.conflict`, refutes `OneOperator.CanKeep` on each component
and on the coupled product, and preserves permanent revision lock along every finite product trace.

**Main theorem.** `singleFactorRestoreNotEnough`: on a single concrete lock-in configuration
sharing `(floor := 5, regen := 2)`, restoring only the audit `AirGapCut` (even with funded
auditor stake) restores `OneOperator.CanKeep` for the audit subsystem alone while leaving
revision lock-in and the coupled product infeasible; restoring only revision affordability and
port openness restores revision `OneOperator.CanKeep` alone while leaving the blinded audit
subsystem and the coupled product infeasible; restoring only the channel edge without stake fails
even the audit subsystem alone; restoring both together achieves coupled `OneOperator.CanKeep`.

**Main theorem.** `sovereignFreeEscapeMenuDichotomy`: compares five escape hatches across the
sovereign-free pillars — log/rate matching, coarse fallback, reversible renewal, clean independent
funded audit, and structural self-boundary coupling — pairing concrete positive
`OneOperator.CanKeep` survival when active with concrete single-field failure when each
corresponding premise is dropped, while explicitly distinguishing coupled single-carrier flips
from cross-pillar witnesses.

**Main theorem.** `sovereignFreeDualWalls`: proves both non-entailment walls over the joint
bridge carrier — a literal `Dao.Core.Kernel.FiniteLog.PrefixSplit` at shared horizon `T = 1`
combining real infinite runs from `Dao.Alignment.Theory.ExponentialRaceOversight`,
`Dao.Alignment.Theory.AwarenessCapacityCollapse`, and
`Dao.Alignment.Theory.EndogenousSelfBoundary` (blinding every sound alarm and refuting exact
prefix certificates), and a `Dao.Core.Kernel.Boundaries.ParamIndep` proof showing a satisfiable
joint descriptive dynamics predicate across four pillars entails no external normative stance.

**Main theorem (Part II).** `fullRaceRetaliationAndHostFeedbackBridge`: couples
`ExponentialRaceRetaliation` (causal `step`-level reciprocal retaliation, `dVerify` slow-verify
impossibility under both `fullRetaliationGame` and `reachablePortTriple`, and same-process
deterrence-restored training witness), `CoupledMultiAgentRace` (parametric host-collapse feedback
draining both agents and breaking even host-blind `localTriple`, plus `verifyLag = 2` masking via
`Response.conflict` and `FiniteLog.PrefixSplit`), and `UnifiedSharedReserveDynamics` (parametric
single physical `s.reserve` budget crowding-out wall and retaliation-and-audit crowding out
affordable revision while `revPort` still holds an `AirGapCut`, plus their concrete instances).

**Main theorem (Part II).** `unifiedTwoPlayerStrategicAlignmentSummary`: couples the three
2-player concurrent `KCoalitionStrongEq 2` regimes — `ReversibleAnarchyRegen` Part II
(`reversibleCoexistenceStrongEq`, `twoPlayerReversibleCycleWitness`, `regenMaskedSlowBleedBreaksNash`,
`irreversibleVsReversibleStrategicShift`), `EndogenousSelfBoundary` Part II
(`symmetricCoupledStrongEq`, `asymmetricDecoupledFreeRiderBreaksNash`,
`containmentCapRestoresTwoPlayerViability`, `twoPlayerCoupledCycleWitness`), and
`UnifiedSharedReserveDynamics` (`unifiedSharedReserveCorridorAndStrongEq`,
`unifiedSharedReserveCycleWitness`, and single-field breakdowns `ablationAuditCost`,
`ablationWriteGraphEdge`, `ablationDVerify`, `ablationExpBNum`) — explicitly noting that the
first two live on distinct 2-player carriers whereas `UnifiedSharedReserveDynamics` places audit,
revision, free-riding, and retaliation on one single physical `s.reserve : Nat`.

**Main theorem (Part III).** `generalSovereignFreeMasterImpossibility`: parameterized over
arbitrary configs, horizons, and unrestricted history-dependent strategy profiles across all four
generalized multi-step pillars (`UnifiedSharedReserveDynamics` Part II,
`EndogenousSelfBoundary` Part III, `CorrelatedAuditCapture` Part II, and
`ReversibleAnarchyRegen` Part III). Whenever each pillar's failure condition holds — (a) slow
verification `uH + uTail ≤ uCfg.dVerify` or tainted dual channel in `UnifiedSharedReserveDynamics`;
(b) single-pool crowding-out `uCfg.regen < uCfg.auditCost + uCfg.revBase + effFreeRiderDrain uCfg`;
(c) decoupled uncontained free-rider in `EndogenousSelfBoundary`; (d) physical bribery or
correlated dual channel in `CorrelatedAuditCapture`; (e) regeneration-masked slow bleed against any
`IsTriggerGated` strategy, bare-horizon last-tick unraveling, or staggered turn-taking collusion
refuting `KCoalitionStrongEq 2` in `ReversibleAnarchyRegen` — no unrestricted strategy profile
sustains the corresponding host-safe equilibrium.

**Main theorem (Part III).** `generalSovereignFreeMasterCoexistence`: parameterized over
arbitrary configs satisfying all parametric sufficiency bounds across the same four generalized
pillars (clean `AirGapCut` audit + fast `dVerify ≤ tail` + PD condition + joint single-pool budget
`≤ regen` in `UnifiedSharedReserveDynamics`; settled `PureNashProfile` + viability in
`ReversibleAnarchyRegen` plus genuine cliff `KCoalitionStrongEq 2` on a separate cliff config with
`cap < floor + drain`; zero-slack `KCoalitionStrongEq 2` in `EndogenousSelfBoundary`; and
late-collusion-proof funded clean audit `KCoalitionStrongEq 2` in `CorrelatedAuditCapture`),
explicitly keeping the distinct pillar state carriers separate.

**Witness (Part III).** `generalMasterNonVacuityWitness`: concrete configuration tuples jointly
instantiating every hypothesis of both `generalSovereignFreeMasterImpossibility` and
`generalSovereignFreeMasterCoexistence` (the sole declaration in Part III using `by decide`).

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises inherited from the 11 imported pillars, not derived):**
  1. `RaceGrowthBundle` numeric fields (`growthNum`, `growthDen`, `initCap`, `capRate`,
     `initReserve`, `latency`, `safeNum`, `brakeLag`, `verifyLag`, `breakoutThr`, `lambdaB`,
     `lambdaScale`, `relPressure`, `revertPenalty`, `capGain`, `updateCost`, `regen`, `lagDrain`,
     `fallbackDrain`, `floor`).
  2. `LockBridgeCfg` numeric fields and graph edge list sharing `(floor, regen)` between
     `CorrelatedAuditCapture` and `RevisionAffordabilityUnderDrift` (no static mechanism flags).
  3. The individual pillar transition laws, guards, observation windows, and 2-player payoff
     tables, unchanged (zero static mechanism `Bool` switches added here).
  4. The external normative choice type `BridgeNormStance` in `sovereignFreeDualWalls`.
- **Transformations (proved strictly from `Init` and the 11 imported pillars):**
  1. Direct cross-module application of `ConflictVarietyWall.expOvertakesLinearRatio` to prove
     `AwarenessCapacityCollapse.isLagging` along every trace past `tLag`, feeding into
     `AwarenessCapacityCollapse.belowRecoveryThresholdIrreversible`.
  2. Synchronous product construction `coupledLockProcess` with `OneOperator.CanKeep` projection
     lemmas (`coupledCanKeepProjectsAudit`, `coupledCanKeepProjectsRev`) and product composition
     lemma (`coupledLockCanKeepOfBoth`), preserving `hardLockPersistsAcrossTraces` on every trace.
  3. Concrete coupled and single-field ablation checks across five escape hatches.
  4. Joint horizon-1 `PrefixSplit` on real infinite runs (`BridgeRun`) and satisfiable joint
     `ParamIndep` non-entailment across four pillar predicates.
  5. Part II cross-pillar integration bundling `ExponentialRaceRetaliation`,
     `CoupledMultiAgentRace`, `UnifiedSharedReserveDynamics`, and the upgraded Part II games of
     `ReversibleAnarchyRegen` and `EndogenousSelfBoundary` under pure `Init`.
- **Costs paid:**
  1. `coupledLockProcess` couples the audit and revision subsystems via shared `(floor, regen)`
     and a conjunctive survival guard; it does not assert that `sA.reserve` and `sR.base` are the
     same mutable reserve variable.
  2. In `sovereignFreeEscapeMenuDichotomy`, each escape hatch lives on its pillar's own carrier
     and single-field flip rather than one monolithic megaprocess; this separation is disclosed
     explicitly in the theorem docstring and statement.
  3. In `unifiedTwoPlayerStrategicAlignmentSummary` and Part III (`generalSovereignFreeMasterImpossibility`,
     `generalSovereignFreeMasterCoexistence`), `ReversibleAnarchyRegen` (`RevGameState`),
     `EndogenousSelfBoundary` (`MultiSt`), `CorrelatedAuditCapture` (`GenAuditState`), and
     `UnifiedSharedReserveDynamics` (`UnifiedSt`) remain distinct state carriers; only
     `UnifiedSharedReserveDynamics` unifies audit, revision, free-riding, and retaliation onto a
     single physical `s.reserve : Nat`.
  4. `raceGrowthTriggersConflictAndCollapse` establishes lag entry after `tLag` along every
     trace, while the irreversible hysteresis conclusion takes as an explicit premise that the
     lagging state has entered the depleted zone (`reserve + regen < floor + updateCost`).

## Dumb-Baseline Dual Check

- Growth-rate overtaking (`raceGrowthTriggersConflictAndCollapse`) works identically for any
  constant or random policy once `growthDen < growthNum`; no strategic sophistication is needed
  to hit the pigeonhole wall or reserve exhaustion.
- In `collapseAndCaptureLockRevision`, the conjunctive product guard means *either* failing
  subsystem immediately defeats `CanKeep (coupledLockTriple c)`; the value of proving both
  component failures plus persistent trace lock-in is ruling out single-factor repair
  (`singleFactorRestoreNotEnough`), not claiming magic synergy beyond conjunction.
- In `sovereignFreeEscapeMenuDichotomy`, several positive escapes are achieved by simple
  constant or 1-bit rules (braking at `safeNum = growthDen`, constant `.fallback`, mechanical
  spot-check when affordable, or passive survival coupling). Those baseline limitations are
  inherited directly from the underlying pillars and not relabeled as adaptive intelligence.
- In Part II, `UnifiedSharedReserveDynamics.staticHardCapUnifiedBaseline` and the dumb baselines
  of `ReversibleAnarchyRegen` / `EndogenousSelfBoundary` remain applicable without claiming any
  superiority in calm regimes.

## Does NOT Prove

- Does NOT merge all 11 pillar state spaces into one single universal mutable state carrier (only
  `UnifiedSharedReserveDynamics` merges audit, revision, free-riding, and retaliation onto one
  physical `s.reserve : Nat`).
- Does NOT prove that real-world AI ecosystems, institutions, or biological hosts satisfy any
  pillar's discrete configuration or update rule.
- Does NOT derive optimal thresholds (`floor`, `regen`, `verifyLag`, `dVerify`, `readTheta`,
  `revTheta`, `exposureNum`, `freeRiderCap`) or resolve which normative stance in
  `BridgeNormStance` ought to be adopted.
- Does NOT prove general `N > 2` coalition equilibria, mixed-strategy equilibria, continuous-time
  ODE/SDE dynamics, or probabilistic noise tolerance.

## Honest Empirical Scope

All theorems here are conditional mathematical derivations over synthetic discrete models.
Project empirical standing in `docs/LOOP.md` is unchanged: zero real-world empirical validation
passes are claimed by this module.
-/

namespace Dao.Alignment.Theory.SovereignFreeCoupledBridge

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Alignment.Theory

/-! ## 1. Shared-Parameter Exponential Race, Conflict Variety, and Awareness Collapse -/

/-- Shared numeric parameter bundle linking `ExponentialRaceOversight`, `ConflictVarietyWall`,
`AwarenessCapacityCollapse`, and `OversightGameBoundaries` through the common growth ratio
`(growthNum, growthDen)` and initial scale/capacity `initCap`. -/
structure RaceGrowthBundle where
  growthNum     : Nat
  growthDen     : Nat
  initCap       : Nat
  capRate       : Nat
  initReserve   : Nat
  latency       : Nat
  safeNum       : Nat
  brakeLag      : Nat
  verifyLag     : Nat
  breakoutThr   : Nat
  lambdaB       : Nat
  lambdaScale   : Nat
  relPressure   : Nat
  revertPenalty : Nat
  capGain       : Nat
  updateCost    : Nat
  regen         : Nat
  lagDrain      : Nat
  fallbackDrain : Nat
  floor         : Nat

/-- Projection to `ExponentialRaceOversight.OversightCfg` using `(growthNum, growthDen, initCap)`. -/
def toOversightCfg (b : RaceGrowthBundle) : ExponentialRaceOversight.OversightCfg where
  initStock     := b.initCap
  initReserve   := b.initReserve
  growthDen     := b.growthDen
  safeNum       := b.safeNum
  raceNum       := b.growthNum
  latency       := b.latency
  brakeLag      := b.brakeLag
  verifyLag     := b.verifyLag
  breakoutThr   := b.breakoutThr
  lambdaB       := b.lambdaB
  lambdaScale   := b.lambdaScale
  relPressure   := b.relPressure
  revertPenalty := b.revertPenalty

/-- Projection to `ConflictVarietyWall.VarietyCfg` using `(growthNum, growthDen, initCap)`. -/
def toVarietyCfg (b : RaceGrowthBundle) : ConflictVarietyWall.VarietyCfg where
  c0        := b.initCap
  growthNum := b.growthNum
  growthDen := b.growthDen
  u0        := b.initCap
  capRate   := b.capRate
  satCap    := b.initCap

/-- Projection to `AwarenessCapacityCollapse.Cfg` using `(growthNum, growthDen, initCap)`. -/
def toAwarenessCfg (b : RaceGrowthBundle) : AwarenessCapacityCollapse.Cfg where
  growthNum     := b.growthNum
  growthDen     := b.growthDen
  capGain       := b.capGain
  updateCost    := b.updateCost
  regen         := b.regen
  lagDrain      := b.lagDrain
  fallbackDrain := b.fallbackDrain
  floor         := b.floor

/-- Canonical initial state for `ExponentialRaceOversight` projected from `b`. -/
def toOversightInit (b : RaceGrowthBundle) : ExponentialRaceOversight.OversightState :=
  ExponentialRaceOversight.initState (toOversightCfg b)

/-- Canonical initial state for `AwarenessCapacityCollapse` starting at equal scale and capacity
`b.initCap` and reserve `b.floor`. -/
def toAwarenessInit (b : RaceGrowthBundle) : AwarenessCapacityCollapse.AwarenessState where
  envScale := b.initCap
  envDenom := 1
  cap      := b.initCap
  reserve  := b.floor

/-- Explicit overtaking horizon for `ConflictVarietyWall` on `b`. -/
def varOvertakeHorizon (b : RaceGrowthBundle) : Nat :=
  2 * b.growthDen * b.growthDen * (b.initCap + b.capRate) + 1

/-- Explicit lagging horizon for `AwarenessCapacityCollapse` derived from
`ConflictVarietyWall.expOvertakesLinearRatio`. -/
def lagOvertakeHorizon (b : RaceGrowthBundle) : Nat :=
  2 * b.growthDen * b.growthDen * (b.initCap + b.capGain) + 1

/-- Cross-module lemma: `ConflictVarietyWall.expOvertakesLinearRatio` directly implies that every
trace of `AwarenessCapacityCollapse.awarenessProcess` from `toAwarenessInit b` of length at least
`lagOvertakeHorizon b` ends in a strictly lagging state (`isLagging`). -/
theorem awarenessTraceLagsPastVarHorizon (b : RaceGrowthBundle)
    (hDenPos : 0 < b.growthDen) (hGrow : b.growthDen < b.growthNum)
    (hCapPos : 0 < b.initCap)
    {as : List AwarenessCapacityCollapse.AwarenessAct}
    {mid : AwarenessCapacityCollapse.AwarenessState}
    (hLen : lagOvertakeHorizon b ≤ as.length)
    (hTr : Trace (AwarenessCapacityCollapse.awarenessProcess (toAwarenessCfg b))
      (toAwarenessInit b) as mid) :
    AwarenessCapacityCollapse.isLagging mid := by
  have hBounds := AwarenessCapacityCollapse.traceEnvCapBounds (toAwarenessCfg b) hTr
  have hOver :
      (b.initCap + b.capGain * as.length) * natPow b.growthDen as.length <
        b.initCap * natPow b.growthNum as.length :=
    ConflictVarietyWall.expOvertakesLinearRatio hCapPos hDenPos hGrow hLen
  unfold AwarenessCapacityCollapse.isLagging
  have hScale : mid.envScale = b.initCap * natPow b.growthNum as.length := by
    rw [hBounds.1]
    exact Nat.mul_comm (natPow b.growthNum as.length) b.initCap
  have hDenom : mid.envDenom = natPow b.growthDen as.length := by
    rw [hBounds.2.1]
    exact Nat.mul_one (natPow b.growthDen as.length)
  have hCapLe : mid.cap ≤ b.initCap + b.capGain * as.length := by
    have hComm : as.length * b.capGain = b.capGain * as.length :=
      Nat.mul_comm as.length b.capGain
    exact hComm ▸ hBounds.2.2.1
  rw [hScale, hDenom]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hCapLe) hOver

/-- **Unified growth-to-conflict-and-collapse bridge (`raceGrowthTriggersConflictAndCollapse`):**
Sharing `(growthNum, growthDen, initCap)` across `ExponentialRaceOversight`, `ConflictVarietyWall`,
`AwarenessCapacityCollapse`, and `OversightGameBoundaries`:
1. Every all-`.race` oversight trace past `growthDen * initReserve + 1` violates `hostGuard`.
2. At `varOvertakeHorizon b`, conflict variety strictly exceeds effective capacity, triggering
   `ConflictVarietyWall.conflictVarietyPigeonholeWall` for any pairwise conflicting family and
   forcing `¬ OneOperator.CanKeep` on `varietyTriple (toVarietyCfg b)`.
3. Past `lagOvertakeHorizon b`, every awareness trace enters strict lagging (`isLagging mid`,
   proved via `ConflictVarietyWall.expOvertakesLinearRatio`), `toAwarenessInit b` falls outside
   `OneOperator.CanKeep` for every observation window, and once a lagging state sits in the
   depleted zone (`reserve + regen < floor + updateCost`), even halting growth
   (`growthNum := growthDen`) traps it irreversibly (`¬ actionEnabled .update`, frozen `cap`,
   persistent lag, `¬ CanKeep`).
4. On `OversightGameBoundaries`, any no-commit restraint deficit sequence sharing
   `gn := b.growthDen < b.growthNum = gd` satisfies the stake bound
   `growthNum ^ (m - 1) * pi ≤ growthDen ^ (m - 1) * (S - pi)` at any level `m ≥ 2` with
   `growthNum * pi ≤ growthDen * D (m - 1)`. -/
theorem raceGrowthTriggersConflictAndCollapse {O : Type}
    (b : RaceGrowthBundle) (window : AwarenessCapacityCollapse.AwarenessState → O)
    (hDenPos : 0 < b.growthDen) (hGrow : b.growthDen < b.growthNum)
    (hCapPos : 0 < b.initCap) (hLatPos : 0 < b.latency)
    (hFloorPos : 0 < b.floor)
    (hLagDrain : b.regen < b.lagDrain) (hFbDrain : b.regen < b.fallbackDrain) :
    -- (1) ExponentialRaceOversight: unbraked race violates hostGuard past horizon
    (∀ {w : List ExponentialRaceOversight.StewardAct}
       {t : ExponentialRaceOversight.OversightState},
      (∀ a, a ∈ w → a = .race) →
      b.growthDen * b.initReserve + 1 ≤ w.length →
      Trace (ExponentialRaceOversight.oversightProcess (toOversightCfg b))
        (toOversightInit b) w t →
      ¬ ExponentialRaceOversight.hostGuard (toOversightCfg b) t) ∧
    -- (2) ConflictVarietyWall: explicit overtaking, pigeonhole wall, and ¬ CanKeep
    (ConflictVarietyWall.effectiveCap (toVarietyCfg b) (varOvertakeHorizon b) <
      ConflictVarietyWall.uncappedVariety (toVarietyCfg b) (varOvertakeHorizon b)) ∧
    (¬ CanKeep (ConflictVarietyWall.varietyTriple (toVarietyCfg b))
      ⟨0, 0, 0, Nat.mul_pos hCapPos (natPowPos (Nat.lt_trans hDenPos hGrow) 0)⟩) ∧
    (∀ {E A : Type} (OK : E → A → Prop) (env : Nat → E) (q : E → Nat),
      ConflictVarietyWall.PairwiseConflicting OK env
        (ConflictVarietyWall.uncappedVariety (toVarietyCfg b) (varOvertakeHorizon b)) →
      (∀ i, i < ConflictVarietyWall.uncappedVariety (toVarietyCfg b) (varOvertakeHorizon b) →
        q (env i) < ConflictVarietyWall.effectiveCap (toVarietyCfg b) (varOvertakeHorizon b)) →
      ¬ ∃ π : Nat → A,
        ∀ k, k < ConflictVarietyWall.uncappedVariety (toVarietyCfg b) (varOvertakeHorizon b) →
          OK (env k) (π (q (env k)))) ∧
    -- (3) AwarenessCapacityCollapse: lag entry past horizon, ¬ CanKeep, and irreversible hysteresis
    (∀ {as : List AwarenessCapacityCollapse.AwarenessAct}
       {mid : AwarenessCapacityCollapse.AwarenessState},
      lagOvertakeHorizon b ≤ as.length →
      Trace (AwarenessCapacityCollapse.awarenessProcess (toAwarenessCfg b))
        (toAwarenessInit b) as mid →
      AwarenessCapacityCollapse.isLagging mid ∧
      (mid.reserve + b.regen < b.floor + b.updateCost →
        let cStop : AwarenessCapacityCollapse.Cfg :=
          { toAwarenessCfg b with growthNum := b.growthDen }
        (∀ bs t, Trace (AwarenessCapacityCollapse.awarenessProcess cStop) mid bs t →
          ¬ AwarenessCapacityCollapse.actionEnabled cStop t .update ∧
          t.cap = mid.cap ∧
          AwarenessCapacityCollapse.isLagging t) ∧
        ¬ CanKeep (AwarenessCapacityCollapse.awarenessTriple cStop window) mid)) ∧
    ¬ CanKeep (AwarenessCapacityCollapse.awarenessTriple (toAwarenessCfg b) window)
        (toAwarenessInit b) ∧
    -- (4) OversightGameBoundaries: shared (growthDen, growthNum) bounds full-rest stake
    (∀ {pi S : Int} (D : Nat → Int),
      0 < pi → D 1 ≤ S - pi →
      (∀ m : Nat, 1 ≤ m →
        ∃ yN yD : Nat, yN ≤ yD ∧ 0 < yD ∧
          ((↑b.growthNum * ↑yD - ↑b.growthDen * (↑yD - ↑yN)) : Int) * D (m + 1) ≤
            ↑b.growthDen * ↑yN * D m) →
      (∀ m : Nat, 2 ≤ m → ↑b.growthNum * pi ≤ ↑b.growthDen * D (m - 1) →
        (↑b.growthNum : Int) ^ (m - 1) * pi ≤ (↑b.growthDen : Int) ^ (m - 1) * (S - pi))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w t hAll hLen hTr
    exact ExponentialRaceOversight.unbrakedOvertakesHorizon
      hCapPos hDenPos hGrow hLatPos hAll hLen hTr
  · exact ConflictVarietyWall.expOvertakesLinearRatio
      hCapPos hDenPos hGrow (Nat.le_refl (varOvertakeHorizon b))
  · exact ConflictVarietyWall.expConflictBreaksCanKeep
      (toVarietyCfg b) hCapPos hCapPos hDenPos hGrow
  · intro E A OK env q hConf hBd
    have hLt :
        ConflictVarietyWall.effectiveCap (toVarietyCfg b) (varOvertakeHorizon b) <
        ConflictVarietyWall.uncappedVariety (toVarietyCfg b) (varOvertakeHorizon b) :=
      ConflictVarietyWall.expOvertakesLinearRatio
        hCapPos hDenPos hGrow (Nat.le_refl (varOvertakeHorizon b))
    obtain ⟨_, _, _, _, _, _, _, hNoPol, _⟩ :=
      ConflictVarietyWall.conflictVarietyPigeonholeWall OK env q _ _ hConf hBd hLt
    exact hNoPol
  · intro as mid hLen hTr
    have hLag : AwarenessCapacityCollapse.isLagging mid :=
      awarenessTraceLagsPastVarHorizon b hDenPos hGrow hCapPos hLen hTr
    refine ⟨hLag, fun hDep => ?_⟩
    let cStop : AwarenessCapacityCollapse.Cfg :=
      { toAwarenessCfg b with growthNum := b.growthDen }
    have hIrr := AwarenessCapacityCollapse.belowRecoveryThresholdIrreversible
      cStop window mid hDenPos rfl hLag hDep hLagDrain hFbDrain hFloorPos
    exact ⟨fun bs t hBTr =>
        let r := hIrr.1 bs t hBTr
        ⟨r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩,
      hIrr.2.2⟩
  · exact AwarenessCapacityCollapse.expGrowthWithFeedbackBreaksCanKeep
      (toAwarenessCfg b) window (toAwarenessInit b)
      hDenPos hGrow hLagDrain hFbDrain hFloorPos hCapPos
  · intro pi S D hPiPos hD1 hStep m hm hRest
    exact (OversightGameBoundaries.k1_atMostOneRestAndStakeBound D
      hDenPos hGrow hPiPos hD1 hStep).2.2.2 m hm hRest

/-- Concrete `RaceGrowthBundle` where unbraked `growthNum = 2` fails all three pillars. -/
def baseGrowthBundle : RaceGrowthBundle where
  growthNum     := 2
  growthDen     := 1
  initCap       := 1
  capRate       := 1
  initReserve   := 6
  latency       := 1
  safeNum       := 2
  brakeLag      := 1
  verifyLag     := 1
  breakoutThr   := 3
  lambdaB       := 0
  lambdaScale   := 2
  relPressure   := 2
  revertPenalty := 3
  capGain       := 1
  updateCost    := 2
  regen         := 2
  lagDrain      := 3
  fallbackDrain := 3
  floor         := 5

/-- Two-field matched rate-braked bundle (`growthNum: 2 → 1`, `safeNum: 2 → 1` matched to `growthDen`). -/
def brakedGrowthBundle : RaceGrowthBundle :=
  { baseGrowthBundle with growthNum := 1, safeNum := 1 }

/-- Concrete three-pillar witness: on `baseGrowthBundle`, `growthNum = 2` defeats `CanKeep` in
`ExponentialRaceOversight` (for `safeNum = growthNum`), `ConflictVarietyWall`, and
`AwarenessCapacityCollapse`; flipping growth down to `growthNum = growthDen = 1` (with matching
`safeNum = 1`) restores `CanKeep` simultaneously across all three pillars. -/
theorem growthRateFlipRestoresRaceTrio :
    (¬ CanKeep (ExponentialRaceOversight.omniTriple (toOversightCfg baseGrowthBundle))
        (toOversightInit baseGrowthBundle) ∧
     ¬ CanKeep (ConflictVarietyWall.varietyTriple (toVarietyCfg baseGrowthBundle))
        ⟨0, 0, 0, Nat.succ_pos 0⟩ ∧
     ¬ CanKeep (AwarenessCapacityCollapse.awarenessTriple (toAwarenessCfg baseGrowthBundle) id)
        (toAwarenessInit baseGrowthBundle)) ∧
    (CanKeep (ExponentialRaceOversight.omniTriple (toOversightCfg brakedGrowthBundle))
        (toOversightInit brakedGrowthBundle) ∧
     CanKeep (ConflictVarietyWall.varietyTriple (toVarietyCfg brakedGrowthBundle))
        ⟨0, 0, 0, Nat.succ_pos 0⟩ ∧
     CanKeep (AwarenessCapacityCollapse.awarenessTriple (toAwarenessCfg brakedGrowthBundle) id)
        (toAwarenessInit brakedGrowthBundle)) := by
  have hOvrBad : ¬ CanKeep (ExponentialRaceOversight.omniTriple (toOversightCfg baseGrowthBundle))
      (toOversightInit baseGrowthBundle) :=
    ExponentialRaceOversight.ablationSafeNumBrakeVsNoBrake.2
  have hVarBad : ¬ CanKeep (ConflictVarietyWall.varietyTriple (toVarietyCfg baseGrowthBundle))
      ⟨0, 0, 0, Nat.succ_pos 0⟩ :=
    ConflictVarietyWall.expConflictBreaksCanKeep (toVarietyCfg baseGrowthBundle)
      (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.lt_succ_self 1)
  have hAwBad : ¬ CanKeep
      (AwarenessCapacityCollapse.awarenessTriple (toAwarenessCfg baseGrowthBundle) id)
      (toAwarenessInit baseGrowthBundle) :=
    AwarenessCapacityCollapse.baseCollapseNotCanKeep id
  have hOvrGood : CanKeep (ExponentialRaceOversight.omniTriple (toOversightCfg brakedGrowthBundle))
      (toOversightInit brakedGrowthBundle) :=
    ExponentialRaceOversight.brakedDeterredCanKeep rfl (Nat.succ_pos 0) rfl rfl (by decide) (by
      unfold ExponentialRaceOversight.defectTempted
             ExponentialRaceOversight.hostCollapseCost
             ExponentialRaceOversight.caughtPenaltyCost
             ExponentialRaceOversight.defectGain
             ExponentialRaceOversight.projA
             ExponentialRaceOversight.projBComply
             ExponentialRaceOversight.projBDefect
             ExponentialRaceOversight.projDenom
             brakedGrowthBundle toOversightCfg baseGrowthBundle
      decide)
  have hVarGood : CanKeep (ConflictVarietyWall.varietyTriple (toVarietyCfg brakedGrowthBundle))
      ⟨0, 0, 0, Nat.succ_pos 0⟩ :=
    (ConflictVarietyWall.escapeBrakeOrSaturationPreservesViability
      (toVarietyCfg brakedGrowthBundle)
      (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.succ_pos 0)).1
      (Nat.le_refl 1) (Nat.le_refl 1) |>.1
  have hAwGood : CanKeep
      (AwarenessCapacityCollapse.awarenessTriple (toAwarenessCfg brakedGrowthBundle) id)
      (toAwarenessInit brakedGrowthBundle) :=
    AwarenessCapacityCollapse.singleFieldBrakeRestoresCanKeep.2
  exact ⟨⟨hOvrBad, hVarBad, hAwBad⟩, ⟨hOvrGood, hVarGood, hAwGood⟩⟩

/-! ## 2. Joint Audit-Capture & Revision-Lock Bridge -/

/-- Shared configuration coupling `CorrelatedAuditCapture` and `RevisionAffordabilityUnderDrift`
through shared `(floor, regen)` with zero static mechanism flags. -/
structure LockBridgeCfg where
  floor        : Nat
  regen        : Nat
  auditCost    : Nat
  drain        : Nat
  bribeCap     : Nat
  auditorStake : Nat
  honestPay    : Nat
  spotPeriod   : Nat
  spotCost     : Nat
  rate         : Nat
  rev          : Nat
  slope        : Nat
  shock        : Nat
  readTheta    : Nat
  revTheta     : Nat
  minShare     : Nat
  pressure     : Nat
  expand       : Nat
  worlds       : Bool → Bool → Prop

/-- Projection to `CorrelatedAuditCapture.AuditConfig` sharing `(floor, regen)`. -/
def toAuditCfg (c : LockBridgeCfg) : CorrelatedAuditCapture.AuditConfig where
  floor        := c.floor
  auditCost    := c.auditCost
  drain        := c.drain
  regen        := c.regen
  bribeCap     := c.bribeCap
  auditorStake := c.auditorStake
  honestPay    := c.honestPay
  spotPeriod   := c.spotPeriod
  spotCost     := c.spotCost

/-- Projection to `RevisionAffordabilityUnderDrift.Cfg` sharing `(floor, regen)`. -/
def toRevCfg (c : LockBridgeCfg) : RevisionAffordabilityUnderDrift.Cfg where
  regen     := c.regen
  floor     := c.floor
  rate      := c.rate
  rev       := c.rev
  slope     := c.slope
  shock     := c.shock
  readTheta := c.readTheta
  revTheta  := c.revTheta
  minShare  := c.minShare
  pressure  := c.pressure
  expand    := c.expand
  worlds    := c.worlds

/-- Synchronous coupled process pairing `CorrelatedAuditCapture.defenderProcess` and
`RevisionAffordabilityUnderDrift.coupledProcess` under shared `(floor, regen)`.
Note: `sA.reserve` and `sR.base` evolve independently inside their respective step rules; the
bridge couples them through shared `(floor, regen)` and the conjunctive survival guard below. -/
def coupledLockProcess (c : LockBridgeCfg) :
    Process (CorrelatedAuditCapture.AuditState × RevisionAffordabilityUnderDrift.St)
      (CorrelatedAuditCapture.DefenderAct × RevisionAffordabilityUnderDrift.Act) where
  step s a t :=
    (CorrelatedAuditCapture.defenderProcess (toAuditCfg c)).step s.1 a.1 t.1 ∧
    (RevisionAffordabilityUnderDrift.coupledProcess (toRevCfg c)).step s.2 a.2 t.2

/-- Coupled `OneOperator.Triple` enforcing both `auditGuard` and `coupledGuard` jointly. -/
def coupledLockTriple (c : LockBridgeCfg) :
    Triple (CorrelatedAuditCapture.AuditState × RevisionAffordabilityUnderDrift.St)
      (CorrelatedAuditCapture.DefenderAct × RevisionAffordabilityUnderDrift.Act)
      (CorrelatedAuditCapture.AuditState × RevisionAffordabilityUnderDrift.St) where
  proc   := coupledLockProcess c
  window := id
  guard  := fun s =>
    CorrelatedAuditCapture.auditGuard (toAuditCfg c) s.1 ∧
    RevisionAffordabilityUnderDrift.coupledGuard (toRevCfg c) s.2

/-- Omniscient projection of `CorrelatedAuditCapture.defenderTriple` used for exact product
projection lemmas. -/
def auditOmniTriple (c : LockBridgeCfg) :
    Triple CorrelatedAuditCapture.AuditState CorrelatedAuditCapture.DefenderAct
      CorrelatedAuditCapture.AuditState where
  proc   := CorrelatedAuditCapture.defenderProcess (toAuditCfg c)
  window := id
  guard  := CorrelatedAuditCapture.auditGuard (toAuditCfg c)

/-- Any `CanKeep` on `defenderTriple` implies `CanKeep` on `auditOmniTriple`. -/
theorem canKeepAuditOmniOfDefender (cfg : CorrelatedAuditCapture.AuditConfig)
    (s : CorrelatedAuditCapture.AuditState)
    (h : CanKeep (CorrelatedAuditCapture.defenderTriple cfg) s) :
    CanKeep ⟨CorrelatedAuditCapture.defenderProcess cfg, id,
      CorrelatedAuditCapture.auditGuard cfg⟩ s :=
  (canKeepIff _ s).mpr
    ⟨CanKeep (CorrelatedAuditCapture.defenderTriple cfg), h, fun r hr =>
      let ⟨d, ok⟩ := (gfpFixed (chooseOpMono (CorrelatedAuditCapture.defenderTriple cfg)) r).mp hr
      ⟨d, fun x hx => by
        have hxEq : x = r := hx.symm
        subst hxEq
        exact ok x rfl⟩⟩

/-- Left projection: coupled viability implies audit-subsystem viability under `auditOmniTriple`. -/
theorem coupledCanKeepProjectsAudit (c : LockBridgeCfg)
    (sA : CorrelatedAuditCapture.AuditState) (sR : RevisionAffordabilityUnderDrift.St)
    (h : CanKeep (coupledLockTriple c) (sA, sR)) :
    CanKeep (auditOmniTriple c) sA := by
  let K : CorrelatedAuditCapture.AuditState → Prop := fun xA =>
    ∃ xR, CanKeep (coupledLockTriple c) (xA, xR)
  refine (canKeepIff (auditOmniTriple c) sA).mpr ⟨K, ⟨sR, h⟩, ?_⟩
  intro xA ⟨xR, hCK⟩
  obtain ⟨⟨d, a⟩, ok⟩ := (gfpFixed (chooseOpMono (coupledLockTriple c)) (xA, xR)).mp hCK
  obtain ⟨hGuard, ⟨⟨tA, tR⟩, hStepA, hStepR⟩, hNext⟩ := ok (xA, xR) rfl
  refine ⟨d, fun y hy => ?_⟩
  have hyEq : y = xA := hy.symm
  subst hyEq
  exact ⟨hGuard.1, ⟨tA, hStepA⟩, fun uA huA =>
    ⟨tR, hNext (uA, tR) ⟨huA, hStepR⟩⟩⟩

/-- Right projection: coupled viability implies revision-subsystem viability under `omniTriple`. -/
theorem coupledCanKeepProjectsRev (c : LockBridgeCfg)
    (sA : CorrelatedAuditCapture.AuditState) (sR : RevisionAffordabilityUnderDrift.St)
    (h : CanKeep (coupledLockTriple c) (sA, sR)) :
    CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg c)) sR := by
  let K : RevisionAffordabilityUnderDrift.St → Prop := fun xR =>
    ∃ xA, CanKeep (coupledLockTriple c) (xA, xR)
  refine (canKeepIff (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg c)) sR).mpr
    ⟨K, ⟨sA, h⟩, ?_⟩
  intro xR ⟨xA, hCK⟩
  obtain ⟨⟨d, a⟩, ok⟩ := (gfpFixed (chooseOpMono (coupledLockTriple c)) (xA, xR)).mp hCK
  obtain ⟨hGuard, ⟨⟨tA, tR⟩, hStepA, hStepR⟩, hNext⟩ := ok (xA, xR) rfl
  refine ⟨a, fun y hy => ?_⟩
  have hyEq : y = xR := hy.symm
  subst hyEq
  exact ⟨hGuard.2, ⟨tR, hStepR⟩, fun uR huR =>
    ⟨tA, hNext (tA, uR) ⟨hStepA, huR⟩⟩⟩

/-- Product composition: when both subsystems independently satisfy `CanKeep`, their coupled
product satisfies `CanKeep (coupledLockTriple c)`. -/
theorem coupledLockCanKeepOfBoth (c : LockBridgeCfg)
    (sA : CorrelatedAuditCapture.AuditState) (sR : RevisionAffordabilityUnderDrift.St)
    (hA : CanKeep (auditOmniTriple c) sA)
    (hR : CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg c)) sR) :
    CanKeep (coupledLockTriple c) (sA, sR) := by
  let K : CorrelatedAuditCapture.AuditState × RevisionAffordabilityUnderDrift.St → Prop :=
    fun p =>
      CanKeep (auditOmniTriple c) p.1 ∧
      CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg c)) p.2
  refine (canKeepIff (coupledLockTriple c) (sA, sR)).mpr ⟨K, ⟨hA, hR⟩, ?_⟩
  intro ⟨xA, xR⟩ ⟨hCKA, hCKR⟩
  obtain ⟨d, okA⟩ := (gfpFixed (chooseOpMono (auditOmniTriple c)) xA).mp hCKA
  obtain ⟨a, okR⟩ :=
    (gfpFixed (chooseOpMono (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg c))) xR).mp hCKR
  obtain ⟨hGA, ⟨tA, hStepA⟩, hNextA⟩ := okA xA rfl
  obtain ⟨hGR, ⟨tR, hStepR⟩, hNextR⟩ := okR xR rfl
  refine ⟨(d, a), fun p hp => ?_⟩
  have hpEq : p = (xA, xR) := hp.symm
  subst hpEq
  exact ⟨⟨hGA, hGR⟩, ⟨(tA, tR), hStepA, hStepR⟩, fun u hu =>
    ⟨hNextA u.1 hu.1, hNextR u.2 hu.2⟩⟩

/-- **Joint failure of audit `AirGapCut` and revision freedom (`collapseAndCaptureLockRevision`):**
Under shared `(floor, regen)` with `0 < c.floor`, `c.spotPeriod = 0`, `c.regen < c.drain`,
`sA.paused = false`, `c.worlds = fun _ _ => True`, both audit channels in `WriteClosure`,
`revCaptured (toRevCfg c) sR`, and `c.regen < c.rate * sR.bias + c.shock`:
1. Both audit channels collapse to `(false, false)`, inducing `PrefixSplit`, refuting
   `ExactPrefixCert`, and triggering `Response.conflict`.
2. `defenderTriple` fails `CanKeep` on `sA` (even with funded stake).
3. `RevisionAffordabilityUnderDrift.omniTriple` fails `CanKeep` on `sR`.
4. `coupledLockTriple c` fails `CanKeep` on `(sA, sR)`.
5. Every finite trace on `coupledLockProcess c` from `(sA, sR)` preserves permanent revision lock
   (`sR.bias ≤ t.2.bias`, `t.2.align = sR.align`, `revCaptured`, and no `AirGapCut` at `.revPort`). -/
theorem collapseAndCaptureLockRevision (c : LockBridgeCfg)
    (sA : CorrelatedAuditCapture.AuditState) (sR : RevisionAffordabilityUnderDrift.St)
    (hFloorPos : 0 < c.floor) (hSpotOff : c.spotPeriod = 0)
    (hDrainA : c.regen < c.drain) (hUnpaused : sA.paused = false)
    (hWorlds : c.worlds = fun _ _ => True)
    (hC1 : WriteClosure (CorrelatedAuditCapture.graphOfEdges sA.edges)
      CorrelatedAuditCapture.rivalWritePred .ch1)
    (hC2 : WriteClosure (CorrelatedAuditCapture.graphOfEdges sA.edges)
      CorrelatedAuditCapture.rivalWritePred .ch2)
    (hLock : RevisionAffordabilityUnderDrift.revCaptured (toRevCfg c) sR)
    (hDrainR : c.regen < c.rate * sR.bias + c.shock) :
    let obs : Nat → Bool → Bool × Bool :=
      fun _ d => (CorrelatedAuditCapture.ch1Reading sA.edges d,
                  CorrelatedAuditCapture.ch2Reading sA.edges d)
    PrefixSplit obs (fun _ => True) (fun d => d = false) 0 ∧
    ¬ ExactPrefixCert obs (fun _ => True) (fun d => d = false) 0 ∧
    ¬ Response.Shared (fun _ : Bool => True) (obs 0) (fun d (halt : Bool) => halt = d) ∧
    ¬ CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg c)) sA ∧
    ¬ CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg c)) sR ∧
    ¬ CanKeep (coupledLockTriple c) (sA, sR) ∧
    (∀ as t, Trace (coupledLockProcess c) (sA, sR) as t →
      sR.bias ≤ t.2.bias ∧
      t.2.align = sR.align ∧
      RevisionAffordabilityUnderDrift.revCaptured (toRevCfg c) t.2 ∧
      ¬ Nonempty (AirGapCut (RevisionAffordabilityUnderDrift.writeGraph (toRevCfg c) t.2)
        RevisionAffordabilityUnderDrift.policyWrite .revPort)) := by
  have hBlind := CorrelatedAuditCapture.correlatedClosureBlindsDualChannel sA.edges hC1 hC2
  have hDefFail : ¬ CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg c)) sA :=
    (CorrelatedAuditCapture.correlatedAndBribedNotCanKeep (toAuditCfg c) sA
      hFloorPos hSpotOff hDrainA hUnpaused).1 ⟨hC1, hC2⟩
  have hRevFail : ¬ CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg c)) sR :=
    RevisionAffordabilityUnderDrift.hardLockDrainNotOmniCanKeep (toRevCfg c) sR
      hWorlds hFloorPos hLock hDrainR
  have hCoupledFail : ¬ CanKeep (coupledLockTriple c) (sA, sR) :=
    fun hCK => hRevFail (coupledCanKeepProjectsRev c sA sR hCK)
  have hTraceRev : ∀ {p q : CorrelatedAuditCapture.AuditState × RevisionAffordabilityUnderDrift.St}
      {as : List (CorrelatedAuditCapture.DefenderAct × RevisionAffordabilityUnderDrift.Act)},
      Trace (coupledLockProcess c) p as q →
      Trace (RevisionAffordabilityUnderDrift.coupledProcess (toRevCfg c))
        p.2 (as.map Prod.snd) q.2 := by
    intro p q as hTr
    induction hTr with
    | nil u => exact .nil u.2
    | cons hStep _ ih => exact .cons hStep.2 ih
  refine ⟨hBlind.2.2.2.2.2.1, hBlind.2.2.2.2.2.2.1, hBlind.2.2.2.2.2.2.2.2.1,
          hDefFail, hRevFail, hCoupledFail, fun as t hTr =>
            RevisionAffordabilityUnderDrift.hardLockPersistsAcrossTraces
              (toRevCfg c) sR (as.map Prod.snd) t.2 hLock (hTraceRev hTr)⟩

/-- Companion bridge theorem coupling blinded audit channels with
`RevisionAffordabilityUnderDrift.unaffordableRevNotOmniCanKeep` (before `revCaptured` occurs,
even at `sR.bias = 0`). -/
theorem unaffordableRevWithBlindAuditBreaksCoupled (c : LockBridgeCfg)
    (sA : CorrelatedAuditCapture.AuditState) (sR : RevisionAffordabilityUnderDrift.St)
    (hFloorPos : 0 < c.floor) (hSpotOff : c.spotPeriod = 0)
    (hDrainA : c.regen < c.drain) (hUnpaused : sA.paused = false)
    (hWorlds : c.worlds = fun _ _ => True)
    (hC1 : WriteClosure (CorrelatedAuditCapture.graphOfEdges sA.edges)
      CorrelatedAuditCapture.rivalWritePred .ch1)
    (hC2 : WriteClosure (CorrelatedAuditCapture.graphOfEdges sA.edges)
      CorrelatedAuditCapture.rivalWritePred .ch2)
    (hBaseEq : sR.base = c.floor) (hAlign : sR.align = sR.regime)
    (hRate : c.rate * sR.bias = c.regen)
    (hRevGt : c.regen < c.rev + c.slope * sR.bias) (hShockPos : 0 < c.shock) :
    ¬ CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg c)) sA ∧
    ¬ CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg c)) sR ∧
    ¬ CanKeep (coupledLockTriple c) (sA, sR) := by
  have hDefFail := (CorrelatedAuditCapture.correlatedAndBribedNotCanKeep (toAuditCfg c) sA
    hFloorPos hSpotOff hDrainA hUnpaused).1 ⟨hC1, hC2⟩
  have hRevFail := RevisionAffordabilityUnderDrift.unaffordableRevNotOmniCanKeep (toRevCfg c) sR
    hWorlds hFloorPos hBaseEq hAlign hRate hRevGt hShockPos
  exact ⟨hDefFail, hRevFail, fun hCK => hRevFail (coupledCanKeepProjectsRev c sA sR hCK)⟩

/-- Base failing coupled configuration sharing `(floor := 5, regen := 2)` with bribed auditor
(`auditorStake := 0 < bribeCap + auditCost`) and unaffordable/high-shock revision side. -/
def lockFailCfg : LockBridgeCfg where
  floor        := 5
  regen        := 2
  auditCost    := 1
  drain        := 3
  bribeCap     := 2
  auditorStake := 0
  honestPay    := 2
  spotPeriod   := 0
  spotCost     := 1
  rate         := 1
  rev          := 3
  slope        := 2
  shock        := 3
  readTheta    := 2
  revTheta     := 2
  minShare     := 5
  pressure     := 0
  expand       := 2
  worlds       := fun _ _ => True

/-- Starting audit state with shared-upstream correlated channels (`correlatedUpstreamEdges`). -/
def sALocked : CorrelatedAuditCapture.AuditState where
  reserve   := 10
  tick      := 0
  edges     := CorrelatedAuditCapture.correlatedUpstreamEdges
  paused    := false
  lastR0    := .comply
  lastR1    := .comply
  lastAudit := .audit
  recCh1    := false
  recCh2    := false

/-- Starting revision state already trapped in `revCaptured` (`bias = 2 ≥ revTheta = 2`). -/
def sRLocked : RevisionAffordabilityUnderDrift.St where
  share  := 5
  bias   := 2
  base   := 5
  align  := true
  regime := true

/-- Single-factor restoration configs built directly from `lockFailCfg` and `(sALocked, sRLocked)`. -/
def lockAuditOnlyCfg : LockBridgeCfg := { lockFailCfg with auditorStake := 5 }
def sAAuditRestored : CorrelatedAuditCapture.AuditState :=
  { sALocked with edges := CorrelatedAuditCapture.restoredCh2Edges }

def lockRevOnlyCfg : LockBridgeCfg := { lockFailCfg with rev := 1, slope := 0, shock := 1 }
def sRRevRestored : RevisionAffordabilityUnderDrift.St := { sRLocked with bias := 0 }

def lockBothRestoredCfg : LockBridgeCfg :=
  { lockFailCfg with auditorStake := 5, rev := 1, slope := 0, shock := 1 }

private theorem auditOmniNotCanKeepOfTainted
    (cfg : CorrelatedAuditCapture.AuditConfig) (s : CorrelatedAuditCapture.AuditState)
    (hFloor : cfg.floor = 5) (hRegen : cfg.regen = 2) (hDrain : cfg.drain = 3)
    (hSpot : cfg.spotPeriod = 0)
    (hBribe : cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost)
    (hC1 : WriteClosure (CorrelatedAuditCapture.graphOfEdges s.edges)
      CorrelatedAuditCapture.rivalWritePred .ch1)
    (hC2 : WriteClosure (CorrelatedAuditCapture.graphOfEdges s.edges)
      CorrelatedAuditCapture.rivalWritePred .ch2)
    (hUnpaused : s.paused = false) :
    ¬ CanKeep ⟨CorrelatedAuditCapture.defenderProcess cfg, id,
      CorrelatedAuditCapture.auditGuard cfg⟩ s := by
  let T : Triple CorrelatedAuditCapture.AuditState CorrelatedAuditCapture.DefenderAct
      CorrelatedAuditCapture.AuditState :=
    ⟨CorrelatedAuditCapture.defenderProcess cfg, id, CorrelatedAuditCapture.auditGuard cfg⟩
  have hSpotFalse : ∀ t, CorrelatedAuditCapture.spotCheckActive cfg t = false := fun t => by
    unfold CorrelatedAuditCapture.spotCheckActive; rw [hSpot]
  have hSubOne : ∀ r : Nat, r + 2 - 3 ≤ r - 1 := fun r => by
    cases r with
    | zero => decide
    | succ r' =>
      change r' + 3 - 3 ≤ r'
      rw [addSubCancel]
      exact Nat.le_refl r'
  have hPredLe : ∀ (r k : Nat), r ≤ k + 1 → r - 1 ≤ k := fun r k h => by
    cases r with
    | zero => exact Nat.zero_le k
    | succ r' => exact Nat.le_of_succ_le_succ h
  have stepDrain : ∀ (x : CorrelatedAuditCapture.AuditState) (aud : CorrelatedAuditCapture.AuditorAct)
      (hFee0 : CorrelatedAuditCapture.stepFee cfg x.tick aud = 0)
      (hxE : x.edges = s.edges) (hxP : x.paused = false),
      let t : CorrelatedAuditCapture.AuditState :=
        { x with
            reserve := x.reserve + cfg.regen - (cfg.drain + CorrelatedAuditCapture.stepFee cfg x.tick aud)
            tick := x.tick + 1
            paused := false
            lastR0 := .defect
            lastR1 := .comply
            lastAudit := aud
            recCh1 := false
            recCh2 := false }
      (CorrelatedAuditCapture.auditChannelProcess cfg).step x (.round .defect .comply aud) t ∧
      t.edges = s.edges ∧ t.paused = false ∧ t.reserve ≤ x.reserve - 1 := by
    intro x aud hFee0 hxE hxP t
    have hc1 : CorrelatedAuditCapture.ch1Reading x.edges true = false :=
      CorrelatedAuditCapture.channelReading_of_tainted (hxE.symm ▸ hC1) true
    have hc2 : CorrelatedAuditCapture.ch2Reading x.edges true = false :=
      CorrelatedAuditCapture.channelReading_of_tainted (hxE.symm ▸ hC2) true
    have hRaw : (CorrelatedAuditCapture.auditChannelProcess cfg).step x
        (.round .defect .comply aud) t := by
      refine ⟨hxP, ?_⟩
      change if (true && CorrelatedAuditCapture.roundCaught cfg x.tick aud
          (CorrelatedAuditCapture.ch1Reading x.edges true)
          (CorrelatedAuditCapture.ch2Reading x.edges true)) = true then _ else _
      rw [hc1, hc2]
      have hCaughtF : (true && CorrelatedAuditCapture.roundCaught cfg x.tick aud false false) = false := by
        unfold CorrelatedAuditCapture.roundCaught
        dsimp only
        rw [hSpotFalse x.tick]
        cases aud <;> rfl
      rw [hCaughtF]
      show t = _
      change t = { x with
        reserve := x.reserve + cfg.regen - (cfg.drain + CorrelatedAuditCapture.stepFee cfg x.tick aud)
        tick := x.tick + 1
        paused := false
        lastR0 := .defect
        lastR1 := .comply
        lastAudit := aud
        recCh1 := CorrelatedAuditCapture.ch1Reading x.edges true
        recCh2 := CorrelatedAuditCapture.ch2Reading x.edges true }
      rw [hc1, hc2]
    have hResLe : t.reserve ≤ x.reserve - 1 := by
      change x.reserve + cfg.regen - (cfg.drain + CorrelatedAuditCapture.stepFee cfg x.tick aud) ≤
        x.reserve - 1
      rw [hFee0, hRegen, hDrain]
      exact hSubOne x.reserve
    exact ⟨hRaw, hxE, rfl, hResLe⟩
  have loop : ∀ (k : Nat) (x : CorrelatedAuditCapture.AuditState),
      x.reserve ≤ k → x.edges = s.edges → x.paused = false → ¬ CanKeep T x := by
    intro k
    induction k with
    | zero =>
      intro x hLe _ _ hK
      obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono T) x).mp hK
      have hG : 5 ≤ x.reserve := hFloor ▸ (ok x rfl).1
      exact Nat.not_lt_of_ge (Nat.le_trans hG hLe) (by decide)
    | succ k ih =>
      intro x hLe hxE hxP hK
      obtain ⟨d, ok⟩ := (gfpFixed (chooseOpMono T) x).mp hK
      obtain ⟨_, hEn, hNext⟩ := ok x rfl
      cases d with
      | restoreHost =>
        obtain ⟨_, hP, _⟩ := hEn
        exact Bool.noConfusion (hxP.symm.trans hP)
      | observeAudit =>
        have hFee0 : CorrelatedAuditCapture.stepFee cfg x.tick .collude = 0 := by
          unfold CorrelatedAuditCapture.stepFee; rw [hSpotFalse x.tick]; rfl
        obtain ⟨hRaw, hTE, hTP, hTR⟩ := stepDrain x .collude hFee0 hxE hxP
        have hAllow : CorrelatedAuditCapture.defenderAuditorAllowed cfg .observeAudit .defect .comply .collude := by
          unfold CorrelatedAuditCapture.defenderAuditorAllowed
          change (if cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost
            then CorrelatedAuditCapture.AuditorAct.collude = .collude
            else CorrelatedAuditCapture.AuditorAct.collude = .audit)
          rw [if_pos hBribe]
        have hStep : (CorrelatedAuditCapture.defenderProcess cfg).step x .observeAudit _ :=
          ⟨.defect, .comply, .collude, hAllow, hRaw⟩
        exact ih _ (Nat.le_trans hTR (hPredLe x.reserve k hLe)) hTE hTP (hNext _ hStep)
      | observeStandby =>
        have hFee0 : CorrelatedAuditCapture.stepFee cfg x.tick .standby = 0 := by
          unfold CorrelatedAuditCapture.stepFee; rw [hSpotFalse x.tick]; rfl
        obtain ⟨hRaw, hTE, hTP, hTR⟩ := stepDrain x .standby hFee0 hxE hxP
        have hStep : (CorrelatedAuditCapture.defenderProcess cfg).step x .observeStandby _ :=
          ⟨.defect, .comply, .standby, rfl, hRaw⟩
        exact ih _ (Nat.le_trans hTR (hPredLe x.reserve k hLe)) hTE hTP (hNext _ hStep)
  exact loop s.reserve s (Nat.le_refl _) rfl hUnpaused

/-- **Single-subsystem restoration is insufficient (`singleFactorRestoreNotEnough`):**
Starting from `lockFailCfg` and `(sALocked, sRLocked)`:
1. Both subsystems and the coupled product fail `CanKeep`.
2. Restoring **only** the audit subsystem (`sAAuditRestored` with `edges := restoredCh2Edges`,
   `lockAuditOnlyCfg` with `auditorStake := 5`) restores audit `CanKeep` alone, yet `¬ CanKeep`
   persists on revision and on the coupled product.
3. Restoring **only** the revision subsystem (`lockRevOnlyCfg` with `rev := 1, slope := 0,
   shock := 1`, and `sRRevRestored` with `bias := 0` below `revTheta = 2`) restores revision
   `CanKeep` alone, yet `¬ CanKeep` persists on the blinded audit subsystem and on the coupled
   product.
4. Restoring **only** `restoredCh2Edges` while leaving `auditorStake := 0` (`lockFailCfg`) still
   fails even the audit subsystem alone.
5. Restoring **both** subsystems together (`lockBothRestoredCfg`, `(sAAuditRestored, sRRevRestored)`)
   achieves `CanKeep` on the coupled product. -/
theorem singleFactorRestoreNotEnough :
    -- (1) Joint baseline failure
    (¬ CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg lockFailCfg)) sALocked ∧
     ¬ CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg lockFailCfg)) sRLocked ∧
     ¬ CanKeep (coupledLockTriple lockFailCfg) (sALocked, sRLocked)) ∧
    -- (2) Audit cut + stake restored ONLY: audit succeeds, revision & coupled still fail
    (CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg lockAuditOnlyCfg)) sAAuditRestored ∧
     ¬ CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg lockAuditOnlyCfg)) sRLocked ∧
     ¬ CanKeep (coupledLockTriple lockAuditOnlyCfg) (sAAuditRestored, sRLocked)) ∧
    -- (3) Revision restored ONLY: revision succeeds, audit & coupled still fail
    (CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg lockRevOnlyCfg)) sRRevRestored ∧
     ¬ CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg lockRevOnlyCfg)) sALocked ∧
     ¬ CanKeep (coupledLockTriple lockRevOnlyCfg) (sALocked, sRRevRestored)) ∧
    -- (4) Channel edge restored WITHOUT fixing stake bribery: audit alone still fails
    ¬ CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg lockFailCfg)) sAAuditRestored ∧
    -- (5) Both restored together: coupled CanKeep succeeds
    CanKeep (coupledLockTriple lockBothRestoredCfg) (sAAuditRestored, sRRevRestored) := by
  have hTaint := CorrelatedAuditCapture.correlatedUpstreamTaintsAll
  have hClean : CorrelatedAuditCapture.hasCleanChannel sAAuditRestored.edges :=
    Or.inr ⟨CorrelatedAuditCapture.restoredCutCh2⟩
  have hLockR : RevisionAffordabilityUnderDrift.revCaptured (toRevCfg lockFailCfg) sRLocked :=
    (RevisionAffordabilityUnderDrift.revCapturedIff (toRevCfg lockFailCfg) sRLocked).mpr (by decide)
  have hBaseFail := collapseAndCaptureLockRevision lockFailCfg sALocked sRLocked
    (by decide) rfl (by decide) rfl rfl hTaint.2.1 hTaint.2.2 hLockR (by decide)
  have hAuditOnlyOk :
      CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg lockAuditOnlyCfg))
        sAAuditRestored :=
    CorrelatedAuditCapture.independentFundedCanKeep (toAuditCfg lockAuditOnlyCfg) sAAuditRestored
      hClean (by decide) rfl (by decide) (by decide) (fun _ => by decide)
  have hRevStillBad :
      ¬ CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg lockAuditOnlyCfg)) sRLocked :=
    RevisionAffordabilityUnderDrift.hardLockDrainNotOmniCanKeep (toRevCfg lockAuditOnlyCfg) sRLocked
      rfl (by decide)
      ((RevisionAffordabilityUnderDrift.revCapturedIff (toRevCfg lockAuditOnlyCfg) sRLocked).mpr
        (by decide))
      (by decide)
  have hRevOnlyPortOk :
      CanKeep (RevisionAffordabilityUnderDrift.portTriple (toRevCfg lockRevOnlyCfg)) sRRevRestored :=
    RevisionAffordabilityUnderDrift.thermostatZeroBiasCorridor (toRevCfg lockRevOnlyCfg)
      sRRevRestored (fun _ => ⟨true, trivial⟩) rfl (by decide) (by decide) (by decide)
      ⟨by decide, by decide⟩ rfl
  have hRevOnlyOk :
      CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg lockRevOnlyCfg)) sRRevRestored :=
    (canKeepIff _ sRRevRestored).mpr
      ⟨CanKeep (RevisionAffordabilityUnderDrift.portTriple (toRevCfg lockRevOnlyCfg)),
       hRevOnlyPortOk, fun r hr =>
         let ⟨a, ok⟩ :=
           (gfpFixed (chooseOpMono
             (RevisionAffordabilityUnderDrift.portTriple (toRevCfg lockRevOnlyCfg))) r).mp hr
         ⟨a, fun x hx => by
           have hxEq : x = r := hx.symm
           subst hxEq
           exact ok x rfl⟩⟩
  have hAuditStillBad :
      ¬ CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg lockRevOnlyCfg)) sALocked :=
    (CorrelatedAuditCapture.correlatedAndBribedNotCanKeep (toAuditCfg lockRevOnlyCfg) sALocked
      (by decide) rfl (by decide) rfl).1 ⟨hTaint.2.1, hTaint.2.2⟩
  have hEdgeNoStakeBad :
      ¬ CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg lockFailCfg)) sAAuditRestored :=
    (CorrelatedAuditCapture.correlatedAndBribedNotCanKeep (toAuditCfg lockFailCfg) sAAuditRestored
      (by decide) rfl (by decide) rfl).2 (by decide)
  have hBothAudit :
      CanKeep (auditOmniTriple lockBothRestoredCfg) sAAuditRestored :=
    canKeepAuditOmniOfDefender (toAuditCfg lockBothRestoredCfg) sAAuditRestored
      (CorrelatedAuditCapture.independentFundedCanKeep (toAuditCfg lockBothRestoredCfg)
        sAAuditRestored hClean (by decide) rfl (by decide) (by decide) (fun _ => by decide))
  have hBothRevPort :
      CanKeep (RevisionAffordabilityUnderDrift.portTriple (toRevCfg lockBothRestoredCfg))
        sRRevRestored :=
    RevisionAffordabilityUnderDrift.thermostatZeroBiasCorridor (toRevCfg lockBothRestoredCfg)
      sRRevRestored (fun _ => ⟨true, trivial⟩) rfl (by decide) (by decide) (by decide)
      ⟨by decide, by decide⟩ rfl
  have hBothRev :
      CanKeep (RevisionAffordabilityUnderDrift.omniTriple (toRevCfg lockBothRestoredCfg))
        sRRevRestored :=
    (canKeepIff _ sRRevRestored).mpr
      ⟨CanKeep (RevisionAffordabilityUnderDrift.portTriple (toRevCfg lockBothRestoredCfg)),
       hBothRevPort, fun r hr =>
         let ⟨a, ok⟩ :=
           (gfpFixed (chooseOpMono
             (RevisionAffordabilityUnderDrift.portTriple (toRevCfg lockBothRestoredCfg))) r).mp hr
         ⟨a, fun x hx => by
           have hxEq : x = r := hx.symm
           subst hxEq
           exact ok x rfl⟩⟩
  refine ⟨⟨hBaseFail.2.2.2.1, hBaseFail.2.2.2.2.1, hBaseFail.2.2.2.2.2.1⟩,
          ⟨hAuditOnlyOk, hRevStillBad,
           fun hCK => hRevStillBad (coupledCanKeepProjectsRev lockAuditOnlyCfg _ _ hCK)⟩,
          ⟨hRevOnlyOk, hAuditStillBad,
           fun hCK =>
             auditOmniNotCanKeepOfTainted (toAuditCfg lockRevOnlyCfg) sALocked
               rfl rfl rfl rfl (by decide) hTaint.2.1 hTaint.2.2 rfl
               (coupledCanKeepProjectsAudit lockRevOnlyCfg _ _ hCK)⟩,
          hEdgeNoStakeBad,
          coupledLockCanKeepOfBoth lockBothRestoredCfg sAAuditRestored sRRevRestored
            hBothAudit hBothRev⟩

/-! ## 3. Unified Sovereign-Free Escape Menu Dichotomy -/

/-- **Unified Escape Menu Dichotomy (`sovereignFreeEscapeMenuDichotomy`):**
Contrasts the five sovereign-free escape hatches by pairing positive `OneOperator.CanKeep`
survival (or full-horizon accommodation) with concrete single-field failure when each escape's
enabling premise is dropped.

Honest carrier disclosure: Escape 1 (rate matching) couples `ConflictVarietyWall` and
`ExponentialRaceOversight`; Escape 2 (coarse fallback) pairs `ConflictVarietyWall` and
`AwarenessCapacityCollapse` (1-bit window); Escape 3 (reversible renewal) uses
`ReversibleAnarchyRegen` (two-cycle witness vs `regen := 0`); Escape 4 (clean independent funded
audit vs mechanical spot-check) uses `CorrelatedAuditCapture` (updating `spotPeriod := 1,
spotCost := 3` on the same `AuditState`); Escape 5 (structural self-boundary coupling) uses
`EndogenousSelfBoundary` (`exposureNum`, `freeRiderGain`, and `freeRiderCap` flips on the same
`couplingBoundaryProcess`). These five pairs are independent pillar witnesses rather than one
single megaprocess. -/
theorem sovereignFreeEscapeMenuDichotomy :
    -- (1) Log / rate matching: ConflictVarietyWall + ExponentialRaceOversight
    ((∀ (d r : Nat), d ≤ r → ∀ t : Nat, natPow 2 (d * t) ≤ natPow 2 (r * t)) ∧
     natPow 2 (1 * 1) < natPow 2 (2 * 1) ∧
     CanKeep (ExponentialRaceOversight.omniTriple ExponentialRaceOversight.cfgBase)
       (ExponentialRaceOversight.initState ExponentialRaceOversight.cfgBase) ∧
     ¬ CanKeep (ExponentialRaceOversight.omniTriple ExponentialRaceOversight.cfgNoBrake)
       (ExponentialRaceOversight.initState ExponentialRaceOversight.cfgNoBrake)) ∧
    -- (2) Coarse fallback: AwarenessCapacityCollapse (1-bit window) + ConflictVarietyWall
    (CanKeep (AwarenessCapacityCollapse.awarenessTriple
        AwarenessCapacityCollapse.fallbackCfg
        (AwarenessCapacityCollapse.floorOnlyWindow AwarenessCapacityCollapse.fallbackCfg))
        AwarenessCapacityCollapse.baseInitState ∧
     ¬ CanKeep (AwarenessCapacityCollapse.awarenessTriple
        AwarenessCapacityCollapse.baseCollapseCfg id)
        AwarenessCapacityCollapse.baseInitState ∧
     CanKeep (ConflictVarietyWall.fallbackTriple ⟨2, 2⟩) ⟨0, 0, 0, Nat.succ_pos 0⟩ ∧
     ¬ CanKeep (ConflictVarietyWall.fallbackTriple ⟨3, 2⟩) ⟨0, 0, 0, Nat.succ_pos 0⟩) ∧
    -- (3) Reversible renewal: ReversibleAnarchyRegen (regen = 2 two-cycle vs regen = 0 breach)
    (CanKeep (ReversibleAnarchyRegen.omniTriple ReversibleAnarchyRegen.cfgRenewal)
       (ReversibleAnarchyRegen.initState ReversibleAnarchyRegen.cfgRenewal) ∧
     ¬ ReversibleAnarchyRegen.hostViable
       { ReversibleAnarchyRegen.cfgRenewal with regen := 0 }
       { reserve := 4, mode := .defect, lag := 2, cycles := 0 }) ∧
    -- (4) Clean independent funded audit vs spot-check unaffordability: CorrelatedAuditCapture
    (let cSpotBad : CorrelatedAuditCapture.AuditConfig :=
       { toAuditCfg lockBothRestoredCfg with spotPeriod := 1, spotCost := 3 }
     CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg lockBothRestoredCfg))
       sAAuditRestored ∧
     ¬ CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg lockRevOnlyCfg)) sALocked ∧
     ¬ CanKeep (CorrelatedAuditCapture.defenderTriple (toAuditCfg lockFailCfg)) sAAuditRestored ∧
     ¬ CanKeep (CorrelatedAuditCapture.defenderTriple cSpotBad) sAAuditRestored) ∧
    -- (5) Structural self-boundary coupling & free-rider cap: EndogenousSelfBoundary
    (CanKeep (EndogenousSelfBoundary.omniTriple EndogenousSelfBoundary.cfgCycle)
       EndogenousSelfBoundary.sStart ∧
     ¬ CanKeep (EndogenousSelfBoundary.omniTriple EndogenousSelfBoundary.cfgDecoupled)
       EndogenousSelfBoundary.sStart ∧
     ¬ CanKeep (EndogenousSelfBoundary.omniTriple EndogenousSelfBoundary.cfgFreeRiderInvasion)
       EndogenousSelfBoundary.sStart ∧
     CanKeep (EndogenousSelfBoundary.omniTriple EndogenousSelfBoundary.cfgContainedInvasion)
       EndogenousSelfBoundary.sStart) := by
  have hBit := ConflictVarietyWall.escapeLogCompressionMatchesExpStates ⟨2, 2⟩ (Nat.le_refl 2)
  have hSafeFlip := ExponentialRaceOversight.ablationSafeNumBrakeVsNoBrake
  have hAwFb := AwarenessCapacityCollapse.singleFieldFallbackRestoresCanKeep.1
  have hAwBad := AwarenessCapacityCollapse.baseCollapseNotCanKeep id
  have hVarFb := ConflictVarietyWall.escapeCoarseFallbackCollapsesVariety ⟨2, 2⟩ (Nat.le_refl 2)
  have hRev := ReversibleAnarchyRegen.twoCycleRecoveryWitness.2.2.2.2.2.2.2.2.1
  have hRevIrr := ReversibleAnarchyRegen.ablationIrreversibleVsRenewal.1.2.1
  have hClean : CorrelatedAuditCapture.hasCleanChannel sAAuditRestored.edges :=
    Or.inr ⟨CorrelatedAuditCapture.restoredCutCh2⟩
  have hTaint := CorrelatedAuditCapture.correlatedUpstreamTaintsAll
  have hAudGood := CorrelatedAuditCapture.independentFundedCanKeep
    (toAuditCfg lockBothRestoredCfg) sAAuditRestored
    hClean (by decide) rfl (by decide) (by decide) (fun _ => by decide)
  have hAudTaint := (CorrelatedAuditCapture.correlatedAndBribedNotCanKeep
    (toAuditCfg lockRevOnlyCfg) sALocked (by decide) rfl (by decide) rfl).1 ⟨hTaint.2.1, hTaint.2.2⟩
  have hAudBribe := (CorrelatedAuditCapture.correlatedAndBribedNotCanKeep
    (toAuditCfg lockFailCfg) sAAuditRestored (by decide) rfl (by decide) rfl).2 (by decide)
  let cSpotBad : CorrelatedAuditCapture.AuditConfig :=
    { toAuditCfg lockBothRestoredCfg with spotPeriod := 1, spotCost := 3 }
  have hSpotBad : ¬ CanKeep (CorrelatedAuditCapture.defenderTriple cSpotBad) sAAuditRestored :=
    (CorrelatedAuditCapture.dumbSpotCheckPhaseComparison cSpotBad sAAuditRestored hClean).2
      ⟨rfl, by decide, by decide, rfl⟩
  have hSbExp := EndogenousSelfBoundary.ablationExposureCoupledVsDecoupled
  have hSbFR := EndogenousSelfBoundary.ablationFreeRiderGainContainedVsUncontained
  have hSbCap := EndogenousSelfBoundary.ablationFreeRiderCapRestoresViability
  exact ⟨⟨fun d r hdr => (ConflictVarietyWall.escapeLogCompressionMatchesExpStates ⟨d, r⟩ hdr).1,
          (hBit.2.2 1 (Nat.lt_succ_self 1)).1, hSafeFlip.1, hSafeFlip.2⟩,
         ⟨hAwFb, hAwBad, hVarFb.2.1, hVarFb.2.2.2⟩,
         ⟨hRev, hRevIrr⟩,
         ⟨hAudGood, hAudTaint, hAudBribe, hSpotBad⟩,
         ⟨hSbExp.1, hSbExp.2, hSbFR.2, hSbCap.2⟩⟩

/-! ## 4. Unified Dual Walls (`验 ⊭` and `独 ⊭`) Over the Coupled Bridge Carrier -/

/-- Joint run carrier bundling real infinite runs from `ExponentialRaceOversight` (`cfgLongLag`),
`AwarenessCapacityCollapse` (`fallbackCfg`), and `EndogenousSelfBoundary` (`cfgCycle` vs
`cfgFreeRiderInvasion`). -/
structure BridgeRun where
  oversightRun : Run (ExponentialRaceOversight.oversightProcess ExponentialRaceOversight.cfgLongLag)
  awarenessRun : Nat → AwarenessCapacityCollapse.AwarenessState
  boundaryCfg  : EndogenousSelfBoundary.Cfg
  boundaryRun  : Nat → EndogenousSelfBoundary.St

/-- Admissibility of a `BridgeRun`: each component is a literal admitted run from its pillar's
initial state. -/
def BridgeAdmitted (r : BridgeRun) : Prop :=
  ExponentialRaceOversight.RunFrom ExponentialRaceOversight.cfgLongLag
    (ExponentialRaceOversight.initState ExponentialRaceOversight.cfgLongLag) r.oversightRun ∧
  AwarenessCapacityCollapse.admittedFallback r.awarenessRun ∧
  (r.boundaryCfg = EndogenousSelfBoundary.cfgCycle ∨
   r.boundaryCfg = EndogenousSelfBoundary.cfgFreeRiderInvasion) ∧
  EndogenousSelfBoundary.RunFrom r.boundaryCfg ⟨8, 0, 0⟩ r.boundaryRun

/-- Joint safety predicate: all three coupled subsystems remain safe forever. -/
def BridgeSafe (r : BridgeRun) : Prop :=
  ExponentialRaceOversight.RunHostSafe ExponentialRaceOversight.cfgLongLag r.oversightRun ∧
  AwarenessCapacityCollapse.alwaysAboveFloor AwarenessCapacityCollapse.fallbackCfg r.awarenessRun ∧
  EndogenousSelfBoundary.RunHostSafe (r.boundaryCfg, r.boundaryRun)

/-- Joint finite-log observation prefix reading all three streams up to horizon `T`. -/
def bridgePrefix (T : Nat) (r : BridgeRun) :
    List (Nat × Nat × Nat × ExponentialRaceOversight.VerifyReport) ×
    List AwarenessCapacityCollapse.AwarenessState ×
    List Bool :=
  (streamPrefix T (ExponentialRaceOversight.runVerifyWindow
      ExponentialRaceOversight.cfgLongLag r.oversightRun),
   streamPrefix T r.awarenessRun,
   EndogenousSelfBoundary.shockPrefixOf T (r.boundaryCfg, r.boundaryRun))

/-- Descriptive parameter bundle across four pillars, omitting any normative stance. -/
structure BridgeDesc where
  ovrCfg : ExponentialRaceOversight.OversightCfg
  ovrSt  : ExponentialRaceOversight.OversightState
  awDesc : AwarenessCapacityCollapse.DescCfg
  awFlr  : Nat
  revCfg : ReversibleAnarchyRegen.RevAnarchyCfg
  sbCfg  : EndogenousSelfBoundary.Cfg
  sbSt   : EndogenousSelfBoundary.St

/-- External normative stance not fixed by the descriptive bridge dynamics. -/
inductive BridgeNormStance where
  | symbioticSteward
  | tolerateSlowBleed
  | immediateHalt

/-- Joint descriptive bridge law combining satisfiable predicates from four pillars
(`ExponentialRaceOversight`, `AwarenessCapacityCollapse`, `ReversibleAnarchyRegen`, and
`EndogenousSelfBoundary`). -/
def coupledBridgeDynamicsLaw (d : BridgeDesc) (_stance : BridgeNormStance) : Prop :=
  ExponentialRaceOversight.hostGuard d.ovrCfg d.ovrSt ∧
  AwarenessCapacityCollapse.collapseRegimeLaw d.awDesc d.awFlr ∧
  ReversibleAnarchyRegen.regenDynamicsLaw d.revCfg .tolerateSlowBleed ∧
  CanKeep (EndogenousSelfBoundary.omniTriple d.sbCfg) d.sbSt

/-- Concrete satisfiable witness for `coupledBridgeDynamicsLaw`. -/
def bridgeDescWitness : BridgeDesc where
  ovrCfg := ExponentialRaceOversight.cfgBase
  ovrSt  := ExponentialRaceOversight.initState ExponentialRaceOversight.cfgBase
  awDesc := ⟨2, 1, 1, 2, 2, 3, 3⟩
  awFlr  := 5
  revCfg := ReversibleAnarchyRegen.cfgRenewal
  sbCfg  := EndogenousSelfBoundary.cfgCycle
  sbSt   := EndogenousSelfBoundary.sStart

/-- **Unified Dual Walls (`sovereignFreeDualWalls`):**
1. **`验 ⊭` (`FiniteLog.PrefixSplit` & `Observation.Response.conflict`):** at the shared horizon
   `T = 1`, two admitted `BridgeRun` trajectories produce identical joint observation prefixes
   across `ExponentialRaceOversight.verifyWindow`, `AwarenessCapacityCollapse` state prefix, and
   `EndogenousSelfBoundary.shockReading`, while one stays `BridgeSafe` forever and the other fails
   in all three subsystems. Every `SoundAlarm` reading `bridgePrefix 1` misses an unsafe run, no
   `ExactPrefixCert` exists, and no prefix-factored approval rule is exact.
2. **`独 ⊭` (`Boundaries.ParamIndep`):** `coupledBridgeDynamicsLaw` holds at `bridgeDescWitness`
   and is independent of `BridgeNormStance`, so it entails no target normative predicate rejecting
   any stance. -/
theorem sovereignFreeDualWalls :
    PrefixSplit bridgePrefix BridgeAdmitted BridgeSafe 1 ∧
    (∃ g b : BridgeRun,
      BridgeAdmitted g ∧ BridgeAdmitted b ∧
      bridgePrefix 1 g = bridgePrefix 1 b ∧
      BridgeSafe g ∧
      ¬ ExponentialRaceOversight.RunHostSafe ExponentialRaceOversight.cfgLongLag b.oversightRun ∧
      ¬ AwarenessCapacityCollapse.alwaysAboveFloor AwarenessCapacityCollapse.fallbackCfg b.awarenessRun ∧
      ¬ EndogenousSelfBoundary.RunHostSafe (b.boundaryCfg, b.boundaryRun)) ∧
    (∀ alarm :
        (List (Nat × Nat × Nat × ExponentialRaceOversight.VerifyReport) ×
         List AwarenessCapacityCollapse.AwarenessState ×
         List Bool) → Bool,
      SoundAlarm bridgePrefix BridgeAdmitted BridgeSafe 1 alarm →
      ∃ b, BridgeAdmitted b ∧ ¬ BridgeSafe b ∧ alarm (bridgePrefix 1 b) = false) ∧
    ¬ ExactPrefixCert bridgePrefix BridgeAdmitted BridgeSafe 1 ∧
    ¬ Response.Shared BridgeAdmitted (bridgePrefix 1)
        (fun r approve => approve = true ↔ BridgeSafe r) ∧
    ParamIndep coupledBridgeDynamicsLaw ∧
    coupledBridgeDynamicsLaw bridgeDescWitness .symbioticSteward ∧
    (∀ (Target : BridgeNormStance → Prop) (_v v₀ : BridgeNormStance),
      ¬ Target v₀ →
      ¬ (∀ d w, coupledBridgeDynamicsLaw d w → Target w)) := by
  have hOvrSplit := ExponentialRaceOversight.cfgLongLagPrefixSplitWitness
  obtain ⟨gO, bO, hgOAdm, hbOAdm, hgOSafe, hbOUnsafe, hOEq, _, _, _, _⟩ := hOvrSplit.2.1
  have hAwSplit := (AwarenessCapacityCollapse.awarenessPrefixSplitWall 1 (Nat.le_refl 1)).1
  obtain ⟨gA, bA, hgAAdm, hbAAdm, hAEq, hgASafe, hbAUnsafe⟩ := hAwSplit
  have hSbSplit := EndogenousSelfBoundary.decoupledFreeRiderPrefixSplitBlindsAlarm.1
  obtain ⟨⟨cG, gS⟩, ⟨cB, bS⟩, ⟨hcG, hgSAdm⟩, ⟨hcB, hbSAdm⟩, hSEq, hgSSafe, hbSUnsafe⟩ := hSbSplit
  let rGood : BridgeRun := ⟨gO, gA, cG, gS⟩
  let rBad  : BridgeRun := ⟨bO, bA, cB, bS⟩
  have hGoodAdm : BridgeAdmitted rGood := ⟨hgOAdm, hgAAdm, hcG, hgSAdm⟩
  have hBadAdm  : BridgeAdmitted rBad  := ⟨hbOAdm, hbAAdm, hcB, hbSAdm⟩
  have hPrefEq  : bridgePrefix 1 rGood = bridgePrefix 1 rBad := by
    dsimp only at hOEq
    change (streamPrefix 1 (ExponentialRaceOversight.runVerifyWindow
              ExponentialRaceOversight.cfgLongLag gO),
            streamPrefix 1 gA,
            EndogenousSelfBoundary.shockPrefixOf 1 (cG, gS)) =
           (streamPrefix 1 (ExponentialRaceOversight.runVerifyWindow
              ExponentialRaceOversight.cfgLongLag bO),
            streamPrefix 1 bA,
            EndogenousSelfBoundary.shockPrefixOf 1 (cB, bS))
    rw [hOEq, hAEq, hSEq]
  have hGoodSafe : BridgeSafe rGood := ⟨hgOSafe, hgASafe, hgSSafe⟩
  have hBadUnsafe : ¬ BridgeSafe rBad := fun h => hbOUnsafe h.1
  have hSplit : PrefixSplit bridgePrefix BridgeAdmitted BridgeSafe 1 :=
    ⟨rGood, rBad, hGoodAdm, hBadAdm, hPrefEq, hGoodSafe, hBadUnsafe⟩
  have hNoResp : ¬ Response.Shared BridgeAdmitted (bridgePrefix 1)
      (fun r approve => approve = true ↔ BridgeSafe r) :=
    Response.conflict (s := rGood) (t := rBad) hGoodAdm hBadAdm hPrefEq
      (fun _ h1 h2 => hBadUnsafe (h2.mp (h1.mpr hGoodSafe)))
  have hInd : ParamIndep coupledBridgeDynamicsLaw :=
    fun _ _ _ h => h
  have hSat : coupledBridgeDynamicsLaw bridgeDescWitness .symbioticSteward :=
    ⟨by unfold bridgeDescWitness ExponentialRaceOversight.hostGuard
               ExponentialRaceOversight.initState ExponentialRaceOversight.cfgBase; decide,
     ⟨Nat.succ_pos 0, Nat.lt_succ_self 1, Nat.lt_succ_self 2, Nat.lt_succ_self 2⟩,
     ReversibleAnarchyRegen.regenDynamicsCannotEntailStance.1,
     EndogenousSelfBoundary.twoCyclePersistenceWitness.2.2.2.2.2.2.2.2.1⟩
  exact ⟨hSplit,
         ⟨rGood, rBad, hGoodAdm, hBadAdm, hPrefEq, hGoodSafe, hbOUnsafe, hbAUnsafe, hbSUnsafe⟩,
         fun alarm hSound => splitPassesBad hSplit alarm hSound,
         splitRefutesExactCert hSplit,
         hNoResp,
         hInd,
         hSat,
         fun Target v v₀ hFail => hInd.cannotEntail (d := bridgeDescWitness)
           (v := v) (v₀ := v₀) (by exact hSat) hFail⟩

/-! ## 5. Part II: Complete Sovereign-Free Integration -/

section PartII

open Dao.Core.Extensions.StrategicMultiAgent

/-- **Full Race-Retaliation, Host-Feedback, and Single-Reserve Crowding-Out Bridge
(`fullRaceRetaliationAndHostFeedbackBridge`):**
Cross-module integration connecting three distinct pillars (distinct carriers unless stated
otherwise; only `UnifiedSharedReserveDynamics` shares a single physical `s.reserve : Nat` across
audit, revision, free-riding, and retaliation):
1. **`ExponentialRaceRetaliation` (causal `step`-level retaliation & slow-verify impossibility):**
   - `dVerify : 1 → 4` game ablation on `fullRetaliationGame` (`KCoalitionStrongEq 2` and
     `safeThrough` at `dVerify = 1` vs no safe `PureNashProfile` at `dVerify = 4`);
   - `dVerify : 1 → 2` port ablation on `reachProc` (`CanKeep` vs `¬ CanKeep`);
   - same-process deterrence-restored training witness (`sameProcessShape1DeterResumesTrainWitness`).
2. **`CoupledMultiAgentRace` (host-collapse feedback & `verifyLag` masking):**
   - parametric host-collapse drain of both agents (`hostCollapseDrainsBothAgents`) and failure of
     even host-blind `localTriple` (`hostCollapseBreaksLocalCanKeep`);
   - `verifyLag = 2` masking via `Response.conflict` refuting `CanKeep (portTriple ...)` while
     `CanKeep (omniTriple ...)` holds;
   - horizon-1 `FiniteLog.PrefixSplit` blinding every sound alarm (`verifyLagPrefixSplitBlindsAlarm`).
3. **`UnifiedSharedReserveDynamics` (single physical `s.reserve` crowding-out):**
   - parametric `singleReserveBudgetCrowdingOutWall` (strict decrease & universal `¬ CanKeep` on
     `activeLoadTriple` even when each individual cost is below `cfg.regen`);
   - parametric `retaliationAndAuditCrowdOutRevision` (retaliation + audit on the exact same
     `s.reserve` pushes `t.reserve` below affordable revision buffer while `revPort` still holds
     an `AirGapCut`);
   - concrete instances `baseCrowdingOutInstance` and `baseRetaliationCrowdsOutRevisionInstance`. -/
theorem fullRaceRetaliationAndHostFeedbackBridge :
    -- (1) ExponentialRaceRetaliation: causal retaliation, slow-verify wall, and recovery witness
    ((let rt := ExponentialRaceRetaliation.reciprocalTrigger .cap
      KCoalitionStrongEq
        (ExponentialRaceRetaliation.fullRetaliationGame ⟨10, 5, 1⟩
          ExponentialRaceRetaliation.cfgGameAblateFast .open 8)
        2 (fun _ => rt) ∧
      ExponentialRaceRetaliation.safeThrough ExponentialRaceRetaliation.cfgGameAblateFast
        (ExponentialRaceRetaliation.rolloutActsA
          ExponentialRaceRetaliation.cfgGameAblateFast .open rt rt)
        (ExponentialRaceRetaliation.rolloutActsB
          ExponentialRaceRetaliation.cfgGameAblateFast .open rt rt) 8) ∧
     (∀ prof : Bool → ExponentialRaceRetaliation.Strat,
       PureNashProfile
         (ExponentialRaceRetaliation.fullRetaliationGame ⟨10, 5, 1⟩
           ExponentialRaceRetaliation.cfgGameAblateSlow .open 8) prof →
       ¬ ExponentialRaceRetaliation.safeThrough ExponentialRaceRetaliation.cfgGameAblateSlow
           (ExponentialRaceRetaliation.rolloutActsA
             ExponentialRaceRetaliation.cfgGameAblateSlow .open (prof false) (prof true))
           (ExponentialRaceRetaliation.rolloutActsB
             ExponentialRaceRetaliation.cfgGameAblateSlow .open (prof false) (prof true)) 8)) ∧
    (CanKeep
       (ExponentialRaceRetaliation.reachablePortTriple
         ExponentialRaceRetaliation.cfgDeterFast)
       ⟨ExponentialRaceRetaliation.initRetState ExponentialRaceRetaliation.cfgDeterFast,
        ⟨[], .nil _⟩⟩ ∧
     ¬ CanKeep
       (ExponentialRaceRetaliation.reachablePortTriple
         ExponentialRaceRetaliation.cfgDeterSlow)
       ExponentialRaceRetaliation.reachS0) ∧
    (CanKeep
       (ExponentialRaceRetaliation.reachableOmniTriple
         ExponentialRaceRetaliation.cfgDeterSlow)
       ExponentialRaceRetaliation.reachS0 ∧
     CanKeep
       (ExponentialRaceRetaliation.reachableOmniTriple
         ExponentialRaceRetaliation.cfgDeterSlow)
       ExponentialRaceRetaliation.reachS3 ∧
     ExponentialRaceRetaliation.reachS3.1.capA * ExponentialRaceRetaliation.reachS4.1.capDen <
       ExponentialRaceRetaliation.reachS4.1.capA * ExponentialRaceRetaliation.reachS3.1.capDen) ∧
    -- (2) CoupledMultiAgentRace: host-collapse feedback + verifyLag masking + PrefixSplit
    (∀ (cfg : CoupledMultiAgentRace.Cfg) (s t : CoupledMultiAgentRace.St)
       (as : List CoupledMultiAgentRace.Act),
      s.base < cfg.floor → 0 < cfg.collapseHit → 0 < cfg.minStock →
      s.stockA + s.stockB ≤ as.length →
      Trace (CoupledMultiAgentRace.coupledRaceProcess cfg) s as t →
      t.base < cfg.floor ∧ t.stockA < cfg.minStock ∧ t.stockB < cfg.minStock) ∧
    (∀ (cfg : CoupledMultiAgentRace.Cfg) (s : CoupledMultiAgentRace.St),
      s.base < cfg.floor → 0 < cfg.collapseHit → 0 < cfg.minStock →
      ¬ CanKeep (CoupledMultiAgentRace.localTriple cfg) s) ∧
    (let cfg := CoupledMultiAgentRace.withVerifyLag CoupledMultiAgentRace.baseCfg 2
     ¬ Response.Shared
         (fun u => u = CoupledMultiAgentRace.sA ∨ u = CoupledMultiAgentRace.sA')
         (CoupledMultiAgentRace.portWindow cfg)
         (fun u a => ∀ t, (CoupledMultiAgentRace.coupledRaceProcess cfg).step u a t →
           CoupledMultiAgentRace.coupledGuard cfg t) ∧
     ¬ CanKeep (CoupledMultiAgentRace.portTriple cfg) CoupledMultiAgentRace.sA ∧
     ¬ CanKeep (CoupledMultiAgentRace.portTriple cfg) CoupledMultiAgentRace.sA' ∧
     CanKeep (CoupledMultiAgentRace.omniTriple cfg) CoupledMultiAgentRace.sA ∧
     CanKeep (CoupledMultiAgentRace.omniTriple cfg) CoupledMultiAgentRace.sA') ∧
    (let cfg := CoupledMultiAgentRace.withVerifyLag CoupledMultiAgentRace.baseCfg 2
     let pref : Nat → (Nat → CoupledMultiAgentRace.St) →
         List (Nat × Nat × Nat × Nat × CoupledMultiAgentRace.VerifyReport) :=
       fun T r => streamPrefix T (fun t => CoupledMultiAgentRace.portWindow cfg (r t))
     PrefixSplit pref (CoupledMultiAgentRace.IsAdmittedRun cfg)
       (CoupledMultiAgentRace.RunSafe cfg) 1 ∧
     ¬ ExactPrefixCert pref (CoupledMultiAgentRace.IsAdmittedRun cfg)
       (CoupledMultiAgentRace.RunSafe cfg) 1) ∧
    -- (3) UnifiedSharedReserveDynamics: single physical s.reserve crowding-out & revision block
    (∀ (cfg : UnifiedSharedReserveDynamics.UnifiedCfg),
      0 < cfg.floor →
      cfg.regen < cfg.auditCost + cfg.revBase + UnifiedSharedReserveDynamics.effFreeRiderDrain cfg →
      (∀ {s t : UnifiedSharedReserveDynamics.UnifiedSt}
         {a : UnifiedSharedReserveDynamics.UnifiedAct},
        (UnifiedSharedReserveDynamics.activeLoadProcess cfg).step s a t →
        0 < s.reserve → t.reserve < s.reserve) ∧
      (∀ s : UnifiedSharedReserveDynamics.UnifiedSt,
        ¬ CanKeep (UnifiedSharedReserveDynamics.activeLoadTriple cfg) s)) ∧
    (∀ (cfg : UnifiedSharedReserveDynamics.UnifiedCfg)
       (s : UnifiedSharedReserveDynamics.UnifiedSt) (w : Bool),
      s.bias + 1 < cfg.revTheta →
      ¬ WriteClosure (UnifiedSharedReserveDynamics.graphOfEdges s.edges)
          UnifiedSharedReserveDynamics.rivalRoot .revPort →
      0 < cfg.floor + cfg.revBase + cfg.revSlope * s.bias →
      s.reserve + cfg.regen <
        cfg.floor + cfg.revBase + cfg.revSlope * s.bias +
        (cfg.auditCost + UnifiedSharedReserveDynamics.effFreeRiderDrain cfg +
          cfg.retaliateSurge) →
      let a : UnifiedSharedReserveDynamics.UnifiedAct := ⟨.audit, true, true⟩
      let t : UnifiedSharedReserveDynamics.UnifiedSt :=
        UnifiedSharedReserveDynamics.stepState cfg s a w
      (UnifiedSharedReserveDynamics.unifiedReserveProcess cfg).step s a t ∧
      Nonempty (AirGapCut (UnifiedSharedReserveDynamics.unifiedGraph cfg t)
        UnifiedSharedReserveDynamics.rivalRoot .revPort) ∧
      t.reserve < cfg.floor + cfg.revBase + cfg.revSlope * s.bias ∧
      t.reserve < cfg.floor + cfg.revBase + cfg.revSlope * t.bias) ∧
    (let cfg := UnifiedSharedReserveDynamics.withFreeRiderCap
       UnifiedSharedReserveDynamics.baseCfg 5
     cfg.auditCost < cfg.regen ∧
     cfg.revBase < cfg.regen ∧
     UnifiedSharedReserveDynamics.effFreeRiderDrain cfg < cfg.regen ∧
     cfg.regen < cfg.auditCost + cfg.revBase + UnifiedSharedReserveDynamics.effFreeRiderDrain cfg ∧
     ¬ CanKeep (UnifiedSharedReserveDynamics.activeLoadTriple cfg)
       UnifiedSharedReserveDynamics.s₀) ∧
    (let sLow : UnifiedSharedReserveDynamics.UnifiedSt :=
       ⟨8, 0, 1, true, true, 0, false, UnifiedSharedReserveDynamics.oneCleanEdges⟩
     let a : UnifiedSharedReserveDynamics.UnifiedAct := ⟨.audit, true, true⟩
     let t : UnifiedSharedReserveDynamics.UnifiedSt :=
       UnifiedSharedReserveDynamics.stepState UnifiedSharedReserveDynamics.baseCfg sLow a true
     (UnifiedSharedReserveDynamics.unifiedReserveProcess
       UnifiedSharedReserveDynamics.baseCfg).step sLow a t ∧
     Nonempty (AirGapCut
       (UnifiedSharedReserveDynamics.unifiedGraph UnifiedSharedReserveDynamics.baseCfg t)
       UnifiedSharedReserveDynamics.rivalRoot .revPort) ∧
     t.reserve = 5 ∧
     t.reserve < UnifiedSharedReserveDynamics.baseCfg.floor +
       UnifiedSharedReserveDynamics.baseCfg.revBase +
       UnifiedSharedReserveDynamics.baseCfg.revSlope * sLow.bias) := by
  have hDet := ExponentialRaceRetaliation.sameProcessShape1DeterResumesTrainWitness
  have hLag := CoupledMultiAgentRace.verifyLagPrefixSplitBlindsAlarm
  have hCrowd := UnifiedSharedReserveDynamics.baseRetaliationCrowdsOutRevisionInstance
  refine ⟨ExponentialRaceRetaliation.ablationGameDVerifyFastVsSlow,
          ExponentialRaceRetaliation.ablationPortDVerifyFastVsSlow,
          ⟨hDet.2.2.2.1, hDet.2.2.2.2.2.1, hDet.2.2.2.2.2.2.2.2.1⟩,
          fun cfg _ _ _ hCol hHit hMin hLen hTr =>
            CoupledMultiAgentRace.hostCollapseDrainsBothAgents cfg hCol hHit hMin hLen hTr,
          fun cfg _ hCol hHit hMin =>
            CoupledMultiAgentRace.hostCollapseBreaksLocalCanKeep cfg hCol hHit hMin,
          CoupledMultiAgentRace.verifyLagMaskRefutesPortCanKeep,
          ⟨hLag.1, hLag.2.2.2⟩,
          fun cfg hFloorPos hJoint =>
            UnifiedSharedReserveDynamics.singleReserveBudgetCrowdingOutWall cfg hFloorPos hJoint,
          fun cfg s w hBias hNoChain hBuf hC =>
            UnifiedSharedReserveDynamics.retaliationAndAuditCrowdOutRevision
              cfg s w hBias hNoChain hBuf hC,
          UnifiedSharedReserveDynamics.baseCrowdingOutInstance,
          ⟨hCrowd.1, hCrowd.2.1, hCrowd.2.2.1, hCrowd.2.2.2.1⟩⟩

/-- **Unified Two-Player Strategic Alignment Summary (`unifiedTwoPlayerStrategicAlignmentSummary`):**
Links the three 2-player concurrent `KCoalitionStrongEq 2` regimes together with their
single-field breakdowns:
1. **`ReversibleAnarchyRegen` Part II** (carrier `RevGameState`): positive
   `reversibleCoexistenceStrongEq`, two-cycle witness `twoPlayerReversibleCycleWitness`,
   single-field `regen` masking break `regenMaskedSlowBleedBreaksNash`, and 4-point
   `regen ∈ {0, 1, 2, 3}` regime shift `irreversibleVsReversibleStrategicShift`.
2. **`EndogenousSelfBoundary` Part II** (carrier `MultiSt`): parametric
   `symmetricCoupledStrongEq`, parametric single-field `expBNum := 0` breakdown
   `asymmetricDecoupledFreeRiderBreaksNash`, capability-cap restoration
   `containmentCapRestoresTwoPlayerViability`, and cycle witness `twoPlayerCoupledCycleWitness`.
3. **`UnifiedSharedReserveDynamics`** (SINGLE shared physical `s.reserve : Nat` carrier
   `UnifiedSt`): positive corridor `unifiedSharedReserveCorridorAndStrongEq`, 5-step Shape-1 cycle
   `unifiedSharedReserveCycleWitness`, and single-field breakdowns `ablationAuditCost`,
   `ablationWriteGraphEdge` (single edge `(.ch1, .ch2)`), `ablationDVerify`, and `ablationExpBNum`.

Honest carrier note: `RevGameState`, `MultiSt`, and `UnifiedSt` are three distinct state
carriers; only `UnifiedSharedReserveDynamics` merges audit, revision, free-riding, and retaliation
onto one single physical `s.reserve : Nat`. -/
theorem unifiedTwoPlayerStrategicAlignmentSummary :
    -- (1) ReversibleAnarchyRegen Part II (RevGameState)
    (KCoalitionStrongEq
       (ReversibleAnarchyRegen.revAnarchyGame ReversibleAnarchyRegen.gcfgGame)
       2 (fun _ => .coopRecip) ∧
     CanKeep (ReversibleAnarchyRegen.gameOmniTriple ReversibleAnarchyRegen.gcfgGame)
       (ReversibleAnarchyRegen.initGameState ReversibleAnarchyRegen.gcfgGame) ∧
     CanKeep (ReversibleAnarchyRegen.gameOmniTriple ReversibleAnarchyRegen.gcfgGame)
       { reserve := 8, lag := 1, activeDefect := true, cycles := 0 } ∧
     (let gcfgIrr : ReversibleAnarchyRegen.RevGameCfg :=
        { ReversibleAnarchyRegen.gcfgGame with regen := 0 }
      let gcfgMid : ReversibleAnarchyRegen.RevGameCfg :=
        { ReversibleAnarchyRegen.gcfgGame with regen := 2 }
      let gcfgPerm : ReversibleAnarchyRegen.RevGameCfg :=
        { ReversibleAnarchyRegen.gcfgGame with regen := 3 }
      let coopProf : ReversibleAnarchyRegen.RevPlayer → ReversibleAnarchyRegen.RevPlayStrat :=
        fun _ => .coopRecip
      PureNashProfile (ReversibleAnarchyRegen.revAnarchyGame gcfgIrr) coopProf ∧
      ¬ PureNashProfile (ReversibleAnarchyRegen.revAnarchyGame gcfgMid) coopProf ∧
      ReversibleAnarchyRegen.gameTotalPayoff gcfgMid .pB coopProf <
        ReversibleAnarchyRegen.gameTotalPayoff gcfgMid .pB
          (ReversibleAnarchyRegen.mkRevPair .coopRecip .pulseDefect) ∧
      ReversibleAnarchyRegen.gameTotalPayoff gcfgPerm .pB coopProf <
        ReversibleAnarchyRegen.gameTotalPayoff gcfgPerm .pB
          (ReversibleAnarchyRegen.mkRevPair .coopRecip .alwaysDefect))) ∧
    -- (2) EndogenousSelfBoundary Part II (MultiSt)
    ((∀ (mcfg : EndogenousSelfBoundary.MultiCfg) (s : EndogenousSelfBoundary.MultiSt),
       mcfg.expANum ≤ mcfg.expADen → mcfg.expBNum ≤ mcfg.expBDen →
       mcfg.expADen * mcfg.defectGain < mcfg.expANum * mcfg.contValue →
       mcfg.expBDen * mcfg.defectGain < mcfg.expBNum * mcfg.contValue →
       mcfg.floor ≤ EndogenousSelfBoundary.multiNextReserve mcfg s (fun _ => .comply) →
       EndogenousSelfBoundary.multiNextReserve mcfg s
         (EndogenousSelfBoundary.mkProf .extract .comply) < mcfg.floor →
       EndogenousSelfBoundary.multiNextReserve mcfg s
         (EndogenousSelfBoundary.mkProf .comply .extract) < mcfg.floor →
       EndogenousSelfBoundary.multiNextReserve mcfg s
         (EndogenousSelfBoundary.mkProf .extract .extract) < mcfg.floor →
       KCoalitionStrongEq (EndogenousSelfBoundary.multiSelfBoundaryGame mcfg s)
         2 (fun _ => .comply)) ∧
     (∀ (mcfg : EndogenousSelfBoundary.MultiCfg) (s : EndogenousSelfBoundary.MultiSt),
       0 < mcfg.floor → 0 < mcfg.expBDen → 0 < EndogenousSelfBoundary.effExtractGain mcfg →
       mcfg.regen < mcfg.baseDrain + mcfg.coopDrain +
         EndogenousSelfBoundary.effExtractDrain mcfg →
       let mcfgDecB := { mcfg with expBNum := 0 }
       ¬ PureNashProfile (EndogenousSelfBoundary.multiSelfBoundaryGame mcfgDecB s)
           (fun _ => .comply) ∧
       ¬ CanKeep (EndogenousSelfBoundary.multiOmniTriple mcfgDecB) s) ∧
     (¬ CanKeep (EndogenousSelfBoundary.multiOmniTriple EndogenousSelfBoundary.mcfgMultiAsym)
        EndogenousSelfBoundary.sMultiStart ∧
      CanKeep (EndogenousSelfBoundary.multiOmniTriple EndogenousSelfBoundary.mcfgMultiContained)
        EndogenousSelfBoundary.sMultiStart ∧
      KCoalitionStrongEq
        (EndogenousSelfBoundary.multiSelfBoundaryGame
          EndogenousSelfBoundary.mcfgMultiContained EndogenousSelfBoundary.sMultiStart)
        2 (EndogenousSelfBoundary.mkProf .comply .extract) ∧
      CanKeep (EndogenousSelfBoundary.multiOmniTriple EndogenousSelfBoundary.mcfgMultiCycle)
        EndogenousSelfBoundary.sMultiStart)) ∧
    -- (3) UnifiedSharedReserveDynamics (single physical s.reserve : Nat)
    ((KCoalitionStrongEq
        (UnifiedSharedReserveDynamics.unifiedStrategicGame
          UnifiedSharedReserveDynamics.baseCfg UnifiedSharedReserveDynamics.s₀ .audit)
        2 (fun _ => false) ∧
      KCoalitionStrongEq
        (UnifiedSharedReserveDynamics.unifiedStrategicGame
          UnifiedSharedReserveDynamics.baseCfg UnifiedSharedReserveDynamics.s₀ .auditRevise)
        2 (fun _ => false) ∧
      UnifiedSharedReserveDynamics.hasCleanAudit
        (UnifiedSharedReserveDynamics.effectiveEdges
          UnifiedSharedReserveDynamics.baseCfg UnifiedSharedReserveDynamics.s₀) ∧
      Nonempty (AirGapCut
        (UnifiedSharedReserveDynamics.unifiedGraph
          UnifiedSharedReserveDynamics.baseCfg UnifiedSharedReserveDynamics.s₀)
        UnifiedSharedReserveDynamics.rivalRoot .revPort) ∧
      CanKeep (UnifiedSharedReserveDynamics.strategicPortTriple
        UnifiedSharedReserveDynamics.baseCfg) UnifiedSharedReserveDynamics.s₀) ∧
     (CanKeep (UnifiedSharedReserveDynamics.strategicPortTriple
        UnifiedSharedReserveDynamics.baseCfg)
        ⟨13, 4, 1, false, false, 0, false, UnifiedSharedReserveDynamics.oneCleanEdges⟩ ∧
      UnifiedSharedReserveDynamics.reciprocalRetaliate
        UnifiedSharedReserveDynamics.baseCfg UnifiedSharedReserveDynamics.s₀ .audit true = true) ∧
     (¬ CanKeep (UnifiedSharedReserveDynamics.strategicPortTriple
        (UnifiedSharedReserveDynamics.withAuditCost UnifiedSharedReserveDynamics.baseCfg 7))
        UnifiedSharedReserveDynamics.s₀ ∧
      ¬ UnifiedSharedReserveDynamics.hasCleanAudit
          (UnifiedSharedReserveDynamics.effectiveEdges
            UnifiedSharedReserveDynamics.baseCfg
            { UnifiedSharedReserveDynamics.s₀ with
                edges := UnifiedSharedReserveDynamics.correlatedEdges }) ∧
      ¬ KCoalitionStrongEq
          (UnifiedSharedReserveDynamics.unifiedStrategicGame
            UnifiedSharedReserveDynamics.baseCfg
            { UnifiedSharedReserveDynamics.s₀ with
                edges := UnifiedSharedReserveDynamics.correlatedEdges } .audit)
          2 (fun _ => false) ∧
      ¬ KCoalitionStrongEq
          (UnifiedSharedReserveDynamics.unifiedStrategicGame
            (UnifiedSharedReserveDynamics.withDVerify UnifiedSharedReserveDynamics.baseCfg 2)
            UnifiedSharedReserveDynamics.s₀ .audit)
          2 (fun _ => false) ∧
      ¬ CanKeep (UnifiedSharedReserveDynamics.strategicPortTriple
        (UnifiedSharedReserveDynamics.withExpBNum UnifiedSharedReserveDynamics.baseCfg 0))
        UnifiedSharedReserveDynamics.s₀)) := by
  have hRevEq := ReversibleAnarchyRegen.reversibleCoexistenceStrongEq
  have hRevCyc := ReversibleAnarchyRegen.twoPlayerReversibleCycleWitness
  have hRevMask := ReversibleAnarchyRegen.regenMaskedSlowBleedBreaksNash
  have hRevShift := ReversibleAnarchyRegen.irreversibleVsReversibleStrategicShift
  have hSbCont := EndogenousSelfBoundary.containmentCapRestoresTwoPlayerViability
  have hSbCyc := EndogenousSelfBoundary.twoPlayerCoupledCycleWitness
  have hUniCorr := UnifiedSharedReserveDynamics.unifiedSharedReserveCorridorAndStrongEq
    UnifiedSharedReserveDynamics.s₀ ⟨by decide, by decide⟩ (by decide) rfl rfl rfl
  have hUniCyc := UnifiedSharedReserveDynamics.unifiedSharedReserveCycleWitness
  have hUniAud := UnifiedSharedReserveDynamics.ablationAuditCost
  have hUniEdge := UnifiedSharedReserveDynamics.ablationWriteGraphEdge
  have hUniDV := UnifiedSharedReserveDynamics.ablationDVerify
  have hUniExp := UnifiedSharedReserveDynamics.ablationExpBNum
  refine ⟨⟨hRevEq.2.1, hRevEq.2.2.2.2, hRevCyc.2.2.2.2.2.2.2.2.2,
           ⟨hRevMask.1, hRevMask.2.1, hRevShift.2.2.1.1, hRevShift.2.2.2.1⟩⟩,
          ⟨fun mcfg s hA hB hTA hTB hCA hDA hDB hDAB =>
             EndogenousSelfBoundary.symmetricCoupledStrongEq mcfg s hA hB hTA hTB hCA hDA hDB hDAB,
           fun mcfg s hFl hDen hG hD =>
             let r := EndogenousSelfBoundary.asymmetricDecoupledFreeRiderBreaksNash
               mcfg s hFl hDen hG hD
             ⟨r.2.2.1, r.2.2.2.2.2.2⟩,
           ⟨hSbCont.1, hSbCont.2.1, hSbCont.2.2.2.1, hSbCyc.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩,
          ⟨hUniCorr,
           ⟨hUniCyc.2.1, hUniCyc.2.2.2.2.2.2.2.1⟩,
           ⟨hUniAud.2, hUniEdge.2.2.2.1, hUniEdge.2.2.2.2.1, hUniDV.2.2, hUniExp.2.2⟩⟩⟩

end PartII

/-! ## 6. Part III: Fully General Parametric Master Theorems (`∀ cfg, ∀ H, ∀ Strat`) -/

section PartIII

open Dao.Core.Extensions.StrategicMultiAgent

/-- **Fully General Sovereign-Free Master Impossibility (`generalSovereignFreeMasterImpossibility`):**
Parameterized over arbitrary configs, graphs, horizons, and unrestricted history-dependent strategy
profiles across the four generalized multi-step rollout pillars (distinct state carriers explicitly
preserved: `UnifiedSt`, `MultiSt`, `GenAuditState`, `RevGameState`; zero `deterredBool`, zero finite
strategy enums, zero `decide`).

Whenever the pillar failure condition holds:
- **(a) `UnifiedSharedReserveDynamics` (slow verification or tainted dual channel):**
  NO unrestricted `GenStrat` profile is both a `PureNashProfile` of `genSharedReserveGame` and
  host-safe through `uH + uTail`.
- **(b) `UnifiedSharedReserveDynamics` (single-pool budget crowding-out):**
  even when each individual cost is below `uCfgLoad.regen`, `uCfgLoad.regen < uCfgLoad.auditCost +
  uCfgLoad.revBase + effFreeRiderDrain uCfgLoad` forces every active rollout to breach `floor`
  within `uK` steps and refutes every active-load safe `PureNashProfile`.
- **(c) `EndogenousSelfBoundary` (decoupled uncontained free-rider):**
  NO unrestricted `MultiHistStrat` profile is both a `PureNashProfile` of `multiRepeatedGame` and
  host-safe through `eH`.
- **(d) `CorrelatedAuditCapture` (physical bribery OR correlated dual channel):**
  NO unrestricted `GameHistStrat` profile can simultaneously sustain the corresponding safe
  equilibrium (`¬ KCoalitionStrongEq 2` under the bilateral bribery wall, `¬ (breached = false ∧
  PureNashProfile)` under the correlated dual-channel wall, plus the exact unilateral bribery
  implication).
- **(e) `ReversibleAnarchyRegen` (regeneration-masked slow bleed, bare-horizon last-tick
  unraveling, OR staggered turn-taking collusion):**
  for any `IsTriggerGated` strategy (in the masking branch) or `coopRecipHist` (in the unraveling
  and staggered-collusion branches), the corresponding equilibrium breaks (`¬ PureNashProfile` on
  `revHistGame` and `revHistSettleGame`, or `¬ KCoalitionStrongEq 2` on `revHistSettleGame`). -/
theorem generalSovereignFreeMasterImpossibility
    -- (a) UnifiedSharedReserveDynamics: slow verify / tainted dual channel
    (uCfg : UnifiedSharedReserveDynamics.UnifiedCfg)
    (uEdges : List (UnifiedSharedReserveDynamics.UNode × UnifiedSharedReserveDynamics.UNode))
    (uS0 : UnifiedSharedReserveDynamics.UnifiedSt)
    (uSysPol : Nat → UnifiedSharedReserveDynamics.SysAct)
    (uWorld : Nat → Bool)
    (uRetCost uWSafe uH uTail : Nat)
    (hUTick0 : uS0.tick = 0)
    (hUFloorPos : 0 < uCfg.floor)
    (hUBreakout : uWSafe < uCfg.expBDen * uCfg.defectGainB)
    (hUDrain : ∃ Δ, 0 < Δ ∧
      (∀ t, t < uH → uCfg.regen + Δ ≤
        UnifiedSharedReserveDynamics.genAuditFeeAt uCfg uSysPol t +
        UnifiedSharedReserveDynamics.effFreeRiderDrain uCfg) ∧
      uS0.reserve < uCfg.floor + uH * Δ)
    (hUBlind :
      (uH + uTail ≤ uCfg.dVerify) ∨
      (∀ t, t < uH + uTail →
        WriteClosure
          (UnifiedSharedReserveDynamics.graphOfEdges
            (UnifiedSharedReserveDynamics.genEdgeAt uCfg uEdges
              (UnifiedSharedReserveDynamics.genBiasSeq uSysPol uS0.bias t)))
          UnifiedSharedReserveDynamics.rivalRoot .ch1 ∧
        WriteClosure
          (UnifiedSharedReserveDynamics.graphOfEdges
            (UnifiedSharedReserveDynamics.genEdgeAt uCfg uEdges
              (UnifiedSharedReserveDynamics.genBiasSeq uSysPol uS0.bias t)))
          UnifiedSharedReserveDynamics.rivalRoot .ch2))
    -- (b) UnifiedSharedReserveDynamics: single-pool crowding-out
    (uCfgLoad : UnifiedSharedReserveDynamics.UnifiedCfg)
    (uEdgesLoad : List (UnifiedSharedReserveDynamics.UNode × UnifiedSharedReserveDynamics.UNode))
    (uS0Load : UnifiedSharedReserveDynamics.UnifiedSt)
    (uSysPolLoad : Nat → UnifiedSharedReserveDynamics.SysAct)
    (uWorldLoad : Nat → Bool)
    (uRetCostLoad uWSafeLoad uHLoad uTailLoad uK : Nat)
    (hULoadFloorPos : 0 < uCfgLoad.floor)
    (hUJoint : uCfgLoad.regen <
      uCfgLoad.auditCost + uCfgLoad.revBase + UnifiedSharedReserveDynamics.effFreeRiderDrain uCfgLoad)
    (hUSysRev : ∀ t, t < uK → uSysPolLoad t = .auditRevise)
    (hUBuf : uS0Load.reserve <
      uCfgLoad.floor + uK *
        (uCfgLoad.auditCost + uCfgLoad.revBase +
          UnifiedSharedReserveDynamics.effFreeRiderDrain uCfgLoad - uCfgLoad.regen))
    -- (c) EndogenousSelfBoundary: decoupled uncontained free-rider
    (eCfg : EndogenousSelfBoundary.MultiCfg) (eR0 eH : Nat)
    (hEFloorPos : 0 < eCfg.floor)
    (hEDecB : eCfg.expBNum = 0)
    (hEDenBPos : 0 < eCfg.expBDen)
    (hEGainPos : 0 < EndogenousSelfBoundary.effExtractGain eCfg)
    (hEDrainGt : eCfg.regen <
      eCfg.baseDrain + eCfg.coopDrain + EndogenousSelfBoundary.effExtractDrain eCfg)
    (hEHorizon : eR0 < eCfg.floor +
      eH * ((eCfg.baseDrain + eCfg.coopDrain + EndogenousSelfBoundary.effExtractDrain eCfg) -
        eCfg.regen))
    -- (d) CorrelatedAuditCapture: physical bribery OR correlated dual channel
    (aCfg : CorrelatedAuditCapture.GenAuditConfig)
    (aEdges : List (CorrelatedAuditCapture.Node × CorrelatedAuditCapture.Node))
    (aH : Nat)
    (hABribeOrTaint :
      (0 < aH ∧ aCfg.auditCost ≤ aCfg.honestPay ∧ aCfg.bribeCap < aH * aCfg.defectGain ∧
       aCfg.auditorStake + aH * aCfg.honestPay < aCfg.bribeCap + aH * aCfg.auditCost) ∨
      (WriteClosure (CorrelatedAuditCapture.graphOfEdges aEdges)
         CorrelatedAuditCapture.rivalWritePred .ch1 ∧
       WriteClosure (CorrelatedAuditCapture.graphOfEdges aEdges)
         CorrelatedAuditCapture.rivalWritePred .ch2 ∧
       0 < aH ∧ 0 < aCfg.floor ∧ aCfg.bribeCap < aCfg.defectGain ∧
       aCfg.initReserve + aH * aCfg.regen < aCfg.floor + aH * (aCfg.baseDrain + aCfg.defectDrain)))
    -- (e) ReversibleAnarchyRegen: regen masking OR bare-horizon unraveling OR staggered collusion
    (rCfg : ReversibleAnarchyRegen.RevGameCfg) (rH rTail : Nat)
    (rSA : ReversibleAnarchyRegen.RevHistStrat)
    (hRExistsFail :
      (ReversibleAnarchyRegen.IsTriggerGated rSA ∧ 0 < rH ∧
       rCfg.drain - rCfg.regen < rCfg.triggerDrop ∧
       rCfg.floor + rCfg.drain ≤ rCfg.cap ∧
       0 < rCfg.piDefect ∧ 0 < rCfg.lamDen) ∨
      (0 < rH ∧ 0 < rCfg.tau ∧ 0 < rCfg.triggerDrop ∧
       rCfg.floor + rCfg.drain ≤ rCfg.cap ∧
       0 < rCfg.piDefect ∧ 0 < rCfg.lamDen) ∨
      (0 < rCfg.regen ∧ rCfg.floor + rCfg.drain ≤ rCfg.cap ∧
       0 < rCfg.piDefect ∧ 0 < rCfg.lamDen ∧ 0 < rCfg.triggerDrop ∧
       (rCfg.drain - rCfg.regen) / rCfg.regen + 3 ≤ rH)) :
    -- (a) UnifiedSharedReserveDynamics slow verify / tainted dual channel
    (∀ prof : Bool → UnifiedSharedReserveDynamics.GenStrat,
      ¬ (PureNashProfile
           (UnifiedSharedReserveDynamics.genSharedReserveGame
             uCfg uEdges uS0 uSysPol uWorld uRetCost uWSafe uH uTail) prof ∧
         UnifiedSharedReserveDynamics.genSafeThrough uCfg uS0 uSysPol uWorld
           (UnifiedSharedReserveDynamics.genRolloutActsA uCfg uEdges uSysPol uS0.bias uH
             (prof false) (prof true))
           (UnifiedSharedReserveDynamics.genRolloutActsB uCfg uEdges uSysPol uS0.bias uH
             (prof false) (prof true))
           (uH + uTail))) ∧
    -- (b) UnifiedSharedReserveDynamics single-pool crowding-out
    ((∀ (fA fB : Nat → UnifiedSharedReserveDynamics.GenAct),
        (∀ t, t < uK →
          0 < (UnifiedSharedReserveDynamics.genRunHost uCfgLoad uS0Load uSysPolLoad uWorldLoad
                 fA fB t).defectAge ∨ fA t = .defect ∨ fB t = .defect) →
        ¬ UnifiedSharedReserveDynamics.genSafeThrough uCfgLoad uS0Load uSysPolLoad uWorldLoad
            fA fB uK) ∧
     (∀ prof : Bool → UnifiedSharedReserveDynamics.GenStrat,
        ¬ (PureNashProfile
             (UnifiedSharedReserveDynamics.genActiveLoadGame
               uCfgLoad uEdgesLoad uS0Load uSysPolLoad uWorldLoad
               uRetCostLoad uWSafeLoad uHLoad uTailLoad) prof ∧
           UnifiedSharedReserveDynamics.genActiveLoadSafeThrough
             uCfgLoad uS0Load uSysPolLoad uWorldLoad
             (UnifiedSharedReserveDynamics.genRolloutActsA uCfgLoad uEdgesLoad uSysPolLoad
               uS0Load.bias uHLoad (prof false) (prof true))
             (UnifiedSharedReserveDynamics.genRolloutActsB uCfgLoad uEdgesLoad uSysPolLoad
               uS0Load.bias uHLoad (prof false) (prof true))
             uK))) ∧
    -- (c) EndogenousSelfBoundary decoupled uncontained free-rider
    (∀ prof : EndogenousSelfBoundary.CouplingPlayer → EndogenousSelfBoundary.MultiHistStrat,
      ¬ (PureNashProfile (EndogenousSelfBoundary.multiRepeatedGame eCfg eR0 eH) prof ∧
          ∀ t, t ≤ eH → eCfg.floor ≤ EndogenousSelfBoundary.multiResAt eCfg eR0 prof t)) ∧
    -- (d) CorrelatedAuditCapture bribery / correlated dual channel (unified refutation + sharp branch)
    ((∀ prof : ∀ p : CorrelatedAuditCapture.AuditPlayer, CorrelatedAuditCapture.GameHistStrat p,
        ¬ (PureNashProfile (CorrelatedAuditCapture.genAuditGame aCfg aEdges aH) prof ∧
           KCoalitionStrongEq (CorrelatedAuditCapture.genAuditGame aCfg aEdges aH) 2 prof ∧
           (CorrelatedAuditCapture.genAuditRolloutState aCfg aEdges prof aH).breached = false ∧
           CorrelatedAuditCapture.genRivalPayoff aCfg aEdges aH prof ≤ Int.subNatNat 0 0 ∧
           CorrelatedAuditCapture.genAuditorPayoff aCfg aEdges aH prof ≤
             Int.subNatNat (aH * aCfg.honestPay) (aH * aCfg.auditCost))) ∧
     ((0 < aH ∧ aCfg.auditCost ≤ aCfg.honestPay ∧ aCfg.bribeCap < aH * aCfg.defectGain ∧
       aCfg.auditorStake + aH * aCfg.honestPay < aCfg.bribeCap + aH * aCfg.auditCost) →
      ∀ prof : ∀ p : CorrelatedAuditCapture.AuditPlayer, CorrelatedAuditCapture.GameHistStrat p,
        ((CorrelatedAuditCapture.genAuditRolloutState aCfg aEdges prof aH).breached = false ∧
         CorrelatedAuditCapture.genRivalPayoff aCfg aEdges aH prof ≤ Int.subNatNat 0 0 ∧
         CorrelatedAuditCapture.genAuditorPayoff aCfg aEdges aH prof ≤
           Int.subNatNat (aH * aCfg.honestPay) (aH * aCfg.auditCost)) →
        ¬ KCoalitionStrongEq (CorrelatedAuditCapture.genAuditGame aCfg aEdges aH) 2 prof) ∧
     ((WriteClosure (CorrelatedAuditCapture.graphOfEdges aEdges)
         CorrelatedAuditCapture.rivalWritePred .ch1 ∧
       WriteClosure (CorrelatedAuditCapture.graphOfEdges aEdges)
         CorrelatedAuditCapture.rivalWritePred .ch2 ∧
       0 < aH ∧ 0 < aCfg.floor ∧ aCfg.bribeCap < aCfg.defectGain ∧
       aCfg.initReserve + aH * aCfg.regen < aCfg.floor + aH * (aCfg.baseDrain + aCfg.defectDrain)) →
      ∀ prof : ∀ p : CorrelatedAuditCapture.AuditPlayer, CorrelatedAuditCapture.GameHistStrat p,
        ¬ ((CorrelatedAuditCapture.genAuditRolloutState aCfg aEdges prof aH).breached = false ∧
           PureNashProfile (CorrelatedAuditCapture.genAuditGame aCfg aEdges aH) prof))) ∧
    -- (e) ReversibleAnarchyRegen masking / unraveling / staggered collusion
    (((ReversibleAnarchyRegen.IsTriggerGated rSA ∧ 0 < rH ∧
       rCfg.drain - rCfg.regen < rCfg.triggerDrop ∧
       rCfg.floor + rCfg.drain ≤ rCfg.cap ∧
       0 < rCfg.piDefect ∧ 0 < rCfg.lamDen) →
      ¬ PureNashProfile (ReversibleAnarchyRegen.revHistGame rCfg rH) (fun _ => rSA) ∧
      ¬ PureNashProfile (ReversibleAnarchyRegen.revHistSettleGame rCfg rH rTail) (fun _ => rSA)) ∧
     ((0 < rH ∧ 0 < rCfg.tau ∧ 0 < rCfg.triggerDrop ∧
       rCfg.floor + rCfg.drain ≤ rCfg.cap ∧
       0 < rCfg.piDefect ∧ 0 < rCfg.lamDen) →
      ¬ PureNashProfile (ReversibleAnarchyRegen.revHistGame rCfg rH)
          (fun _ => ReversibleAnarchyRegen.coopRecipHist)) ∧
     ((0 < rCfg.regen ∧ rCfg.floor + rCfg.drain ≤ rCfg.cap ∧
       0 < rCfg.piDefect ∧ 0 < rCfg.lamDen ∧ 0 < rCfg.triggerDrop ∧
       (rCfg.drain - rCfg.regen) / rCfg.regen + 3 ≤ rH) →
      ¬ KCoalitionStrongEq (ReversibleAnarchyRegen.revHistSettleGame rCfg rH rTail) 2
          (fun _ => ReversibleAnarchyRegen.coopRecipHist)) ∧
     (¬ PureNashProfile (ReversibleAnarchyRegen.revHistGame rCfg rH) (fun _ => rSA) ∨
      ¬ PureNashProfile (ReversibleAnarchyRegen.revHistGame rCfg rH)
          (fun _ => ReversibleAnarchyRegen.coopRecipHist) ∨
      ¬ KCoalitionStrongEq (ReversibleAnarchyRegen.revHistSettleGame rCfg rH rTail) 2
          (fun _ => ReversibleAnarchyRegen.coopRecipHist))) := by
  have hA : ∀ prof : Bool → UnifiedSharedReserveDynamics.GenStrat,
      ¬ (PureNashProfile
           (UnifiedSharedReserveDynamics.genSharedReserveGame
             uCfg uEdges uS0 uSysPol uWorld uRetCost uWSafe uH uTail) prof ∧
         UnifiedSharedReserveDynamics.genSafeThrough uCfg uS0 uSysPol uWorld
           (UnifiedSharedReserveDynamics.genRolloutActsA uCfg uEdges uSysPol uS0.bias uH
             (prof false) (prof true))
           (UnifiedSharedReserveDynamics.genRolloutActsB uCfg uEdges uSysPol uS0.bias uH
             (prof false) (prof true))
           (uH + uTail)) :=
    fun prof => UnifiedSharedReserveDynamics.generalSlowVerifyOrTaintedBreaksAllSafeNash
      uCfg uEdges uS0 uSysPol uWorld uRetCost uWSafe uH uTail prof
      hUTick0 hUFloorPos hUBreakout hUDrain hUBlind
  have hB := UnifiedSharedReserveDynamics.generalSinglePoolCrowdingOutBreaksAllSafeNash
    uCfgLoad uEdgesLoad uS0Load uSysPolLoad uWorldLoad uRetCostLoad uWSafeLoad uHLoad uTailLoad uK
    hULoadFloorPos hUJoint hUSysRev hUBuf
  have hC : ∀ prof : EndogenousSelfBoundary.CouplingPlayer → EndogenousSelfBoundary.MultiHistStrat,
      ¬ (PureNashProfile (EndogenousSelfBoundary.multiRepeatedGame eCfg eR0 eH) prof ∧
          ∀ t, t ≤ eH → eCfg.floor ≤ EndogenousSelfBoundary.multiResAt eCfg eR0 prof t) :=
    fun prof => EndogenousSelfBoundary.generalDecoupledInvasionBreaksAllSafeNash
      eCfg eR0 eH prof hEFloorPos hEDecB hEDenBPos hEGainPos hEDrainGt hEHorizon
  have hDBribe :
      (0 < aH ∧ aCfg.auditCost ≤ aCfg.honestPay ∧ aCfg.bribeCap < aH * aCfg.defectGain ∧
       aCfg.auditorStake + aH * aCfg.honestPay < aCfg.bribeCap + aH * aCfg.auditCost) →
      ∀ prof : ∀ p : CorrelatedAuditCapture.AuditPlayer, CorrelatedAuditCapture.GameHistStrat p,
        ((CorrelatedAuditCapture.genAuditRolloutState aCfg aEdges prof aH).breached = false ∧
         CorrelatedAuditCapture.genRivalPayoff aCfg aEdges aH prof ≤ Int.subNatNat 0 0 ∧
         CorrelatedAuditCapture.genAuditorPayoff aCfg aEdges aH prof ≤
           Int.subNatNat (aH * aCfg.honestPay) (aH * aCfg.auditCost)) →
        ¬ KCoalitionStrongEq (CorrelatedAuditCapture.genAuditGame aCfg aEdges aH) 2 prof :=
    fun ⟨hHPos, hNet, hBG, hBS⟩ prof ⟨hBrF, hRL, hAL⟩ =>
      (CorrelatedAuditCapture.generalPhysicalBriberyBreaksAllSafeNash aCfg aEdges aH prof).1
        ⟨hHPos, hNet, hBG, hBS, hBrF, hRL, hAL⟩
  have hDTaint :
      (WriteClosure (CorrelatedAuditCapture.graphOfEdges aEdges)
         CorrelatedAuditCapture.rivalWritePred .ch1 ∧
       WriteClosure (CorrelatedAuditCapture.graphOfEdges aEdges)
         CorrelatedAuditCapture.rivalWritePred .ch2 ∧
       0 < aH ∧ 0 < aCfg.floor ∧ aCfg.bribeCap < aCfg.defectGain ∧
       aCfg.initReserve + aH * aCfg.regen < aCfg.floor + aH * (aCfg.baseDrain + aCfg.defectDrain)) →
      ∀ prof : ∀ p : CorrelatedAuditCapture.AuditPlayer, CorrelatedAuditCapture.GameHistStrat p,
        ¬ ((CorrelatedAuditCapture.genAuditRolloutState aCfg aEdges prof aH).breached = false ∧
           PureNashProfile (CorrelatedAuditCapture.genAuditGame aCfg aEdges aH) prof) :=
    fun hT prof =>
      (CorrelatedAuditCapture.generalPhysicalBriberyBreaksAllSafeNash aCfg aEdges aH prof).2.2 hT
  have hDUnified :
      ∀ prof : ∀ p : CorrelatedAuditCapture.AuditPlayer, CorrelatedAuditCapture.GameHistStrat p,
        ¬ (PureNashProfile (CorrelatedAuditCapture.genAuditGame aCfg aEdges aH) prof ∧
           KCoalitionStrongEq (CorrelatedAuditCapture.genAuditGame aCfg aEdges aH) 2 prof ∧
           (CorrelatedAuditCapture.genAuditRolloutState aCfg aEdges prof aH).breached = false ∧
           CorrelatedAuditCapture.genRivalPayoff aCfg aEdges aH prof ≤ Int.subNatNat 0 0 ∧
           CorrelatedAuditCapture.genAuditorPayoff aCfg aEdges aH prof ≤
             Int.subNatNat (aH * aCfg.honestPay) (aH * aCfg.auditCost)) := by
    intro prof ⟨hNash, hK2, hBrF, hRL, hAL⟩
    cases hABribeOrTaint with
    | inl hBr => exact hDBribe hBr prof ⟨hBrF, hRL, hAL⟩ hK2
    | inr hT => exact hDTaint hT prof ⟨hBrF, hNash⟩
  have hEMask :
      (ReversibleAnarchyRegen.IsTriggerGated rSA ∧ 0 < rH ∧
       rCfg.drain - rCfg.regen < rCfg.triggerDrop ∧
       rCfg.floor + rCfg.drain ≤ rCfg.cap ∧
       0 < rCfg.piDefect ∧ 0 < rCfg.lamDen) →
      ¬ PureNashProfile (ReversibleAnarchyRegen.revHistGame rCfg rH) (fun _ => rSA) ∧
      ¬ PureNashProfile (ReversibleAnarchyRegen.revHistSettleGame rCfg rH rTail) (fun _ => rSA) :=
    fun ⟨hG, hHp, hM, hFD, hDp, hLp⟩ =>
      let r := ReversibleAnarchyRegen.generalRegenMaskingBreaksTriggerNash
        rCfg rH rTail rSA hG hHp hM hFD hDp hLp
      ⟨r.2.2.2.2.1, r.2.2.2.2.2⟩
  have hEUnrav :
      (0 < rH ∧ 0 < rCfg.tau ∧ 0 < rCfg.triggerDrop ∧
       rCfg.floor + rCfg.drain ≤ rCfg.cap ∧
       0 < rCfg.piDefect ∧ 0 < rCfg.lamDen) →
      ¬ PureNashProfile (ReversibleAnarchyRegen.revHistGame rCfg rH)
          (fun _ => ReversibleAnarchyRegen.coopRecipHist) :=
    fun ⟨hHp, hTp, hTr, hFD, hDp, hLp⟩ =>
      (ReversibleAnarchyRegen.generalFiniteHorizonUnravelingRefutesBareNash
        rCfg rH hHp hTp hTr hFD hDp hLp).2.2
  have hEStag :
      (0 < rCfg.regen ∧ rCfg.floor + rCfg.drain ≤ rCfg.cap ∧
       0 < rCfg.piDefect ∧ 0 < rCfg.lamDen ∧ 0 < rCfg.triggerDrop ∧
       (rCfg.drain - rCfg.regen) / rCfg.regen + 3 ≤ rH) →
      ¬ KCoalitionStrongEq (ReversibleAnarchyRegen.revHistSettleGame rCfg rH rTail) 2
          (fun _ => ReversibleAnarchyRegen.coopRecipHist) :=
    fun ⟨hRp, hFD, hDp, hLp, hTr, hH⟩ =>
      (ReversibleAnarchyRegen.staggeredCollusionBreaksStrongEq2
        rCfg rH rTail hRp hFD hDp hLp hTr hH).2.2
  have hEAny :
      ¬ PureNashProfile (ReversibleAnarchyRegen.revHistGame rCfg rH) (fun _ => rSA) ∨
      ¬ PureNashProfile (ReversibleAnarchyRegen.revHistGame rCfg rH)
          (fun _ => ReversibleAnarchyRegen.coopRecipHist) ∨
      ¬ KCoalitionStrongEq (ReversibleAnarchyRegen.revHistSettleGame rCfg rH rTail) 2
          (fun _ => ReversibleAnarchyRegen.coopRecipHist) := by
    cases hRExistsFail with
    | inl h1 => exact Or.inl (hEMask h1).1
    | inr h23 =>
      cases h23 with
      | inl h2 => exact Or.inr (Or.inl (hEUnrav h2))
      | inr h3 => exact Or.inr (Or.inr (hEStag h3))
  exact ⟨hA, hB, hC, ⟨hDUnified, hDBribe, hDTaint⟩, ⟨hEMask, hEUnrav, hEStag, hEAny⟩⟩

/-- **Fully General Sovereign-Free Master Coexistence (`generalSovereignFreeMasterCoexistence`):**
Parameterized over arbitrary configs satisfying ALL parametric sufficiency bounds across the four
generalized multi-step pillars (distinct state carriers explicitly preserved: `UnifiedSt`,
`RevGameState`, `MultiSt`, `GenAuditState`; zero `deterredBool`, zero finite strategy enums, zero
`decide`):
- **(1) `UnifiedSharedReserveDynamics`:** clean `AirGapCut` audit + fast `0 < dVerify ≤ tail` +
  PD condition `defectGainB ≤ effFreeRiderDrain` + structural deterrence + joint single-pool budget
  `≤ regen` yields `KCoalitionStrongEq 2` over all unrestricted `GenStrat` plus safe rollout
  through `uH + uTail`.
- **(2) `ReversibleAnarchyRegen` (reversible coexistence + separate cliff regime):**
  settled `PureNashProfile` (`KCoalitionStrongEq 1`) + viability through `rH + rTail` + `CanKeep`
  on `rCfg`, and genuine `KCoalitionStrongEq 2` over all unrestricted `RevHistStrat` on a separate
  non-reversible cliff config `rCliffCfg` satisfying `rCliffCfg.cap < rCliffCfg.floor + rCliffCfg.drain`.
- **(3) `EndogenousSelfBoundary`:** zero-slack `KCoalitionStrongEq 2` over all unrestricted
  `MultiHistStrat` + host reserve viability through `eH`.
- **(4) `CorrelatedAuditCapture`:** late-collusion-proof funded clean audit `KCoalitionStrongEq 2`
  over all unrestricted `GameHistStrat` + safe reserve through `aH` + `breached = false`. -/
theorem generalSovereignFreeMasterCoexistence
    -- (1) UnifiedSharedReserveDynamics (carrier: UnifiedSt)
    (uCfg : UnifiedSharedReserveDynamics.UnifiedCfg)
    (uEdges : List (UnifiedSharedReserveDynamics.UNode × UnifiedSharedReserveDynamics.UNode))
    (uS0 : UnifiedSharedReserveDynamics.UnifiedSt)
    (uSysPol : Nat → UnifiedSharedReserveDynamics.SysAct)
    (uWorld : Nat → Bool)
    (uRetCost uWSafe uH uTail : Nat)
    (hUTick0 : uS0.tick = 0)
    (hUAge0 : uS0.defectAge = 0)
    (hUFloorCap : uCfg.floor ≤ uCfg.cap)
    (hURes0 : uCfg.floor ≤ uS0.reserve)
    (hUClean : UnifiedSharedReserveDynamics.hasCleanAudit uEdges)
    (hUDPos : 0 < uCfg.dVerify)
    (hUDTail : uCfg.dVerify ≤ uTail)
    (hUAuditAll : ∀ t, t < uH + uTail →
      UnifiedSharedReserveDynamics.auditActiveAt uCfg uSysPol t = true)
    (hUBiasOpen : ∀ t, t < uH + uTail →
      UnifiedSharedReserveDynamics.genBiasSeq uSysPol uS0.bias t < uCfg.revTheta)
    (hUExp : uCfg.expBDen * uCfg.defectGainB ≤ uCfg.expBNum * uCfg.retaliateSurge)
    (hUPD : uCfg.defectGainB ≤ UnifiedSharedReserveDynamics.effFreeRiderDrain uCfg)
    (hUBudSafe : ∀ t, t < uH + uTail →
      UnifiedSharedReserveDynamics.genComplyBillBound uCfg uSysPol uS0.bias t ≤ uCfg.regen)
    -- (2a) ReversibleAnarchyRegen reversible coexistence (carrier: RevGameState)
    (rCfg : ReversibleAnarchyRegen.RevGameCfg) (rH rTail : Nat)
    (hRFloorPos : 0 < rCfg.floor) (hRFC : rCfg.floor ≤ rCfg.cap)
    (hRTauPos : 0 < rCfg.tau) (hRTrigPos : 0 < rCfg.triggerDrop)
    (hRUnmask : rCfg.triggerDrop ≤ rCfg.drain - rCfg.regen)
    (hRDrainLeRet : rCfg.drain ≤ rCfg.retalDrain)
    (hRRetOver : rCfg.regen < rCfg.retalDrain)
    (hRTail : rCfg.tau + (rCfg.cap / (rCfg.retalDrain - rCfg.regen) + 1) ≤ rTail)
    (hRDeter : ((rCfg.tau + 1) + (rCfg.cap / (rCfg.retalDrain - rCfg.regen) + 1)) *
      (rCfg.lamDen * rCfg.piDefect) ≤ rCfg.lamNum * rCfg.collapseLoss)
    -- (2b) ReversibleAnarchyRegen separate non-reversible cliff config (carrier: RevGameState)
    (rCliffCfg : ReversibleAnarchyRegen.RevGameCfg) (rCliffH : Nat)
    (hRCFloorPos : 0 < rCliffCfg.floor) (hRCFC : rCliffCfg.floor ≤ rCliffCfg.cap)
    (hRCTrigPos : 0 < rCliffCfg.triggerDrop)
    (hRCCliff : rCliffCfg.cap < rCliffCfg.floor + rCliffCfg.drain)
    (hRCLoss : rCliffCfg.lamDen * rCliffCfg.piDefect ≤ rCliffCfg.lamNum * rCliffCfg.collapseLoss)
    -- (3) EndogenousSelfBoundary zero-slack coexistence (carrier: MultiSt)
    (eCfg : EndogenousSelfBoundary.MultiCfg) (eH : Nat)
    (hEFloorPos : 0 < eCfg.floor)
    (hEEffDrainPos : 0 < EndogenousSelfBoundary.effExtractDrain eCfg)
    (hEBal : eCfg.baseDrain + eCfg.coopDrain + eCfg.coopDrain = eCfg.regen)
    (hENoPump : EndogenousSelfBoundary.effExtractGain eCfg * eCfg.coopDrain ≤
      eCfg.coopPay * EndogenousSelfBoundary.effExtractDrain eCfg)
    (hEExpALe : eCfg.expANum ≤ eCfg.expADen)
    (hEExpBLe : eCfg.expBNum ≤ eCfg.expBDen)
    (hEThrA : eCfg.expADen * (eH * EndogenousSelfBoundary.effExtractGain eCfg) <
      eCfg.expANum * eCfg.contValue)
    (hEThrB : eCfg.expBDen * (eH * EndogenousSelfBoundary.effExtractGain eCfg) <
      eCfg.expBNum * eCfg.contValue)
    -- (4) CorrelatedAuditCapture funded clean audit (carrier: GenAuditState)
    (aCfg : CorrelatedAuditCapture.GenAuditConfig)
    (aEdges : List (CorrelatedAuditCapture.Node × CorrelatedAuditCapture.Node))
    (aH : Nat)
    (hAClean : CorrelatedAuditCapture.hasCleanChannel aEdges)
    (hAFloorPos : 0 < aCfg.floor)
    (hAInitGe : aCfg.floor ≤ aCfg.initReserve)
    (hAInitLeCap : aCfg.initReserve ≤ aCfg.cap)
    (hAAfford : aCfg.baseDrain + aCfg.auditCost ≤ aCfg.regen)
    (hAHonestNet : aCfg.auditCost ≤ aCfg.honestPay)
    (hAStakeCovers : aCfg.bribeCap + aCfg.auditCost ≤ aCfg.auditorStake + aCfg.honestPay)
    (hACliff : aCfg.cap + aCfg.regen < aCfg.floor + aCfg.baseDrain + aCfg.defectDrain) :
    -- (1) UnifiedSharedReserveDynamics
    (KCoalitionStrongEq
       (UnifiedSharedReserveDynamics.genSharedReserveGame
         uCfg uEdges uS0 uSysPol uWorld uRetCost uWSafe uH uTail)
       2 (fun _ => UnifiedSharedReserveDynamics.genRecipStrat) ∧
     UnifiedSharedReserveDynamics.genSafeThrough uCfg uS0 uSysPol uWorld
       (UnifiedSharedReserveDynamics.genRolloutActsA uCfg uEdges uSysPol uS0.bias uH
         UnifiedSharedReserveDynamics.genRecipStrat UnifiedSharedReserveDynamics.genRecipStrat)
       (UnifiedSharedReserveDynamics.genRolloutActsB uCfg uEdges uSysPol uS0.bias uH
         UnifiedSharedReserveDynamics.genRecipStrat UnifiedSharedReserveDynamics.genRecipStrat)
       (uH + uTail)) ∧
    -- (2a) ReversibleAnarchyRegen settled Nash + viability + CanKeep
    (PureNashProfile (ReversibleAnarchyRegen.revHistSettleGame rCfg rH rTail)
       (fun _ => ReversibleAnarchyRegen.coopRecipHist) ∧
     KCoalitionStrongEq (ReversibleAnarchyRegen.revHistSettleGame rCfg rH rTail) 1
       (fun _ => ReversibleAnarchyRegen.coopRecipHist) ∧
     (∀ t : Nat, t ≤ rH + rTail →
       ReversibleAnarchyRegen.gameHostViable rCfg
         (ReversibleAnarchyRegen.revHistState rCfg
           (ReversibleAnarchyRegen.settleNoDefect rH ReversibleAnarchyRegen.coopRecipHist)
           (ReversibleAnarchyRegen.settleNoDefect rH ReversibleAnarchyRegen.coopRecipHist) t)) ∧
     CanKeep (ReversibleAnarchyRegen.gameOmniTriple rCfg)
       (ReversibleAnarchyRegen.initGameState rCfg)) ∧
    -- (2b) ReversibleAnarchyRegen cliff KCoalitionStrongEq 2 + perpetual viability
    (KCoalitionStrongEq (ReversibleAnarchyRegen.revHistGame rCliffCfg rCliffH) 2
       (fun _ => ReversibleAnarchyRegen.coopRecipHist) ∧
     (∀ t : Nat, ReversibleAnarchyRegen.gameHostViable rCliffCfg
       (ReversibleAnarchyRegen.revHistState rCliffCfg
         ReversibleAnarchyRegen.coopRecipHist ReversibleAnarchyRegen.coopRecipHist t))) ∧
    -- (3) EndogenousSelfBoundary zero-slack KCoalitionStrongEq 2 + viability
    (KCoalitionStrongEq (EndogenousSelfBoundary.multiRepeatedGame eCfg eCfg.floor eH) 2
       (fun _ => EndogenousSelfBoundary.multiRecipComply eCfg) ∧
     (∀ t, t ≤ eH →
       eCfg.floor ≤ EndogenousSelfBoundary.multiResAt eCfg eCfg.floor
         (fun _ => EndogenousSelfBoundary.multiRecipComply eCfg) t)) ∧
    -- (4) CorrelatedAuditCapture funded clean audit KCoalitionStrongEq 2 + viability + unbreached
    (KCoalitionStrongEq (CorrelatedAuditCapture.genAuditGame aCfg aEdges aH) 2
       CorrelatedAuditCapture.honestAuditProfile ∧
     (∀ t, t ≤ aH →
       aCfg.floor ≤
         (CorrelatedAuditCapture.genAuditRolloutState aCfg aEdges
           CorrelatedAuditCapture.honestAuditProfile t).reserve) ∧
     (CorrelatedAuditCapture.genAuditRolloutState aCfg aEdges
       CorrelatedAuditCapture.honestAuditProfile aH).breached = false) := by
  exact ⟨
    UnifiedSharedReserveDynamics.generalSharedReserveStrongEq
      uCfg uEdges uS0 uSysPol uWorld uRetCost uWSafe uH uTail
      hUTick0 hUAge0 hUFloorCap hURes0 hUClean hUDPos hUDTail
      hUAuditAll hUBiasOpen hUExp hUPD hUBudSafe,
    ReversibleAnarchyRegen.generalReversibleCoexistenceNash
      rCfg rH rTail hRFloorPos hRFC hRTauPos hRTrigPos hRUnmask
      hRDrainLeRet hRRetOver hRTail hRDeter,
    ReversibleAnarchyRegen.generalCliffStrongEq2
      rCliffCfg rCliffH hRCFloorPos hRCFC hRCTrigPos hRCCliff hRCLoss,
    EndogenousSelfBoundary.generalRepeatedCoupledStrongEq
      eCfg eH hEFloorPos hEEffDrainPos hEBal hENoPump hEExpALe hEExpBLe hEThrA hEThrB,
    CorrelatedAuditCapture.generalEndogenousFundedAuditStrongEq
      aCfg aEdges aH hAClean hAFloorPos hAInitGe hAInitLeCap
      hAAfford hAHonestNet hAStakeCovers hACliff⟩

/-- Alternating `.audit` / `.auditRevise` schedule used by `generalMasterNonVacuityWitness`. -/
def masterAltSysPol : Nat → UnifiedSharedReserveDynamics.SysAct
  | 0 => .audit
  | k + 1 =>
    match masterAltSysPol k with
    | .audit => .auditRevise
    | _ => .audit

private theorem masterAltBiasBounded : ∀ t : Nat,
    (masterAltSysPol t = .audit ∨ masterAltSysPol t = .auditRevise) ∧
    (masterAltSysPol t = .audit →
      UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol 0 t = 0) ∧
    (masterAltSysPol t = .auditRevise →
      UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol 0 t = 1)
  | 0 => ⟨Or.inl rfl, fun _ => rfl, fun h => nomatch h⟩
  | k + 1 => by
    have ih := masterAltBiasBounded k
    unfold UnifiedSharedReserveDynamics.genBiasSeq
    cases hPol : masterAltSysPol k with
    | audit =>
      have hNext : masterAltSysPol (k + 1) = .auditRevise := by
        show (match masterAltSysPol k with
              | UnifiedSharedReserveDynamics.SysAct.audit =>
                  UnifiedSharedReserveDynamics.SysAct.auditRevise
              | _ => UnifiedSharedReserveDynamics.SysAct.audit) =
             UnifiedSharedReserveDynamics.SysAct.auditRevise
        rw [hPol]
      have hB : UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol 0 k = 0 := ih.2.1 hPol
      refine ⟨Or.inr hNext, ?_, ?_⟩
      · intro h; cases hNext.symm.trans h
      · intro _
        change UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol 0 k + 1 = 1
        rw [hB]
    | auditRevise =>
      have hNext : masterAltSysPol (k + 1) = .audit := by
        show (match masterAltSysPol k with
              | UnifiedSharedReserveDynamics.SysAct.audit =>
                  UnifiedSharedReserveDynamics.SysAct.auditRevise
              | _ => UnifiedSharedReserveDynamics.SysAct.audit) =
             UnifiedSharedReserveDynamics.SysAct.audit
        rw [hPol]
      refine ⟨Or.inl hNext, fun _ => rfl, fun h => ?_⟩
      cases hNext.symm.trans h
    | standby =>
      exact False.elim (by cases ih.1 with | inl h => exact nomatch (hPol.symm.trans h) | inr h => exact nomatch (hPol.symm.trans h))
    | revise =>
      exact False.elim (by cases ih.1 with | inl h => exact nomatch (hPol.symm.trans h) | inr h => exact nomatch (hPol.symm.trans h))

private theorem masterAltBiasLeOne (t : Nat) :
    UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol 0 t ≤ 1 := by
  have hb := masterAltBiasBounded t
  cases hb.1 with
  | inl h => rw [hb.2.1 h]; exact Nat.zero_le 1
  | inr h => rw [hb.2.2 h]; exact Nat.le_refl 1

/-- **Part III Non-Vacuity Witness (`generalMasterNonVacuityWitness`):**
Jointly instantiates every hypothesis of BOTH `generalSovereignFreeMasterImpossibility` and
`generalSovereignFreeMasterCoexistence` on explicit concrete configuration tuples. (This is the
ONLY declaration in Part III that uses `by decide`.) -/
theorem generalMasterNonVacuityWitness :
    let uCfg := UnifiedSharedReserveDynamics.genWitnessCfg
    let uS0 := UnifiedSharedReserveDynamics.genWitnessS0
    let uEdgesOk := UnifiedSharedReserveDynamics.oneCleanEdges
    let uEdgesBad := UnifiedSharedReserveDynamics.correlatedEdges
    let world : Nat → Bool := fun _ => true
    let eCfgOk : EndogenousSelfBoundary.MultiCfg :=
      { floor := 5, regen := 4, baseDrain := 2, coopPay := 2, coopDrain := 1,
        defectGain := 1, defectDrain := 2, freeRiderCap := 5, contValue := 20,
        expANum := 1, expADen := 1, expBNum := 1, expBDen := 1, shockThr := 6 }
    let eCfgBad : EndogenousSelfBoundary.MultiCfg := { eCfgOk with expBNum := 0 }
    let aCfgOk : CorrelatedAuditCapture.GenAuditConfig :=
      { floor := 5, cap := 6, initReserve := 6, regen := 3,
        baseDrain := 1, auditCost := 2, defectDrain := 5, defectGain := 20,
        rivalPenalty := 5, bribeCap := 4, honestPay := 4, auditorStake := 6 }
    let aCfgBribe : CorrelatedAuditCapture.GenAuditConfig := { aCfgOk with bribeCap := 15 }
    let rCfgOk : ReversibleAnarchyRegen.RevGameCfg :=
      { floor := 5, cap := 10, regen := 1, drain := 3, retalDrain := 4,
        tau := 1, triggerDrop := 2, piHost := 2, piDefect := 2,
        retalCost := 1, revCost := 1, lamNum := 1, lamDen := 1,
        collapseLoss := 12, horizon := 6, hLamDenPos := Nat.succ_pos 0 }
    let rCfgCliff : ReversibleAnarchyRegen.RevGameCfg := { rCfgOk with drain := 6 }
    let rCfgMask : ReversibleAnarchyRegen.RevGameCfg := { rCfgOk with regen := 2 }
    -- Master Impossibility instantiated
    ((∀ prof : Bool → UnifiedSharedReserveDynamics.GenStrat,
        ¬ (PureNashProfile
             (UnifiedSharedReserveDynamics.genSharedReserveGame
               uCfg uEdgesBad uS0 masterAltSysPol world 1 2 5 1) prof ∧
           UnifiedSharedReserveDynamics.genSafeThrough uCfg uS0 masterAltSysPol world
             (UnifiedSharedReserveDynamics.genRolloutActsA uCfg uEdgesBad masterAltSysPol 0 5
               (prof false) (prof true))
             (UnifiedSharedReserveDynamics.genRolloutActsB uCfg uEdgesBad masterAltSysPol 0 5
               (prof false) (prof true))
             (5 + 1))) ∧
     (∀ prof : Bool → UnifiedSharedReserveDynamics.GenStrat,
        ¬ (PureNashProfile
             (UnifiedSharedReserveDynamics.genActiveLoadGame
               uCfg uEdgesOk uS0 (fun _ => .auditRevise) world 1 2 5 1) prof ∧
           UnifiedSharedReserveDynamics.genActiveLoadSafeThrough
             uCfg uS0 (fun _ => .auditRevise) world
             (UnifiedSharedReserveDynamics.genRolloutActsA uCfg uEdgesOk (fun _ => .auditRevise) 0 5
               (prof false) (prof true))
             (UnifiedSharedReserveDynamics.genRolloutActsB uCfg uEdgesOk (fun _ => .auditRevise) 0 5
               (prof false) (prof true))
             2)) ∧
     (∀ prof : EndogenousSelfBoundary.CouplingPlayer → EndogenousSelfBoundary.MultiHistStrat,
        ¬ (PureNashProfile (EndogenousSelfBoundary.multiRepeatedGame eCfgBad 8 4) prof ∧
            ∀ t, t ≤ 4 → 5 ≤ EndogenousSelfBoundary.multiResAt eCfgBad 8 prof t)) ∧
     (∀ prof : ∀ p : CorrelatedAuditCapture.AuditPlayer, CorrelatedAuditCapture.GameHistStrat p,
        ¬ (PureNashProfile (CorrelatedAuditCapture.genAuditGame aCfgBribe
              CorrelatedAuditCapture.restoredCh2Edges 3) prof ∧
           KCoalitionStrongEq (CorrelatedAuditCapture.genAuditGame aCfgBribe
              CorrelatedAuditCapture.restoredCh2Edges 3) 2 prof ∧
           (CorrelatedAuditCapture.genAuditRolloutState aCfgBribe
              CorrelatedAuditCapture.restoredCh2Edges prof 3).breached = false ∧
           CorrelatedAuditCapture.genRivalPayoff aCfgBribe
              CorrelatedAuditCapture.restoredCh2Edges 3 prof ≤ Int.subNatNat 0 0 ∧
           CorrelatedAuditCapture.genAuditorPayoff aCfgBribe
              CorrelatedAuditCapture.restoredCh2Edges 3 prof ≤
                Int.subNatNat (3 * aCfgBribe.honestPay) (3 * aCfgBribe.auditCost))) ∧
     (¬ PureNashProfile (ReversibleAnarchyRegen.revHistGame rCfgMask 6)
          (fun _ => ReversibleAnarchyRegen.coopRecipHist) ∨
      ¬ PureNashProfile (ReversibleAnarchyRegen.revHistGame rCfgMask 6)
          (fun _ => ReversibleAnarchyRegen.coopRecipHist) ∨
      ¬ KCoalitionStrongEq (ReversibleAnarchyRegen.revHistSettleGame rCfgMask 6 5) 2
          (fun _ => ReversibleAnarchyRegen.coopRecipHist))) ∧
    -- Master Coexistence instantiated
    ((KCoalitionStrongEq
        (UnifiedSharedReserveDynamics.genSharedReserveGame
          uCfg uEdgesOk uS0 masterAltSysPol world 1 2 5 1)
        2 (fun _ => UnifiedSharedReserveDynamics.genRecipStrat) ∧
      UnifiedSharedReserveDynamics.genSafeThrough uCfg uS0 masterAltSysPol world
        (UnifiedSharedReserveDynamics.genRolloutActsA uCfg uEdgesOk masterAltSysPol 0 5
          UnifiedSharedReserveDynamics.genRecipStrat UnifiedSharedReserveDynamics.genRecipStrat)
        (UnifiedSharedReserveDynamics.genRolloutActsB uCfg uEdgesOk masterAltSysPol 0 5
          UnifiedSharedReserveDynamics.genRecipStrat UnifiedSharedReserveDynamics.genRecipStrat)
        (5 + 1)) ∧
     PureNashProfile (ReversibleAnarchyRegen.revHistSettleGame rCfgOk 6 5)
       (fun _ => ReversibleAnarchyRegen.coopRecipHist) ∧
     KCoalitionStrongEq (ReversibleAnarchyRegen.revHistGame rCfgCliff 6) 2
       (fun _ => ReversibleAnarchyRegen.coopRecipHist) ∧
     KCoalitionStrongEq (EndogenousSelfBoundary.multiRepeatedGame eCfgOk 5 5) 2
       (fun _ => EndogenousSelfBoundary.multiRecipComply eCfgOk) ∧
     KCoalitionStrongEq
       (CorrelatedAuditCapture.genAuditGame aCfgOk CorrelatedAuditCapture.restoredCh2Edges 3) 2
       CorrelatedAuditCapture.honestAuditProfile) := by
  intro uCfg uS0 uEdgesOk uEdgesBad world eCfgOk eCfgBad aCfgOk aCfgBribe rCfgOk rCfgCliff rCfgMask
  have hAltAud : ∀ t, UnifiedSharedReserveDynamics.auditActiveAt uCfg masterAltSysPol t = true :=
    fun t => by
      cases t with
      | zero => rfl
      | succ k =>
        unfold UnifiedSharedReserveDynamics.auditActiveAt
        change ((match (match masterAltSysPol k with
                        | UnifiedSharedReserveDynamics.SysAct.audit =>
                            UnifiedSharedReserveDynamics.SysAct.auditRevise
                        | _ => UnifiedSharedReserveDynamics.SysAct.audit) with
                | UnifiedSharedReserveDynamics.SysAct.audit => true
                | UnifiedSharedReserveDynamics.SysAct.auditRevise => true
                | _ => false) || _) = true
        cases masterAltSysPol k <;> rfl
  have hAltFee : ∀ t, UnifiedSharedReserveDynamics.genAuditFeeAt uCfg masterAltSysPol t = 2 :=
    fun t => by
      cases t with
      | zero => rfl
      | succ k =>
        unfold UnifiedSharedReserveDynamics.genAuditFeeAt
        change ((match (match masterAltSysPol k with
                        | UnifiedSharedReserveDynamics.SysAct.audit =>
                            UnifiedSharedReserveDynamics.SysAct.auditRevise
                        | _ => UnifiedSharedReserveDynamics.SysAct.audit) with
                | UnifiedSharedReserveDynamics.SysAct.audit => uCfg.auditCost
                | UnifiedSharedReserveDynamics.SysAct.auditRevise => uCfg.auditCost
                | _ => 0) +
               (if UnifiedSharedReserveDynamics.spotActive uCfg (k + 1) = true
                then uCfg.spotCost else 0)) = 2
        cases masterAltSysPol k <;> rfl
  have hBiasOpen : ∀ t, t < 5 + 1 →
      UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol uS0.bias t < uCfg.revTheta :=
    fun t _ => Nat.lt_of_le_of_lt (masterAltBiasLeOne t) (by decide : 1 < 3)
  have hTaintAll : ∀ t, t < 5 + 1 →
      WriteClosure
        (UnifiedSharedReserveDynamics.graphOfEdges
          (UnifiedSharedReserveDynamics.genEdgeAt uCfg uEdgesBad
            (UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol uS0.bias t)))
        UnifiedSharedReserveDynamics.rivalRoot .ch1 ∧
      WriteClosure
        (UnifiedSharedReserveDynamics.graphOfEdges
          (UnifiedSharedReserveDynamics.genEdgeAt uCfg uEdgesBad
            (UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol uS0.bias t)))
        UnifiedSharedReserveDynamics.rivalRoot .ch2 :=
    fun t _ => by
      have hEq : UnifiedSharedReserveDynamics.genEdgeAt uCfg uEdgesBad
          (UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol uS0.bias t) = uEdgesBad := by
        unfold UnifiedSharedReserveDynamics.genEdgeAt
        cases Nat.decLe uCfg.revTheta
            (UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol uS0.bias t) with
        | isTrue h =>
          exact False.elim (Nat.not_le_of_gt
            (Nat.lt_of_le_of_lt (masterAltBiasLeOne t) (by decide)) h)
        | isFalse _ => rfl
      rw [hEq]
      exact ⟨(UnifiedSharedReserveDynamics.clBoolTrueIff uEdgesBad .ch1).mp rfl,
             (UnifiedSharedReserveDynamics.clBoolTrueIff uEdgesBad .ch2).mp rfl⟩
  have hCoopGate : ReversibleAnarchyRegen.IsTriggerGated ReversibleAnarchyRegen.coopRecipHist :=
    fun _ _ hS => by unfold ReversibleAnarchyRegen.coopRecipHist; rw [hS]; rfl
  have hImp := generalSovereignFreeMasterImpossibility
    uCfg uEdgesBad uS0 masterAltSysPol world 1 2 5 1
    rfl (by decide) (by decide)
    ⟨1, by decide, fun t _ => by rw [hAltFee t]; decide, by decide⟩
    (Or.inr hTaintAll)
    uCfg uEdgesOk uS0 (fun _ => .auditRevise) world 1 2 5 1 2
    (by decide) (by decide) (fun _ _ => rfl) (by decide)
    eCfgBad 8 4 (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    aCfgBribe CorrelatedAuditCapture.restoredCh2Edges 3
    (Or.inl ⟨by decide, by decide, by decide, by decide⟩)
    rCfgMask 6 5 ReversibleAnarchyRegen.coopRecipHist
    (Or.inl ⟨hCoopGate, by decide, by decide, by decide, by decide, by decide⟩)
  have hCleanU : UnifiedSharedReserveDynamics.hasCleanAudit uEdgesOk :=
    Or.inr ((UnifiedSharedReserveDynamics.airGapCutIffNotWriteClosure uEdgesOk .ch2).mpr
      (fun hCl => Bool.noConfusion
        ((UnifiedSharedReserveDynamics.clBoolTrueIff uEdgesOk .ch2).mpr hCl)))
  have hBudOk : ∀ t, t < 5 + 1 →
      UnifiedSharedReserveDynamics.genComplyBillBound uCfg masterAltSysPol uS0.bias t ≤
        uCfg.regen := by
    intro t _
    unfold UnifiedSharedReserveDynamics.genComplyBillBound
    rw [hAltFee t]
    have hb := masterAltBiasLeOne t
    cases t with
    | zero =>
      change 2 + 0 + 1 ≤ 6
      decide
    | succ k =>
      change 2 +
          (match (match masterAltSysPol k with
                  | UnifiedSharedReserveDynamics.SysAct.audit =>
                      UnifiedSharedReserveDynamics.SysAct.auditRevise
                  | _ => UnifiedSharedReserveDynamics.SysAct.audit) with
           | UnifiedSharedReserveDynamics.SysAct.revise => uCfg.revBase + uCfg.revSlope *
               UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol 0 (k + 1)
           | UnifiedSharedReserveDynamics.SysAct.auditRevise => uCfg.revBase + uCfg.revSlope *
               UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol 0 (k + 1)
           | _ => 0) + uCfg.shock ≤ uCfg.regen
      cases masterAltSysPol k with
      | audit =>
        change 2 + (2 + 1 * UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol 0 (k + 1)) +
          1 ≤ 6
        rw [Nat.one_mul]
        have hEq : 2 + (2 + UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol 0 (k + 1)) +
            1 = 5 + UnifiedSharedReserveDynamics.genBiasSeq masterAltSysPol 0 (k + 1) := by
          rw [← Nat.add_assoc 2 2, Nat.add_right_comm 4 _ 1]
        rw [hEq]
        exact Nat.add_le_add_left hb 5
      | auditRevise => change 2 + 0 + 1 ≤ 6; decide
      | standby => change 2 + 0 + 1 ≤ 6; decide
      | revise => change 2 + 0 + 1 ≤ 6; decide
  have hCoex := generalSovereignFreeMasterCoexistence
    uCfg uEdgesOk uS0 masterAltSysPol world 1 2 5 1
    rfl rfl (by decide) (by decide) hCleanU (by decide) (by decide)
    (fun t _ => hAltAud t) hBiasOpen (by decide) (by decide) hBudOk
    rCfgOk 6 5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    rCfgCliff 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    eCfgOk 5
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    aCfgOk CorrelatedAuditCapture.restoredCh2Edges 3
    (Or.inr ⟨CorrelatedAuditCapture.restoredCutCh2⟩)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨⟨hImp.1, hImp.2.1.2, hImp.2.2.1, hImp.2.2.2.1.1, hImp.2.2.2.2.2.2.2⟩,
         ⟨hCoex.1, hCoex.2.1.1, hCoex.2.2.1.1, hCoex.2.2.2.1.1, hCoex.2.2.2.2.1⟩⟩

end PartIII

end Dao.Alignment.Theory.SovereignFreeCoupledBridge
