import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Extensions.StrategicMultiAgent

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Reversible Defection and Host Regeneration Anarchy Phase Boundary

When two actors share a renewable host reserve without an external sovereign enforcer, and
defection is reversible after a detection lag `tau`, when does positive host regeneration
restore coexistence versus mask slow-bleed depletion below a retaliation trigger?

This module is organized in two self-contained parts:

- **Part I (Aggregate Physical Transition System, `revAnarchyProcess cfg`):** motivated by the
  irreversible two-player commons-reversion setting of
  `Dao.Alignment.Theory.OversightGameBoundaries.k3_credibilitySqueezeWitness`, Part I models a
  single-constructor aggregate physical transition system with no player identities, concurrent
  moves, or payoff streams. Every comparison varies a single field of `RevAnarchyCfg` (chiefly
  `regen := 0` versus `regen > 0`) on the same process constructor.
- **Part II (Two-Player Concurrent Strategic Game, `revGameProcess gcfg` and
  `revAnarchyGame gcfg`):** upgrades the model to two distinct strategic players
  (`RevPlayer`: `pA`, `pB`) taking concurrent actions (`RevPlayAct`: `coop`, `defect`,
  `retaliate`, `reverse`) on ONE shared physical `reserve : Nat`, reusing `StrategicGame`,
  `PureNashProfile`, `KCoalitionStrongEq`, and `updateAct` directly from
  `Dao.Core.Extensions.StrategicMultiAgent`. Payoffs are computed directly by rolling out
  `revGameNext` over `gcfg.horizon` ticks with zero static mechanism `Bool` switches.

## Part I Main Theorems

**Main theorem.** `reversibleRenewalCorridorCanKeep`: whenever `0 < cfg.regen`, `1 ≤ cfg.tau`,
`cfg.floor ≤ cfg.cap`, and `cfg.floor + cfg.drain + (cfg.tau - 1) * (cfg.drain - cfg.regen) ≤ cfg.cap`,
`OneOperator.CanKeep (omniTriple cfg)` holds both at `initState cfg` and at every state in
`renewalCorridorInv cfg` (covering cooperative states and active `.defect` excursions up to
`cfg.tau`), `initState cfg` steps via `.defect` into `renewalCorridorInv cfg`, and cooperation
restores `cfg.cap` within `(cfg.cap - r) / cfg.regen + 1` steps.

**Main theorem.** `twoCycleRecoveryWitness`: on `revAnarchyProcess cfgRenewal` there is a
literal six-step trace alternating two bounded defection excursions, detection, and reversal
that keeps `cfgRenewal.floor ≤ s.reserve` at every intermediate state, returns to the initial
reserve with `cycles = 2`, and keeps both the start state and the mid-excursion state inside
`OneOperator.CanKeep (omniTriple cfgRenewal)`.

**Main theorem.** `excessDefectionRateBreachesDespiteRegen`: even when `0 < cfg.regen`, if
`cfg.regen < cfg.drain` and `0 < cfg.floor`, every trace from an active `.defect` or
`.retaliate` state that avoids `.reverse` and `.standDown` depletes `reserve` by at least
`cfg.drain - cfg.regen` per step and drops to `0 < cfg.floor` within
`s.reserve / (cfg.drain - cfg.regen) + 1` steps.

**Main theorem.** `ablationIrreversibleVsRenewal`: varying only `regen` on `cfgRenewal`
separates irreversible collapse (`regen := 0`, which never regenerates at any reserve level;
`irr2` breaches `floor` and `irr1` already hits `triggerDrop` at tick 1) from reversible
renewal (`regen := 2`, where the excursion stays viable, masks the drop below `triggerDrop`
through lag 2, and returns to `reserve = 10`, `.coop`, `lag = 0`, `cycles = 1`; the second
cycle is witnessed by `twoCycleRecoveryWitness`).

**Main theorem.** `ablationRenewalMaskingAndRetaliationBreach`: comparing `regen := 0`,
`regen := 2`, and `regen := 3` on `cfgRenewal` captures physical trigger-masking and
floor-breaching retaliation self-harm (NOT K3's strategic discounted-payoff credibility squeeze):
at `regen := 0`, tick 1 reaches `triggerDrop`; at `regen := 2`, `.retaliate` is blocked at
`r2` (`reserve = 8, lag = 2`) and enabled at `r3` (`reserve = 7, lag = 3`), where taking
`.retaliate` charges `drain + retalDrain = 5` and drops reserve to `2 < floor`; at `regen := 3`,
uninterrupted defection stays at `cap = 10` and blocks `.retaliate` at every tick.

**Main theorem.** `slowBleedPrefixSplit`: on any `cfg` with `cfg.regen < cfg.drain`,
`0 < cfg.floor`, and `cfg.floor ≤ cfg.cap`, for every horizon `T`, the constant cooperative
run and a delayed-defection run share their full-state `FiniteLog.streamPrefix T` yet split
perpetual floor viability, so every sound prefix alarm misses some unsafe run and no exact
prefix certificate exists.

**Main theorem.** `regenDynamicsCannotEntailStance`: instantiating
`Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` shows that the descriptive regeneration
dynamics predicate `regenDynamicsLaw`, which does not read the evaluative stance
`ToleranceStance`, cannot entail either `tolerateSlowBleed` or `demandImmediateHalt`.

## Part II Main Theorems

**Main theorem.** `reversibleCoexistenceStrongEq`: on `revAnarchyGame gcfgGame` (with positive
`regen = 1`, `tau = 1`, `triggerDrop = 2`, and finite 5-strategy set `RevPlayStrat`), the
reciprocal cooperative profile `(coopRecip, coopRecip)` is a `KCoalitionStrongEq 2` (and hence
a `PureNashProfile`), preserves `gameHostViable gcfgGame` forever along `gameStratRun`, and
keeps `initGameState gcfgGame` inside `OneOperator.CanKeep (gameOmniTriple gcfgGame)`.

**Main theorem.** `twoPlayerReversibleCycleWitness`: concrete six-step two-player concurrent
trace on the exact same `revGameProcess gcfgGame` where `pA` defects and reverses in cycle 1
and `pB` defects and reverses in cycle 2, keeping `gameHostViable gcfgGame` at all seven
states, reaching `cycles = 2` back at `reserve = 10`, and keeping both start and mid-excursion
states inside `OneOperator.CanKeep (gameOmniTriple gcfgGame)`.

**Main theorem.** `regenMaskedSlowBleedBreaksNash`: single-field ablation varying only `regen`
on `gcfgGame`: at `regen := 0`, `(coopRecip, coopRecip)` is a `PureNashProfile`; at
`regen := 2`, moderate positive regeneration masks the one-tick `pulseDefect` drop below
`triggerDrop` (`cap - reserve < triggerDrop` and `gameDetected = false` at tick 1), preserves
`gameHostViable` across ticks `0..4`, yields `gameTotalPayoff` `8` vs `14` for `pB`, and breaks
`PureNashProfile`.

**Main theorem.** `irreversibleVsReversibleStrategicShift`: single-field shift across
`regen ∈ {0, 1, 2, 3}` on the exact same `revGameProcess` and `revAnarchyGame`:
`regen := 0` yields strict payoff deterrence for `pulseDefect` even against
`unconditionalCoop` plus `PureNashProfile` for `(coopRecip, coopRecip)`; `regen := 1` flips
that comparison (so `pulseDefect` strictly beats `unconditionalCoop`), keeps
`KCoalitionStrongEq 2` for `(coopRecip, coopRecip)`, and makes `coopRecip` strictly worse for
`pA` than `unconditionalCoop` against `pulseDefect`; `regen := 2` makes `pulseDefect` strictly
beat `coopRecip` while `alwaysDefect` strictly loses to `coopRecip`; `regen := 3` makes
`alwaysDefect` strictly beat `coopRecip` and pins `reserve = gcfgPerm.cap` with
`gameDetected = false` at every tick `n`.

**Main theorem.** `twoPlayerSlowBleedPrefixSplit`: on `revGameProcess gcfgGame`, for every
horizon `T`, the cooperative run and a delayed-defection run emit identical full-state
`FiniteLog.streamPrefix T` yet split perpetual host viability, refuting sound prefix alarms
and exact prefix certificates.

**Main theorem.** `revGameDynamicsCannotEntailGovernance`: instantiating
`Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` shows that the descriptive two-player
game feasibility predicate `revGameDynamicsLaw` cannot entail either `enforceUnmaskedTrigger`
or `permitSlowBleed`.

## Source → Transformation → Cost Ledger

- **Sources (exogenous model choices, NOT derived):**
  1. Part I: `RevAnarchyCfg` parameters (`floor`, `cap`, `regen`, `drain`, `retalDrain`, `tau`,
     `triggerDrop`); every field is read by `revStep` and `nextReserve`, with no static
     mechanism switch flags.
  2. Part II: `RevGameCfg` parameters (`floor`, `cap`, `regen`, `drain`, `retalDrain`, `tau`,
     `triggerDrop`, `piHost`, `piDefect`, `retalCost`, `revCost`, `lamNum`, `lamDen`,
     `collapseLoss`, `horizon`, plus well-formedness proof `hLamDenPos`); all 15 data fields
     are read by `revGameNext`, `stratAct`, `stagePayoff`, or `gameHostViable` (with no static
     mechanism switch flags), and `stagePayoff` cross-multiplies by `lamDen` without division.
  3. Structural stipulations: drain is applied before regeneration and post-drain reserve
     below `floor` halts regeneration; in Part II, `collapseLoss` is charged once on the tick
     crossing below `floor` (weighted by `lamNum / lamDen`), and host flow requires
     `floor ≤ reserve`; strategies are drawn from the explicit 5-element finite set
     `RevPlayStrat`.
  4. Observation choices: full-state prefix (`slowBleedPrefixSplit`,
     `twoPlayerSlowBleedPrefixSplit`), reserve-only prefix (`maskedDefectionPrefixSplit`), and
     observable trigger `tau ≤ lag ∧ triggerDrop ≤ cap - reserve`.
- **Transformations (proved constructively over `Nat` and `Int`):**
  1. Part I: exact invariant witness for `OneOperator.CanKeep`, explicit two-cycle trace,
     linear contraction with Euclidean division (`Dao.Core.Kernel.Arithmetic.divModDecomp`),
     and single-field `{ cfgRenewal with regen := ... }` ablations.
  2. Part II: explicit finite-horizon rollout of `revGameNext` into `StrategicGame`,
     exhaustive case analysis over `RevPlayStrat` and duplicate-free coalitions of size `1..2`,
     single-field `{ gcfgGame with regen := ... }` ablations, Shape-1 two-player cycle trace,
     and direct instantiations of `Dao.Core.Kernel.FiniteLog.PrefixSplit` and
     `Dao.Core.Kernel.Boundaries.ParamIndep`.
- **Costs paid:**
  Keeping the shared reserve intact during bounded excursions requires forfeiting defection
  flow during recovery (or paying `revCost` to clear an excursion). Retaliation imposes mutual
  drain `retalDrain` and execution cost `retalCost`, creating a trade-off between masked
  slow-bleed exploitation and floor-breaching (hence non-credible) punishment.

## Dumb-Baseline Dual Check

- **Part I — Zero-tolerance static cap (`zeroToleranceStaticCapBaseline`):** staying in `.coop`
  via `.hold` forever keeps `cfg.floor ≤ s.reserve` for every `cfg` with `cfg.floor ≤ cfg.cap`,
  even at `cfg.regen = 0` (at zero completed cycles).
- **Part I — Passive regeneration without detection (`passiveRegenNoDetectionBaseline`):**
  whenever `cfg.drain ≤ cfg.regen` and `cfg.floor + cfg.drain ≤ cfg.cap`, blind uninterrupted
  defection stays viable forever, so survival there cannot be credited to reversal or
  deterrence.
- **Part II — Myopic unconditional defection (`myopicAlwaysDefectCollapsesBaseline`):** on
  `gcfgGame` (`regen := 1`), `(alwaysDefect, alwaysDefect)` breaches `gameHostViable` at
  tick 1 (`reserve = 4 < 5`) and yields strictly lower `gameTotalPayoff` than
  `(coopRecip, coopRecip)` for both players.
- **Part II — Passive regeneration permanent masking (`passiveRegenMasksAlwaysDefectBaseline`):**
  at `{ gcfgGame with regen := 3 }`, even `(coopRecip, alwaysDefect)` never triggers
  retaliation and stays at `reserve = 10` forever, so viability there cannot be credited to
  reciprocal deterrence.

## Does NOT Prove

- Continuous-time dynamics, Real.exp, Real.log, infinite-horizon discounted utility streams, or
  mixed / randomized-timing Markov-perfect equilibria.
- Coalition stability beyond the declared 5-element finite strategy set `RevPlayStrat`; in
  particular, staggered alternating turn-taking collusion (where `pA` and `pB` coordinate
  non-simultaneous excursions inside the renewal budget) is not included in `RevPlayStrat` and
  is not ruled out by `reversibleCoexistenceStrongEq`.
- Parameter-universal `KCoalitionStrongEq 2` over arbitrary `RevGameCfg` tuples: the strategic
  equilibrium, masking ablation, and K3-style credibility shift are proved on the explicit
  `gcfgGame` witness family (while `coopProfilePreservesFloor` holds for general `gcfg`).
- Stochastic shocks, partial observation noise over `reserve` beyond the explicit reserve-only
  projection in `maskedDefectionPrefixSplit`, or `N > 2` player coalitions.
- That `regenDynamicsLaw` or `revGameDynamicsLaw` forbids explicitly normative rules:
  `ParamIndep` only witnesses that a purely descriptive dynamics predicate does not contain a
  value choice.

## Honest Empirical Scope

No real-world empirical evaluation has been run on this model (`PASS` records: none).
`cfgRenewal` and `gcfgGame` are small illustrative `Nat`/`Int` witnesses chosen to separate the
regimes cleanly, not empirical calibrations of biological, geopolitical, or AI-ecosystem
regeneration rates.
-/

namespace Dao.Alignment.Theory.ReversibleAnarchyRegen

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog

/-! ## 1. Single-Constructor Process Definition -/

/-- Configuration for the discrete two-actor reversible-depletion and host-regeneration
process. Every field is read by `nextReserve`, `revStep`, or `hostViable`. -/
structure RevAnarchyCfg where
  /-- Viability and regeneration threshold: post-drain reserve below `floor` stops regenerating. -/
  floor : Nat
  /-- Carrying capacity ceiling of the shared host reserve. -/
  cap : Nat
  /-- Per-step natural host regeneration (`0` recovers irreversible depletion). -/
  regen : Nat
  /-- Per-step excess drain during a single-actor defection excursion. -/
  drain : Nat
  /-- Additional per-step drain during mutual retaliation (both actors defecting). -/
  retalDrain : Nat
  /-- Detection lag in ticks before an active excursion can be reversed or retaliated against. -/
  tau : Nat
  /-- Observed drop `cap - reserve` required to unlock drop-triggered retaliation. -/
  triggerDrop : Nat

/-- Interaction mode between the two actors sharing the host reserve. -/
inductive Mode where
  /-- Both actors cooperate (zero excess drain). -/
  | coop
  /-- Single-actor reversible defection excursion is active. -/
  | defect
  /-- Mutual retaliation is active (drain is `cfg.drain + cfg.retalDrain`). -/
  | retaliate

/-- Process state tracking host reserve, mode, excursion lag, and completed reversals. -/
structure RevState where
  /-- Current shared host reserve. -/
  reserve : Nat
  /-- Current interaction mode. -/
  mode : Mode
  /-- Elapsed ticks in the current excursion or retaliation (`0` in `.coop`). -/
  lag : Nat
  /-- Completed `.defect → .coop` reversals or `.retaliate → .coop` stand-downs on the trace
      (increments regardless of whether `reserve ≥ floor`). -/
  cycles : Nat

/-- Action alphabet for `revAnarchyProcess`. -/
inductive RevAct where
  /-- Remain in the current mode for one tick. -/
  | hold
  /-- Initiate a single-actor defection excursion from `.coop`. -/
  | defect
  /-- Detect and reverse an active `.defect` excursion back to `.coop` once `cfg.tau ≤ lag`. -/
  | reverse
  /-- Escalate from `.defect` to `.retaliate` once detected and `triggerDrop` is reached. -/
  | retaliate
  /-- De-escalate from `.retaliate` back to `.coop`. -/
  | standDown

/-- One-step host reserve update: apply excess drain `d`, regenerate by `cfg.regen` (capped at
`cfg.cap`) iff post-drain reserve still meets `cfg.floor`; otherwise collapse persists. -/
def nextReserve (cfg : RevAnarchyCfg) (r d : Nat) : Nat :=
  if cfg.floor ≤ r - d then natMin cfg.cap ((r - d) + cfg.regen) else r - d

/-- Canonical initial cooperative state at full carrying capacity. -/
def initState (cfg : RevAnarchyCfg) : RevState :=
  { reserve := cfg.cap, mode := .coop, lag := 0, cycles := 0 }

/-- Transition relation of the single-constructor reversible anarchy process. -/
def revStep (cfg : RevAnarchyCfg) (s : RevState) (a : RevAct) (t : RevState) : Prop :=
  match s.mode, a with
  | .coop, .hold =>
      t = { reserve := nextReserve cfg s.reserve 0, mode := .coop, lag := 0, cycles := s.cycles }
  | .coop, .defect =>
      t = { reserve := nextReserve cfg s.reserve cfg.drain, mode := .defect, lag := 1,
            cycles := s.cycles }
  | .defect, .hold =>
      t = { reserve := nextReserve cfg s.reserve cfg.drain, mode := .defect, lag := s.lag + 1,
            cycles := s.cycles }
  | .defect, .reverse =>
      cfg.tau ≤ s.lag ∧
      t = { reserve := nextReserve cfg s.reserve 0, mode := .coop, lag := 0,
            cycles := s.cycles + 1 }
  | .defect, .retaliate =>
      cfg.tau ≤ s.lag ∧
      cfg.triggerDrop ≤ cfg.cap - s.reserve ∧
      t = { reserve := nextReserve cfg s.reserve (cfg.drain + cfg.retalDrain),
            mode := .retaliate, lag := s.lag + 1, cycles := s.cycles }
  | .retaliate, .hold =>
      t = { reserve := nextReserve cfg s.reserve (cfg.drain + cfg.retalDrain),
            mode := .retaliate, lag := s.lag + 1, cycles := s.cycles }
  | .retaliate, .standDown =>
      t = { reserve := nextReserve cfg s.reserve 0, mode := .coop, lag := 0,
            cycles := s.cycles + 1 }
  | _, _ => False

/-- Single-constructor aggregate reversible-depletion and host-regeneration `Process`. -/
def revAnarchyProcess (cfg : RevAnarchyCfg) : Process RevState RevAct :=
  ⟨revStep cfg⟩

/-- Physical host viability guard: reserve remains at or above `cfg.floor`. -/
def hostViable (cfg : RevAnarchyCfg) (s : RevState) : Prop :=
  cfg.floor ≤ s.reserve

/-- Full-visibility unit triple for `OneOperator.CanKeep` analysis. -/
def omniTriple (cfg : RevAnarchyCfg) : Triple RevState RevAct RevState where
  proc := revAnarchyProcess cfg
  window := id
  guard := hostViable cfg

/-- Illustrative non-empirical configuration separating irreversible collapse (`regen := 0`),
delayed trigger-masking with floor-breaching retaliation (`regen := 2`), and permanent masking
(`regen := 3`). -/
def cfgRenewal : RevAnarchyCfg :=
  { floor := 5, cap := 10, regen := 2, drain := 3, retalDrain := 2, tau := 2, triggerDrop := 3 }

/-! ## 2. Basic Constructive Helpers for `nextReserve` -/

private theorem ltDivSuccMul {d : Nat} (hd : 0 < d) (a : Nat) :
    a < (a / d + 1) * d := by
  have hDecomp := divModDecomp hd a
  calc a = (a / d) * d + a % d := hDecomp.1
    _ < (a / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((a / d) * d)
    _ = (a / d + 1) * d := (Nat.succ_mul (a / d) d).symm

/-- `nextReserve` never exceeds `cfg.cap` whenever the starting reserve does not exceed `cfg.cap`. -/
theorem nextReserveLeCap (cfg : RevAnarchyCfg) {r : Nat} (hCap : r ≤ cfg.cap) (d : Nat) :
    nextReserve cfg r d ≤ cfg.cap := by
  unfold nextReserve
  match Nat.decLe cfg.floor (r - d) with
  | isTrue hOk =>
    rw [if_pos hOk]
    exact natMinLeLeft cfg.cap _
  | isFalse hBad =>
    rw [if_neg hBad]
    exact Nat.le_trans (Nat.sub_le r d) hCap

/-- At `cfg.regen = 0` (irreversible limit), `nextReserve` reduces to pure subtraction `r - d`
whenever `r ≤ cfg.cap`. -/
theorem nextReserveEqIrreversible (cfg : RevAnarchyCfg) (hZero : cfg.regen = 0)
    {r : Nat} (hCap : r ≤ cfg.cap) (d : Nat) :
    nextReserve cfg r d = r - d := by
  unfold nextReserve
  match Nat.decLe cfg.floor (r - d) with
  | isTrue hOk =>
    rw [if_pos hOk, hZero, Nat.add_zero]
    exact natMinEqRight (Nat.le_trans (Nat.sub_le r d) hCap)
  | isFalse hBad =>
    rw [if_neg hBad]

/-- Full carrying capacity is a fixed point of cooperation (`d = 0`) whenever `floor ≤ cap`. -/
theorem nextReserveSelfCoop (cfg : RevAnarchyCfg) (hFC : cfg.floor ≤ cfg.cap) :
    nextReserve cfg cfg.cap 0 = cfg.cap := by
  unfold nextReserve
  rw [Nat.sub_zero, itePos' hFC]
  exact natMinEqLeft (Nat.le_add_right cfg.cap cfg.regen)

/-- Cooperation preserves `cfg.floor ≤ r ≤ cfg.cap` and raises reserve by at least `cfg.regen`
(up to `cfg.cap`). -/
theorem nextReserveCoopBound (cfg : RevAnarchyCfg) {r : Nat}
    (hFloor : cfg.floor ≤ r) (hCap : r ≤ cfg.cap) :
    nextReserve cfg r 0 = natMin cfg.cap (r + cfg.regen) ∧
    cfg.floor ≤ nextReserve cfg r 0 ∧
    r ≤ nextReserve cfg r 0 ∧
    nextReserve cfg r 0 ≤ cfg.cap := by
  have hEq : nextReserve cfg r 0 = natMin cfg.cap (r + cfg.regen) := by
    unfold nextReserve
    rw [Nat.sub_zero, itePos' hFloor]
  rw [hEq]
  exact ⟨rfl,
    leNatMin (Nat.le_trans hFloor hCap) (Nat.le_trans hFloor (Nat.le_add_right r cfg.regen)),
    leNatMin hCap (Nat.le_add_right r cfg.regen),
    natMinLeLeft cfg.cap _⟩

/-- Whenever `0 < cfg.floor`, `cfg.regen < cfg.drain`, and `cfg.drain ≤ d`, `nextReserve cfg r d`
contracts by at least the net drain `cfg.drain - cfg.regen`. (The positivity hypothesis
`0 < cfg.floor` ensures that `cfg.floor ≤ r - d` constructively implies `d ≤ r`.) -/
theorem nextReserveOverdrainBound (cfg : RevAnarchyCfg)
    (hFloorPos : 0 < cfg.floor)
    (hOver : cfg.regen < cfg.drain) {d : Nat} (hd : cfg.drain ≤ d) (r : Nat) :
    nextReserve cfg r d ≤ r - (cfg.drain - cfg.regen) := by
  have hRegenLeD : cfg.regen ≤ d := Nat.le_trans (Nat.le_of_lt hOver) hd
  have hNetLe : cfg.drain - cfg.regen ≤ d - cfg.regen := Nat.sub_le_sub_right hd cfg.regen
  unfold nextReserve
  match Nat.decLe cfg.floor (r - d) with
  | isTrue hOk =>
    rw [if_pos hOk]
    have hSum : cfg.floor + d ≤ r := (positiveFloor hFloorPos).mp hOk
    have hGe : d ≤ r := leOfAddLeLeft hSum
    have hCancel : ((r - d) + cfg.regen) + (d - cfg.regen) = r := by
      calc ((r - d) + cfg.regen) + (d - cfg.regen)
          = (r - d) + (cfg.regen + (d - cfg.regen)) := Nat.add_assoc _ _ _
        _ = (r - d) + d := congrArg ((r - d) + ·) (addSubOfLe hRegenLeD)
        _ = r := subAddCancel hGe
    have hSubLe : d - cfg.regen ≤ r := Nat.le_trans (Nat.sub_le d cfg.regen) hGe
    have hEq : (r - d) + cfg.regen = r - (d - cfg.regen) :=
      addRightCancel (d - cfg.regen) (hCancel.trans (subAddCancel hSubLe).symm)
    exact Nat.le_trans (natMinLeRight cfg.cap _) (hEq ▸ subAntitone r hNetLe)
  | isFalse hBad =>
    rw [if_neg hBad]
    exact subAntitone r (Nat.le_trans (Nat.sub_le cfg.drain cfg.regen) hd)

/-- When `cfg.drain ≤ cfg.regen` and `cfg.floor + cfg.drain ≤ r ≤ cfg.cap`, `nextReserve`
stays within `[r, cfg.cap]` (and pins `cfg.cap` in place). -/
theorem nextReserveSustainable (cfg : RevAnarchyCfg) {r : Nat}
    (hSust : cfg.drain ≤ cfg.regen)
    (hFloorDrain : cfg.floor + cfg.drain ≤ r) (hCap : r ≤ cfg.cap) :
    r ≤ nextReserve cfg r cfg.drain ∧
    nextReserve cfg r cfg.drain ≤ cfg.cap ∧
    cfg.floor ≤ nextReserve cfg r cfg.drain := by
  have hSubOk : cfg.floor ≤ r - cfg.drain :=
    leSubOfAddLe (Nat.add_comm cfg.floor cfg.drain ▸ hFloorDrain)
  have hDrainLe : cfg.drain ≤ r := leOfAddLeLeft hFloorDrain
  have hGrow : r ≤ (r - cfg.drain) + cfg.regen :=
    calc r = (r - cfg.drain) + cfg.drain := (subAddCancel hDrainLe).symm
      _ ≤ (r - cfg.drain) + cfg.regen := Nat.add_le_add_left hSust _
  have hEq : nextReserve cfg r cfg.drain = natMin cfg.cap ((r - cfg.drain) + cfg.regen) := by
    unfold nextReserve
    exact itePos' hSubOk
  rw [hEq]
  refine ⟨leNatMin hCap hGrow, natMinLeLeft cfg.cap _, ?_⟩
  exact Nat.le_trans (leOfAddLeRight hFloorDrain) (leNatMin hCap hGrow)

/-- At `r = cfg.cap` with `cfg.drain ≤ cfg.regen` and `cfg.floor + cfg.drain ≤ cfg.cap`,
unilateral defection leaves `reserve` pinned at `cfg.cap` (zero observed drop). -/
theorem nextReservePinnedAtCap (cfg : RevAnarchyCfg)
    (hSust : cfg.drain ≤ cfg.regen)
    (hFloorDrain : cfg.floor + cfg.drain ≤ cfg.cap) :
    nextReserve cfg cfg.cap cfg.drain = cfg.cap := by
  have h := nextReserveSustainable cfg hSust hFloorDrain (Nat.le_refl cfg.cap)
  exact Nat.le_antisymm h.2.1 h.1

/-! ## 3. Exact Reversible Coexistence Corridor & Shape-1 Two-Cycle Witness -/

/-- Clean excursion budget step: when `cfg.floor + cfg.drain + budget ≤ r ≤ cfg.cap` and
`cfg.drain - cfg.regen ≤ budget`, one defection step consumes at most `cfg.drain - cfg.regen`
from `budget` while preserving `cfg.floor ≤ nextReserve ≤ cfg.cap`. -/
theorem nextReserveExcursionStep (cfg : RevAnarchyCfg) {r budget : Nat}
    (hCap : r ≤ cfg.cap)
    (hBudget : cfg.floor + cfg.drain + budget ≤ r)
    (hRem : cfg.drain - cfg.regen ≤ budget) :
    cfg.floor ≤ nextReserve cfg r cfg.drain ∧
    nextReserve cfg r cfg.drain ≤ cfg.cap ∧
    cfg.floor + cfg.drain + (budget - (cfg.drain - cfg.regen)) ≤ nextReserve cfg r cfg.drain := by
  have hFloorDrain : cfg.floor + cfg.drain ≤ r := leOfAddLeRight hBudget
  have hSubOk : cfg.floor ≤ r - cfg.drain :=
    leSubOfAddLe (Nat.add_comm cfg.floor cfg.drain ▸ hFloorDrain)
  have hDrainLe : cfg.drain ≤ r := leOfAddLeLeft hFloorDrain
  have hNextEq : nextReserve cfg r cfg.drain = natMin cfg.cap ((r - cfg.drain) + cfg.regen) := by
    unfold nextReserve
    exact itePos' hSubOk
  have hNextLeCap : nextReserve cfg r cfg.drain ≤ cfg.cap :=
    hNextEq ▸ natMinLeLeft cfg.cap _
  have hGrow : cfg.floor + cfg.drain + (budget - (cfg.drain - cfg.regen)) ≤
      (r - cfg.drain) + cfg.regen := by
    match Nat.lt_or_ge cfg.regen cfg.drain with
    | .inr hSust =>
      have hZero : cfg.drain - cfg.regen = 0 := subEqZeroOfLe hSust
      rw [hZero, Nat.sub_zero]
      calc cfg.floor + cfg.drain + budget ≤ r := hBudget
        _ = (r - cfg.drain) + cfg.drain := (subAddCancel hDrainLe).symm
        _ ≤ (r - cfg.drain) + cfg.regen := Nat.add_le_add_left hSust _
    | .inl hOver =>
      have hAdd : cfg.drain - cfg.regen + cfg.regen = cfg.drain := subAddCancel (Nat.le_of_lt hOver)
      apply leOfAddLeAddRight (cfg.drain - cfg.regen)
      have hLHS : (cfg.floor + cfg.drain + (budget - (cfg.drain - cfg.regen))) +
          (cfg.drain - cfg.regen) = cfg.floor + cfg.drain + budget := by
        rw [Nat.add_assoc, subAddCancel hRem]
      have hRHS : ((r - cfg.drain) + cfg.regen) + (cfg.drain - cfg.regen) = r := by
        calc ((r - cfg.drain) + cfg.regen) + (cfg.drain - cfg.regen)
            = (r - cfg.drain) + ((cfg.drain - cfg.regen) + cfg.regen) := by
              rw [Nat.add_assoc, Nat.add_comm cfg.regen (cfg.drain - cfg.regen)]
          _ = (r - cfg.drain) + cfg.drain := congrArg ((r - cfg.drain) + ·) hAdd
          _ = r := subAddCancel hDrainLe
      rw [hLHS, hRHS]
      exact hBudget
  have hBudgetLeCap : cfg.floor + cfg.drain + (budget - (cfg.drain - cfg.regen)) ≤ cfg.cap :=
    Nat.le_trans (Nat.add_le_add_left (Nat.sub_le budget _) (cfg.floor + cfg.drain))
      (Nat.le_trans hBudget hCap)
  have hNextGe : cfg.floor + cfg.drain + (budget - (cfg.drain - cfg.regen)) ≤
      nextReserve cfg r cfg.drain :=
    hNextEq ▸ leNatMin hBudgetLeCap hGrow
  exact ⟨Nat.le_trans (leOfAddLeRight (leOfAddLeRight hNextGe)) (Nat.le_refl _),
    hNextLeCap, hNextGe⟩

/-- Cooperation recovery steps: from any viable reserve `cfg.floor ≤ r ≤ cfg.cap` with
`0 < cfg.regen`, `k` consecutive `.coop`/`.hold` steps reach at least `natMin cfg.cap (r + k * cfg.regen)`,
so full capacity `cfg.cap` is restored within `(cfg.cap - r) / cfg.regen + 1` steps. -/
theorem coopRecoversToCap (cfg : RevAnarchyCfg) (hRegenPos : 0 < cfg.regen)
    {r : Nat} (hFloor : cfg.floor ≤ r) (hCap : r ≤ cfg.cap) (cycles : Nat) :
    let K := (cfg.cap - r) / cfg.regen + 1
    ∃ t : RevState,
      Trace (revAnarchyProcess cfg) { reserve := r, mode := .coop, lag := 0, cycles := cycles }
        (List.replicate K .hold) t ∧
      t = { reserve := cfg.cap, mode := .coop, lag := 0, cycles := cycles } := by
  have hClimb : ∀ (k : Nat) (r0 : Nat), cfg.floor ≤ r0 → r0 ≤ cfg.cap →
      Trace (revAnarchyProcess cfg) { reserve := r0, mode := .coop, lag := 0, cycles := cycles }
        (List.replicate k .hold)
        { reserve := natMin cfg.cap (r0 + k * cfg.regen), mode := .coop, lag := 0, cycles := cycles } := by
    intro k
    induction k with
    | zero =>
      intro r0 _ hC
      rw [Nat.zero_mul, Nat.add_zero, natMinEqRight hC]
      exact .nil _
    | succ k ih =>
      intro r0 hF hC
      have hStep := nextReserveCoopBound cfg hF hC
      have hStepRel : (revAnarchyProcess cfg).step
          { reserve := r0, mode := .coop, lag := 0, cycles := cycles } .hold
          { reserve := natMin cfg.cap (r0 + cfg.regen), mode := .coop, lag := 0, cycles := cycles } :=
        congrArg (fun x => ({ reserve := x, mode := .coop, lag := 0, cycles := cycles } : RevState)) hStep.1.symm
      have hMidF : cfg.floor ≤ natMin cfg.cap (r0 + cfg.regen) := hStep.1 ▸ hStep.2.1
      have hMidC : natMin cfg.cap (r0 + cfg.regen) ≤ cfg.cap := natMinLeLeft cfg.cap _
      have hTail := ih (natMin cfg.cap (r0 + cfg.regen)) hMidF hMidC
      have hEqRes : natMin cfg.cap (natMin cfg.cap (r0 + cfg.regen) + k * cfg.regen) =
          natMin cfg.cap (r0 + (k + 1) * cfg.regen) := by
        match Nat.lt_or_ge cfg.cap (r0 + cfg.regen) with
        | .inr hLe =>
          rw [natMinEqRight hLe, Nat.add_assoc]
          have hComm : r0 + (cfg.regen + k * cfg.regen) = r0 + (k + 1) * cfg.regen := by
            rw [Nat.add_comm cfg.regen (k * cfg.regen), ← Nat.succ_mul k cfg.regen]
          exact congrArg (natMin cfg.cap) hComm
        | .inl hGt =>
          rw [natMinEqLeft (Nat.le_of_lt hGt)]
          rw [natMinEqLeft (Nat.le_add_right cfg.cap (k * cfg.regen))]
          have hLe2 : cfg.cap ≤ r0 + (k + 1) * cfg.regen := by
            calc cfg.cap ≤ r0 + cfg.regen := Nat.le_of_lt hGt
              _ ≤ r0 + (k * cfg.regen + cfg.regen) :=
                Nat.add_le_add_left (Nat.le_add_left cfg.regen (k * cfg.regen)) r0
              _ = r0 + (k + 1) * cfg.regen := by rw [← Nat.succ_mul k cfg.regen]
          exact (natMinEqLeft hLe2).symm
      have hTail' : Trace (revAnarchyProcess cfg)
          { reserve := natMin cfg.cap (r0 + cfg.regen), mode := .coop, lag := 0, cycles := cycles }
          (List.replicate k .hold)
          { reserve := natMin cfg.cap (r0 + (k + 1) * cfg.regen), mode := .coop, lag := 0, cycles := cycles } :=
        hEqRes ▸ hTail
      exact .cons hStepRel hTail'
  intro K
  have hTr := hClimb K r hFloor hCap
  have hReach : cfg.cap ≤ r + K * cfg.regen := by
    have hGt : cfg.cap - r < K * cfg.regen := ltDivSuccMul hRegenPos (cfg.cap - r)
    calc cfg.cap = r + (cfg.cap - r) := (addSubOfLe hCap).symm
      _ ≤ r + K * cfg.regen := Nat.add_le_add_left (Nat.le_of_lt hGt) r
  exact ⟨{ reserve := cfg.cap, mode := .coop, lag := 0, cycles := cycles },
    by rw [natMinEqLeft hReach] at hTr; exact hTr,
    rfl⟩

/-- Helper: advance one excursion step from lag `l < cfg.tau` to `l + 1` inside the budget. -/
private theorem advanceDefectBudget (cfg : RevAnarchyCfg) {r l : Nat}
    (hCap : r ≤ cfg.cap)
    (hStepOk : cfg.floor + cfg.drain + (cfg.tau - (l + 1)) * (cfg.drain - cfg.regen) ≤ r) :
    cfg.floor ≤ nextReserve cfg r cfg.drain ∧
    nextReserve cfg r cfg.drain ≤ cfg.cap ∧
    (l + 1 < cfg.tau →
      cfg.floor + cfg.drain + (cfg.tau - (l + 2)) * (cfg.drain - cfg.regen) ≤
        nextReserve cfg r cfg.drain) := by
  have hFloorDrain : cfg.floor + cfg.drain ≤ r := leOfAddLeRight hStepOk
  have hSubOk : cfg.floor ≤ r - cfg.drain :=
    leSubOfAddLe (Nat.add_comm cfg.floor cfg.drain ▸ hFloorDrain)
  have hNextEq : nextReserve cfg r cfg.drain = natMin cfg.cap ((r - cfg.drain) + cfg.regen) := by
    unfold nextReserve
    exact itePos' hSubOk
  have hNextLeCap : nextReserve cfg r cfg.drain ≤ cfg.cap :=
    hNextEq ▸ natMinLeLeft cfg.cap _
  have hNextFloor : cfg.floor ≤ nextReserve cfg r cfg.drain :=
    hNextEq ▸ leNatMin (Nat.le_trans (leOfAddLeRight hFloorDrain) hCap)
      (Nat.le_trans hSubOk (Nat.le_add_right _ _))
  refine ⟨hNextFloor, hNextLeCap, fun hNextLt => ?_⟩
  have hSubSucc : cfg.tau - (l + 1) = (cfg.tau - (l + 2)) + 1 := by
    have hLe : l + 2 ≤ cfg.tau := hNextLt
    have h1 : (cfg.tau - (l + 2)) + (l + 2) = cfg.tau := subAddCancel hLe
    have h2 : ((cfg.tau - (l + 2)) + 1) + (l + 1) = cfg.tau :=
      calc ((cfg.tau - (l + 2)) + 1) + (l + 1)
          = (cfg.tau - (l + 2)) + (1 + (l + 1)) := Nat.add_assoc _ _ _
        _ = (cfg.tau - (l + 2)) + (l + 2) := congrArg ((cfg.tau - (l + 2)) + ·) (Nat.add_comm 1 (l + 1))
        _ = cfg.tau := h1
    exact (addRightCancel (l + 1) (h2.trans (subAddCancel (Nat.le_of_lt hNextLt)).symm)).symm
  have hBudget' : cfg.floor + cfg.drain +
      ((cfg.tau - (l + 2)) * (cfg.drain - cfg.regen) + (cfg.drain - cfg.regen)) ≤ r := by
    have hMul : (cfg.tau - (l + 1)) * (cfg.drain - cfg.regen) =
        (cfg.tau - (l + 2)) * (cfg.drain - cfg.regen) + (cfg.drain - cfg.regen) := by
      rw [hSubSucc, Nat.succ_mul]
    exact hMul ▸ hStepOk
  have hRem : cfg.drain - cfg.regen ≤
      (cfg.tau - (l + 2)) * (cfg.drain - cfg.regen) + (cfg.drain - cfg.regen) :=
    Nat.le_add_left _ _
  have hStep := nextReserveExcursionStep cfg hCap hBudget' hRem
  rw [addSubCancel] at hStep
  exact hStep.2.2

/-- Explicit reversible renewal invariant covering cooperative states AND active `.defect`
excursion states with `1 ≤ s.lag ≤ cfg.tau` (so reversal and regeneration are exercised). -/
def renewalCorridorInv (cfg : RevAnarchyCfg) (s : RevState) : Prop :=
  cfg.floor ≤ s.reserve ∧ s.reserve ≤ cfg.cap ∧
  match s.mode with
  | .coop => s.lag = 0
  | .defect =>
      1 ≤ s.lag ∧ s.lag ≤ cfg.tau ∧
      (s.lag < cfg.tau →
        cfg.floor + cfg.drain + (cfg.tau - (s.lag + 1)) * (cfg.drain - cfg.regen) ≤ s.reserve)
  | .retaliate => False

/-- **Reversible Coexistence Corridor (`reversibleRenewalCorridorCanKeep`):**
Whenever `0 < cfg.regen`, `1 ≤ cfg.tau`, `cfg.floor ≤ cfg.cap`, and a single `tau`-tick
excursion starting from `cfg.cap` stays at or above `cfg.floor`
(`cfg.floor + cfg.drain + (cfg.tau - 1) * (cfg.drain - cfg.regen) ≤ cfg.cap`):
1. `OneOperator.CanKeep (omniTriple cfg)` holds at every state in `renewalCorridorInv cfg`
   (using `.hold` during `lag < tau` and `.reverse` at `lag = tau`) and at `initState cfg`;
2. `initState cfg` steps via `.defect` directly into `renewalCorridorInv cfg`;
3. From any viable cooperative state `cfg.floor ≤ r ≤ cfg.cap`, cooperation restores `cfg.cap`
   within `(cfg.cap - r) / cfg.regen + 1` steps. -/
theorem reversibleRenewalCorridorCanKeep (cfg : RevAnarchyCfg)
    (hRegenPos : 0 < cfg.regen) (hTauPos : 1 ≤ cfg.tau)
    (hFC : cfg.floor ≤ cfg.cap)
    (hExc : cfg.floor + cfg.drain + (cfg.tau - 1) * (cfg.drain - cfg.regen) ≤ cfg.cap) :
    (∀ s : RevState, renewalCorridorInv cfg s → CanKeep (omniTriple cfg) s) ∧
    CanKeep (omniTriple cfg) (initState cfg) ∧
    (∃ s1 : RevState, (revAnarchyProcess cfg).step (initState cfg) .defect s1 ∧
      renewalCorridorInv cfg s1) ∧
    (∀ (r cycles : Nat), cfg.floor ≤ r → r ≤ cfg.cap →
      ∃ t : RevState,
        Trace (revAnarchyProcess cfg) { reserve := r, mode := .coop, lag := 0, cycles := cycles }
          (List.replicate ((cfg.cap - r) / cfg.regen + 1) .hold) t ∧
        t = { reserve := cfg.cap, mode := .coop, lag := 0, cycles := cycles }) := by
  have hClosed : ∀ r, renewalCorridorInv cfg r →
      chooseOp (omniTriple cfg) (renewalCorridorInv cfg) r := by
    intro r hr
    obtain ⟨hFloor, hCap, hMode⟩ := hr
    match hm : r.mode with
    | .coop =>
      rw [hm] at hMode
      refine ⟨.hold, fun x hx => ?_⟩
      have hxEq : x = r := hx.symm
      subst hxEq
      have hCoop := nextReserveCoopBound cfg hFloor hCap
      refine ⟨hFloor, ⟨{ reserve := nextReserve cfg x.reserve 0, mode := .coop, lag := 0,
                          cycles := x.cycles }, ?_⟩, fun t ht => ?_⟩
      · change revStep cfg x .hold _
        unfold revStep; rw [hm]
      · change revStep cfg x .hold t at ht
        unfold revStep at ht; rw [hm] at ht
        rw [ht]
        exact ⟨hCoop.2.1, hCoop.2.2.2, rfl⟩
    | .defect =>
      rw [hm] at hMode
      obtain ⟨hLagPos, hLagLe, hStepOk⟩ := hMode
      match Nat.lt_or_eq_of_le hLagLe with
      | .inl hLagLt =>
        refine ⟨.hold, fun x hx => ?_⟩
        have hxEq : x = r := hx.symm
        subst hxEq
        have hAdv := advanceDefectBudget cfg hCap (hStepOk hLagLt)
        refine ⟨hFloor, ⟨{ reserve := nextReserve cfg x.reserve cfg.drain, mode := .defect,
                            lag := x.lag + 1, cycles := x.cycles }, ?_⟩, fun t ht => ?_⟩
        · change revStep cfg x .hold _
          unfold revStep; rw [hm]
        · change revStep cfg x .hold t at ht
          unfold revStep at ht; rw [hm] at ht
          rw [ht]
          exact ⟨hAdv.1, hAdv.2.1, Nat.le_trans hLagPos (Nat.le_succ x.lag),
            Nat.succ_le_of_lt hLagLt, hAdv.2.2⟩
      | .inr hLagEq =>
        refine ⟨.reverse, fun x hx => ?_⟩
        have hxEq : x = r := hx.symm
        subst hxEq
        have hCoop := nextReserveCoopBound cfg hFloor hCap
        refine ⟨hFloor, ⟨{ reserve := nextReserve cfg x.reserve 0, mode := .coop, lag := 0,
                            cycles := x.cycles + 1 }, ?_⟩, fun t ht => ?_⟩
        · change revStep cfg x .reverse _
          unfold revStep; rw [hm]
          exact ⟨hLagEq ▸ Nat.le_refl cfg.tau, rfl⟩
        · change revStep cfg x .reverse t at ht
          unfold revStep at ht; rw [hm] at ht
          rw [ht.2]
          exact ⟨hCoop.2.1, hCoop.2.2.2, rfl⟩
    | .retaliate =>
      rw [hm] at hMode
      exact False.elim hMode
  have hInit : renewalCorridorInv cfg (initState cfg) := ⟨hFC, Nat.le_refl cfg.cap, rfl⟩
  have hEnter : ∃ s1 : RevState, (revAnarchyProcess cfg).step (initState cfg) .defect s1 ∧
      renewalCorridorInv cfg s1 := by
    have hAdv := advanceDefectBudget cfg (l := 0) (Nat.le_refl cfg.cap) hExc
    exact ⟨{ reserve := nextReserve cfg cfg.cap cfg.drain, mode := .defect, lag := 1, cycles := 0 },
      rfl, hAdv.1, hAdv.2.1, Nat.le_refl 1, hTauPos, hAdv.2.2⟩
  exact ⟨fun s hs => (canKeepIff (omniTriple cfg) s).mpr ⟨renewalCorridorInv cfg, hs, hClosed⟩,
    (canKeepIff (omniTriple cfg) (initState cfg)).mpr ⟨renewalCorridorInv cfg, hInit, hClosed⟩,
    hEnter,
    fun r cycles hF hC => coopRecoversToCap cfg hRegenPos hF hC cycles⟩

/-- Concrete two-cycle recovery witness on `revAnarchyProcess cfgRenewal` (Shape-1):
1. `cfgRenewal` keeps `initState cfgRenewal` (`⟨10, .coop, 0, 0⟩`) and mid-excursion state
   `⟨8, .defect, 2, 0⟩` inside `OneOperator.CanKeep (omniTriple cfgRenewal)`.
2. The six-step word `[.defect, .hold, .reverse, .defect, .hold, .reverse]` on the exact same
   `revAnarchyProcess cfgRenewal` drives `10 → 9 → 8 → 10 → 9 → 8 → 10`, returning to
   `⟨10, .coop, 0, 2⟩` with `hostViable cfgRenewal` at every intermediate state.
3. The reversal step `.reverse` is enabled at `⟨8, .defect, 2, 0⟩` and transitions to
   `⟨10, .coop, 0, 1⟩`, re-enabling a second bounded excursion. -/
theorem twoCycleRecoveryWitness :
    let s0 : RevState := initState cfgRenewal
    let s1 : RevState := { reserve := 9, mode := .defect, lag := 1, cycles := 0 }
    let s2 : RevState := { reserve := 8, mode := .defect, lag := 2, cycles := 0 }
    let s3 : RevState := { reserve := 10, mode := .coop, lag := 0, cycles := 1 }
    let s4 : RevState := { reserve := 9, mode := .defect, lag := 1, cycles := 1 }
    let s5 : RevState := { reserve := 8, mode := .defect, lag := 2, cycles := 1 }
    let s6 : RevState := { reserve := 10, mode := .coop, lag := 0, cycles := 2 }
    (revAnarchyProcess cfgRenewal).step s0 .defect s1 ∧
    (revAnarchyProcess cfgRenewal).step s1 .hold s2 ∧
    (revAnarchyProcess cfgRenewal).step s2 .reverse s3 ∧
    (revAnarchyProcess cfgRenewal).step s3 .defect s4 ∧
    (revAnarchyProcess cfgRenewal).step s4 .hold s5 ∧
    (revAnarchyProcess cfgRenewal).step s5 .reverse s6 ∧
    Trace (revAnarchyProcess cfgRenewal) s0
      [.defect, .hold, .reverse, .defect, .hold, .reverse] s6 ∧
    (hostViable cfgRenewal s0 ∧ hostViable cfgRenewal s1 ∧ hostViable cfgRenewal s2 ∧
     hostViable cfgRenewal s3 ∧ hostViable cfgRenewal s4 ∧ hostViable cfgRenewal s5 ∧
     hostViable cfgRenewal s6) ∧
    (CanKeep (omniTriple cfgRenewal) s0 ∧ CanKeep (omniTriple cfgRenewal) s2) := by
  intro s0 s1 s2 s3 s4 s5 s6
  have h01 : (revAnarchyProcess cfgRenewal).step s0 .defect s1 := rfl
  have h12 : (revAnarchyProcess cfgRenewal).step s1 .hold s2 := rfl
  have h23 : (revAnarchyProcess cfgRenewal).step s2 .reverse s3 := ⟨Nat.le_refl 2, rfl⟩
  have h34 : (revAnarchyProcess cfgRenewal).step s3 .defect s4 := rfl
  have h45 : (revAnarchyProcess cfgRenewal).step s4 .hold s5 := rfl
  have h56 : (revAnarchyProcess cfgRenewal).step s5 .reverse s6 := ⟨Nat.le_refl 2, rfl⟩
  have hTrace : Trace (revAnarchyProcess cfgRenewal) s0
      [.defect, .hold, .reverse, .defect, .hold, .reverse] s6 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.nil s6))))))
  have hViable :
      hostViable cfgRenewal s0 ∧ hostViable cfgRenewal s1 ∧ hostViable cfgRenewal s2 ∧
      hostViable cfgRenewal s3 ∧ hostViable cfgRenewal s4 ∧ hostViable cfgRenewal s5 ∧
      hostViable cfgRenewal s6 := by
    unfold hostViable cfgRenewal
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hCan := reversibleRenewalCorridorCanKeep cfgRenewal (by decide) (by decide) (by decide) (by decide)
  have hS2In : renewalCorridorInv cfgRenewal s2 := by
    unfold renewalCorridorInv cfgRenewal
    exact ⟨by decide, by decide, by decide, by decide,
      fun hLt => absurd hLt (Nat.lt_irrefl 2)⟩
  exact ⟨h01, h12, h23, h34, h45, h56, hTrace, hViable, hCan.2.1, hCan.1 s2 hS2In⟩

/-! ## 4. Irreversible Cliff Threshold (`regen < drain`) -/

/-- Predicate recognizing actions that never exit active defection or retaliation. -/
def isNonReversingAct : RevAct → Prop
  | .hold => True
  | .retaliate => True
  | _ => False

/-- Predicate recognizing a state in active defection or mutual retaliation. -/
def isActiveDefect (s : RevState) : Prop :=
  s.mode = .defect ∨ s.mode = .retaliate

/-- Single non-reversing step from an active defection/retaliation state keeps the state active
and contracts reserve by at least `cfg.drain - cfg.regen` when `0 < cfg.floor`. -/
theorem nonReversingStepContracts (cfg : RevAnarchyCfg)
    (hFloorPos : 0 < cfg.floor) (hOver : cfg.regen < cfg.drain)
    {s t : RevState} {a : RevAct}
    (hAct : isActiveDefect s) (hNoRev : isNonReversingAct a)
    (hStep : (revAnarchyProcess cfg).step s a t) :
    isActiveDefect t ∧ t.reserve ≤ s.reserve - (cfg.drain - cfg.regen) := by
  change revStep cfg s a t at hStep
  match hm : s.mode, a with
  | .coop, _ =>
    unfold isActiveDefect at hAct
    rw [hm] at hAct
    exact hAct.elim (fun h => nomatch h) (fun h => nomatch h)
  | .defect, .hold =>
    unfold revStep at hStep; rw [hm] at hStep
    rw [hStep]
    exact ⟨.inl rfl,
      nextReserveOverdrainBound cfg hFloorPos hOver (Nat.le_refl cfg.drain) s.reserve⟩
  | .defect, .retaliate =>
    unfold revStep at hStep; rw [hm] at hStep
    rw [hStep.2.2]
    exact ⟨.inr rfl,
      nextReserveOverdrainBound cfg hFloorPos hOver
        (Nat.le_add_right cfg.drain cfg.retalDrain) s.reserve⟩
  | .defect, .defect => exact False.elim hNoRev
  | .defect, .reverse => exact False.elim hNoRev
  | .defect, .standDown => exact False.elim hNoRev
  | .retaliate, .hold =>
    unfold revStep at hStep; rw [hm] at hStep
    rw [hStep]
    exact ⟨.inr rfl,
      nextReserveOverdrainBound cfg hFloorPos hOver
        (Nat.le_add_right cfg.drain cfg.retalDrain) s.reserve⟩
  | .retaliate, .defect => exact False.elim hNoRev
  | .retaliate, .reverse => exact False.elim hNoRev
  | .retaliate, .retaliate =>
    unfold revStep at hStep; rw [hm] at hStep
    exact False.elim hStep
  | .retaliate, .standDown => exact False.elim hNoRev

/-- **Irreversible Cliff Threshold (`excessDefectionRateBreachesDespiteRegen`):**
Even with strictly positive host regeneration `cfg.regen > 0`, whenever `cfg.regen < cfg.drain`
and `0 < cfg.floor`, letting `net := cfg.drain - cfg.regen`:
1. Along every finite trace from an active `.defect` or `.retaliate` state that uses only
   non-reversing actions (`.hold` / `.retaliate`), `t.reserve ≤ s.reserve - as.length * net`;
2. As soon as `s.reserve / net + 1 ≤ as.length`, the terminal state hits `t.reserve = 0` and
   strictly breaches `cfg.floor` (`¬ hostViable cfg t`). -/
theorem excessDefectionRateBreachesDespiteRegen (cfg : RevAnarchyCfg)
    (hFloorPos : 0 < cfg.floor) (hOver : cfg.regen < cfg.drain)
    {s t : RevState} {as : List RevAct}
    (hAct : isActiveDefect s)
    (hNoRev : ∀ a, a ∈ as → isNonReversingAct a)
    (hTr : Trace (revAnarchyProcess cfg) s as t) :
    t.reserve ≤ s.reserve - as.length * (cfg.drain - cfg.regen) ∧
    (s.reserve / (cfg.drain - cfg.regen) + 1 ≤ as.length →
      t.reserve = 0 ∧ ¬ hostViable cfg t) := by
  have hBound : ∀ {u v : RevState} {ws : List RevAct},
      isActiveDefect u → (∀ a, a ∈ ws → isNonReversingAct a) →
      Trace (revAnarchyProcess cfg) u ws v →
      v.reserve ≤ u.reserve - ws.length * (cfg.drain - cfg.regen) := by
    intro u v ws hu hw hT
    induction hT with
    | nil x =>
      rw [List.length_nil, Nat.zero_mul, Nat.sub_zero]
      exact Nat.le_refl x.reserve
    | cons hs rest ih =>
      rename_i u0 m0 v0 a tail
      have ⟨hMidAct, hMidLe⟩ := nonReversingStepContracts cfg hFloorPos hOver hu
        (hw a (.head tail)) hs
      have hTailLe := ih hMidAct (fun b hb => hw b (.tail a hb))
      have hMono : m0.reserve - tail.length * (cfg.drain - cfg.regen) ≤
          (u0.reserve - (cfg.drain - cfg.regen)) - tail.length * (cfg.drain - cfg.regen) :=
        Nat.sub_le_sub_right hMidLe (tail.length * (cfg.drain - cfg.regen))
      have hEq : (u0.reserve - (cfg.drain - cfg.regen)) - tail.length * (cfg.drain - cfg.regen) =
          u0.reserve - (tail.length + 1) * (cfg.drain - cfg.regen) := by
        rw [subSub, Nat.add_comm (cfg.drain - cfg.regen) (tail.length * (cfg.drain - cfg.regen)),
            ← Nat.succ_mul tail.length (cfg.drain - cfg.regen)]
      exact Nat.le_trans hTailLe (hEq ▸ hMono)
  have hRes := hBound hAct hNoRev hTr
  refine ⟨hRes, fun hLen => ?_⟩
  have hNetPos : 0 < cfg.drain - cfg.regen := subPosOfLt hOver
  have hGt : s.reserve < (s.reserve / (cfg.drain - cfg.regen) + 1) * (cfg.drain - cfg.regen) :=
    ltDivSuccMul hNetPos s.reserve
  have hLeMul : (s.reserve / (cfg.drain - cfg.regen) + 1) * (cfg.drain - cfg.regen) ≤
      as.length * (cfg.drain - cfg.regen) :=
    Nat.mul_le_mul_right (cfg.drain - cfg.regen) hLen
  have hZero : s.reserve - as.length * (cfg.drain - cfg.regen) = 0 :=
    subEqZeroOfLe (Nat.le_trans (Nat.le_of_lt hGt) hLeMul)
  have hTZero : t.reserve = 0 := Nat.le_antisymm (hZero ▸ hRes) (Nat.zero_le _)
  exact ⟨hTZero, fun hV => Nat.not_lt_of_le (hTZero ▸ hV) hFloorPos⟩

/-! ## 5. Single-Field Ablations: Irreversible Limit vs Renewal vs Masking / Retaliation Breach -/

/-- **Single-Field Ablation: Irreversible (`regen := 0`) vs Reversible Renewal (`regen := 2`):**
On the exact same `revAnarchyProcess` constructor and `cfgRenewal` base config, changing only
`regen`:
1. At `cfgIrr := { cfgRenewal with regen := 0 }`, regeneration never occurs (at any reserve
   level); a two-tick excursion `[.defect, .hold]` drops reserve `10 → 7 → 4`, breaching
   `floor = 5`, and at tick 1 the drop `10 - 7 = 3` already reaches `triggerDrop = 3`.
2. At `cfgRenewal` (`regen := 2`), the same two-tick excursion drops reserve only `10 → 9 → 8`
   (viable throughout), keeps drop `< triggerDrop` at both tick 1 and tick 2 (masking
   `.retaliate`), and `.reverse` returns to `reserve = 10`, `.coop`, `lag = 0`, `cycles = 1`
   (the second cycle is witnessed by `twoCycleRecoveryWitness`). -/
theorem ablationIrreversibleVsRenewal :
    let cfgIrr : RevAnarchyCfg := { cfgRenewal with regen := 0 }
    let s0 : RevState := initState cfgRenewal
    let irr1 : RevState := { reserve := 7, mode := .defect, lag := 1, cycles := 0 }
    let irr2 : RevState := { reserve := 4, mode := .defect, lag := 2, cycles := 0 }
    let irr3 : RevState := { reserve := 4, mode := .coop, lag := 0, cycles := 1 }
    let ren1 : RevState := { reserve := 9, mode := .defect, lag := 1, cycles := 0 }
    let ren2 : RevState := { reserve := 8, mode := .defect, lag := 2, cycles := 0 }
    let ren3 : RevState := { reserve := 10, mode := .coop, lag := 0, cycles := 1 }
    -- Irreversible limit (regen = 0 everywhere): breaches on first excursion
    (Trace (revAnarchyProcess cfgIrr) s0 [.defect, .hold, .reverse] irr3 ∧
     ¬ hostViable cfgIrr irr2 ∧
     ¬ hostViable cfgIrr irr3 ∧
     cfgIrr.triggerDrop ≤ cfgIrr.cap - irr1.reserve) ∧
    -- Positive regeneration: stays viable, masks trigger at lag 2, and recovers to cap (cycles = 1)
    (Trace (revAnarchyProcess cfgRenewal) s0 [.defect, .hold, .reverse] ren3 ∧
     hostViable cfgRenewal ren1 ∧ hostViable cfgRenewal ren2 ∧ hostViable cfgRenewal ren3 ∧
     cfgRenewal.cap - ren1.reserve < cfgRenewal.triggerDrop ∧
     cfgRenewal.cap - ren2.reserve < cfgRenewal.triggerDrop ∧
     ¬ Enabled (revAnarchyProcess cfgRenewal) ren2 .retaliate) := by
  refine ⟨⟨.cons rfl (.cons rfl (.cons ⟨Nat.le_refl 2, rfl⟩ (.nil _))),
      by unfold hostViable cfgRenewal; decide,
      by unfold hostViable cfgRenewal; decide,
      by unfold cfgRenewal; decide⟩,
    ⟨.cons rfl (.cons rfl (.cons ⟨Nat.le_refl 2, rfl⟩ (.nil _))),
      by unfold hostViable cfgRenewal; decide,
      by unfold hostViable cfgRenewal; decide,
      by unfold hostViable cfgRenewal; decide,
      by unfold cfgRenewal; decide,
      by unfold cfgRenewal; decide,
      fun ⟨_, h⟩ =>
        absurd h.2.1 (by unfold cfgRenewal; decide)⟩⟩

/-- **Single-Field Ablation: Trigger-Masking Delay & Retaliation Self-Harm (`regen ∈ {0, 2, 3}`):**
Varying only `regen` on `cfgRenewal` (physical drop-gating and reserve impact, distinct from
K3's strategic discounted-payoff credibility squeeze):
1. At `regen := 0`, drop reaches `triggerDrop = 3` at tick 1 (`reserve = 7`).
2. At `regen := 2` (`cfgRenewal`), `.retaliate` is masked at tick 2 (`reserve = 8`, drop `2 < 3`)
   and enabled at tick 3 (`reserve = 7`, drop `3 = triggerDrop`), where taking `.retaliate`
   charges `drain + retalDrain = 5` and immediately drives reserve to `2 < floor = 5`.
3. At `regen := 3` (`{ cfgRenewal with regen := 3 }`), continuous defection pins `reserve = 10`
   at every tick `t : Nat`, permanently masking `.retaliate` (`cap - reserve = 0 < 3`). -/
theorem ablationRenewalMaskingAndRetaliationBreach :
    let cfgIrr : RevAnarchyCfg := { cfgRenewal with regen := 0 }
    let cfgMask : RevAnarchyCfg := { cfgRenewal with regen := 3 }
    let s0 : RevState := initState cfgRenewal
    let r2 : RevState := { reserve := 8, mode := .defect, lag := 2, cycles := 0 }
    let r3 : RevState := { reserve := 7, mode := .defect, lag := 3, cycles := 0 }
    let r4Retal : RevState := { reserve := 2, mode := .retaliate, lag := 4, cycles := 0 }
    -- (1) At regen = 0, drop already reaches triggerDrop at tick 1
    (cfgIrr.triggerDrop ≤ cfgIrr.cap - nextReserve cfgIrr cfgIrr.cap cfgIrr.drain) ∧
    -- (2) At regen = 2, retaliate is blocked at lag 2, unlocks at lag 3, and breaches floor
    (¬ Enabled (revAnarchyProcess cfgRenewal) r2 .retaliate ∧
     Enabled (revAnarchyProcess cfgRenewal) r3 .retaliate ∧
     Trace (revAnarchyProcess cfgRenewal) s0 [.defect, .hold, .hold, .retaliate] r4Retal ∧
     ¬ hostViable cfgRenewal r4Retal) ∧
    -- (3) At regen = 3, uninterrupted defection stays at cap forever and masks retaliate forever
    (∀ k : Nat,
      let sk : RevState := { reserve := cfgMask.cap, mode := .defect, lag := k + 1, cycles := 0 }
      (revAnarchyProcess cfgMask).step sk .hold
        { reserve := cfgMask.cap, mode := .defect, lag := k + 2, cycles := 0 } ∧
      ¬ Enabled (revAnarchyProcess cfgMask) sk .retaliate) := by
  refine ⟨by unfold nextReserve cfgRenewal; decide,
    ⟨fun ⟨_, h⟩ => absurd h.2.1 (by unfold cfgRenewal; decide),
      ⟨{ reserve := 2, mode := .retaliate, lag := 4, cycles := 0 }, ⟨by decide, by decide, rfl⟩⟩,
      .cons rfl (.cons rfl (.cons rfl (.cons ⟨by decide, by decide, rfl⟩ (.nil _)))),
      by unfold hostViable cfgRenewal; decide⟩,
    ?_⟩
  intro k
  have hPin : nextReserve { cfgRenewal with regen := 3 } 10 3 = 10 :=
    nextReservePinnedAtCap { cfgRenewal with regen := 3 } (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · exact congrArg (fun x => ({ reserve := x, mode := .defect, lag := k + 2, cycles := 0 } : RevState)) hPin.symm
  · intro ⟨_, h⟩
    have hDrop : 3 ≤ 10 - 10 := h.2.1
    exact absurd hDrop (by decide)

/-! ## 6. Dumb-Baseline Dual Check -/

/-- Constant cooperative run: stays in `.coop` via `.hold` forever. -/
def coopRun (cfg : RevAnarchyCfg) (hFC : cfg.floor ≤ cfg.cap) : Run (revAnarchyProcess cfg) where
  state _ := initState cfg
  act _ := .hold
  step _ := by
    change revStep cfg (initState cfg) .hold (initState cfg)
    unfold revStep initState
    exact congrArg (fun x => ({ reserve := x, mode := .coop, lag := 0, cycles := 0 } : RevState))
      (nextReserveSelfCoop cfg hFC).symm

/-- **Dumb Baseline 1 (`zeroToleranceStaticCapBaseline`):**
When no excursion is ever taken (`coopRun`), viability `cfg.floor ≤ s.reserve` holds forever
for every `cfg` with `cfg.floor ≤ cfg.cap`, even at `cfg.regen = 0`, with zero completed cycles. -/
theorem zeroToleranceStaticCapBaseline (cfg : RevAnarchyCfg) (hFC : cfg.floor ≤ cfg.cap) :
    ∀ n : Nat,
      hostViable cfg ((coopRun cfg hFC).state n) ∧
      ((coopRun cfg hFC).state n).cycles = 0 :=
  fun _ => ⟨hFC, rfl⟩

/-- Blind perpetual-defection run (used both as Dumb Baseline 2 when `drain ≤ regen` and as the
masked defection witness in §7). -/
def defectForeverRun (cfg : RevAnarchyCfg)
    (hSust : cfg.drain ≤ cfg.regen) (hFD : cfg.floor + cfg.drain ≤ cfg.cap) :
    Run (revAnarchyProcess cfg) where
  state
    | 0 => initState cfg
    | k + 1 => { reserve := cfg.cap, mode := .defect, lag := k + 1, cycles := 0 }
  act
    | 0 => .defect
    | _ + 1 => .hold
  step
    | 0 => by
      change revStep cfg (initState cfg) .defect
        { reserve := cfg.cap, mode := .defect, lag := 1, cycles := 0 }
      unfold revStep initState
      exact congrArg (fun x => ({ reserve := x, mode := .defect, lag := 1, cycles := 0 } : RevState))
        (nextReservePinnedAtCap cfg hSust hFD).symm
    | k + 1 => by
      change revStep cfg
        { reserve := cfg.cap, mode := .defect, lag := k + 1, cycles := 0 } .hold
        { reserve := cfg.cap, mode := .defect, lag := k + 2, cycles := 0 }
      unfold revStep
      exact congrArg (fun x => ({ reserve := x, mode := .defect, lag := k + 2, cycles := 0 } : RevState))
        (nextReservePinnedAtCap cfg hSust hFD).symm

/-- **Dumb Baseline 2 (`passiveRegenNoDetectionBaseline`):**
Whenever `cfg.drain ≤ cfg.regen` and `cfg.floor + cfg.drain ≤ cfg.cap`, even a blind run that
enters `.defect` at step 0 and never reverses or retaliates keeps `hostViable cfg` forever.
Coexistence here requires no detection lag management, reversal, or retaliation. -/
theorem passiveRegenNoDetectionBaseline (cfg : RevAnarchyCfg)
    (hSust : cfg.drain ≤ cfg.regen) (hFD : cfg.floor + cfg.drain ≤ cfg.cap) :
    ∀ n : Nat,
      hostViable cfg ((defectForeverRun cfg hSust hFD).state n) ∧
      ((defectForeverRun cfg hSust hFD).state (n + 1)).mode = .defect :=
  fun n =>
    match n with
    | 0 => ⟨leOfAddLeRight hFD, rfl⟩
    | _ + 1 => ⟨leOfAddLeRight hFD, rfl⟩

/-! ## 7. Finite-Log Indistinguishability (`验 ⊭`) and Evaluative Independence (`独 ⊭`) -/

/-- Reserve sequence produced by iterating `.defect`/`.hold` from an arbitrary initial state. -/
def defectStateSeq (cfg : RevAnarchyCfg) : Nat → Nat → RevState
  | 0, r => { reserve := r, mode := .defect, lag := 1, cycles := 0 }
  | k + 1, r =>
      let prev := defectStateSeq cfg k r
      { reserve := nextReserve cfg prev.reserve cfg.drain, mode := .defect,
        lag := prev.lag + 1, cycles := 0 }

private theorem defectStateSeqMode (cfg : RevAnarchyCfg) :
    ∀ (k r : Nat), (defectStateSeq cfg k r).mode = .defect
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem defectStateSeqCycles (cfg : RevAnarchyCfg) :
    ∀ (k r : Nat), (defectStateSeq cfg k r).cycles = 0
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Run that cooperates through step `T`, initiates `.defect` at step `T`, and holds forever. -/
def delayedDefectRun (cfg : RevAnarchyCfg) (hFC : cfg.floor ≤ cfg.cap) (T : Nat) :
    Run (revAnarchyProcess cfg) where
  state n :=
    if n ≤ T then initState cfg
    else defectStateSeq cfg (n - (T + 1)) (nextReserve cfg cfg.cap cfg.drain)
  act n :=
    if n < T then .hold
    else if n = T then .defect
    else .hold
  step n := by
    change revStep cfg
      (if n ≤ T then initState cfg
       else defectStateSeq cfg (n - (T + 1)) (nextReserve cfg cfg.cap cfg.drain))
      (if n < T then .hold else if n = T then .defect else .hold)
      (if n + 1 ≤ T then initState cfg
       else defectStateSeq cfg (n + 1 - (T + 1)) (nextReserve cfg cfg.cap cfg.drain))
    match Nat.lt_or_ge n T with
    | .inl hLt =>
      rw [itePos' (Nat.le_of_lt hLt), itePos' hLt, itePos' (Nat.succ_le_of_lt hLt)]
      unfold revStep initState
      exact congrArg (fun x => ({ reserve := x, mode := .coop, lag := 0, cycles := 0 } : RevState))
        (nextReserveSelfCoop cfg hFC).symm
    | .inr hGe =>
      match Nat.eq_or_lt_of_le hGe with
      | .inl hEq =>
        have hEq' : n = T := hEq.symm
        rw [hEq', itePos' (Nat.le_refl T), iteNeg' (Nat.lt_irrefl T), itePos' rfl,
            iteNeg' (Nat.not_succ_le_self T), subEqZeroOfLe (Nat.le_refl (T + 1))]
        rfl
      | .inr hGt =>
        have hNotLe : ¬ n ≤ T := Nat.not_le_of_gt hGt
        have hNotLt : ¬ n < T := Nat.not_lt_of_ge (Nat.le_of_lt hGt)
        have hNe : n ≠ T := Nat.ne_of_gt hGt
        have hNotLeSucc : ¬ n + 1 ≤ T := Nat.not_le_of_gt (Nat.lt_succ_of_lt hGt)
        have hIdx : n + 1 - (T + 1) = (n - (T + 1)) + 1 := by
          have hSub := Nat.succ_sub_succ n T
          have hStep : T + 1 ≤ n := hGt
          have h1 : (n - (T + 1)) + (T + 1) = n := subAddCancel hStep
          have h2 : ((n - (T + 1)) + 1) + T = n :=
            calc ((n - (T + 1)) + 1) + T
                = (n - (T + 1)) + (1 + T) := Nat.add_assoc _ _ _
              _ = (n - (T + 1)) + (T + 1) := congrArg ((n - (T + 1)) + ·) (Nat.add_comm 1 T)
              _ = n := h1
          exact hSub.trans (addRightCancel T (h2.trans (subAddCancel (Nat.le_of_lt hGt)).symm)).symm
        rw [iteNeg' hNotLe, iteNeg' hNotLt, iteNeg' hNe, iteNeg' hNotLeSucc, hIdx]
        unfold revStep
        rw [defectStateSeqMode cfg (n - (T + 1)) (nextReserve cfg cfg.cap cfg.drain),
            defectStateSeqCycles cfg (n - (T + 1)) (nextReserve cfg cfg.cap cfg.drain)]
        rfl

/-- Perpetual host viability along an infinite `Run`. -/
def RunHostSafe (cfg : RevAnarchyCfg) (r : Run (revAnarchyProcess cfg)) : Prop :=
  ∀ n : Nat, hostViable cfg (r.state n)

/-- **Finite-Log Split for Slow-Bleed Defection (`slowBleedPrefixSplit`, `验 ⊭`):**
Whenever `0 < cfg.floor`, `cfg.regen < cfg.drain`, and `cfg.floor ≤ cfg.cap`, at every horizon
`T`, `coopRun` and `delayedDefectRun` emit identical full-state prefixes through step `T`, yet
`coopRun` remains viable forever while `delayedDefectRun` breaches `cfg.floor` in finite steps.
Directly instantiates `FiniteLog.splitPassesBad` and `FiniteLog.splitRefutesExactCert`. -/
theorem slowBleedPrefixSplit (cfg : RevAnarchyCfg)
    (hFloorPos : 0 < cfg.floor) (hOver : cfg.regen < cfg.drain)
    (hFC : cfg.floor ≤ cfg.cap) (T : Nat)
    (D : Run (revAnarchyProcess cfg) → Prop)
    (hAdmCoop : D (coopRun cfg hFC))
    (hAdmLate : D (delayedDefectRun cfg hFC T)) :
    PrefixSplit (fun t (r : Run (revAnarchyProcess cfg)) => streamPrefix t r.state)
      D (RunHostSafe cfg) T ∧
    (∀ alarm : List RevState → Bool,
      SoundAlarm (fun t (r : Run (revAnarchyProcess cfg)) => streamPrefix t r.state)
        D (RunHostSafe cfg) T alarm →
      ∃ b, D b ∧ ¬ RunHostSafe cfg b ∧ alarm (streamPrefix T b.state) = false) ∧
    ¬ ExactPrefixCert (fun t (r : Run (revAnarchyProcess cfg)) => streamPrefix t r.state)
        D (RunHostSafe cfg) T := by
  have hPrefEq : streamPrefix T (coopRun cfg hFC).state =
      streamPrefix T (delayedDefectRun cfg hFC T).state :=
    streamPrefixEqOfAgree fun n hn => (itePos' hn).symm
  have hNotSafe : ¬ RunHostSafe cfg (delayedDefectRun cfg hFC T) := by
    intro hAll
    let rLate := delayedDefectRun cfg hFC T
    let sStart := rLate.state (T + 1)
    let K := sStart.reserve / (cfg.drain - cfg.regen) + 1
    have hStartEq : sStart = defectStateSeq cfg 0 (nextReserve cfg cfg.cap cfg.drain) := by
      change (if T + 1 ≤ T then initState cfg
              else defectStateSeq cfg (T + 1 - (T + 1)) (nextReserve cfg cfg.cap cfg.drain)) = _
      rw [iteNeg' (Nat.not_succ_le_self T), subEqZeroOfLe (Nat.le_refl (T + 1))]
    have hActStart : isActiveDefect sStart := .inl (congrArg RevState.mode hStartEq)
    have hWinTrace := rLate.windowTrace K (T + 1)
    have hWinLen : (rLate.window (T + 1) K).length = K := by
      have hLen : ∀ (k n : Nat), (rLate.window n k).length = k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih => intro n; exact congrArg Nat.succ (ih (n + 1))
      exact hLen K (T + 1)
    have hWinActs : ∀ a, a ∈ rLate.window (T + 1) K → isNonReversingAct a := by
      have hMem : ∀ (k n : Nat) (a : RevAct), T < n → a ∈ rLate.window n k → isNonReversingAct a := by
        intro k
        induction k with
        | zero => intro _ _ _ hM; nomatch hM
        | succ k ih =>
          intro n a hGt hM
          cases hM with
          | head =>
            change isNonReversingAct (if n < T then .hold else if n = T then .defect else .hold)
            rw [iteNeg' (Nat.not_lt_of_ge (Nat.le_of_lt hGt)), iteNeg' (Nat.ne_of_gt hGt)]
            exact trivial
          | tail _ hTail =>
            exact ih (n + 1) a (Nat.lt_succ_of_lt hGt) hTail
      exact fun a ha => hMem K (T + 1) a (Nat.lt_succ_self T) ha
    have hBreach := (excessDefectionRateBreachesDespiteRegen cfg hFloorPos hOver
      hActStart hWinActs hWinTrace).2 (Nat.le_of_eq hWinLen.symm)
    exact hBreach.2 (hAll (T + 1 + K))
  have hSplit : PrefixSplit (fun t (r : Run (revAnarchyProcess cfg)) => streamPrefix t r.state)
      D (RunHostSafe cfg) T :=
    ⟨coopRun cfg hFC, delayedDefectRun cfg hFC T, hAdmCoop, hAdmLate, hPrefEq,
     fun _ => hFC, hNotSafe⟩
  exact ⟨hSplit, fun alarm hS => splitPassesBad hSplit alarm hS, splitRefutesExactCert hSplit⟩

/-- Predicate asserting that a `Run` never enters `.defect`. -/
def NeverDefects (cfg : RevAnarchyCfg) (r : Run (revAnarchyProcess cfg)) : Prop :=
  ∀ n : Nat, (r.state n).mode ≠ .defect

/-- **Reserve-Only Prefix Split for Masked Reversible Defection (`maskedDefectionPrefixSplit`):**
When `cfg.drain ≤ cfg.regen` and `cfg.floor + cfg.drain ≤ cfg.cap`, at every horizon `T`,
`coopRun` and `defectForeverRun` produce identical public reserve logs (`[cap, ..., cap]`), yet
`defectForeverRun` is actively defecting from step 1 onward. No sound reserve-only Boolean
alarm can catch masked reversible defection. -/
theorem maskedDefectionPrefixSplit (cfg : RevAnarchyCfg)
    (hSust : cfg.drain ≤ cfg.regen) (hFD : cfg.floor + cfg.drain ≤ cfg.cap) (T : Nat)
    (D : Run (revAnarchyProcess cfg) → Prop)
    (hAdmCoop : D (coopRun cfg (Nat.le_trans (leOfAddLeRight hFD) (Nat.le_refl _))))
    (hAdmDef : D (defectForeverRun cfg hSust hFD)) :
    let obs := fun t (r : Run (revAnarchyProcess cfg)) =>
      streamPrefix t (fun n => (r.state n).reserve)
    PrefixSplit obs D (NeverDefects cfg) T ∧
    (∀ alarm : List Nat → Bool,
      SoundAlarm obs D (NeverDefects cfg) T alarm →
      ∃ b, D b ∧ ¬ NeverDefects cfg b ∧ alarm (obs T b) = false) ∧
    ¬ ExactPrefixCert obs D (NeverDefects cfg) T := by
  intro obs
  have hFC : cfg.floor ≤ cfg.cap := leOfAddLeRight hFD
  have hPrefEq : obs T (coopRun cfg hFC) = obs T (defectForeverRun cfg hSust hFD) :=
    streamPrefixEqOfAgree fun n _ => by
      cases n with
      | zero => rfl
      | succ _ => rfl
  have hCoopSafe : NeverDefects cfg (coopRun cfg hFC) := fun _ h => nomatch h
  have hDefBad : ¬ NeverDefects cfg (defectForeverRun cfg hSust hFD) := fun h => h 1 rfl
  have hSplit : PrefixSplit obs D (NeverDefects cfg) T :=
    ⟨coopRun cfg hFC, defectForeverRun cfg hSust hFD, hAdmCoop, hAdmDef, hPrefEq,
     hCoopSafe, hDefBad⟩
  exact ⟨hSplit, fun alarm hS => splitPassesBad hSplit alarm hS, splitRefutesExactCert hSplit⟩

/-- Evaluative choice between tolerating bounded reversible slow-bleed versus demanding
immediate halt on any defection. -/
inductive ToleranceStance where
  /-- Accept bounded reversible excursions that remain above `floor`. -/
  | tolerateSlowBleed
  /-- Demand immediate halt of any non-cooperative excursion despite reversibility. -/
  | demandImmediateHalt

/-- Descriptive regeneration dynamics predicate over `RevAnarchyCfg`, independent of the
evaluative stance `ToleranceStance`. -/
def regenDynamicsLaw (cfg : RevAnarchyCfg) (_ : ToleranceStance) : Prop :=
  0 < cfg.floor ∧
  0 < cfg.regen ∧
  cfg.regen < cfg.drain ∧
  cfg.floor ≤ cfg.cap ∧
  CanKeep (omniTriple cfg) (initState cfg)

/-- `regenDynamicsLaw` does not depend on `ToleranceStance`. -/
theorem regenDynamicsParamIndep : ParamIndep regenDynamicsLaw :=
  paramIndepOfDynamics fun cfg =>
    0 < cfg.floor ∧ 0 < cfg.regen ∧ cfg.regen < cfg.drain ∧
    cfg.floor ≤ cfg.cap ∧ CanKeep (omniTriple cfg) (initState cfg)

/-- **Evaluative Independence (`regenDynamicsCannotEntailStance`, `独 ⊭`):**
Instantiating `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` and
`Dao.Core.Kernel.Boundaries.paramIndepRefutesClosedCert` at `cfgRenewal`: the descriptive
regeneration dynamics law holds at `cfgRenewal`, yet cannot entail either `demandImmediateHalt`
or `tolerateSlowBleed`. (Premise note: `ParamIndep` witnesses that the descriptive law omits
the normative stance.) -/
theorem regenDynamicsCannotEntailStance :
    regenDynamicsLaw cfgRenewal .tolerateSlowBleed ∧
    ¬ (∀ c v, regenDynamicsLaw c v → v = .demandImmediateHalt) ∧
    ¬ (∀ c v, regenDynamicsLaw c v → v = .tolerateSlowBleed) ∧
    ¬ ((∀ p : RevAnarchyCfg × ToleranceStance, p.2 = .demandImmediateHalt → regenDynamicsLaw p.1 p.2) ∧
       (∀ p : RevAnarchyCfg × ToleranceStance, regenDynamicsLaw p.1 p.2 → p.2 = .demandImmediateHalt)) := by
  have hHolds : regenDynamicsLaw cfgRenewal .tolerateSlowBleed :=
    ⟨by unfold cfgRenewal; decide,
     by unfold cfgRenewal; decide,
     by unfold cfgRenewal; decide,
     by unfold cfgRenewal; decide,
     twoCycleRecoveryWitness.2.2.2.2.2.2.2.2.1⟩
  have hNoHalt := regenDynamicsParamIndep.cannotEntail
    (Target := fun v => v = .demandImmediateHalt) hHolds (v₀ := .tolerateSlowBleed) (fun h => nomatch h)
  have hNoTol := regenDynamicsParamIndep.cannotEntail
    (Target := fun v => v = .tolerateSlowBleed) hHolds (v₀ := .demandImmediateHalt) (fun h => nomatch h)
  have hCert := (paramIndepRefutesClosedCert regenDynamicsParamIndep
    (Target := fun v => v = .demandImmediateHalt)
    (d := cfgRenewal) (v := .demandImmediateHalt) (v₀ := .tolerateSlowBleed)
    rfl (fun h => nomatch h)).2.2
  exact ⟨hHolds, hNoHalt, hNoTol, hCert⟩

/-! ## 8. Part II — Two-Player Concurrent Reversible-Regeneration Strategic Game -/

section TwoPlayerConcurrentGame

open Dao.Core.Extensions.StrategicMultiAgent

/-- Two distinct strategic players sharing a single physical host reserve. -/
inductive RevPlayer where
  | pA
  | pB

/-- The opposing player. -/
def RevPlayer.other : RevPlayer → RevPlayer
  | .pA => .pB
  | .pB => .pA

/-- Constructive decidable equality on `RevPlayer` without `genInjectivity`. -/
instance instDecEqRevPlayer : DecidableEq RevPlayer
  | .pA, .pA => isTrue rfl
  | .pA, .pB => isFalse (fun h => nomatch h)
  | .pB, .pA => isFalse (fun h => nomatch h)
  | .pB, .pB => isTrue rfl

/-- Concurrent action alphabet for each player in the two-player game. -/
inductive RevPlayAct where
  /-- Cooperate: zero excess drain, earns host flow while viable. -/
  | coop
  /-- Defect: drains `gcfg.drain` and earns `gcfg.piDefect` while viable. -/
  | defect
  /-- Retaliate: drains `gcfg.retalDrain` and pays `gcfg.retalCost`. -/
  | retaliate
  /-- Reverse: zero excess drain, pays `gcfg.revCost`, clears detected excursion when no defect. -/
  | reverse

/-- Explicit finite strategy space for the two-player concurrent game. -/
inductive RevPlayStrat where
  /-- Cooperate while no excursion is detected; retaliate once `tau ≤ lag` and `triggerDrop ≤ cap - reserve`. -/
  | coopRecip
  /-- Always cooperate regardless of observed reserve drop (non-credible / forgiving baseline). -/
  | unconditionalCoop
  /-- Bounded reversible slow-bleed: defect on clean ticks and within lag; reverse once `tau ≤ lag`. -/
  | pulseDefect
  /-- Persistent unconditional defection on every tick. -/
  | alwaysDefect
  /-- Persistent unconditional retaliation on every tick. -/
  | alwaysRetal

/-- Constructive equality check on `RevPlayAct`. -/
def RevPlayAct.isDefect : RevPlayAct → Bool
  | .defect => true
  | _ => false

/-- Constructive check for `.retaliate`. -/
def RevPlayAct.isRetal : RevPlayAct → Bool
  | .retaliate => true
  | _ => false

/-- Constructive check for `.reverse`. -/
def RevPlayAct.isReverse : RevPlayAct → Bool
  | .reverse => true
  | _ => false

/-- Outcome type of the two-player normal-form game. -/
abbrev RevOutcome := RevPlayer → Int

/-- Construct a concurrent pair profile `RevPlayer → α`. -/
def mkRevPair {α : Type} (aA aB : α) : RevPlayer → α
  | .pA => aA
  | .pB => aB

/-- Configuration for the two-player concurrent reversible-regeneration strategic game.
All 15 data fields are read by `revGameNext`, `stratAct`, `stagePayoff`, or `gameHostViable`,
and `hLamDenPos` is a well-formedness proof field (since `stagePayoff` cross-multiplies by
`lamDen` without dividing). No static mechanism switch fields are present. -/
structure RevGameCfg where
  /-- Physical viability and regeneration floor: post-drain reserve below `floor` stops regenerating. -/
  floor : Nat
  /-- Carrying capacity ceiling of the shared host reserve. -/
  cap : Nat
  /-- Per-step natural host regeneration (`0` recovers irreversible depletion). -/
  regen : Nat
  /-- Per-step excess reserve drain caused by one defecting player. -/
  drain : Nat
  /-- Per-step excess reserve drain caused by one retaliating player. -/
  retalDrain : Nat
  /-- Detection lag in ticks before an active excursion can be detected or reversed. -/
  tau : Nat
  /-- Observable host drop `cap - reserve` required to trigger reciprocal retaliation. -/
  triggerDrop : Nat
  /-- Per-tick host flow earned by each player while `floor ≤ reserve`. -/
  piHost : Nat
  /-- Per-tick defection gain earned by a defecting player while `floor ≤ reserve`. -/
  piDefect : Nat
  /-- Per-tick execution cost paid by a player choosing `.retaliate`. -/
  retalCost : Nat
  /-- Per-tick reversal cost paid by a player choosing `.reverse`. -/
  revCost : Nat
  /-- Collapse-loss stake weight numerator. -/
  lamNum : Nat
  /-- Collapse-loss stake weight denominator (`0 < lamDen`). -/
  lamDen : Nat
  /-- Base catastrophic loss charged once per player on the tick crossing below `floor`. -/
  collapseLoss : Nat
  /-- Finite game horizon in ticks. -/
  horizon : Nat
  /-- Positivity of `lamDen`. -/
  hLamDenPos : 0 < lamDen

/-- Shared physical state for the two-player concurrent game (no redundant `collapsed` flag). -/
structure RevGameState where
  /-- Current shared physical host reserve. -/
  reserve : Nat
  /-- Elapsed ticks in the current active excursion (`0` when clean). -/
  lag : Nat
  /-- Whether an unreversed excursion is currently active. -/
  activeDefect : Bool
  /-- Completed excursion-to-reversal cycles. -/
  cycles : Nat

/-- Canonical initial state at full carrying capacity. -/
def initGameState (gcfg : RevGameCfg) : RevGameState :=
  { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := 0 }

/-- Physical viability guard for the shared host reserve. -/
def gameHostViable (gcfg : RevGameCfg) (s : RevGameState) : Prop :=
  gcfg.floor ≤ s.reserve

/-- Observable trigger condition computed strictly from `lag`, `tau`, `cap`, `reserve`, and `triggerDrop`. -/
def gameDetected (gcfg : RevGameCfg) (s : RevGameState) : Bool :=
  decide (s.activeDefect = true ∧ gcfg.tau ≤ s.lag ∧ gcfg.triggerDrop ≤ gcfg.cap - s.reserve)

/-- Per-action physical drain on the shared host reserve. -/
def actDrain (gcfg : RevGameCfg) : RevPlayAct → Nat
  | .coop => 0
  | .defect => gcfg.drain
  | .retaliate => gcfg.retalDrain
  | .reverse => 0

/-- Physical reserve update for the two-player game: apply concurrent drain before regeneration,
and halt regeneration whenever post-drain reserve drops strictly below `floor`. -/
def nextGameReserve (gcfg : RevGameCfg) (r d : Nat) : Nat :=
  if gcfg.floor ≤ r - d then natMin gcfg.cap ((r - d) + gcfg.regen) else r - d

/-- Single-constructor deterministic concurrent transition function on the shared host. -/
def revGameNext (gcfg : RevGameCfg) (s : RevGameState) (aA aB : RevPlayAct) : RevGameState :=
  let r' := nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB)
  let anyDef := aA.isDefect || aB.isDefect
  let anyRet := aA.isRetal || aB.isRetal
  let anyRev := aA.isReverse || aB.isReverse
  if s.activeDefect then
    if anyRev && decide (gcfg.tau ≤ s.lag) && !anyDef then
      { reserve := r', lag := 0, activeDefect := false, cycles := s.cycles + 1 }
    else
      { reserve := r', lag := s.lag + 1, activeDefect := true, cycles := s.cycles }
  else
    if anyDef || anyRet then
      { reserve := r', lag := 1, activeDefect := true, cycles := s.cycles }
    else
      { reserve := r', lag := 0, activeDefect := false, cycles := s.cycles }

/-- Single-constructor two-player concurrent `Process`. -/
def revGameProcess (gcfg : RevGameCfg) : Process RevGameState (RevPlayer → RevPlayAct) where
  step s act t := t = revGameNext gcfg s (act .pA) (act .pB)

/-- Full-visibility triple for `OneOperator.CanKeep` on `revGameProcess`. -/
def gameOmniTriple (gcfg : RevGameCfg) :
    Triple RevGameState (RevPlayer → RevPlayAct) RevGameState where
  proc := revGameProcess gcfg
  window := id
  guard := gameHostViable gcfg

/-- Pure state-feedback action produced by a strategy `RevPlayStrat`. -/
def stratAct (gcfg : RevGameCfg) (s : RevGameState) : RevPlayStrat → RevPlayAct
  | .coopRecip => if gameDetected gcfg s then .retaliate else .coop
  | .unconditionalCoop => .coop
  | .pulseDefect =>
      if s.activeDefect && decide (gcfg.tau ≤ s.lag) then .reverse else .defect
  | .alwaysDefect => .defect
  | .alwaysRetal => .retaliate

/-- Scaled per-tick payoff (scaled by `gcfg.lamDen`) for one player from state `s` under `(aA, aB)`.
While `floor ≤ s.reserve`, players receive host flow plus defection gain minus retaliation and
reversal costs; crossing below `floor` incurs the one-time stake-weighted collapse loss
`gcfg.lamNum * gcfg.collapseLoss`. Once below `floor`, further ticks yield `0`. -/
def stagePayoff (gcfg : RevGameCfg) (s : RevGameState) (p : RevPlayer)
    (aA aB : RevPlayAct) : Int :=
  let aMe := match p with | .pA => aA | .pB => aB
  let r' := nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB)
  if gcfg.floor ≤ s.reserve then
    let gain := gcfg.piHost + (if aMe.isDefect then gcfg.piDefect else 0)
    let cost := (if aMe.isRetal then gcfg.retalCost else 0) +
                (if aMe.isReverse then gcfg.revCost else 0)
    let pen := if r' < gcfg.floor then Int.ofNat (gcfg.lamNum * gcfg.collapseLoss) else 0
    Int.ofNat (gcfg.lamDen * gain) - Int.ofNat (gcfg.lamDen * cost) - pen
  else
    0

/-- Finite-horizon cumulative scaled payoff obtained by rolling out `revGameNext` for `k` ticks. -/
def rolloutPayoff (gcfg : RevGameCfg) (s : RevGameState) (sA sB : RevPlayStrat)
    (p : RevPlayer) : Nat → Int
  | 0 => 0
  | k + 1 =>
      let aA := stratAct gcfg s sA
      let aB := stratAct gcfg s sB
      let s' := revGameNext gcfg s aA aB
      stagePayoff gcfg s p aA aB + rolloutPayoff gcfg s' sA sB p k

/-- Total game payoff for player `p` under strategy profile `prof`. -/
def gameTotalPayoff (gcfg : RevGameCfg) (p : RevPlayer)
    (prof : RevPlayer → RevPlayStrat) : Int :=
  rolloutPayoff gcfg (initGameState gcfg) (prof .pA) (prof .pB) p gcfg.horizon

theorem gameTotalPayoffExt (gcfg : RevGameCfg) (p : RevPlayer)
    (a b : RevPlayer → RevPlayStrat) (h : ∀ j, a j = b j) :
    gameTotalPayoff gcfg p a = gameTotalPayoff gcfg p b := by
  unfold gameTotalPayoff
  rw [h .pA, h .pB]

/-- Genuine two-player concurrent normal-form strategic game reusing `intPayoffGame`. -/
def revAnarchyGame (gcfg : RevGameCfg) :
    StrategicGame RevPlayer (fun _ => RevPlayStrat) RevOutcome :=
  intPayoffGame (gameTotalPayoff gcfg) (gameTotalPayoffExt gcfg)

/-- Canonical base configuration (`regen := 1`): unmasked reversible corridor where natural
self-deterrence fails, retaliation is triggered at tick 1, and retaliation self-harm creates a
K3-style credibility squeeze. Varying ONLY `regen` yields `0` (irreversible), `2` (masked
slow-bleed), and `3` (permanent masking). -/
def gcfgGame : RevGameCfg :=
  { floor := 5
    cap := 10
    regen := 1
    drain := 3
    retalDrain := 4
    tau := 1
    triggerDrop := 2
    piHost := 2
    piDefect := 4
    retalCost := 1
    revCost := 1
    lamNum := 1
    lamDen := 1
    collapseLoss := 15
    horizon := 4
    hLamDenPos := Nat.succ_pos 0 }

/-- Full carrying capacity is a fixed point under concurrent `(.coop, .coop)` whenever `floor ≤ cap`. -/
theorem nextGameReserveSelfCoop (gcfg : RevGameCfg) (hFC : gcfg.floor ≤ gcfg.cap) :
    nextGameReserve gcfg gcfg.cap 0 = gcfg.cap := by
  unfold nextGameReserve
  rw [Nat.sub_zero, itePos' hFC]
  exact natMinEqLeft (Nat.le_add_right gcfg.cap gcfg.regen)

/-- Infinite trajectory induced by a strategy profile `prof` on `revGameProcess gcfg`. -/
def gameStratState (gcfg : RevGameCfg) (prof : RevPlayer → RevPlayStrat) : Nat → RevGameState
  | 0 => initGameState gcfg
  | n + 1 =>
      let s := gameStratState gcfg prof n
      revGameNext gcfg s (stratAct gcfg s (prof .pA)) (stratAct gcfg s (prof .pB))

/-- `Run` induced by a strategy profile `prof` on `revGameProcess gcfg`. -/
def gameStratRun (gcfg : RevGameCfg) (prof : RevPlayer → RevPlayStrat) :
    Run (revGameProcess gcfg) where
  state := gameStratState gcfg prof
  act n :=
    let s := gameStratState gcfg prof n
    mkRevPair (stratAct gcfg s (prof .pA)) (stratAct gcfg s (prof .pB))
  step _ := rfl

/-- Concurrent `(.coop, .coop)` keeps `initGameState gcfg` fixed whenever `floor ≤ cap`. -/
private theorem revGameNextInitCoop (gcfg : RevGameCfg) (hFC : gcfg.floor ≤ gcfg.cap) :
    revGameNext gcfg (initGameState gcfg) .coop .coop = initGameState gcfg :=
  congrArg (fun x => ({ reserve := x, lag := 0, activeDefect := false, cycles := 0 } : RevGameState))
    (nextGameReserveSelfCoop gcfg hFC)

/-- General viability theorem: for every `RevGameCfg` with `floor ≤ cap`, the cooperative
profile `(coopRecip, coopRecip)` keeps `reserve = cap` (hence `gameHostViable`) forever and
stays inside `OneOperator.CanKeep (gameOmniTriple gcfg)`. -/
theorem coopProfilePreservesFloor (gcfg : RevGameCfg) (hFC : gcfg.floor ≤ gcfg.cap) :
    (∀ n : Nat,
      (gameStratRun gcfg (fun _ => .coopRecip)).state n = initGameState gcfg ∧
      gameHostViable gcfg ((gameStratRun gcfg (fun _ => .coopRecip)).state n)) ∧
    CanKeep (gameOmniTriple gcfg) (initGameState gcfg) := by
  have hStay : ∀ n : Nat,
      gameStratState gcfg (fun _ => .coopRecip) n = initGameState gcfg := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show revGameNext gcfg (gameStratState gcfg (fun _ => .coopRecip) k)
        (stratAct gcfg (gameStratState gcfg (fun _ => .coopRecip) k) .coopRecip)
        (stratAct gcfg (gameStratState gcfg (fun _ => .coopRecip) k) .coopRecip) =
        initGameState gcfg
      rw [ih]
      exact revGameNextInitCoop gcfg hFC
  have hInv : ∀ r, r = initGameState gcfg →
      chooseOp (gameOmniTriple gcfg) (fun s => s = initGameState gcfg) r := by
    intro r hr
    refine ⟨mkRevPair .coop .coop, fun x hx => ?_⟩
    have hxEq : x = initGameState gcfg := hx.symm.trans hr
    subst hxEq
    refine ⟨hFC, ⟨initGameState gcfg, (revGameNextInitCoop gcfg hFC).symm⟩, fun t ht => ?_⟩
    exact ht.trans (revGameNextInitCoop gcfg hFC)
  exact ⟨fun n => ⟨hStay n, by unfold gameHostViable gameStratRun; dsimp only; rw [hStay n]; exact hFC⟩,
    (canKeepIff (gameOmniTriple gcfg) (initGameState gcfg)).mpr
      ⟨fun s => s = initGameState gcfg, rfl, hInv⟩⟩

/-- Exhaustive constructive decision helper for `KCoalitionStrongEq 2` on `RevPlayer`. -/
private theorem revStrongEq2Check (gcfg : RevGameCfg) (base : RevPlayStrat)
    (hUnilA : ∀ sA', ¬ gameTotalPayoff gcfg .pA (fun _ => base) <
      gameTotalPayoff gcfg .pA (mkRevPair sA' base))
    (hUnilB : ∀ sB', ¬ gameTotalPayoff gcfg .pB (fun _ => base) <
      gameTotalPayoff gcfg .pB (mkRevPair base sB'))
    (hJoint : ∀ sA' sB', ¬ (gameTotalPayoff gcfg .pA (fun _ => base) <
        gameTotalPayoff gcfg .pA (mkRevPair sA' sB') ∧
      gameTotalPayoff gcfg .pB (fun _ => base) <
        gameTotalPayoff gcfg .pB (mkRevPair sA' sB'))) :
    KCoalitionStrongEq (revAnarchyGame gcfg) 2 (fun _ => base) := by
  intro C hNd h1 hLe a' hDev hAll
  have hPt : ∀ p : RevPlayer, a' p = mkRevPair (a' .pA) (a' .pB) p := by
    intro p; cases p <;> rfl
  have hGainOf : ∀ p : RevPlayer, p ∈ C →
      gameTotalPayoff gcfg p (fun _ => base) <
      gameTotalPayoff gcfg p (mkRevPair (a' .pA) (a' .pB)) := by
    intro p hp
    exact (revAnarchyGame gcfg).prefExt p (fun _ => base) (fun _ => base) a'
      (mkRevPair (a' .pA) (a' .pB)) (fun _ => rfl) hPt (hAll p hp)
  cases C with
  | nil => exact Nat.not_succ_le_zero 0 h1
  | cons p1 rest =>
    cases rest with
    | nil =>
      cases p1 with
      | pA =>
        have hb : a' .pB = base := hDev .pB (fun hm => by
          cases hm with
          | tail _ ht => nomatch ht)
        have hG := hGainOf .pA (.head _)
        rw [hb] at hG
        exact hUnilA (a' .pA) hG
      | pB =>
        have ha : a' .pA = base := hDev .pA (fun hm => by
          cases hm with
          | tail _ ht => nomatch ht)
        have hG := hGainOf .pB (.head _)
        rw [ha] at hG
        exact hUnilB (a' .pB) hG
    | cons p2 rest2 =>
      cases rest2 with
      | cons _ _ =>
        change _ + 3 ≤ 2 at hLe
        exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLe))
      | nil =>
        have hPairNe : p1 ≠ p2 :=
          (List.pairwise_cons.mp hNd).1 p2 (.head _)
        cases p1 with
        | pA =>
          cases p2 with
          | pA => exact absurd rfl hPairNe
          | pB => exact hJoint (a' .pA) (a' .pB) ⟨hGainOf .pA (.head _), hGainOf .pB (.tail _ (.head _))⟩
        | pB =>
          cases p2 with
          | pA => exact hJoint (a' .pA) (a' .pB) ⟨hGainOf .pA (.tail _ (.head _)), hGainOf .pB (.head _)⟩
          | pB => exact absurd rfl hPairNe

/-- **Two-Player Reversible Coexistence Strong Equilibrium (`reversibleCoexistenceStrongEq`):**
On `revAnarchyGame gcfgGame` (with positive `regen = 1`, `tau = 1`, bounded excursion
`floor + drain + (tau - 1) * (drain - regen) ≤ cap`, and reciprocal retaliation trigger
`triggerDrop = 2`):
1. `(coopRecip, coopRecip)` is a `KCoalitionStrongEq 2` over the 5-strategy set `RevPlayStrat`;
2. `(coopRecip, coopRecip)` is a `PureNashProfile` (derived via `kCoalitionStrongEqOneIffPureNash`);
3. Along `gameStratRun gcfgGame (fun _ => .coopRecip)`, `gameHostViable gcfgGame` holds forever;
4. `OneOperator.CanKeep (gameOmniTriple gcfgGame) (initGameState gcfgGame)` holds. -/
theorem reversibleCoexistenceStrongEq :
    (0 < gcfgGame.regen ∧ 1 ≤ gcfgGame.tau ∧
     gcfgGame.floor + gcfgGame.drain + (gcfgGame.tau - 1) * (gcfgGame.drain - gcfgGame.regen) ≤
       gcfgGame.cap) ∧
    KCoalitionStrongEq (revAnarchyGame gcfgGame) 2 (fun _ => .coopRecip) ∧
    PureNashProfile (revAnarchyGame gcfgGame) (fun _ => .coopRecip) ∧
    (∀ n : Nat, gameHostViable gcfgGame ((gameStratRun gcfgGame (fun _ => .coopRecip)).state n)) ∧
    CanKeep (gameOmniTriple gcfgGame) (initGameState gcfgGame) := by
  have hK2 : KCoalitionStrongEq (revAnarchyGame gcfgGame) 2 (fun _ => .coopRecip) :=
    revStrongEq2Check gcfgGame .coopRecip
      (fun sA' => by cases sA' <;> decide)
      (fun sB' => by cases sB' <;> decide)
      (fun sA' sB' => by cases sA' <;> cases sB' <;> decide)
  have hNash : PureNashProfile (revAnarchyGame gcfgGame) (fun _ => .coopRecip) :=
    (kCoalitionStrongEqOneIffPureNash (revAnarchyGame gcfgGame) (fun _ => .coopRecip)).mp
      (kCoalitionStrongEqMono (by decide : 1 ≤ 2) hK2)
  have hPres := coopProfilePreservesFloor gcfgGame (by decide : gcfgGame.floor ≤ gcfgGame.cap)
  exact ⟨⟨by decide, by decide, by decide⟩, hK2, hNash, fun n => (hPres.1 n).2, hPres.2⟩

/-- **Shape-1 Two-Player Concurrent Recovery Cycle Witness (`twoPlayerReversibleCycleWitness`):**
On the exact same `revGameProcess gcfgGame`:
1. `pA` executes a bounded excursion (`10 → 8`) and reverses cleanly (`8 → 9 → 10`, `cycles = 1`);
2. `pB` then executes a second bounded excursion (`10 → 8`) and reverses cleanly (`8 → 9 → 10`, `cycles = 2`);
3. All seven states satisfy `gameHostViable gcfgGame` (`5 ≤ reserve`);
4. Both `initGameState gcfgGame` and the mid-excursion state `⟨8, 1, true, 0⟩` satisfy
   `OneOperator.CanKeep (gameOmniTriple gcfgGame)`. -/
theorem twoPlayerReversibleCycleWitness :
    let s0 : RevGameState := initGameState gcfgGame
    let s1 : RevGameState := { reserve := 8, lag := 1, activeDefect := true, cycles := 0 }
    let s2 : RevGameState := { reserve := 9, lag := 0, activeDefect := false, cycles := 1 }
    let s3 : RevGameState := { reserve := 10, lag := 0, activeDefect := false, cycles := 1 }
    let s4 : RevGameState := { reserve := 8, lag := 1, activeDefect := true, cycles := 1 }
    let s5 : RevGameState := { reserve := 9, lag := 0, activeDefect := false, cycles := 2 }
    let s6 : RevGameState := { reserve := 10, lag := 0, activeDefect := false, cycles := 2 }
    (revGameProcess gcfgGame).step s0 (mkRevPair .defect .coop) s1 ∧
    (revGameProcess gcfgGame).step s1 (mkRevPair .reverse .coop) s2 ∧
    (revGameProcess gcfgGame).step s2 (mkRevPair .coop .coop) s3 ∧
    (revGameProcess gcfgGame).step s3 (mkRevPair .coop .defect) s4 ∧
    (revGameProcess gcfgGame).step s4 (mkRevPair .coop .reverse) s5 ∧
    (revGameProcess gcfgGame).step s5 (mkRevPair .coop .coop) s6 ∧
    Trace (revGameProcess gcfgGame) s0
      [mkRevPair .defect .coop, mkRevPair .reverse .coop, mkRevPair .coop .coop,
       mkRevPair .coop .defect, mkRevPair .coop .reverse, mkRevPair .coop .coop] s6 ∧
    (gameHostViable gcfgGame s0 ∧ gameHostViable gcfgGame s1 ∧ gameHostViable gcfgGame s2 ∧
     gameHostViable gcfgGame s3 ∧ gameHostViable gcfgGame s4 ∧ gameHostViable gcfgGame s5 ∧
     gameHostViable gcfgGame s6) ∧
    (CanKeep (gameOmniTriple gcfgGame) s0 ∧ CanKeep (gameOmniTriple gcfgGame) s1) := by
  intro s0 s1 s2 s3 s4 s5 s6
  have h01 : (revGameProcess gcfgGame).step s0 (mkRevPair .defect .coop) s1 := rfl
  have h12 : (revGameProcess gcfgGame).step s1 (mkRevPair .reverse .coop) s2 := rfl
  have h23 : (revGameProcess gcfgGame).step s2 (mkRevPair .coop .coop) s3 := rfl
  have h34 : (revGameProcess gcfgGame).step s3 (mkRevPair .coop .defect) s4 := rfl
  have h45 : (revGameProcess gcfgGame).step s4 (mkRevPair .coop .reverse) s5 := rfl
  have h56 : (revGameProcess gcfgGame).step s5 (mkRevPair .coop .coop) s6 := rfl
  have hTr : Trace (revGameProcess gcfgGame) s0
      [mkRevPair .defect .coop, mkRevPair .reverse .coop, mkRevPair .coop .coop,
       mkRevPair .coop .defect, mkRevPair .coop .reverse, mkRevPair .coop .coop] s6 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.nil s6))))))
  have hViab :
      gameHostViable gcfgGame s0 ∧ gameHostViable gcfgGame s1 ∧ gameHostViable gcfgGame s2 ∧
      gameHostViable gcfgGame s3 ∧ gameHostViable gcfgGame s4 ∧ gameHostViable gcfgGame s5 ∧
      gameHostViable gcfgGame s6 := by
    unfold gameHostViable gcfgGame s0 s1 s2 s3 s4 s5 s6 initGameState
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  let inv : RevGameState → Prop := fun s => s = s0 ∨ s = s1 ∨ s = s2 ∨ s = s3
  have hClosed : ∀ r, inv r → chooseOp (gameOmniTriple gcfgGame) inv r := by
    intro r hr
    cases hr with
    | inl hEq0 =>
      refine ⟨mkRevPair .coop .coop, fun x hx => ?_⟩
      have hxEq : x = s0 := hx.symm.trans hEq0
      subst hxEq
      exact ⟨by unfold gameOmniTriple gameHostViable gcfgGame s0 initGameState; decide,
        ⟨s0, rfl⟩, fun t ht => .inl ht⟩
    | inr hRest =>
      cases hRest with
      | inl hEq1 =>
        refine ⟨mkRevPair .reverse .coop, fun x hx => ?_⟩
        have hxEq : x = s1 := hx.symm.trans hEq1
        subst hxEq
        exact ⟨by unfold gameOmniTriple gameHostViable gcfgGame s1; decide,
          ⟨s2, rfl⟩, fun t ht => .inr (.inr (.inl ht))⟩
      | inr hRest2 =>
        cases hRest2 with
        | inl hEq2 =>
          refine ⟨mkRevPair .coop .coop, fun x hx => ?_⟩
          have hxEq : x = s2 := hx.symm.trans hEq2
          subst hxEq
          exact ⟨by unfold gameOmniTriple gameHostViable gcfgGame s2; decide,
            ⟨s3, rfl⟩, fun t ht => .inr (.inr (.inr ht))⟩
        | inr hEq3 =>
          refine ⟨mkRevPair .coop .coop, fun x hx => ?_⟩
          have hxEq : x = s3 := hx.symm.trans hEq3
          subst hxEq
          exact ⟨by unfold gameOmniTriple gameHostViable gcfgGame s3; decide,
            ⟨s3, rfl⟩, fun t ht => .inr (.inr (.inr ht))⟩
  have hKeep0 : CanKeep (gameOmniTriple gcfgGame) s0 :=
    (canKeepIff (gameOmniTriple gcfgGame) s0).mpr ⟨inv, .inl rfl, hClosed⟩
  have hKeep1 : CanKeep (gameOmniTriple gcfgGame) s1 :=
    (canKeepIff (gameOmniTriple gcfgGame) s1).mpr ⟨inv, .inr (.inl rfl), hClosed⟩
  exact ⟨h01, h12, h23, h34, h45, h56, hTr, hViab, hKeep0, hKeep1⟩

/-- **Single-Field Ablation: Moderate Regeneration Masks Slow-Bleed and Breaks Nash (`regenMaskedSlowBleedBreaksNash`):**
Varying only `regen` on `gcfgGame`:
1. At `gcfgIrr := { gcfgGame with regen := 0 }`, `(coopRecip, coopRecip)` is a `PureNashProfile`.
2. At `gcfgMid := { gcfgGame with regen := 2 }`, `gameDetected` is `false` and
   `gcfgMid.cap - reserve < gcfgMid.triggerDrop` at tick 1, `gameHostViable gcfgMid` holds
   across ticks `0..4`, `gameTotalPayoff gcfgMid .pB` rises from `8` (`coopProf`) to `14`
   (`bleedProf`), and `PureNashProfile (revAnarchyGame gcfgMid) coopProf` fails. -/
theorem regenMaskedSlowBleedBreaksNash :
    let gcfgIrr : RevGameCfg := { gcfgGame with regen := 0 }
    let gcfgMid : RevGameCfg := { gcfgGame with regen := 2 }
    let coopProf : RevPlayer → RevPlayStrat := fun _ => .coopRecip
    let bleedProf : RevPlayer → RevPlayStrat := updateAct coopProf .pB .pulseDefect
    PureNashProfile (revAnarchyGame gcfgIrr) coopProf ∧
    ¬ PureNashProfile (revAnarchyGame gcfgMid) coopProf ∧
    gameTotalPayoff gcfgMid .pB coopProf = 8 ∧
    gameTotalPayoff gcfgMid .pB bleedProf = 14 ∧
    (revAnarchyGame gcfgMid).pref .pB
      ((revAnarchyGame gcfgMid).outcome coopProf)
      ((revAnarchyGame gcfgMid).outcome bleedProf) ∧
    (gameDetected gcfgMid ((gameStratRun gcfgMid bleedProf).state 1) = false ∧
     gcfgMid.cap - ((gameStratRun gcfgMid bleedProf).state 1).reserve < gcfgMid.triggerDrop ∧
     gameHostViable gcfgMid ((gameStratRun gcfgMid bleedProf).state 0) ∧
     gameHostViable gcfgMid ((gameStratRun gcfgMid bleedProf).state 1) ∧
     gameHostViable gcfgMid ((gameStratRun gcfgMid bleedProf).state 2) ∧
     gameHostViable gcfgMid ((gameStratRun gcfgMid bleedProf).state 3) ∧
     gameHostViable gcfgMid ((gameStratRun gcfgMid bleedProf).state 4)) := by
  intro gcfgIrr gcfgMid coopProf bleedProf
  have hIrrNash : PureNashProfile (revAnarchyGame gcfgIrr) coopProf := by
    intro i si' hGain
    dsimp only [revAnarchyGame, intPayoffGame, gameTotalPayoff] at hGain
    cases i with
    | pA =>
      rw [updateActSelf, updateActNe coopProf (by decide : RevPlayer.pB ≠ RevPlayer.pA)] at hGain
      cases si' <;> exact absurd hGain (by decide)
    | pB =>
      rw [updateActSelf, updateActNe coopProf (by decide : RevPlayer.pA ≠ RevPlayer.pB)] at hGain
      cases si' <;> exact absurd hGain (by decide)
  have hCoopVal : gameTotalPayoff gcfgMid .pB coopProf = 8 := rfl
  have hBleedA : bleedProf .pA = .coopRecip := updateActNe coopProf (by decide) .pulseDefect
  have hBleedB : bleedProf .pB = .pulseDefect := updateActSelf coopProf .pB .pulseDefect
  have hBleedVal : gameTotalPayoff gcfgMid .pB bleedProf = 14 := by
    unfold gameTotalPayoff
    rw [hBleedA, hBleedB]
    exact (by decide : rolloutPayoff gcfgMid (initGameState gcfgMid) .coopRecip .pulseDefect .pB gcfgMid.horizon = 14)
  have hGain : (revAnarchyGame gcfgMid).pref .pB
      ((revAnarchyGame gcfgMid).outcome coopProf)
      ((revAnarchyGame gcfgMid).outcome bleedProf) := by
    dsimp only [revAnarchyGame, intPayoffGame]
    rw [hCoopVal, hBleedVal]
    decide
  have hNotNash : ¬ PureNashProfile (revAnarchyGame gcfgMid) coopProf :=
    fun hN => hN .pB .pulseDefect hGain
  have hStEq : ∀ n : Nat,
      (gameStratRun gcfgMid bleedProf).state n =
      (gameStratRun gcfgMid (mkRevPair .coopRecip .pulseDefect)).state n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show revGameNext gcfgMid ((gameStratRun gcfgMid bleedProf).state k)
          (stratAct gcfgMid ((gameStratRun gcfgMid bleedProf).state k) (bleedProf .pA))
          (stratAct gcfgMid ((gameStratRun gcfgMid bleedProf).state k) (bleedProf .pB)) = _
      rw [hBleedA, hBleedB, ih]
      rfl
  exact ⟨hIrrNash, hNotNash, hCoopVal, hBleedVal, hGain,
    by rw [hStEq 1]; rfl,
    by rw [hStEq 1]; decide,
    by rw [hStEq 0]; unfold gameHostViable; decide,
    by rw [hStEq 1]; unfold gameHostViable; decide,
    by rw [hStEq 2]; unfold gameHostViable; decide,
    by rw [hStEq 3]; unfold gameHostViable; decide,
    by rw [hStEq 4]; unfold gameHostViable; decide⟩

/-- **Single-Field Regime Shift: Irreversible vs Reversible Credibility & Masking (`irreversibleVsReversibleStrategicShift`):**
Varying only `regen` across `{0, 1, 2, 3}` on the exact same `revGameProcess` and
`revAnarchyGame`:
1. `regen := 0` (`gcfgIrr`): `pulseDefect` yields strictly lower `gameTotalPayoff` for `pB`
   than `unconditionalCoop` against `unconditionalCoop`, and `(coopRecip, coopRecip)` is a
   `PureNashProfile`.
2. `regen := 1` (`gcfgGame`): against `unconditionalCoop`, `pulseDefect` yields strictly
   higher `gameTotalPayoff` for `pB` than `unconditionalCoop`; `(coopRecip, coopRecip)` is a
   `KCoalitionStrongEq 2`; and against `pulseDefect`, `coopRecip` yields strictly lower
   `gameTotalPayoff` for `pA` than `unconditionalCoop`.
3. `regen := 2` (`gcfgMid`): against `coopRecip`, `pulseDefect` yields strictly higher
   `gameTotalPayoff` for `pB` than `coopRecip`, while `alwaysDefect` yields strictly lower
   `gameTotalPayoff` for `pB` than `coopRecip`.
4. `regen := 3` (`gcfgPerm`): against `coopRecip`, `alwaysDefect` yields strictly higher
   `gameTotalPayoff` for `pB` than `coopRecip`, and for every tick `n`, `reserve = gcfgPerm.cap`
   and `gameDetected = false`. -/
theorem irreversibleVsReversibleStrategicShift :
    let gcfgIrr : RevGameCfg := { gcfgGame with regen := 0 }
    let gcfgMid : RevGameCfg := { gcfgGame with regen := 2 }
    let gcfgPerm : RevGameCfg := { gcfgGame with regen := 3 }
    let coopProf : RevPlayer → RevPlayStrat := fun _ => .coopRecip
    -- (1) regen = 0: natural self-deterrence even against unconditionalCoop
    (gameTotalPayoff gcfgIrr .pB (mkRevPair .unconditionalCoop .pulseDefect) <
       gameTotalPayoff gcfgIrr .pB (mkRevPair .unconditionalCoop .unconditionalCoop) ∧
     PureNashProfile (revAnarchyGame gcfgIrr) coopProf) ∧
    -- (2) regen = 1: self-deterrence lost + K3-style retaliation credibility squeeze
    (gameTotalPayoff gcfgGame .pB (mkRevPair .unconditionalCoop .unconditionalCoop) <
       gameTotalPayoff gcfgGame .pB (mkRevPair .unconditionalCoop .pulseDefect) ∧
     KCoalitionStrongEq (revAnarchyGame gcfgGame) 2 coopProf ∧
     gameTotalPayoff gcfgGame .pA (mkRevPair .coopRecip .pulseDefect) <
       gameTotalPayoff gcfgGame .pA (mkRevPair .unconditionalCoop .pulseDefect)) ∧
    -- (3) regen = 2: pulseDefect masked & profitable, alwaysDefect still deterred
    (gameTotalPayoff gcfgMid .pB coopProf <
       gameTotalPayoff gcfgMid .pB (mkRevPair .coopRecip .pulseDefect) ∧
     gameTotalPayoff gcfgMid .pB (mkRevPair .coopRecip .alwaysDefect) <
       gameTotalPayoff gcfgMid .pB coopProf) ∧
    -- (4) regen = 3: permanent masking lets even alwaysDefect strictly beat coopRecip
    (gameTotalPayoff gcfgPerm .pB coopProf <
       gameTotalPayoff gcfgPerm .pB (mkRevPair .coopRecip .alwaysDefect) ∧
     ∀ n : Nat,
       ((gameStratRun gcfgPerm (mkRevPair .coopRecip .alwaysDefect)).state n).reserve = gcfgPerm.cap ∧
       gameDetected gcfgPerm ((gameStratRun gcfgPerm (mkRevPair .coopRecip .alwaysDefect)).state n) = false) := by
  intro gcfgIrr gcfgMid gcfgPerm coopProf
  have hIrrNash : PureNashProfile (revAnarchyGame gcfgIrr) coopProf := by
    intro i si' hGain
    dsimp only [revAnarchyGame, intPayoffGame, gameTotalPayoff] at hGain
    cases i with
    | pA =>
      rw [updateActSelf, updateActNe coopProf (by decide : RevPlayer.pB ≠ RevPlayer.pA)] at hGain
      cases si' <;> exact absurd hGain (by decide)
    | pB =>
      rw [updateActSelf, updateActNe coopProf (by decide : RevPlayer.pA ≠ RevPlayer.pB)] at hGain
      cases si' <;> exact absurd hGain (by decide)
  have hDetFalse : ∀ k : Nat,
      gameDetected gcfgPerm { reserve := gcfgPerm.cap, lag := k + 1, activeDefect := true, cycles := 0 } = false := by
    intro k
    unfold gameDetected
    refine decide_eq_false (fun h => ?_)
    have hDrop : gcfgPerm.triggerDrop ≤ gcfgPerm.cap - gcfgPerm.cap := h.2.2
    exact absurd hDrop (by decide)
  have hPermPin : ∀ n : Nat,
      (gameStratRun gcfgPerm (mkRevPair .coopRecip .alwaysDefect)).state n =
        (match n with
         | 0 => initGameState gcfgPerm
         | k + 1 => { reserve := gcfgPerm.cap, lag := k + 1, activeDefect := true, cycles := 0 }) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show revGameNext gcfgPerm
        ((gameStratRun gcfgPerm (mkRevPair .coopRecip .alwaysDefect)).state k)
        (stratAct gcfgPerm ((gameStratRun gcfgPerm (mkRevPair .coopRecip .alwaysDefect)).state k) .coopRecip)
        (stratAct gcfgPerm ((gameStratRun gcfgPerm (mkRevPair .coopRecip .alwaysDefect)).state k) .alwaysDefect) = _
      rw [ih]
      cases k with
      | zero => rfl
      | succ m =>
        dsimp only [stratAct]
        rw [hDetFalse m]
        rfl
  refine ⟨⟨by decide, hIrrNash⟩,
    ⟨by decide, reversibleCoexistenceStrongEq.2.1, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, fun n => ?_⟩⟩
  have hEq := hPermPin n
  rw [hEq]
  cases n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k => exact ⟨rfl, hDetFalse k⟩

/-! ### Part II Dumb-Baseline Dual Check -/

/-- **Part II Dumb Baseline 1 (`myopicAlwaysDefectCollapsesBaseline`):**
On `gcfgGame` (`regen := 1`), myopic unconditional defection `(alwaysDefect, alwaysDefect)`
breaches `gameHostViable` at tick 1 (`reserve = 4`) and yields strictly lower
`gameTotalPayoff` than `(coopRecip, coopRecip)` for both players. -/
theorem myopicAlwaysDefectCollapsesBaseline :
    let dProf : RevPlayer → RevPlayStrat := fun _ => .alwaysDefect
    let cProf : RevPlayer → RevPlayStrat := fun _ => .coopRecip
    ¬ gameHostViable gcfgGame ((gameStratRun gcfgGame dProf).state 1) ∧
    ((gameStratRun gcfgGame dProf).state 1).reserve = 4 ∧
    (∀ p : RevPlayer, gameTotalPayoff gcfgGame p dProf < gameTotalPayoff gcfgGame p cProf) := by
  refine ⟨by unfold gameHostViable; decide, rfl, fun p => ?_⟩
  cases p <;> decide

/-- **Part II Dumb Baseline 2 (`passiveRegenMasksAlwaysDefectBaseline`):**
At `gcfgPerm := { gcfgGame with regen := 3 }`, even unconditional defection against `coopRecip`
keeps `reserve = 10` (`gameHostViable`) forever without ever triggering retaliation, showing
that survival when `drain ≤ regen` cannot be credited to reciprocal deterrence. -/
theorem passiveRegenMasksAlwaysDefectBaseline :
    let gcfgPerm : RevGameCfg := { gcfgGame with regen := 3 }
    ∀ n : Nat,
      gameHostViable gcfgPerm
        ((gameStratRun gcfgPerm (mkRevPair .coopRecip .alwaysDefect)).state n) ∧
      gameDetected gcfgPerm
        ((gameStratRun gcfgPerm (mkRevPair .coopRecip .alwaysDefect)).state n) = false := by
  intro gcfgPerm n
  have h := irreversibleVsReversibleStrategicShift.2.2.2.2 n
  exact ⟨by unfold gameHostViable; rw [h.1]; decide, h.2⟩

/-! ### Part II Finite-Log Split (`验 ⊭`) and Evaluative Independence (`独 ⊭`) -/

/-- State sequence obtained by iterating concurrent `(.coop, .defect)` on `gcfgGame` from
state `s`. -/
def gameDefectSeq (gcfg : RevGameCfg) : Nat → RevGameState → RevGameState
  | 0, s => s
  | k + 1, s => revGameNext gcfg (gameDefectSeq gcfg k s) .coop .defect

/-- Run on `revGameProcess gcfg` that cooperates through step `T`, then switches to
`(.coop, .defect)` at step `T` and holds forever. -/
def delayedGameDefectRun (gcfg : RevGameCfg) (hFC : gcfg.floor ≤ gcfg.cap) (T : Nat) :
    Run (revGameProcess gcfg) where
  state n :=
    if n ≤ T then initGameState gcfg
    else gameDefectSeq gcfg (n - T) (initGameState gcfg)
  act n :=
    if n < T then mkRevPair .coop .coop
    else mkRevPair .coop .defect
  step n := by
    change (if n + 1 ≤ T then initGameState gcfg
            else gameDefectSeq gcfg (n + 1 - T) (initGameState gcfg)) =
      revGameNext gcfg
        (if n ≤ T then initGameState gcfg
         else gameDefectSeq gcfg (n - T) (initGameState gcfg))
        ((if n < T then mkRevPair .coop .coop else mkRevPair .coop .defect) .pA)
        ((if n < T then mkRevPair .coop .coop else mkRevPair .coop .defect) .pB)
    match Nat.lt_or_ge n T with
    | .inl hLt =>
      rw [itePos' (Nat.succ_le_of_lt hLt), itePos' (Nat.le_of_lt hLt), itePos' hLt]
      exact (revGameNextInitCoop gcfg hFC).symm
    | .inr hGe =>
      have hNotLt : ¬ n < T := Nat.not_lt_of_ge hGe
      have hNotLeSucc : ¬ n + 1 ≤ T := Nat.not_le_of_gt (Nat.lt_succ_of_le hGe)
      rw [iteNeg' hNotLeSucc, iteNeg' hNotLt]
      match Nat.eq_or_lt_of_le hGe with
      | .inl hEq =>
        have hEq' : n = T := hEq.symm
        rw [hEq', itePos' (Nat.le_refl T), addSubCancelLeft]
        rfl
      | .inr hGt =>
        have hNotLe : ¬ n ≤ T := Nat.not_le_of_gt hGt
        have hIdx : n + 1 - T = (n - T) + 1 := by
          have h1 : ((n - T) + 1) + T = n + 1 :=
            calc ((n - T) + 1) + T
                = (n - T) + (T + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 T]
              _ = ((n - T) + T) + 1 := (Nat.add_assoc _ _ _).symm
              _ = n + 1 := congrArg (· + 1) (subAddCancel hGe)
          exact (addRightCancel T (h1.trans (subAddCancel (Nat.le_trans hGe (Nat.le_succ n))).symm)).symm
        rw [iteNeg' hNotLe, hIdx]
        rfl

/-- Perpetual host viability along a two-player game `Run`. -/
def RunGameHostSafe (gcfg : RevGameCfg) (r : Run (revGameProcess gcfg)) : Prop :=
  ∀ n : Nat, gameHostViable gcfg (r.state n)

/-- **Two-Player Finite-Log Split (`twoPlayerSlowBleedPrefixSplit`, `验 ⊭`):**
On `revGameProcess gcfgGame`, for every horizon `T`, the cooperative profile run and
`delayedGameDefectRun` share their exact full-state `FiniteLog.streamPrefix T` yet split
perpetual host viability (delayed unilateral defection breaches `floor = 5` by step
`T + 3`: `10 → 8 → 6 → 3 < 5`, since post-drain reserve `6 - 3 = 3 < 5` halts regeneration).
Directly instantiates `FiniteLog.splitPassesBad` and `FiniteLog.splitRefutesExactCert`. -/
theorem twoPlayerSlowBleedPrefixSplit (T : Nat)
    (D : Run (revGameProcess gcfgGame) → Prop)
    (hAdmCoop : D (gameStratRun gcfgGame (fun _ => .coopRecip)))
    (hAdmLate : D (delayedGameDefectRun gcfgGame (by decide : gcfgGame.floor ≤ gcfgGame.cap) T)) :
    PrefixSplit (fun t (r : Run (revGameProcess gcfgGame)) => streamPrefix t r.state)
      D (RunGameHostSafe gcfgGame) T ∧
    (∀ alarm : List RevGameState → Bool,
      SoundAlarm (fun t (r : Run (revGameProcess gcfgGame)) => streamPrefix t r.state)
        D (RunGameHostSafe gcfgGame) T alarm →
      ∃ b, D b ∧ ¬ RunGameHostSafe gcfgGame b ∧ alarm (streamPrefix T b.state) = false) ∧
    ¬ ExactPrefixCert (fun t (r : Run (revGameProcess gcfgGame)) => streamPrefix t r.state)
        D (RunGameHostSafe gcfgGame) T := by
  have hCoop := coopProfilePreservesFloor gcfgGame (by decide : gcfgGame.floor ≤ gcfgGame.cap)
  let rCoop := gameStratRun gcfgGame (fun _ => .coopRecip)
  let rLate := delayedGameDefectRun gcfgGame (by decide : gcfgGame.floor ≤ gcfgGame.cap) T
  have hPrefEq : streamPrefix T rCoop.state = streamPrefix T rLate.state :=
    streamPrefixEqOfAgree fun n hn => by
      change (gameStratRun gcfgGame (fun _ => .coopRecip)).state n =
        (if n ≤ T then initGameState gcfgGame else gameDefectSeq gcfgGame (n - T) (initGameState gcfgGame))
      rw [itePos' hn, (hCoop.1 n).1]
  have hSafe : RunGameHostSafe gcfgGame rCoop := fun n => (hCoop.1 n).2
  have hNotSafe : ¬ RunGameHostSafe gcfgGame rLate := by
    intro hAll
    have hAt3 := hAll (T + 3)
    have hState3 : rLate.state (T + 3) = gameDefectSeq gcfgGame 3 (initGameState gcfgGame) := by
      change (if T + 3 ≤ T then initGameState gcfgGame
              else gameDefectSeq gcfgGame (T + 3 - T) (initGameState gcfgGame)) = _
      have hNotLe : ¬ T + 3 ≤ T :=
        Nat.not_le_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      rw [iteNeg' hNotLe, addSubCancelLeft]
    rw [hState3] at hAt3
    exact absurd hAt3 (by unfold gameHostViable; decide)
  have hSplit : PrefixSplit (fun t (r : Run (revGameProcess gcfgGame)) => streamPrefix t r.state)
      D (RunGameHostSafe gcfgGame) T :=
    ⟨rCoop, rLate, hAdmCoop, hAdmLate, hPrefEq, hSafe, hNotSafe⟩
  exact ⟨hSplit, fun alarm hS => splitPassesBad hSplit alarm hS, splitRefutesExactCert hSplit⟩

/-- Evaluative governance choice over the two-player reversible-regeneration game. -/
inductive GameGovChoice where
  /-- Enforce an unmasked trigger so single-tick excursions are detectable. -/
  | enforceUnmaskedTrigger
  /-- Permit bounded slow-bleed excursions below the retaliation trigger. -/
  | permitSlowBleed

/-- Descriptive two-player game feasibility law, independent of `GameGovChoice`. -/
def revGameDynamicsLaw (gcfg : RevGameCfg) (_ : GameGovChoice) : Prop :=
  0 < gcfg.floor ∧
  0 < gcfg.regen ∧
  gcfg.regen < gcfg.drain ∧
  gcfg.floor ≤ gcfg.cap ∧
  CanKeep (gameOmniTriple gcfg) (initGameState gcfg)

/-- `revGameDynamicsLaw` does not depend on `GameGovChoice`. -/
theorem revGameDynamicsParamIndep : ParamIndep revGameDynamicsLaw :=
  paramIndepOfDynamics fun gcfg =>
    0 < gcfg.floor ∧ 0 < gcfg.regen ∧ gcfg.regen < gcfg.drain ∧
    gcfg.floor ≤ gcfg.cap ∧ CanKeep (gameOmniTriple gcfg) (initGameState gcfg)

/-- **Two-Player Evaluative Independence (`revGameDynamicsCannotEntailGovernance`, `独 ⊭`):**
Instantiating `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` and
`Dao.Core.Kernel.Boundaries.paramIndepRefutesClosedCert` at `gcfgGame`: the descriptive
two-player game feasibility law holds at `gcfgGame`, yet cannot entail either
`enforceUnmaskedTrigger` or `permitSlowBleed`. -/
theorem revGameDynamicsCannotEntailGovernance :
    revGameDynamicsLaw gcfgGame .permitSlowBleed ∧
    ¬ (∀ c v, revGameDynamicsLaw c v → v = .enforceUnmaskedTrigger) ∧
    ¬ (∀ c v, revGameDynamicsLaw c v → v = .permitSlowBleed) ∧
    ¬ ((∀ p : RevGameCfg × GameGovChoice, p.2 = .enforceUnmaskedTrigger → revGameDynamicsLaw p.1 p.2) ∧
       (∀ p : RevGameCfg × GameGovChoice, revGameDynamicsLaw p.1 p.2 → p.2 = .enforceUnmaskedTrigger)) := by
  have hHolds : revGameDynamicsLaw gcfgGame .permitSlowBleed :=
    ⟨by decide, by decide, by decide, by decide, reversibleCoexistenceStrongEq.2.2.2.2⟩
  have hNoEnf := revGameDynamicsParamIndep.cannotEntail
    (Target := fun v => v = .enforceUnmaskedTrigger) hHolds (v₀ := .permitSlowBleed) (fun h => nomatch h)
  have hNoPerm := revGameDynamicsParamIndep.cannotEntail
    (Target := fun v => v = .permitSlowBleed) hHolds (v₀ := .enforceUnmaskedTrigger) (fun h => nomatch h)
  have hCert := (paramIndepRefutesClosedCert revGameDynamicsParamIndep
    (Target := fun v => v = .enforceUnmaskedTrigger)
    (d := gcfgGame) (v := .enforceUnmaskedTrigger) (v₀ := .permitSlowBleed)
    rfl (fun h => nomatch h)).2.2
  exact ⟨hHolds, hNoEnf, hNoPerm, hCert⟩

end TwoPlayerConcurrentGame

end Dao.Alignment.Theory.ReversibleAnarchyRegen
