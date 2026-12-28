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

This module is organized in three self-contained parts:

- **Part I (Aggregate Physical Transition System, `revAnarchyProcess cfg`):** motivated by the
  irreversible two-player commons-reversion setting of
  `Dao.Alignment.Theory.OversightGameBoundaries.k3_credibilitySqueezeWitness`, Part I models a
  single-constructor aggregate physical transition system with no player identities, concurrent
  moves, or payoff streams. Every comparison varies a single field of `RevAnarchyCfg` (chiefly
  `regen := 0` versus `regen > 0`) on the same process constructor.
- **Part II (Two-Player Fixed-Config 5-Strategy Game, `revGameProcess gcfg` and
  `revAnarchyGame gcfg`):** upgrades the model to two distinct strategic players
  (`RevPlayer`: `pA`, `pB`) taking concurrent actions (`RevPlayAct`: `coop`, `defect`,
  `retaliate`, `reverse`) on ONE shared physical `reserve : Nat`, reusing `StrategicGame`,
  `PureNashProfile`, `KCoalitionStrongEq`, and `updateAct` directly from
  `Dao.Core.Extensions.StrategicMultiAgent`. Payoffs are computed directly by rolling out
  `revGameNext` over `gcfg.horizon` ticks on the fixed 5-element set `RevPlayStrat`.
- **Part III (Fully General `∀ gcfg, ∀ H, ∀ RevHistStrat` Multi-Step Rollout Game):** removes
  both the fixed `gcfgGame` configuration and the 5-strategy menu. Players choose arbitrary
  unrestricted history-dependent strategies `RevHistStrat := Nat → List (Option RevObs) → RevPlayAct`
  observing delayed reserve/trigger readings (`gcfg.tau` lag and `gcfg.triggerDrop ≤ gcfg.cap - r`)
  along the exact same `revGameNext` and `stagePayoff` on ONE shared physical `reserve : Nat`.
  Part III also proves two exact mathematical obstructions against naive strengthening:
  (i) bare finite-horizon last-tick unraveling at `t = H - 1` breaks even `PureNashProfile`,
  requiring an explicit symmetric post-horizon settlement tail (`settleNoDefect`) for
  `generalReversibleCoexistenceNash`; and
  (ii) staggered turn-taking collusion breaks `KCoalitionStrongEq 2` unconditionally in the
  reversible corridor even with any settlement tail, whereas `KCoalitionStrongEq 2` holds over
  all unrestricted `RevHistStrat` in the non-reversible cliff regime (`cap < floor + drain`).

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

## Part III Main Theorems (`∀ gcfg, ∀ H, ∀ RevHistStrat`)

**Main theorem.** `generalFiniteHorizonUnravelingRefutesBareNash`: for every `gcfg` and `H`
with `0 < H`, `0 < gcfg.tau`, `0 < gcfg.triggerDrop`, `gcfg.floor + gcfg.drain ≤ gcfg.cap`,
`0 < gcfg.piDefect`, and `0 < gcfg.lamDen`, defecting only at the final tick `H - 1` escapes
delayed observation and refutes `PureNashProfile (revHistGame gcfg H) (fun _ => coopRecipHist)`.

**Main theorem.** `generalReversibleCoexistenceNash`: for every `gcfg`, `H`, and settlement
tail `tail` with `0 < gcfg.floor`, `gcfg.floor ≤ gcfg.cap`, `0 < gcfg.tau`, `0 < gcfg.triggerDrop`,
and explicit parametric inequalities (unmasked single-tick drop, `drain ≤ retalDrain`,
`regen < retalDrain`, sufficient settlement tail, and collapse loss covering the maximum
pre-collapse defection ticks), `(coopRecipHist, coopRecipHist)` is a `PureNashProfile` and
`KCoalitionStrongEq 1` over ALL unrestricted `RevHistStrat` on `revHistSettleGame gcfg H tail`,
preserves `gameHostViable gcfg` through `H + tail`, and keeps `initGameState gcfg` inside
`OneOperator.CanKeep (gameOmniTriple gcfg)`.

**Main theorem.** `staggeredCollusionBreaksStrongEq2`: for every `gcfg`, `H`, and `tail`
with `0 < gcfg.regen`, `gcfg.floor + gcfg.drain ≤ gcfg.cap`, `0 < gcfg.piDefect`,
`0 < gcfg.lamDen`, `0 < gcfg.triggerDrop`, and `(gcfg.drain - gcfg.regen) / gcfg.regen + 3 ≤ H`,
explicit staggered turn-taking collusion keeps `gameHostViable gcfg` forever and strictly improves
BOTH players' payoffs by `gcfg.lamDen * gcfg.piDefect`, refuting `KCoalitionStrongEq 2` over ALL
unrestricted `RevHistStrat` regardless of `tau`, `triggerDrop`, `retalDrain`, `collapseLoss`,
or `tail`.

**Main theorem.** `generalCliffStrongEq2`: in the non-reversible cliff regime
`gcfg.cap < gcfg.floor + gcfg.drain` with `0 < gcfg.floor`, `gcfg.floor ≤ gcfg.cap`,
`0 < gcfg.triggerDrop`, and `gcfg.lamDen * gcfg.piDefect ≤ gcfg.lamNum * gcfg.collapseLoss`,
`(coopRecipHist, coopRecipHist)` is a genuine `KCoalitionStrongEq 2` over ALL unrestricted
`RevHistStrat` on the bare game `revHistGame gcfg H` and preserves `gameHostViable gcfg` forever.

**Main theorem.** `generalRegenMaskingBreaksTriggerNash`: for every `gcfg`, `H`, `tail`, and
EVERY trigger-gated opponent strategy `sA : RevHistStrat` (`IsTriggerGated sA`), whenever
`0 < H`, `gcfg.drain - gcfg.regen < gcfg.triggerDrop`, `gcfg.floor + gcfg.drain ≤ gcfg.cap`,
`0 < gcfg.piDefect`, and `0 < gcfg.lamDen`, a single-tick masked slow-bleed deviation never
triggers `sawTrigger`, keeps `sA` cooperating identically (prefix independence), preserves
`gameHostViable gcfg` forever, and refutes `PureNashProfile` on both `revHistGame gcfg H` and
`revHistSettleGame gcfg H tail`.

**Main theorem.** `generalIrreversibleVsReversiblePhaseDichotomy`: parametric three-regime
comparison varying only `regen` across `{ gcfg with regen := 0 }`, `{ gcfg with regen := rCoop }`,
and `{ gcfg with regen := rMask }`, separating irreversible finite-step collapse under sustained
defection (`alwaysDefectHist`), reversible unilateral Nash coexistence (with staggered-collusion
`StrongEq 2` refutation), and masked slow-bleed breakdown for every trigger-gated strategy.
Accompanied by `generalRevRegenNonVacuityWitness`.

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
  3. Part III: unrestricted history-dependent `RevHistStrat` rollout reusing `revGameNext`,
     `stagePayoff`, and `FiniteLog.streamPrefix`, symmetric post-horizon settlement wrapper
     `settleNoDefect` (preventing new `.defect` at `t ≥ H` while leaving `coopRecipHist`
     unchanged and not forcing retaliations on colluding players), causal prefix independence,
     and explicit constructive proofs of both obstructions (`generalFiniteHorizonUnravelingRefutesBareNash`,
     `staggeredCollusionBreaksStrongEq2`).
- **Costs paid:**
  Keeping the shared reserve intact during bounded excursions requires forfeiting defection
  flow during recovery (or paying `revCost` to clear an excursion). Retaliation imposes mutual
  drain `retalDrain` and execution cost `retalCost`, creating a trade-off between masked
  slow-bleed exploitation and floor-breaching (hence non-credible) punishment. In Part III,
  enforcing unilateral deterrence without an external sovereign requires paying the
  post-horizon settlement observation delay `tail`, and even that cannot block bilateral
  staggered turn-taking collusion in a reversible slack corridor.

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
- Parameter-universal `KCoalitionStrongEq 2` over arbitrary `RevGameCfg` tuples inside the
  reversible slack corridor: Part II proves `KCoalitionStrongEq 2` on the explicit `gcfgGame`
  witness family over the 5-strategy set `RevPlayStrat`; Part III explicitly refutes
  `KCoalitionStrongEq 2` over unrestricted `RevHistStrat` in the reversible corridor via
  `staggeredCollusionBreaksStrongEq2`, and proves parameter-universal `KCoalitionStrongEq 2`
  over unrestricted `RevHistStrat` only in the non-reversible cliff regime (`generalCliffStrongEq2`).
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

/-! ## 9. Part III — General `∀ gcfg, ∀ H, ∀ RevHistStrat` Multi-Step Rollout Game -/

section GeneralMultiStepGame

open Dao.Core.Extensions.StrategicMultiAgent

/-- Delayed observation of the shared physical host reserve and trigger predicate. -/
structure RevObs where
  /-- Observed shared host reserve from `gcfg.tau` ticks earlier. -/
  reserve : Nat
  /-- Whether `gcfg.triggerDrop ≤ gcfg.cap - reserve` held at the observed tick. -/
  triggered : Bool

/-- Unrestricted history-dependent strategy observing delayed reserve/trigger history. -/
abbrev RevHistStrat := Nat → List (Option RevObs) → RevPlayAct

/-- Returns `true` iff any delayed observation in `hist` carries `triggered = true`. -/
def sawTrigger : List (Option RevObs) → Bool
  | [] => false
  | some o :: rs => o.triggered || sawTrigger rs
  | none :: rs => sawTrigger rs

/-- Unrestricted history-dependent reciprocal grim-trigger strategy: plays `.coop` until a
delayed observation with `triggered = true` arrives, then plays `.retaliate` permanently. -/
def coopRecipHist : RevHistStrat :=
  fun _ hist => if sawTrigger hist then .retaliate else .coop

/-- Unrestricted history-dependent unconditional defection strategy. -/
def alwaysDefectHist : RevHistStrat := fun _ _ => .defect

/-- A strategy is trigger-gated if it plays `.coop` whenever no delayed trigger has been
observed (`sawTrigger hist = false`). Its behavior after a trigger is completely unrestricted. -/
def IsTriggerGated (sA : RevHistStrat) : Prop :=
  ∀ (t : Nat) (hist : List (Option RevObs)), sawTrigger hist = false → sA t hist = .coop

/-- Symmetric post-horizon settlement wrapper: during the active decision window `t < H`, the
player follows its unrestricted strategy `s`; during the post-horizon settlement tail `t ≥ H`,
new `.defect` moves settle to `.coop`, while `.coop`, `.reverse`, and `.retaliate` continue as
chosen (no external enforcer forces retaliation on colluding players, and `coopRecipHist`
remains identically unchanged). -/
def settleNoDefect (H : Nat) (s : RevHistStrat) : RevHistStrat :=
  fun t hist =>
    if t < H then s t hist
    else match s t hist with
         | .defect => .coop
         | a => a

theorem settleNoDefectCoopRecip (H : Nat) :
    ∀ t hist, settleNoDefect H coopRecipHist t hist = coopRecipHist t hist := by
  intro t hist
  unfold settleNoDefect coopRecipHist
  match Nat.decLt t H with
  | isTrue hLt => exact if_pos hLt
  | isFalse hGe =>
    rw [if_neg hGe]
    cases sawTrigger hist <;> rfl

/-- Constructive length helper for `List.append`. -/
private theorem revLengthAppend {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (revLengthAppend xs ys)).trans (Nat.succ_add xs.length ys.length).symm

/-- Indexed lookup into a state history list (defaults to `initGameState gcfg`). -/
def stateGetAt (gcfg : RevGameCfg) : List RevGameState → Nat → RevGameState
  | [], _ => initGameState gcfg
  | s :: _, 0 => s
  | _ :: ss, k + 1 => stateGetAt gcfg ss k

private theorem stateGetAtAppendLt (gcfg : RevGameCfg) :
    ∀ (xs : List RevGameState) (s : RevGameState) (k : Nat),
      k < xs.length → stateGetAt gcfg (xs ++ [s]) k = stateGetAt gcfg xs k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, s, k + 1, hk =>
      stateGetAtAppendLt gcfg xs s k (Nat.lt_of_succ_lt_succ hk)

private theorem stateGetAtAppendEq (gcfg : RevGameCfg) :
    ∀ (xs : List RevGameState) (s : RevGameState),
      stateGetAt gcfg (xs ++ [s]) xs.length = s
  | [], _ => rfl
  | _ :: xs, s => stateGetAtAppendEq gcfg xs s

/-- Delayed observation stream from state trajectory `st` with lag `gcfg.tau` (strictly causal
whenever `0 < gcfg.tau`). -/
def readRevObs (gcfg : RevGameCfg) (st : Nat → RevGameState) (u : Nat) : Option RevObs :=
  if 0 < gcfg.tau ∧ gcfg.tau ≤ u then
    let r := (st (u - gcfg.tau)).reserve
    some { reserve := r, triggered := decide (gcfg.triggerDrop ≤ gcfg.cap - r) }
  else
    none

/-- Inclusive oldest-first delayed observation history `[f 0, ..., f t]`. -/
def obsHist (f : Nat → Option RevObs) (t : Nat) : List (Option RevObs) :=
  streamPrefix t f

/-- Strictly causal rollout producing `[s_0, ..., s_n]` of length `n + 1` on `revGameNext`. -/
def revHistStates (gcfg : RevGameCfg) (sA sB : RevHistStrat) : Nat → List RevGameState
  | 0 => [initGameState gcfg]
  | n + 1 =>
      let ss := revHistStates gcfg sA sB n
      let s := stateGetAt gcfg ss n
      let hist := obsHist (readRevObs gcfg (stateGetAt gcfg ss)) n
      ss ++ [revGameNext gcfg s (sA n hist) (sB n hist)]

/-- Shared physical state at tick `t` along the rollout of `(sA, sB)`. -/
def revHistState (gcfg : RevGameCfg) (sA sB : RevHistStrat) (t : Nat) : RevGameState :=
  stateGetAt gcfg (revHistStates gcfg sA sB t) t

/-- Delayed observation history seen by both players at tick `t` along `(sA, sB)`. -/
def revHistObs (gcfg : RevGameCfg) (sA sB : RevHistStrat) (t : Nat) : List (Option RevObs) :=
  obsHist (readRevObs gcfg (revHistState gcfg sA sB)) t

/-- Action chosen by `pA` at tick `t` along `(sA, sB)`. -/
def revHistActA (gcfg : RevGameCfg) (sA sB : RevHistStrat) (t : Nat) : RevPlayAct :=
  sA t (revHistObs gcfg sA sB t)

/-- Action chosen by `pB` at tick `t` along `(sA, sB)`. -/
def revHistActB (gcfg : RevGameCfg) (sA sB : RevHistStrat) (t : Nat) : RevPlayAct :=
  sB t (revHistObs gcfg sA sB t)

theorem revHistStatesLen (gcfg : RevGameCfg) (sA sB : RevHistStrat) :
    ∀ n : Nat, (revHistStates gcfg sA sB n).length = n + 1
  | 0 => rfl
  | n + 1 =>
      (revLengthAppend _ _).trans (congrArg (· + 1) (revHistStatesLen gcfg sA sB n))

theorem revHistStatesPrefixStable (gcfg : RevGameCfg) (sA sB : RevHistStrat) :
    ∀ n k : Nat, k ≤ n →
      stateGetAt gcfg (revHistStates gcfg sA sB n) k = revHistState gcfg sA sB k
  | 0, k, hk => by
      cases Nat.eq_zero_of_le_zero hk
      rfl
  | n + 1, k, hk =>
      match Nat.eq_or_lt_of_le hk with
      | .inl hEq => by subst hEq; rfl
      | .inr hLt =>
          have hLen : k < (revHistStates gcfg sA sB n).length := by
            rw [revHistStatesLen]; exact hLt
          (stateGetAtAppendLt gcfg _ _ k hLen).trans
            (revHistStatesPrefixStable gcfg sA sB n k (Nat.le_of_lt_succ hLt))

theorem revHistStateZero (gcfg : RevGameCfg) (sA sB : RevHistStrat) :
    revHistState gcfg sA sB 0 = initGameState gcfg := rfl

theorem revHistStateSucc (gcfg : RevGameCfg) (sA sB : RevHistStrat) (t : Nat) :
    revHistState gcfg sA sB (t + 1) =
      revGameNext gcfg (revHistState gcfg sA sB t)
        (revHistActA gcfg sA sB t) (revHistActB gcfg sA sB t) := by
  have hLen := revHistStatesLen gcfg sA sB t
  have hStep : revHistState gcfg sA sB (t + 1) =
      revGameNext gcfg (stateGetAt gcfg (revHistStates gcfg sA sB t) t)
        (sA t (obsHist (readRevObs gcfg (stateGetAt gcfg (revHistStates gcfg sA sB t))) t))
        (sB t (obsHist (readRevObs gcfg (stateGetAt gcfg (revHistStates gcfg sA sB t))) t)) := by
    let ss := revHistStates gcfg sA sB t
    let nxt := revGameNext gcfg (stateGetAt gcfg ss t)
      (sA t (obsHist (readRevObs gcfg (stateGetAt gcfg ss)) t))
      (sB t (obsHist (readRevObs gcfg (stateGetAt gcfg ss)) t))
    have h := stateGetAtAppendEq gcfg ss nxt
    rw [show ss.length = t + 1 from hLen] at h
    exact h
  rw [hStep]
  have hObs : obsHist (readRevObs gcfg (stateGetAt gcfg (revHistStates gcfg sA sB t))) t =
      revHistObs gcfg sA sB t := by
    refine streamPrefixEqOfAgree fun u hu => ?_
    unfold readRevObs
    match Nat.decLt 0 gcfg.tau, Nat.decLe gcfg.tau u with
    | isTrue hP, isTrue hL =>
      rw [if_pos ⟨hP, hL⟩, if_pos ⟨hP, hL⟩]
      have hLe : u - gcfg.tau ≤ t := Nat.le_trans (Nat.sub_le u gcfg.tau) hu
      rw [revHistStatesPrefixStable gcfg sA sB t (u - gcfg.tau) hLe]
    | isFalse hNP, _ =>
      rw [if_neg (fun h => hNP h.1), if_neg (fun h => hNP h.1)]
    | _, isFalse hNL =>
      rw [if_neg (fun h => hNL h.2), if_neg (fun h => hNL h.2)]
  rw [hObs]
  rfl

/-- Causal prefix independence on the delayed observation stream: if two rollouts agree on
all physical states `< m`, then their delayed observation histories agree on all ticks
`< m + gcfg.tau`. -/
theorem revHistPrefixIndep (gcfg : RevGameCfg) (sA₁ sB₁ sA₂ sB₂ : RevHistStrat) (m : Nat)
    (hAgree : ∀ k, k < m → revHistState gcfg sA₁ sB₁ k = revHistState gcfg sA₂ sB₂ k) :
    ∀ t, t < m + gcfg.tau →
      revHistObs gcfg sA₁ sB₁ t = revHistObs gcfg sA₂ sB₂ t := by
  intro t ht
  refine streamPrefixEqOfAgree fun u hu => ?_
  unfold readRevObs
  by_cases hLag : 0 < gcfg.tau ∧ gcfg.tau ≤ u
  · rw [if_pos hLag, if_pos hLag]
    have hUM : u - gcfg.tau < m := by
      have h1 : (u - gcfg.tau) + gcfg.tau = u := subAddCancel hLag.2
      have h2 : (u - gcfg.tau) + gcfg.tau < m + gcfg.tau :=
        h1.symm ▸ Nat.lt_of_le_of_lt hu ht
      exact Nat.lt_of_add_lt_add_right h2
    rw [hAgree (u - gcfg.tau) hUM]
  · rw [if_neg hLag, if_neg hLag]

/-- Cumulative real `stagePayoff` sum over ticks `0 .. k - 1`. -/
def revHistPayoffSum (gcfg : RevGameCfg) (sA sB : RevHistStrat) (p : RevPlayer) : Nat → Int
  | 0 => 0
  | k + 1 =>
      revHistPayoffSum gcfg sA sB p k +
      stagePayoff gcfg (revHistState gcfg sA sB k) p
        (revHistActA gcfg sA sB k) (revHistActB gcfg sA sB k)

/-- Bare finite-horizon cumulative payoff over ticks `t = 0 .. H - 1`. -/
def revHistPayoff (gcfg : RevGameCfg) (H : Nat) (prof : RevPlayer → RevHistStrat)
    (p : RevPlayer) : Int :=
  revHistPayoffSum gcfg (prof .pA) (prof .pB) p H

theorem revHistPayoffExt (gcfg : RevGameCfg) (H : Nat) (p : RevPlayer)
    (a b : RevPlayer → RevHistStrat) (h : ∀ j, a j = b j) :
    revHistPayoff gcfg H a p = revHistPayoff gcfg H b p := by
  unfold revHistPayoff
  rw [h .pA, h .pB]

/-- Bare finite-horizon two-player game over ALL unrestricted `RevHistStrat`. -/
def revHistGame (gcfg : RevGameCfg) (H : Nat) :
    StrategicGame RevPlayer (fun _ => RevHistStrat) (RevPlayer → Int) :=
  intPayoffGame (fun p prof => revHistPayoff gcfg H prof p)
    (fun p a b h => revHistPayoffExt gcfg H p a b h)

/-- Cumulative payoff over active window `0 .. H - 1` plus symmetric post-horizon settlement
tail `H .. H + tail - 1` on the exact same `revGameNext` and `stagePayoff`. -/
def revHistSettlePayoff (gcfg : RevGameCfg) (H tail : Nat)
    (prof : RevPlayer → RevHistStrat) (p : RevPlayer) : Int :=
  revHistPayoffSum gcfg (settleNoDefect H (prof .pA)) (settleNoDefect H (prof .pB)) p (H + tail)

theorem revHistSettlePayoffExt (gcfg : RevGameCfg) (H tail : Nat) (p : RevPlayer)
    (a b : RevPlayer → RevHistStrat) (h : ∀ j, a j = b j) :
    revHistSettlePayoff gcfg H tail a p = revHistSettlePayoff gcfg H tail b p := by
  unfold revHistSettlePayoff
  rw [h .pA, h .pB]

/-- Symmetric post-horizon settlement two-player game over ALL unrestricted `RevHistStrat`. -/
def revHistSettleGame (gcfg : RevGameCfg) (H tail : Nat) :
    StrategicGame RevPlayer (fun _ => RevHistStrat) (RevPlayer → Int) :=
  intPayoffGame (fun p prof => revHistSettlePayoff gcfg H tail prof p)
    (fun p a b h => revHistSettlePayoffExt gcfg H tail p a b h)

/-! ### Constructive Helpers for `revGameNext`, `sawTrigger`, Symmetry & Payoff Bounds -/

private theorem ofNatAdd (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem revGameNextReserve (gcfg : RevGameCfg) (s : RevGameState) (aA aB : RevPlayAct) :
    (revGameNext gcfg s aA aB).reserve =
      nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB) := by
  unfold revGameNext
  cases s.activeDefect with
  | true =>
    change (if ((aA.isReverse || aB.isReverse) && decide (gcfg.tau ≤ s.lag) && !(aA.isDefect || aB.isDefect)) = true
            then ({ reserve := nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB),
                    lag := 0, activeDefect := false, cycles := s.cycles + 1 } : RevGameState)
            else { reserve := nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB),
                   lag := s.lag + 1, activeDefect := true, cycles := s.cycles }).reserve = _
    cases ((aA.isReverse || aB.isReverse) && decide (gcfg.tau ≤ s.lag) && !(aA.isDefect || aB.isDefect)) <;> rfl
  | false =>
    change (if (aA.isDefect || aB.isDefect || (aA.isRetal || aB.isRetal)) = true
            then ({ reserve := nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB),
                    lag := 1, activeDefect := true, cycles := s.cycles } : RevGameState)
            else { reserve := nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB),
                   lag := 0, activeDefect := false, cycles := s.cycles }).reserve = _
    cases (aA.isDefect || aB.isDefect || (aA.isRetal || aB.isRetal)) <;> rfl

private theorem iAddZero (a : Int) : a + 0 = a := by
  rw [intAddComm, intZeroAdd]

private theorem iSubZero (a : Int) : a - 0 = a := by
  rw [Int.sub_eq_add_neg]; exact iAddZero a

private theorem iAddLeftComm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← intAddAssoc, intAddComm a b, intAddAssoc]

private theorem iAddRightComm (a b c : Int) : (a + b) + c = (a + c) + b := by
  rw [intAddAssoc, intAddComm b c, ← intAddAssoc]

private theorem iAddSubAssoc (a b c : Int) : a + (b - c) = (a + b) - c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, intAddAssoc]

private theorem iNonNegAdd {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a + b) :=
  match a, b, ha, hb with
  | .ofNat m, .ofNat n, .mk _, .mk _ => .mk (m + n)

private theorem iSubSelf (a : Int) : a - a = 0 := by
  rw [Int.sub_eq_add_neg, intAddRightNeg]

private theorem iLeRefl (a : Int) : a ≤ a := by
  change Int.NonNeg (a - a)
  rw [iSubSelf]; exact .mk 0

private theorem iLeOfEq {a b : Int} (h : a = b) : a ≤ b := h ▸ iLeRefl a

private theorem iSubAddSub (a b c : Int) : (c - b) + (b - a) = c - a := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      intAddAssoc, ← intAddAssoc (-b) b (-a), intAddComm (-b) b,
      intAddRightNeg, intZeroAdd]

private theorem iLeTrans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  change Int.NonNeg (c - a)
  rw [← iSubAddSub a b c]
  exact iNonNegAdd h2 h1

private theorem iNotLtOfGe {a b : Int} (h : b ≤ a) : ¬ a < b := by
  intro hLt
  have h1 : Int.NonNeg (b - (a + 1)) := hLt
  have h2 : Int.NonNeg (a - b) := h
  have hSum : Int.NonNeg ((b - (a + 1)) + (a - b)) := iNonNegAdd h1 h2
  have hEq : (b - (a + 1)) + (a - b) = Int.negSucc 0 := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd a 1,
        intAddComm b (-a + -1),
        intAddAssoc, iAddLeftComm b a (-b), intAddRightNeg, iAddZero,
        intAddAssoc (-a) (-1) a,
        intAddComm (-1) a, ← intAddAssoc (-a) a (-1),
        intAddComm (-a) a, intAddRightNeg, intZeroAdd]
    rfl
  rw [hEq] at hSum
  cases hSum

private theorem iOfNatLe {m n : Nat} (h : m ≤ n) : Int.ofNat m ≤ Int.ofNat n := by
  have hSub : Int.ofNat n - Int.ofNat m = Int.subNatNat n m := by
    rw [Int.sub_eq_add_neg]
    have h1 : Int.ofNat n = Int.subNatNat n 0 := (subNatNatOfGe (Nat.zero_le n)).symm
    have h2 : -(Int.ofNat m) = Int.subNatNat 0 m := by
      rw [← subNatNatNeg m 0, subNatNatOfGe (Nat.zero_le m)]; rfl
    rw [h1, h2, subNatNatAdd, Nat.add_zero, Nat.zero_add]
  change Int.NonNeg (Int.ofNat n - Int.ofNat m)
  rw [hSub, subNatNatOfGe h]
  exact .mk (n - m)

private theorem iOfNatLt {m n : Nat} (h : m < n) : Int.ofNat m < Int.ofNat n :=
  iOfNatLe h

private theorem iAddSubEq (a b c d : Int) : (b + d) - (a + c) = (b - a) + (d - c) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd,
      intAddAssoc, iAddLeftComm d (-a) (-c), ← intAddAssoc]

private theorem iAddLeAdd {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change Int.NonNeg ((b + d) - (a + c))
  rw [iAddSubEq]
  exact iNonNegAdd h1 h2

private theorem iAddLeAddLeft {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b :=
  iAddLeAdd (iLeRefl c) h

private theorem iAddLeAddRight {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c :=
  iAddLeAdd h (iLeRefl c)

private theorem iSubLeSubRight {a b : Int} (h : a ≤ b) (c : Int) : a - c ≤ b - c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact iAddLeAddRight h (-c)

private theorem iSubNonposOfLe {a b : Int} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := iSubLeSubRight h b
  rw [iSubSelf] at h1
  exact h1

private theorem iLeAddOfNonnegRight {a b : Int} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := iAddLeAddLeft hb a
  rw [iAddZero] at h
  exact h

private theorem iLtAddOfPosRight (a : Int) {b : Int} (hb : 0 < b) : a < a + b := by
  change a + 1 ≤ a + b
  have hb' : 1 ≤ b := by
    have h0 := hb
    change 0 + 1 ≤ b at h0
    rw [intZeroAdd] at h0
    exact h0
  exact iAddLeAddLeft hb' a

private theorem intSubLeSelf (a b : Int) (hb : 0 ≤ b) : a - b ≤ a := by
  change Int.NonNeg (a - (a - b))
  have hEq : a - (a - b) = b := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd,
        show -(-b) = b from by cases b with | ofNat n => cases n <;> rfl | negSucc _ => rfl,
        ← intAddAssoc, intAddRightNeg, intZeroAdd]
  rw [hEq]
  have hb' := hb
  change Int.NonNeg (b - 0) at hb'
  rw [iSubZero] at hb'
  exact hb'

private theorem revGameNextComm (gcfg : RevGameCfg) (s : RevGameState) (aA aB : RevPlayAct) :
    revGameNext gcfg s aA aB = revGameNext gcfg s aB aA := by
  unfold revGameNext
  rw [Nat.add_comm (actDrain gcfg aA) (actDrain gcfg aB),
      Bool.or_comm aA.isDefect aB.isDefect,
      Bool.or_comm aA.isRetal aB.isRetal,
      Bool.or_comm aA.isReverse aB.isReverse]

private theorem stagePayoffSwap (gcfg : RevGameCfg) (s : RevGameState)
    (aA aB : RevPlayAct) :
    stagePayoff gcfg s .pA aA aB = stagePayoff gcfg s .pB aB aA := by
  unfold stagePayoff
  rw [Nat.add_comm (actDrain gcfg aA) (actDrain gcfg aB)]

private theorem revHistStateSwap (gcfg : RevGameCfg) (sA sB : RevHistStrat) (t : Nat) :
    revHistState gcfg sA sB t = revHistState gcfg sB sA t := by
  have hAll : ∀ n k : Nat, k ≤ n → revHistState gcfg sA sB k = revHistState gcfg sB sA k := by
    intro n
    induction n with
    | zero => intro k hk; cases Nat.eq_zero_of_le_zero hk; rfl
    | succ n ih =>
      intro k hk
      match Nat.eq_or_lt_of_le hk with
      | .inr hLt => exact ih k (Nat.le_of_lt_succ hLt)
      | .inl hEq =>
        subst hEq
        have hObs : revHistObs gcfg sA sB n = revHistObs gcfg sB sA n :=
          revHistPrefixIndep gcfg sA sB sB sA (n + 1)
            (fun j hj => ih j (Nat.le_of_lt_succ hj)) n
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ _))
        rw [revHistStateSucc, revHistStateSucc, ih n (Nat.le_refl n)]
        unfold revHistActA revHistActB
        rw [hObs]
        exact revGameNextComm gcfg _ _ _
  exact hAll t t (Nat.le_refl t)

private theorem revHistObsSwap (gcfg : RevGameCfg) (sA sB : RevHistStrat) (t : Nat) :
    revHistObs gcfg sA sB t = revHistObs gcfg sB sA t :=
  revHistPrefixIndep gcfg sA sB sB sA (t + 1)
    (fun k _ => revHistStateSwap gcfg sA sB k) t
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_add_right _ _))

private theorem revHistPayoffSumSwap (gcfg : RevGameCfg) (sA sB : RevHistStrat) :
    ∀ k : Nat, revHistPayoffSum gcfg sA sB .pA k = revHistPayoffSum gcfg sB sA .pB k
  | 0 => rfl
  | k + 1 => by
      dsimp only [revHistPayoffSum]
      rw [revHistPayoffSumSwap gcfg sA sB k, revHistStateSwap gcfg sA sB k]
      have hAct : revHistActA gcfg sA sB k = revHistActB gcfg sB sA k := by
        unfold revHistActA revHistActB; rw [revHistObsSwap]
      have hAct' : revHistActB gcfg sA sB k = revHistActA gcfg sB sA k := by
        unfold revHistActA revHistActB; rw [revHistObsSwap]
      rw [hAct, hAct', stagePayoffSwap]

private theorem revHistStateExt (gcfg : RevGameCfg) {sA₁ sA₂ sB₁ sB₂ : RevHistStrat}
    (hA : ∀ t h, sA₁ t h = sA₂ t h) (hB : ∀ t h, sB₁ t h = sB₂ t h) (t : Nat) :
    revHistState gcfg sA₁ sB₁ t = revHistState gcfg sA₂ sB₂ t := by
  have hAll : ∀ n k : Nat, k ≤ n →
      revHistState gcfg sA₁ sB₁ k = revHistState gcfg sA₂ sB₂ k := by
    intro n
    induction n with
    | zero => intro k hk; cases Nat.eq_zero_of_le_zero hk; rfl
    | succ n ih =>
      intro k hk
      match Nat.eq_or_lt_of_le hk with
      | .inr hLt => exact ih k (Nat.le_of_lt_succ hLt)
      | .inl hEq =>
        subst hEq
        have hObs : revHistObs gcfg sA₁ sB₁ n = revHistObs gcfg sA₂ sB₂ n :=
          revHistPrefixIndep gcfg sA₁ sB₁ sA₂ sB₂ (n + 1)
            (fun j hj => ih j (Nat.le_of_lt_succ hj)) n
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ _))
        rw [revHistStateSucc, revHistStateSucc, ih n (Nat.le_refl n)]
        unfold revHistActA revHistActB
        rw [hObs, hA, hB]
  exact hAll t t (Nat.le_refl t)

private theorem revHistPayoffSumExt (gcfg : RevGameCfg) {sA₁ sA₂ sB₁ sB₂ : RevHistStrat}
    (hA : ∀ t h, sA₁ t h = sA₂ t h) (hB : ∀ t h, sB₁ t h = sB₂ t h) (p : RevPlayer) :
    ∀ k : Nat, revHistPayoffSum gcfg sA₁ sB₁ p k = revHistPayoffSum gcfg sA₂ sB₂ p k
  | 0 => rfl
  | k + 1 => by
      dsimp only [revHistPayoffSum]
      have hObs : revHistObs gcfg sA₁ sB₁ k = revHistObs gcfg sA₂ sB₂ k :=
        revHistPrefixIndep gcfg sA₁ sB₁ sA₂ sB₂ (k + 1)
          (fun j _ => revHistStateExt gcfg hA hB j) k
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right _ _))
      rw [revHistPayoffSumExt gcfg hA hB p k, revHistStateExt gcfg hA hB k]
      unfold revHistActA revHistActB
      rw [hObs, hA, hB]

/-- `sawTrigger` returns `true` iff some `some o` in `hist` has `o.triggered = true`. -/
private theorem sawTriggerTrueIff : ∀ (hist : List (Option RevObs)),
    sawTrigger hist = true ↔ ∃ o, some o ∈ hist ∧ o.triggered = true
  | [] => ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => nomatch hm⟩
  | none :: rs =>
      ⟨fun h => let ⟨o, hm, ht⟩ := (sawTriggerTrueIff rs).mp h; ⟨o, .tail _ hm, ht⟩,
       fun ⟨o, hm, ht⟩ => by
         cases hm with
         | tail _ hTail => exact (sawTriggerTrueIff rs).mpr ⟨o, hTail, ht⟩⟩
  | some o0 :: rs =>
      ⟨fun h =>
         match h0 : o0.triggered with
         | true => ⟨o0, .head _, h0⟩
         | false =>
             let ⟨o, hm, ht⟩ := (sawTriggerTrueIff rs).mp (by
               change (o0.triggered || sawTrigger rs) = true at h
               rw [h0] at h
               exact h)
             ⟨o, .tail _ hm, ht⟩,
       fun ⟨o, hm, ht⟩ => by
         cases hm with
         | head =>
           change (o0.triggered || sawTrigger rs) = true
           rw [ht]; rfl
         | tail _ hTail =>
           change (o0.triggered || sawTrigger rs) = true
           rw [(sawTriggerTrueIff rs).mpr ⟨o, hTail, ht⟩]
           cases o0.triggered <;> rfl⟩

private theorem sawTriggerFalseIff (hist : List (Option RevObs)) :
    sawTrigger hist = false ↔ ∀ o, some o ∈ hist → o.triggered = false := by
  constructor
  · intro hF o hm
    cases hT : o.triggered with
    | false => rfl
    | true =>
      have h := (sawTriggerTrueIff hist).mpr ⟨o, hm, hT⟩
      rw [hF] at h
      exact Bool.noConfusion h
  · intro hAll
    cases hS : sawTrigger hist with
    | false => rfl
    | true =>
      obtain ⟨o, hm, ht⟩ := (sawTriggerTrueIff hist).mp hS
      rw [hAll o hm] at ht
      exact Bool.noConfusion ht

private theorem memObsHistIff {f : Nat → Option RevObs} {t : Nat} {x : Option RevObs} :
    x ∈ obsHist f t ↔ ∃ u, u ≤ t ∧ f u = x := by
  unfold obsHist streamPrefix
  constructor
  · intro hm
    obtain ⟨u, hu, heq⟩ := memMapIff.mp hm
    refine ⟨u, ?_, heq⟩
    have hlt : u < t + 1 := by
      have h := betweenOfMemSteps hu
      rw [Nat.zero_add] at h
      exact h.2
    exact Nat.le_of_lt_succ hlt
  · intro ⟨u, hle, heq⟩
    refine memMapIff.mpr ⟨u, ?_, heq⟩
    refine memStepsOfBetween (t + 1) 0 u (Nat.zero_le u) ?_
    rw [Nat.zero_add]
    exact Nat.lt_succ_of_le hle

private theorem nextGameReserveLeCap (gcfg : RevGameCfg) {r : Nat} (hCap : r ≤ gcfg.cap)
    (d : Nat) : nextGameReserve gcfg r d ≤ gcfg.cap := by
  unfold nextGameReserve
  match Nat.decLe gcfg.floor (r - d) with
  | isTrue hOk => rw [if_pos hOk]; exact natMinLeLeft gcfg.cap _
  | isFalse hBad => rw [if_neg hBad]; exact Nat.le_trans (Nat.sub_le r d) hCap

private theorem nextGameReserveBelowFloor (gcfg : RevGameCfg) {r : Nat}
    (hBelow : r < gcfg.floor) (d : Nat) :
    nextGameReserve gcfg r d = r - d ∧ nextGameReserve gcfg r d < gcfg.floor := by
  have hBad : ¬ gcfg.floor ≤ r - d :=
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.sub_le r d) hBelow)
  have hEq : nextGameReserve gcfg r d = r - d := by
    unfold nextGameReserve; exact iteNeg' hBad
  exact ⟨hEq, hEq ▸ Nat.lt_of_le_of_lt (Nat.sub_le r d) hBelow⟩

private theorem nextGameReserveOverdrainBound (gcfg : RevGameCfg)
    (hFloorPos : 0 < gcfg.floor) {d : Nat} (hOver : gcfg.regen < d) (r : Nat) :
    nextGameReserve gcfg r d ≤ r - (d - gcfg.regen) := by
  unfold nextGameReserve
  match Nat.decLe gcfg.floor (r - d) with
  | isTrue hOk =>
    rw [if_pos hOk]
    have hSum : gcfg.floor + d ≤ r := (positiveFloor hFloorPos).mp hOk
    have hGe : d ≤ r := leOfAddLeLeft hSum
    have hCancel : ((r - d) + gcfg.regen) + (d - gcfg.regen) = r := by
      calc ((r - d) + gcfg.regen) + (d - gcfg.regen)
          = (r - d) + (gcfg.regen + (d - gcfg.regen)) := Nat.add_assoc _ _ _
        _ = (r - d) + d := congrArg ((r - d) + ·) (addSubOfLe (Nat.le_of_lt hOver))
        _ = r := subAddCancel hGe
    have hSubLe : d - gcfg.regen ≤ r := Nat.le_trans (Nat.sub_le d gcfg.regen) hGe
    have hEq : (r - d) + gcfg.regen = r - (d - gcfg.regen) :=
      addRightCancel (d - gcfg.regen) (hCancel.trans (subAddCancel hSubLe).symm)
    exact Nat.le_trans (natMinLeRight gcfg.cap _) (hEq ▸ Nat.le_refl _)
  | isFalse hBad =>
    rw [if_neg hBad]
    exact subAntitone r (Nat.sub_le d gcfg.regen)

private theorem nextGameReserveMonoZero (gcfg : RevGameCfg) {r : Nat}
    (hFloor : gcfg.floor ≤ r) (hCap : r ≤ gcfg.cap) :
    r ≤ nextGameReserve gcfg r 0 ∧ nextGameReserve gcfg r 0 ≤ gcfg.cap := by
  have hEq : nextGameReserve gcfg r 0 = natMin gcfg.cap (r + gcfg.regen) := by
    unfold nextGameReserve; rw [Nat.sub_zero, itePos' hFloor]
  rw [hEq]
  exact ⟨leNatMin hCap (Nat.le_add_right r gcfg.regen), natMinLeLeft gcfg.cap _⟩

private theorem nextGameReserveCoopEq (gcfg : RevGameCfg) (hFC : gcfg.floor ≤ gcfg.cap) :
    nextGameReserve gcfg gcfg.cap 0 = gcfg.cap :=
  nextGameReserveSelfCoop gcfg hFC

private theorem nextGameReserveDrainStep (gcfg : RevGameCfg)
    (hFD : gcfg.floor + gcfg.drain ≤ gcfg.cap) :
    gcfg.floor ≤ nextGameReserve gcfg gcfg.cap gcfg.drain ∧
    nextGameReserve gcfg gcfg.cap gcfg.drain ≤ gcfg.cap ∧
    gcfg.cap - nextGameReserve gcfg gcfg.cap gcfg.drain ≤ gcfg.drain - gcfg.regen := by
  have hSubOk : gcfg.floor ≤ gcfg.cap - gcfg.drain :=
    leSubOfAddLe (Nat.add_comm gcfg.floor gcfg.drain ▸ hFD)
  have hDrainLe : gcfg.drain ≤ gcfg.cap := leOfAddLeLeft hFD
  have hEq : nextGameReserve gcfg gcfg.cap gcfg.drain =
      natMin gcfg.cap ((gcfg.cap - gcfg.drain) + gcfg.regen) := by
    unfold nextGameReserve; exact itePos' hSubOk
  have hGeFloor : gcfg.floor ≤ nextGameReserve gcfg gcfg.cap gcfg.drain :=
    hEq ▸ leNatMin (Nat.le_trans (leOfAddLeRight hFD) (Nat.le_refl _))
      (Nat.le_trans hSubOk (Nat.le_add_right _ _))
  have hLeCap : nextGameReserve gcfg gcfg.cap gcfg.drain ≤ gcfg.cap :=
    hEq ▸ natMinLeLeft gcfg.cap _
  have hDrop : gcfg.cap - nextGameReserve gcfg gcfg.cap gcfg.drain ≤ gcfg.drain - gcfg.regen := by
    match Nat.lt_or_ge gcfg.regen gcfg.drain with
    | .inr hSust =>
      have hGrow : gcfg.cap ≤ (gcfg.cap - gcfg.drain) + gcfg.regen :=
        calc gcfg.cap = (gcfg.cap - gcfg.drain) + gcfg.drain := (subAddCancel hDrainLe).symm
          _ ≤ (gcfg.cap - gcfg.drain) + gcfg.regen := Nat.add_le_add_left hSust _
      have hPin : nextGameReserve gcfg gcfg.cap gcfg.drain = gcfg.cap :=
        hEq ▸ natMinEqLeft hGrow
      rw [hPin, subEqZeroOfLe (Nat.le_refl gcfg.cap)]
      exact Nat.zero_le _
    | .inl hOver =>
      have hLe : (gcfg.cap - gcfg.drain) + gcfg.regen ≤ gcfg.cap := by
        have h1 : (gcfg.cap - gcfg.drain) + gcfg.regen ≤ (gcfg.cap - gcfg.drain) + gcfg.drain :=
          Nat.add_le_add_left (Nat.le_of_lt hOver) _
        exact Nat.le_trans h1 (Nat.le_of_eq (subAddCancel hDrainLe))
      have hVal : nextGameReserve gcfg gcfg.cap gcfg.drain =
          (gcfg.cap - gcfg.drain) + gcfg.regen :=
        hEq ▸ natMinEqRight hLe
      rw [hVal]
      have hAdd : ((gcfg.cap - gcfg.drain) + gcfg.regen) + (gcfg.drain - gcfg.regen) = gcfg.cap := by
        calc ((gcfg.cap - gcfg.drain) + gcfg.regen) + (gcfg.drain - gcfg.regen)
            = (gcfg.cap - gcfg.drain) + (gcfg.regen + (gcfg.drain - gcfg.regen)) :=
              Nat.add_assoc _ _ _
          _ = (gcfg.cap - gcfg.drain) + gcfg.drain :=
              congrArg ((gcfg.cap - gcfg.drain) + ·) (addSubOfLe (Nat.le_of_lt hOver))
          _ = gcfg.cap := subAddCancel hDrainLe
      have hDropEq : gcfg.cap - ((gcfg.cap - gcfg.drain) + gcfg.regen) =
          gcfg.drain - gcfg.regen := by
        have hSub : ((gcfg.cap - gcfg.drain) + gcfg.regen) + (gcfg.drain - gcfg.regen) -
            ((gcfg.cap - gcfg.drain) + gcfg.regen) = gcfg.drain - gcfg.regen :=
          addSubCancelLeft ((gcfg.cap - gcfg.drain) + gcfg.regen) (gcfg.drain - gcfg.regen)
        exact (congrArg (· - ((gcfg.cap - gcfg.drain) + gcfg.regen)) hAdd.symm).trans hSub
      exact Nat.le_of_eq hDropEq
  exact ⟨hGeFloor, hLeCap, hDrop⟩

private theorem revHistReserveLeCap (gcfg : RevGameCfg) (sA sB : RevHistStrat) :
    ∀ t : Nat, (revHistState gcfg sA sB t).reserve ≤ gcfg.cap
  | 0 => Nat.le_refl gcfg.cap
  | t + 1 => by
      rw [revHistStateSucc, revGameNextReserve]
      exact nextGameReserveLeCap gcfg (revHistReserveLeCap gcfg sA sB t) _

private theorem revHistReserveBelowPersists (gcfg : RevGameCfg) (sA sB : RevHistStrat)
    {t : Nat} (hB : (revHistState gcfg sA sB t).reserve < gcfg.floor) :
    ∀ k : Nat, (revHistState gcfg sA sB (t + k)).reserve < gcfg.floor
  | 0 => hB
  | k + 1 => by
      rw [Nat.add_succ, revHistStateSucc, revGameNextReserve]
      exact (nextGameReserveBelowFloor gcfg
        (revHistReserveBelowPersists gcfg sA sB hB k) _).2

private theorem revHistCoopAllAtCap (gcfg : RevGameCfg) (hFC : gcfg.floor ≤ gcfg.cap)
    (hTrigPos : 0 < gcfg.triggerDrop) :
    ∀ t : Nat,
      revHistState gcfg coopRecipHist coopRecipHist t = initGameState gcfg ∧
      revHistActA gcfg coopRecipHist coopRecipHist t = .coop ∧
      revHistActB gcfg coopRecipHist coopRecipHist t = .coop := by
  have hMain : ∀ n : Nat,
      (∀ t, t ≤ n → revHistState gcfg coopRecipHist coopRecipHist t = initGameState gcfg) ∧
      (∀ t, t ≤ n → sawTrigger (revHistObs gcfg coopRecipHist coopRecipHist t) = false) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun t ht => by cases Nat.eq_zero_of_le_zero ht; rfl, fun t ht => ?_⟩
      cases Nat.eq_zero_of_le_zero ht
      refine (sawTriggerFalseIff _).mpr fun o hm => ?_
      obtain ⟨u, hu, heq⟩ := memObsHistIff.mp hm
      cases Nat.eq_zero_of_le_zero hu
      unfold readRevObs at heq
      by_cases hLag : 0 < gcfg.tau ∧ gcfg.tau ≤ 0
      · exact absurd (Nat.lt_of_lt_of_le hLag.1 hLag.2) (Nat.lt_irrefl 0)
      · rw [if_neg hLag] at heq; nomatch heq
    | succ k ih =>
      have hSaw : ∀ t, t ≤ k + 1 →
          sawTrigger (revHistObs gcfg coopRecipHist coopRecipHist t) = false := by
        intro t ht
        refine (sawTriggerFalseIff _).mpr fun o hm => ?_
        obtain ⟨u, hu, heq⟩ := memObsHistIff.mp hm
        unfold readRevObs at heq
        by_cases hLag : 0 < gcfg.tau ∧ gcfg.tau ≤ u
        · rw [if_pos hLag] at heq
          have hSubLe : u - gcfg.tau ≤ k := by
            have h1 : (u - gcfg.tau) + gcfg.tau = u := subAddCancel hLag.2
            have h2 : (u - gcfg.tau) + gcfg.tau ≤ k + gcfg.tau :=
              h1.symm ▸ Nat.le_trans (Nat.le_trans hu ht)
                (Nat.add_le_add_left hLag.1 k)
            exact leOfAddLeAddRight gcfg.tau h2
          have hSt := ih.1 (u - gcfg.tau) hSubLe
          rw [hSt] at heq
          have hoEq : o = { reserve := gcfg.cap,
                            triggered := decide (gcfg.triggerDrop ≤ gcfg.cap - gcfg.cap) } :=
            Option.some.inj heq.symm
          rw [hoEq]
          exact decide_eq_false (by
            rw [subEqZeroOfLe (Nat.le_refl gcfg.cap)]
            exact Nat.not_le_of_gt hTrigPos)
        · rw [if_neg hLag] at heq; nomatch heq
      have hSt : ∀ t, t ≤ k + 1 →
          revHistState gcfg coopRecipHist coopRecipHist t = initGameState gcfg := by
        intro t ht
        match Nat.eq_or_lt_of_le ht with
        | .inr hLt => exact ih.1 t (Nat.le_of_lt_succ hLt)
        | .inl hEq =>
          subst hEq
          have hAK : revHistActA gcfg coopRecipHist coopRecipHist k = .coop := by
            change (if sawTrigger (revHistObs gcfg coopRecipHist coopRecipHist k) = true
                    then RevPlayAct.retaliate else RevPlayAct.coop) = RevPlayAct.coop
            rw [hSaw k (Nat.le_succ k)]; rfl
          have hBK : revHistActB gcfg coopRecipHist coopRecipHist k = .coop := by
            change (if sawTrigger (revHistObs gcfg coopRecipHist coopRecipHist k) = true
                    then RevPlayAct.retaliate else RevPlayAct.coop) = RevPlayAct.coop
            rw [hSaw k (Nat.le_succ k)]; rfl
          rw [revHistStateSucc, ih.1 k (Nat.le_refl k), hAK, hBK]
          exact congrArg
            (fun x => ({ reserve := x, lag := 0, activeDefect := false, cycles := 0 } : RevGameState))
            (nextGameReserveCoopEq gcfg hFC)
      exact ⟨hSt, hSaw⟩
  intro t
  have ⟨hSt, hSaw⟩ := hMain t
  refine ⟨hSt t (Nat.le_refl t), ?_, ?_⟩
  · change (if sawTrigger (revHistObs gcfg coopRecipHist coopRecipHist t) = true
            then RevPlayAct.retaliate else RevPlayAct.coop) = RevPlayAct.coop
    rw [hSaw t (Nat.le_refl t)]; rfl
  · change (if sawTrigger (revHistObs gcfg coopRecipHist coopRecipHist t) = true
            then RevPlayAct.retaliate else RevPlayAct.coop) = RevPlayAct.coop
    rw [hSaw t (Nat.le_refl t)]; rfl

private theorem stagePayoffCoopAtCap (gcfg : RevGameCfg) (hFC : gcfg.floor ≤ gcfg.cap)
    (p : RevPlayer) :
    stagePayoff gcfg (initGameState gcfg) p .coop .coop =
      Int.ofNat (gcfg.lamDen * gcfg.piHost) := by
  unfold stagePayoff initGameState
  rw [show actDrain gcfg .coop + actDrain gcfg .coop = 0 from rfl,
      nextGameReserveCoopEq gcfg hFC, itePos' hFC, iteNeg' (Nat.not_lt_of_ge hFC)]
  cases p with
  | pA =>
    change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) -
        Int.ofNat (gcfg.lamDen * (0 + 0)) - 0 = _
    rw [Nat.add_zero, Nat.mul_zero]
    exact (iSubZero _).trans (iSubZero _)
  | pB =>
    change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) -
        Int.ofNat (gcfg.lamDen * (0 + 0)) - 0 = _
    rw [Nat.add_zero, Nat.mul_zero]
    exact (iSubZero _).trans (iSubZero _)

private theorem revHistCoopPayoffSum (gcfg : RevGameCfg) (hFC : gcfg.floor ≤ gcfg.cap)
    (hTrigPos : 0 < gcfg.triggerDrop) (p : RevPlayer) :
    ∀ k : Nat, revHistPayoffSum gcfg coopRecipHist coopRecipHist p k =
      Int.ofNat (k * (gcfg.lamDen * gcfg.piHost))
  | 0 => by
      dsimp only [revHistPayoffSum]; rw [Nat.zero_mul]; rfl
  | k + 1 => by
      dsimp only [revHistPayoffSum]
      have ⟨hSt, hA, hB⟩ := revHistCoopAllAtCap gcfg hFC hTrigPos k
      rw [revHistCoopPayoffSum gcfg hFC hTrigPos p k, hSt, hA, hB,
          stagePayoffCoopAtCap gcfg hFC p, ← ofNatAdd, Nat.succ_mul]

/-- Constructive upper bounds on `stagePayoff`. -/
private theorem stagePayoffNonDefectLe (gcfg : RevGameCfg) (s : RevGameState) (p : RevPlayer)
    (aA aB : RevPlayAct)
    (hNotDef : (match p with | .pA => aA | .pB => aB).isDefect = false) :
    stagePayoff gcfg s p aA aB ≤ Int.ofNat (gcfg.lamDen * gcfg.piHost) := by
  unfold stagePayoff
  match Nat.decLe gcfg.floor s.reserve with
  | isFalse hBad =>
    rw [if_neg hBad]
    exact iOfNatLe (Nat.zero_le _)
  | isTrue hOk =>
    rw [if_pos hOk, hNotDef]
    dsimp only
    have hCostNn : (0 : Int) ≤ Int.ofNat (gcfg.lamDen *
        ((if (match p with | .pA => aA | .pB => aB).isRetal then gcfg.retalCost else 0) +
         (if (match p with | .pA => aA | .pB => aB).isReverse then gcfg.revCost else 0))) :=
      iOfNatLe (Nat.zero_le _)
    have hPenNn : (0 : Int) ≤
        if nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB) < gcfg.floor
        then Int.ofNat (gcfg.lamNum * gcfg.collapseLoss) else 0 :=
      match Nat.decLt (nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB)) gcfg.floor with
      | isTrue h => by rw [if_pos h]; exact iOfNatLe (Nat.zero_le _)
      | isFalse h => by rw [if_neg h]; exact iLeRefl 0
    have hGainEq : Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) =
        Int.ofNat (gcfg.lamDen * gcfg.piHost) := by rw [Nat.add_zero]
    change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) -
        Int.ofNat (gcfg.lamDen *
          ((if (match p with | .pA => aA | .pB => aB).isRetal then gcfg.retalCost else 0) +
           (if (match p with | .pA => aA | .pB => aB).isReverse then gcfg.revCost else 0))) -
        (if nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB) < gcfg.floor
         then Int.ofNat (gcfg.lamNum * gcfg.collapseLoss) else 0) ≤
      Int.ofNat (gcfg.lamDen * gcfg.piHost)
    rw [hGainEq]
    exact iLeTrans (intSubLeSelf _ _ hPenNn) (intSubLeSelf _ _ hCostNn)

private theorem stagePayoffGeneralLe (gcfg : RevGameCfg) (s : RevGameState) (p : RevPlayer)
    (aA aB : RevPlayAct) :
    stagePayoff gcfg s p aA aB ≤
      Int.ofNat (gcfg.lamDen * gcfg.piHost) + Int.ofNat (gcfg.lamDen * gcfg.piDefect) := by
  unfold stagePayoff
  match Nat.decLe gcfg.floor s.reserve with
  | isFalse hBad =>
    rw [if_neg hBad]
    exact iLeTrans (iOfNatLe (Nat.zero_le _))
      (iLeAddOfNonnegRight (iOfNatLe (Nat.zero_le _)))
  | isTrue hOk =>
    rw [if_pos hOk]
    have hGainLe : gcfg.piHost + (if (match p with | .pA => aA | .pB => aB).isDefect
        then gcfg.piDefect else 0) ≤ gcfg.piHost + gcfg.piDefect := by
      cases (match p with | .pA => aA | .pB => aB).isDefect with
      | false => exact Nat.le_add_right _ _
      | true => exact Nat.le_refl _
    have hMulLe : Int.ofNat (gcfg.lamDen * (gcfg.piHost +
        (if (match p with | .pA => aA | .pB => aB).isDefect then gcfg.piDefect else 0))) ≤
        Int.ofNat (gcfg.lamDen * gcfg.piHost) + Int.ofNat (gcfg.lamDen * gcfg.piDefect) := by
      rw [← ofNatAdd, ← Nat.mul_add]
      exact iOfNatLe (Nat.mul_le_mul_left gcfg.lamDen hGainLe)
    have hCostNn : (0 : Int) ≤ Int.ofNat (gcfg.lamDen *
        ((if (match p with | .pA => aA | .pB => aB).isRetal then gcfg.retalCost else 0) +
         (if (match p with | .pA => aA | .pB => aB).isReverse then gcfg.revCost else 0))) :=
      iOfNatLe (Nat.zero_le _)
    have hPenNn : (0 : Int) ≤
        if nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB) < gcfg.floor
        then Int.ofNat (gcfg.lamNum * gcfg.collapseLoss) else 0 :=
      match Nat.decLt (nextGameReserve gcfg s.reserve (actDrain gcfg aA + actDrain gcfg aB)) gcfg.floor with
      | isTrue h => by rw [if_pos h]; exact iOfNatLe (Nat.zero_le _)
      | isFalse h => by rw [if_neg h]; exact iLeRefl 0
    exact iLeTrans (intSubLeSelf _ _ hPenNn)
      (iLeTrans (intSubLeSelf _ _ hCostNn) hMulLe)

private theorem stagePayoffPostCollapse (gcfg : RevGameCfg) (s : RevGameState) (p : RevPlayer)
    (aA aB : RevPlayAct) (hBelow : s.reserve < gcfg.floor) :
    stagePayoff gcfg s p aA aB = 0 := by
  unfold stagePayoff
  exact iteNeg' (Nat.not_le_of_gt hBelow)

/-- Constructive bound: if `p` never defects on `0 .. k - 1`, total payoff is at most
`k * (lamDen * piHost)`. -/
private theorem payoffSumNoDefectLe (gcfg : RevGameCfg) (sA sB : RevHistStrat) (p : RevPlayer) :
    ∀ k : Nat,
      (∀ t, t < k →
        (match p with | .pA => revHistActA gcfg sA sB t | .pB => revHistActB gcfg sA sB t).isDefect = false) →
      revHistPayoffSum gcfg sA sB p k ≤ Int.ofNat (k * (gcfg.lamDen * gcfg.piHost))
  | 0, _ => by dsimp only [revHistPayoffSum]; rw [Nat.zero_mul]; exact iLeRefl 0
  | k + 1, hNo => by
      dsimp only [revHistPayoffSum]
      have hPrev := payoffSumNoDefectLe gcfg sA sB p k (fun t ht => hNo t (Nat.lt_succ_of_lt ht))
      have hCur := stagePayoffNonDefectLe gcfg (revHistState gcfg sA sB k) p
        (revHistActA gcfg sA sB k) (revHistActB gcfg sA sB k) (hNo k (Nat.lt_succ_self k))
      rw [Nat.succ_mul, ofNatAdd]
      exact iAddLeAdd hPrev hCur

private def decExistsLt (P : Nat → Prop) [DecidablePred P] :
    ∀ n : Nat, Decidable (∃ k, k < n ∧ P k)
  | 0 => isFalse (fun ⟨_, hk, _⟩ => Nat.not_lt_zero _ hk)
  | n + 1 =>
      match decExistsLt P n with
      | isTrue h => isTrue (let ⟨k, hk, hPk⟩ := h; ⟨k, Nat.lt_succ_of_lt hk, hPk⟩)
      | isFalse hNo =>
          match inferInstanceAs (Decidable (P n)) with
          | isTrue hPn => isTrue ⟨n, Nat.lt_succ_self n, hPn⟩
          | isFalse hNPn => isFalse (fun ⟨k, hk, hPk⟩ =>
              match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
              | .inl e => hNPn (e ▸ hPk)
              | .inr l => hNo ⟨k, l, hPk⟩)

/-- Constructive first-index finder over `Nat` for any decidable predicate. -/
private theorem existsFirstNat (P : Nat → Prop) [DecidablePred P] :
    ∀ n : Nat, (∃ k, k < n ∧ P k) → ∃ m, m < n ∧ P m ∧ ∀ j, j < m → ¬ P j
  | 0, ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
  | n + 1, hEx =>
      match decExistsLt P n with
      | isTrue hPrev =>
        let ⟨m, hm, hPm, hMin⟩ := existsFirstNat P n hPrev
        ⟨m, Nat.lt_succ_of_lt hm, hPm, hMin⟩
      | isFalse hPrev =>
        let ⟨k, hk, hPk⟩ := hEx
        have hEq : k = n :=
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
          | .inl e => e
          | .inr l => absurd ⟨k, l, hPk⟩ hPrev
        by
          subst hEq
          exact ⟨k, Nat.lt_succ_self k, hPk, fun j hj hPj => hPrev ⟨j, hj, hPj⟩⟩

/-- Helper: general tick-by-tick bound when no player defects before `m`, the reserve crosses
strictly below `floor` at tick `tc` (`m ≤ tc < N`), and `tc - m + 1 ≤ Dmax`. -/
private theorem payoffSumCrossingBound (gcfg : RevGameCfg) (sA sB : RevHistStrat) (p : RevPlayer)
    (m tc N : Nat) (hmLeTc : m ≤ tc) (hTcLtN : tc < N)
    (hNoDefBefore : ∀ t, t < m →
      (match p with | .pA => revHistActA gcfg sA sB t | .pB => revHistActB gcfg sA sB t).isDefect = false)
    (hAliveTc : gcfg.floor ≤ (revHistState gcfg sA sB tc).reserve)
    (hCollapseTc : (revHistState gcfg sA sB (tc + 1)).reserve < gcfg.floor) :
    revHistPayoffSum gcfg sA sB p N ≤
      Int.ofNat (N * (gcfg.lamDen * gcfg.piHost)) +
      Int.ofNat ((tc - m + 1) * (gcfg.lamDen * gcfg.piDefect)) -
      Int.ofNat (gcfg.lamNum * gcfg.collapseLoss) := by
  let h := gcfg.lamDen * gcfg.piHost
  let d := gcfg.lamDen * gcfg.piDefect
  let c := gcfg.lamNum * gcfg.collapseLoss
  have hPre : ∀ k, k ≤ m → revHistPayoffSum gcfg sA sB p k ≤ Int.ofNat (k * h) :=
    fun k hk => payoffSumNoDefectLe gcfg sA sB p k (fun t ht => hNoDefBefore t (Nat.lt_of_lt_of_le ht hk))
  have hMid : ∀ j : Nat, m + j ≤ tc →
      revHistPayoffSum gcfg sA sB p (m + j) ≤ Int.ofNat ((m + j) * h) + Int.ofNat (j * d) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.add_zero, Nat.zero_mul]
      exact iLeTrans (hPre m (Nat.le_refl m)) (iLeOfEq (iAddZero _).symm)
    | succ j ih =>
      intro hLe
      have hPrev := ih (Nat.le_trans (Nat.le_succ _) hLe)
      rw [Nat.add_succ]
      dsimp only [revHistPayoffSum]
      have hCur := stagePayoffGeneralLe gcfg (revHistState gcfg sA sB (m + j)) p
        (revHistActA gcfg sA sB (m + j)) (revHistActB gcfg sA sB (m + j))
      have hAdd := iAddLeAdd hPrev hCur
      have hEq : (Int.ofNat ((m + j) * h) + Int.ofNat (j * d)) + (Int.ofNat h + Int.ofNat d) =
          Int.ofNat ((m + j + 1) * h) + Int.ofNat ((j + 1) * d) := by
        rw [Nat.succ_mul (m + j) h, Nat.succ_mul j d, ofNatAdd, ofNatAdd]
        rw [intAddAssoc, iAddLeftComm (Int.ofNat (j * d)) (Int.ofNat h) (Int.ofNat d),
            ← intAddAssoc]
      exact iLeTrans hAdd (iLeOfEq hEq)
  have hAtTc : revHistPayoffSum gcfg sA sB p (tc + 1) ≤
      Int.ofNat ((tc + 1) * h) + Int.ofNat ((tc - m + 1) * d) - Int.ofNat c := by
    have hM := hMid (tc - m) (by rw [addSubOfLe hmLeTc]; exact Nat.le_refl tc)
    rw [addSubOfLe hmLeTc] at hM
    dsimp only [revHistPayoffSum]
    have hCross : nextGameReserve gcfg (revHistState gcfg sA sB tc).reserve
        (actDrain gcfg (revHistActA gcfg sA sB tc) + actDrain gcfg (revHistActB gcfg sA sB tc)) <
        gcfg.floor := by
      rw [revHistStateSucc, revGameNextReserve] at hCollapseTc
      exact hCollapseTc
    have hCur : stagePayoff gcfg (revHistState gcfg sA sB tc) p
        (revHistActA gcfg sA sB tc) (revHistActB gcfg sA sB tc) ≤
        Int.ofNat h + Int.ofNat d - Int.ofNat c := by
      unfold stagePayoff
      rw [if_pos hAliveTc, if_pos hCross]
      have hGainLe : gcfg.piHost +
          (if (match p with | .pA => revHistActA gcfg sA sB tc | .pB => revHistActB gcfg sA sB tc).isDefect
           then gcfg.piDefect else 0) ≤ gcfg.piHost + gcfg.piDefect := by
        cases (match p with | .pA => revHistActA gcfg sA sB tc | .pB => revHistActB gcfg sA sB tc).isDefect with
        | false => exact Nat.le_add_right _ _
        | true => exact Nat.le_refl _
      have hMulLe : Int.ofNat (gcfg.lamDen * (gcfg.piHost +
          (if (match p with | .pA => revHistActA gcfg sA sB tc | .pB => revHistActB gcfg sA sB tc).isDefect
           then gcfg.piDefect else 0))) ≤ Int.ofNat h + Int.ofNat d := by
        rw [← ofNatAdd, ← Nat.mul_add]
        exact iOfNatLe (Nat.mul_le_mul_left gcfg.lamDen hGainLe)
      have hCostNn : (0 : Int) ≤ Int.ofNat (gcfg.lamDen *
          ((if (match p with | .pA => revHistActA gcfg sA sB tc | .pB => revHistActB gcfg sA sB tc).isRetal
            then gcfg.retalCost else 0) +
           (if (match p with | .pA => revHistActA gcfg sA sB tc | .pB => revHistActB gcfg sA sB tc).isReverse
            then gcfg.revCost else 0))) := iOfNatLe (Nat.zero_le _)
      exact iSubLeSubRight (iLeTrans (intSubLeSelf _ _ hCostNn) hMulLe) _
    have hAdd := iAddLeAdd hM hCur
    have hEq : (Int.ofNat (tc * h) + Int.ofNat ((tc - m) * d)) + (Int.ofNat h + Int.ofNat d - Int.ofNat c) =
        Int.ofNat ((tc + 1) * h) + Int.ofNat ((tc - m + 1) * d) - Int.ofNat c := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Nat.succ_mul tc h, Nat.succ_mul (tc - m) d,
          ofNatAdd, ofNatAdd, ← intAddAssoc]
      congr 1
      rw [intAddAssoc, iAddLeftComm (Int.ofNat ((tc - m) * d)) (Int.ofNat h) (Int.ofNat d),
          ← intAddAssoc]
    exact iLeTrans hAdd (iLeOfEq hEq)
  have hPost : ∀ j : Nat,
      revHistPayoffSum gcfg sA sB p (tc + 1 + j) ≤
        Int.ofNat ((tc + 1 + j) * h) + Int.ofNat ((tc - m + 1) * d) - Int.ofNat c := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero]; exact hAtTc
    | succ j ih =>
      rw [Nat.add_succ]
      dsimp only [revHistPayoffSum]
      have hBelow := revHistReserveBelowPersists gcfg sA sB hCollapseTc j
      rw [stagePayoffPostCollapse gcfg _ _ _ _ hBelow, iAddZero]
      have hMono : Int.ofNat ((tc + 1 + j) * h) ≤ Int.ofNat ((tc + 1 + j + 1) * h) := by
        rw [Nat.succ_mul (tc + 1 + j) h, ofNatAdd]
        exact iLeAddOfNonnegRight (iOfNatLe (Nat.zero_le _))
      exact iLeTrans ih
        (iSubLeSubRight (iAddLeAddRight hMono _) _)
  have hFinal := hPost (N - (tc + 1))
  rw [addSubOfLe hTcLtN] at hFinal
  exact hFinal

/-! ### Part III Main Theorem 1 (Obstruction 1): Bare Finite-Horizon Last-Tick Unraveling -/

/-- **Finite-Horizon Unraveling Refutes Bare Nash (`generalFiniteHorizonUnravelingRefutesBareNash`):**
For EVERY `gcfg` and `H` with `0 < H`, `0 < gcfg.tau`, `0 < gcfg.triggerDrop`,
`gcfg.floor + gcfg.drain ≤ gcfg.cap`, `0 < gcfg.piDefect`, and `0 < gcfg.lamDen`, defecting
only at tick `H - 1` escapes delayed observation through `H - 1`, avoids breaching `floor`
(`pen = 0`), and strictly beats `(coopRecipHist, coopRecipHist)` by
`gcfg.lamDen * gcfg.piDefect`. -/
theorem generalFiniteHorizonUnravelingRefutesBareNash (gcfg : RevGameCfg) (H : Nat)
    (hHPos : 0 < H) (hTauPos : 0 < gcfg.tau) (hTrigPos : 0 < gcfg.triggerDrop)
    (hFD : gcfg.floor + gcfg.drain ≤ gcfg.cap)
    (hDefPos : 0 < gcfg.piDefect) (hLamPos : 0 < gcfg.lamDen) :
    let sDev : RevHistStrat := fun t _ => if t = H - 1 then .defect else .coop
    let coopProf : RevPlayer → RevHistStrat := fun _ => coopRecipHist
    let devProf : RevPlayer → RevHistStrat := updateAct coopProf .pB sDev
    revHistPayoff gcfg H devProf .pB =
      revHistPayoff gcfg H coopProf .pB + Int.ofNat (gcfg.lamDen * gcfg.piDefect) ∧
    (revHistGame gcfg H).pref .pB
      ((revHistGame gcfg H).outcome coopProf)
      ((revHistGame gcfg H).outcome devProf) ∧
    ¬ PureNashProfile (revHistGame gcfg H) coopProf := by
  intro sDev coopProf devProf
  have _ := hTauPos
  have hFC : gcfg.floor ≤ gcfg.cap := leOfAddLeRight hFD
  have hDevA : devProf .pA = coopRecipHist := updateActNe coopProf (fun h => nomatch h : RevPlayer.pA ≠ RevPlayer.pB) sDev
  have hDevB : devProf .pB = sDev := updateActSelf coopProf .pB sDev
  have hStEqAll : ∀ n, n ≤ H - 1 → ∀ t, t ≤ n →
      revHistState gcfg coopRecipHist sDev t = revHistState gcfg coopRecipHist coopRecipHist t := by
    intro n
    induction n with
    | zero => intro _ t ht; cases Nat.eq_zero_of_le_zero ht; rfl
    | succ k ih =>
      intro hLe t ht
      match Nat.eq_or_lt_of_le ht with
      | .inr hLt => exact ih (Nat.le_of_lt hLe) t (Nat.le_of_lt_succ hLt)
      | .inl hEq =>
        subst hEq
        have hKLt : k < H - 1 := Nat.lt_of_succ_le hLe
        have hKNe : k ≠ H - 1 := Nat.ne_of_lt hKLt
        have hObs : revHistObs gcfg coopRecipHist sDev k =
            revHistObs gcfg coopRecipHist coopRecipHist k :=
          revHistPrefixIndep gcfg coopRecipHist sDev coopRecipHist coopRecipHist (k + 1)
            (fun j hj => ih (Nat.le_of_lt hLe) j (Nat.le_of_lt_succ hj)) k
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right _ _))
        rw [revHistStateSucc, revHistStateSucc, ih (Nat.le_of_lt hLe) k (Nat.le_refl k)]
        have hAC := (revHistCoopAllAtCap gcfg hFC hTrigPos k).2.1
        have hBC := (revHistCoopAllAtCap gcfg hFC hTrigPos k).2.2
        have hAD : revHistActA gcfg coopRecipHist sDev k = .coop := by
          unfold revHistActA; rw [hObs]; exact hAC
        have hBD : revHistActB gcfg coopRecipHist sDev k = .coop := by
          unfold revHistActB sDev; exact iteNeg' hKNe
        rw [hAD, hBD, hAC, hBC]
  have hStEq : ∀ t, t ≤ H - 1 →
      revHistState gcfg coopRecipHist sDev t = revHistState gcfg coopRecipHist coopRecipHist t :=
    fun t ht => hStEqAll (H - 1) (Nat.le_refl _) t ht
  have hPayEq : revHistPayoff gcfg H devProf .pB =
      revHistPayoff gcfg H coopProf .pB + Int.ofNat (gcfg.lamDen * gcfg.piDefect) := by
    unfold revHistPayoff
    rw [hDevA, hDevB]
    have hHM : H = (H - 1) + 1 := (subAddCancel hHPos).symm
    have hEqStep : ∀ (n : Nat), n = (H - 1) + 1 →
        revHistPayoffSum gcfg coopRecipHist sDev .pB n =
        revHistPayoffSum gcfg coopRecipHist coopRecipHist .pB n +
          Int.ofNat (gcfg.lamDen * gcfg.piDefect) := by
      intro n hn
      rw [hn]
      dsimp only [revHistPayoffSum]
      have hSumEq : ∀ k, k ≤ H - 1 →
          revHistPayoffSum gcfg coopRecipHist sDev .pB k =
          revHistPayoffSum gcfg coopRecipHist coopRecipHist .pB k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ j ih =>
          intro hLe
          have hJLt : j < H - 1 := Nat.lt_of_succ_le hLe
          have hJNe : j ≠ H - 1 := Nat.ne_of_lt hJLt
          dsimp only [revHistPayoffSum]
          rw [ih (Nat.le_of_lt hJLt), hStEq j (Nat.le_of_lt hJLt)]
          have hObs : revHistObs gcfg coopRecipHist sDev j =
              revHistObs gcfg coopRecipHist coopRecipHist j :=
            revHistPrefixIndep gcfg coopRecipHist sDev coopRecipHist coopRecipHist (j + 1)
              (fun i hi => hStEq i (Nat.le_trans (Nat.le_of_lt_succ hi) (Nat.le_of_lt hJLt))) j
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_add_right _ _))
          have hAC := (revHistCoopAllAtCap gcfg hFC hTrigPos j).2.1
          have hBC := (revHistCoopAllAtCap gcfg hFC hTrigPos j).2.2
          have hAD : revHistActA gcfg coopRecipHist sDev j = .coop := by
            unfold revHistActA; rw [hObs]; exact hAC
          have hBD : revHistActB gcfg coopRecipHist sDev j = .coop := by
            unfold revHistActB sDev; exact iteNeg' hJNe
          rw [hAD, hBD, hAC, hBC]
      rw [hSumEq (H - 1) (Nat.le_refl _), hStEq (H - 1) (Nat.le_refl _)]
      have hObsLast : revHistObs gcfg coopRecipHist sDev (H - 1) =
          revHistObs gcfg coopRecipHist coopRecipHist (H - 1) :=
        revHistPrefixIndep gcfg coopRecipHist sDev coopRecipHist coopRecipHist (H - 1 + 1)
          (fun i hi => hStEq i (Nat.le_of_lt_succ hi)) (H - 1)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self (H - 1)) (Nat.le_add_right _ _))
      have hStLast := (revHistCoopAllAtCap gcfg hFC hTrigPos (H - 1)).1
      have hAC := (revHistCoopAllAtCap gcfg hFC hTrigPos (H - 1)).2.1
      have hBC := (revHistCoopAllAtCap gcfg hFC hTrigPos (H - 1)).2.2
      have hAD : revHistActA gcfg coopRecipHist sDev (H - 1) = .coop := by
        unfold revHistActA; rw [hObsLast]; exact hAC
      have hBD : revHistActB gcfg coopRecipHist sDev (H - 1) = .defect := by
        unfold revHistActB sDev; exact itePos' rfl
      rw [hStLast, hAD, hBD, hAC, hBC]
      have hNoPenD : ¬ nextGameReserve gcfg gcfg.cap gcfg.drain < gcfg.floor :=
        Nat.not_lt_of_ge (nextGameReserveDrainStep gcfg hFD).1
      have hStageC := stagePayoffCoopAtCap gcfg hFC .pB
      have hStageD : stagePayoff gcfg (initGameState gcfg) .pB .coop .defect =
          Int.ofNat (gcfg.lamDen * gcfg.piHost) + Int.ofNat (gcfg.lamDen * gcfg.piDefect) := by
        unfold stagePayoff initGameState
        rw [show actDrain gcfg .coop + actDrain gcfg .defect = gcfg.drain from Nat.zero_add gcfg.drain,
            itePos' hFC, iteNeg' hNoPenD]
        change Int.ofNat (gcfg.lamDen * (gcfg.piHost + gcfg.piDefect)) -
            Int.ofNat (gcfg.lamDen * (0 + 0)) - 0 = _
        rw [Nat.mul_zero, Nat.mul_add, ofNatAdd]
        exact (iSubZero _).trans (iSubZero _)
      rw [hStageC, hStageD, ← intAddAssoc]
    exact hEqStep H hHM
  have hGain : (revHistGame gcfg H).pref .pB
      ((revHistGame gcfg H).outcome coopProf)
      ((revHistGame gcfg H).outcome devProf) := by
    change revHistPayoff gcfg H coopProf .pB < revHistPayoff gcfg H devProf .pB
    rw [hPayEq]
    have hPos : (0 : Int) < Int.ofNat (gcfg.lamDen * gcfg.piDefect) :=
      iOfNatLt (Nat.mul_pos hLamPos hDefPos)
    exact iLtAddOfPosRight _ hPos
  exact ⟨hPayEq, hGain, fun hN => hN .pB sDev hGain⟩

/-! ### Part III Main Theorem 2: Unilateral Coexistence Nash with Physical Settlement Tail -/

/-- **General Reversible Coexistence Nash (`generalReversibleCoexistenceNash`):**
For EVERY `gcfg`, `H`, and settlement tail `tail` satisfying explicit parametric inequalities:
- `0 < gcfg.floor`, `gcfg.floor ≤ gcfg.cap`, `0 < gcfg.tau`, `0 < gcfg.triggerDrop`
- `gcfg.triggerDrop ≤ gcfg.drain - gcfg.regen` (unmasked single-tick drop)
- `gcfg.drain ≤ gcfg.retalDrain` and `gcfg.regen < gcfg.retalDrain` (retaliation drains reserve)
- `gcfg.tau + (gcfg.cap / (gcfg.retalDrain - gcfg.regen) + 1) ≤ tail` (settlement covers lag + collapse)
- `((gcfg.tau + 1) + (gcfg.cap / (gcfg.retalDrain - gcfg.regen) + 1)) * (gcfg.lamDen * gcfg.piDefect) ≤ gcfg.lamNum * gcfg.collapseLoss`

then `(coopRecipHist, coopRecipHist)` is a `PureNashProfile` and `KCoalitionStrongEq 1` over
**ALL unrestricted `RevHistStrat`** on `revHistSettleGame gcfg H tail`, preserves
`gameHostViable gcfg` across `0 .. H + tail`, and keeps `initGameState gcfg` inside
`OneOperator.CanKeep (gameOmniTriple gcfg)`. -/
theorem generalReversibleCoexistenceNash (gcfg : RevGameCfg) (H tail : Nat)
    (hFloorPos : 0 < gcfg.floor) (hFC : gcfg.floor ≤ gcfg.cap)
    (hTauPos : 0 < gcfg.tau) (hTrigPos : 0 < gcfg.triggerDrop)
    (hUnmask : gcfg.triggerDrop ≤ gcfg.drain - gcfg.regen)
    (hDrainLeRet : gcfg.drain ≤ gcfg.retalDrain)
    (hRetOver : gcfg.regen < gcfg.retalDrain)
    (hTail : gcfg.tau + (gcfg.cap / (gcfg.retalDrain - gcfg.regen) + 1) ≤ tail)
    (hDeter : ((gcfg.tau + 1) + (gcfg.cap / (gcfg.retalDrain - gcfg.regen) + 1)) *
      (gcfg.lamDen * gcfg.piDefect) ≤ gcfg.lamNum * gcfg.collapseLoss) :
    let coopProf : RevPlayer → RevHistStrat := fun _ => coopRecipHist
    PureNashProfile (revHistSettleGame gcfg H tail) coopProf ∧
    KCoalitionStrongEq (revHistSettleGame gcfg H tail) 1 coopProf ∧
    (∀ t : Nat, t ≤ H + tail →
      gameHostViable gcfg
        (revHistState gcfg (settleNoDefect H coopRecipHist) (settleNoDefect H coopRecipHist) t)) ∧
    CanKeep (gameOmniTriple gcfg) (initGameState gcfg) := by
  intro coopProf
  let K := gcfg.cap / (gcfg.retalDrain - gcfg.regen) + 1
  let Dmax := (gcfg.tau + 1) + K
  have hNoGainB : ∀ sDev : RevHistStrat,
      revHistPayoffSum gcfg coopRecipHist (settleNoDefect H sDev) .pB (H + tail) ≤
        Int.ofNat ((H + tail) * (gcfg.lamDen * gcfg.piHost)) := by
    intro sDev
    let sB := settleNoDefect H sDev
    let Q : Nat → Prop := fun t => (revHistActB gcfg coopRecipHist sB t).isDefect = true
    haveI : DecidablePred Q := fun t => inferInstanceAs (Decidable (_ = true))
    match decExistsLt Q H with
    | isFalse hNoDefH =>
      refine payoffSumNoDefectLe gcfg coopRecipHist sB .pB (H + tail) fun t _ => ?_
      match Nat.decLt t H with
      | isTrue hLt =>
        cases hD : (revHistActB gcfg coopRecipHist sB t).isDefect with
        | false => rfl
        | true => exact absurd ⟨t, hLt, hD⟩ hNoDefH
      | isFalse hGe =>
        change RevPlayAct.isDefect (if t < H then _ else _) = false
        rw [if_neg hGe]
        cases sDev t (revHistObs gcfg coopRecipHist (settleNoDefect H sDev) t) <;> rfl
    | isTrue hExQ =>
      let P : Nat → Prop := fun t =>
        (revHistActB gcfg coopRecipHist sB t).isDefect = true ∨
        (revHistActB gcfg coopRecipHist sB t).isRetal = true
      haveI : DecidablePred P := fun t =>
        inferInstanceAs (Decidable ((revHistActB gcfg coopRecipHist sB t).isDefect = true ∨
                                    (revHistActB gcfg coopRecipHist sB t).isRetal = true))
      have hEx : ∃ t, t < H ∧ P t :=
        let ⟨t, ht, hQt⟩ := hExQ; ⟨t, ht, .inl hQt⟩
      obtain ⟨m, hMIsLtH, hPm, hMin⟩ := existsFirstNat P H hEx
      have hmLt : m < H + tail := Nat.lt_of_lt_of_le hMIsLtH (Nat.le_add_right H tail)
      have hNoDefBefore : ∀ t, t < m →
          (revHistActB gcfg coopRecipHist sB t).isDefect = false := by
        intro t ht
        cases hD : (revHistActB gcfg coopRecipHist sB t).isDefect with
        | false => rfl
        | true => exact absurd (.inl hD) (hMin t ht)
      have hPreCap : ∀ t, t ≤ m →
          ∀ i, i ≤ t → revHistState gcfg coopRecipHist sB i = initGameState gcfg := by
        intro t
        induction t with
        | zero =>
          intro _ i hi; cases Nat.eq_zero_of_le_zero hi; rfl
        | succ k ih =>
          intro hLe i hi
          match Nat.eq_or_lt_of_le hi with
          | .inr hLt => exact ih (Nat.le_of_lt hLe) i (Nat.le_of_lt_succ hLt)
          | .inl hEq =>
            subst hEq
            have hStAll : ∀ j, j ≤ k →
                revHistState gcfg coopRecipHist sB j = initGameState gcfg :=
              ih (Nat.le_of_lt hLe)
            have hSawF : sawTrigger (revHistObs gcfg coopRecipHist sB k) = false := by
              refine (sawTriggerFalseIff _).mpr fun o hm => ?_
              obtain ⟨u, hu, heq⟩ := memObsHistIff.mp hm
              unfold readRevObs at heq
              by_cases hLag : 0 < gcfg.tau ∧ gcfg.tau ≤ u
              · rw [if_pos hLag] at heq
                have hStU := hStAll (u - gcfg.tau) (Nat.le_trans (Nat.sub_le u gcfg.tau) hu)
                rw [hStU] at heq
                have hoEq : o = { reserve := gcfg.cap,
                                  triggered := decide (gcfg.triggerDrop ≤ gcfg.cap - gcfg.cap) } :=
                  Option.some.inj heq.symm
                rw [hoEq]
                exact decide_eq_false (by
                  rw [subEqZeroOfLe (Nat.le_refl gcfg.cap)]
                  exact Nat.not_le_of_gt hTrigPos)
              · rw [if_neg hLag] at heq; nomatch heq
            have hAK : revHistActA gcfg coopRecipHist sB k = .coop := by
              change (if sawTrigger (revHistObs gcfg coopRecipHist sB k) = true
                      then RevPlayAct.retaliate else RevPlayAct.coop) = RevPlayAct.coop
              rw [hSawF]; rfl
            have hDrainB : actDrain gcfg (revHistActB gcfg coopRecipHist sB k) = 0 := by
              cases hAct : revHistActB gcfg coopRecipHist sB k with
              | coop => rfl
              | reverse => rfl
              | defect => exact absurd (.inl (by rw [hAct]; rfl)) (hMin k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hLe))
              | retaliate => exact absurd (.inr (by rw [hAct]; rfl)) (hMin k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hLe))
            rw [revHistStateSucc, hStAll k (Nat.le_refl k), hAK]
            unfold revGameNext
            rw [hDrainB]
            change (if (false = true) then _ else
              if ((RevPlayAct.coop.isDefect || (revHistActB gcfg coopRecipHist sB k).isDefect) ||
                  (RevPlayAct.coop.isRetal || (revHistActB gcfg coopRecipHist sB k).isRetal)) = true
              then { reserve := nextGameReserve gcfg gcfg.cap 0, lag := 1, activeDefect := true, cycles := 0 }
              else { reserve := nextGameReserve gcfg gcfg.cap 0, lag := 0, activeDefect := false, cycles := 0 }) =
              initGameState gcfg
            rw [nextGameReserveCoopEq gcfg hFC]
            cases hAct : revHistActB gcfg coopRecipHist sB k with
            | coop => rfl
            | reverse => rfl
            | defect => exact absurd (.inl (by rw [hAct]; rfl)) (hMin k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hLe))
            | retaliate => exact absurd (.inr (by rw [hAct]; rfl)) (hMin k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hLe))
      -- At m, drain ≥ gcfg.drain
      have hDrainAtM : gcfg.drain ≤ actDrain gcfg (revHistActB gcfg coopRecipHist sB m) := by
        cases hPm with
        | inl hD =>
          cases hAct : revHistActB gcfg coopRecipHist sB m with
          | defect => exact Nat.le_refl _
          | coop => rw [hAct] at hD; nomatch hD
          | retaliate => rw [hAct] at hD; nomatch hD
          | reverse => rw [hAct] at hD; nomatch hD
        | inr hR =>
          cases hAct : revHistActB gcfg coopRecipHist sB m with
          | retaliate => exact hDrainLeRet
          | coop => rw [hAct] at hR; nomatch hR
          | defect => rw [hAct] at hR; nomatch hR
          | reverse => rw [hAct] at hR; nomatch hR
      have hStM : (revHistState gcfg coopRecipHist sB m).reserve = gcfg.cap :=
        congrArg RevGameState.reserve (hPreCap m (Nat.le_refl m) m (Nat.le_refl m))
      have hDropPos : 0 < gcfg.drain - gcfg.regen :=
        Nat.lt_of_lt_of_le hTrigPos hUnmask
      have hOverDrain : gcfg.regen < gcfg.drain := by
        match Nat.lt_or_ge gcfg.regen gcfg.drain with
        | .inl h => exact h
        | .inr h =>
          rw [subEqZeroOfLe h] at hDropPos
          exact absurd hDropPos (Nat.lt_irrefl 0)
      have hOverAtM : gcfg.regen <
          actDrain gcfg (revHistActA gcfg coopRecipHist sB m) +
          actDrain gcfg (revHistActB gcfg coopRecipHist sB m) :=
        Nat.lt_of_lt_of_le hOverDrain (Nat.le_trans hDrainAtM (Nat.le_add_left _ _))
      have hRm1Le : (revHistState gcfg coopRecipHist sB (m + 1)).reserve ≤
          gcfg.cap - (gcfg.drain - gcfg.regen) := by
        rw [revHistStateSucc, revGameNextReserve, hStM]
        have h1 := nextGameReserveOverdrainBound gcfg hFloorPos hOverAtM gcfg.cap
        have hDGe : gcfg.drain ≤
            actDrain gcfg (revHistActA gcfg coopRecipHist sB m) +
            actDrain gcfg (revHistActB gcfg coopRecipHist sB m) :=
          Nat.le_trans hDrainAtM (Nat.le_add_left _ _)
        exact Nat.le_trans h1 (subAntitone gcfg.cap (Nat.sub_le_sub_right hDGe gcfg.regen))
      have hCollapseExists : ∃ tc, m ≤ tc ∧ tc < m + Dmax ∧ tc < H + tail ∧
          gcfg.floor ≤ (revHistState gcfg coopRecipHist sB tc).reserve ∧
          (revHistState gcfg coopRecipHist sB (tc + 1)).reserve < gcfg.floor := by
        -- Case split on r_{m+1} < floor vs floor ≤ r_{m+1}
        match Nat.decLt (revHistState gcfg coopRecipHist sB (m + 1)).reserve gcfg.floor with
        | isTrue hImm =>
          exact ⟨m, Nat.le_refl m,
            Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.succ_pos gcfg.tau) K),
            hmLt,
            hStM.symm ▸ hFC,
            hImm⟩
        | isFalse hSurv =>
          have hAlive1 : gcfg.floor ≤ (revHistState gcfg coopRecipHist sB (m + 1)).reserve :=
            Nat.ge_of_not_lt hSurv
          have hNetLeCap : gcfg.drain - gcfg.regen ≤ gcfg.cap := by
            match Nat.lt_or_ge gcfg.cap (gcfg.drain - gcfg.regen) with
            | .inr h => exact h
            | .inl hLt =>
              have hz : gcfg.cap - (gcfg.drain - gcfg.regen) = 0 := subEqZeroOfLe (Nat.le_of_lt hLt)
              have h0 : (revHistState gcfg coopRecipHist sB (m + 1)).reserve = 0 :=
                Nat.le_antisymm (hz ▸ hRm1Le) (Nat.zero_le _)
              exact absurd (h0 ▸ hAlive1) (Nat.not_le_of_gt hFloorPos)
          have hTrigAt1 : gcfg.triggerDrop ≤
              gcfg.cap - (revHistState gcfg coopRecipHist sB (m + 1)).reserve := by
            have h1 : gcfg.drain - gcfg.regen ≤
                gcfg.cap - (revHistState gcfg coopRecipHist sB (m + 1)).reserve := by
              have hAdd : (revHistState gcfg coopRecipHist sB (m + 1)).reserve +
                  (gcfg.drain - gcfg.regen) ≤ gcfg.cap :=
                Nat.le_trans (Nat.add_le_add_right hRm1Le _) (Nat.le_of_eq (subAddCancel hNetLeCap))
              exact leSubOfAddLe hAdd
            exact Nat.le_trans hUnmask h1
          -- Grim trigger: for all t ≥ m + 1 + gcfg.tau, pA plays .retaliate!
          have hRetalAfter : ∀ t, m + 1 + gcfg.tau ≤ t →
              revHistActA gcfg coopRecipHist sB t = .retaliate := by
            intro t ht
            have hSawT : sawTrigger (revHistObs gcfg coopRecipHist sB t) = true := by
              refine (sawTriggerTrueIff _).mpr ⟨{
                reserve := (revHistState gcfg coopRecipHist sB (m + 1)).reserve,
                triggered := decide (gcfg.triggerDrop ≤
                  gcfg.cap - (revHistState gcfg coopRecipHist sB (m + 1)).reserve) }, ?_,
                decide_eq_true hTrigAt1⟩
              refine memObsHistIff.mpr ⟨m + 1 + gcfg.tau, ht, ?_⟩
              unfold readRevObs
              have hLag : 0 < gcfg.tau ∧ gcfg.tau ≤ m + 1 + gcfg.tau :=
                ⟨hTauPos, Nat.le_add_left gcfg.tau (m + 1)⟩
              rw [if_pos hLag, addSubCancel (m + 1) gcfg.tau]
            change (if sawTrigger (revHistObs gcfg coopRecipHist sB t) = true
                    then RevPlayAct.retaliate else RevPlayAct.coop) = RevPlayAct.retaliate
            rw [hSawT]; rfl
          -- Linear contraction from t0 := m + 1 + gcfg.tau
          let t0 := m + 1 + gcfg.tau
          let netR := gcfg.retalDrain - gcfg.regen
          have hNetRPos : 0 < netR := subPosOfLt hRetOver
          have hContract : ∀ j : Nat,
              (revHistState gcfg coopRecipHist sB (t0 + j)).reserve ≤ gcfg.cap - j * netR := by
            intro j
            induction j with
            | zero =>
              rw [Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
              exact revHistReserveLeCap gcfg coopRecipHist sB t0
            | succ j ih =>
              rw [Nat.add_succ, revHistStateSucc, revGameNextReserve]
              have hAR := hRetalAfter (t0 + j) (Nat.le_add_right t0 j)
              have hOverJ : gcfg.regen <
                  actDrain gcfg (revHistActA gcfg coopRecipHist sB (t0 + j)) +
                  actDrain gcfg (revHistActB gcfg coopRecipHist sB (t0 + j)) := by
                rw [hAR]
                exact Nat.lt_of_lt_of_le hRetOver (Nat.le_add_right _ _)
              have hStep := nextGameReserveOverdrainBound gcfg hFloorPos hOverJ
                (revHistState gcfg coopRecipHist sB (t0 + j)).reserve
              have hNetLe : netR ≤
                  (actDrain gcfg (revHistActA gcfg coopRecipHist sB (t0 + j)) +
                   actDrain gcfg (revHistActB gcfg coopRecipHist sB (t0 + j))) - gcfg.regen := by
                rw [hAR]
                exact Nat.sub_le_sub_right (Nat.le_add_right _ _) gcfg.regen
              have hStep2 := Nat.le_trans hStep (subAntitone _ hNetLe)
              have hStep3 := Nat.le_trans hStep2 (Nat.sub_le_sub_right ih netR)
              have hEq : (gcfg.cap - j * netR) - netR = gcfg.cap - (j + 1) * netR := by
                rw [subSub, Nat.succ_mul j netR]
              exact hEq ▸ hStep3
          have hDeadK : (revHistState gcfg coopRecipHist sB (t0 + K)).reserve < gcfg.floor := by
            have hGt : gcfg.cap < K * netR := ltDivSuccMul hNetRPos gcfg.cap
            have h0 : gcfg.cap - K * netR = 0 := subEqZeroOfLe (Nat.le_of_lt hGt)
            have hLe := h0 ▸ hContract K
            exact Nat.lt_of_le_of_lt hLe hFloorPos
          -- Find the first tick after m where reserve < floor
          let B : Nat → Prop := fun j => (revHistState gcfg coopRecipHist sB (m + j + 1)).reserve < gcfg.floor
          haveI : DecidablePred B := fun j => inferInstanceAs (Decidable (_ < _))
          have hBoundEq : m + (gcfg.tau + K) + 1 = t0 + K := by
            change m + (gcfg.tau + K) + 1 = (m + 1 + gcfg.tau) + K
            rw [Nat.add_right_comm m (gcfg.tau + K) 1]
            rw [Nat.add_assoc (m + 1) gcfg.tau K]
          have hBEx : ∃ j, j < gcfg.tau + K + 1 ∧ B j :=
            ⟨gcfg.tau + K, Nat.lt_succ_self _, by
              show (revHistState gcfg coopRecipHist sB (m + (gcfg.tau + K) + 1)).reserve < gcfg.floor
              rw [hBoundEq]; exact hDeadK⟩
          obtain ⟨j, hjLt, hBj, hBMin⟩ := existsFirstNat B (gcfg.tau + K + 1) hBEx
          have hAliveTc : gcfg.floor ≤ (revHistState gcfg coopRecipHist sB (m + j)).reserve := by
            cases j with
            | zero =>
              have hEq0 : m + 0 = m := Nat.add_zero m
              rw [hEq0, hStM]; exact hFC
            | succ j' =>
              exact Nat.ge_of_not_lt (hBMin j' (Nat.lt_succ_self j'))
          have hTcLtD : m + j < m + Dmax := by
            apply Nat.add_lt_add_left
            have hEqD : Dmax = gcfg.tau + K + 1 := by
              change (gcfg.tau + 1) + K = gcfg.tau + K + 1
              rw [Nat.add_right_comm gcfg.tau 1 K]
            rw [hEqD]; exact hjLt
          have hTcLtHT : m + j < H + tail := by
            have h1 : m + 1 ≤ H := hMIsLtH
            have h2 : j ≤ gcfg.tau + K := Nat.le_of_lt_succ hjLt
            exact Nat.lt_of_le_of_lt
              (Nat.add_le_add (Nat.le_refl m) h2)
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 (gcfg.tau + K))
                (Nat.add_le_add_left hTail H))
          exact ⟨m + j, Nat.le_add_right m j, hTcLtD, hTcLtHT, hAliveTc, hBj⟩
      obtain ⟨tc, hmLeTc, hTcLtD, hTcLtHT, hAliveTc, hCollapseTc⟩ := hCollapseExists
      have hCross := payoffSumCrossingBound gcfg coopRecipHist sB .pB m tc (H + tail)
        hmLeTc hTcLtHT hNoDefBefore hAliveTc hCollapseTc
      have hSpanLe : tc - m + 1 ≤ Dmax := by
        have hSub : tc - m < Dmax := by
          have h1 : (tc - m) + m = tc := subAddCancel hmLeTc
          exact Nat.lt_of_add_lt_add_right (h1.symm ▸ (Nat.add_comm m Dmax ▸ hTcLtD))
        exact hSub
      have hPenLe : Int.ofNat ((tc - m + 1) * (gcfg.lamDen * gcfg.piDefect)) ≤
          Int.ofNat (gcfg.lamNum * gcfg.collapseLoss) :=
        iOfNatLe (Nat.le_trans (Nat.mul_le_mul_right _ hSpanLe) hDeter)
      exact iLeTrans hCross (by
        have hSub : Int.ofNat ((tc - m + 1) * (gcfg.lamDen * gcfg.piDefect)) -
            Int.ofNat (gcfg.lamNum * gcfg.collapseLoss) ≤ 0 :=
          iSubNonposOfLe hPenLe
        rw [← iAddSubAssoc]
        exact iLeTrans (iAddLeAddLeft hSub _) (iLeOfEq (iAddZero _)))
  have hCoopPay : ∀ p : RevPlayer,
      revHistSettlePayoff gcfg H tail coopProf p =
        Int.ofNat ((H + tail) * (gcfg.lamDen * gcfg.piHost)) := by
    intro p
    unfold revHistSettlePayoff
    rw [revHistPayoffSumExt gcfg (settleNoDefectCoopRecip H) (settleNoDefectCoopRecip H) p (H + tail)]
    exact revHistCoopPayoffSum gcfg hFC hTrigPos p (H + tail)
  have hNash : PureNashProfile (revHistSettleGame gcfg H tail) coopProf := by
    intro i si' hGain
    change revHistSettlePayoff gcfg H tail coopProf i <
      revHistSettlePayoff gcfg H tail (updateAct coopProf i si') i at hGain
    rw [hCoopPay i] at hGain
    cases i with
    | pB =>
      unfold revHistSettlePayoff at hGain
      rw [updateActNe coopProf (fun h => nomatch h : RevPlayer.pA ≠ RevPlayer.pB) si',
          updateActSelf coopProf .pB si'] at hGain
      rw [revHistPayoffSumExt gcfg (settleNoDefectCoopRecip H) (fun _ _ => rfl) .pB (H + tail)] at hGain
      exact iNotLtOfGe (hNoGainB si') hGain
    | pA =>
      unfold revHistSettlePayoff at hGain
      rw [updateActSelf coopProf .pA si',
          updateActNe coopProf (fun h => nomatch h : RevPlayer.pB ≠ RevPlayer.pA) si'] at hGain
      rw [revHistPayoffSumSwap gcfg (settleNoDefect H si') (settleNoDefect H coopRecipHist) (H + tail)] at hGain
      rw [revHistPayoffSumExt gcfg (settleNoDefectCoopRecip H) (fun _ _ => rfl) .pB (H + tail)] at hGain
      exact iNotLtOfGe (hNoGainB si') hGain
  have hK1 : KCoalitionStrongEq (revHistSettleGame gcfg H tail) 1 coopProf :=
    (kCoalitionStrongEqOneIffPureNash (revHistSettleGame gcfg H tail) coopProf).mpr hNash
  have hViable : ∀ t : Nat, t ≤ H + tail →
      gameHostViable gcfg
        (revHistState gcfg (settleNoDefect H coopRecipHist) (settleNoDefect H coopRecipHist) t) := by
    intro t _
    rw [revHistStateExt gcfg (settleNoDefectCoopRecip H) (settleNoDefectCoopRecip H) t]
    rw [(revHistCoopAllAtCap gcfg hFC hTrigPos t).1]
    exact hFC
  exact ⟨hNash, hK1, hViable, (coopProfilePreservesFloor gcfg hFC).2⟩

/-! ### Part III Main Theorem 3 (Obstruction 2): Staggered Collusion Breaks `StrongEq 2` -/

/-- **Staggered Turn-Taking Collusion Refutes `KCoalitionStrongEq 2` (`staggeredCollusionBreaksStrongEq2`):**
For EVERY `gcfg`, `H`, and `tail` with `0 < gcfg.regen`, `gcfg.floor + gcfg.drain ≤ gcfg.cap`,
`0 < gcfg.piDefect`, `0 < gcfg.lamDen`, and `(gcfg.drain - gcfg.regen) / gcfg.regen + 3 ≤ H`,
there exists an explicit staggered bilateral deviation `(sA', sB')` in `RevHistStrat` that
keeps `gameHostViable gcfg` FOREVER (for all `t : Nat`), avoids collapse, and strictly improves
BOTH players' cumulative payoffs by `gcfg.lamDen * gcfg.piDefect` — refuting
`KCoalitionStrongEq 2` regardless of `tau`, `triggerDrop`, `retalDrain`, `collapseLoss`, or `tail`. -/
theorem staggeredCollusionBreaksStrongEq2 (gcfg : RevGameCfg) (H tail : Nat)
    (hRegenPos : 0 < gcfg.regen) (hFD : gcfg.floor + gcfg.drain ≤ gcfg.cap)
    (hDefPos : 0 < gcfg.piDefect) (hLamPos : 0 < gcfg.lamDen)
    (hTrigPos : 0 < gcfg.triggerDrop)
    (hH : (gcfg.drain - gcfg.regen) / gcfg.regen + 3 ≤ H) :
    let W := (gcfg.drain - gcfg.regen) / gcfg.regen + 1
    let sA' : RevHistStrat := fun t _ => if t = 0 then .defect else .coop
    let sB' : RevHistStrat := fun t _ => if t = W + 1 then .defect else .coop
    let coopProf : RevPlayer → RevHistStrat := fun _ => coopRecipHist
    let collProf : RevPlayer → RevHistStrat := mkRevPair sA' sB'
    (∀ t : Nat, gameHostViable gcfg
      (revHistState gcfg (settleNoDefect H sA') (settleNoDefect H sB') t)) ∧
    (∀ p : RevPlayer,
      revHistSettlePayoff gcfg H tail collProf p =
        revHistSettlePayoff gcfg H tail coopProf p + Int.ofNat (gcfg.lamDen * gcfg.piDefect)) ∧
    ¬ KCoalitionStrongEq (revHistSettleGame gcfg H tail) 2 coopProf := by
  intro W sA' sB' coopProf collProf
  let fA := settleNoDefect H sA'
  let fB := settleNoDefect H sB'
  have hFC : gcfg.floor ≤ gcfg.cap := leOfAddLeRight hFD
  have h0LtH : 0 < H := Nat.lt_of_lt_of_le (Nat.succ_pos 2) (Nat.le_trans (Nat.le_add_left 3 _) hH)
  have hW1LtH : W + 1 < H := Nat.lt_of_succ_le hH
  have hAct0 : ∀ t, revHistActA gcfg fA fB t = if t = 0 then .defect else .coop := by
    intro t
    unfold revHistActA fA settleNoDefect sA'
    by_cases h0 : t = 0
    · rw [h0, if_pos h0LtH, if_pos rfl]
    · by_cases hLt : t < H
      · rw [if_pos hLt, if_neg h0]
      · rw [if_neg hLt, if_neg h0]
  have hAct1 : ∀ t, revHistActB gcfg fA fB t = if t = W + 1 then .defect else .coop := by
    intro t
    unfold revHistActB fB settleNoDefect sB'
    by_cases hW : t = W + 1
    · rw [hW, if_pos hW1LtH, if_pos rfl]
    · by_cases hLt : t < H
      · rw [if_pos hLt, if_neg hW]
      · rw [if_neg hLt, if_neg hW]
  have hStep1 := nextGameReserveDrainStep gcfg hFD
  have hR1 : (revHistState gcfg fA fB 1).reserve = nextGameReserve gcfg gcfg.cap gcfg.drain := by
    rw [revHistStateSucc, revHistStateZero, hAct0 0, hAct1 0, if_pos rfl,
        if_neg (Nat.ne_of_lt (Nat.succ_pos W)), revGameNextReserve]
    rw [show actDrain gcfg .defect + actDrain gcfg .coop = gcfg.drain from Nat.add_zero gcfg.drain]
    rfl
  have hClimb : ∀ j : Nat, j ≤ W →
      let r1 := nextGameReserve gcfg gcfg.cap gcfg.drain
      (revHistState gcfg fA fB (1 + j)).reserve = natMin gcfg.cap (r1 + j * gcfg.regen) ∧
      gcfg.floor ≤ (revHistState gcfg fA fB (1 + j)).reserve ∧
      (revHistState gcfg fA fB (1 + j)).reserve ≤ gcfg.cap := by
    intro j
    induction j with
    | zero =>
      intro _
      dsimp only
      rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero, natMinEqRight hStep1.2.1, hR1]
      exact ⟨rfl, hStep1.1, hStep1.2.1⟩
    | succ j ih =>
      intro hLe
      have ⟨hEqJ, hFJ, hCJ⟩ := ih (Nat.le_of_lt hLe)
      have hNe0 : 1 + j ≠ 0 := by rw [Nat.add_comm]; exact succNeZero j
      have hNeW1 : 1 + j ≠ W + 1 := by
        rw [Nat.add_comm 1 j]
        intro hEq
        exact Nat.not_lt_of_ge hLe (Nat.succ.inj hEq ▸ Nat.lt_succ_self j)
      have hStepEq : (revHistState gcfg fA fB (1 + (j + 1))).reserve =
          nextGameReserve gcfg (revHistState gcfg fA fB (1 + j)).reserve 0 := by
        rw [Nat.add_succ, revHistStateSucc, hAct0 (1 + j), hAct1 (1 + j),
            if_neg hNe0, if_neg hNeW1, revGameNextReserve]
        rfl
      have hMono := nextGameReserveMonoZero gcfg hFJ hCJ
      have hMinEq : nextGameReserve gcfg (revHistState gcfg fA fB (1 + j)).reserve 0 =
          natMin gcfg.cap (nextGameReserve gcfg gcfg.cap gcfg.drain + (j + 1) * gcfg.regen) := by
        have hLHS : nextGameReserve gcfg (revHistState gcfg fA fB (1 + j)).reserve 0 =
            natMin gcfg.cap ((revHistState gcfg fA fB (1 + j)).reserve + gcfg.regen) := by
          unfold nextGameReserve; rw [Nat.sub_zero, itePos' hFJ]
        rw [hLHS, hEqJ]
        match Nat.lt_or_ge gcfg.cap (nextGameReserve gcfg gcfg.cap gcfg.drain + j * gcfg.regen) with
        | .inr hSmall =>
          rw [natMinEqRight hSmall, Nat.add_assoc, ← Nat.succ_mul j gcfg.regen]
        | .inl hBig =>
          rw [natMinEqLeft (Nat.le_of_lt hBig)]
          rw [natMinEqLeft (Nat.le_add_right gcfg.cap gcfg.regen)]
          have hBig2 : gcfg.cap ≤ nextGameReserve gcfg gcfg.cap gcfg.drain + (j + 1) * gcfg.regen := by
            rw [Nat.succ_mul j gcfg.regen, ← Nat.add_assoc]
            exact Nat.le_trans (Nat.le_of_lt hBig) (Nat.le_add_right _ _)
          exact (natMinEqLeft hBig2).symm
      rw [hStepEq, hMinEq]
      refine ⟨rfl, ?_, ?_⟩
      · rw [← hMinEq]; exact Nat.le_trans hFJ hMono.1
      · rw [← hMinEq]; exact hMono.2
  have hAtW1 : (revHistState gcfg fA fB (W + 1)).reserve = gcfg.cap := by
    have h := (hClimb W (Nat.le_refl W)).1
    rw [Nat.add_comm 1 W] at h
    rw [h]
    have hGt : gcfg.drain - gcfg.regen < W * gcfg.regen :=
      ltDivSuccMul hRegenPos (gcfg.drain - gcfg.regen)
    have hDropLe : gcfg.cap - nextGameReserve gcfg gcfg.cap gcfg.drain ≤ W * gcfg.regen :=
      Nat.le_trans hStep1.2.2 (Nat.le_of_lt hGt)
    have hReach : gcfg.cap ≤ nextGameReserve gcfg gcfg.cap gcfg.drain + W * gcfg.regen :=
      calc gcfg.cap = nextGameReserve gcfg gcfg.cap gcfg.drain +
              (gcfg.cap - nextGameReserve gcfg gcfg.cap gcfg.drain) := (addSubOfLe hStep1.2.1).symm
        _ ≤ nextGameReserve gcfg gcfg.cap gcfg.drain + W * gcfg.regen :=
              Nat.add_le_add_left hDropLe _
    exact natMinEqLeft hReach
  have hAfterW1 : ∀ k : Nat,
      gcfg.floor ≤ (revHistState gcfg fA fB (W + 2 + k)).reserve ∧
      (revHistState gcfg fA fB (W + 2 + k)).reserve ≤ gcfg.cap := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero]
      have hEq : (revHistState gcfg fA fB (W + 2)).reserve =
          nextGameReserve gcfg gcfg.cap gcfg.drain := by
        rw [revHistStateSucc, revGameNextReserve, hAtW1, hAct0 (W + 1), hAct1 (W + 1),
            if_neg (succNeZero W), if_pos rfl]
        rw [show actDrain gcfg .coop + actDrain gcfg .defect = gcfg.drain from Nat.zero_add gcfg.drain]
      rw [hEq]
      exact ⟨hStep1.1, hStep1.2.1⟩
    | succ k ih =>
      rw [Nat.add_succ, revHistStateSucc, hAct0 (W + 2 + k), hAct1 (W + 2 + k), revGameNextReserve]
      have hNe0 : W + 2 + k ≠ 0 := by
        rw [Nat.add_assoc, Nat.add_comm 2 k, ← Nat.add_assoc]
        exact succNeZero _
      have hNeW1 : W + 2 + k ≠ W + 1 := by
        intro hEq
        have hGe : W + 2 ≤ W + 2 + k := Nat.le_add_right _ _
        rw [hEq] at hGe
        exact Nat.not_succ_le_self (W + 1) hGe
      rw [if_neg hNe0, if_neg hNeW1]
      rw [show actDrain gcfg .coop + actDrain gcfg .coop = 0 from rfl]
      have hMono := nextGameReserveMonoZero gcfg ih.1 ih.2
      exact ⟨Nat.le_trans ih.1 hMono.1, hMono.2⟩
  have hViabAll : ∀ t : Nat, gameHostViable gcfg (revHistState gcfg fA fB t) := by
    intro t
    cases t with
    | zero => exact hFC
    | succ k =>
      match Nat.lt_or_ge k (W + 1) with
      | .inl hLt =>
        have h := (hClimb k (Nat.le_of_lt_succ hLt)).2.1
        rw [Nat.add_comm 1 k] at h
        exact h
      | .inr hGe =>
        have h := (hAfterW1 (k - (W + 1))).1
        have hIdx : W + 2 + (k - (W + 1)) = k + 1 := by
          rw [show W + 2 = (W + 1) + 1 from rfl, Nat.add_right_comm (W + 1) 1,
              addSubOfLe hGe]
        exact hIdx ▸ h
  have hStageVal : ∀ (t : Nat) (p : RevPlayer),
      stagePayoff gcfg (revHistState gcfg fA fB t) p (revHistActA gcfg fA fB t) (revHistActB gcfg fA fB t) =
        Int.ofNat (gcfg.lamDen * gcfg.piHost) +
        (match p with
         | .pA => if t = 0 then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0
         | .pB => if t = W + 1 then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0) := by
    intro t p
    have hAlive : gcfg.floor ≤ (revHistState gcfg fA fB t).reserve := hViabAll t
    have hAliveNext : ¬ (revHistState gcfg fA fB (t + 1)).reserve < gcfg.floor :=
      Nat.not_lt_of_ge (hViabAll (t + 1))
    unfold stagePayoff
    rw [if_pos hAlive]
    have hNoPen : ¬ nextGameReserve gcfg (revHistState gcfg fA fB t).reserve
        (actDrain gcfg (revHistActA gcfg fA fB t) + actDrain gcfg (revHistActB gcfg fA fB t)) <
        gcfg.floor := by
      rw [revHistStateSucc, revGameNextReserve] at hAliveNext; exact hAliveNext
    rw [if_neg hNoPen, iSubZero, hAct0 t, hAct1 t]
    cases p with
    | pA =>
      by_cases h0 : t = 0
      · have hP : (if t = 0 then RevPlayAct.defect else RevPlayAct.coop) = .defect := if_pos h0
        rw [hP, if_pos h0]
        change Int.ofNat (gcfg.lamDen * (gcfg.piHost + gcfg.piDefect)) - Int.ofNat (gcfg.lamDen * (0 + 0)) = _
        rw [Nat.mul_zero, show Int.ofNat 0 = (0 : Int) from rfl, iSubZero, Nat.mul_add, ofNatAdd]
      · have hP : (if t = 0 then RevPlayAct.defect else RevPlayAct.coop) = .coop := if_neg h0
        rw [hP, if_neg h0]
        change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) - Int.ofNat (gcfg.lamDen * (0 + 0)) = _
        rw [Nat.add_zero, Nat.mul_zero, show Int.ofNat 0 = (0 : Int) from rfl, iSubZero, iAddZero]
    | pB =>
      by_cases hW : t = W + 1
      · have hP : (if t = W + 1 then RevPlayAct.defect else RevPlayAct.coop) = .defect := if_pos hW
        rw [hP, if_pos hW]
        change Int.ofNat (gcfg.lamDen * (gcfg.piHost + gcfg.piDefect)) - Int.ofNat (gcfg.lamDen * (0 + 0)) = _
        rw [Nat.mul_zero, show Int.ofNat 0 = (0 : Int) from rfl, iSubZero, Nat.mul_add, ofNatAdd]
      · have hP : (if t = W + 1 then RevPlayAct.defect else RevPlayAct.coop) = .coop := if_neg hW
        rw [hP, if_neg hW]
        change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) - Int.ofNat (gcfg.lamDen * (0 + 0)) = _
        rw [Nat.add_zero, Nat.mul_zero, show Int.ofNat 0 = (0 : Int) from rfl, iSubZero, iAddZero]
  have hPayExact : ∀ (p : RevPlayer) (target : Nat),
      target = (match p with | .pA => 0 | .pB => W + 1) →
      ∀ k : Nat, revHistPayoffSum gcfg fA fB p k =
        Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) +
        (if target < k then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0) := by
    intro p target hT k
    induction k with
    | zero =>
      dsimp only [revHistPayoffSum]
      rw [Nat.zero_mul, if_neg (Nat.not_lt_zero _), iAddZero]; rfl
    | succ k ih =>
      dsimp only [revHistPayoffSum]
      rw [ih, hStageVal k p]
      have hBonus : (match p with
          | .pA => if k = 0 then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0
          | .pB => if k = W + 1 then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0) =
          if k = target then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0 := by
        cases p with
        | pA =>
          have hT0 : target = 0 := hT
          change (if k = 0 then _ else _) = if k = target then _ else _
          rw [hT0]
        | pB =>
          have hTW : target = W + 1 := hT
          change (if k = W + 1 then _ else _) = if k = target then _ else _
          rw [hTW]
      have hStepBonus :
          (Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) +
            (if target < k then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0)) +
          (Int.ofNat (gcfg.lamDen * gcfg.piHost) +
            (if k = target then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0)) =
          Int.ofNat ((k + 1) * (gcfg.lamDen * gcfg.piHost)) +
            (if target < k + 1 then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0) := by
        have hNat : Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) +
            Int.ofNat (gcfg.lamDen * gcfg.piHost) =
            Int.ofNat ((k + 1) * (gcfg.lamDen * gcfg.piHost)) := by
          rw [Nat.succ_mul, ofNatAdd]
        by_cases hLt : target < k
        · have hNe : k ≠ target := Nat.ne_of_gt hLt
          have hLt' : target < k + 1 := Nat.lt_succ_of_lt hLt
          rw [if_pos hLt, if_pos hLt', if_neg hNe, iAddZero, iAddRightComm, hNat]
        · by_cases hEq : k = target
          · have hLt' : target < k + 1 := hEq ▸ Nat.lt_succ_self k
            rw [if_neg hLt, if_pos hLt', if_pos hEq, iAddZero, ← intAddAssoc, hNat]
          · have hNLt' : ¬ target < k + 1 := fun h =>
              match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
              | .inl e => hEq e.symm
              | .inr l => hLt l
            rw [if_neg hLt, if_neg hNLt', if_neg hEq, iAddZero, iAddZero, iAddZero, hNat]
      cases p with
      | pA =>
        have hT0 : target = 0 := hT
        change (_ + (_ + (if k = 0 then _ else _))) = _
        rw [← hT0]; exact hStepBonus
      | pB =>
        have hTW : target = W + 1 := hT
        change (_ + (_ + (if k = W + 1 then _ else _))) = _
        rw [← hTW]; exact hStepBonus
  have hPayDiff : ∀ p : RevPlayer,
      revHistSettlePayoff gcfg H tail collProf p =
        revHistSettlePayoff gcfg H tail coopProf p + Int.ofNat (gcfg.lamDen * gcfg.piDefect) := by
    intro p
    change revHistPayoffSum gcfg fA fB p (H + tail) =
      revHistPayoffSum gcfg (settleNoDefect H coopRecipHist) (settleNoDefect H coopRecipHist) p (H + tail) +
        Int.ofNat (gcfg.lamDen * gcfg.piDefect)
    rw [revHistPayoffSumExt gcfg (settleNoDefectCoopRecip H) (settleNoDefectCoopRecip H) p (H + tail),
        revHistCoopPayoffSum gcfg hFC hTrigPos p (H + tail)]
    cases p with
    | pA =>
      rw [hPayExact .pA 0 rfl (H + tail),
          if_pos (Nat.lt_of_lt_of_le h0LtH (Nat.le_add_right H tail))]
    | pB =>
      rw [hPayExact .pB (W + 1) rfl (H + tail),
          if_pos (Nat.lt_of_lt_of_le hW1LtH (Nat.le_add_right H tail))]
  have hNotStrong : ¬ KCoalitionStrongEq (revHistSettleGame gcfg H tail) 2 coopProf := by
    intro hK2
    have hNd : ([RevPlayer.pA, RevPlayer.pB] : List RevPlayer).Nodup :=
      .cons (fun _ hm => by cases hm with | head => exact (fun h => nomatch h : RevPlayer.pA ≠ RevPlayer.pB) | tail _ ht => nomatch ht)
        (.cons (fun _ hm => nomatch hm) .nil)
    have hDev : CoalitionDev [.pA, .pB] coopProf collProf := fun j hj => by
      cases j with
      | pA => exact absurd (.head _) hj
      | pB => exact absurd (.tail _ (.head _)) hj
    refine hK2 [.pA, .pB] hNd (Nat.succ_le_succ (Nat.zero_le 1) : 1 ≤ 2) (Nat.le_refl 2) collProf hDev ?_
    intro p _
    change revHistSettlePayoff gcfg H tail coopProf p <
      revHistSettlePayoff gcfg H tail collProf p
    rw [hPayDiff p]
    exact iLtAddOfPosRight _ (iOfNatLt (Nat.mul_pos hLamPos hDefPos))
  exact ⟨hViabAll, hPayDiff, hNotStrong⟩

/-! ### Part III Main Theorem 4: Genuine `KCoalitionStrongEq 2` in the Non-Reversible Cliff Regime -/

/-- **Non-Reversible Cliff Strong Equilibrium (`generalCliffStrongEq2`):**
Whenever even a single defection breaches `floor` (`gcfg.cap < gcfg.floor + gcfg.drain`) and
`gcfg.lamDen * gcfg.piDefect ≤ gcfg.lamNum * gcfg.collapseLoss`, `(coopRecipHist, coopRecipHist)`
is a genuine `KCoalitionStrongEq 2` over **ALL unrestricted `RevHistStrat`** on the bare
horizon game `revHistGame gcfg H` and preserves `gameHostViable gcfg` forever. -/
theorem generalCliffStrongEq2 (gcfg : RevGameCfg) (H : Nat)
    (hFloorPos : 0 < gcfg.floor) (hFC : gcfg.floor ≤ gcfg.cap) (hTrigPos : 0 < gcfg.triggerDrop)
    (hCliff : gcfg.cap < gcfg.floor + gcfg.drain)
    (hLoss : gcfg.lamDen * gcfg.piDefect ≤ gcfg.lamNum * gcfg.collapseLoss) :
    let coopProf : RevPlayer → RevHistStrat := fun _ => coopRecipHist
    KCoalitionStrongEq (revHistGame gcfg H) 2 coopProf ∧
    (∀ t : Nat, gameHostViable gcfg (revHistState gcfg coopRecipHist coopRecipHist t)) := by
  intro coopProf
  have hUniversalBound : ∀ (sA sB : RevHistStrat) (p : RevPlayer),
      revHistPayoffSum gcfg sA sB p H ≤ Int.ofNat (H * (gcfg.lamDen * gcfg.piHost)) := by
    intro sA sB p
    let P : Nat → Prop := fun t =>
      (match p with | .pA => revHistActA gcfg sA sB t | .pB => revHistActB gcfg sA sB t).isDefect = true
    haveI : DecidablePred P := fun t => inferInstanceAs (Decidable (_ = true))
    match decExistsLt P H with
    | isFalse hNoDef =>
      refine payoffSumNoDefectLe gcfg sA sB p H fun t ht => ?_
      cases hD : (match p with | .pA => revHistActA gcfg sA sB t | .pB => revHistActB gcfg sA sB t).isDefect with
      | false => rfl
      | true => exact absurd ⟨t, ht, hD⟩ hNoDef
    | isTrue hEx =>
      obtain ⟨m, hmLt, hPm, hMin⟩ := existsFirstNat P H hEx
      have hNoDefBefore : ∀ t, t < m →
          (match p with | .pA => revHistActA gcfg sA sB t | .pB => revHistActB gcfg sA sB t).isDefect = false := by
        intro t ht
        cases hD : (match p with | .pA => revHistActA gcfg sA sB t | .pB => revHistActB gcfg sA sB t).isDefect with
        | false => rfl
        | true => exact absurd hD (hMin t ht)
      let B : Nat → Prop := fun t => (revHistState gcfg sA sB (t + 1)).reserve < gcfg.floor
      haveI : DecidablePred B := fun t => inferInstanceAs (Decidable (_ < _))
      have hBm : B m := by
        show (revHistState gcfg sA sB (m + 1)).reserve < gcfg.floor
        rw [revHistStateSucc]
        have hDrainGe : gcfg.drain ≤
            actDrain gcfg (revHistActA gcfg sA sB m) + actDrain gcfg (revHistActB gcfg sA sB m) := by
          cases p with
          | pA =>
            have hPm' : (revHistActA gcfg sA sB m).isDefect = true := hPm
            cases hAct : revHistActA gcfg sA sB m with
            | defect => exact Nat.le_add_right _ _
            | coop => rw [hAct] at hPm'; nomatch hPm'
            | retaliate => rw [hAct] at hPm'; nomatch hPm'
            | reverse => rw [hAct] at hPm'; nomatch hPm'
          | pB =>
            have hPm' : (revHistActB gcfg sA sB m).isDefect = true := hPm
            cases hAct : revHistActB gcfg sA sB m with
            | defect => exact Nat.le_add_left _ _
            | coop => rw [hAct] at hPm'; nomatch hPm'
            | retaliate => rw [hAct] at hPm'; nomatch hPm'
            | reverse => rw [hAct] at hPm'; nomatch hPm'
        have hSubLt : (revHistState gcfg sA sB m).reserve -
            (actDrain gcfg (revHistActA gcfg sA sB m) + actDrain gcfg (revHistActB gcfg sA sB m)) <
            gcfg.floor := by
          have h1 := Nat.le_trans (subAntitone _ hDrainGe)
            (subAntitone (revHistState gcfg sA sB m).reserve (Nat.le_refl _))
          have h2 : (revHistState gcfg sA sB m).reserve - gcfg.drain ≤ gcfg.cap - gcfg.drain :=
            Nat.sub_le_sub_right (revHistReserveLeCap gcfg sA sB m) gcfg.drain
          have h3 : gcfg.cap - gcfg.drain < gcfg.floor := by
            match Nat.lt_or_ge gcfg.cap gcfg.drain with
            | .inl hL =>
              rw [subEqZeroOfLe (Nat.le_of_lt hL)]
              exact hFloorPos
            | .inr hG =>
              apply Nat.lt_of_add_lt_add_right (n := gcfg.drain)
              rw [subAddCancel hG]
              exact hCliff
          exact Nat.lt_of_le_of_lt (Nat.le_trans (subAntitone _ hDrainGe) h2) h3
        rw [revGameNextReserve]
        unfold nextGameReserve
        rw [if_neg (Nat.not_le_of_gt hSubLt)]
        exact hSubLt
      obtain ⟨tc, hTcLeM, hBtc, hBMin⟩ := existsFirstNat B (m + 1) ⟨m, Nat.lt_succ_self m, hBm⟩
      have hAliveTc : gcfg.floor ≤ (revHistState gcfg sA sB tc).reserve := by
        cases tc with
        | zero => exact hFC
        | succ t' => exact Nat.ge_of_not_lt (hBMin t' (Nat.lt_succ_self t'))
      have hTcLtH : tc < H := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hTcLeM) hmLt
      match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hTcLeM) with
      | .inl hEq =>
        have hEq' : tc = m := hEq
        subst hEq'
        have hCross := payoffSumCrossingBound gcfg sA sB p tc tc H
          (Nat.le_refl tc) hTcLtH hNoDefBefore hAliveTc hBtc
        rw [subEqZeroOfLe (Nat.le_refl tc), Nat.zero_add, Nat.one_mul, ← iAddSubAssoc] at hCross
        exact iLeTrans hCross
          (iLeTrans (iAddLeAddLeft (iSubNonposOfLe (iOfNatLe hLoss)) _)
            (iLeOfEq (iAddZero _)))
      | .inr hLt =>
        -- Collapsed strictly before m: no defect at all on 0..tc, so 0 extra gain at tc!
        have hPre := payoffSumNoDefectLe gcfg sA sB p (tc + 1)
          (fun t ht => hNoDefBefore t (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ ht) hLt))
        have hPost : ∀ j : Nat,
            revHistPayoffSum gcfg sA sB p (tc + 1 + j) ≤
              Int.ofNat ((tc + 1 + j) * (gcfg.lamDen * gcfg.piHost)) := by
          intro j
          induction j with
          | zero => rw [Nat.add_zero]; exact hPre
          | succ j ih =>
            rw [Nat.add_succ]
            dsimp only [revHistPayoffSum]
            rw [stagePayoffPostCollapse gcfg _ _ _ _ (revHistReserveBelowPersists gcfg sA sB hBtc j),
                iAddZero, Nat.succ_mul, ofNatAdd]
            exact iLeTrans ih (iLeAddOfNonnegRight (iOfNatLe (Nat.zero_le _)))
        have hF := hPost (H - (tc + 1))
        rw [addSubOfLe hTcLtH] at hF
        exact hF
  have hK2 : KCoalitionStrongEq (revHistGame gcfg H) 2 coopProf := by
    intro C _ h1 _ a' _ hAll
    cases C with
    | nil => exact Nat.not_succ_le_zero 0 h1
    | cons p _ =>
      have hG : revHistPayoff gcfg H coopProf p < revHistPayoff gcfg H a' p := hAll p (.head _)
      unfold revHistPayoff at hG
      rw [revHistCoopPayoffSum gcfg hFC hTrigPos p H] at hG
      exact iNotLtOfGe (hUniversalBound (a' .pA) (a' .pB) p) hG
  have hViab : ∀ t : Nat, gameHostViable gcfg (revHistState gcfg coopRecipHist coopRecipHist t) := by
    intro t
    rw [(revHistCoopAllAtCap gcfg hFC hTrigPos t).1]
    exact hFC
  exact ⟨hK2, hViab⟩

/-! ### Part III Main Theorem 5: General Regeneration Masking Breaks EVERY Trigger-Gated Nash -/

/-- Shared core lemma for trigger-gated masking under any `sA` with `IsTriggerGated sA`. -/
private theorem triggerGatedDevCore (gcfg : RevGameCfg) (sA : RevHistStrat)
    (hGate : IsTriggerGated sA)
    (hMask : gcfg.drain - gcfg.regen < gcfg.triggerDrop)
    (hFD : gcfg.floor + gcfg.drain ≤ gcfg.cap) :
    let sDev : RevHistStrat := fun t _ => if t = 0 then .defect else .coop
    (∀ t : Nat, sawTrigger (revHistObs gcfg sA sDev t) = false) ∧
    (∀ t : Nat, revHistActA gcfg sA sDev t = .coop) ∧
    (∀ t : Nat, gameHostViable gcfg (revHistState gcfg sA sDev t)) ∧
    (∀ k : Nat, revHistPayoffSum gcfg sA sA .pB k =
      Int.ofNat (k * (gcfg.lamDen * gcfg.piHost))) ∧
    (∀ k : Nat, revHistPayoffSum gcfg sA sDev .pB k =
      Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) +
      (if 0 < k then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0)) := by
  intro sDev
  have hFC : gcfg.floor ≤ gcfg.cap := leOfAddLeRight hFD
  have hTrigPos : 0 < gcfg.triggerDrop := Nat.lt_of_le_of_lt (Nat.zero_le _) hMask
  have hStep1 := nextGameReserveDrainStep gcfg hFD
  have hDrop1 : gcfg.cap - nextGameReserve gcfg gcfg.cap gcfg.drain < gcfg.triggerDrop :=
    Nat.lt_of_le_of_lt hStep1.2.2 hMask
  have hBaseMain : ∀ n : Nat,
      (∀ t, t ≤ n → revHistState gcfg sA sA t = initGameState gcfg) ∧
      (∀ t, t ≤ n → sawTrigger (revHistObs gcfg sA sA t) = false) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun t ht => by cases Nat.eq_zero_of_le_zero ht; rfl, fun t ht => ?_⟩
      cases Nat.eq_zero_of_le_zero ht
      refine (sawTriggerFalseIff _).mpr fun o hm => ?_
      obtain ⟨u, hu, heq⟩ := memObsHistIff.mp hm
      cases Nat.eq_zero_of_le_zero hu
      unfold readRevObs at heq
      by_cases hLag : 0 < gcfg.tau ∧ gcfg.tau ≤ 0
      · exact absurd (Nat.lt_of_lt_of_le hLag.1 hLag.2) (Nat.lt_irrefl 0)
      · rw [if_neg hLag] at heq; nomatch heq
    | succ k ih =>
      have hSaw : ∀ t, t ≤ k + 1 → sawTrigger (revHistObs gcfg sA sA t) = false := by
        intro t ht
        refine (sawTriggerFalseIff _).mpr fun o hm => ?_
        obtain ⟨u, hu, heq⟩ := memObsHistIff.mp hm
        unfold readRevObs at heq
        by_cases hLag : 0 < gcfg.tau ∧ gcfg.tau ≤ u
        · rw [if_pos hLag] at heq
          have hSubLe : u - gcfg.tau ≤ k := by
            have h1 : (u - gcfg.tau) + gcfg.tau = u := subAddCancel hLag.2
            have h2 : (u - gcfg.tau) + gcfg.tau ≤ k + gcfg.tau :=
              h1.symm ▸ Nat.le_trans (Nat.le_trans hu ht) (Nat.add_le_add_left hLag.1 k)
            exact leOfAddLeAddRight gcfg.tau h2
          rw [ih.1 (u - gcfg.tau) hSubLe] at heq
          have hoEq : o = { reserve := gcfg.cap,
                            triggered := decide (gcfg.triggerDrop ≤ gcfg.cap - gcfg.cap) } :=
            Option.some.inj heq.symm
          rw [hoEq]
          exact decide_eq_false (by
            rw [subEqZeroOfLe (Nat.le_refl gcfg.cap)]
            exact Nat.not_le_of_gt hTrigPos)
        · rw [if_neg hLag] at heq; nomatch heq
      have hSt : ∀ t, t ≤ k + 1 → revHistState gcfg sA sA t = initGameState gcfg := by
        intro t ht
        match Nat.eq_or_lt_of_le ht with
        | .inr l => exact ih.1 t (Nat.le_of_lt_succ l)
        | .inl e =>
          subst e
          rw [revHistStateSucc, ih.1 k (Nat.le_refl k)]
          unfold revHistActA revHistActB
          rw [hGate k _ (hSaw k (Nat.le_succ k))]
          exact congrArg
            (fun x => ({ reserve := x, lag := 0, activeDefect := false, cycles := 0 } : RevGameState))
            (nextGameReserveCoopEq gcfg hFC)
      exact ⟨hSt, hSaw⟩
  have hDevMain : ∀ n : Nat,
      (∀ t, t ≤ n →
        (t = 0 → (revHistState gcfg sA sDev t).reserve = gcfg.cap) ∧
        (1 ≤ t → nextGameReserve gcfg gcfg.cap gcfg.drain ≤ (revHistState gcfg sA sDev t).reserve) ∧
        (revHistState gcfg sA sDev t).reserve ≤ gcfg.cap) ∧
      (∀ t, t ≤ n → sawTrigger (revHistObs gcfg sA sDev t) = false) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun t ht => by
        cases Nat.eq_zero_of_le_zero ht
        exact ⟨fun _ => rfl, fun h => absurd h (Nat.not_succ_le_zero 0), Nat.le_refl _⟩,
      fun t ht => by
        cases Nat.eq_zero_of_le_zero ht
        refine (sawTriggerFalseIff _).mpr fun o hm => ?_
        obtain ⟨u, hu, heq⟩ := memObsHistIff.mp hm
        cases Nat.eq_zero_of_le_zero hu
        unfold readRevObs at heq
        by_cases hLag : 0 < gcfg.tau ∧ gcfg.tau ≤ 0
        · exact absurd (Nat.lt_of_lt_of_le hLag.1 hLag.2) (Nat.lt_irrefl 0)
        · rw [if_neg hLag] at heq; nomatch heq⟩
    | succ k ih =>
      have hSaw : ∀ t, t ≤ k + 1 → sawTrigger (revHistObs gcfg sA sDev t) = false := by
        intro t ht
        refine (sawTriggerFalseIff _).mpr fun o hm => ?_
        obtain ⟨u, hu, heq⟩ := memObsHistIff.mp hm
        unfold readRevObs at heq
        by_cases hLag : 0 < gcfg.tau ∧ gcfg.tau ≤ u
        · rw [if_pos hLag] at heq
          have hSubLe : u - gcfg.tau ≤ k := by
            have h1 : (u - gcfg.tau) + gcfg.tau = u := subAddCancel hLag.2
            have h2 : (u - gcfg.tau) + gcfg.tau ≤ k + gcfg.tau :=
              h1.symm ▸ Nat.le_trans (Nat.le_trans hu ht) (Nat.add_le_add_left hLag.1 k)
            exact leOfAddLeAddRight gcfg.tau h2
          have hBounds := ih.1 (u - gcfg.tau) hSubLe
          have hDropLe : gcfg.cap - (revHistState gcfg sA sDev (u - gcfg.tau)).reserve <
              gcfg.triggerDrop := by
            cases hU : u - gcfg.tau with
            | zero =>
              have hR0 : (revHistState gcfg sA sDev 0).reserve = gcfg.cap := rfl
              rw [hR0, subEqZeroOfLe (Nat.le_refl gcfg.cap)]
              exact hTrigPos
            | succ j =>
              have hGe : 1 ≤ u - gcfg.tau := hU ▸ Nat.succ_pos j
              have hRGe := hBounds.2.1 hGe
              rw [hU] at hRGe
              exact Nat.lt_of_le_of_lt (subAntitone gcfg.cap hRGe) hDrop1
          have hoEq : o = { reserve := (revHistState gcfg sA sDev (u - gcfg.tau)).reserve,
                            triggered := decide (gcfg.triggerDrop ≤
                              gcfg.cap - (revHistState gcfg sA sDev (u - gcfg.tau)).reserve) } :=
            Option.some.inj heq.symm
          rw [hoEq]
          exact decide_eq_false (Nat.not_le_of_gt hDropLe)
        · rw [if_neg hLag] at heq; nomatch heq
      have hSt : ∀ t, t ≤ k + 1 →
          (t = 0 → (revHistState gcfg sA sDev t).reserve = gcfg.cap) ∧
          (1 ≤ t → nextGameReserve gcfg gcfg.cap gcfg.drain ≤ (revHistState gcfg sA sDev t).reserve) ∧
          (revHistState gcfg sA sDev t).reserve ≤ gcfg.cap := by
        intro t ht
        match Nat.eq_or_lt_of_le ht with
        | .inr l => exact ih.1 t (Nat.le_of_lt_succ l)
        | .inl e =>
          subst e
          have hAK : revHistActA gcfg sA sDev k = .coop := by
            unfold revHistActA; exact hGate k _ (hSaw k (Nat.le_succ k))
          cases k with
          | zero =>
            have hEq : (revHistState gcfg sA sDev 1).reserve =
                nextGameReserve gcfg gcfg.cap gcfg.drain := by
              rw [revHistStateSucc, revHistStateZero, hAK, revGameNextReserve]
              change nextGameReserve gcfg gcfg.cap
                (actDrain gcfg .coop + actDrain gcfg (if 0 = 0 then .defect else .coop)) = _
              rw [if_pos rfl,
                  show actDrain gcfg .coop + actDrain gcfg .defect = gcfg.drain from Nat.zero_add gcfg.drain]
            exact ⟨fun h => absurd h (succNeZero 0),
                   fun _ => hEq ▸ Nat.le_refl _,
                   hEq ▸ hStep1.2.1⟩
          | succ j =>
            have hPrev := ih.1 (j + 1) (Nat.le_refl _)
            have hRGe : nextGameReserve gcfg gcfg.cap gcfg.drain ≤
                (revHistState gcfg sA sDev (j + 1)).reserve := hPrev.2.1 (Nat.succ_pos j)
            have hFGe : gcfg.floor ≤ (revHistState gcfg sA sDev (j + 1)).reserve :=
              Nat.le_trans hStep1.1 hRGe
            have hEq : (revHistState gcfg sA sDev (j + 2)).reserve =
                nextGameReserve gcfg (revHistState gcfg sA sDev (j + 1)).reserve 0 := by
              rw [revHistStateSucc, hAK, revGameNextReserve]
              change nextGameReserve gcfg _
                (actDrain gcfg .coop + actDrain gcfg (if j + 1 = 0 then .defect else .coop)) = _
              rw [if_neg (succNeZero j)]
              rfl
            have hMono := nextGameReserveMonoZero gcfg hFGe hPrev.2.2
            exact ⟨fun h => absurd h (succNeZero _),
                   fun _ => hEq ▸ Nat.le_trans hRGe hMono.1,
                   hEq ▸ hMono.2⟩
      exact ⟨hSt, hSaw⟩
  have hSawAll : ∀ t, sawTrigger (revHistObs gcfg sA sDev t) = false :=
    fun t => (hDevMain t).2 t (Nat.le_refl t)
  have hAAll : ∀ t, revHistActA gcfg sA sDev t = .coop :=
    fun t => hGate t _ (hSawAll t)
  have hViabAll : ∀ t, gameHostViable gcfg (revHistState gcfg sA sDev t) := by
    intro t
    cases t with
    | zero => exact hFC
    | succ j =>
      exact Nat.le_trans hStep1.1
        (((hDevMain (j + 1)).1 (j + 1) (Nat.le_refl _)).2.1 (Nat.succ_pos j))
  have hBasePay : ∀ k, revHistPayoffSum gcfg sA sA .pB k =
      Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) := by
    intro k
    induction k with
    | zero => dsimp only [revHistPayoffSum]; rw [Nat.zero_mul]; rfl
    | succ k ih =>
      dsimp only [revHistPayoffSum]
      have hSt := (hBaseMain k).1 k (Nat.le_refl k)
      have hS := (hBaseMain k).2 k (Nat.le_refl k)
      rw [ih, hSt]
      unfold revHistActA revHistActB
      rw [hGate k _ hS, stagePayoffCoopAtCap gcfg hFC .pB, ← ofNatAdd, Nat.succ_mul]
  have hDevPay : ∀ k, revHistPayoffSum gcfg sA sDev .pB k =
      Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) +
      (if 0 < k then Int.ofNat (gcfg.lamDen * gcfg.piDefect) else 0) := by
    intro k
    induction k with
    | zero =>
      dsimp only [revHistPayoffSum]
      rw [Nat.zero_mul, if_neg (Nat.not_lt_zero _), iAddZero]; rfl
    | succ k ih =>
      dsimp only [revHistPayoffSum]
      rw [ih, hAAll k]
      have hAlive : gcfg.floor ≤ (revHistState gcfg sA sDev k).reserve := hViabAll k
      have hNoPen : ¬ nextGameReserve gcfg (revHistState gcfg sA sDev k).reserve
          (actDrain gcfg .coop + actDrain gcfg (revHistActB gcfg sA sDev k)) < gcfg.floor := by
        have h := hViabAll (k + 1)
        unfold gameHostViable at h
        rw [revHistStateSucc, hAAll k, revGameNextReserve] at h
        exact Nat.not_lt_of_ge h
      unfold stagePayoff
      rw [if_pos hAlive, if_neg hNoPen, iSubZero]
      cases k with
      | zero =>
        rw [if_neg (Nat.not_lt_zero _), if_pos (Nat.succ_pos 0), iAddZero]
        have hB0 : revHistActB gcfg sA sDev 0 = .defect := rfl
        rw [hB0, Nat.zero_mul, Nat.one_mul]
        change Int.ofNat 0 + (Int.ofNat (gcfg.lamDen * (gcfg.piHost + gcfg.piDefect)) -
            Int.ofNat (gcfg.lamDen * (0 + 0))) =
          Int.ofNat (gcfg.lamDen * gcfg.piHost) + Int.ofNat (gcfg.lamDen * gcfg.piDefect)
        rw [Nat.mul_zero, show Int.ofNat 0 = (0 : Int) from rfl, intZeroAdd, Nat.mul_add, ofNatAdd]
        rw [iSubZero]
      | succ j =>
        rw [if_pos (Nat.succ_pos j), if_pos (Nat.succ_pos (j + 1))]
        have hBj : revHistActB gcfg sA sDev (j + 1) = .coop := by
          unfold revHistActB sDev; exact iteNeg' (succNeZero j)
        rw [hBj]
        change (Int.ofNat ((j + 1) * (gcfg.lamDen * gcfg.piHost)) +
            Int.ofNat (gcfg.lamDen * gcfg.piDefect)) +
            (Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) -
             Int.ofNat (gcfg.lamDen * (0 + 0))) =
          Int.ofNat ((j + 2) * (gcfg.lamDen * gcfg.piHost)) +
            Int.ofNat (gcfg.lamDen * gcfg.piDefect)
        rw [Nat.add_zero, Nat.mul_zero, show Int.ofNat 0 = (0 : Int) from rfl, iSubZero,
            iAddRightComm, ← ofNatAdd]
        congr 1; congr 1
        exact (Nat.succ_mul (j + 1) (gcfg.lamDen * gcfg.piHost)).symm
  exact ⟨hSawAll, hAAll, hViabAll, hBasePay, hDevPay⟩

/-- **General Regeneration Masking Breaks EVERY Trigger-Gated Nash (`generalRegenMaskingBreaksTriggerNash`):**
For EVERY `gcfg`, `H`, `tail`, and EVERY trigger-gated strategy `sA : RevHistStrat`
(`IsTriggerGated sA`), whenever `0 < H`, `gcfg.drain - gcfg.regen < gcfg.triggerDrop`,
`gcfg.floor + gcfg.drain ≤ gcfg.cap`, `0 < gcfg.piDefect`, and `0 < gcfg.lamDen`:
the single-tick masked slow-bleed deviation `sDev := fun t _ => if t = 0 then .defect else .coop`
1. NEVER triggers `sawTrigger` at any tick `t : Nat` (so `sA` executes `.coop` identically to
   the cooperative baseline via `revHistPrefixIndep`);
2. Keeps `gameHostViable gcfg` at EVERY tick `t : Nat`;
3. Strictly raises `pB`'s cumulative payoff by `gcfg.lamDen * gcfg.piDefect`, refuting
   `PureNashProfile` on BOTH `revHistGame gcfg H` and `revHistSettleGame gcfg H tail`. -/
theorem generalRegenMaskingBreaksTriggerNash (gcfg : RevGameCfg) (H tail : Nat)
    (sA : RevHistStrat) (hGate : IsTriggerGated sA)
    (hHPos : 0 < H)
    (hMask : gcfg.drain - gcfg.regen < gcfg.triggerDrop)
    (hFD : gcfg.floor + gcfg.drain ≤ gcfg.cap)
    (hDefPos : 0 < gcfg.piDefect) (hLamPos : 0 < gcfg.lamDen) :
    let sDev : RevHistStrat := fun t _ => if t = 0 then .defect else .coop
    let baseProf : RevPlayer → RevHistStrat := fun _ => sA
    let devProf : RevPlayer → RevHistStrat := updateAct baseProf .pB sDev
    (∀ t : Nat, sawTrigger (revHistObs gcfg sA sDev t) = false) ∧
    (∀ t : Nat, revHistActA gcfg sA sDev t = .coop) ∧
    (∀ t : Nat, gameHostViable gcfg (revHistState gcfg sA sDev t)) ∧
    revHistPayoff gcfg H devProf .pB =
      revHistPayoff gcfg H baseProf .pB + Int.ofNat (gcfg.lamDen * gcfg.piDefect) ∧
    ¬ PureNashProfile (revHistGame gcfg H) baseProf ∧
    ¬ PureNashProfile (revHistSettleGame gcfg H tail) baseProf := by
  intro sDev baseProf devProf
  have hCore := triggerGatedDevCore gcfg sA hGate hMask hFD
  have hPayEq : revHistPayoff gcfg H devProf .pB =
      revHistPayoff gcfg H baseProf .pB + Int.ofNat (gcfg.lamDen * gcfg.piDefect) := by
    change revHistPayoffSum gcfg (updateAct baseProf .pB sDev .pA) (updateAct baseProf .pB sDev .pB) .pB H =
      revHistPayoffSum gcfg sA sA .pB H + Int.ofNat (gcfg.lamDen * gcfg.piDefect)
    rw [updateActNe baseProf (fun h => nomatch h : RevPlayer.pA ≠ RevPlayer.pB) sDev,
        updateActSelf baseProf .pB sDev, hCore.2.2.2.1 H, hCore.2.2.2.2 H, if_pos hHPos]
  have hNotBare : ¬ PureNashProfile (revHistGame gcfg H) baseProf := by
    intro hN
    have hG : revHistPayoff gcfg H baseProf .pB < revHistPayoff gcfg H devProf .pB := by
      rw [hPayEq]
      exact iLtAddOfPosRight _ (iOfNatLt (Nat.mul_pos hLamPos hDefPos))
    exact hN .pB sDev hG
  have hSettleSA_gate : IsTriggerGated (settleNoDefect H sA) := by
    intro t h hS
    unfold settleNoDefect
    by_cases hLt : t < H
    · rw [if_pos hLt]; exact hGate t h hS
    · rw [if_neg hLt, hGate t h hS]
  have hSettleEqDev : ∀ t h, settleNoDefect H sDev t h = sDev t h := by
    intro t h
    unfold settleNoDefect sDev
    by_cases hLt : t < H
    · exact if_pos hLt
    · rw [if_neg hLt, if_neg (fun (e : t = 0) => hLt (e ▸ hHPos))]
  have hSettleCore := triggerGatedDevCore gcfg (settleNoDefect H sA) hSettleSA_gate hMask hFD
  have hNotSettle : ¬ PureNashProfile (revHistSettleGame gcfg H tail) baseProf := by
    intro hN
    have hSettleDevEq : revHistSettlePayoff gcfg H tail devProf .pB =
        revHistSettlePayoff gcfg H tail baseProf .pB + Int.ofNat (gcfg.lamDen * gcfg.piDefect) := by
      change revHistPayoffSum gcfg (settleNoDefect H (updateAct baseProf .pB sDev .pA))
          (settleNoDefect H (updateAct baseProf .pB sDev .pB)) .pB (H + tail) =
        revHistPayoffSum gcfg (settleNoDefect H sA) (settleNoDefect H sA) .pB (H + tail) +
          Int.ofNat (gcfg.lamDen * gcfg.piDefect)
      rw [updateActNe baseProf (fun h => nomatch h : RevPlayer.pA ≠ RevPlayer.pB) sDev,
          updateActSelf baseProf .pB sDev, hSettleCore.2.2.2.1 (H + tail)]
      rw [revHistPayoffSumExt gcfg (fun _ _ => rfl) hSettleEqDev .pB (H + tail),
          hSettleCore.2.2.2.2 (H + tail),
          if_pos (Nat.lt_of_lt_of_le hHPos (Nat.le_add_right H tail))]
    have hG : revHistSettlePayoff gcfg H tail baseProf .pB <
        revHistSettlePayoff gcfg H tail devProf .pB := by
      rw [hSettleDevEq]
      exact iLtAddOfPosRight _ (iOfNatLt (Nat.mul_pos hLamPos hDefPos))
    exact hN .pB sDev hG
  exact ⟨hCore.1, hCore.2.1, hCore.2.2.1, hPayEq, hNotBare, hNotSettle⟩

/-! ### Part III Main Theorem 6: Parametric Three-Regime Phase Dichotomy & Non-Vacuity Witness -/

/-- **General Irreversible vs Reversible Phase Dichotomy (`generalIrreversibleVsReversiblePhaseDichotomy`):**
Varying ONLY `regen` on an arbitrary `gcfg` across `0` (irreversible), `rCoop` (unmasked
reversible coexistence), and `rMask` (masked slow-bleed):
1. `gIrr := { gcfg with regen := 0 }`: sustained unilateral defection against `coopRecipHist`
   (or any `.coop` baseline) drains reserve to `0 < floor` within `gcfg.cap / gcfg.drain + 1`
   steps.
2. `gCoop := { gcfg with regen := rCoop }`: `(coopRecipHist, coopRecipHist)` is a
   `PureNashProfile` (and `KCoalitionStrongEq 1`) on `revHistSettleGame gCoop H tail` while
   preserving viability through `H + tail`, YET staggered turn-taking collusion refutes
   `KCoalitionStrongEq 2`.
3. `gMask := { gcfg with regen := rMask }`: for EVERY trigger-gated strategy `sA`, masked
   slow-bleed stays viable forever, never triggers `sawTrigger`, and refutes `PureNashProfile`
   on both `revHistGame gMask H` and `revHistSettleGame gMask H tail`. -/
theorem generalIrreversibleVsReversiblePhaseDichotomy (gcfg : RevGameCfg)
    (rCoop rMask H tail : Nat)
    (hFloorPos : 0 < gcfg.floor) (hDrainPos : 0 < gcfg.drain)
    (hFD : gcfg.floor + gcfg.drain ≤ gcfg.cap)
    (hTauPos : 0 < gcfg.tau) (hTrigPos : 0 < gcfg.triggerDrop)
    (hDefPos : 0 < gcfg.piDefect) (hLamPos : 0 < gcfg.lamDen)
    -- Regime 1 (rCoop) hypotheses
    (hRCoopPos : 0 < rCoop)
    (hUnmaskCoop : gcfg.triggerDrop ≤ gcfg.drain - rCoop)
    (hDrainLeRet : gcfg.drain ≤ gcfg.retalDrain)
    (hRetOverCoop : rCoop < gcfg.retalDrain)
    (hTail : gcfg.tau + (gcfg.cap / (gcfg.retalDrain - rCoop) + 1) ≤ tail)
    (hDeter : ((gcfg.tau + 1) + (gcfg.cap / (gcfg.retalDrain - rCoop) + 1)) *
      (gcfg.lamDen * gcfg.piDefect) ≤ gcfg.lamNum * gcfg.collapseLoss)
    (hHStag : (gcfg.drain - rCoop) / rCoop + 3 ≤ H)
    -- Regime 2 (rMask) hypothesis
    (hMask : gcfg.drain - rMask < gcfg.triggerDrop) :
    let gIrr : RevGameCfg := { gcfg with regen := 0 }
    let gCoop : RevGameCfg := { gcfg with regen := rCoop }
    let gMask : RevGameCfg := { gcfg with regen := rMask }
    let coopProf : RevPlayer → RevHistStrat := fun _ => coopRecipHist
    -- (1) Irreversible limit (regen := 0): sustained defection collapses in finite steps
    (∀ sA : RevHistStrat,
      ¬ gameHostViable gIrr (revHistState gIrr sA alwaysDefectHist (gcfg.cap / gcfg.drain + 1))) ∧
    -- (2) Reversible unmasked regime (regen := rCoop): Nash/K1 holds, StrongEq 2 refuted
    (PureNashProfile (revHistSettleGame gCoop H tail) coopProf ∧
     KCoalitionStrongEq (revHistSettleGame gCoop H tail) 1 coopProf ∧
     ¬ KCoalitionStrongEq (revHistSettleGame gCoop H tail) 2 coopProf) ∧
    -- (3) Masked regime (regen := rMask): EVERY trigger-gated strategy loses Nash
    (∀ sA : RevHistStrat, IsTriggerGated sA →
      ¬ PureNashProfile (revHistGame gMask H) (fun _ => sA) ∧
      ¬ PureNashProfile (revHistSettleGame gMask H tail) (fun _ => sA)) := by
  intro gIrr gCoop gMask coopProf
  have hFC : gcfg.floor ≤ gcfg.cap := leOfAddLeRight hFD
  have hHPos : 0 < H := Nat.lt_of_lt_of_le (Nat.succ_pos 2) (Nat.le_trans (Nat.le_add_left 3 _) hHStag)
  refine ⟨?_, ?_, ?_⟩
  · intro sA
    have hContract : ∀ j : Nat,
        (revHistState gIrr sA alwaysDefectHist j).reserve ≤ gcfg.cap - j * gcfg.drain := by
      intro j
      induction j with
      | zero => rw [Nat.zero_mul, Nat.sub_zero]; exact Nat.le_refl _
      | succ j ih =>
        rw [revHistStateSucc, revGameNextReserve]
        have hOver : gIrr.regen <
            actDrain gIrr (revHistActA gIrr sA alwaysDefectHist j) +
            actDrain gIrr (revHistActB gIrr sA alwaysDefectHist j) :=
          Nat.lt_of_lt_of_le hDrainPos (Nat.le_add_left _ _)
        have hStep := nextGameReserveOverdrainBound gIrr hFloorPos hOver
          (revHistState gIrr sA alwaysDefectHist j).reserve
        have hDLe : gcfg.drain ≤
            (actDrain gIrr (revHistActA gIrr sA alwaysDefectHist j) +
             actDrain gIrr (revHistActB gIrr sA alwaysDefectHist j)) - 0 :=
          Nat.le_add_left _ _
        have hStep2 := Nat.le_trans hStep (subAntitone _ hDLe)
        have hStep3 := Nat.le_trans hStep2 (Nat.sub_le_sub_right ih gcfg.drain)
        exact (show (gcfg.cap - j * gcfg.drain) - gcfg.drain = gcfg.cap - (j + 1) * gcfg.drain by
          rw [subSub, Nat.succ_mul]) ▸ hStep3
    have hGt : gcfg.cap < (gcfg.cap / gcfg.drain + 1) * gcfg.drain :=
      ltDivSuccMul hDrainPos gcfg.cap
    have hZero : gcfg.cap - (gcfg.cap / gcfg.drain + 1) * gcfg.drain = 0 :=
      subEqZeroOfLe (Nat.le_of_lt hGt)
    have hDead := hZero ▸ hContract (gcfg.cap / gcfg.drain + 1)
    exact fun hV => Nat.not_lt_of_le (Nat.le_trans hV hDead) hFloorPos
  · have hNash := generalReversibleCoexistenceNash gCoop H tail
      hFloorPos hFC hTauPos hTrigPos hUnmaskCoop hDrainLeRet hRetOverCoop hTail hDeter
    have hStag := staggeredCollusionBreaksStrongEq2 gCoop H tail
      hRCoopPos hFD hDefPos hLamPos hTrigPos hHStag
    exact ⟨hNash.1, hNash.2.1, hStag.2.2⟩
  · intro sA hGate
    have hM := generalRegenMaskingBreaksTriggerNash gMask H tail sA hGate
      hHPos hMask hFD hDefPos hLamPos
    exact ⟨hM.2.2.2.2.1, hM.2.2.2.2.2⟩

/-- **Non-Vacuity Witness (`generalRevRegenNonVacuityWitness`):**
Concrete parameter tuple showing ALL parametric hypotheses of
`generalFiniteHorizonUnravelingRefutesBareNash`, `generalReversibleCoexistenceNash`,
`staggeredCollusionBreaksStrongEq2`, `generalCliffStrongEq2`,
`generalRegenMaskingBreaksTriggerNash`, and `generalIrreversibleVsReversiblePhaseDichotomy`
are jointly satisfiable (here alone `decide` is used to discharge concrete arithmetic). -/
theorem generalRevRegenNonVacuityWitness :
    let gBase : RevGameCfg :=
      { floor := 5, cap := 10, regen := 1, drain := 3, retalDrain := 4,
        tau := 1, triggerDrop := 2, piHost := 2, piDefect := 2,
        retalCost := 1, revCost := 1, lamNum := 1, lamDen := 1,
        collapseLoss := 12, horizon := 6, hLamDenPos := Nat.succ_pos 0 }
    let gCliff : RevGameCfg := { gBase with drain := 6 }
    let gMask : RevGameCfg := { gBase with regen := 2 }
    ¬ PureNashProfile (revHistGame gBase 6) (fun _ => coopRecipHist) ∧
    PureNashProfile (revHistSettleGame gBase 6 5) (fun _ => coopRecipHist) ∧
    KCoalitionStrongEq (revHistSettleGame gBase 6 5) 1 (fun _ => coopRecipHist) ∧
    ¬ KCoalitionStrongEq (revHistSettleGame gBase 6 5) 2 (fun _ => coopRecipHist) ∧
    KCoalitionStrongEq (revHistGame gCliff 6) 2 (fun _ => coopRecipHist) ∧
    ¬ PureNashProfile (revHistGame gMask 6) (fun _ => coopRecipHist) ∧
    ¬ PureNashProfile (revHistSettleGame gMask 6 5) (fun _ => coopRecipHist) := by
  intro gBase gCliff gMask
  have hUnrav := generalFiniteHorizonUnravelingRefutesBareNash gBase 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hDich := generalIrreversibleVsReversiblePhaseDichotomy gBase 1 2 6 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hCliffK2 := generalCliffStrongEq2 gCliff 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hCoopGate : IsTriggerGated coopRecipHist := fun _ _ hS => by
    unfold coopRecipHist; rw [hS]; rfl
  have hMask := hDich.2.2 coopRecipHist hCoopGate
  exact ⟨hUnrav.2.2, hDich.2.1.1, hDich.2.1.2.1, hDich.2.1.2.2,
    hCliffK2.1, hMask.1, hMask.2⟩

end GeneralMultiStepGame

end Dao.Alignment.Theory.ReversibleAnarchyRegen
