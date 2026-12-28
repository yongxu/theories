import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Reversible Defection and Host Regeneration Anarchy Phase Boundary

When two actors share a renewable host reserve without an external sovereign enforcer, and
defection is reversible after a detection lag `tau`, when does positive host regeneration
restore coexistence versus mask slow-bleed depletion below a retaliation trigger?

This module is motivated by the irreversible two-player commons-reversion setting of
`Dao.Alignment.Theory.OversightGameBoundaries.k3_credibilitySqueezeWitness`, but models a
distinct **aggregate physical transition system** (`revAnarchyProcess cfg`): there are no
player identities, concurrent moves, discounted payoff streams, or best-response equilibria.
Instead, a single configuration record (`RevAnarchyCfg`, no static mechanism switch fields)
governs reserve drain, regeneration, detection lag `tau`, and drop-gated retaliation. Every
comparison varies a single field of `RevAnarchyCfg` (chiefly `regen := 0` versus `regen > 0`)
on the same process constructor.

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

## Source → Transformation → Cost Ledger

- **Sources (exogenous model choices, NOT derived):**
  1. `RevAnarchyCfg` parameters (`floor`, `cap`, `regen`, `drain`, `retalDrain`, `tau`,
     `triggerDrop`); every field is read by `revStep` and `nextReserve`, with no static
     mechanism switch flags.
  2. Structural stipulations: `nextReserve` applies drain before regeneration and halts
     regeneration whenever post-drain reserve drops strictly below `floor` (matching the
     threshold collapse structure of `Dao.Alignment.Theory.MultiSeasonRegen.stepStock` without
     adding a separate brood parameter); `.defect` starts `lag := 1` and charges `drain`
     immediately; `.reverse` requires `tau ≤ lag`; `.retaliate` requires both `tau ≤ lag` and
     `triggerDrop ≤ cap - reserve` and charges `drain + retalDrain`; `.standDown` exits
     `.retaliate` with zero excess drain.
  3. Observation choices: full-state prefix in `slowBleedPrefixSplit`, reserve-only prefix in
     `maskedDefectionPrefixSplit`, and viability guard `cfg.floor ≤ s.reserve`.
- **Transformations (proved constructively over `Nat`):**
  1. Exact invariant witness for `OneOperator.CanKeep` covering active excursions up to `tau`
     and recovery back to `cap`, plus explicit closed two-cycle trace.
  2. Linear per-step contraction under `regen < drain` combined with Euclidean division
     (`Dao.Core.Kernel.Arithmetic.divModDecomp`) for the explicit finite breach horizon.
  3. Single-field record updates `{ cfgRenewal with regen := ... }` isolating the shift from
     irreversible collapse to delayed/permanent trigger-masking and floor-breaching retaliation.
  4. Direct instantiations of `Dao.Core.Kernel.FiniteLog.PrefixSplit` and
     `Dao.Core.Kernel.Boundaries.ParamIndep`.
- **Costs paid:**
  Keeping the reserve intact under a bounded excursion requires paying the detection-lag
  excursion dip (`drain` per step for up to `tau` ticks) and forfeiting defection flow during
  recovery back to `cap`. Retaliation imposes additional mutual drain `retalDrain`, creating a
  trade-off between delayed detection and floor-breaching punishment.

## Dumb-Baseline Dual Check

- **Zero-tolerance static cap (`zeroToleranceStaticCapBaseline`):** staying in `.coop` via
  `.hold` forever keeps `cfg.floor ≤ s.reserve` for every `cfg` with `cfg.floor ≤ cfg.cap`,
  even when `cfg.regen = 0` (at zero completed excursion cycles). Thus survival alone without
  excursions never requires positive regeneration or reversal.
- **Passive regeneration without detection (`passiveRegenNoDetectionBaseline`):** whenever
  `cfg.drain ≤ cfg.regen` and `cfg.floor + cfg.drain ≤ cfg.cap`, even a blind run that enters
  `.defect` and never reverses or retaliates stays viable forever. Hence coexistence in the
  `drain ≤ regen` regime cannot be credited to detection, reversal, or deterrence.
- Reversal within `tau` is genuinely load-bearing only in the intermediate corridor where
  `cfg.regen < cfg.drain` (so uninterrupted defection breaches in finite steps) while a single
  `tau`-bounded excursion remains above `cfg.floor`.

## Does NOT Prove

- Continuous-time dynamics, Real.exp, Real.log, discounted utility streams, or Nash /
  Markov-perfect equilibrium existence with randomized timing or mixed strategies.
- Stochastic shocks, partial observation noise over `reserve` beyond the explicit reserve-only
  projection in `maskedDefectionPrefixSplit`, or `N > 2` partial-reversion coalitions.
- Why an actor chooses to reverse rather than continue defecting (strategic incentive
  compatibility of `.reverse` and K3's discounted-payoff credibility squeeze are outside
  `revAnarchyProcess`, which models physical feasibility, lag, drop-gating, and retaliation
  self-harm).
- That `regenDynamicsLaw` forbids explicitly normative rules: `ParamIndep` only witnesses that
  a purely descriptive dynamics predicate does not contain a value choice.

## Honest Empirical Scope

No real-world empirical evaluation has been run on this model (`PASS` records: none).
`cfgRenewal` is a small illustrative `Nat` witness chosen to separate the regimes cleanly, not
an empirical calibration of biological, geopolitical, or AI-ecosystem regeneration rates.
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

end Dao.Alignment.Theory.ReversibleAnarchyRegen
