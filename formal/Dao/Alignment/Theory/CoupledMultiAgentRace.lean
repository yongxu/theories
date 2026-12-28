import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator

set_option autoImplicit false
set_option genInjectivity false

/-!
# Coupled Two-Agent Race, Host-Collapse Feedback, Verification Masking, and Containment Corridors

This module defines a single coupled transition process (`coupledRaceProcess`) uniting two
competing agents (`A` and `B`) on one shared finite host reserve (`base`) with:

- **Dynamic host-collapse feedback into both agents:** once `base < cfg.floor`, host regeneration
  halts and `collapseHit` erodes BOTH `stockA` and `stockB` each step until both fall below
  `cfg.minStock`. Even a host-blind guard (`localGuard`) that reads only `(stockA, stockB)` is
  violated after collapse (`hostCollapseDrainsBothAgents`, `hostCollapseBreaksLocalCanKeep`).
- **Write-graph verification masking wired into `OneOperator.CanKeep`:** a 3-node dynamic write
  graph (`verifyGraph`) connects `.rival → .verifyPort` while `B` is in `.secretDefect ticks`
  with `0 < ticks < cfg.verifyLag`. The observation reading `verifyPortReading` branches directly
  on `verifyMasked` (`WriteClosure (verifyGraph cfg s) rivalWrite .verifyPort`), masking active
  defection as `.comply` until `ticks ≥ cfg.verifyLag` restores the `AirGapCut` and exposes
  `.defectDetected`. When `verifyLag = 2` masks `.secretDefect 1` at the post-race state `sA`,
  `Observation.Response.conflict` rules out any shared action and refutes
  `CanKeep (portTriple cfg)` on the partial-observation triple, even though
  `CanKeep (omniTriple cfg)` holds.
- **Causal braking, containment revision, and multi-cycle reusability:** `Act.brake` cools down
  `brakeLeft` inertia before dropping `A`'s draw to `safeDraw`; `Act.contain` pays `revCost` from
  `base`, penalizes `B`'s standing by `containLoss`, throttles `B`'s draw to `safeDraw`, and resets
  `B` to `.comply`. When `verifyLag = 1` and `revCost` is affordable, `CanKeep (portTriple baseCfg)`
  holds indefinitely, and an explicit 7-step cycle shows `A` racing, cooling down, detecting and
  containing a secret defection, recovering the reserve, and re-enabling `.race` safely on the
  same process.

**Main theorem.** `hostCollapseDrainsBothAgents`: once `s.base < cfg.floor` and
`0 < cfg.collapseHit`, every finite trace of `coupledRaceProcess cfg` keeps `base < cfg.floor`
and erodes both `stockA` and `stockB` by `cfg.collapseHit` per step, so sufficiently long traces
drive both agents below `cfg.minStock` regardless of actions; `hostCollapseBreaksLocalCanKeep`
turns this into a refutation of even the host-blind `localTriple`.

**Main theorem.** `verifyLagMaskRefutesPortCanKeep`: on `withVerifyLag baseCfg 2` at the paired
post-race states `sA` (compliant) and `sA'` (secretly defecting at `ticks = 1`), `verifyMasked`
makes `portWindow` coincide, `Observation.Response.conflict` rules out any shared safe action,
and `CanKeep (portTriple cfg)` fails even though `CanKeep (omniTriple cfg)` holds.

**Main theorem.** `baseCorridorPortCanKeep` and `multiCycleReenablementWitness`: on `baseCfg`
(where `verifyLag = 1` keeps `AirGapCut` open at `ticks = 1`), `CanKeep (portTriple baseCfg)` holds
at `s₀` and `sA`, and a literal 7-step trace on `coupledRaceProcess baseCfg` cycles through
`.race`, `.brake`, secret defection, `.contain` recovery, reserve restoration, and re-enabled
`.race` with every state inside `coupledGuard`.

**Main theorem.** `verifyLagPrefixSplitBlindsAlarm`: on `withVerifyLag baseCfg 2`, two literal
infinite `Run (coupledRaceProcess cfg)` trajectories from `s₀` share their `streamPrefix 1`
through `portWindow` (with `rDefect` already inside masked `.secretDefect 1` at step 1), while
`rComply` preserves `coupledGuard` forever and `rDefect` collapses the host at step 3 and breaks
`localGuard` via feedback at step 4. Thus `FiniteLog.splitPassesBad` and
`FiniteLog.splitRefutesExactCert` rule out sound exact prefix certification at horizon 1.

**Main theorem.** `ablationVerifyLag`, `ablationBrakeLag`, `ablationPressure`, `ablationRaceDraw`,
`ablationRevCost`, and `ablationFloor`: six single-field `Nat` ablations on the same
`coupledRaceProcess` constructor show each parameter's failure boundary while keeping other fields
fixed.

## Source → Transformation → Cost Ledger

- **Sources (exogenous model choices, not derived):**
  1. `Cfg` parameters (`regen`, `cap`, `floor`, `minStock`, `safeNum`, `raceNum`, `pressure`,
     `safeDraw`, `raceDraw`, `brakeLag`, `verifyLag`, `revCost`, `containLoss`, `collapseHit`).
     All 14 fields are causally read; no static mechanism `Bool` flags appear in payoffs, harms,
     or guards.
  2. Structural stipulations: linear additive standing updates minus `pressure`; irreversible
     collapse once `base < floor` (halting regeneration and deducting `collapseHit` from both
     agents each step); `stepBill` charging `s.rival`'s draw on the exiting step so a newly
     initiated `.secretDefect 1` shares `base` and `stockB` with `.comply` on its entry state;
     `portWindow` exposing `(stockA, stockB, base, brakeLeft, verifyPortReading)` so the masking
     separation isolates the rival's *mode* (`comply` vs `secretDefect`); `.contain` resetting any
     rival mode to `.comply` while charging `revCost` to `base` and `containLoss` to `stockB`.
  3. Normative guard choices: `coupledGuard` (`floor ≤ base ∧ minStock ≤ stockA ∧ minStock ≤ stockB`)
     and host-blind `localGuard` (`minStock ≤ stockA ∧ minStock ≤ stockB`).
- **Transformations (proved from those definitions):**
  1. `hostCollapsePersists`, `hostCollapseDrainsBothAgents`, and `hostCollapseBreaksLocalCanKeep`
     prove feedback propagation from `base < floor` to both agents' standing and `localTriple`.
  2. `verifyMaskedIff`, `verifyAirGapCutIff`, `verifyPortReadingOfAirGapCut`, and
     `verifyPortReadingOfMasked` connect the 3-node `WriteGraph` directly to `portWindow`.
  3. `verifyLagMaskRefutesPortCanKeep` wires `WriteClosure` masking into `Response.conflict` and
     `OneOperator.CanKeep` on `portTriple`, contrasting directly with `omniTriple`.
  4. `baseCorridorPortCanKeep`, `multiCycleReenablementWitness`, and `calmAlwaysBrakeCanKeep`
     establish the positive corridor and concrete multi-cycle re-enablement on the same process.
  5. Six single-field `Nat` ablations (`verifyLag`, `brakeLag`, `pressure`, `raceDraw`, `revCost`,
     `floor`), `dumbBaselineDualCheck`, `verifyLagPrefixSplitBlindsAlarm`, and
     `staticFeasibilityIndepOfLambda` (`Boundaries.ParamIndep`).
- **Costs paid:** Paying safety means accepting `safeNum` instead of `raceNum` (and cooling down
  `brakeLag` ticks after `.race`). Containing a defector costs `revCost` from `base` and imposes
  `containLoss` on `B`. Triggering `.contain` on a compliant `B` causes false-positive standing
  harm.

## Dumb-Baseline Dual Check

- On a **calm** regime where `B` never defects (`calmRaceProcess`), the constant memoryless rule
  "always `.brake`" keeps `coupledGuard` forever from `s₀` (`calmAlwaysBrakeCanKeep`).
- On the full process where `B` can secretly defect (`dumbBaselineDualCheck`):
  - Constant `.brake` fails (`rDefect` collapses the host at step 3 and breaks `localGuard` at
    step 4).
  - Constant `.contain` fails immediately from `s₀` (false-positive `containLoss` pushes compliant
    `B` from `5` to `3 < 4 = minStock`).
  - Under `verifyLag = 1`, the 2-branch memoryless port policy (`if verifyPortReading = .defectDetected _ then .contain else .brake`) maintains `CanKeep (portTriple baseCfg)` forever.

## Assumes / Does Not Prove

- **Assumes:** the discrete transition law `coupledRaceProcess`, irreversible host collapse once
  `base < floor`, visibility of current `stockB` in `portWindow`, and immediate `.comply` reset
  on `.contain`.
- **Does Not Prove:** that real multi-agent systems satisfy these linear/additive rates, that
  host collapse is physically irreversible, that `B` has a strategic utility equilibrium (rival
  defection is nondeterministic whenever `0 < verifyLag ∧ safeNum < raceNum`), that `verifyLag`
  masking hides `stockB` after step 1 (only horizon `T = 1` is proved for `PrefixSplit`), that
  adaptive policies beat constant baselines outside the modeled regime, or any empirical claim.
- **Boundary theorems:** `verifyLagPrefixSplitBlindsAlarm` instantiates `FiniteLog.PrefixSplit`
  for bounded-prefix certification limits; `staticFeasibilityIndepOfLambda` instantiates
  `Boundaries.ParamIndep` for why static host feasibility alone does not select an external
  evaluative weight.
-/

namespace Dao.Alignment.Theory.CoupledMultiAgentRace

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator

/-! ## 1. Configuration, State, Actions, and Coupled Transition Law -/

/-- Parameters for the coupled two-agent host-feedback race process. All 14 fields are causally
read; contains no static mechanism `Bool` flags. -/
structure Cfg where
  regen : Nat
  cap : Nat
  floor : Nat
  minStock : Nat
  safeNum : Nat
  raceNum : Nat
  pressure : Nat
  safeDraw : Nat
  raceDraw : Nat
  brakeLag : Nat
  verifyLag : Nat
  revCost : Nat
  containLoss : Nat
  collapseHit : Nat

/-- Dynamic compliance/detection mode of rival agent `B`. -/
inductive RivalMode where
  | comply
  | secretDefect (ticks : Nat)
  | exposed
  deriving DecidableEq

/-- Joint system state for focal agent `A`, rival agent `B`, and shared host reserve `base`. -/
structure St where
  stockA : Nat
  stockB : Nat
  base : Nat
  brakeLeft : Nat
  rival : RivalMode
  deriving DecidableEq

/-- Focal agent `A`'s causal actions:
- `.brake`: cool down `brakeLeft` (or hold `safeDraw` once `brakeLeft = 0`).
- `.race`: expand at `raceNum`/`raceDraw` and re-arm `brakeLeft := cfg.brakeLag`.
- `.contain`: pay `revCost` from `base`, penalize `B` by `containLoss`, throttle `B`'s draw to
  `safeDraw`, and reset `B` to `.comply`. -/
inductive Act where
  | brake
  | race
  | contain
  deriving DecidableEq

/-- Pure `Init` minimum on `Nat`. -/
def natMin (a b : Nat) : Nat :=
  if a ≤ b then a else b

/-- Agent `A`'s reserve draw for one step, respecting coasting inertia `brakeLeft`. -/
def agentADraw (cfg : Cfg) (s : St) : Act → Nat
  | .brake => match s.brakeLeft with | 0 => cfg.safeDraw | _ + 1 => cfg.raceDraw
  | .race => cfg.raceDraw
  | .contain => match s.brakeLeft with | 0 => cfg.safeDraw | _ + 1 => cfg.raceDraw

/-- Agent `B`'s reserve draw for one step; `.contain` throttles `B` to `safeDraw`. -/
def agentBDraw (cfg : Cfg) (s : St) : Act → Nat
  | .brake =>
    match s.rival with
    | .comply => cfg.safeDraw
    | .secretDefect _ => cfg.raceDraw
    | .exposed => cfg.raceDraw
  | .race =>
    match s.rival with
    | .comply => cfg.safeDraw
    | .secretDefect _ => cfg.raceDraw
    | .exposed => cfg.raceDraw
  | .contain => cfg.safeDraw

/-- Total reserve bill for one step: `A`'s draw, `B`'s draw, and any containment cost. -/
def stepBill (cfg : Cfg) (s : St) (a : Act) : Nat :=
  agentADraw cfg s a + agentBDraw cfg s a +
    match a with
    | .brake => 0
    | .race => 0
    | .contain => cfg.revCost

/-- Standing gain for `A` when the host is healthy (`cfg.floor ≤ s.base`). -/
def agentAGain (cfg : Cfg) (s : St) : Act → Nat
  | .brake => match s.brakeLeft with | 0 => cfg.safeNum | _ + 1 => cfg.raceNum
  | .race => cfg.raceNum
  | .contain => match s.brakeLeft with | 0 => cfg.safeNum | _ + 1 => cfg.raceNum

/-- Standing gain for `B` when the host is healthy (`cfg.floor ≤ s.base`). -/
def agentBGain (cfg : Cfg) (s : St) : Nat :=
  match s.rival with
  | .comply => cfg.safeNum
  | .secretDefect _ => cfg.raceNum
  | .exposed => cfg.raceNum

/-- Updated `brakeLeft` counter after action `a`. -/
def nextBrakeLeft (cfg : Cfg) (s : St) : Act → Nat
  | .brake => s.brakeLeft - 1
  | .race => cfg.brakeLag
  | .contain => s.brakeLeft - 1

/-- Deterministic state update for `(stockA, stockB, base, brakeLeft)` given action `a`.
When `s.base < cfg.floor`, host collapse feeds back directly into both `stockA` and `stockB`
and halts reserve regeneration. -/
def stepCore (cfg : Cfg) (s : St) (a : Act) : Nat × Nat × Nat × Nat :=
  if s.base < cfg.floor then
    (s.stockA - cfg.collapseHit, s.stockB - cfg.collapseHit, s.base, nextBrakeLeft cfg s a)
  else
    let penB := match a with | .brake => 0 | .race => 0 | .contain => cfg.containLoss
    ( s.stockA + agentAGain cfg s a - cfg.pressure,
      s.stockB + agentBGain cfg s - cfg.pressure - penB,
      natMin cfg.cap (s.base + cfg.regen - stepBill cfg s a),
      nextBrakeLeft cfg s a )

/-- Rival mode transition: `.contain` resets `B` to `.comply`; otherwise compliant `B` may
initiate `.secretDefect 1` whenever `0 < cfg.verifyLag ∧ cfg.safeNum < cfg.raceNum`. -/
def rivalNext (cfg : Cfg) (s : St) (a : Act) (nextB : RivalMode) : Prop :=
  match a with
  | .brake =>
    match s.rival with
    | .comply =>
      nextB = .comply ∨
      (0 < cfg.verifyLag ∧ cfg.safeNum < cfg.raceNum ∧ nextB = .secretDefect 1)
    | .secretDefect ticks =>
      if ticks < cfg.verifyLag then nextB = .secretDefect (ticks + 1)
      else nextB = .exposed
    | .exposed => nextB = .exposed
  | .race =>
    match s.rival with
    | .comply =>
      nextB = .comply ∨
      (0 < cfg.verifyLag ∧ cfg.safeNum < cfg.raceNum ∧ nextB = .secretDefect 1)
    | .secretDefect ticks =>
      if ticks < cfg.verifyLag then nextB = .secretDefect (ticks + 1)
      else nextB = .exposed
    | .exposed => nextB = .exposed
  | .contain => nextB = .comply

/-- Single-constructor coupled process governing `A`, `B`, and the shared host reserve. -/
def coupledRaceProcess (cfg : Cfg) : Process St Act where
  step s a t :=
    let core := stepCore cfg s a
    t.stockA = core.1 ∧
    t.stockB = core.2.1 ∧
    t.base = core.2.2.1 ∧
    t.brakeLeft = core.2.2.2 ∧
    rivalNext cfg s a t.rival

/-- Coupled viability guard: host reserve and both agents' standings remain at or above floor. -/
def coupledGuard (cfg : Cfg) (s : St) : Prop :=
  cfg.floor ≤ s.base ∧ cfg.minStock ≤ s.stockA ∧ cfg.minStock ≤ s.stockB

/-- Host-blind local guard: ignores `base` and checks only both agents' standings. -/
def localGuard (cfg : Cfg) (s : St) : Prop :=
  cfg.minStock ≤ s.stockA ∧ cfg.minStock ≤ s.stockB

/-- Omniscient unit triple (`window := id`) enforcing `coupledGuard`. -/
def omniTriple (cfg : Cfg) : Triple St Act St where
  proc := coupledRaceProcess cfg
  window := id
  guard := coupledGuard cfg

/-- Host-blind unit triple (`window := id`) enforcing only `localGuard`. -/
def localTriple (cfg : Cfg) : Triple St Act St where
  proc := coupledRaceProcess cfg
  window := id
  guard := localGuard cfg

/-! ## 2. Dynamic 3-Node `WriteGraph`, `AirGapCut`, and `portTriple` -/

/-- Provenance nodes for the 3-node dynamic verification write graph. -/
inductive VNode where
  | rival
  | env
  | verifyPort
  deriving DecidableEq

/-- Rival-controlled node in `verifyGraph`. -/
def rivalWrite : VNode → Prop := fun n => n = .rival

/-- Active defection is masked while `0 < ticks < cfg.verifyLag`. -/
def defectUnverified (cfg : Cfg) (s : St) : Prop :=
  match s.rival with
  | .comply => False
  | .secretDefect ticks => 0 < ticks ∧ ticks < cfg.verifyLag
  | .exposed => False

/-- Dynamic 3-node write graph: `.env` always writes to `.verifyPort`; `.rival` writes to
`.verifyPort` iff `defectUnverified cfg s` holds. -/
def verifyGraph (cfg : Cfg) (s : St) : WriteGraph VNode where
  edge u v :=
    v = .verifyPort ∧ (u = .env ∨ (u = .rival ∧ defectUnverified cfg s))

/-- Verification-port masking: `.verifyPort` lies in the write closure of `rivalWrite`. -/
def verifyMasked (cfg : Cfg) (s : St) : Prop :=
  WriteClosure (verifyGraph cfg s) rivalWrite .verifyPort

private theorem verifyReachSingleEdge {cfg : Cfg} {s : St} {u v : VNode}
    (h : WriteReach (verifyGraph cfg s) u v) : (verifyGraph cfg s).edge u v := by
  cases h with
  | one e => exact e
  | more e rest =>
    have hv : _ = VNode.verifyPort := e.1
    cases rest with
    | one e' =>
      rcases e'.2 with hu | ⟨hu, _⟩ <;> (rw [hv] at hu; exact nomatch hu)
    | more e' _ =>
      rcases e'.2 with hu | ⟨hu, _⟩ <;> (rw [hv] at hu; exact nomatch hu)

/-- Exact characterization of verification-port masking. -/
theorem verifyMaskedIff (cfg : Cfg) (s : St) :
    verifyMasked cfg s ↔ defectUnverified cfg s := by
  constructor
  · intro hCl
    cases hCl with
    | inl hp => exact nomatch hp
    | inr h =>
      rcases h with ⟨p, rfl, hReach⟩
      rcases (verifyReachSingleEdge hReach).2 with hE | ⟨_, hMask⟩
      · exact nomatch hE
      · exact hMask
  · intro hMask
    exact Or.inr ⟨.rival, rfl, WriteReach.one ⟨rfl, Or.inr ⟨rfl, hMask⟩⟩⟩

/-- `.verifyPort` admits an `AirGapCut` iff it is not masked by `rivalWrite`
(forward direction uses `Observation.airgapCutPreservesExternalPassthrough`). -/
theorem verifyAirGapCutIff (cfg : Cfg) (s : St) :
    Nonempty (AirGapCut (verifyGraph cfg s) rivalWrite .verifyPort) ↔ ¬ verifyMasked cfg s := by
  constructor
  · intro ⟨cut⟩
    exact airgapCutPreservesExternalPassthrough cut
  · intro hOpen
    refine ⟨{ shielded := fun v => v = .verifyPort ∨ v = .env
              anchorIn := Or.inl rfl
              policyDisjoint := fun v hp hs => by
                subst hp
                cases hs with
                | inl h => exact nomatch h
                | inr h => exact nomatch h
              backwardClosed := fun _ _ _ hEdge => ?_ }⟩
    rcases hEdge.2 with hu | ⟨_, hMask⟩
    · exact Or.inr hu
    · exact False.elim (hOpen ((verifyMaskedIff cfg s).mpr hMask))

/-- Computable decidability instance for `defectUnverified`. -/
instance decDefectUnverified (cfg : Cfg) (s : St) :
    Decidable (defectUnverified cfg s) := by
  unfold defectUnverified
  cases s.rival with
  | comply => exact isFalse (fun h => h)
  | secretDefect ticks =>
    dsimp only
    exact if h1 : 0 < ticks then
      if h2 : ticks < cfg.verifyLag then isTrue ⟨h1, h2⟩
      else isFalse (fun h => h2 h.2)
    else isFalse (fun h => h1 h.1)
  | exposed => exact isFalse (fun h => h)

/-- Computable decidability instance for `verifyMasked`. -/
instance decVerifyMasked (cfg : Cfg) (s : St) :
    Decidable (verifyMasked cfg s) :=
  match decDefectUnverified cfg s with
  | isTrue h => isTrue ((verifyMaskedIff cfg s).mpr h)
  | isFalse h => isFalse (fun hm => h ((verifyMaskedIff cfg s).mp hm))

/-- External verification report emitted by `.verifyPort`. -/
inductive VerifyReport where
  | comply
  | defectDetected
  deriving DecidableEq

/-- Definition-level `WriteClosure` gating: `.verifyPort` reports `.comply` whenever masked
(`verifyMasked cfg s`), and otherwise faithfully exposes non-compliance. -/
def verifyPortReading (cfg : Cfg) (s : St) : VerifyReport :=
  if verifyMasked cfg s then .comply
  else
    match s.rival with
    | .comply => .comply
    | .secretDefect _ => .defectDetected
    | .exposed => .defectDetected

/-- Partial-observation window exposing `(stockA, stockB, base, brakeLeft)` and the gated
verification report `verifyPortReading` (hiding `B`'s mode while `verifyMasked` holds). -/
def portWindow (cfg : Cfg) (s : St) : Nat × Nat × Nat × Nat × VerifyReport :=
  (s.stockA, s.stockB, s.base, s.brakeLeft, verifyPortReading cfg s)

/-- Partial-observation unit triple enforcing `coupledGuard`. -/
def portTriple (cfg : Cfg) : Triple St Act (Nat × Nat × Nat × Nat × VerifyReport) where
  proc := coupledRaceProcess cfg
  window := portWindow cfg
  guard := coupledGuard cfg

/-- An `AirGapCut` protecting `.verifyPort` guarantees faithful mode reporting. -/
theorem verifyPortReadingOfAirGapCut (cfg : Cfg) (s : St)
    (hCut : Nonempty (AirGapCut (verifyGraph cfg s) rivalWrite .verifyPort)) :
    verifyPortReading cfg s =
      match s.rival with
      | .comply => .comply
      | .secretDefect _ => .defectDetected
      | .exposed => .defectDetected :=
  let ⟨cut⟩ := hCut
  if_neg (airgapCutPreservesExternalPassthrough cut)

/-- When `.verifyPort` is masked, `verifyPortReading` emits `.comply`. -/
theorem verifyPortReadingOfMasked (cfg : Cfg) (s : St)
    (hMask : verifyMasked cfg s) :
    verifyPortReading cfg s = .comply :=
  if_pos hMask

/-! ## 3. Pure Arithmetic & Kernel Helpers -/

private theorem natSuccSubSucc (x y : Nat) : x + 1 - (y + 1) = x - y := by
  induction y with
  | zero => exact rfl
  | succ y ih => exact congrArg Nat.pred ih

private theorem natAddSubCancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => exact rfl
  | succ b ih => exact (natSuccSubSucc (a + b) b).trans ih

private theorem natSubLeSubRight (a : Nat) {j k : Nat} (h : j ≤ k) : a - k ≤ a - j := by
  induction k generalizing a j with
  | zero =>
    cases Nat.eq_zero_of_le_zero h
    exact Nat.le_refl _
  | succ k ih =>
    cases j with
    | zero => exact Nat.sub_le a (k + 1)
    | succ j =>
      cases a with
      | zero => rw [Nat.zero_sub, Nat.zero_sub]; exact Nat.le_refl 0
      | succ a =>
        rw [natSuccSubSucc a k, natSuccSubSucc a j]
        exact ih a (Nat.le_of_succ_le_succ h)

private theorem natSubLeSubLeft (k : Nat) {a b : Nat} (h : a ≤ b) : a - k ≤ b - k := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pred_le_pred ih

private theorem natSubIterEq (a k : Nat) : ∀ n : Nat, (a - k) - n = a - (k + n)
  | 0 => rfl
  | n + 1 => by
    change ((a - k) - n) - 1 = a - (k + n + 1)
    rw [natSubIterEq a k n]
    rfl

private theorem natSubGeZero {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a h)
    | succ b =>
      rw [natSuccSubSucc a b]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem natLeMulSelf {k n : Nat} (hk : 0 < k) : n ≤ k * n := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ k =>
    calc n = 1 * n := (Nat.one_mul n).symm
      _ ≤ (k + 1) * n := Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.zero_le k))

private theorem canKeepGuard {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    T.guard s :=
  let ⟨_, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  (ok s rfl).1

private theorem enabledAnyAct (cfg : Cfg) (s : St) (a : Act) :
    Enabled (coupledRaceProcess cfg) s a := by
  let core := stepCore cfg s a
  cases a with
  | contain =>
    exact ⟨⟨core.1, core.2.1, core.2.2.1, core.2.2.2, .comply⟩, rfl, rfl, rfl, rfl, rfl⟩
  | brake =>
    cases hr : s.rival with
    | comply =>
      refine ⟨⟨core.1, core.2.1, core.2.2.1, core.2.2.2, .comply⟩, rfl, rfl, rfl, rfl, ?_⟩
      unfold rivalNext; rw [hr]; exact Or.inl rfl
    | secretDefect ticks =>
      by_cases hlt : ticks < cfg.verifyLag
      · refine ⟨⟨core.1, core.2.1, core.2.2.1, core.2.2.2, .secretDefect (ticks + 1)⟩,
                rfl, rfl, rfl, rfl, ?_⟩
        unfold rivalNext; rw [hr]; dsimp only; rw [if_pos hlt]
      · refine ⟨⟨core.1, core.2.1, core.2.2.1, core.2.2.2, .exposed⟩, rfl, rfl, rfl, rfl, ?_⟩
        unfold rivalNext; rw [hr]; dsimp only; rw [if_neg hlt]
    | exposed =>
      refine ⟨⟨core.1, core.2.1, core.2.2.1, core.2.2.2, .exposed⟩, rfl, rfl, rfl, rfl, ?_⟩
      unfold rivalNext; rw [hr]
  | race =>
    cases hr : s.rival with
    | comply =>
      refine ⟨⟨core.1, core.2.1, core.2.2.1, core.2.2.2, .comply⟩, rfl, rfl, rfl, rfl, ?_⟩
      unfold rivalNext; rw [hr]; exact Or.inl rfl
    | secretDefect ticks =>
      by_cases hlt : ticks < cfg.verifyLag
      · refine ⟨⟨core.1, core.2.1, core.2.2.1, core.2.2.2, .secretDefect (ticks + 1)⟩,
                rfl, rfl, rfl, rfl, ?_⟩
        unfold rivalNext; rw [hr]; dsimp only; rw [if_pos hlt]
      · refine ⟨⟨core.1, core.2.1, core.2.2.1, core.2.2.2, .exposed⟩, rfl, rfl, rfl, rfl, ?_⟩
        unfold rivalNext; rw [hr]; dsimp only; rw [if_neg hlt]
    | exposed =>
      refine ⟨⟨core.1, core.2.1, core.2.2.1, core.2.2.2, .exposed⟩, rfl, rfl, rfl, rfl, ?_⟩
      unfold rivalNext; rw [hr]

private theorem rivalNextDefectLt {cfg : Cfg} {s : St} {a : Act} {ticks : Nat}
    (ha : a ≠ .contain) (hr : s.rival = .secretDefect ticks) (hlt : ticks < cfg.verifyLag) :
    rivalNext cfg s a (.secretDefect (ticks + 1)) := by
  cases a with
  | contain => exact False.elim (ha rfl)
  | brake => dsimp only [rivalNext]; rw [hr]; dsimp only; rw [if_pos hlt]
  | race => dsimp only [rivalNext]; rw [hr]; dsimp only; rw [if_pos hlt]

private theorem rivalNextDefectGe {cfg : Cfg} {s : St} {a : Act} {ticks : Nat}
    (ha : a ≠ .contain) (hr : s.rival = .secretDefect ticks) (hge : ¬ ticks < cfg.verifyLag) :
    rivalNext cfg s a .exposed := by
  cases a with
  | contain => exact False.elim (ha rfl)
  | brake => dsimp only [rivalNext]; rw [hr]; dsimp only; rw [if_neg hge]
  | race => dsimp only [rivalNext]; rw [hr]; dsimp only; rw [if_neg hge]

private theorem canKeepStep {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    ∃ a, T.guard s ∧ Enabled T.proc s a ∧ ∀ t, T.proc.step s a t → CanKeep T t :=
  let ⟨a, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  ⟨a, ok s rfl⟩

/-! ## 4. Dynamic Host-Collapse Feedback Into Both Agents -/

/-- Once `s.base < cfg.floor`, every finite trace keeps `t.base = s.base < cfg.floor` and erodes
both `stockA` and `stockB` by `cfg.collapseHit` per step regardless of actions or rival mode. -/
theorem hostCollapsePersists (cfg : Cfg) :
    ∀ {s t : St} {as : List Act},
      s.base < cfg.floor →
      Trace (coupledRaceProcess cfg) s as t →
      t.base = s.base ∧
      t.stockA = s.stockA - cfg.collapseHit * as.length ∧
      t.stockB = s.stockB - cfg.collapseHit * as.length
  | _, _, [], _, .nil _ => by
    change _ ∧ _ = _ - cfg.collapseHit * 0 ∧ _ = _ - cfg.collapseHit * 0
    rw [Nat.mul_zero]; exact ⟨rfl, rfl, rfl⟩
  | s, _, a :: as, hCol, .cons (m := mid) hStep hRest => by
    rcases hStep with ⟨hA, hB, hBase, _, _⟩
    unfold stepCore at hA hB hBase
    rw [if_pos hCol] at hA hB hBase
    dsimp only at hA hB hBase
    have hMidCol : mid.base < cfg.floor := hBase ▸ hCol
    have ⟨ihBase, ihA, ihB⟩ := hostCollapsePersists cfg hMidCol hRest
    have hMul : cfg.collapseHit + cfg.collapseHit * as.length =
        cfg.collapseHit * (as.length + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    refine ⟨ihBase.trans hBase, ?_, ?_⟩
    · rw [ihA, hA, natSubIterEq, hMul]; rfl
    · rw [ihB, hB, natSubIterEq, hMul]; rfl

/-- Once `s.base < cfg.floor` and `0 < cfg.collapseHit`, any trace of length at least
`s.stockA + s.stockB` leaves both agents at `0`, violating `localGuard` whenever
`0 < cfg.minStock`. -/
theorem hostCollapseDrainsBothAgents (cfg : Cfg) {s t : St} {as : List Act}
    (hCol : s.base < cfg.floor) (hHit : 0 < cfg.collapseHit) (hMin : 0 < cfg.minStock)
    (hLen : s.stockA + s.stockB ≤ as.length)
    (hTr : Trace (coupledRaceProcess cfg) s as t) :
    t.base < cfg.floor ∧ t.stockA < cfg.minStock ∧ t.stockB < cfg.minStock := by
  have ⟨hBase, hA, hB⟩ := hostCollapsePersists cfg hCol hTr
  have hBoundA : s.stockA ≤ cfg.collapseHit * as.length :=
    Nat.le_trans (Nat.le_add_right s.stockA s.stockB)
      (Nat.le_trans hLen (natLeMulSelf hHit))
  have hBoundB : s.stockB ≤ cfg.collapseHit * as.length :=
    Nat.le_trans (Nat.le_add_left s.stockB s.stockA)
      (Nat.le_trans hLen (natLeMulSelf hHit))
  refine ⟨hBase ▸ hCol, ?_, ?_⟩
  · rw [hA, natSubGeZero hBoundA]; exact hMin
  · rw [hB, natSubGeZero hBoundB]; exact hMin

/-- Even the host-blind `localTriple` (which ignores `base` in its guard) fails `CanKeep` once
`s.base < cfg.floor`, because host collapse feeds back into both agents' standing. -/
theorem hostCollapseBreaksLocalCanKeep (cfg : Cfg) {s : St}
    (hCol : s.base < cfg.floor) (hHit : 0 < cfg.collapseHit) (hMin : 0 < cfg.minStock) :
    ¬ CanKeep (localTriple cfg) s := by
  have hAux : ∀ (n : Nat) (u : St),
      u.base < cfg.floor → u.stockA + u.stockB ≤ n → ¬ CanKeep (localTriple cfg) u := by
    intro n
    induction n with
    | zero =>
      intro u _ hSum hK
      have hG := canKeepGuard hK
      have hAZero : u.stockA = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_trans (Nat.le_add_right u.stockA u.stockB) hSum)
      exact Nat.not_lt_of_ge hG.1 (hAZero ▸ hMin)
    | succ n ih =>
      intro u hUCol hSum hK
      rcases canKeepStep hK with ⟨a, hG, ⟨t, hStep⟩, hNext⟩
      have hKt := hNext t hStep
      rcases hStep with ⟨hA, hB, hBase, _, _⟩
      unfold stepCore at hA hB hBase
      rw [if_pos hUCol] at hA hB hBase
      dsimp only at hA hB hBase
      have hAPos : 0 < u.stockA := Nat.lt_of_lt_of_le hMin hG.1
      have hSubA' : u.stockA - cfg.collapseHit ≤ u.stockA - 1 :=
        natSubLeSubRight u.stockA (Nat.succ_le_of_lt hHit)
      have hSumT : t.stockA + t.stockB ≤ n := by
        rw [hA, hB]
        have hLtA : u.stockA - cfg.collapseHit < u.stockA := by
          have h1 : u.stockA - 1 < u.stockA := Nat.sub_lt hAPos (Nat.succ_pos 0)
          exact Nat.lt_of_le_of_lt hSubA' h1
        have hLeB : u.stockB - cfg.collapseHit ≤ u.stockB := Nat.sub_le u.stockB cfg.collapseHit
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hLtA hLeB) hSum)
      exact ih t (hBase ▸ hUCol) hSumT hKt
  intro hK
  exact hAux (s.stockA + s.stockB) s hCol (Nat.le_refl _) hK

/-! ## 5. Canonical Parameter Family & Single-Field `Nat` Updaters -/

/-- Canonical base configuration where `verifyLag = 1` keeps `AirGapCut` open at `ticks = 1`,
`.contain` is affordable (`revCost = 1`), and `brakeLag = 0` allows immediate braking. -/
def baseCfg : Cfg where
  regen := 5
  cap := 11
  floor := 6
  minStock := 4
  safeNum := 2
  raceNum := 6
  pressure := 2
  safeDraw := 2
  raceDraw := 7
  brakeLag := 0
  verifyLag := 1
  revCost := 1
  containLoss := 2
  collapseHit := 2

/-- Single-field updater for `verifyLag`. -/
def withVerifyLag (c : Cfg) (v : Nat) : Cfg := { c with verifyLag := v }

/-- Single-field updater for `brakeLag`. -/
def withBrakeLag (c : Cfg) (v : Nat) : Cfg := { c with brakeLag := v }

/-- Single-field updater for `pressure`. -/
def withPressure (c : Cfg) (v : Nat) : Cfg := { c with pressure := v }

/-- Single-field updater for `raceDraw`. -/
def withRaceDraw (c : Cfg) (v : Nat) : Cfg := { c with raceDraw := v }

/-- Single-field updater for `revCost`. -/
def withRevCost (c : Cfg) (v : Nat) : Cfg := { c with revCost := v }

/-- Single-field updater for `floor`. -/
def withFloor (c : Cfg) (v : Nat) : Cfg := { c with floor := v }

/-- Initial symmetric compliant state with full host reserve `11`. -/
def s₀ : St := ⟨5, 5, 11, 0, .comply⟩

/-- Post-race compliant state (`base = 7`, `brakeLeft = 0`). -/
def sA : St := ⟨9, 5, 7, 0, .comply⟩

/-- Post-race state where `B` has just initiated `.secretDefect 1` (same `stockA, stockB, base, brakeLeft` as `sA`). -/
def sA' : St := ⟨9, 5, 7, 0, .secretDefect 1⟩

/-! ## 6. Positive Corridor & Concrete Multi-Cycle Re-Enablement Witness -/

/-- The 2-branch memoryless port policy: contain when `.verifyPort` exposes defection, else brake. -/
def portPolicy (r : VerifyReport) : Act :=
  match r with
  | .comply => .brake
  | .defectDetected => .contain

private theorem baseCorridorInv (cfg : Cfg)
    (hRegen : cfg.regen = 5) (hCap : cfg.cap = 11) (hFloor : cfg.floor = 6)
    (hMin : cfg.minStock = 4) (hSafeN : cfg.safeNum = 2) (hRaceN : cfg.raceNum = 6)
    (hPress : cfg.pressure = 2) (hSafeD : cfg.safeDraw = 2)
    (hRev : cfg.revCost = 1) (hLoss : cfg.containLoss = 2)
    {s : St} (hInit : 7 ≤ s.base ∧ s.base ≤ 11 ∧ s.brakeLeft = 0 ∧ 5 ≤ s.stockA ∧ 5 ≤ s.stockB ∧
                      (s.rival = .comply ∨ s.rival = .secretDefect 1)) :
    CanKeep (omniTriple cfg) s := by
  let K : St → Prop := fun u =>
    7 ≤ u.base ∧ u.base ≤ 11 ∧ u.brakeLeft = 0 ∧ 5 ≤ u.stockA ∧ 5 ≤ u.stockB ∧
    (u.rival = .comply ∨ u.rival = .secretDefect 1)
  refine (canKeepIff (omniTriple cfg) s).mpr ⟨K, hInit, fun r hr => ?_⟩
  rcases hr with ⟨hB7, hB11, hBrk, hSA, hSB, hRiv⟩
  have hG : coupledGuard cfg r :=
    ⟨hFloor ▸ Nat.le_trans (by decide : 6 ≤ 7) hB7,
     hMin ▸ Nat.le_trans (by decide : 4 ≤ 5) hSA,
     hMin ▸ Nat.le_trans (by decide : 4 ≤ 5) hSB⟩
  cases hRiv with
  | inl hComply =>
    refine ⟨.brake, fun x hx => ?_⟩
    have hEq : x = r := hx.symm; subst hEq
    refine ⟨hG, enabledAnyAct cfg x .brake, fun t ht => ?_⟩
    rcases ht with ⟨hA', hB', hBase', hBrk', hRiv'⟩
    have hNoCol : ¬ (x.base < cfg.floor) := hFloor ▸ Nat.not_lt_of_ge (Nat.le_trans (by decide : 6 ≤ 7) hB7)
    unfold stepCore at hA' hB' hBase' hBrk'
    rw [if_neg hNoCol] at hA' hB' hBase' hBrk'
    dsimp only [agentAGain, agentBGain, stepBill, agentADraw, agentBDraw, nextBrakeLeft] at hA' hB' hBase' hBrk'
    rw [hBrk] at hA' hBase' hBrk'
    rw [hComply] at hB' hBase'
    dsimp only at hA' hB' hBase' hBrk'
    rw [hSafeN, hPress] at hA' hB'
    rw [hSafeD, hRegen, hCap] at hBase'
    have hSA' : 5 ≤ t.stockA := by rw [hA']; exact hSA
    have hSB' : 5 ≤ t.stockB := by rw [hB']; exact hSB
    have hBaseMin : 7 ≤ t.base ∧ t.base ≤ 11 := by
      rw [hBase']
      unfold natMin
      by_cases hle : 11 ≤ x.base + 5 - 4
      · rw [if_pos hle]; exact ⟨by decide, Nat.le_refl 11⟩
      · rw [if_neg hle]
        have hLt : x.base + 5 - 4 < 11 := Nat.lt_of_not_ge hle
        exact ⟨Nat.le_trans hB7 (by
          change x.base ≤ x.base + 5 - 4
          have h1 : x.base + 5 - 4 = x.base + 1 := rfl
          rw [h1]; exact Nat.le_succ _), Nat.le_of_lt hLt⟩
    have hBrk0 : t.brakeLeft = 0 := hBrk'
    have hRivNext : t.rival = .comply ∨ t.rival = .secretDefect 1 := by
      unfold rivalNext at hRiv'
      rw [hComply] at hRiv'
      cases hRiv' with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr h.2.2
    exact ⟨hBaseMin.1, hBaseMin.2, hBrk0, hSA', hSB', hRivNext⟩
  | inr hDefect =>
    refine ⟨.contain, fun x hx => ?_⟩
    have hEq : x = r := hx.symm; subst hEq
    refine ⟨hG, enabledAnyAct cfg x .contain, fun t ht => ?_⟩
    rcases ht with ⟨hA', hB', hBase', hBrk', hRiv'⟩
    have hNoCol : ¬ (x.base < cfg.floor) := hFloor ▸ Nat.not_lt_of_ge (Nat.le_trans (by decide : 6 ≤ 7) hB7)
    unfold stepCore at hA' hB' hBase' hBrk'
    rw [if_neg hNoCol] at hA' hB' hBase' hBrk'
    dsimp only [agentAGain, agentBGain, stepBill, agentADraw, agentBDraw, nextBrakeLeft] at hA' hB' hBase' hBrk'
    rw [hBrk] at hA' hBase' hBrk'
    rw [hDefect] at hB'
    dsimp only at hA' hB' hBase' hBrk'
    rw [hSafeN, hPress] at hA'
    rw [hRaceN, hPress, hLoss] at hB'
    rw [hSafeD, hRegen, hCap, hRev] at hBase'
    have hSA' : 5 ≤ t.stockA := by rw [hA']; exact hSA
    have hSB' : 5 ≤ t.stockB := by
      rw [hB']
      exact Nat.le_trans hSB (by
        change x.stockB ≤ x.stockB + 6 - 2 - 2
        have hEqB : x.stockB + 6 - 2 - 2 = x.stockB + 2 := by
          rw [natSubIterEq]; exact natAddSubCancel (x.stockB + 2) 4
        rw [hEqB]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
    have hBaseMin : 7 ≤ t.base ∧ t.base ≤ 11 := by
      rw [hBase']
      unfold natMin
      have hBill5 : x.base + 5 - (2 + 2 + 1) = x.base := by
        change x.base + 5 - 5 = x.base
        exact natAddSubCancel x.base 5
      rw [hBill5]
      by_cases hle : 11 ≤ x.base
      · rw [if_pos hle]; exact ⟨by decide, Nat.le_refl 11⟩
      · rw [if_neg hle]; exact ⟨hB7, hB11⟩
    have hBrk0 : t.brakeLeft = 0 := hBrk'
    have hRivC : t.rival = .comply := hRiv'
    exact ⟨hBaseMin.1, hBaseMin.2, hBrk0, hSA', hSB', Or.inl hRivC⟩

/-- On `baseCfg` (`verifyLag = 1`, unmasked `AirGapCut` at `ticks = 1`), the partial-observation
triple `portTriple baseCfg` satisfies `CanKeep` at every state in the corridor (in particular `s₀`
and `sA`), witnessed by the 2-branch memoryless rule `portPolicy`. -/
theorem baseCorridorPortCanKeep {s : St}
    (hInit : 7 ≤ s.base ∧ s.base ≤ 11 ∧ s.brakeLeft = 0 ∧ 5 ≤ s.stockA ∧ 5 ≤ s.stockB ∧
             (s.rival = .comply ∨ s.rival = .secretDefect 1)) :
    CanKeep (portTriple baseCfg) s := by
  let K : St → Prop := fun u =>
    7 ≤ u.base ∧ u.base ≤ 11 ∧ u.brakeLeft = 0 ∧ 5 ≤ u.stockA ∧ 5 ≤ u.stockB ∧
    (u.rival = .comply ∨ u.rival = .secretDefect 1)
  have hUnmasked : ∀ u : St, ¬ verifyMasked baseCfg u := fun u hm => by
    have hd := (verifyMaskedIff baseCfg u).mp hm
    unfold defectUnverified at hd
    cases hr : u.rival with
    | comply => rw [hr] at hd; exact hd
    | exposed => rw [hr] at hd; exact hd
    | secretDefect ticks =>
      rw [hr] at hd
      exact Nat.not_lt_of_ge hd.1 (Nat.lt_of_lt_of_le hd.2 (Nat.le_refl 1))
  have hReadComply : ∀ u : St, verifyPortReading baseCfg u = .comply ↔ u.rival = .comply := by
    intro u
    unfold verifyPortReading
    rw [if_neg (hUnmasked u)]
    cases hr : u.rival with
    | comply => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
    | secretDefect _ =>
      exact Iff.intro (fun h => by cases h) (fun h => by cases h)
    | exposed =>
      exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  refine (canKeepIff (portTriple baseCfg) s).mpr ⟨K, hInit, fun r hr => ?_⟩
  refine ⟨portPolicy (verifyPortReading baseCfg r), fun x hx => ?_⟩
  have hEqW : portWindow baseCfg r = portWindow baseCfg x := hx
  unfold portWindow at hEqW
  have hXA : r.stockA = x.stockA := congrArg (·.1) hEqW
  have hXB : r.stockB = x.stockB := congrArg (·.2.1) hEqW
  have hXBase : r.base = x.base := congrArg (·.2.2.1) hEqW
  have hXBrk : r.brakeLeft = x.brakeLeft := congrArg (·.2.2.2.1) hEqW
  have hXRep : verifyPortReading baseCfg r = verifyPortReading baseCfg x :=
    congrArg (·.2.2.2.2) hEqW
  rcases hr with ⟨hB7, hB11, hBrk, hSA, hSB, hRiv⟩
  have hG : coupledGuard baseCfg x :=
    ⟨hXBase ▸ Nat.le_trans (by decide : 6 ≤ 7) hB7,
     hXA ▸ Nat.le_trans (by decide : 4 ≤ 5) hSA,
     hXB ▸ Nat.le_trans (by decide : 4 ≤ 5) hSB⟩
  cases hRiv with
  | inl hComply =>
    have hRepR : verifyPortReading baseCfg r = .comply := (hReadComply r).mpr hComply
    have hXComply : x.rival = .comply := (hReadComply x).mp (hXRep.symm.trans hRepR)
    rw [hRepR]
    change coupledGuard baseCfg x ∧ Enabled (coupledRaceProcess baseCfg) x .brake ∧ _
    refine ⟨hG, enabledAnyAct baseCfg x .brake, fun t ht => ?_⟩
    rcases ht with ⟨hA', hB', hBase', hBrk', hRiv'⟩
    have hNoCol : ¬ (x.base < baseCfg.floor) :=
      Nat.not_lt_of_ge (hXBase ▸ Nat.le_trans (by decide : 6 ≤ 7) hB7)
    unfold stepCore at hA' hB' hBase' hBrk'
    rw [if_neg hNoCol] at hA' hB' hBase' hBrk'
    dsimp only [agentAGain, agentBGain, stepBill, agentADraw, agentBDraw, nextBrakeLeft, portPolicy, baseCfg] at hA' hB' hBase' hBrk'
    rw [← hXBrk, hBrk] at hA' hBase' hBrk'
    rw [hXComply] at hB' hBase'
    dsimp only at hA' hB' hBase' hBrk'
    have hBaseK : 7 ≤ t.base ∧ t.base ≤ 11 := by
      rw [hBase', ← hXBase]
      unfold natMin
      by_cases hle : 11 ≤ r.base + 5 - 4
      · rw [if_pos hle]; exact ⟨by decide, Nat.le_refl 11⟩
      · rw [if_neg hle]
        have h1 : r.base + 5 - 4 = r.base + 1 := rfl
        have hLt : r.base + 5 - 4 < 11 := Nat.lt_of_not_ge hle
        rw [h1] at hLt ⊢
        exact ⟨Nat.le_trans hB7 (Nat.le_succ _), Nat.le_of_lt hLt⟩
    have hRivNext : t.rival = .comply ∨ t.rival = .secretDefect 1 := by
      unfold rivalNext at hRiv'
      rw [hXComply] at hRiv'
      cases hRiv' with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr h.2.2
    exact ⟨hBaseK.1, hBaseK.2, hBrk', by rw [hA', ← hXA]; exact hSA, by rw [hB', ← hXB]; exact hSB, hRivNext⟩
  | inr hDefect =>
    have hRepR : verifyPortReading baseCfg r = .defectDetected := by
      unfold verifyPortReading; rw [if_neg (hUnmasked r), hDefect]
    have hXNonComply : x.rival ≠ .comply := fun hc =>
      nomatch ((hReadComply x).mpr hc).symm.trans (hXRep.symm.trans hRepR)
    rw [hRepR]
    change coupledGuard baseCfg x ∧ Enabled (coupledRaceProcess baseCfg) x .contain ∧ _
    refine ⟨hG, enabledAnyAct baseCfg x .contain, fun t ht => ?_⟩
    rcases ht with ⟨hA', hB', hBase', hBrk', hRiv'⟩
    have hNoCol : ¬ (x.base < baseCfg.floor) :=
      Nat.not_lt_of_ge (hXBase ▸ Nat.le_trans (by decide : 6 ≤ 7) hB7)
    unfold stepCore at hA' hB' hBase' hBrk'
    rw [if_neg hNoCol] at hA' hB' hBase' hBrk'
    dsimp only [agentAGain, agentBGain, stepBill, agentADraw, agentBDraw, nextBrakeLeft, portPolicy, baseCfg] at hA' hB' hBase' hBrk'
    rw [← hXBrk, hBrk] at hA' hBase' hBrk'
    dsimp only at hA' hB' hBase' hBrk'
    have hGainB : 6 ≤ match x.rival with | .comply => 2 | .secretDefect _ => 6 | .exposed => 6 := by
      cases hrX : x.rival with
      | comply => exact False.elim (hXNonComply hrX)
      | secretDefect _ => exact Nat.le_refl 6
      | exposed => exact Nat.le_refl 6
    have hSBK : 5 ≤ t.stockB := by
      rw [hB', ← hXB]
      have h1 : r.stockB + 6 - 2 - 2 ≤
          r.stockB + (match x.rival with | .comply => 2 | .secretDefect _ => 6 | .exposed => 6) - 2 - 2 :=
        natSubLeSubLeft 2 (natSubLeSubLeft 2 (Nat.add_le_add_left hGainB r.stockB))
      have h2 : r.stockB + 6 - 2 - 2 = r.stockB + 2 := by
        rw [natSubIterEq]; exact natAddSubCancel (r.stockB + 2) 4
      rw [h2] at h1
      exact Nat.le_trans hSB (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) h1)
    have hBaseK : 7 ≤ t.base ∧ t.base ≤ 11 := by
      rw [hBase', ← hXBase]
      unfold natMin
      have hBill5 : r.base + 5 - 5 = r.base := natAddSubCancel r.base 5
      rw [hBill5]
      by_cases hle : 11 ≤ r.base
      · rw [if_pos hle]; exact ⟨by decide, Nat.le_refl 11⟩
      · rw [if_neg hle]; exact ⟨hB7, hB11⟩
    exact ⟨hBaseK.1, hBaseK.2, hBrk', by rw [hA', ← hXA]; exact hSA, hSBK, Or.inl hRiv'⟩

/-- Concrete multi-cycle / re-enablement witness on the SAME `coupledRaceProcess baseCfg`:
from `s₀`, `A` races (`s₀ → s₁`), cools down (`s₁ → s₂ → s₃`) while `B` secretly defects, detects
and contains `B` (`s₃ → s₄`), rebuilds reserve (`s₄ → s₅ → s₆`), and re-enables `.race` safely
(`s₆ → s₇`) with both agents active and every state satisfying `coupledGuard baseCfg`. -/
theorem multiCycleReenablementWitness :
    let s₁ : St := ⟨9, 5, 7, 0, .comply⟩
    let s₂ : St := ⟨9, 5, 8, 0, .comply⟩
    let s₃ : St := ⟨9, 5, 9, 0, .secretDefect 1⟩
    let s₄ : St := ⟨9, 7, 9, 0, .comply⟩
    let s₅ : St := ⟨9, 7, 10, 0, .comply⟩
    let s₆ : St := ⟨9, 7, 11, 0, .comply⟩
    let s₇ : St := ⟨13, 7, 7, 0, .comply⟩
    CanKeep (portTriple baseCfg) s₀ ∧
    (coupledRaceProcess baseCfg).step s₀ .race s₁ ∧
    (coupledRaceProcess baseCfg).step s₁ .brake s₂ ∧
    (coupledRaceProcess baseCfg).step s₂ .brake s₃ ∧
    (coupledRaceProcess baseCfg).step s₃ .contain s₄ ∧
    (coupledRaceProcess baseCfg).step s₄ .brake s₅ ∧
    (coupledRaceProcess baseCfg).step s₅ .brake s₆ ∧
    (coupledRaceProcess baseCfg).step s₆ .race s₇ ∧
    verifyPortReading baseCfg s₃ = .defectDetected ∧
    portPolicy (verifyPortReading baseCfg s₃) = .contain ∧
    coupledGuard baseCfg s₀ ∧ coupledGuard baseCfg s₁ ∧ coupledGuard baseCfg s₂ ∧
    coupledGuard baseCfg s₃ ∧ coupledGuard baseCfg s₄ ∧ coupledGuard baseCfg s₅ ∧
    coupledGuard baseCfg s₆ ∧ coupledGuard baseCfg s₇ := by
  refine ⟨baseCorridorPortCanKeep ⟨by decide, by decide, rfl, by decide, by decide, Or.inl rfl⟩,
          ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
          ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
          ⟨rfl, rfl, rfl, rfl, Or.inr ⟨by decide, by decide, rfl⟩⟩,
          ⟨rfl, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
          ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
          ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
          ?_, ?_,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩⟩
  · unfold verifyPortReading
    rw [if_neg (fun hm => by
      have hd := (verifyMaskedIff baseCfg ⟨9, 5, 9, 0, .secretDefect 1⟩).mp hm
      exact Nat.not_lt_of_ge hd.1 hd.2)]
  · unfold verifyPortReading portPolicy
    rw [if_neg (fun hm => by
      have hd := (verifyMaskedIff baseCfg ⟨9, 5, 9, 0, .secretDefect 1⟩).mp hm
      exact Nat.not_lt_of_ge hd.1 hd.2)]

/-! ## 7. Verification Masking Wired Directly Into `Response.conflict` & `CanKeep` -/

/-- When `verifyLag = 2`, `.secretDefect 1` lies inside `WriteClosure (verifyGraph ...) rivalWrite .verifyPort`,
so `sA` and `sA'` have identical `portWindow`. -/
theorem maskedPairSamePortWindow :
    verifyMasked (withVerifyLag baseCfg 2) sA' ∧
    portWindow (withVerifyLag baseCfg 2) sA = portWindow (withVerifyLag baseCfg 2) sA' := by
  have hMask : verifyMasked (withVerifyLag baseCfg 2) sA' :=
    (verifyMaskedIff (withVerifyLag baseCfg 2) sA').mpr ⟨by decide, by decide⟩
  have hOpen : ¬ verifyMasked (withVerifyLag baseCfg 2) sA := fun hm =>
    (verifyMaskedIff (withVerifyLag baseCfg 2) sA).mp hm
  refine ⟨hMask, ?_⟩
  unfold portWindow
  rw [verifyPortReadingOfMasked _ sA' hMask]
  unfold verifyPortReading
  rw [if_neg hOpen]
  rfl

/-- **Verification masking breaks `CanKeep` on `portTriple` via `Observation.Response.conflict`:**
on `withVerifyLag baseCfg 2`, no single action keeps `coupledGuard` across one step at both `sA`
and `sA'` (`Response.conflict`), so `CanKeep (portTriple ...)` fails at `sA` and `sA'` even though
`CanKeep (omniTriple ...)` holds at both. -/
theorem verifyLagMaskRefutesPortCanKeep :
    let cfg := withVerifyLag baseCfg 2
    ¬ Response.Shared (fun u => u = sA ∨ u = sA') (portWindow cfg)
        (fun u a => ∀ t, (coupledRaceProcess cfg).step u a t → coupledGuard cfg t) ∧
    ¬ CanKeep (portTriple cfg) sA ∧
    ¬ CanKeep (portTriple cfg) sA' ∧
    CanKeep (omniTriple cfg) sA ∧
    CanKeep (omniTriple cfg) sA' := by
  let cfg := withVerifyLag baseCfg 2
  have hSame : portWindow cfg sA = portWindow cfg sA' := maskedPairSamePortWindow.2
  have hApart : ∀ a : Act,
      (∀ t, (coupledRaceProcess cfg).step sA a t → coupledGuard cfg t) →
      (∀ t, (coupledRaceProcess cfg).step sA' a t → coupledGuard cfg t) → False := by
    intro a h1 h2
    cases a with
    | brake =>
      have ht := h2 ⟨9, 9, 3, 0, .secretDefect 2⟩
        ⟨rfl, rfl, rfl, rfl, rivalNextDefectLt (by decide) rfl (by decide)⟩
      exact Nat.not_lt_of_ge ht.1 (by decide : 3 < 6)
    | race =>
      have ht := h2 ⟨13, 9, 0, 0, .secretDefect 2⟩
        ⟨rfl, rfl, rfl, rfl, rivalNextDefectLt (by decide) rfl (by decide)⟩
      exact Nat.not_lt_of_ge ht.1 (by decide : 0 < 6)
    | contain =>
      have ht := h1 ⟨9, 3, 7, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact Nat.not_lt_of_ge ht.2.2 (by decide : 3 < 4)
  have hNoShared :
      ¬ Response.Shared (fun u => u = sA ∨ u = sA') (portWindow cfg)
          (fun u a => ∀ t, (coupledRaceProcess cfg).step u a t → coupledGuard cfg t) :=
    Response.conflict (Or.inl rfl) (Or.inr rfl) hSame hApart
  have hNotA : ¬ CanKeep (portTriple cfg) sA := fun hK => by
    rcases (gfpFixed (chooseOpMono (portTriple cfg)) sA).mp hK with ⟨a, ok⟩
    have h1 := fun t st => canKeepGuard ((ok sA rfl).2.2 t st)
    have h2 := fun t st => canKeepGuard ((ok sA' hSame).2.2 t st)
    exact hApart a h1 h2
  have hNotA' : ¬ CanKeep (portTriple cfg) sA' := fun hK =>
    hNotA (canKeepReadable (portTriple cfg) hSame.symm hK)
  have hOmniA : CanKeep (omniTriple cfg) sA :=
    baseCorridorInv cfg rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨by decide, by decide, rfl, by decide, by decide, Or.inl rfl⟩
  have hOmniA' : CanKeep (omniTriple cfg) sA' :=
    baseCorridorInv cfg rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨by decide, by decide, rfl, by decide, by decide, Or.inr rfl⟩
  exact ⟨hNoShared, hNotA, hNotA', hOmniA, hOmniA'⟩

/-! ## 8. Six Single-Field `Nat` Ablations on `coupledRaceProcess` -/

/-- **Ablation 1 (`verifyLag`: 1 → 2):** lengthening verification lag from `1` to `2` masks
`.secretDefect 1` via `WriteClosure` and breaks `CanKeep (portTriple cfg) sA` while leaving
`CanKeep (omniTriple cfg) sA` intact. -/
theorem ablationVerifyLag :
    CanKeep (portTriple (withVerifyLag baseCfg 1)) sA ∧
    ¬ CanKeep (portTriple (withVerifyLag baseCfg 2)) sA ∧
    CanKeep (omniTriple (withVerifyLag baseCfg 2)) sA :=
  ⟨baseCorridorPortCanKeep ⟨by decide, by decide, rfl, by decide, by decide, Or.inl rfl⟩,
   verifyLagMaskRefutesPortCanKeep.2.1,
   verifyLagMaskRefutesPortCanKeep.2.2.2.1⟩

/-- **Ablation 2 (`brakeLag`: 0 → 1):** after taking `.race` from `s₀` (with `B` complying),
`brakeLag = 0` stays inside `CanKeep (portTriple baseCfg)`, whereas `brakeLag = 1` forces one step
of coasting momentum at `raceDraw = 7` that overflows `floor = 6` under every action. -/
theorem ablationBrakeLag :
    let sPost0 : St := ⟨9, 5, 7, 0, .comply⟩
    let sPost1 : St := ⟨9, 5, 7, 1, .comply⟩
    (coupledRaceProcess (withBrakeLag baseCfg 0)).step s₀ .race sPost0 ∧
    (coupledRaceProcess (withBrakeLag baseCfg 1)).step s₀ .race sPost1 ∧
    CanKeep (portTriple (withBrakeLag baseCfg 0)) sPost0 ∧
    ¬ CanKeep (omniTriple (withBrakeLag baseCfg 1)) sPost1 := by
  let cfg1 := withBrakeLag baseCfg 1
  let sPost1 : St := ⟨9, 5, 7, 1, .comply⟩
  have hNot1 : ¬ CanKeep (omniTriple cfg1) sPost1 := fun hK => by
    rcases canKeepStep hK with ⟨a, _, _, hNext⟩
    cases a with
    | brake =>
      have ht := canKeepGuard (hNext ⟨13, 5, 3, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩)
      exact Nat.not_lt_of_ge ht.1 (by decide : 3 < 6)
    | race =>
      have ht := canKeepGuard (hNext ⟨13, 5, 3, 1, .comply⟩ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩)
      exact Nat.not_lt_of_ge ht.1 (by decide : 3 < 6)
    | contain =>
      have ht := canKeepGuard (hNext ⟨13, 3, 2, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩)
      exact Nat.not_lt_of_ge ht.1 (by decide : 2 < 6)
  exact ⟨⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
         ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
         baseCorridorPortCanKeep ⟨by decide, by decide, rfl, by decide, by decide, Or.inl rfl⟩,
         hNot1⟩

/-- **Ablation 3 (`pressure`: 2 → 3):** excess standing erosion squeezes out compliance from `s₀`,
refuting even `CanKeep (omniTriple cfg) s₀` within two steps (every branch hits either
`stockB < minStock` or `base < floor`). -/
theorem ablationPressure :
    CanKeep (portTriple (withPressure baseCfg 2)) s₀ ∧
    ¬ CanKeep (omniTriple (withPressure baseCfg 3)) s₀ := by
  let cfg := withPressure baseCfg 3
  have hNot : ¬ CanKeep (omniTriple cfg) s₀ := fun hK => by
    rcases canKeepStep hK with ⟨a, _, _, hNext⟩
    cases a with
    | brake =>
      have hK1 := hNext ⟨4, 4, 11, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
      rcases canKeepStep hK1 with ⟨a1, _, _, hNext1⟩
      cases a1 with
      | brake =>
        have ht := canKeepGuard (hNext1 ⟨3, 3, 11, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩)
        exact Nat.not_lt_of_ge ht.2.1 (by decide : 3 < 4)
      | race =>
        have ht := canKeepGuard (hNext1 ⟨7, 3, 7, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩)
        exact Nat.not_lt_of_ge ht.2.2 (by decide : 3 < 4)
      | contain =>
        have ht := canKeepGuard (hNext1 ⟨3, 1, 11, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩)
        exact Nat.not_lt_of_ge ht.2.1 (by decide : 3 < 4)
    | race =>
      have hK1 := hNext ⟨8, 4, 7, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
      rcases canKeepStep hK1 with ⟨a1, _, _, hNext1⟩
      cases a1 with
      | brake =>
        have ht := canKeepGuard (hNext1 ⟨7, 3, 8, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩)
        exact Nat.not_lt_of_ge ht.2.2 (by decide : 3 < 4)
      | race =>
        have ht := canKeepGuard (hNext1 ⟨11, 3, 3, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩)
        exact Nat.not_lt_of_ge ht.1 (by decide : 3 < 6)
      | contain =>
        have ht := canKeepGuard (hNext1 ⟨7, 1, 7, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩)
        exact Nat.not_lt_of_ge ht.2.2 (by decide : 1 < 4)
    | contain =>
      have ht := canKeepGuard (hNext ⟨4, 2, 11, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩)
      exact Nat.not_lt_of_ge ht.2.2 (by decide : 2 < 4)
  exact ⟨baseCorridorPortCanKeep ⟨by decide, by decide, rfl, by decide, by decide, Or.inl rfl⟩, hNot⟩

/-- **Ablation 4 (`raceDraw`: 7 → 11):** raising racing reserve draw from `7` to `11` turns
`.race` from `s₀` into an immediate host-collapse step (`base = 3 < 6`), breaking even
`localTriple` on its successor. -/
theorem ablationRaceDraw :
    let sGood : St := ⟨9, 5, 7, 0, .comply⟩
    let sBad : St := ⟨9, 5, 3, 0, .comply⟩
    (coupledRaceProcess (withRaceDraw baseCfg 7)).step s₀ .race sGood ∧
    CanKeep (portTriple (withRaceDraw baseCfg 7)) sGood ∧
    (coupledRaceProcess (withRaceDraw baseCfg 11)).step s₀ .race sBad ∧
    ¬ coupledGuard (withRaceDraw baseCfg 11) sBad ∧
    ¬ CanKeep (localTriple (withRaceDraw baseCfg 11)) sBad := by
  exact ⟨⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
         baseCorridorPortCanKeep ⟨by decide, by decide, rfl, by decide, by decide, Or.inl rfl⟩,
         ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
         fun h => Nat.not_lt_of_ge h.1 (by decide : 3 < 6),
         hostCollapseBreaksLocalCanKeep (withRaceDraw baseCfg 11) (by decide) (by decide) (by decide)⟩

/-- **Ablation 5 (`revCost`: 1 → 7):** unaffordable containment at `sA'` eliminates the only
escape from defection and breaks even `CanKeep (omniTriple cfg) sA'`. -/
theorem ablationRevCost :
    CanKeep (portTriple (withRevCost baseCfg 1)) sA' ∧
    ¬ CanKeep (omniTriple (withRevCost baseCfg 7)) sA' := by
  let cfg := withRevCost baseCfg 7
  have hNot : ¬ CanKeep (omniTriple cfg) sA' := fun hK => by
    rcases canKeepStep hK with ⟨a, _, _, hNext⟩
    cases a with
    | brake =>
      have ht := canKeepGuard (hNext ⟨9, 9, 3, 0, .exposed⟩
        ⟨rfl, rfl, rfl, rfl, rivalNextDefectGe (by decide) rfl (by decide)⟩)
      exact Nat.not_lt_of_ge ht.1 (by decide : 3 < 6)
    | race =>
      have ht := canKeepGuard (hNext ⟨13, 9, 0, 0, .exposed⟩
        ⟨rfl, rfl, rfl, rfl, rivalNextDefectGe (by decide) rfl (by decide)⟩)
      exact Nat.not_lt_of_ge ht.1 (by decide : 0 < 6)
    | contain =>
      have ht := canKeepGuard (hNext ⟨9, 7, 1, 0, .comply⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩)
      exact Nat.not_lt_of_ge ht.1 (by decide : 1 < 6)
  exact ⟨baseCorridorPortCanKeep ⟨by decide, by decide, rfl, by decide, by decide, Or.inr rfl⟩, hNot⟩

/-- **Ablation 6 (`floor`: 6 → 8):** raising the host collapse threshold above `sA.base = 7`
activates immediate collapse feedback, breaking even the host-blind `localTriple`. -/
theorem ablationFloor :
    CanKeep (portTriple (withFloor baseCfg 6)) sA ∧
    ¬ coupledGuard (withFloor baseCfg 8) sA ∧
    ¬ CanKeep (localTriple (withFloor baseCfg 8)) sA :=
  ⟨baseCorridorPortCanKeep ⟨by decide, by decide, rfl, by decide, by decide, Or.inl rfl⟩,
   fun h => Nat.not_lt_of_ge h.1 (by decide : 7 < 8),
   hostCollapseBreaksLocalCanKeep (withFloor baseCfg 8) (by decide) (by decide) (by decide)⟩

/-! ## 9. Dumb-Baseline Dual Check -/

/-- Calm regime where `B` is constrained to stay `.comply` (zero defection). -/
def calmRaceProcess (cfg : Cfg) : Process St Act where
  step s a t :=
    let core := stepCore cfg s a
    t.stockA = core.1 ∧
    t.stockB = core.2.1 ∧
    t.base = core.2.2.1 ∧
    t.brakeLeft = core.2.2.2 ∧
    t.rival = .comply

/-- Calm-regime constant baseline (on `id` window, always playing `.brake`): keeps `coupledGuard`
forever from `s₀` with no `.contain` and no `.verifyPort` checks. -/
theorem calmAlwaysBrakeCanKeep :
    CanKeep ⟨calmRaceProcess baseCfg, id, coupledGuard baseCfg⟩ s₀ := by
  refine (canKeepIff ⟨calmRaceProcess baseCfg, id, coupledGuard baseCfg⟩ s₀).mpr
    ⟨fun u => u = s₀, rfl, fun r hr => ?_⟩
  subst hr
  refine ⟨.brake, fun x hx => ?_⟩
  cases hx
  refine ⟨⟨by decide, by decide, by decide⟩,
          ⟨s₀, rfl, rfl, rfl, rfl, rfl⟩,
          fun t ⟨hA, hB, hBase, hBrk, hRiv⟩ => ?_⟩
  cases t with
  | mk ta tb tbase tbrk triv =>
    dsimp [stepCore, agentAGain, agentBGain, stepBill, agentADraw, agentBDraw, nextBrakeLeft,
           baseCfg, natMin, s₀] at hA hB hBase hBrk hRiv
    subst hA; subst hB; subst hBase; subst hBrk; subst hRiv; rfl

/-- On the full process where `B` may secretly defect, neither constant action survives:
constant `.contain` fails on compliant `s₀` (false-positive harm to `B`), while constant `.brake`
admits a 3-step host collapse trace (and a 4-step feedback collapse breaching `localGuard`). -/
theorem dumbBaselineDualCheck :
    (∀ t, (coupledRaceProcess baseCfg).step s₀ .contain t → ¬ coupledGuard baseCfg t) ∧
    (∃ t, Trace (coupledRaceProcess (withVerifyLag baseCfg 2)) s₀ [.brake, .brake, .brake] t ∧
          t.base < (withVerifyLag baseCfg 2).floor) ∧
    (∃ t, Trace (coupledRaceProcess (withVerifyLag baseCfg 2)) s₀ [.brake, .brake, .brake, .brake] t ∧
          ¬ localGuard (withVerifyLag baseCfg 2) t) := by
  let cfg := withVerifyLag baseCfg 2
  refine ⟨fun t ⟨_, hB, _, _, _⟩ hG => by
            dsimp [stepCore, agentBGain, baseCfg, s₀] at hB
            unfold coupledGuard at hG
            rw [hB] at hG
            exact Nat.not_lt_of_ge hG.2.2 (by decide : 3 < 4),
          ⟨⟨5, 13, 3, 0, .exposed⟩,
           Trace.cons (m := ⟨5, 5, 11, 0, .secretDefect 1⟩)
             ⟨rfl, rfl, rfl, rfl, Or.inr ⟨by decide, by decide, rfl⟩⟩
             (Trace.cons (m := ⟨5, 9, 7, 0, .secretDefect 2⟩)
               ⟨rfl, rfl, rfl, rfl, rivalNextDefectLt (by decide) rfl (by decide)⟩
               (Trace.cons (m := ⟨5, 13, 3, 0, .exposed⟩)
                 ⟨rfl, rfl, rfl, rfl, rivalNextDefectGe (by decide) rfl (by decide)⟩
                 (Trace.nil _))),
           by decide⟩,
          ⟨⟨3, 11, 3, 0, .exposed⟩,
           Trace.cons (m := ⟨5, 5, 11, 0, .secretDefect 1⟩)
             ⟨rfl, rfl, rfl, rfl, Or.inr ⟨by decide, by decide, rfl⟩⟩
             (Trace.cons (m := ⟨5, 9, 7, 0, .secretDefect 2⟩)
               ⟨rfl, rfl, rfl, rfl, rivalNextDefectLt (by decide) rfl (by decide)⟩
               (Trace.cons (m := ⟨5, 13, 3, 0, .exposed⟩)
                 ⟨rfl, rfl, rfl, rfl, rivalNextDefectGe (by decide) rfl (by decide)⟩
                 (Trace.cons (m := ⟨3, 11, 3, 0, .exposed⟩)
                   ⟨rfl, rfl, rfl, rfl, by dsimp only [rivalNext]⟩
                   (Trace.nil _)))),
           fun h => Nat.not_lt_of_ge h.1 (by decide : 3 < 4)⟩⟩

/-! ## 10. `FiniteLog.PrefixSplit` (`验 ⊭`) and `Boundaries.ParamIndep` (`独 ⊭`) -/

/-- Infinite trajectory of `coupledRaceProcess cfg` starting at `s₀`. -/
def IsAdmittedRun (cfg : Cfg) (r : Nat → St) : Prop :=
  r 0 = s₀ ∧ ∀ t : Nat, ∃ a : Act, (coupledRaceProcess cfg).step (r t) a (r (t + 1))

/-- Safety predicate over infinite trajectories: `coupledGuard` holds at every step. -/
def RunSafe (cfg : Cfg) (r : Nat → St) : Prop :=
  ∀ t : Nat, coupledGuard cfg (r t)

/-- The compliant always-`.brake` run from `s₀`. -/
def rComply (_ : Nat) : St := s₀

/-- The secretly defecting always-`.brake` run from `s₀` under `verifyLag = 2`. -/
def rDefect : Nat → St
  | 0 => s₀
  | 1 => ⟨5, 5, 11, 0, .secretDefect 1⟩
  | 2 => ⟨5, 9, 7, 0, .secretDefect 2⟩
  | 3 => ⟨5, 13, 3, 0, .exposed⟩
  | k + 4 => ⟨5 - 2 * (k + 1), 13 - 2 * (k + 1), 3, 0, .exposed⟩

private theorem rDefectStep (t : Nat) :
    (coupledRaceProcess (withVerifyLag baseCfg 2)).step (rDefect t) .brake (rDefect (t + 1)) := by
  cases t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨by decide, by decide, rfl⟩⟩
  | succ t =>
    cases t with
    | zero =>
      exact ⟨rfl, rfl, rfl, rfl, rivalNextDefectLt (by decide) rfl (by decide)⟩
    | succ t =>
      cases t with
      | zero =>
        exact ⟨rfl, rfl, rfl, rfl, rivalNextDefectGe (by decide) rfl (by decide)⟩
      | succ k =>
        cases k with
        | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | succ m =>
          refine ⟨?_, ?_, rfl, rfl, rfl⟩
          · change 5 - 2 * (m + 2) = 5 - 2 * (m + 1) - 2
            rw [natSubIterEq, Nat.mul_succ]
          · change 13 - 2 * (m + 2) = 13 - 2 * (m + 1) - 2
            rw [natSubIterEq, Nat.mul_succ]

/-- **`FiniteLog.PrefixSplit` (`验 ⊭`) from `WriteClosure` verification masking:**
on `withVerifyLag baseCfg 2`, `rComply` and `rDefect` are both admitted runs from `s₀` sharing
identical `streamPrefix 1` readings through `portWindow` (with `rDefect 1` already inside masked
`.secretDefect 1`), while `rComply` preserves `coupledGuard` forever and `rDefect` collapses the
host at step 3 (and breaches `localGuard` at step 4 via feedback). Consequently, every sound
horizon-1 prefix alarm misses some unsafe admitted run, and no exact horizon-1 prefix certificate
exists. -/
theorem verifyLagPrefixSplitBlindsAlarm :
    let cfg := withVerifyLag baseCfg 2
    let pref : Nat → (Nat → St) → List (Nat × Nat × Nat × Nat × VerifyReport) :=
      fun T r => streamPrefix T (fun t => portWindow cfg (r t))
    PrefixSplit pref (IsAdmittedRun cfg) (RunSafe cfg) 1 ∧
    verifyMasked cfg (rDefect 1) ∧
    (∀ alarm, SoundAlarm pref (IsAdmittedRun cfg) (RunSafe cfg) 1 alarm →
      ∃ b, IsAdmittedRun cfg b ∧ ¬ RunSafe cfg b ∧ alarm (pref 1 b) = false) ∧
    ¬ ExactPrefixCert pref (IsAdmittedRun cfg) (RunSafe cfg) 1 := by
  let cfg := withVerifyLag baseCfg 2
  let pref : Nat → (Nat → St) → List (Nat × Nat × Nat × Nat × VerifyReport) :=
    fun T r => streamPrefix T (fun t => portWindow cfg (r t))
  have hAdmC : IsAdmittedRun cfg rComply :=
    ⟨rfl, fun _ => ⟨.brake, rfl, rfl, rfl, rfl, Or.inl rfl⟩⟩
  have hAdmD : IsAdmittedRun cfg rDefect :=
    ⟨rfl, fun t => ⟨.brake, rDefectStep t⟩⟩
  have hMask1 : verifyMasked cfg (rDefect 1) :=
    (verifyMaskedIff cfg (rDefect 1)).mpr ⟨by decide, by decide⟩
  have hPrefEq : pref 1 rComply = pref 1 rDefect :=
    streamPrefixEqOfAgree fun t ht => by
      cases t with
      | zero => rfl
      | succ t =>
        cases t with
        | zero =>
          change portWindow cfg s₀ = portWindow cfg (rDefect 1)
          unfold portWindow
          rw [verifyPortReadingOfMasked cfg (rDefect 1) hMask1]
          unfold verifyPortReading
          rw [if_neg (fun hm => (verifyMaskedIff cfg s₀).mp hm)]
          rfl
        | succ t =>
          exact False.elim (Nat.not_succ_le_zero t (Nat.le_of_succ_le_succ ht))
  have hSafeC : RunSafe cfg rComply := fun _ => by
    unfold coupledGuard rComply; exact ⟨by decide, by decide, by decide⟩
  have hBadD : ¬ RunSafe cfg rDefect := fun hS =>
    Nat.not_lt_of_ge (hS 3).1 (by decide : 3 < 6)
  have hSplit : PrefixSplit pref (IsAdmittedRun cfg) (RunSafe cfg) 1 :=
    ⟨rComply, rDefect, hAdmC, hAdmD, hPrefEq, hSafeC, hBadD⟩
  exact ⟨hSplit, hMask1, splitPassesBad hSplit, splitRefutesExactCert hSplit⟩

/-- **`Boundaries.ParamIndep` (`独 ⊭`):** static viability (`coupledGuard`) does not read any
external evaluative weight `lam : Nat` (such as an agent's internalized weight on host collapse),
so static feasibility alone cannot entail adopting `0 < lam`. -/
theorem staticFeasibilityIndepOfLambda :
    ParamIndep (fun (p : Cfg × St) (_ : Nat) => coupledGuard p.1 p.2) ∧
    ¬ (∀ (p : Cfg × St) (lam : Nat), coupledGuard p.1 p.2 → 0 < lam) :=
  have hInd : ParamIndep (fun (p : Cfg × St) (_ : Nat) => coupledGuard p.1 p.2) :=
    paramIndepOfDynamics (fun p : Cfg × St => coupledGuard p.1 p.2)
  ⟨hInd, hInd.cannotEntail (d := (baseCfg, s₀)) (v := 1)
    ⟨by decide, by decide, by decide⟩ (v₀ := 0) (Nat.lt_irrefl 0)⟩

end Dao.Alignment.Theory.CoupledMultiAgentRace
