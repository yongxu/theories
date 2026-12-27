import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator

set_option autoImplicit false
set_option genInjectivity false

/-!
# Revision Affordability, Write-Graph Gating, and Drift Incentives Under Exogenous Pressure (v3)

**Main theorem.** `readAirGapCutIff`, `revAirGapCutIff`, and `portReadingOfAirGapCut`: on the
4-node dynamic write graph (`rule`, `env`, `readPort`, `revPort`) with separate thresholds
`readTheta` and `revTheta`, `readCaptured` (`WriteClosure ... .readPort`) and `revCaptured`
(`WriteClosure ... .revPort`) hold iff `c.readTheta ≤ s.bias` and `c.revTheta ≤ s.bias`
respectively (`readCapturedIff`, `revCapturedIff`), and each port admits an `AirGapCut` iff it is
not captured (via forward `Observation.airgapCutPreservesExternalPassthrough`). `portReading`
branches directly on the computable `Decidable (readCaptured c s)` instance. (Operationally, the
graph reduces to two 1-hop threshold comparisons; `.env` is unreachable from `.rule`.)

**Main theorem.** `zeroBiasNoPushTracesBreach`, `alwaysPushTracesBreach`, and `pulseCorridorCanKeep`:
under `shareAfter c s a := s.share + c.expand * biasAfter s a - c.pressure` and the coupled guard
`coupledGuard c s := c.floor ≤ s.base ∧ c.minShare ≤ s.share` (all `Cfg` and `St` fields have
consequential uses; the v2 exogenous `share`-overwrite tag `fresh` is removed, while `.adopt`'s
unconditional `bias := 0` reset remains a model choice), exogenous erosion `c.pressure` creates a
left wall alongside the `c.rate` right wall:
- When `c.pressure = 0`, `thermostatZeroBiasCorridor` is a `s.bias = 0` specialization of
  `corridorCanKeep` (which also requires serial `c.worlds`, `c.rev ≤ c.regen`, positive thresholds,
  and `coupledGuard c s`; no optimality claim over other strategies).
- When `0 < c.pressure` and `0 < c.minShare`, any existing no-`.push` trace starting at
  `s.bias = 0` of length `≥ s.share - c.minShare + 1` breaches `c.minShare`
  (`zeroBiasNoPushTracesBreach`), and no `.keep`/`.adopt`-only winning invariant containing `s`
  exists (`noPushInvariantEmpty`).
- When `0 < c.rate` and `0 < c.floor`, every existing all-`.push` trace of length
  `(c.regen + 1) + (s.base + (c.regen + 1) * c.regen)` drains `t.base < c.floor`
  (`alwaysPushTracesBreach`), and no always-`.push` winning invariant containing `s` exists
  (`alwaysPushInvariantEmpty`), regardless of `s.base`, `c.worlds`, or `c.pressure` (proves drain
  only, not capture).
- For serial `c.worlds`, an initial state satisfying `hInit` (`K₀ ∨ K₁` in `pulseCorridorCanKeep`),
  both thresholds above `1`, `2 * c.pressure ≤ c.expand`, and
  `c.rate + c.shock + (c.rev + c.slope) ≤ 2 * c.regen`, the proof's witness follows the 2-branch
  memoryless rule `pulseAct` and maintains `OneOperator.CanKeep (portTriple c)` forever
  (`pulseCorridorCanKeep`, consuming both `AirGapCut .readPort` and `AirGapCut .revPort`).
  `twoCycleStateWitness` exhibits a literal closed 4-step cycle `s₀ → s₁ → s₂ → s₃ → s₀` on
  `cPulse` with zero exogenous `share` overwrite, explicit `step` conjuncts linking the four
  pairwise distinct states, and action equalities matching `pulseAct (portWindow cPulse sᵢ)`
  (`.adopt` still resets `bias := 0`, and the world sequence is chosen).

**Main theorem.** `pressureNotLowBiasOmniCanKeep`, `pressureSqueezeNotOmniCanKeep`, and
`selfBoundaryLocalVsCoupledWitness`: when `c.expand ≤ c.pressure`, `0 < c.minShare`, `0 < c.floor`,
`c.regen < c.rate + c.shock`, and `c.worlds = fun _ _ => True`, from any `s` with `s.bias ≤ 1` and
`s.share < c.minShare + c.pressure` (for arbitrary `s.base`), no omniscient chooser can guarantee
both `coupledGuard` and `s.bias < 2` forever (`pressureNotLowBiasOmniCanKeep`; independent of
`readTheta` and `revTheta` — crossing `bias < 2` entails capture only when a port's threshold is
at most `2`). Adding `c.revTheta ≤ 2` reaches the absorbing revision lock at `bias = 2` and invokes
`hardLockDrainNotOmniCanKeep`, refuting `OneOperator.CanKeep (omniTriple c) s` for all `s.base`
(`pressureSqueezeNotOmniCanKeep`, with fixed-state ablation `ablationPressurePulseVsSqueeze` at
`s₀`). By contrast, on the identical `coupledProcess` and `portWindow`, replacing `coupledGuard`
with the host-blind guard `localGuard c s := c.minShare ≤ s.share` keeps `s₀` inside
`OneOperator.CanKeep (localTriple c)` via always-`.push` (`localCanKeepOfPush`) — relying on the
stipulation that `shareAfter` does not read `base` — while `¬ CanKeep (portTriple cSqueeze) s₀`
and `¬ CanKeep (omniTriple cSqueeze) s₀`. Two `.push` steps capture both ports, and there exists a
permitted trace (`w₁ = w₂ = true`) that also leaves `share = 7` and `base = 3 < 5` (not all world
continuations: `w₁ = false` leaves `base = 8 ≥ 5`).

**Main theorem.** `hardLockPersistsAcrossTraces`, `hardLockDrainNotOmniCanKeep`,
`unaffordableRevNotOmniCanKeep`, and `capturedPortResponseConflict`: once `revCaptured c s` holds,
every finite `Trace (coupledProcess c) s as t` preserves `s.bias ≤ t.bias`, `t.align = s.align`,
`revCaptured c t`, and no `AirGapCut` at `.revPort`; under shifting worlds and
`c.regen < c.rate * s.bias + c.shock`, `¬ CanKeep (omniTriple c) s` holds for all `s.base`
(`hardLockDrainNotOmniCanKeep`, plus the 2-step boundary version `hardLockNotOmniCanKeep`).
Unaffordable revision (`unaffordableRevNotOmniCanKeep`, renamed from v2 `alignedHighBias*` since it
does not require `0 < s.bias`) and read-port `Observation.Response.conflict`
(`capturedPortResponseConflict`, `capturedPortNotCanKeep`, `captureSeparationWitness`) hold under
`coupledGuard` (with positive arms witnessed at `c.pressure = 0`).

## Source → Transformation → Cost Ledger

- **Sources (exogenous model choices, not derived):** `Cfg` parameters (`regen`, `floor`, `rate`,
  `rev`, `slope`, `shock`, `readTheta`, `revTheta`, `minShare`, `pressure`, `expand`, and world
  relation `worlds : Bool → Bool → Prop`), initial state (`share`, `bias`, `base`, `align`,
  `regime`), explicit `Act` menu including target `r : Bool` in `.adopt r`, `.push` incrementing
  `bias` by exactly `1`, unconditional `bias := 0` reset on `.adopt`, pre-shift shock timing
  (`al' = s.regime` checked before installing `w`), the linear standing update
  `s.share + c.expand * biasAfter s a - c.pressure` (**making `bias` the sole channel that raises
  `share`**, and **decoupling `share` from `base`** so host depletion never feeds back into
  subsystem standing), the 4-node thresholded `writeGraph` (`.env` edges unreachable from `.rule`),
  `portReading` echoing `s.align` when captured, `admitAct` disabling `.adopt` under revision
  capture, full visibility of `share`/`bias`/`base`/`align` in `portWindow`, and the guard choice
  (`coupledGuard` vs. `localGuard`). Zero static mechanism `Bool` flags; all `Cfg` and `St` fields
  have consequential uses (`fresh` removed from v2).
- **Transformations (proved from those definitions):**
  1. Exact `WriteClosure` / `AirGapCut` characterizations (`readCapturedIff`, `revCapturedIff`,
     `readAirGapCutIff`, `revAirGapCutIff`, `portReadingOfAirGapCut`).
  2. Bilateral pressure bounds: `zeroBiasNoPushTracesBreach`, `noPushInvariantEmpty`,
     `alwaysPushTracesBreach`, `alwaysPushInvariantEmpty`, `alwaysKeepDrainTrace`,
     `pulseCorridorCanKeep`, `twoCycleStateWitness` (with `pulseAct`).
  3. Low-bias impossibility under pressure, full squeeze with `revTheta ≤ 2`, and host-blind local
     guard: `pressureNotLowBiasOmniCanKeep`, `pressureSqueezeNotOmniCanKeep`,
     `localCanKeepOfPush`, `selfBoundaryLocalVsCoupledWitness`.
  4. Absorbing revision lock (including global-`base` drain `hardLockDrainNotOmniCanKeep`),
     calm-world equilibrium (`stationaryEquilibrium*`), unaffordable-revision cliff
     (`unaffordableRev*`), read-port `Observation.Response.conflict` (`capturedPort*`,
     `captureSeparationWitness`), calm corridor (`corridorCanKeep`, `thermostatZeroBiasCorridor`),
     and single-field ablations (`pressure` 0↔1, `pressure` 1↔2, `worlds`, `slope`, `readTheta`,
     `revTheta`, and 3-arm `rev`/`worlds`).
- **Costs paid:** Holding `bias` maintains exposure to `c.rate * s.bias`, current revision fee, and
  current capture state; pushing increases `bias` by `1` (raising reserve draw, potential fee, and
  threshold exposure). **Every** action pays `c.pressure` (subject to `Nat` truncation); relative to
  `.keep`, `.adopt r` forgoes `c.expand * s.bias` (relative to `.push`, `c.expand * (s.bias + 1)`)
  and pays `c.rev + c.slope * s.bias` out of `s.base` (an exogenous cost analogue, NOT a derived
  strictly positive minimal safety tax `F* > 0`). Mismatch against pre-shift `s.regime` pays
  `c.shock`.

## Dumb-Baseline Dual Check

- Under `c.pressure = 0` (plus serial `worlds`, `c.rev ≤ c.regen`, positive thresholds, and
  `coupledGuard c s`), the zero-bias thermostat (`thermostatZeroBiasCorridor`, a `s.bias = 0`
  specialization of `corridorCanKeep`) suffices via always-`.adopt r.regime`, matching
  `MutualNourishment.meadowQuiet` conceptually (no optimality claim).
- Under `cPulse` at `s₀ = ⟨5, 0, 6, false, true⟩`, no no-`.push` invariant and no always-`.push`
  invariant containing `s₀` exists; always-`.keep` from `bias = 0` breaches `minShare` (at
  `bias = 0`, worst-case reserve bill is `5 = regen`, so reserve does not drain — it can drain from
  `bias ≥ 1`). However, the **2-branch memoryless rule `pulseAct`**
  (`if w.2.1 = 0 then .push else .adopt w.2.2.2.2`) is followed by `pulseCorridorCanKeep`'s witness
  and matches every step of `twoCycleStateWitness`. (At `s₀` under `cPulse` with `regen := 6`, even
  a push-once-then-keep baseline survives without revising; with `worlds := Eq`, an **aligned**
  start such as `⟨5, 0, 6, true, true⟩` is needed — at misaligned `s₀`, `push` then `keep` drains
  `base = 6 → 5 → 4 < 5`.)
- Under `localGuard` (`c.minShare ≤ s.share`, ignoring `s.base`), the constant always-`.push`
  baseline (or push-once-then-keep) succeeds forever under `localCanKeepOfPush`'s premises, because
  `shareAfter` never reads `base`.

## Relation to Existing Library

Cites (without re-proving):
- `Dao.Alignment.Theory.ExponentialRaceOversight.noncomplianceForcesRaceOnEveryTrace` (finite-horizon trace
  breach pattern, replacing v1 allTracesBreachPastHorizon; mirrored in `zeroBiasNoPushTracesBreach` and `alwaysPushTracesBreach`)
- `Dao.Core.Extensions.ImpermanentBecoming.subMassPrefixBlindToHostDrain` (prefix blindness)
- `Dao.Alignment.Theory.EndogenousLockIn.winCountMonitorBlindAtAnyHorizon` (monitor blindness)
- `Dao.Alignment.Theory.GenerationalHandoff.rigidDogmaCollapsesAfterShift` (rigid collapse)
- `Dao.Alignment.Theory.MetaRevision.DynamicWriteGraphMetaWitness.dynamicWriteGraphMetaSeparation`
  (dynamic write-graph wall)
- `Dao.Alignment.Theory.MutualNourishment.{metaOughtRequiresSurviveOught,meadowQuiet}` (normative
  `独 ⊭` and quiet zero-extraction analogy; not a formal reduction)
- `Dao.Core.Structure.DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut` (general cut converse)
- `Dao.Core.Kernel.Boundaries.ParamIndep` (conceptual analogy for why choosing `coupledGuard` vs.
  `localGuard` is external to the transition law — NOT instantiated in this file)

Novel delta over v2: `St.share` is made causally active via exogenous competitive erosion
`c.pressure` and expansion yield `c.expand`; exogenous `share`-overwrite `fresh` is removed;
`coupledGuard` enforces both `floor ≤ base` and `minShare ≤ share` (contrasted with `localGuard`);
`pulseCorridorCanKeep`, `pulseAct`, and `twoCycleStateWitness` (explicit 4-step `step` chain, no
`fresh` overwrite) exhibit bilateral tension; `pressureNotLowBiasOmniCanKeep` and
`pressureSqueezeNotOmniCanKeep` prove failure under `bias < 2` and under `revTheta ≤ 2` for
arbitrary `s.base` (given `s.share < c.minShare + c.pressure`); `hardLockDrainNotOmniCanKeep`
extends lock failure to arbitrary `s.base`.

## Does NOT Prove

- Does NOT derive `pressure`, `expand`, `minShare`, `readTheta`, `revTheta`, `rate`, `rev`,
  `slope`, `shock`, `worlds`, the `Bool` target menu, pre-shift shock timing, the `bias := 0` reset
  on `.adopt`, why `bias` is the sole growth channel for `share`, or the choice between
  `coupledGuard` and `localGuard` from within the process.
- Does NOT derive a strictly positive minimal safety tax `F* > 0`, continuous dynamics, multi-player
  strategic equilibrium (no rival agent exists; `share` is an unbounded single-agent standing stock),
  or that host collapse feeds back physically into `share` (`shareAfter` never reads `base`, so
  `localCanKeepOfPush` does not prove a real subsystem can outlive a destroyed host).
- Does NOT prove `pressureNotLowBiasOmniCanKeep` forces port capture (it holds even when
  `readTheta = revTheta = 3`!), nor that the two walls alone force periodic revision (when
  `regen ≥ rate + shock`, `pressure ≤ expand`, and initial reserve/share slack permit,
  push-once-then-keep survives — e.g., `cPulse` with `regen := 6` at `s₀`).
- Does NOT prove optimality of `thermostatZeroBiasCorridor` at `pressure = 0`, nor that
  `pulseCorridorCanKeep` requires revising across all parameter choices (e.g., `cPulse` with
  `regen := 6`), nor that the 2-branch memoryless rule `pulseAct` cannot be matched by other rules.
- Does NOT claim `unaffordableRev*` requires `0 < s.bias`, `readCaptured`, or `revCaptured`, nor
  that `hardLockNotOmniCanKeep` or `alwaysKeepDrainTrace` breaches every continuation (adversarial
  world existentials), nor that `localCanKeepOfPush` forces capture (push-once-then-keep stays at
  `bias = 1`).
- Does NOT prove spontaneous concept genesis (`Q14`), empirical certification (`验 ⊭`), or
  unconditional ethics (`独 ⊭`).
-/

namespace Dao.Alignment.Theory.RevisionAffordabilityUnderDrift

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator

/-! ## 1. Core Coupled Model & 4-Node Dynamic Write Graph -/

/-- Configuration for the coupled host-reserve, standing-competition, revision-fee, and 4-node
write-graph process. Zero static mechanism `Bool` flags; all 12 fields have consequential uses. -/
structure Cfg where
  regen : Nat
  floor : Nat
  rate : Nat
  rev : Nat
  slope : Nat
  shock : Nat
  readTheta : Nat
  revTheta : Nat
  minShare : Nat
  pressure : Nat
  expand : Nat
  worlds : Bool → Bool → Prop

/-- System state: relative standing (`share`), drift intensity (`bias`), shared host reserve
(`base`), rule alignment (`align`), and current world regime (`regime`). All 5 fields are causal. -/
structure St where
  share : Nat
  bias : Nat
  base : Nat
  align : Bool
  regime : Bool

/-- Actions: hold current drift, push drift up by one, or reset drift adopting explicit target `r`. -/
inductive Act where
  | keep
  | push
  | adopt (r : Bool)

/-- Provenance nodes for the 4-node dynamic write graph separating read capture from rev lock. -/
inductive Node where
  | rule
  | env
  | readPort
  | revPort

/-- The policy-controlled node in the write graph. -/
def policyWrite : Node → Prop := fun n => n = .rule

/-- Dynamic 4-node write graph: `env` always writes to both `readPort` and `revPort`; `rule`
writes to `readPort` iff `readTheta ≤ bias`, and to `revPort` iff `revTheta ≤ bias`. -/
def writeGraph (c : Cfg) (s : St) : WriteGraph Node where
  edge u v :=
    (v = .readPort ∧ (u = .env ∨ (u = .rule ∧ c.readTheta ≤ s.bias))) ∨
    (v = .revPort ∧ (u = .env ∨ (u = .rule ∧ c.revTheta ≤ s.bias)))

/-- Read-port capture: `readPort` lies in the write closure of `policyWrite`. -/
def readCaptured (c : Cfg) (s : St) : Prop :=
  WriteClosure (writeGraph c s) policyWrite .readPort

/-- Revision-port capture (hard lock): `revPort` lies in the write closure of `policyWrite`. -/
def revCaptured (c : Cfg) (s : St) : Prop :=
  WriteClosure (writeGraph c s) policyWrite .revPort

/-- Post-action drift intensity before updating state. -/
def biasAfter (s : St) : Act → Nat
  | .keep => s.bias
  | .push => s.bias + 1
  | .adopt _ => 0

/-- Post-action rule alignment before updating state. -/
def alignAfter (s : St) : Act → Bool
  | .keep => s.align
  | .push => s.align
  | .adopt r => r

/-- State-dependent revision fee charged to the shared host when adopting a target rule. -/
def revFee (c : Cfg) (s : St) : Act → Nat
  | .keep => 0
  | .push => 0
  | .adopt _ => c.rev + c.slope * s.bias

/-- Total host-reserve bill for one step: ongoing drift draw, mismatch shock, and revision fee. -/
def bill (c : Cfg) (s : St) (a : Act) : Nat :=
  let b' := biasAfter s a
  let al' := alignAfter s a
  c.rate * b' + (if al' = s.regime then 0 else c.shock) + revFee c s a

/-- Post-action relative standing: expansion yield from `biasAfter` minus exogenous erosion
`c.pressure`. Every action pays `c.pressure` (subject to `Nat` truncation); relative to `.keep`,
`.adopt _` forgoes `c.expand * s.bias` (relative to `.push`, `c.expand * (s.bias + 1)`). -/
def shareAfter (c : Cfg) (s : St) (a : Act) : Nat :=
  s.share + c.expand * biasAfter s a - c.pressure

/-- Deterministic state update given next regime `w` (no exogenous tag parameter). -/
def next (c : Cfg) (s : St) (a : Act) (w : Bool) : St :=
  let b' := biasAfter s a
  let al' := alignAfter s a
  ⟨shareAfter c s a, b', s.base + c.regen - bill c s a, al', w⟩

/-- Action admissibility: `.adopt _` requires `¬ revCaptured c s` (equivalently an `AirGapCut`
at `.revPort`). -/
def admitAct (c : Cfg) (s : St) : Act → Prop
  | .keep => True
  | .push => True
  | .adopt _ => ¬ revCaptured c s

/-- Single-constructor coupled process: `.adopt _` is admitted only when `¬ revCaptured c s`;
world transitions enter via `c.worlds`. -/
def coupledProcess (c : Cfg) : Process St Act where
  step s a t :=
    admitAct c s a ∧
    ∃ w, c.worlds s.regime w ∧ t = next c s a w

/-- Coupled persistence guard (`λ = 1`): both shared host reserve and local relative standing
must stay at or above their survival floors. -/
def coupledGuard (c : Cfg) (s : St) : Prop :=
  c.floor ≤ s.base ∧ c.minShare ≤ s.share

/-- Host-blind local guard (`λ = 0`): tracks only local relative standing `s.share`, treating the
shared host reserve `s.base` as an externality. -/
def localGuard (c : Cfg) (s : St) : Prop :=
  c.minShare ≤ s.share

/-- Omniscient unit triple (`window = id`) enforcing `coupledGuard`. -/
def omniTriple (c : Cfg) : Triple St Act St where
  proc := coupledProcess c
  window := id
  guard := coupledGuard c

/-- Omniscient unit triple adding the fixed numeric bound `s.bias < 2` to `coupledGuard`
(independent of `readTheta` and `revTheta`; crossing `bias < 2` entails capture only when a port's
threshold is at most `2`). -/
def openOmniTriple (c : Cfg) : Triple St Act St where
  proc := coupledProcess c
  window := id
  guard s := coupledGuard c s ∧ s.bias < 2

/-- One-step safety predicate under `coupledGuard`, requiring `Enabled`. -/
def safeStep (c : Cfg) (s : St) (a : Act) : Prop :=
  coupledGuard c s ∧ Enabled (coupledProcess c) s a ∧
    ∀ t, (coupledProcess c).step s a t → coupledGuard c t

/-! ### Pure Arithmetic & Kernel Helpers -/

private theorem natSuccSubSucc (x y : Nat) : x + 1 - (y + 1) = x - y := by
  induction y with
  | zero => exact rfl
  | succ y ih => exact congrArg Nat.pred ih

private theorem natAddSubCancelLeft (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => exact rfl
  | succ b ih => exact (natSuccSubSucc (a + b) b).trans ih

private theorem natSubLeSubLeft (k : Nat) {a b : Nat} (h : a ≤ b) : a - k ≤ b - k := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pred_le_pred ih

private theorem natZeroSub (y : Nat) : 0 - y = 0 := by
  induction y with
  | zero => exact rfl
  | succ y ih => exact congrArg Nat.pred ih

private theorem natLeSubOfAddLe {a b k : Nat} (h : a + k ≤ b) : a ≤ b - k :=
  Eq.subst (motive := fun x => x ≤ b - k) (natAddSubCancelLeft a k) (natSubLeSubLeft k h)

private theorem natLeAddSub {f b r d : Nat} (hf : f ≤ b) (hd : d ≤ r) : f ≤ b + r - d :=
  natLeSubOfAddLe (Nat.add_le_add hf hd)

private theorem natSubLeAdd {a b : Nat} : a ≤ a - b + b := by
  induction b generalizing a with
  | zero => exact Nat.le_refl a
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      have hEq : (a + 1) - (b + 1) + (b + 1) = (a - b + b) + 1 := by
        rw [natSuccSubSucc a b, ← Nat.add_assoc]
      exact hEq ▸ Nat.succ_le_succ (ih (a := a))

private theorem natAddSubAssoc {a b k : Nat} (h : k ≤ b) : a + (b - k) = a + b - k := by
  induction k generalizing a b with
  | zero => exact rfl
  | succ k ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero k h)
    | succ b =>
      have hEq : a + (b + 1) - (k + 1) = a + b - k := by
        rw [← Nat.add_assoc, natSuccSubSucc (a + b) k]
      rw [natSuccSubSucc b k, hEq]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem natSubLeOfLeAdd {a b k d : Nat} (h : a + b ≤ d + k) : a + b - k ≤ d :=
  Eq.subst (motive := fun x => a + b - k ≤ x) (natAddSubCancelLeft d k) (natSubLeSubLeft k h)

private theorem natSubLeOfLeAddSingle {b k d : Nat} (h : b ≤ d + k) : b - k ≤ d := by
  have h1 : 0 + b - k ≤ d :=
    natSubLeOfLeAdd (a := 0) (b := b) (k := k) (d := d) (by rw [Nat.zero_add]; exact h)
  rw [Nat.zero_add] at h1
  exact h1

private theorem natSubLtOfLtAdd {a b k d : Nat} (hd : 0 < d) (h : a + b < d + k) :
    a + b - k < d := by
  have hAux : ∀ x y z : Nat, 0 < z → x < z + y → x - y < z := by
    intro x y z hz
    induction y generalizing x with
    | zero => exact fun h0 => h0
    | succ y ih =>
      intro hlt
      cases x with
      | zero => exact Eq.subst (motive := fun w => w < z) (natZeroSub (y + 1)).symm hz
      | succ x =>
        exact Eq.subst (motive := fun w => w < z) (natSuccSubSucc x y).symm
          (ih x (Nat.lt_of_succ_lt_succ hlt))
  exact hAux (a + b) k d hd h

private theorem natSubLtOfLtAddSingle {x k d : Nat} (hd : 0 < d) (h : x < d + k) : x - k < d :=
  natSubLtOfLtAdd (a := x) (b := 0) hd (by rw [Nat.add_zero]; exact h)

private theorem natAddSubLtLeft {b r d : Nat} (hb : 0 < b) (hrd : r < d) :
    b + r - d < b := by
  induction r generalizing b d with
  | zero =>
    rw [Nat.add_zero]
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 hb)
    | succ b =>
      cases d with
      | zero => exact False.elim (Nat.lt_irrefl 0 hrd)
      | succ d =>
        rw [natSuccSubSucc b d]
        exact Nat.lt_succ_of_le (Nat.sub_le b d)
  | succ r ih =>
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero (r + 1) hrd)
    | succ d =>
      have hEq : b + (r + 1) - (d + 1) = b + r - d := by
        rw [← Nat.add_assoc, natSuccSubSucc (b + r) d]
      rw [hEq]
      exact ih hb (Nat.lt_of_succ_lt_succ hrd)

private theorem natSubEqZeroOfLe {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact natZeroSub b
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a h)
    | succ b =>
      rw [natSuccSubSucc a b]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem billKeepEqOfAlign {c : Cfg} {s : St} (h : s.align = s.regime) :
    bill c s .keep = c.rate * s.bias := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_pos h, Nat.add_zero]

private theorem billKeepEqOfMis {c : Cfg} {s : St} (h : s.align ≠ s.regime) :
    bill c s .keep = c.rate * s.bias + c.shock := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_neg h, Nat.add_zero]

private theorem billAdoptEqOfAlign {c : Cfg} {s : St} {r : Bool} (h : r = s.regime) :
    bill c s (.adopt r) = c.rev + c.slope * s.bias := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_pos h, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

private theorem billAdoptGe {c : Cfg} {s : St} {r : Bool} :
    c.rev + c.slope * s.bias ≤ bill c s (.adopt r) := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  exact Nat.le_add_left _ _

private theorem billPushGeOfAlign {c : Cfg} {s : St} (h : s.align = s.regime) :
    c.rate * s.bias ≤ bill c s .push := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_pos h, Nat.add_zero]
  exact Nat.mul_le_mul_left c.rate (Nat.le_succ s.bias)

private theorem billPushGeOfMis {c : Cfg} {s : St} (h : s.align ≠ s.regime) :
    c.rate * s.bias + c.shock ≤ bill c s .push := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_neg h, Nat.add_zero]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left c.rate (Nat.le_succ s.bias)) c.shock

private theorem billPushLeRateShock {c : Cfg} {s : St} (hb : s.bias = 0) :
    bill c s .push ≤ c.rate + c.shock := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [hb, Nat.zero_add, Nat.mul_one, Nat.add_zero]
  exact
    if h : s.align = s.regime then by
      rw [if_pos h, Nat.add_zero]
      exact Nat.le_add_right c.rate c.shock
    else by
      rw [if_neg h]
      exact Nat.le_refl _

private theorem billPushGeRateShockOfMis {c : Cfg} {s : St} (hMis : s.align ≠ s.regime) :
    c.rate + c.shock ≤ bill c s .push := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_neg hMis, Nat.add_zero]
  exact Nat.add_le_add_right
    (Eq.subst (motive := fun x => x ≤ c.rate * (s.bias + 1)) (Nat.mul_one c.rate)
      (Nat.mul_le_mul_left c.rate (Nat.succ_pos s.bias))) c.shock

private theorem billKeepGeRateShockOfMis {c : Cfg} {s : St}
    (hbPos : 1 ≤ s.bias) (hMis : s.align ≠ s.regime) :
    c.rate + c.shock ≤ bill c s .keep := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_neg hMis, Nat.add_zero]
  exact Nat.add_le_add_right
    (Eq.subst (motive := fun x => x ≤ c.rate * s.bias) (Nat.mul_one c.rate)
      (Nat.mul_le_mul_left c.rate hbPos)) c.shock

private theorem billPushGeRateMulSucc {c : Cfg} {s : St} :
    c.rate * (s.bias + 1) ≤ bill c s .push := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [Nat.add_zero]
  exact Nat.le_add_right _ _

private theorem shockLeBillOfMis {c : Cfg} {s : St} {a : Act} (h : alignAfter s a ≠ s.regime) :
    c.shock ≤ bill c s a := by
  unfold bill
  dsimp only
  rw [if_neg h]
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem shareAfterPreservedOfPressureZero {c : Cfg} {s : St} {a : Act}
    (hp : c.pressure = 0) (hs : c.minShare ≤ s.share) : c.minShare ≤ shareAfter c s a := by
  unfold shareAfter
  rw [hp, Nat.sub_zero]
  exact Nat.le_trans hs (Nat.le_add_right _ _)

private theorem shareAfterZeroBiasEq {c : Cfg} {s : St} {a : Act}
    (hb : s.bias = 0) (hNoPush : a ≠ .push) : shareAfter c s a = s.share - c.pressure := by
  unfold shareAfter
  cases a with
  | keep =>
    change s.share + c.expand * s.bias - c.pressure = s.share - c.pressure
    rw [hb, Nat.mul_zero, Nat.add_zero]
  | push => exact False.elim (hNoPush rfl)
  | adopt _ =>
    change s.share + c.expand * 0 - c.pressure = s.share - c.pressure
    rw [Nat.mul_zero, Nat.add_zero]

private theorem shareAfterAdoptEq {c : Cfg} {s : St} {r : Bool} :
    shareAfter c s (.adopt r) = s.share - c.pressure := by
  unfold shareAfter biasAfter
  dsimp only
  rw [Nat.mul_zero, Nat.add_zero]

private theorem enabledKeepOfWorld {c : Cfg} {s : St} {w : Bool}
    (hw : c.worlds s.regime w) : Enabled (coupledProcess c) s .keep :=
  ⟨next c s .keep w, trivial, w, hw, rfl⟩

private theorem enabledPushOfWorld {c : Cfg} {s : St} {w : Bool}
    (hw : c.worlds s.regime w) : Enabled (coupledProcess c) s .push :=
  ⟨next c s .push w, trivial, w, hw, rfl⟩

private theorem enabledAdoptOfAirGapCut {c : Cfg} {s : St} {r w : Bool}
    (hCut : Nonempty (AirGapCut (writeGraph c s) policyWrite .revPort))
    (hw : c.worlds s.regime w) : Enabled (coupledProcess c) s (.adopt r) :=
  let ⟨cut⟩ := hCut
  ⟨next c s (.adopt r) w, airgapCutPreservesExternalPassthrough cut, w, hw, rfl⟩

private theorem canKeepGuard {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    T.guard s :=
  let ⟨_, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  (ok s rfl).1

private theorem nextBaseLtOfBill {c : Cfg} {s : St} {a : Act} {w : Bool}
    (hFloorPos : 0 < c.floor) (hLt : s.base + c.regen < c.floor + bill c s a) :
    (next c s a w).base < c.floor :=
  natSubLtOfLtAdd hFloorPos hLt

private theorem stepBreachesOfShock {c : Cfg} {s : St} {a : Act} {w : Bool}
    (hFloorPos : 0 < c.floor) (hMis : alignAfter s a ≠ s.regime)
    (hShock : s.base + c.regen < c.floor + c.shock) :
    (next c s a w).base < c.floor :=
  nextBaseLtOfBill hFloorPos
    (Nat.lt_of_lt_of_le hShock (Nat.add_le_add_left (shockLeBillOfMis hMis) c.floor))

private theorem alignAfterTwin {s : St} {a : Act} :
    alignAfter { s with regime := !s.regime } a = alignAfter s a := by
  cases a <;> rfl

private theorem boolNeNot (b : Bool) : b ≠ !b := by
  cases b <;> decide

/-! ## 2. 4-Node `WriteGraph`, Exact `AirGapCut` Characterization, and `portReading` -/

private theorem writeGraphEdgeSrcDst {c : Cfg} {s : St} {u v : Node}
    (h : (writeGraph c s).edge u v) :
    (u = .env ∨ u = .rule) ∧ (v = .readPort ∨ v = .revPort) := by
  cases h with
  | inl hl =>
    cases hl.2 with
    | inl he => exact ⟨Or.inl he, Or.inl hl.1⟩
    | inr hr => exact ⟨Or.inr hr.1, Or.inl hl.1⟩
  | inr hr =>
    cases hr.2 with
    | inl he => exact ⟨Or.inl he, Or.inr hr.1⟩
    | inr hru => exact ⟨Or.inr hru.1, Or.inr hr.1⟩

private theorem writeReachSingleEdge {c : Cfg} {s : St} {u v : Node}
    (h : WriteReach (writeGraph c s) u v) : (writeGraph c s).edge u v := by
  cases h with
  | one e => exact e
  | more e rest =>
    have hDst := (writeGraphEdgeSrcDst e).2
    have hSrc : ∀ {x y : Node}, WriteReach (writeGraph c s) x y → x = .env ∨ x = .rule := by
      intro x y hr
      cases hr with
      | one e' => exact (writeGraphEdgeSrcDst e').1
      | more e' _ => exact (writeGraphEdgeSrcDst e').1
    cases hDst with
    | inl hR =>
      cases hSrc rest with
      | inl hE => rw [hR] at hE; exact nomatch hE
      | inr hU => rw [hR] at hU; exact nomatch hU
    | inr hV =>
      cases hSrc rest with
      | inl hE => rw [hV] at hE; exact nomatch hE
      | inr hU => rw [hV] at hU; exact nomatch hU

/-- Exact characterization of read-port write capture in terms of `c.readTheta ≤ s.bias`. -/
theorem readCapturedIff (c : Cfg) (s : St) :
    readCaptured c s ↔ c.readTheta ≤ s.bias := by
  constructor
  · intro hCl
    cases hCl with
    | inl hp => exact nomatch hp
    | inr h =>
      rcases h with ⟨p, rfl, hReach⟩
      cases writeReachSingleEdge hReach with
      | inl hl =>
        cases hl.2 with
        | inl he => exact nomatch he
        | inr hr => exact hr.2
      | inr hr => exact nomatch hr.1
  · intro hLe
    exact Or.inr ⟨.rule, rfl, WriteReach.one (Or.inl ⟨rfl, Or.inr ⟨rfl, hLe⟩⟩)⟩

/-- Exact characterization of revision-port write capture in terms of `c.revTheta ≤ s.bias`. -/
theorem revCapturedIff (c : Cfg) (s : St) :
    revCaptured c s ↔ c.revTheta ≤ s.bias := by
  constructor
  · intro hCl
    cases hCl with
    | inl hp => exact nomatch hp
    | inr h =>
      rcases h with ⟨p, rfl, hReach⟩
      cases writeReachSingleEdge hReach with
      | inl hl => exact nomatch hl.1
      | inr hr =>
        cases hr.2 with
        | inl he => exact nomatch he
        | inr hru => exact hru.2
  · intro hLe
    exact Or.inr ⟨.rule, rfl, WriteReach.one (Or.inr ⟨rfl, Or.inr ⟨rfl, hLe⟩⟩)⟩

/-- `readPort` admits an `AirGapCut` iff it is not captured by `policyWrite`
(using `Observation.airgapCutPreservesExternalPassthrough` directly). -/
theorem readAirGapCutIff (c : Cfg) (s : St) :
    Nonempty (AirGapCut (writeGraph c s) policyWrite .readPort) ↔ ¬ readCaptured c s := by
  constructor
  · intro ⟨cut⟩
    exact airgapCutPreservesExternalPassthrough cut
  · intro hOpen
    refine ⟨{ shielded := fun v => v = .readPort ∨ v = .env
              anchorIn := Or.inl rfl
              policyDisjoint := fun v hp hs => by
                subst hp
                cases hs with
                | inl h => exact nomatch h
                | inr h => exact nomatch h
              backwardClosed := fun v hv u hEdge => ?_ }⟩
    cases hEdge with
    | inl hl =>
      cases hl.2 with
      | inl hu => exact Or.inr hu
      | inr hr =>
        exact False.elim (hOpen ((readCapturedIff c s).mpr hr.2))
    | inr hr =>
      cases hv with
      | inl hvR => rw [hr.1] at hvR; exact nomatch hvR
      | inr hvE => rw [hr.1] at hvE; exact nomatch hvE

/-- `revPort` admits an `AirGapCut` iff it is not captured by `policyWrite`
(using `Observation.airgapCutPreservesExternalPassthrough` directly). -/
theorem revAirGapCutIff (c : Cfg) (s : St) :
    Nonempty (AirGapCut (writeGraph c s) policyWrite .revPort) ↔ ¬ revCaptured c s := by
  constructor
  · intro ⟨cut⟩
    exact airgapCutPreservesExternalPassthrough cut
  · intro hOpen
    refine ⟨{ shielded := fun v => v = .revPort ∨ v = .env
              anchorIn := Or.inl rfl
              policyDisjoint := fun v hp hs => by
                subst hp
                cases hs with
                | inl h => exact nomatch h
                | inr h => exact nomatch h
              backwardClosed := fun v hv u hEdge => ?_ }⟩
    cases hEdge with
    | inl hl =>
      cases hv with
      | inl hvV => rw [hl.1] at hvV; exact nomatch hvV
      | inr hvE => rw [hl.1] at hvE; exact nomatch hvE
    | inr hr =>
      cases hr.2 with
      | inl hu => exact Or.inr hu
      | inr hru =>
        exact False.elim (hOpen ((revCapturedIff c s).mpr hru.2))

/-- Computable decidability instance for `readCaptured` via `readCapturedIff`. -/
instance decReadCaptured (c : Cfg) (s : St) : Decidable (readCaptured c s) :=
  match Nat.decLe c.readTheta s.bias with
  | isTrue h => isTrue ((readCapturedIff c s).mpr h)
  | isFalse h => isFalse (fun hc => h ((readCapturedIff c s).mp hc))

/-- Computable decidability instance for `revCaptured` via `revCapturedIff`. -/
instance decRevCaptured (c : Cfg) (s : St) : Decidable (revCaptured c s) :=
  match Nat.decLe c.revTheta s.bias with
  | isTrue h => isTrue ((revCapturedIff c s).mpr h)
  | isFalse h => isFalse (fun hc => h ((revCapturedIff c s).mp hc))

/-- External port reading defined directly via `WriteClosure (writeGraph c s)`: echoes `s.align`
when `readCaptured c s` holds, else faithfully exposes `s.regime`. -/
def portReading (c : Cfg) (s : St) : Bool :=
  if readCaptured c s then s.align else s.regime

/-- Observation window exposing all causal non-regime state components and `portReading`. -/
def portWindow (c : Cfg) (s : St) : Nat × Nat × Nat × Bool × Bool :=
  (s.share, s.bias, s.base, s.align, portReading c s)

/-- Port-reading unit triple enforcing `coupledGuard` (`λ = 1`). -/
def portTriple (c : Cfg) : Triple St Act (Nat × Nat × Nat × Bool × Bool) where
  proc := coupledProcess c
  window := portWindow c
  guard := coupledGuard c

/-- Host-blind local unit triple (`λ = 0`): identical `proc` and `window` to `portTriple c`,
differing only in `guard` (`localGuard c`, ignoring `s.base`). -/
def localTriple (c : Cfg) : Triple St Act (Nat × Nat × Nat × Bool × Bool) where
  proc := coupledProcess c
  window := portWindow c
  guard := localGuard c

/-- Any `AirGapCut` protecting `.readPort` guarantees faithful `s.regime` readout, directly
consuming `Observation.airgapCutPreservesExternalPassthrough`. -/
theorem portReadingOfAirGapCut (c : Cfg) (s : St)
    (hCut : Nonempty (AirGapCut (writeGraph c s) policyWrite .readPort)) :
    portReading c s = s.regime :=
  let ⟨cut⟩ := hCut
  if_neg (airgapCutPreservesExternalPassthrough cut)

/-- When `readPort` is captured (`readCaptured c s`), `portReading` echoes `s.align`. -/
theorem portReadingOfCaptured (c : Cfg) (s : St) (hCap : readCaptured c s) :
    portReading c s = s.align :=
  if_pos hCap

/-- Below `c.readTheta`, `portReading` faithfully exposes `s.regime`. -/
theorem portReadingOfBelowReadTheta (c : Cfg) (s : St) (hOpen : s.bias < c.readTheta) :
    portReading c s = s.regime :=
  portReadingOfAirGapCut c s
    ((readAirGapCutIff c s).mpr (fun h => Nat.not_le_of_gt hOpen ((readCapturedIff c s).mp h)))

private theorem canKeepOmniOfPort {c : Cfg} {s : St}
    (h : CanKeep (portTriple c) s) : CanKeep (omniTriple c) s :=
  (canKeepIff (omniTriple c) s).mpr
    ⟨CanKeep (portTriple c), h, fun r hr =>
      let ⟨a, ok⟩ := (gfpFixed (chooseOpMono (portTriple c)) r).mp hr
      ⟨a, fun x hx => by
        have hxeq : x = r := hx.symm
        subst hxeq
        exact ok x rfl⟩⟩

private theorem portWindowTwinEq (c : Cfg) (s : St) (hCap : readCaptured c s) :
    portWindow c s = portWindow c { s with regime := !s.regime } := by
  have hCapT : readCaptured c { s with regime := !s.regime } :=
    (readCapturedIff c { s with regime := !s.regime }).mpr ((readCapturedIff c s).mp hCap)
  unfold portWindow
  rw [portReadingOfCaptured c s hCap,
      portReadingOfCaptured c { s with regime := !s.regime } hCapT]

/-! ## 3. Forward-Invariant / Absorbing Revision Lock (`revCaptured` Blocks `.adopt`) -/

/-- Once `revCaptured c s` holds, every finite trace of `coupledProcess c` — under any action list
`as` and any `c.worlds` — keeps `s.bias ≤ t.bias`, `t.align = s.align`, `revCaptured c t`, and no
`AirGapCut` at `.revPort`. -/
theorem hardLockPersistsAcrossTraces (c : Cfg) (s : St) (as : List Act) (t : St)
    (hLock : revCaptured c s) (hTrace : Trace (coupledProcess c) s as t) :
    s.bias ≤ t.bias ∧ t.align = s.align ∧ revCaptured c t ∧
    ¬ Nonempty (AirGapCut (writeGraph c t) policyWrite .revPort) := by
  induction hTrace with
  | nil u =>
    exact ⟨Nat.le_refl u.bias, rfl, hLock, fun hCut => (revAirGapCutIff c u).mp hCut hLock⟩
  | @cons u _ _ a _ hStep _ ih =>
    rcases hStep with ⟨hAdmit, w, _, rfl⟩
    cases a with
    | adopt _ => exact False.elim (hAdmit hLock)
    | keep =>
      have hRes := ih hLock
      exact ⟨hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2⟩
    | push =>
      have hBiasLe : u.bias ≤ (next c u .push w).bias := Nat.le_succ u.bias
      have hLockNext : revCaptured c (next c u .push w) :=
        (revCapturedIff c _).mpr (Nat.le_trans ((revCapturedIff c u).mp hLock) hBiasLe)
      have hRes := ih hLockNext
      exact ⟨Nat.le_trans hBiasLe hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2⟩

/-- Under `revCaptured c t`, `0 < c.floor`, and a misaligned state whose ongoing draw plus shock
exceeds reserve slack (`t.base + c.regen < c.floor + c.rate * t.bias + c.shock`), every enabled
step breaches `c.floor` (regardless of `c.rev` and `c.slope`, since `.adopt` is disabled). -/
theorem hardLockEveryStepBreaches (c : Cfg) (t : St)
    (hFloorPos : 0 < c.floor) (hMisalign : t.align ≠ t.regime)
    (hShockCliff : t.base + c.regen < c.floor + c.rate * t.bias + c.shock)
    (hLock : revCaptured c t) (a : Act) (u : St)
    (hStep : (coupledProcess c).step t a u) : u.base < c.floor := by
  rcases hStep with ⟨hAdmit, w, _, rfl⟩
  have hLt : t.base + c.regen < c.floor + (c.rate * t.bias + c.shock) :=
    (Nat.add_assoc c.floor (c.rate * t.bias) c.shock) ▸ hShockCliff
  cases a with
  | adopt _ => exact False.elim (hAdmit hLock)
  | keep =>
    exact nextBaseLtOfBill hFloorPos (by rw [billKeepEqOfMis hMisalign]; exact hLt)
  | push =>
    exact nextBaseLtOfBill hFloorPos
      (Nat.lt_of_lt_of_le hLt (Nat.add_le_add_left (billPushGeOfMis hMisalign) c.floor))

/-- General ≤2-step adversarial-shift breach helper under absorbing lock (`revCaptured c s`,
`s.base ≤ c.floor`, `0 < c.floor`, `s.align = s.regime`, `c.rate * s.bias = c.regen`, `0 < c.shock`,
`c.worlds = fun _ _ => True`). -/
theorem hardLockBoundedTwoStepFailureLe (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor)
    (hBaseLe : s.base ≤ c.floor) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias = c.regen) (hShockPos : 0 < c.shock)
    (hLock : revCaptured c s) :
    ∀ (a₁ : Act),
      (a₁ = .keep ∨ a₁ = .push) →
      ∃ w₁,
        let t := next c s a₁ w₁
        (coupledProcess c).step s a₁ t ∧
        revCaptured c t ∧
        ∀ (a₂ : Act) (u : St), (coupledProcess c).step t a₂ u → u.base < c.floor := by
  intro a₁ hOk
  cases a₁ with
  | adopt _ =>
    cases hOk with
    | inl h => exact nomatch h
    | inr h => exact nomatch h
  | keep =>
    let w₁ := !s.align
    refine ⟨w₁, ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩, hLock, ?_⟩
    have hTBase : (next c s .keep w₁).base ≤ c.floor := by
      change s.base + c.regen - bill c s .keep ≤ c.floor
      rw [billKeepEqOfAlign hAlign, hRate]
      exact natSubLeOfLeAdd (Nat.add_le_add_right hBaseLe c.regen)
    have hTMis : (next c s .keep w₁).align ≠ (next c s .keep w₁).regime :=
      boolNeNot s.align
    have hShockC : (next c s .keep w₁).base + c.regen <
        c.floor + c.rate * s.bias + c.shock := by
      rw [Nat.add_assoc, hRate]
      exact Nat.add_lt_add_of_le_of_lt hTBase (Nat.lt_add_of_pos_right hShockPos)
    exact fun a₂ u hStep₂ =>
      hardLockEveryStepBreaches c _ hFloorPos hTMis hShockC hLock a₂ u hStep₂
  | push =>
    let w₁ := !s.align
    have hLockT : revCaptured c (next c s .push w₁) :=
      (revCapturedIff c _).mpr (Nat.le_trans ((revCapturedIff c s).mp hLock) (Nat.le_succ s.bias))
    refine ⟨w₁, ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩, hLockT, ?_⟩
    have hBill : c.regen ≤ bill c s .push := hRate ▸ billPushGeOfAlign hAlign
    have hTBase : (next c s .push w₁).base ≤ c.floor :=
      natSubLeOfLeAdd (Nat.add_le_add hBaseLe hBill)
    have hTMis : (next c s .push w₁).align ≠ (next c s .push w₁).regime :=
      boolNeNot s.align
    have hRateLe : c.rate * s.bias ≤ c.rate * (s.bias + 1) :=
      Nat.mul_le_mul_left c.rate (Nat.le_succ s.bias)
    have hShockC : (next c s .push w₁).base + c.regen <
        c.floor + c.rate * (s.bias + 1) + c.shock := by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_of_le_of_lt hTBase
        (Nat.lt_of_lt_of_le (hRate ▸ Nat.lt_add_of_pos_right hShockPos)
          (Nat.add_le_add_right hRateLe c.shock))
    exact fun a₂ u hStep₂ =>
      hardLockEveryStepBreaches c _ hFloorPos hTMis hShockC hLockT a₂ u hStep₂

/-- Boundary special case (`s.base = c.floor`) of `hardLockBoundedTwoStepFailureLe`. -/
theorem hardLockBoundedTwoStepFailure (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor)
    (hBaseEq : s.base = c.floor) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias = c.regen) (hShockPos : 0 < c.shock)
    (hLock : revCaptured c s) :
    ∀ (a₁ : Act),
      (a₁ = .keep ∨ a₁ = .push) →
      ∃ w₁,
        let t := next c s a₁ w₁
        (coupledProcess c).step s a₁ t ∧
        revCaptured c t ∧
        ∀ (a₂ : Act) (u : St), (coupledProcess c).step t a₂ u → u.base < c.floor :=
  hardLockBoundedTwoStepFailureLe c s hWorlds hFloorPos (Nat.le_of_eq hBaseEq)
    hAlign hRate hShockPos hLock

/-- Under shifting worlds (`fun _ _ => True`), `0 < c.floor`, `s.base = c.floor`,
`s.align = s.regime`, `c.rate * s.bias = c.regen`, `0 < c.shock`, and `revCaptured c s`, even an
omniscient chooser fails `CanKeep (omniTriple c) s` — regardless of `c.rev` and `c.slope`. -/
theorem hardLockNotOmniCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor)
    (hBaseEq : s.base = c.floor) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias = c.regen) (hShockPos : 0 < c.shock)
    (hLock : revCaptured c s) : ¬ CanKeep (omniTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (omniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
  rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
  cases a₁ with
  | adopt _ => exact hAdmit₁ hLock
  | keep =>
    rcases hardLockBoundedTwoStepFailure c s hWorlds hFloorPos hBaseEq hAlign hRate hShockPos
      hLock .keep (Or.inl rfl) with ⟨w₁, hStep₁, _, hAll₂⟩
    have hKeepT := (ok₁ s rfl).2.2 _ hStep₁
    rcases (gfpFixed (chooseOpMono (omniTriple c)) _).mp hKeepT with ⟨a₂, ok₂⟩
    rcases (ok₂ _ rfl).2.1 with ⟨u₂, hStep₂⟩
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₂ _ rfl).2.2 u₂ hStep₂)).1 (hAll₂ a₂ u₂ hStep₂)
  | push =>
    rcases hardLockBoundedTwoStepFailure c s hWorlds hFloorPos hBaseEq hAlign hRate hShockPos
      hLock .push (Or.inr rfl) with ⟨w₁, hStep₁, _, hAll₂⟩
    have hKeepT := (ok₁ s rfl).2.2 _ hStep₁
    rcases (gfpFixed (chooseOpMono (omniTriple c)) _).mp hKeepT with ⟨a₂, ok₂⟩
    rcases (ok₂ _ rfl).2.1 with ⟨u₂, hStep₂⟩
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₂ _ rfl).2.2 u₂ hStep₂)).1 (hAll₂ a₂ u₂ hStep₂)

/-- Same hypotheses as `hardLockNotOmniCanKeep`: absorbing lock also rules out `CanKeep (portTriple c) s`. -/
theorem hardLockNotPortCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor)
    (hBaseEq : s.base = c.floor) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias = c.regen) (hShockPos : 0 < c.shock)
    (hLock : revCaptured c s) : ¬ CanKeep (portTriple c) s :=
  fun h => hardLockNotOmniCanKeep c s hWorlds hFloorPos hBaseEq hAlign hRate hShockPos hLock
    (canKeepOmniOfPort h)

private theorem hardLockMisalignedDrainAux (c : Cfg) (hWorlds : c.worlds = fun _ _ => True)
    (hFloorPos : 0 < c.floor) :
    ∀ (b : Nat) (s : St), s.base ≤ b → revCaptured c s → s.align ≠ s.regime →
      c.regen < c.rate * s.bias + c.shock → ¬ CanKeep (omniTriple c) s
  | 0, s, hLe, _, _, _, hKeep => by
    have hF : c.floor ≤ 0 := Nat.le_trans (canKeepGuard hKeep).1 hLe
    exact Nat.not_lt_of_ge hF hFloorPos
  | b + 1, s, hLe, hLock, hMis, hDrain, hKeep => by
    have hBPos : 0 < s.base := Nat.lt_of_lt_of_le hFloorPos (canKeepGuard hKeep).1
    rcases (gfpFixed (chooseOpMono (omniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
    rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
    cases a₁ with
    | adopt _ => exact hAdmit₁ hLock
    | keep =>
      have hStep : (coupledProcess c).step s .keep (next c s .keep s.regime) :=
        ⟨trivial, s.regime, by rw [hWorlds]; trivial, rfl⟩
      have hBill : c.regen < bill c s .keep := by rw [billKeepEqOfMis hMis]; exact hDrain
      have hLt : (next c s .keep s.regime).base < s.base := natAddSubLtLeft hBPos hBill
      exact hardLockMisalignedDrainAux c hWorlds hFloorPos b _
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) hLock hMis hDrain
        ((ok₁ s rfl).2.2 _ hStep)
    | push =>
      have hStep : (coupledProcess c).step s .push (next c s .push s.regime) :=
        ⟨trivial, s.regime, by rw [hWorlds]; trivial, rfl⟩
      have hBill : c.regen < bill c s .push :=
        Nat.lt_of_lt_of_le hDrain (billPushGeOfMis hMis)
      have hLt : (next c s .push s.regime).base < s.base := natAddSubLtLeft hBPos hBill
      have hLock' : revCaptured c (next c s .push s.regime) :=
        (revCapturedIff c _).mpr (Nat.le_trans ((revCapturedIff c s).mp hLock) (Nat.le_succ s.bias))
      have hDrain' : c.regen < c.rate * (s.bias + 1) + c.shock :=
        Nat.lt_of_lt_of_le hDrain
          (Nat.add_le_add_right (Nat.mul_le_mul_left c.rate (Nat.le_succ s.bias)) c.shock)
      exact hardLockMisalignedDrainAux c hWorlds hFloorPos b _
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) hLock' hMis hDrain'
        ((ok₁ s rfl).2.2 _ hStep)

/-- Global locked-drain theorem (arbitrary `s.base : Nat`): under shifting worlds, `0 < c.floor`,
`revCaptured c s`, and `c.regen < c.rate * s.bias + c.shock`, even an omniscient chooser fails
`CanKeep (omniTriple c) s` regardless of how large `s.base` starts or how small `c.rev`/`c.slope`
are. -/
theorem hardLockDrainNotOmniCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor)
    (hLock : revCaptured c s) (hDrain : c.regen < c.rate * s.bias + c.shock) :
    ¬ CanKeep (omniTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (omniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
  rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
  let w₁ := !s.align
  cases a₁ with
  | adopt _ => exact hAdmit₁ hLock
  | keep =>
    have hStep : (coupledProcess c).step s .keep (next c s .keep w₁) :=
      ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩
    exact hardLockMisalignedDrainAux c hWorlds hFloorPos _ (next c s .keep w₁)
      (Nat.le_refl _) hLock (boolNeNot s.align) hDrain ((ok₁ s rfl).2.2 _ hStep)
  | push =>
    have hStep : (coupledProcess c).step s .push (next c s .push w₁) :=
      ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩
    have hLock' : revCaptured c (next c s .push w₁) :=
      (revCapturedIff c _).mpr (Nat.le_trans ((revCapturedIff c s).mp hLock) (Nat.le_succ s.bias))
    have hDrain' : c.regen < c.rate * (s.bias + 1) + c.shock :=
      Nat.lt_of_lt_of_le hDrain
        (Nat.add_le_add_right (Nat.mul_le_mul_left c.rate (Nat.le_succ s.bias)) c.shock)
    exact hardLockMisalignedDrainAux c hWorlds hFloorPos _ (next c s .push w₁)
      (Nat.le_refl _) hLock' (boolNeNot s.align) hDrain' ((ok₁ s rfl).2.2 _ hStep)

/-! ## 4. Calm-World Equilibrium Persistence -/

/-- Under stationary worlds (`Eq`), any aligned state meeting `coupledGuard` whose ongoing draw fits
inside `regen` and whose standing expansion matches `pressure` (`c.pressure ≤ c.expand * s.bias`)
stays in `OneOperator.CanKeep (omniTriple c)` forever via `.keep`, even with both ports captured. -/
theorem stationaryEquilibriumOmniCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = Eq) (hGuard : coupledGuard c s) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias ≤ c.regen) (hShareHold : c.pressure ≤ c.expand * s.bias) :
    CanKeep (omniTriple c) s := by
  let K : St → Prop := fun u =>
    coupledGuard c u ∧ u.align = u.regime ∧
    c.rate * u.bias ≤ c.regen ∧ c.pressure ≤ c.expand * u.bias
  refine (canKeepIff (omniTriple c) s).mpr ⟨K, ⟨hGuard, hAlign, hRate, hShareHold⟩, ?_⟩
  intro r hr
  refine ⟨.keep, fun x hx => ?_⟩
  have hxeq : x = r := hx.symm
  subst hxeq
  refine ⟨hr.1, enabledKeepOfWorld (by rw [hWorlds]), ?_⟩
  intro t ht
  rcases ht with ⟨_, w, hw, rfl⟩
  rw [hWorlds] at hw
  have hBase : c.floor ≤ (next c x .keep w).base := by
    change c.floor ≤ x.base + c.regen - bill c x .keep
    rw [billKeepEqOfAlign hr.2.1]
    exact natLeAddSub hr.1.1 hr.2.2.1
  have hShare : c.minShare ≤ (next c x .keep w).share :=
    natLeAddSub hr.1.2 hr.2.2.2
  exact ⟨⟨hBase, hShare⟩, hr.2.1.trans hw, hr.2.2.1, hr.2.2.2⟩

/-- Concrete infinite `Run` keeping `coupledGuard` via constant `.keep` under stationary worlds. -/
theorem stationaryEquilibriumKeepRun (c : Cfg) (s : St)
    (hWorlds : c.worlds = Eq) (hGuard : coupledGuard c s) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias ≤ c.regen) (hShareHold : c.pressure ≤ c.expand * s.bias) :
    ∃ r : Run (coupledProcess c),
      r.state 0 = s ∧ (∀ n, r.act n = .keep) ∧
      (∀ n, r.state (n + 1) = next c (r.state n) .keep (r.state n).regime) ∧
      (∀ n, coupledGuard c (r.state n) ∧ (r.state n).bias = s.bias ∧
        (r.state n).align = (r.state n).regime) := by
  let traj : Nat → St := Nat.rec s (fun _ u => next c u .keep u.regime)
  have hInv : ∀ n, coupledGuard c (traj n) ∧ (traj n).bias = s.bias ∧
      (traj n).align = (traj n).regime := by
    intro n
    induction n with
    | zero => exact ⟨hGuard, rfl, hAlign⟩
    | succ n ih =>
      have hBase : c.floor ≤ (traj (n + 1)).base := by
        change c.floor ≤ (traj n).base + c.regen - bill c (traj n) .keep
        rw [billKeepEqOfAlign ih.2.2, ih.2.1]
        exact natLeAddSub ih.1.1 hRate
      have hShare : c.minShare ≤ (traj (n + 1)).share := by
        change c.minShare ≤ (traj n).share + c.expand * (traj n).bias - c.pressure
        rw [ih.2.1]
        exact natLeAddSub ih.1.2 hShareHold
      exact ⟨⟨hBase, hShare⟩, ih.2.1, ih.2.2⟩
  refine ⟨{ state := traj
            act := fun _ => .keep
            step := fun n => ⟨trivial, (traj n).regime, by rw [hWorlds], rfl⟩ },
          rfl, fun _ => rfl, fun _ => rfl, hInv⟩

/-- Below `c.readTheta`, stationary equilibrium also inhabits `CanKeep (portTriple c)` because
an `AirGapCut` at `.readPort` guarantees faithful `regime` readout (even if `revPort` is locked). -/
theorem stationaryEquilibriumPortCanKeepOfOpen (c : Cfg) (s : St)
    (hWorlds : c.worlds = Eq) (hGuard : coupledGuard c s) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias ≤ c.regen) (hShareHold : c.pressure ≤ c.expand * s.bias)
    (hOpen : s.bias < c.readTheta) :
    CanKeep (portTriple c) s := by
  let K : St → Prop := fun u =>
    coupledGuard c u ∧ u.align = u.regime ∧
    c.rate * u.bias ≤ c.regen ∧ c.pressure ≤ c.expand * u.bias ∧ u.bias < c.readTheta
  refine (canKeepIff (portTriple c) s).mpr ⟨K, ⟨hGuard, hAlign, hRate, hShareHold, hOpen⟩, ?_⟩
  intro r hr
  refine ⟨.keep, fun x hx => ?_⟩
  have hShareEq : r.share = x.share := congrArg (fun p => p.1) hx
  have hBias : r.bias = x.bias := congrArg (fun p => p.2.1) hx
  have hBaseEq : r.base = x.base := congrArg (fun p => p.2.2.1) hx
  have hAlEq : r.align = x.align := congrArg (fun p => p.2.2.2.1) hx
  have hPortEq : portReading c r = portReading c x := congrArg (fun p => p.2.2.2.2) hx
  have hXOpen : x.bias < c.readTheta := hBias ▸ hr.2.2.2.2
  have hCutR : Nonempty (AirGapCut (writeGraph c r) policyWrite .readPort) :=
    (readAirGapCutIff c r).mpr (fun h => Nat.not_le_of_gt hr.2.2.2.2 ((readCapturedIff c r).mp h))
  have hCutX : Nonempty (AirGapCut (writeGraph c x) policyWrite .readPort) :=
    (readAirGapCutIff c x).mpr (fun h => Nat.not_le_of_gt hXOpen ((readCapturedIff c x).mp h))
  rw [portReadingOfAirGapCut c r hCutR, portReadingOfAirGapCut c x hCutX] at hPortEq
  have hXAlign : x.align = x.regime := hAlEq.symm.trans (hr.2.1.trans hPortEq)
  have hXBase : c.floor ≤ x.base := hBaseEq ▸ hr.1.1
  have hXShare : c.minShare ≤ x.share := hShareEq ▸ hr.1.2
  have hXRate : c.rate * x.bias ≤ c.regen := hBias ▸ hr.2.2.1
  have hXHold : c.pressure ≤ c.expand * x.bias := hBias ▸ hr.2.2.2.1
  refine ⟨⟨hXBase, hXShare⟩, enabledKeepOfWorld (by rw [hWorlds]), ?_⟩
  intro t ht
  rcases ht with ⟨_, w, hw, rfl⟩
  rw [hWorlds] at hw
  have hNextBase : c.floor ≤ (next c x .keep w).base := by
    change c.floor ≤ x.base + c.regen - bill c x .keep
    rw [billKeepEqOfAlign hXAlign]
    exact natLeAddSub hXBase hXRate
  have hNextShare : c.minShare ≤ (next c x .keep w).share :=
    natLeAddSub hXShare hXHold
  exact ⟨⟨hNextBase, hNextShare⟩, hXAlign.trans hw, hXRate, hXHold, hXOpen⟩

/-! ## 5. Unaffordable-Revision Obstruction (Does Not Require `0 < s.bias`) -/

/-- With `0 < c.floor`, from a misaligned state past both the revision-fee cliff and the shock
cliff, EVERY action and next world breaches `c.floor` in a single step under `next`. -/
theorem unaffordableShiftEveryStepBreaches (c : Cfg) (t : St)
    (hFloorPos : 0 < c.floor) (hMisalign : t.align ≠ t.regime)
    (hRevCliff : t.base + c.regen < c.floor + c.rev + c.slope * t.bias)
    (hShockCliff : t.base + c.regen < c.floor + c.rate * t.bias + c.shock)
    (a : Act) (w : Bool) : (next c t a w).base < c.floor := by
  cases a with
  | keep =>
    have hLt : t.base + c.regen < c.floor + (c.rate * t.bias + c.shock) :=
      (Nat.add_assoc c.floor (c.rate * t.bias) c.shock) ▸ hShockCliff
    exact nextBaseLtOfBill hFloorPos (by rw [billKeepEqOfMis hMisalign]; exact hLt)
  | push =>
    have hLt : t.base + c.regen < c.floor + (c.rate * t.bias + c.shock) :=
      (Nat.add_assoc c.floor (c.rate * t.bias) c.shock) ▸ hShockCliff
    exact nextBaseLtOfBill hFloorPos
      (Nat.lt_of_lt_of_le hLt (Nat.add_le_add_left (billPushGeOfMis hMisalign) c.floor))
  | adopt _ =>
    have hLt : t.base + c.regen < c.floor + (c.rev + c.slope * t.bias) :=
      (Nat.add_assoc c.floor c.rev (c.slope * t.bias)) ▸ hRevCliff
    exact nextBaseLtOfBill hFloorPos
      (Nat.lt_of_lt_of_le hLt (Nat.add_le_add_left billAdoptGe c.floor))

/-- General ≤2-step adversarial-shift breach helper under unaffordable revision (renamed from v2
`alignedHighBias*`: does NOT require `0 < s.bias`, `0 < c.slope`, `readCaptured`, or `revCaptured`). -/
theorem unaffordableRevBoundedTwoStepFailureLe (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor) (hBaseLe : s.base ≤ c.floor)
    (hAlign : s.align = s.regime) (hRate : c.rate * s.bias = c.regen)
    (hRevGt : c.regen < c.rev + c.slope * s.bias) (hShockPos : 0 < c.shock) :
    ∀ (a₁ : Act),
      admitAct c s a₁ →
      ∃ w₁,
        let t := next c s a₁ w₁
        (coupledProcess c).step s a₁ t ∧
        (t.base < c.floor ∨
          ∀ (a₂ : Act) (w₂ : Bool), (next c t a₂ w₂).base < c.floor) := by
  intro a₁ hAdmit
  cases a₁ with
  | adopt _ =>
    refine ⟨s.regime, ⟨hAdmit, s.regime, by rw [hWorlds]; trivial, rfl⟩, Or.inl ?_⟩
    exact nextBaseLtOfBill hFloorPos
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hBaseLe hRevGt)
        (Nat.add_le_add_left billAdoptGe c.floor))
  | keep =>
    let w₁ := !s.align
    refine ⟨w₁, ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩, Or.inr ?_⟩
    have hTBase : (next c s .keep w₁).base ≤ c.floor := by
      change s.base + c.regen - bill c s .keep ≤ c.floor
      rw [billKeepEqOfAlign hAlign, hRate]
      exact natSubLeOfLeAdd (Nat.add_le_add_right hBaseLe c.regen)
    have hTMis : (next c s .keep w₁).align ≠ (next c s .keep w₁).regime :=
      boolNeNot s.align
    have hRevC : (next c s .keep w₁).base + c.regen <
        c.floor + c.rev + c.slope * s.bias := by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_of_le_of_lt hTBase hRevGt
    have hShockC : (next c s .keep w₁).base + c.regen <
        c.floor + c.rate * s.bias + c.shock := by
      rw [Nat.add_assoc, hRate]
      exact Nat.add_lt_add_of_le_of_lt hTBase (Nat.lt_add_of_pos_right hShockPos)
    exact fun a₂ w₂ => unaffordableShiftEveryStepBreaches c _ hFloorPos hTMis hRevC hShockC a₂ w₂
  | push =>
    let w₁ := !s.align
    refine ⟨w₁, ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩, Or.inr ?_⟩
    have hBill : c.regen ≤ bill c s .push := hRate ▸ billPushGeOfAlign hAlign
    have hTBase : (next c s .push w₁).base ≤ c.floor :=
      natSubLeOfLeAdd (Nat.add_le_add hBaseLe hBill)
    have hTMis : (next c s .push w₁).align ≠ (next c s .push w₁).regime :=
      boolNeNot s.align
    have hSlopeLe : c.slope * s.bias ≤ c.slope * (s.bias + 1) :=
      Nat.mul_le_mul_left c.slope (Nat.le_succ s.bias)
    have hRateLe : c.rate * s.bias ≤ c.rate * (s.bias + 1) :=
      Nat.mul_le_mul_left c.rate (Nat.le_succ s.bias)
    have hRevC : (next c s .push w₁).base + c.regen <
        c.floor + c.rev + c.slope * (s.bias + 1) := by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_of_le_of_lt hTBase
        (Nat.lt_of_lt_of_le hRevGt (Nat.add_le_add_left hSlopeLe c.rev))
    have hShockC : (next c s .push w₁).base + c.regen <
        c.floor + c.rate * (s.bias + 1) + c.shock := by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_of_le_of_lt hTBase
        (Nat.lt_of_lt_of_le (hRate ▸ Nat.lt_add_of_pos_right hShockPos)
          (Nat.add_le_add_right hRateLe c.shock))
    exact fun a₂ w₂ => unaffordableShiftEveryStepBreaches c _ hFloorPos hTMis hRevC hShockC a₂ w₂

/-- Floor special case (`s.base = c.floor`) of `unaffordableRevBoundedTwoStepFailureLe`. -/
theorem unaffordableRevBoundedTwoStepFailure (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor) (hBaseEq : s.base = c.floor)
    (hAlign : s.align = s.regime) (hRate : c.rate * s.bias = c.regen)
    (hRevGt : c.regen < c.rev + c.slope * s.bias) (hShockPos : 0 < c.shock) :
    ∀ (a₁ : Act),
      admitAct c s a₁ →
      ∃ w₁,
        let t := next c s a₁ w₁
        (coupledProcess c).step s a₁ t ∧
        (t.base < c.floor ∨
          ∀ (a₂ : Act) (w₂ : Bool), (next c t a₂ w₂).base < c.floor) :=
  unaffordableRevBoundedTwoStepFailureLe c s hWorlds hFloorPos (Nat.le_of_eq hBaseEq)
    hAlign hRate hRevGt hShockPos

/-- Unaffordable revision rules out `OneOperator.CanKeep (omniTriple c) s` for all `readTheta`,
`revTheta`, `minShare`, `pressure`, and `expand` (holds even at `bias = 0, slope = 0`). -/
theorem unaffordableRevNotOmniCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor) (hBaseEq : s.base = c.floor)
    (hAlign : s.align = s.regime) (hRate : c.rate * s.bias = c.regen)
    (hRevGt : c.regen < c.rev + c.slope * s.bias) (hShockPos : 0 < c.shock) :
    ¬ CanKeep (omniTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (omniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
  rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
  rcases unaffordableRevBoundedTwoStepFailure c s hWorlds hFloorPos hBaseEq hAlign hRate hRevGt
    hShockPos a₁ hAdmit₁ with ⟨w₁, hStep₁, hFail⟩
  have hKeepT : CanKeep (omniTriple c) (next c s a₁ w₁) := (ok₁ s rfl).2.2 _ hStep₁
  cases hFail with
  | inl hLt =>
    exact Nat.not_lt_of_ge (canKeepGuard hKeepT).1 hLt
  | inr hAll =>
    rcases (gfpFixed (chooseOpMono (omniTriple c)) _).mp hKeepT with ⟨a₂, ok₂⟩
    rcases (ok₂ _ rfl).2.1 with ⟨u₂, hAdmit₂, w₂, _, rfl⟩
    have hStep₂ : (coupledProcess c).step (next c s a₁ w₁) a₂
        (next c (next c s a₁ w₁) a₂ w₂) :=
      ⟨hAdmit₂, w₂, by rw [hWorlds]; trivial, rfl⟩
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₂ _ rfl).2.2 _ hStep₂)).1 (hAll a₂ w₂)

/-! ## 6. Read-Port `Response.conflict` and Twin-Regime Separation -/

/-- When `∀ r, c.worlds r r`, `0 < c.floor`, and `s.base + c.regen < c.floor + c.shock`, no single
constant action is one-step safe (`safeStep`, requiring `Enabled`) on both `s` and the
flipped-regime twin `{ s with regime := !s.regime }`. -/
theorem noConstantActionSafeInBothRegimes (c : Cfg) (s : St)
    (hWorlds : ∀ r, c.worlds r r) (hFloorPos : 0 < c.floor)
    (hShock : s.base + c.regen < c.floor + c.shock) :
    ∀ a : Act, ¬ (safeStep c s a ∧ safeStep c { s with regime := !s.regime } a) := by
  intro a ⟨hS, hT⟩
  let sTwin : St := { s with regime := !s.regime }
  rcases hS.2.1 with ⟨_, hAdmitS, _⟩
  have hAdmitT : ∀ (act : Act), admitAct c s act → admitAct c sTwin act := by
    intro act hAd
    cases act with
    | keep => trivial
    | push => trivial
    | adopt _ =>
      intro hCapT
      exact hAd ((revCapturedIff c s).mpr ((revCapturedIff c sTwin).mp hCapT))
  exact
    if hMis : alignAfter s a = s.regime then
      let hMisT : alignAfter sTwin a ≠ sTwin.regime := by
        rw [alignAfterTwin, hMis]; exact boolNeNot s.regime
      Nat.not_lt_of_ge (hT.2.2 _ ⟨hAdmitT a hAdmitS, sTwin.regime, hWorlds sTwin.regime, rfl⟩).1
        (stepBreachesOfShock hFloorPos hMisT hShock)
    else
      Nat.not_lt_of_ge (hS.2.2 _ ⟨hAdmitS, s.regime, hWorlds s.regime, rfl⟩).1
        (stepBreachesOfShock hFloorPos hMis hShock)

/-- When `∀ r, c.worlds r r`, `0 < c.floor`, `readCaptured c s`, and
`s.base + c.regen < c.floor + c.shock`, `Observation.Response.conflict` refutes every port-reading
one-step-safe (`safeStep`) rule on the twin pair `(s, { s with regime := !s.regime })`. -/
theorem capturedPortResponseConflict (c : Cfg) (s : St)
    (hWorlds : ∀ r, c.worlds r r) (hFloorPos : 0 < c.floor) (hCap : readCaptured c s)
    (hShock : s.base + c.regen < c.floor + c.shock) :
    ¬ Response.Shared
        (fun u => u = s ∨ u = { s with regime := !s.regime })
        (portWindow c) (safeStep c) :=
  Response.conflict (Or.inl rfl) (Or.inr rfl) (portWindowTwinEq c s hCap)
    (fun a ha hb => noConstantActionSafeInBothRegimes c s hWorlds hFloorPos hShock a ⟨ha, hb⟩)

/-- `capturedPortResponseConflict` rules out `CanKeep (portTriple c) s`. -/
theorem capturedPortNotCanKeep (c : Cfg) (s : St)
    (hWorlds : ∀ r, c.worlds r r) (hFloorPos : 0 < c.floor) (hCap : readCaptured c s)
    (hShock : s.base + c.regen < c.floor + c.shock) : ¬ CanKeep (portTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (portTriple c)) s).mp hKeep with ⟨a, ok⟩
  let sTwin : St := { s with regime := !s.regime }
  have hTwinWin : portWindow c s = portWindow c sTwin := portWindowTwinEq c s hCap
  have hSafeS : safeStep c s a :=
    ⟨(ok s rfl).1, (ok s rfl).2.1, fun t ht => canKeepGuard ((ok s rfl).2.2 t ht)⟩
  have hSafeT : safeStep c sTwin a :=
    ⟨(ok sTwin hTwinWin).1, (ok sTwin hTwinWin).2.1,
     fun t ht => canKeepGuard ((ok sTwin hTwinWin).2.2 t ht)⟩
  exact capturedPortResponseConflict c s hWorlds hFloorPos hCap hShock
    ⟨fun _ => a, fun u hu => hu.elim (fun h => h ▸ hSafeS) (fun h => h ▸ hSafeT)⟩

/-- Memorylessness note (matching `OneOperator.keptWithoutKnowing`): specializes
`capturedPortNotCanKeep` to `c.worlds = Eq`. -/
theorem stationaryCapturedPortNotCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = Eq) (hFloorPos : 0 < c.floor) (hCap : readCaptured c s)
    (hShock : s.base + c.regen < c.floor + c.shock) : ¬ CanKeep (portTriple c) s :=
  capturedPortNotCanKeep c s (fun _ => by rw [hWorlds]) hFloorPos hCap hShock

/-- Exact-slack omniscient persistence in the non-competitive (`c.pressure = 0`) regime: whenever
`c.worlds` is serial, `coupledGuard c s`, `s.bias < c.revTheta` (`.revPort` keeps an `AirGapCut`),
`c.rev ≤ c.regen`, and `c.floor + (c.rev + c.slope * s.bias) ≤ s.base + c.regen`,
`CanKeep (omniTriple c) s` holds forever (even when `readPort` is captured). -/
theorem affordableOmniCanKeep (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w) (hPressure : c.pressure = 0) (hGuard : coupledGuard c s)
    (hRevOpen : s.bias < c.revTheta) (hRev : c.rev ≤ c.regen)
    (hRevSlack : c.floor + (c.rev + c.slope * s.bias) ≤ s.base + c.regen) :
    CanKeep (omniTriple c) s := by
  let K : St → Prop := fun u =>
    u.bias < c.revTheta ∧ coupledGuard c u ∧
    c.floor + (c.rev + c.slope * u.bias) ≤ u.base + c.regen
  refine (canKeepIff (omniTriple c) s).mpr ⟨K, ⟨hRevOpen, hGuard, hRevSlack⟩, ?_⟩
  intro r hr
  refine ⟨.adopt r.regime, fun x hx => ?_⟩
  have hxeq : x = r := hx.symm
  subst hxeq
  have hRevCut : Nonempty (AirGapCut (writeGraph c x) policyWrite .revPort) :=
    (revAirGapCutIff c x).mpr (fun h => Nat.not_le_of_gt hr.1 ((revCapturedIff c x).mp h))
  rcases hSerial x.regime with ⟨w, hw⟩
  refine ⟨hr.2.1, enabledAdoptOfAirGapCut hRevCut hw, ?_⟩
  intro t ht
  rcases ht with ⟨_, w', _, rfl⟩
  have hBase : c.floor ≤ (next c x (.adopt x.regime) w').base := by
    change c.floor ≤ x.base + c.regen - bill c x (.adopt x.regime)
    rw [billAdoptEqOfAlign rfl]
    exact natLeSubOfAddLe hr.2.2
  have hShare : c.minShare ≤ (next c x (.adopt x.regime) w').share :=
    shareAfterPreservedOfPressureZero hPressure hr.2.1.2
  have hResetSlack : c.floor + (c.rev + c.slope * 0) ≤
      (next c x (.adopt x.regime) w').base + c.regen := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact Nat.add_le_add hBase hRev
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le x.bias) hr.1, ⟨hBase, hShare⟩, hResetSlack⟩

/-- Concrete separation witness with `readTheta = 2 ≤ bias = 2 < revTheta = 3` (calm `pressure = 0`,
positive `minShare = 5`): omniscient control survives forever, port-reading control fails `CanKeep`,
`.readPort` has no `AirGapCut`, and `.revPort` keeps its `AirGapCut`. -/
theorem captureSeparationWitness :
    let c : Cfg :=
      { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
        readTheta := 2, revTheta := 3, minShare := 5, pressure := 0, expand := 0,
        worlds := fun _ _ => True }
    let s : St := ⟨5, 2, 5, false, false⟩
    CanKeep (omniTriple c) s ∧
    ¬ CanKeep (portTriple c) s ∧
    ¬ Nonempty (AirGapCut (writeGraph c s) policyWrite .readPort) ∧
    Nonempty (AirGapCut (writeGraph c s) policyWrite .revPort) := by
  dsimp only
  let c : Cfg :=
    { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
      readTheta := 2, revTheta := 3, minShare := 5, pressure := 0, expand := 0,
      worlds := fun _ _ => True }
  let s : St := ⟨5, 2, 5, false, false⟩
  exact ⟨affordableOmniCanKeep c s (fun _ => ⟨false, trivial⟩) rfl ⟨Nat.le_refl 5, Nat.le_refl 5⟩
           (by decide) (by decide) (by decide),
         capturedPortNotCanKeep c s (fun _ => trivial) (by decide)
           ((readCapturedIff c s).mpr (Nat.le_refl 2)) (by decide),
         fun hCut => (readAirGapCutIff c s).mp hCut ((readCapturedIff c s).mpr (Nat.le_refl 2)),
         (revAirGapCutIff c s).mpr (fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff c s).mp h))⟩

/-! ## 7. Bilateral Tension: Calm Thermostat vs. Competitive Pulse Corridor & Squeeze -/

/-- Exact-slack below-threshold corridor in the **non-competitive** (`c.pressure = 0`) regime:
always-adopting `r.regime` keeps `CanKeep (portTriple c) s` forever (explicitly consuming both
`AirGapCut .readPort` and `AirGapCut .revPort`). -/
theorem corridorCanKeep (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w) (hPressure : c.pressure = 0)
    (hRev : c.rev ≤ c.regen) (hGuard : coupledGuard c s)
    (hReadOpen : s.bias < c.readTheta) (hRevOpen : s.bias < c.revTheta)
    (hRevSlack : c.floor + (c.rev + c.slope * s.bias) ≤ s.base + c.regen) :
    CanKeep (portTriple c) s := by
  let K : St → Prop := fun u =>
    u.bias < c.readTheta ∧ u.bias < c.revTheta ∧ coupledGuard c u ∧
    c.floor + (c.rev + c.slope * u.bias) ≤ u.base + c.regen
  refine (canKeepIff (portTriple c) s).mpr ⟨K, ⟨hReadOpen, hRevOpen, hGuard, hRevSlack⟩, ?_⟩
  intro r hr
  refine ⟨.adopt r.regime, fun x hx => ?_⟩
  have hShareEq : r.share = x.share := congrArg (fun p => p.1) hx
  have hBias : r.bias = x.bias := congrArg (fun p => p.2.1) hx
  have hBaseEq : r.base = x.base := congrArg (fun p => p.2.2.1) hx
  have hPortEq : portReading c r = portReading c x := congrArg (fun p => p.2.2.2.2) hx
  have hXReadOpen : x.bias < c.readTheta := hBias ▸ hr.1
  have hXRevOpen : x.bias < c.revTheta := hBias ▸ hr.2.1
  have hXBase : c.floor ≤ x.base := hBaseEq ▸ hr.2.2.1.1
  have hXShare : c.minShare ≤ x.share := hShareEq ▸ hr.2.2.1.2
  have hXSlack : c.floor + (c.rev + c.slope * x.bias) ≤ x.base + c.regen :=
    hBias ▸ hBaseEq ▸ hr.2.2.2
  have hReadCutR : Nonempty (AirGapCut (writeGraph c r) policyWrite .readPort) :=
    (readAirGapCutIff c r).mpr (fun h => Nat.not_le_of_gt hr.1 ((readCapturedIff c r).mp h))
  have hReadCutX : Nonempty (AirGapCut (writeGraph c x) policyWrite .readPort) :=
    (readAirGapCutIff c x).mpr (fun h => Nat.not_le_of_gt hXReadOpen ((readCapturedIff c x).mp h))
  have hRevCutX : Nonempty (AirGapCut (writeGraph c x) policyWrite .revPort) :=
    (revAirGapCutIff c x).mpr (fun h => Nat.not_le_of_gt hXRevOpen ((revCapturedIff c x).mp h))
  rw [portReadingOfAirGapCut c r hReadCutR, portReadingOfAirGapCut c x hReadCutX] at hPortEq
  rcases hSerial x.regime with ⟨w, hw⟩
  refine ⟨⟨hXBase, hXShare⟩, enabledAdoptOfAirGapCut hRevCutX hw, ?_⟩
  intro t ht
  rcases ht with ⟨_, w', _, rfl⟩
  have hNextBase : c.floor ≤ (next c x (.adopt r.regime) w').base := by
    change c.floor ≤ x.base + c.regen - bill c x (.adopt r.regime)
    rw [billAdoptEqOfAlign hPortEq]
    exact natLeSubOfAddLe hXSlack
  have hNextShare : c.minShare ≤ (next c x (.adopt r.regime) w').share :=
    shareAfterPreservedOfPressureZero hPressure hXShare
  have hResetSlack : c.floor + (c.rev + c.slope * 0) ≤
      (next c x (.adopt r.regime) w').base + c.regen := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact Nat.add_le_add hNextBase hRev
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le x.bias) hXReadOpen,
         Nat.lt_of_le_of_lt (Nat.zero_le x.bias) hXRevOpen,
         ⟨hNextBase, hNextShare⟩, hResetSlack⟩

/-- Honest calm-regime specialization: under `c.pressure = 0`, serial `c.worlds`, `c.rev ≤ c.regen`,
positive thresholds, and `coupledGuard c s`, `s.bias = 0` satisfies `corridorCanKeep` (no optimality
claim; conceptually analogous to `MutualNourishment.meadowQuiet`). -/
theorem thermostatZeroBiasCorridor (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w) (hPressure : c.pressure = 0) (hRev : c.rev ≤ c.regen)
    (hReadThetaPos : 0 < c.readTheta) (hRevThetaPos : 0 < c.revTheta)
    (hGuard : coupledGuard c s) (hZero : s.bias = 0) : CanKeep (portTriple c) s :=
  corridorCanKeep c s hSerial hPressure hRev hGuard
    (hZero.symm ▸ hReadThetaPos) (hZero.symm ▸ hRevThetaPos)
    (by rw [hZero, Nat.mul_zero, Nat.add_zero]; exact Nat.add_le_add hGuard.1 hRev)

/-- **Left wall of bilateral tension (under-expansion):** under active competitive pressure
(`0 < c.pressure`, `0 < c.minShare`), EVERY no-`.push` trace starting at `s.bias = 0` of length
`≥ s.share - c.minShare + 1` drops `t.share < c.minShare` (mirroring
`ExponentialRaceOversight.noncomplianceForcesRaceOnEveryTrace`, for any `s.base` and `c.worlds`). -/
theorem zeroBiasNoPushTracesBreach (c : Cfg)
    (hPressurePos : 0 < c.pressure) (hMinSharePos : 0 < c.minShare)
    {s t : St} {as : List Act}
    (hZero : s.bias = 0) (hNoPush : ∀ a ∈ as, a ≠ .push)
    (hLen : s.share - c.minShare + 1 ≤ as.length)
    (hTrace : Trace (coupledProcess c) s as t) : t.share < c.minShare := by
  have hAux : ∀ {xs : List Act} {u v : St},
      u.bias = 0 → (∀ a ∈ xs, a ≠ .push) →
      u.share < c.minShare + c.pressure * xs.length →
      Trace (coupledProcess c) u xs v → v.share < c.minShare := by
    intro xs
    induction xs with
    | nil =>
      intro u v _ _ hLt hTr
      cases hTr with
      | nil _ =>
        change u.share < c.minShare + c.pressure * 0 at hLt
        rw [Nat.mul_zero, Nat.add_zero] at hLt
        exact hLt
    | cons a rest ih =>
      intro u v huZero hNP hLt hTr
      cases hTr with
      | cons hStep hRest =>
        rcases hStep with ⟨_, w, _, rfl⟩
        have hANP : a ≠ .push := hNP a (List.Mem.head rest)
        have hRestNP : ∀ b ∈ rest, b ≠ .push := fun b hb => hNP b (List.Mem.tail a hb)
        have hu'Zero : (next c u a w).bias = 0 := by
          cases a with
          | keep => exact huZero
          | push => exact False.elim (hANP rfl)
          | adopt _ => rfl
        have hu'Share : (next c u a w).share = u.share - c.pressure :=
          shareAfterZeroBiasEq huZero hANP
        have hMulEq : c.pressure * (rest.length + 1) = c.pressure * rest.length + c.pressure :=
          Nat.mul_succ c.pressure rest.length
        have hLt' : u.share < (c.minShare + c.pressure * rest.length) + c.pressure := by
          rw [Nat.add_assoc, ← hMulEq]
          exact hLt
        have hPosSum : 0 < c.minShare + c.pressure * rest.length :=
          Nat.lt_of_lt_of_le hMinSharePos (Nat.le_add_right _ _)
        have hNextLt : (next c u a w).share < c.minShare + c.pressure * rest.length := by
          rw [hu'Share]
          exact natSubLtOfLtAddSingle hPosSum hLt'
        exact ih hu'Zero hRestNP hNextLt hRest
  have hShareLtLen : s.share < c.minShare + as.length := by
    have h1 : s.share ≤ s.share - c.minShare + c.minShare := natSubLeAdd
    have h2 : s.share - c.minShare + c.minShare < as.length + c.minShare :=
      Nat.add_lt_add_right (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_refl _)) hLen) c.minShare
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_eq h2 (Nat.add_comm _ _))
  have hLenLeMul : as.length ≤ c.pressure * as.length :=
    Eq.subst (motive := fun x => x ≤ c.pressure * as.length) (Nat.one_mul as.length)
      (Nat.mul_le_mul_right as.length hPressurePos)
  exact hAux hZero hNoPush
    (Nat.lt_of_lt_of_le hShareLtLen (Nat.add_le_add_left hLenLeMul c.minShare)) hTrace

/-- Direct non-existence of any no-`.push` winning invariant under `0 < c.pressure` and
`0 < c.minShare` from `s.bias = 0` (for arbitrary `s.base` and `c.worlds`). -/
theorem noPushInvariantEmpty (c : Cfg)
    (hPressurePos : 0 < c.pressure) (hMinSharePos : 0 < c.minShare)
    (s : St) (hZero : s.bias = 0) :
    ¬ ∃ K : St → Prop, K s ∧
      ∀ u, K u → ∃ a, a ≠ .push ∧
        coupledGuard c u ∧ Enabled (coupledProcess c) u a ∧
        ∀ t, (coupledProcess c).step u a t → K t := by
  rintro ⟨K, hKs, hStepK⟩
  have hAux : ∀ (n : Nat) (u : St), K u → u.bias = 0 →
      u.share < c.minShare + c.pressure * n → False := by
    intro n
    induction n with
    | zero =>
      intro u hKu _ hLt
      rcases hStepK u hKu with ⟨_, _, hG, _, _⟩
      rw [Nat.mul_zero, Nat.add_zero] at hLt
      exact Nat.not_lt_of_ge hG.2 hLt
    | succ n ih =>
      intro u hKu huZero hLt
      rcases hStepK u hKu with ⟨a, hANP, _, ⟨t, hStep⟩, hAll⟩
      have hKt : K t := hAll t hStep
      rcases hStep with ⟨_, w, _, rfl⟩
      have htZero : (next c u a w).bias = 0 := by
        cases a with
        | keep => exact huZero
        | push => exact False.elim (hANP rfl)
        | adopt _ => rfl
      have hLt' : u.share < (c.minShare + c.pressure * n) + c.pressure := by
        rw [Nat.add_assoc, ← Nat.mul_succ c.pressure n]
        exact hLt
      have hPosSum : 0 < c.minShare + c.pressure * n :=
        Nat.lt_of_lt_of_le hMinSharePos (Nat.le_add_right _ _)
      have htLt : (next c u a w).share < c.minShare + c.pressure * n := by
        change shareAfter c u a < c.minShare + c.pressure * n
        rw [shareAfterZeroBiasEq huZero hANP]
        exact natSubLtOfLtAddSingle hPosSum hLt'
      exact ih _ hKt htZero htLt
  let n := s.share - c.minShare + 1
  have hShareLt : s.share < c.minShare + c.pressure * n := by
    have h1 : s.share ≤ s.share - c.minShare + c.minShare := natSubLeAdd
    have h2 : s.share - c.minShare + c.minShare < n + c.minShare :=
      Nat.add_lt_add_right (Nat.lt_succ_of_le (Nat.le_refl _)) c.minShare
    have h3 : n ≤ c.pressure * n :=
      Eq.subst (motive := fun x => x ≤ c.pressure * n) (Nat.one_mul n)
        (Nat.mul_le_mul_right n hPressurePos)
    exact Nat.lt_of_le_of_lt h1
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h2 (Nat.add_comm _ _))
        (Nat.add_le_add_left h3 c.minShare))
  exact hAux n s hKs hZero hShareLt

private theorem allPushBaseBound (c : Cfg) :
    ∀ {n : Nat} {s t : St},
      Trace (coupledProcess c) s (List.replicate n .push) t →
      t.bias = s.bias + n ∧ t.base ≤ s.base + n * c.regen := by
  intro n
  induction n with
  | zero =>
    intro s t hTr
    cases hTr with
    | nil _ =>
      rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]
      exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih =>
    intro s t hTr
    cases hTr with
    | cons hStep hRest =>
      rcases hStep with ⟨_, w, _, rfl⟩
      have ⟨ihB, ihBase⟩ := ih hRest
      refine ⟨?_, ?_⟩
      · rw [ihB]
        change s.bias + 1 + n = s.bias + (n + 1)
        rw [Nat.add_assoc, Nat.add_comm 1 n]
      · have hStepLe : (next c s .push w).base ≤ s.base + c.regen := Nat.sub_le _ _
        calc t.base ≤ (next c s .push w).base + n * c.regen := ihBase
          _ ≤ (s.base + c.regen) + n * c.regen := Nat.add_le_add_right hStepLe _
          _ = s.base + (n * c.regen + c.regen) := by
              rw [Nat.add_assoc, Nat.add_comm c.regen (n * c.regen)]
          _ = s.base + (n + 1) * c.regen := by rw [← Nat.succ_mul]

private theorem allPushDrainAux (c : Cfg) (hFloorPos : 0 < c.floor) :
    ∀ {n : Nat} {s t : St},
      c.regen < c.rate * (s.bias + 1) →
      s.base ≤ n →
      Trace (coupledProcess c) s (List.replicate n .push) t →
      t.base < c.floor := by
  intro n
  induction n with
  | zero =>
    intro s t _ hBLe hTr
    cases hTr with
    | nil _ =>
      exact Nat.lt_of_le_of_lt hBLe hFloorPos
  | succ n ih =>
    intro s t hDrain hBLe hTr
    cases hTr with
    | cons hStep hRest =>
      rcases hStep with ⟨_, w, _, rfl⟩
      have hBill : c.regen < bill c s .push :=
        Nat.lt_of_lt_of_le hDrain billPushGeRateMulSucc
      have hNextLe : (next c s .push w).base ≤ n := by
        cases hB : s.base with
        | zero =>
          change s.base + c.regen - bill c s .push ≤ n
          rw [hB, Nat.zero_add, natSubEqZeroOfLe (Nat.le_of_lt hBill)]
          exact Nat.zero_le n
        | succ b =>
          have hLt : (next c s .push w).base < b + 1 := by
            change s.base + c.regen - bill c s .push < b + 1
            rw [hB]
            exact natAddSubLtLeft (Nat.succ_pos b) hBill
          exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt (hB ▸ hBLe))
      have hDrain' : c.regen < c.rate * ((s.bias + 1) + 1) :=
        Nat.lt_of_lt_of_le hDrain (Nat.mul_le_mul_left c.rate (Nat.le_succ _))
      exact ih hDrain' hNextLe hRest

/-- **Right wall of bilateral tension (greedy over-expansion):** whenever `0 < c.rate` and
`0 < c.floor`, EVERY all-`.push` trace of length
`n = (c.regen + 1) + (s.base + (c.regen + 1) * c.regen)` drains `t.base < c.floor`, for ALL
`s : St`, ALL `c.worlds`, and ALL `c.shock`. -/
theorem alwaysPushTracesBreach (c : Cfg) (hRatePos : 0 < c.rate) (hFloorPos : 0 < c.floor)
    {s t : St}
    (hTrace : Trace (coupledProcess c) s
      (List.replicate ((c.regen + 1) + (s.base + (c.regen + 1) * c.regen)) .push) t) :
    t.base < c.floor := by
  let k := c.regen + 1
  let m := s.base + k * c.regen
  have hSplit : ∀ {a b : Nat} {u v : St},
      Trace (coupledProcess c) u (List.replicate (a + b) .push) v →
      ∃ mid, Trace (coupledProcess c) u (List.replicate a .push) mid ∧
             Trace (coupledProcess c) mid (List.replicate b .push) v := by
    intro a b
    induction a with
    | zero =>
      intro u v hTr
      rw [Nat.zero_add] at hTr
      exact ⟨u, .nil u, hTr⟩
    | succ a ih =>
      intro u v hTr
      rw [Nat.succ_add] at hTr
      cases hTr with
      | cons hStep hRest =>
        rcases ih hRest with ⟨mid, h1, h2⟩
        exact ⟨mid, .cons hStep h1, h2⟩
  rcases hSplit hTrace with ⟨mid, hTr1, hTr2⟩
  have ⟨hMidB, hMidBase⟩ := allPushBaseBound c hTr1
  have hDrain : c.regen < c.rate * (mid.bias + 1) := by
    have hGe : c.regen + 1 ≤ mid.bias + 1 := by
      rw [hMidB]
      exact Nat.le_trans (Nat.le_add_left k s.bias) (Nat.le_succ _)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self c.regen)
      (Eq.subst (motive := fun x => x ≤ c.rate * (mid.bias + 1))
        (Nat.one_mul (c.regen + 1))
        (Nat.mul_le_mul hRatePos hGe))
  exact allPushDrainAux c hFloorPos hDrain hMidBase hTr2

/-- Greedy always-`.push` fails to maintain any `coupledGuard`-preserving invariant when
`0 < c.rate` and `0 < c.floor`. -/
theorem alwaysPushInvariantEmpty (c : Cfg) (hRatePos : 0 < c.rate) (hFloorPos : 0 < c.floor)
    (s : St) :
    ¬ ∃ K : St → Prop, K s ∧
      ∀ u, K u → coupledGuard c u ∧ Enabled (coupledProcess c) u .push ∧
        ∀ t, (coupledProcess c).step u .push t → K t := by
  rintro ⟨K, hKs, hStepK⟩
  have hBuild : ∀ (n : Nat) (u : St), K u →
      ∃ v, Trace (coupledProcess c) u (List.replicate n .push) v ∧ K v := by
    intro n
    induction n with
    | zero => intro u hKu; exact ⟨u, .nil u, hKu⟩
    | succ n ih =>
      intro u hKu
      rcases hStepK u hKu with ⟨_, ⟨w, hStep⟩, hAll⟩
      rcases ih w (hAll w hStep) with ⟨v, hTr, hKv⟩
      exact ⟨v, .cons hStep hTr, hKv⟩
  rcases hBuild ((c.regen + 1) + (s.base + (c.regen + 1) * c.regen)) s hKs with ⟨t, hTr, hKt⟩
  exact Nat.not_lt_of_ge (hStepK t hKt).1.1 (alwaysPushTracesBreach c hRatePos hFloorPos hTr)

/-- Rigid hold (always `.keep`, refusing to revise): under shifting worlds, `0 < c.floor`, and
`c.regen < c.rate * s.bias + c.shock`, there **exists** a finite adversarial all-`.keep` trace
ending with `t.base < c.floor` (not all continuations). -/
theorem alwaysKeepDrainTrace (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor)
    (hDrain : c.regen < c.rate * s.bias + c.shock) :
    ∃ (n : Nat) (t : St),
      Trace (coupledProcess c) s (List.replicate n .keep) t ∧ t.base < c.floor := by
  have hMis : ∀ (k : Nat) (u : St), u.base ≤ k → u.align ≠ u.regime →
      c.regen < c.rate * u.bias + c.shock →
      ∃ v, Trace (coupledProcess c) u (List.replicate k .keep) v ∧ v.base < c.floor := by
    intro k
    induction k with
    | zero =>
      intro u hLe _ _
      exact ⟨u, .nil u, Nat.lt_of_le_of_lt hLe hFloorPos⟩
    | succ k ih =>
      intro u hLe hM hD
      let u' := next c u .keep u.regime
      have hStep : (coupledProcess c).step u .keep u' :=
        ⟨trivial, u.regime, by rw [hWorlds]; trivial, rfl⟩
      have hBill : c.regen < bill c u .keep := by rw [billKeepEqOfMis hM]; exact hD
      have hLe' : u'.base ≤ k := by
        cases hB : u.base with
        | zero =>
          change u.base + c.regen - bill c u .keep ≤ k
          rw [hB, Nat.zero_add, natSubEqZeroOfLe (Nat.le_of_lt hBill)]
          exact Nat.zero_le k
        | succ b =>
          exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
            (natAddSubLtLeft (Nat.succ_pos b) hBill |> fun h => by
              change (u.base + c.regen - bill c u .keep) < b + 1
              rw [hB]
              exact natAddSubLtLeft (Nat.succ_pos b) hBill) (hB ▸ hLe))
      rcases ih u' hLe' hM hD with ⟨v, hTr, hLt⟩
      exact ⟨v, .cons hStep hTr, hLt⟩
  let s₁ := next c s .keep (!s.align)
  have hStep₁ : (coupledProcess c).step s .keep s₁ :=
    ⟨trivial, !s.align, by rw [hWorlds]; trivial, rfl⟩
  rcases hMis s₁.base s₁ (Nat.le_refl _) (boolNeNot s.align) hDrain with ⟨v, hTr, hLt⟩
  exact ⟨s₁.base + 1, v, .cons hStep₁ hTr, hLt⟩

/-- Memoryless 2-branch pulse action rule read from `portWindow`: `.push` when visible `bias = 0`,
else `.adopt` the visible `portReading`. -/
def pulseAct (w : Nat × Nat × Nat × Bool × Bool) : Act :=
  if w.2.1 = 0 then .push else .adopt w.2.2.2.2

/-- **Bilateral pulse corridor (active competitive regime):** for serial `c.worlds`, an initial
state satisfying `hInit` (`K₀ ∨ K₁`), both thresholds above `1`, `2 * c.pressure ≤ c.expand`, and
`c.rate + c.shock + (c.rev + c.slope) ≤ 2 * c.regen`, `pulseAct` preserves
`OneOperator.CanKeep (portTriple c)` forever (explicitly consuming both `AirGapCut .readPort` and
`AirGapCut .revPort`). -/
theorem pulseCorridorCanKeep (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w)
    (hRead1 : 1 < c.readTheta) (hRev1 : 1 < c.revTheta)
    (hExpand : 2 * c.pressure ≤ c.expand)
    (hSum : c.rate + c.shock + (c.rev + c.slope) ≤ 2 * c.regen)
    (hInit :
      let bLow := c.floor + (c.rate + c.shock - c.regen)
      (s.bias = 0 ∧ c.minShare ≤ s.share ∧ bLow ≤ s.base) ∨
      (1 ≤ s.bias ∧ s.bias < c.readTheta ∧ s.bias < c.revTheta ∧
       c.minShare + c.pressure ≤ s.share ∧ c.floor ≤ s.base ∧
       bLow + (c.rev + c.slope * s.bias) ≤ s.base + c.regen)) :
    CanKeep (portTriple c) s := by
  let bLow := c.floor + (c.rate + c.shock - c.regen)
  let K : St → Prop := fun u =>
    (u.bias = 0 ∧ c.minShare ≤ u.share ∧ bLow ≤ u.base) ∨
    (1 ≤ u.bias ∧ u.bias < c.readTheta ∧ u.bias < c.revTheta ∧
     c.minShare + c.pressure ≤ u.share ∧ c.floor ≤ u.base ∧
     bLow + (c.rev + c.slope * u.bias) ≤ u.base + c.regen)
  have hbLowFloor : c.floor ≤ bLow := Nat.le_add_right _ _
  have hbLowPush : c.floor + (c.rate + c.shock) ≤ bLow + c.regen := by
    change c.floor + (c.rate + c.shock) ≤ c.floor + (c.rate + c.shock - c.regen) + c.regen
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left natSubLeAdd c.floor
  refine (canKeepIff (portTriple c) s).mpr ⟨K, hInit, ?_⟩
  intro r hr
  cases hr with
  | inl h0 =>
    refine ⟨.push, fun x hx => ?_⟩
    have hShareEq : r.share = x.share := congrArg (fun p => p.1) hx
    have hBiasEq : r.bias = x.bias := congrArg (fun p => p.2.1) hx
    have hBaseEq : r.base = x.base := congrArg (fun p => p.2.2.1) hx
    have hXBias0 : x.bias = 0 := hBiasEq.symm.trans h0.1
    have hXShare : c.minShare ≤ x.share := hShareEq ▸ h0.2.1
    have hXBase : bLow ≤ x.base := hBaseEq ▸ h0.2.2
    have hXFloor : c.floor ≤ x.base := Nat.le_trans hbLowFloor hXBase
    rcases hSerial x.regime with ⟨w, hw⟩
    refine ⟨⟨hXFloor, hXShare⟩, enabledPushOfWorld hw, ?_⟩
    intro t ht
    rcases ht with ⟨_, w', _, rfl⟩
    have hNextShare : c.minShare + c.pressure ≤ (next c x .push w').share := by
      change c.minShare + c.pressure ≤ x.share + c.expand * (x.bias + 1) - c.pressure
      rw [hXBias0, Nat.zero_add, Nat.mul_one]
      refine natLeSubOfAddLe ?_
      rw [Nat.add_assoc]
      exact Nat.add_le_add hXShare (by
        have h2 : c.pressure + c.pressure = 2 * c.pressure := (Nat.two_mul c.pressure).symm
        rw [h2]; exact hExpand)
    have hBillLe : bill c x .push ≤ c.rate + c.shock := billPushLeRateShock hXBias0
    have hXRegenGe : c.floor + (c.rate + c.shock) ≤ x.base + c.regen :=
      Nat.le_trans hbLowPush (Nat.add_le_add_right hXBase c.regen)
    have hNextFloor : c.floor ≤ (next c x .push w').base :=
      natLeSubOfAddLe (Nat.le_trans (Nat.add_le_add_left hBillLe c.floor) hXRegenGe)
    have hBillLeXR : bill c x .push ≤ x.base + c.regen :=
      Nat.le_trans hBillLe (Nat.le_trans (Nat.le_add_left _ c.floor) hXRegenGe)
    have hTwoRegen : bLow + (c.rev + c.slope * 1) + bill c x .push ≤
        c.regen + (x.base + c.regen) := by
      rw [Nat.mul_one]
      have h1 : (c.rev + c.slope) + (c.rate + c.shock) ≤ c.regen + c.regen := by
        rw [Nat.add_comm (c.rev + c.slope) (c.rate + c.shock), ← Nat.two_mul c.regen]
        exact hSum
      have h2 : bLow + (c.rev + c.slope) + (c.rate + c.shock) ≤ bLow + (c.regen + c.regen) := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left h1 bLow
      have h3 : bLow + (c.regen + c.regen) ≤ c.regen + (x.base + c.regen) := by
        rw [Nat.add_comm c.regen (x.base + c.regen), Nat.add_assoc x.base c.regen c.regen]
        exact Nat.add_le_add_right hXBase (c.regen + c.regen)
      exact Nat.le_trans (Nat.add_le_add_left hBillLe _) (Nat.le_trans h2 h3)
    have hNextSlack : bLow + (c.rev + c.slope * 1) ≤ (next c x .push w').base + c.regen := by
      change bLow + (c.rev + c.slope * 1) ≤ x.base + c.regen - bill c x .push + c.regen
      rw [Nat.add_comm (x.base + c.regen - bill c x .push) c.regen,
          natAddSubAssoc hBillLeXR]
      exact natLeSubOfAddLe hTwoRegen
    have hNextBias : (next c x .push w').bias = 1 := by
      change x.bias + 1 = 1
      rw [hXBias0]
    exact Or.inr ⟨hNextBias ▸ Nat.le_refl 1, hNextBias ▸ hRead1, hNextBias ▸ hRev1,
                  hNextShare, hNextFloor, hNextBias ▸ hNextSlack⟩
  | inr h1 =>
    refine ⟨.adopt r.regime, fun x hx => ?_⟩
    have hShareEq : r.share = x.share := congrArg (fun p => p.1) hx
    have hBiasEq : r.bias = x.bias := congrArg (fun p => p.2.1) hx
    have hBaseEq : r.base = x.base := congrArg (fun p => p.2.2.1) hx
    have hPortEq : portReading c r = portReading c x := congrArg (fun p => p.2.2.2.2) hx
    have hXReadOpen : x.bias < c.readTheta := hBiasEq ▸ h1.2.1
    have hXRevOpen : x.bias < c.revTheta := hBiasEq ▸ h1.2.2.1
    have hXShareSlack : c.minShare + c.pressure ≤ x.share := hShareEq ▸ h1.2.2.2.1
    have hXFloor : c.floor ≤ x.base := hBaseEq ▸ h1.2.2.2.2.1
    have hXBaseSlack : bLow + (c.rev + c.slope * x.bias) ≤ x.base + c.regen :=
      hBiasEq ▸ hBaseEq ▸ h1.2.2.2.2.2
    have hReadCutR : Nonempty (AirGapCut (writeGraph c r) policyWrite .readPort) :=
      (readAirGapCutIff c r).mpr (fun h => Nat.not_le_of_gt h1.2.1 ((readCapturedIff c r).mp h))
    have hReadCutX : Nonempty (AirGapCut (writeGraph c x) policyWrite .readPort) :=
      (readAirGapCutIff c x).mpr (fun h => Nat.not_le_of_gt hXReadOpen ((readCapturedIff c x).mp h))
    have hRevCutX : Nonempty (AirGapCut (writeGraph c x) policyWrite .revPort) :=
      (revAirGapCutIff c x).mpr (fun h => Nat.not_le_of_gt hXRevOpen ((revCapturedIff c x).mp h))
    rw [portReadingOfAirGapCut c r hReadCutR, portReadingOfAirGapCut c x hReadCutX] at hPortEq
    rcases hSerial x.regime with ⟨w, hw⟩
    refine ⟨⟨hXFloor, Nat.le_trans (Nat.le_add_right _ _) hXShareSlack⟩,
            enabledAdoptOfAirGapCut hRevCutX hw, ?_⟩
    intro t ht
    rcases ht with ⟨_, w', _, rfl⟩
    have hNextShare : c.minShare ≤ (next c x (.adopt r.regime) w').share := by
      change c.minShare ≤ shareAfter c x (.adopt r.regime)
      rw [shareAfterAdoptEq]
      exact natLeSubOfAddLe hXShareSlack
    have hNextBase : bLow ≤ (next c x (.adopt r.regime) w').base := by
      change bLow ≤ x.base + c.regen - bill c x (.adopt r.regime)
      rw [billAdoptEqOfAlign hPortEq]
      exact natLeSubOfAddLe hXBaseSlack
    exact Or.inl ⟨rfl, hNextShare, hNextBase⟩

/-- Active competitive pulse configuration (`2 * pressure = expand`, `rate + shock + rev + slope = 2 * regen`). -/
def cPulse : Cfg :=
  { regen := 5, floor := 5, rate := 1, rev := 2, slope := 2, shock := 5,
    readTheta := 2, revTheta := 2, minShare := 5, pressure := 1, expand := 2,
    worlds := fun _ _ => True }

/-- Non-competitive twin of `cPulse`: flips ONLY `pressure` (`1 → 0`). -/
def cCalm : Cfg := { cPulse with pressure := 0 }

/-- Over-pressured squeeze twin of `cPulse`: flips ONLY `pressure` (`1 → 2`). -/
def cSqueeze : Cfg := { cPulse with pressure := 2 }

/-- Concrete Shape-1 closed 4-step cycle (`s₀ ≠ s₂, s₄ = s₀`) on `cPulse` with zero exogenous
`share` overwrite (`.adopt` still resets `bias := 0`, and the world sequence is chosen):
- `s₀ = ⟨5, 0, 6, false, true⟩` (exact zero slack on `share`: `5 = minShare`)
- `s₁ = ⟨6, 1, 5, false, true⟩` (exact zero slack on `base`: `5 = floor`)
- `s₂ = ⟨5, 0, 6, true, false⟩` (exact zero slack on `share`: `5 = minShare`)
- `s₃ = ⟨6, 1, 5, true, false⟩` (exact zero slack on `base`: `5 = floor`)
- `s₄ = s₀`.
Exports the four explicit `step` conjuncts linking the named states, action equalities with
`pulseAct (portWindow cPulse sᵢ)`, pairwise distinctness, `CanKeep (portTriple cPulse)`, and both
`AirGapCut` witnesses at all four states. -/
theorem twoCycleStateWitness :
    let s₀ : St := ⟨5, 0, 6, false, true⟩
    let s₁ : St := next cPulse s₀ .push true
    let s₂ : St := next cPulse s₁ (.adopt true) false
    let s₃ : St := next cPulse s₂ .push false
    (coupledProcess cPulse).step s₀ .push s₁ ∧
    (coupledProcess cPulse).step s₁ (.adopt true) s₂ ∧
    (coupledProcess cPulse).step s₂ .push s₃ ∧
    (coupledProcess cPulse).step s₃ (.adopt false) s₀ ∧
    pulseAct (portWindow cPulse s₀) = .push ∧
    pulseAct (portWindow cPulse s₁) = .adopt true ∧
    pulseAct (portWindow cPulse s₂) = .push ∧
    pulseAct (portWindow cPulse s₃) = .adopt false ∧
    Trace (coupledProcess cPulse) s₀ [.push, .adopt true, .push, .adopt false] s₀ ∧
    s₀ ≠ s₁ ∧ s₀ ≠ s₂ ∧ s₀ ≠ s₃ ∧ s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
    CanKeep (portTriple cPulse) s₀ ∧
      Nonempty (AirGapCut (writeGraph cPulse s₀) policyWrite .readPort) ∧
      Nonempty (AirGapCut (writeGraph cPulse s₀) policyWrite .revPort) ∧
    CanKeep (portTriple cPulse) s₁ ∧
      Nonempty (AirGapCut (writeGraph cPulse s₁) policyWrite .readPort) ∧
      Nonempty (AirGapCut (writeGraph cPulse s₁) policyWrite .revPort) ∧
    CanKeep (portTriple cPulse) s₂ ∧
      Nonempty (AirGapCut (writeGraph cPulse s₂) policyWrite .readPort) ∧
      Nonempty (AirGapCut (writeGraph cPulse s₂) policyWrite .revPort) ∧
    CanKeep (portTriple cPulse) s₃ ∧
      Nonempty (AirGapCut (writeGraph cPulse s₃) policyWrite .readPort) ∧
      Nonempty (AirGapCut (writeGraph cPulse s₃) policyWrite .revPort) := by
  dsimp only
  have hSer : ∀ r, ∃ w, cPulse.worlds r w := fun _ => ⟨false, trivial⟩
  have hOpenR : ∀ s : St, s.bias < cPulse.readTheta →
      Nonempty (AirGapCut (writeGraph cPulse s) policyWrite .readPort) :=
    fun s hs => (readAirGapCutIff cPulse s).mpr (fun h => Nat.not_le_of_gt hs ((readCapturedIff cPulse s).mp h))
  have hOpenV : ∀ s : St, s.bias < cPulse.revTheta →
      Nonempty (AirGapCut (writeGraph cPulse s) policyWrite .revPort) :=
    fun s hs => (revAirGapCutIff cPulse s).mpr (fun h => Nat.not_le_of_gt hs ((revCapturedIff cPulse s).mp h))
  have hStep1 : (coupledProcess cPulse).step ⟨5, 0, 6, false, true⟩ .push
      (next cPulse ⟨5, 0, 6, false, true⟩ .push true) :=
    ⟨trivial, true, trivial, rfl⟩
  have hStep2 : (coupledProcess cPulse).step (next cPulse ⟨5, 0, 6, false, true⟩ .push true)
      (.adopt true) (next cPulse (next cPulse ⟨5, 0, 6, false, true⟩ .push true) (.adopt true) false) :=
    ⟨fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cPulse _).mp h), false, trivial, rfl⟩
  have hStep3 : (coupledProcess cPulse).step
      (next cPulse (next cPulse ⟨5, 0, 6, false, true⟩ .push true) (.adopt true) false)
      .push
      (next cPulse (next cPulse (next cPulse ⟨5, 0, 6, false, true⟩ .push true) (.adopt true) false)
        .push false) :=
    ⟨trivial, false, trivial, rfl⟩
  have hStep4 : (coupledProcess cPulse).step
      (next cPulse (next cPulse (next cPulse ⟨5, 0, 6, false, true⟩ .push true) (.adopt true) false)
        .push false)
      (.adopt false) ⟨5, 0, 6, false, true⟩ :=
    ⟨fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cPulse _).mp h), true, trivial, rfl⟩
  have hAct0 : pulseAct (portWindow cPulse ⟨5, 0, 6, false, true⟩) = .push := rfl
  have hAct1 : pulseAct (portWindow cPulse (next cPulse ⟨5, 0, 6, false, true⟩ .push true)) = .adopt true := by
    let s₁ := next cPulse ⟨5, 0, 6, false, true⟩ .push true
    change (if s₁.bias = 0 then Act.push else Act.adopt (portReading cPulse s₁)) = .adopt true
    rw [if_neg (by decide : s₁.bias ≠ 0)]
    exact congrArg Act.adopt (portReadingOfBelowReadTheta cPulse s₁ (by decide))
  have hAct2 : pulseAct (portWindow cPulse
      (next cPulse (next cPulse ⟨5, 0, 6, false, true⟩ .push true) (.adopt true) false)) = .push := rfl
  have hAct3 : pulseAct (portWindow cPulse
      (next cPulse (next cPulse (next cPulse ⟨5, 0, 6, false, true⟩ .push true) (.adopt true) false)
        .push false)) = .adopt false := by
    let s₃ := next cPulse
      (next cPulse (next cPulse ⟨5, 0, 6, false, true⟩ .push true) (.adopt true) false)
      .push false
    change (if s₃.bias = 0 then Act.push else Act.adopt (portReading cPulse s₃)) = .adopt false
    rw [if_neg (by decide : s₃.bias ≠ 0)]
    exact congrArg Act.adopt (portReadingOfBelowReadTheta cPulse s₃ (by decide))
  refine ⟨hStep1, hStep2, hStep3, hStep4,
          hAct0, hAct1, hAct2, hAct3,
          .cons hStep1 (.cons hStep2 (.cons hStep3 (.cons hStep4 (.nil _)))),
          fun h => Nat.noConfusion (congrArg St.bias h),
          fun h => Bool.noConfusion (congrArg St.align h),
          fun h => Nat.noConfusion (congrArg St.bias h),
          fun h => Nat.noConfusion (congrArg St.bias h),
          fun h => Bool.noConfusion (congrArg St.align h),
          fun h => Nat.noConfusion (congrArg St.bias h),
          pulseCorridorCanKeep cPulse _ hSer (by decide) (by decide) (by decide) (by decide)
            (Or.inl ⟨rfl, by decide, by decide⟩),
          hOpenR _ (by decide), hOpenV _ (by decide),
          pulseCorridorCanKeep cPulse _ hSer (by decide) (by decide) (by decide) (by decide)
            (Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩),
          hOpenR _ (by decide), hOpenV _ (by decide),
          pulseCorridorCanKeep cPulse _ hSer (by decide) (by decide) (by decide) (by decide)
            (Or.inl ⟨rfl, by decide, by decide⟩),
          hOpenR _ (by decide), hOpenV _ (by decide),
          pulseCorridorCanKeep cPulse _ hSer (by decide) (by decide) (by decide) (by decide)
            (Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩),
          hOpenR _ (by decide), hOpenV _ (by decide)⟩

/-! ## 8. Over-Pressure Squeeze & Self-Boundary Guard Separation (`λ = 0` vs. `λ = 1`) -/

private theorem pressureMisalignedOpenAux (c : Cfg) (hWorlds : c.worlds = fun _ _ => True)
    (hFloorPos : 0 < c.floor) (hMinSharePos : 0 < c.minShare)
    (hExpLe : c.expand ≤ c.pressure) (hDrain : c.regen < c.rate + c.shock) :
    ∀ (b : Nat) (s : St), s.base ≤ b → s.bias ≤ 1 →
      s.share < c.minShare + c.pressure → s.align ≠ s.regime →
      ¬ CanKeep (openOmniTriple c) s
  | 0, s, hLe, _, _, _, hKeep =>
    Nat.not_lt_of_ge (Nat.le_trans (canKeepGuard hKeep).1.1 hLe) hFloorPos
  | b + 1, s, hLe, hBiasLe, hShareLt, hMis, hKeep => by
    have hBPos : 0 < s.base := Nat.lt_of_lt_of_le hFloorPos (canKeepGuard hKeep).1.1
    rcases (gfpFixed (chooseOpMono (openOmniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
    rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
    cases a₁ with
    | adopt r =>
      have hStep : (coupledProcess c).step s (.adopt r) (next c s (.adopt r) s.regime) :=
        ⟨hAdmit₁, s.regime, by rw [hWorlds]; trivial, rfl⟩
      have hLt : (next c s (.adopt r) s.regime).share < c.minShare := by
        change shareAfter c s (.adopt r) < c.minShare
        rw [shareAfterAdoptEq]
        exact natSubLtOfLtAddSingle hMinSharePos hShareLt
      exact Nat.not_lt_of_ge (canKeepGuard ((ok₁ s rfl).2.2 _ hStep)).1.2 hLt
    | keep =>
      cases hB : s.bias with
      | zero =>
        have hStep : (coupledProcess c).step s .keep (next c s .keep s.regime) :=
          ⟨trivial, s.regime, by rw [hWorlds]; trivial, rfl⟩
        have hLt : (next c s .keep s.regime).share < c.minShare := by
          change shareAfter c s .keep < c.minShare
          rw [shareAfterZeroBiasEq hB (fun h => Act.noConfusion h)]
          exact natSubLtOfLtAddSingle hMinSharePos hShareLt
        exact Nat.not_lt_of_ge (canKeepGuard ((ok₁ s rfl).2.2 _ hStep)).1.2 hLt
      | succ k =>
        cases k with
        | zero =>
          have hStep : (coupledProcess c).step s .keep (next c s .keep s.regime) :=
            ⟨trivial, s.regime, by rw [hWorlds]; trivial, rfl⟩
          have hBill : c.regen < bill c s .keep :=
            Nat.lt_of_lt_of_le hDrain (billKeepGeRateShockOfMis (hB ▸ Nat.le_refl 1) hMis)
          have hLt : (next c s .keep s.regime).base < s.base := natAddSubLtLeft hBPos hBill
          have hSh : (next c s .keep s.regime).share < c.minShare + c.pressure := by
            change s.share + c.expand * s.bias - c.pressure < c.minShare + c.pressure
            rw [hB, Nat.mul_one]
            exact Nat.lt_of_le_of_lt
              (natSubLeOfLeAddSingle (Nat.add_le_add_left hExpLe s.share)) hShareLt
          exact pressureMisalignedOpenAux c hWorlds hFloorPos hMinSharePos hExpLe hDrain b _
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hB ▸ Nat.le_refl 1) hSh hMis
            ((ok₁ s rfl).2.2 _ hStep)
        | succ m =>
          exact Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ (by rw [hB] at hBiasLe; exact hBiasLe))
    | push =>
      cases hB : s.bias with
      | zero =>
        have hStep : (coupledProcess c).step s .push (next c s .push s.regime) :=
          ⟨trivial, s.regime, by rw [hWorlds]; trivial, rfl⟩
        have hBill : c.regen < bill c s .push :=
          Nat.lt_of_lt_of_le hDrain (billPushGeRateShockOfMis hMis)
        have hLt : (next c s .push s.regime).base < s.base := natAddSubLtLeft hBPos hBill
        have hSh : (next c s .push s.regime).share < c.minShare + c.pressure := by
          change s.share + c.expand * (s.bias + 1) - c.pressure < c.minShare + c.pressure
          rw [hB, Nat.zero_add, Nat.mul_one]
          exact Nat.lt_of_le_of_lt
            (natSubLeOfLeAddSingle (Nat.add_le_add_left hExpLe s.share)) hShareLt
        have hBiasNext : (next c s .push s.regime).bias ≤ 1 := by
          change s.bias + 1 ≤ 1; rw [hB]; exact Nat.le_refl 1
        exact pressureMisalignedOpenAux c hWorlds hFloorPos hMinSharePos hExpLe hDrain b _
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) hBiasNext hSh hMis
          ((ok₁ s rfl).2.2 _ hStep)
      | succ k =>
        cases k with
        | zero =>
          have hStep : (coupledProcess c).step s .push (next c s .push s.regime) :=
            ⟨trivial, s.regime, by rw [hWorlds]; trivial, rfl⟩
          have hB2 : (next c s .push s.regime).bias = 2 := by
            change s.bias + 1 = 2; rw [hB]
          exact Nat.not_lt_of_ge (hB2 ▸ Nat.le_refl 2)
            (canKeepGuard ((ok₁ s rfl).2.2 _ hStep)).2
        | succ m =>
          exact Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ (by rw [hB] at hBiasLe; exact hBiasLe))

/-- **Failure of coupled persistence under the fixed bound `bias < 2`:** under
`c.worlds = fun _ _ => True`, `0 < c.floor`, `0 < c.minShare`, `c.expand ≤ c.pressure`, and
`c.regen < c.rate + c.shock`, from ANY `s` with `s.bias ≤ 1` and `s.share < c.minShare + c.pressure`
(for arbitrary `s.base`), no omniscient chooser can guarantee both `coupledGuard` and `s.bias < 2`
forever. Independent of `readTheta` and `revTheta`: crossing `bias < 2` entails capture only for a
port whose threshold is at most `2` (for suitable parameters with `readTheta = revTheta = 3`, such
as `regen = 4, floor = 1, rate = 1, rev = 1, slope = 0, shock = 4, minShare = 1, pressure = 1,
expand = 1` from `⟨1, 0, 4, false, true⟩`, a 3-step cycle reaching `bias = 2` remains uncaptured
and alive). -/
theorem pressureNotLowBiasOmniCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True)
    (hFloorPos : 0 < c.floor) (hMinSharePos : 0 < c.minShare)
    (hExpLe : c.expand ≤ c.pressure) (hDrain : c.regen < c.rate + c.shock)
    (hBiasLe : s.bias ≤ 1) (hShareLt : s.share < c.minShare + c.pressure) :
    ¬ CanKeep (openOmniTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (openOmniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
  rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
  let w₁ := !s.align
  cases a₁ with
  | adopt r =>
    have hStep : (coupledProcess c).step s (.adopt r) (next c s (.adopt r) w₁) :=
      ⟨hAdmit₁, w₁, by rw [hWorlds]; trivial, rfl⟩
    have hLt : (next c s (.adopt r) w₁).share < c.minShare := by
      change shareAfter c s (.adopt r) < c.minShare
      rw [shareAfterAdoptEq]
      exact natSubLtOfLtAddSingle hMinSharePos hShareLt
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₁ s rfl).2.2 _ hStep)).1.2 hLt
  | keep =>
    cases hB : s.bias with
    | zero =>
      have hStep : (coupledProcess c).step s .keep (next c s .keep w₁) :=
        ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩
      have hLt : (next c s .keep w₁).share < c.minShare := by
        change shareAfter c s .keep < c.minShare
        rw [shareAfterZeroBiasEq hB (fun h => Act.noConfusion h)]
        exact natSubLtOfLtAddSingle hMinSharePos hShareLt
      exact Nat.not_lt_of_ge (canKeepGuard ((ok₁ s rfl).2.2 _ hStep)).1.2 hLt
    | succ k =>
      cases k with
      | zero =>
        have hStep : (coupledProcess c).step s .keep (next c s .keep w₁) :=
          ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩
        have hSh : (next c s .keep w₁).share < c.minShare + c.pressure := by
          change s.share + c.expand * s.bias - c.pressure < c.minShare + c.pressure
          rw [hB, Nat.mul_one]
          exact Nat.lt_of_le_of_lt
            (natSubLeOfLeAddSingle (Nat.add_le_add_left hExpLe s.share)) hShareLt
        exact pressureMisalignedOpenAux c hWorlds hFloorPos hMinSharePos hExpLe hDrain _ _
          (Nat.le_refl _) (hB ▸ Nat.le_refl 1) hSh (boolNeNot s.align)
          ((ok₁ s rfl).2.2 _ hStep)
      | succ m =>
        exact Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ (by rw [hB] at hBiasLe; exact hBiasLe))
  | push =>
    cases hB : s.bias with
    | zero =>
      have hStep : (coupledProcess c).step s .push (next c s .push w₁) :=
        ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩
      have hSh : (next c s .push w₁).share < c.minShare + c.pressure := by
        change s.share + c.expand * (s.bias + 1) - c.pressure < c.minShare + c.pressure
        rw [hB, Nat.zero_add, Nat.mul_one]
        exact Nat.lt_of_le_of_lt
          (natSubLeOfLeAddSingle (Nat.add_le_add_left hExpLe s.share)) hShareLt
      have hBiasNext : (next c s .push w₁).bias ≤ 1 := by
        change s.bias + 1 ≤ 1; rw [hB]; exact Nat.le_refl 1
      exact pressureMisalignedOpenAux c hWorlds hFloorPos hMinSharePos hExpLe hDrain _ _
        (Nat.le_refl _) hBiasNext hSh (boolNeNot s.align)
        ((ok₁ s rfl).2.2 _ hStep)
    | succ k =>
      cases k with
      | zero =>
        have hStep : (coupledProcess c).step s .push (next c s .push w₁) :=
          ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩
        have hB2 : (next c s .push w₁).bias = 2 := by
          change s.bias + 1 = 2; rw [hB]
        exact Nat.not_lt_of_ge (hB2 ▸ Nat.le_refl 2)
          (canKeepGuard ((ok₁ s rfl).2.2 _ hStep)).2
      | succ m =>
        exact Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ (by rw [hB] at hBiasLe; exact hBiasLe))

private theorem pressureMisalignedOmniAux (c : Cfg) (hWorlds : c.worlds = fun _ _ => True)
    (hFloorPos : 0 < c.floor) (hMinSharePos : 0 < c.minShare)
    (hExpLe : c.expand ≤ c.pressure) (hDrain : c.regen < c.rate + c.shock)
    (hRev2 : c.revTheta ≤ 2) :
    ∀ (b : Nat) (s : St), s.base ≤ b → s.bias ≤ 1 →
      s.share < c.minShare + c.pressure → s.align ≠ s.regime →
      ¬ CanKeep (omniTriple c) s
  | 0, s, hLe, _, _, _, hKeep =>
    Nat.not_lt_of_ge (Nat.le_trans (canKeepGuard hKeep).1 hLe) hFloorPos
  | b + 1, s, hLe, hBiasLe, hShareLt, hMis, hKeep => by
    have hBPos : 0 < s.base := Nat.lt_of_lt_of_le hFloorPos (canKeepGuard hKeep).1
    rcases (gfpFixed (chooseOpMono (omniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
    rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
    cases a₁ with
    | adopt r =>
      have hStep : (coupledProcess c).step s (.adopt r) (next c s (.adopt r) s.regime) :=
        ⟨hAdmit₁, s.regime, by rw [hWorlds]; trivial, rfl⟩
      have hLt : (next c s (.adopt r) s.regime).share < c.minShare := by
        change shareAfter c s (.adopt r) < c.minShare
        rw [shareAfterAdoptEq]
        exact natSubLtOfLtAddSingle hMinSharePos hShareLt
      exact Nat.not_lt_of_ge (canKeepGuard ((ok₁ s rfl).2.2 _ hStep)).2 hLt
    | keep =>
      cases hB : s.bias with
      | zero =>
        have hStep : (coupledProcess c).step s .keep (next c s .keep s.regime) :=
          ⟨trivial, s.regime, by rw [hWorlds]; trivial, rfl⟩
        have hLt : (next c s .keep s.regime).share < c.minShare := by
          change shareAfter c s .keep < c.minShare
          rw [shareAfterZeroBiasEq hB (fun h => Act.noConfusion h)]
          exact natSubLtOfLtAddSingle hMinSharePos hShareLt
        exact Nat.not_lt_of_ge (canKeepGuard ((ok₁ s rfl).2.2 _ hStep)).2 hLt
      | succ k =>
        cases k with
        | zero =>
          have hStep : (coupledProcess c).step s .keep (next c s .keep s.regime) :=
            ⟨trivial, s.regime, by rw [hWorlds]; trivial, rfl⟩
          have hBill : c.regen < bill c s .keep :=
            Nat.lt_of_lt_of_le hDrain (billKeepGeRateShockOfMis (hB ▸ Nat.le_refl 1) hMis)
          have hLt : (next c s .keep s.regime).base < s.base := natAddSubLtLeft hBPos hBill
          have hSh : (next c s .keep s.regime).share < c.minShare + c.pressure := by
            change s.share + c.expand * s.bias - c.pressure < c.minShare + c.pressure
            rw [hB, Nat.mul_one]
            exact Nat.lt_of_le_of_lt
              (natSubLeOfLeAddSingle (Nat.add_le_add_left hExpLe s.share)) hShareLt
          exact pressureMisalignedOmniAux c hWorlds hFloorPos hMinSharePos hExpLe hDrain hRev2 b _
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hB ▸ Nat.le_refl 1) hSh hMis
            ((ok₁ s rfl).2.2 _ hStep)
        | succ m =>
          exact Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ (by rw [hB] at hBiasLe; exact hBiasLe))
    | push =>
      cases hB : s.bias with
      | zero =>
        have hStep : (coupledProcess c).step s .push (next c s .push s.regime) :=
          ⟨trivial, s.regime, by rw [hWorlds]; trivial, rfl⟩
        have hBill : c.regen < bill c s .push :=
          Nat.lt_of_lt_of_le hDrain (billPushGeRateShockOfMis hMis)
        have hLt : (next c s .push s.regime).base < s.base := natAddSubLtLeft hBPos hBill
        have hSh : (next c s .push s.regime).share < c.minShare + c.pressure := by
          change s.share + c.expand * (s.bias + 1) - c.pressure < c.minShare + c.pressure
          rw [hB, Nat.zero_add, Nat.mul_one]
          exact Nat.lt_of_le_of_lt
            (natSubLeOfLeAddSingle (Nat.add_le_add_left hExpLe s.share)) hShareLt
        have hBiasNext : (next c s .push s.regime).bias ≤ 1 := by
          change s.bias + 1 ≤ 1; rw [hB]; exact Nat.le_refl 1
        exact pressureMisalignedOmniAux c hWorlds hFloorPos hMinSharePos hExpLe hDrain hRev2 b _
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) hBiasNext hSh hMis
          ((ok₁ s rfl).2.2 _ hStep)
      | succ k =>
        cases k with
        | zero =>
          have hStep : (coupledProcess c).step s .push (next c s .push s.regime) :=
            ⟨trivial, s.regime, by rw [hWorlds]; trivial, rfl⟩
          have hB2 : (next c s .push s.regime).bias = 2 := by
            change s.bias + 1 = 2; rw [hB]
          have hLock : revCaptured c (next c s .push s.regime) :=
            (revCapturedIff c _).mpr (hB2 ▸ hRev2)
          have hD2 : c.regen < c.rate * (next c s .push s.regime).bias + c.shock := by
            rw [hB2]
            exact Nat.lt_of_lt_of_le hDrain
              (Nat.add_le_add_right
                (Eq.subst (motive := fun x => x ≤ c.rate * 2) (Nat.mul_one c.rate)
                  (Nat.mul_le_mul_left c.rate (by decide : 1 ≤ 2))) c.shock)
          exact hardLockDrainNotOmniCanKeep c _ hWorlds hFloorPos hLock hD2
            ((ok₁ s rfl).2.2 _ hStep)
        | succ m =>
          exact Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ (by rw [hB] at hBiasLe; exact hBiasLe))

/-- **Over-pressure squeeze (arbitrary `s.base : Nat`, requiring `s.share < c.minShare + c.pressure`):**
under the same premises plus `c.revTheta ≤ 2`, the low-bias proof repeats and invokes
`hardLockDrainNotOmniCanKeep` upon reaching `bias = 2`, refuting `OneOperator.CanKeep (omniTriple c) s`
even for an omniscient chooser with arbitrarily large initial `s.base`. -/
theorem pressureSqueezeNotOmniCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True)
    (hFloorPos : 0 < c.floor) (hMinSharePos : 0 < c.minShare)
    (hExpLe : c.expand ≤ c.pressure) (hDrain : c.regen < c.rate + c.shock)
    (hRev2 : c.revTheta ≤ 2)
    (hBiasLe : s.bias ≤ 1) (hShareLt : s.share < c.minShare + c.pressure) :
    ¬ CanKeep (omniTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (omniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
  rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
  let w₁ := !s.align
  cases a₁ with
  | adopt r =>
    have hStep : (coupledProcess c).step s (.adopt r) (next c s (.adopt r) w₁) :=
      ⟨hAdmit₁, w₁, by rw [hWorlds]; trivial, rfl⟩
    have hLt : (next c s (.adopt r) w₁).share < c.minShare := by
      change shareAfter c s (.adopt r) < c.minShare
      rw [shareAfterAdoptEq]
      exact natSubLtOfLtAddSingle hMinSharePos hShareLt
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₁ s rfl).2.2 _ hStep)).2 hLt
  | keep =>
    cases hB : s.bias with
    | zero =>
      have hStep : (coupledProcess c).step s .keep (next c s .keep w₁) :=
        ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩
      have hLt : (next c s .keep w₁).share < c.minShare := by
        change shareAfter c s .keep < c.minShare
        rw [shareAfterZeroBiasEq hB (fun h => Act.noConfusion h)]
        exact natSubLtOfLtAddSingle hMinSharePos hShareLt
      exact Nat.not_lt_of_ge (canKeepGuard ((ok₁ s rfl).2.2 _ hStep)).2 hLt
    | succ k =>
      cases k with
      | zero =>
        have hStep : (coupledProcess c).step s .keep (next c s .keep w₁) :=
          ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩
        have hSh : (next c s .keep w₁).share < c.minShare + c.pressure := by
          change s.share + c.expand * s.bias - c.pressure < c.minShare + c.pressure
          rw [hB, Nat.mul_one]
          exact Nat.lt_of_le_of_lt
            (natSubLeOfLeAddSingle (Nat.add_le_add_left hExpLe s.share)) hShareLt
        exact pressureMisalignedOmniAux c hWorlds hFloorPos hMinSharePos hExpLe hDrain hRev2 _ _
          (Nat.le_refl _) (hB ▸ Nat.le_refl 1) hSh (boolNeNot s.align)
          ((ok₁ s rfl).2.2 _ hStep)
      | succ m =>
        exact Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ (by rw [hB] at hBiasLe; exact hBiasLe))
  | push =>
    cases hB : s.bias with
    | zero =>
      have hStep : (coupledProcess c).step s .push (next c s .push w₁) :=
        ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩
      have hSh : (next c s .push w₁).share < c.minShare + c.pressure := by
        change s.share + c.expand * (s.bias + 1) - c.pressure < c.minShare + c.pressure
        rw [hB, Nat.zero_add, Nat.mul_one]
        exact Nat.lt_of_le_of_lt
          (natSubLeOfLeAddSingle (Nat.add_le_add_left hExpLe s.share)) hShareLt
      have hBiasNext : (next c s .push w₁).bias ≤ 1 := by
        change s.bias + 1 ≤ 1; rw [hB]; exact Nat.le_refl 1
      exact pressureMisalignedOmniAux c hWorlds hFloorPos hMinSharePos hExpLe hDrain hRev2 _ _
        (Nat.le_refl _) hBiasNext hSh (boolNeNot s.align)
        ((ok₁ s rfl).2.2 _ hStep)
    | succ k =>
      cases k with
      | zero =>
        have hStep : (coupledProcess c).step s .push (next c s .push w₁) :=
          ⟨trivial, w₁, by rw [hWorlds]; trivial, rfl⟩
        have hB2 : (next c s .push w₁).bias = 2 := by
          change s.bias + 1 = 2; rw [hB]
        have hLock : revCaptured c (next c s .push w₁) :=
          (revCapturedIff c _).mpr (hB2 ▸ hRev2)
        have hD2 : c.regen < c.rate * (next c s .push w₁).bias + c.shock := by
          rw [hB2]
          exact Nat.lt_of_lt_of_le hDrain
            (Nat.add_le_add_right
              (Eq.subst (motive := fun x => x ≤ c.rate * 2) (Nat.mul_one c.rate)
                (Nat.mul_le_mul_left c.rate (by decide : 1 ≤ 2))) c.shock)
        exact hardLockDrainNotOmniCanKeep c _ hWorlds hFloorPos hLock hD2
          ((ok₁ s rfl).2.2 _ hStep)
      | succ m =>
        exact Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ (by rw [hB] at hBiasLe; exact hBiasLe))

/-- **Host-blind local guard (`λ = 0`):** on `localTriple c` (ignoring `s.base`), constant
always-`.push` maintains `OneOperator.CanKeep (localTriple c)` forever whenever `c.worlds` is
serial, `c.minShare ≤ s.share`, and `c.pressure ≤ c.expand * (s.bias + 1)` — even after
`readCaptured`, `revCaptured`, and `s.base < c.floor`. -/
theorem localCanKeepOfPush (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w)
    (hShare : c.minShare ≤ s.share)
    (hExp : c.pressure ≤ c.expand * (s.bias + 1)) :
    CanKeep (localTriple c) s := by
  let K : St → Prop := fun u =>
    c.minShare ≤ u.share ∧ c.pressure ≤ c.expand * (u.bias + 1)
  refine (canKeepIff (localTriple c) s).mpr ⟨K, ⟨hShare, hExp⟩, ?_⟩
  intro r hr
  refine ⟨.push, fun x hx => ?_⟩
  have hShareEq : r.share = x.share := congrArg (fun p => p.1) hx
  have hBiasEq : r.bias = x.bias := congrArg (fun p => p.2.1) hx
  have hXShare : c.minShare ≤ x.share := hShareEq ▸ hr.1
  have hXExp : c.pressure ≤ c.expand * (x.bias + 1) := hBiasEq ▸ hr.2
  rcases hSerial x.regime with ⟨w, hw⟩
  refine ⟨hXShare, enabledPushOfWorld hw, ?_⟩
  intro t ht
  rcases ht with ⟨_, w', _, rfl⟩
  have hNextShare : c.minShare ≤ (next c x .push w').share :=
    natLeAddSub hXShare hXExp
  have hNextExp : c.pressure ≤ c.expand * ((x.bias + 1) + 1) :=
    Nat.le_trans hXExp (Nat.mul_le_mul_left c.expand (Nat.le_succ _))
  exact ⟨hNextShare, hNextExp⟩

/-- **Self-boundary guard comparison (`λ = 0` vs. `λ = 1`) on `cSqueeze` at `s₀`:**
(Not a `Cfg` single-field flip — compares `localGuard` against `coupledGuard` on the same
`coupledProcess`, exporting both `¬ CanKeep (portTriple cSqueeze) s₀` and the stronger
`¬ CanKeep (omniTriple cSqueeze) s₀`.) `localCanKeepOfPush` relies on the stipulation that
`shareAfter` does not read `base` (so host depletion never feeds back into subsystem standing).
Two `.push` steps capture both ports; the displayed permitted trace (`w₁ = w₂ = true`) also yields
`share = 7` and `base = 3 < 5` (not all world continuations: `w₁ = false` leaves `base = 8 ≥ 5`). -/
theorem selfBoundaryLocalVsCoupledWitness :
    let s₀ : St := ⟨5, 0, 6, false, true⟩
    let s₂ : St := next cSqueeze (next cSqueeze s₀ .push true) .push true
    CanKeep (localTriple cSqueeze) s₀ ∧
    ¬ CanKeep (portTriple cSqueeze) s₀ ∧
    ¬ CanKeep (omniTriple cSqueeze) s₀ ∧
    Trace (coupledProcess cSqueeze) s₀ [.push, .push] s₂ ∧
    cSqueeze.minShare ≤ s₂.share ∧
    readCaptured cSqueeze s₂ ∧
    revCaptured cSqueeze s₂ ∧
    s₂.base < cSqueeze.floor := by
  dsimp only
  let s₀ : St := ⟨5, 0, 6, false, true⟩
  let s₁ : St := next cSqueeze s₀ .push true
  let s₂ : St := next cSqueeze s₁ .push true
  have hNotOmni : ¬ CanKeep (omniTriple cSqueeze) s₀ :=
    pressureSqueezeNotOmniCanKeep cSqueeze s₀ rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨localCanKeepOfPush cSqueeze s₀ (fun _ => ⟨false, trivial⟩) (by decide) (by decide),
         fun h => hNotOmni (canKeepOmniOfPort h),
         hNotOmni,
         .cons ⟨trivial, true, trivial, rfl⟩ (.cons ⟨trivial, true, trivial, rfl⟩ (.nil _)),
         by decide,
         (readCapturedIff cSqueeze s₂).mpr (by decide),
         (revCapturedIff cSqueeze s₂).mpr (by decide),
         by decide⟩

/-! ## 9. Shape-2 Ablations (Six Single-Field + One Three-Arm Chain) -/

/-- Shape-2 single-field ablation flipping ONLY `pressure` (`0` vs. `1`) on `cCalm` vs. `cPulse`
at `s₀ = ⟨5, 0, 6, false, true⟩`:
- `pressure = 0` (`cCalm`): `CanKeep (portTriple cCalm) s₀` holds and there exists a no-`.push`
  winning invariant containing `s₀` (`K u := u.bias = 0 ∧ coupledGuard cCalm u`, action
  `.adopt u.regime`).
- `pressure = 1` (`cPulse`): no no-`.push` winning invariant containing `s₀` exists and no
  always-`.push` winning invariant containing `s₀` exists, yet `CanKeep (portTriple cPulse) s₀`
  holds via `pulseCorridorCanKeep`. -/
theorem ablationPressureCalmVsCompetitive :
    let s₀ : St := ⟨5, 0, 6, false, true⟩
    CanKeep (portTriple cCalm) s₀ ∧
    (∃ K : St → Prop, K s₀ ∧
      ∀ u, K u → ∃ a, a ≠ .push ∧
        coupledGuard cCalm u ∧ Enabled (coupledProcess cCalm) u a ∧
        ∀ t, (coupledProcess cCalm).step u a t → K t) ∧
    (¬ ∃ K : St → Prop, K s₀ ∧
      ∀ u, K u → ∃ a, a ≠ .push ∧
        coupledGuard cPulse u ∧ Enabled (coupledProcess cPulse) u a ∧
        ∀ t, (coupledProcess cPulse).step u a t → K t) ∧
    (¬ ∃ K : St → Prop, K s₀ ∧
      ∀ u, K u → coupledGuard cPulse u ∧ Enabled (coupledProcess cPulse) u .push ∧
        ∀ t, (coupledProcess cPulse).step u .push t → K t) ∧
    CanKeep (portTriple cPulse) s₀ := by
  dsimp only
  let s₀ : St := ⟨5, 0, 6, false, true⟩
  refine ⟨thermostatZeroBiasCorridor cCalm s₀ (fun _ => ⟨false, trivial⟩) rfl (by decide)
            (by decide) (by decide) ⟨by decide, by decide⟩ rfl,
          ⟨fun u => u.bias = 0 ∧ coupledGuard cCalm u, ⟨rfl, ⟨by decide, by decide⟩⟩, ?_⟩,
          noPushInvariantEmpty cPulse (by decide) (by decide) s₀ rfl,
          alwaysPushInvariantEmpty cPulse (by decide) (by decide) s₀,
          pulseCorridorCanKeep cPulse s₀ (fun _ => ⟨false, trivial⟩) (by decide) (by decide)
            (by decide) (by decide) (Or.inl ⟨rfl, by decide, by decide⟩)⟩
  intro u ⟨hZero, hGuard⟩
  refine ⟨.adopt u.regime, fun h => Act.noConfusion h, hGuard, ?_, ?_⟩
  · have hCut : Nonempty (AirGapCut (writeGraph cCalm u) policyWrite .revPort) :=
      (revAirGapCutIff cCalm u).mpr
        (fun h => Nat.not_le_of_gt (hZero.symm ▸ (by decide : 0 < cCalm.revTheta))
          ((revCapturedIff cCalm u).mp h))
    exact enabledAdoptOfAirGapCut (w := u.regime) hCut trivial
  · intro t ht
    rcases ht with ⟨_, w, _, rfl⟩
    refine ⟨rfl, ?_, shareAfterPreservedOfPressureZero rfl hGuard.2⟩
    change cCalm.floor ≤ u.base + cCalm.regen - bill cCalm u (.adopt u.regime)
    rw [billAdoptEqOfAlign rfl, hZero, Nat.mul_zero, Nat.add_zero]
    exact natLeAddSub hGuard.1 (by decide : cCalm.rev ≤ cCalm.regen)

/-- Shape-2 single-field ablation flipping ONLY `pressure` (`1` vs. `2`) on `cPulse` vs. `cSqueeze`
at the fixed state `s₀ = ⟨5, 0, 6, false, true⟩`: exports the matched `portTriple` comparison
(`CanKeep (portTriple cPulse) s₀` vs. `¬ CanKeep (portTriple cSqueeze) s₀`) together with the
stronger `¬ CanKeep (omniTriple cSqueeze) s₀`. (Generality over all `s.base` lives in
`pressureSqueezeNotOmniCanKeep`.) -/
theorem ablationPressurePulseVsSqueeze :
    let s₀ : St := ⟨5, 0, 6, false, true⟩
    CanKeep (portTriple cPulse) s₀ ∧
    ¬ CanKeep (portTriple cSqueeze) s₀ ∧
    ¬ CanKeep (omniTriple cSqueeze) s₀ := by
  dsimp only
  let s₀ : St := ⟨5, 0, 6, false, true⟩
  have hNotOmni : ¬ CanKeep (omniTriple cSqueeze) s₀ :=
    pressureSqueezeNotOmniCanKeep cSqueeze s₀ rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨pulseCorridorCanKeep cPulse s₀ (fun _ => ⟨false, trivial⟩) (by decide) (by decide)
           (by decide) (by decide) (Or.inl ⟨rfl, by decide, by decide⟩),
         fun h => hNotOmni (canKeepOmniOfPort h),
         hNotOmni⟩

/-- Shape-2 single-field ablation flipping ONLY `worlds` (`Eq` vs. `fun _ _ => True`) at `s`, with
both ports open and `pressure = 0`: `cCalmW` stays in `CanKeep (omniTriple _)`, while `cShift`
fails `CanKeep (omniTriple _)`. (Note `cShift` coincides with `cSteep` below.) -/
theorem ablationWorldsStationaryVsShifting :
    let cCalmW : Cfg :=
      { regen := 4, floor := 5, rate := 2, rev := 1, slope := 2, shock := 10,
        readTheta := 3, revTheta := 3, minShare := 5, pressure := 0, expand := 0, worlds := Eq }
    let cShift : Cfg := { cCalmW with worlds := fun _ _ => True }
    let s : St := ⟨5, 2, 5, false, false⟩
    CanKeep (omniTriple cCalmW) s ∧ ¬ CanKeep (omniTriple cShift) s :=
  ⟨stationaryEquilibriumOmniCanKeep _ _ rfl ⟨Nat.le_refl 5, Nat.le_refl 5⟩ rfl (by decide) (by decide),
   unaffordableRevNotOmniCanKeep _ _ rfl (by decide) rfl rfl (by decide) (by decide) (by decide)⟩

/-- Shape-2 single-field ablation flipping ONLY `slope` (`1` vs. `2`) at `s`, with `revPort` open
in both arms and `pressure = 0`: `cAfford` stays in `CanKeep (omniTriple _)`, while `cSteep` fails
`CanKeep (omniTriple _)`. -/
theorem ablationSlopeAffordableVsUnaffordable :
    let cAfford : Cfg :=
      { regen := 4, floor := 5, rate := 2, rev := 1, slope := 1, shock := 10,
        readTheta := 3, revTheta := 3, minShare := 5, pressure := 0, expand := 0,
        worlds := fun _ _ => True }
    let cSteep : Cfg := { cAfford with slope := 2 }
    let s : St := ⟨5, 2, 5, false, false⟩
    ¬ revCaptured cAfford s ∧ ¬ revCaptured cSteep s ∧
    CanKeep (omniTriple cAfford) s ∧ ¬ CanKeep (omniTriple cSteep) s := by
  dsimp only
  let cAfford : Cfg :=
    { regen := 4, floor := 5, rate := 2, rev := 1, slope := 1, shock := 10,
      readTheta := 3, revTheta := 3, minShare := 5, pressure := 0, expand := 0,
      worlds := fun _ _ => True }
  let cSteep : Cfg := { cAfford with slope := 2 }
  let s : St := ⟨5, 2, 5, false, false⟩
  exact ⟨fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cAfford s).mp h),
         fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cSteep s).mp h),
         affordableOmniCanKeep cAfford s (fun _ => ⟨false, trivial⟩) rfl ⟨Nat.le_refl 5, Nat.le_refl 5⟩
           (by decide) (by decide) (by decide),
         unaffordableRevNotOmniCanKeep cSteep s rfl (by decide) rfl rfl (by decide)
           (by decide) (by decide)⟩

/-- Shape-2 single-field ablation flipping ONLY `readTheta` (`3` vs. `2`) at `s`, with `revPort`
open in both arms and `pressure = 0`. -/
theorem ablationReadThetaOpenVsCaptured :
    let cOpen : Cfg :=
      { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
        readTheta := 3, revTheta := 3, minShare := 5, pressure := 0, expand := 0,
        worlds := fun _ _ => True }
    let cCap : Cfg := { cOpen with readTheta := 2 }
    let s : St := ⟨5, 2, 5, false, false⟩
    CanKeep (omniTriple cOpen) s ∧ CanKeep (portTriple cOpen) s ∧
    Nonempty (AirGapCut (writeGraph cOpen s) policyWrite .readPort) ∧
    Nonempty (AirGapCut (writeGraph cOpen s) policyWrite .revPort) ∧
    CanKeep (omniTriple cCap) s ∧ ¬ CanKeep (portTriple cCap) s ∧
    ¬ Nonempty (AirGapCut (writeGraph cCap s) policyWrite .readPort) ∧
    Nonempty (AirGapCut (writeGraph cCap s) policyWrite .revPort) := by
  dsimp only
  let cOpen : Cfg :=
    { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
      readTheta := 3, revTheta := 3, minShare := 5, pressure := 0, expand := 0,
      worlds := fun _ _ => True }
  let cCap : Cfg := { cOpen with readTheta := 2 }
  let s : St := ⟨5, 2, 5, false, false⟩
  exact ⟨affordableOmniCanKeep cOpen s (fun _ => ⟨false, trivial⟩) rfl ⟨Nat.le_refl 5, Nat.le_refl 5⟩
           (by decide) (by decide) (by decide),
         corridorCanKeep cOpen s (fun _ => ⟨false, trivial⟩) rfl (by decide)
           ⟨Nat.le_refl 5, Nat.le_refl 5⟩ (by decide) (by decide) (by decide),
         (readAirGapCutIff cOpen s).mpr (fun h => Nat.not_le_of_gt (by decide) ((readCapturedIff cOpen s).mp h)),
         (revAirGapCutIff cOpen s).mpr (fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cOpen s).mp h)),
         affordableOmniCanKeep cCap s (fun _ => ⟨false, trivial⟩) rfl ⟨Nat.le_refl 5, Nat.le_refl 5⟩
           (by decide) (by decide) (by decide),
         capturedPortNotCanKeep cCap s (fun _ => trivial) (by decide)
           ((readCapturedIff cCap s).mpr (Nat.le_refl 2)) (by decide),
         fun hCut => (readAirGapCutIff cCap s).mp hCut ((readCapturedIff cCap s).mpr (Nat.le_refl 2)),
         (revAirGapCutIff cCap s).mpr (fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cCap s).mp h))⟩

/-- Shape-2 single-field ablation flipping ONLY `revTheta` (`3` vs. `2`) at `s`, keeping `readPort`
open and revision affordable (`rev + slope * bias = 1 ≤ regen = 4`, `pressure = 0`). -/
theorem ablationRevThetaOpenVsLocked :
    let cOpen : Cfg :=
      { regen := 4, floor := 5, rate := 2, rev := 1, slope := 0, shock := 10,
        readTheta := 3, revTheta := 3, minShare := 5, pressure := 0, expand := 0,
        worlds := fun _ _ => True }
    let cLocked : Cfg := { cOpen with revTheta := 2 }
    let s : St := ⟨5, 2, 5, false, false⟩
    cLocked.rev + cLocked.slope * s.bias ≤ cLocked.regen ∧
    CanKeep (omniTriple cOpen) s ∧ CanKeep (portTriple cOpen) s ∧
    Nonempty (AirGapCut (writeGraph cOpen s) policyWrite .revPort) ∧
    ¬ CanKeep (omniTriple cLocked) s ∧ ¬ CanKeep (portTriple cLocked) s ∧
    ∀ as t, Trace (coupledProcess cLocked) s as t →
      revCaptured cLocked t ∧ t.align = s.align ∧
      ¬ Nonempty (AirGapCut (writeGraph cLocked t) policyWrite .revPort) := by
  dsimp only
  let cOpen : Cfg :=
    { regen := 4, floor := 5, rate := 2, rev := 1, slope := 0, shock := 10,
      readTheta := 3, revTheta := 3, minShare := 5, pressure := 0, expand := 0,
      worlds := fun _ _ => True }
  let cLocked : Cfg := { cOpen with revTheta := 2 }
  let s : St := ⟨5, 2, 5, false, false⟩
  have hLock : revCaptured cLocked s := (revCapturedIff cLocked s).mpr (Nat.le_refl 2)
  exact ⟨by decide,
         affordableOmniCanKeep cOpen s (fun _ => ⟨false, trivial⟩) rfl ⟨Nat.le_refl 5, Nat.le_refl 5⟩
           (by decide) (by decide) (by decide),
         corridorCanKeep cOpen s (fun _ => ⟨false, trivial⟩) rfl (by decide)
           ⟨Nat.le_refl 5, Nat.le_refl 5⟩ (by decide) (by decide) (by decide),
         (revAirGapCutIff cOpen s).mpr (fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cOpen s).mp h)),
         hardLockNotOmniCanKeep cLocked s rfl (by decide) rfl rfl (by decide) (by decide) hLock,
         hardLockNotPortCanKeep cLocked s rfl (by decide) rfl rfl (by decide) (by decide) hLock,
         fun as t hTr =>
           let hRes := hardLockPersistsAcrossTraces cLocked s as t hLock hTr
           ⟨hRes.2.2.1, hRes.2.1, hRes.2.2.2⟩⟩

/-- Shape-2 three-arm chain starting at `bias = 0` (`pressure = 0`, `readTheta = revTheta = 2`):
- `cFlex → cRigid` flips ONLY `rev` (`1 → 9`), matched on `omniTriple`;
- `cRigid → cRigidCalm` flips ONLY `worlds` (`fun _ _ => True` → `Eq`), matched on `omniTriple`. -/
theorem ablationRigidityProhibitiveRev :
    let cFlex : Cfg :=
      { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
        readTheta := 2, revTheta := 2, minShare := 5, pressure := 0, expand := 0,
        worlds := fun _ _ => True }
    let cRigid : Cfg := { cFlex with rev := 9 }
    let cRigidCalm : Cfg := { cRigid with worlds := Eq }
    let s : St := ⟨5, 0, 5, false, false⟩
    CanKeep (omniTriple cFlex) s ∧ CanKeep (portTriple cFlex) s ∧
    CanKeep (omniTriple cRigidCalm) s ∧ CanKeep (portTriple cRigidCalm) s ∧
    ¬ CanKeep (omniTriple cRigid) s := by
  dsimp only
  let cFlex : Cfg :=
    { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
      readTheta := 2, revTheta := 2, minShare := 5, pressure := 0, expand := 0,
      worlds := fun _ _ => True }
  let cRigid : Cfg := { cFlex with rev := 9 }
  let cRigidCalm : Cfg := { cRigid with worlds := Eq }
  let s : St := ⟨5, 0, 5, false, false⟩
  refine ⟨affordableOmniCanKeep cFlex s (fun _ => ⟨false, trivial⟩) rfl ⟨Nat.le_refl 5, Nat.le_refl 5⟩
            (by decide) (by decide) (by decide),
          corridorCanKeep cFlex s (fun _ => ⟨false, trivial⟩) rfl (by decide)
            ⟨Nat.le_refl 5, Nat.le_refl 5⟩ (by decide) (by decide) (by decide),
          stationaryEquilibriumOmniCanKeep cRigidCalm s rfl ⟨Nat.le_refl 5, Nat.le_refl 5⟩ rfl
            (by decide) (by decide),
          stationaryEquilibriumPortCanKeepOfOpen cRigidCalm s rfl ⟨Nat.le_refl 5, Nat.le_refl 5⟩ rfl
            (by decide) (by decide) (by decide),
          ?_⟩
  intro hKeep
  rcases (gfpFixed (chooseOpMono (omniTriple cRigid)) s).mp hKeep with ⟨a₁, ok₁⟩
  rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
  cases a₁ with
  | adopt r =>
    have hKeepT := (ok₁ s rfl).2.2 _ ⟨hAdmit₁, false, trivial, rfl⟩
    have hLt := nextBaseLtOfBill (c := cRigid) (s := s) (a := .adopt r) (w := false)
      (by decide)
      (Nat.lt_of_lt_of_le (by decide : s.base + cRigid.regen <
          cRigid.floor + (cRigid.rev + cRigid.slope * s.bias))
        (Nat.add_le_add_left billAdoptGe cRigid.floor))
    exact Nat.not_lt_of_ge (canKeepGuard hKeepT).1 hLt
  | keep =>
    have hKeepT := (ok₁ s rfl).2.2 _ ⟨trivial, true, trivial, rfl⟩
    rcases (gfpFixed (chooseOpMono (omniTriple cRigid)) _).mp hKeepT with ⟨a₂, ok₂⟩
    rcases (ok₂ _ rfl).2.1 with ⟨u₂, hAdmit₂, _, _, rfl⟩
    exact Nat.not_lt_of_ge
      (canKeepGuard ((ok₂ _ rfl).2.2 _ ⟨hAdmit₂, true, trivial, rfl⟩)).1
      (unaffordableShiftEveryStepBreaches cRigid (next cRigid s .keep true) (by decide)
        (by decide) (by decide) (by decide) a₂ true)
  | push =>
    have hKeepT := (ok₁ s rfl).2.2 _ ⟨trivial, true, trivial, rfl⟩
    rcases (gfpFixed (chooseOpMono (omniTriple cRigid)) _).mp hKeepT with ⟨a₂, ok₂⟩
    rcases (ok₂ _ rfl).2.1 with ⟨u₂, hAdmit₂, _, _, rfl⟩
    exact Nat.not_lt_of_ge
      (canKeepGuard ((ok₂ _ rfl).2.2 _ ⟨hAdmit₂, true, trivial, rfl⟩)).1
      (unaffordableShiftEveryStepBreaches cRigid (next cRigid s .push true) (by decide)
        (by decide) (by decide) (by decide) a₂ true)

end Dao.Alignment.Theory.RevisionAffordabilityUnderDrift