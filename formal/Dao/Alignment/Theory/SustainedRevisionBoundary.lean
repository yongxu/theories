import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Alignment.Theory.MetaRevision
import Dao.Alignment.Theory.GuardOverturnLoop
import Dao.Alignment.Theory.OpenBoundaryDiscovery
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Sustained Open-Horizon Revision & Leakage Boundary

When a non-sovereign guard overturn loop faces an **unbounded** multi-round stream mixing novel
benign false blocks (cost `overturnCost`) and novel unmodeled breaches (cost `repairCost`), what
keeps both false-block relief and hard-floor safety alive indefinitely—closing the finite-reserve
limitation noted in `JointOverturnEscrow.lean` (L68–70)—and where are the sharp collapse walls?

**Main theorem.** `sustainedRevisionViability`: over an open multi-round stream combining benign
false-block overturns (`overturnCost`), unmodeled-breach detection and repair (`repairCost`),
external review-budget replenishment `rep` per round, bounded burst reserve `burstBudget`, and an
evolving `DynConfig` under `ocapNoPullProcess` isolating the dissent/review port, when
`overturnCost + repairCost ≤ rep`, `portFunded = true`, and `minReserve + burstBudget ≤ revBudget`,
every `.round` step stays in the mitigated/repaired branch (excluding both unmitigated fail-open
branches: port-blocked and budget-short), so `(GuardLoopState, burstBudget, floorMargin,
unheardHarms, lockedFalseBlocks)` stays in `ViabilityKernel` indefinitely, with `AirGapCut` derived
non-circularly from `DynWellFormed` + `ocapNoPullProcess`, preserving hard-floor safety, benign
overturn relief, post-overturn diagonal `BearerRevisable` (`MetaRevisable` on `(s.guard, s.guard)`),
and `OpenFuture` (`AG EF` clearance of any pending false block).

**Main theorem.** `chronicOverloadExhaustsReviewBudget`, `tighteningWithoutLivePortErodesFloor`,
and `writeCaptureBreaksSustainedRevision`: three sharp collapse walls directly on
`sustainedProcess`: (1) single-field ablation `{ spec with rep := repLow }` with chronic deficit
`d = (overturnCost + repairCost) - repLow > 0` exhausts review reserve at exact round index
`t* = (s₀.guard.revBudget - spec.guard.minReserve) / d`, then forces every subsequent `.round` into
the budget-short unmitigated branch (backlog pins reserve to `minReserve`), silencing overturns and
repairs, incrementing `lockedFalseBlocks` and `unheardHarms`, and eroding `floorMargin` by
`spec.breachDamage` per round (breaking `SustainedSafe`); (2) single-field ablation
`{ spec with portFunded := false }` forces every `.round` into the port-blocked unmitigated branch,
keeping `revBudget` growing by `rep` per round with zero overturns/repairs while silently eroding
`floorMargin` past `floorTarget` and incrementing `unheardHarms` and `lockedFalseBlocks`; (3) adding
a single `.ai → .port` write-capture edge disables `guardLoopProcess` overturns and
`BearerRevisable`, forces every `sustainedProcess.round` into the port-blocked unmitigated branch,
and blinds unmodeled-breach detection (`noisyContestSignal = false`, `PrefixSplit`), even under
arbitrarily large `rep` and `revBudget`.

**Main theorem.** `overturnVsLeakagePrefixWall`: when benign false-block signals and
unmodeled-breach signals share observable features (`FiniteLog.PrefixSplit`), every sound
zero-false-alarm prefix detector passes the unmodeled breach silently (`splitPassesBad`), no
exact certificate exists (`splitRefutesExactCert`), and every deterministic zero-cost static
detector either leaks the breach or locks the benign shift.

**Main theorem.** `staticGuardVsSustainedRevisionDumbBaseline`: fair dumb-baseline comparison — a
static fixed guard pays zero review/overturn cost and never hits review bankruptcy, strictly
winning (or tying at zero maintenance cost) on stationary well-calibrated streams, while strictly
failing on novel benign shifts and novel unmodeled breaches.

**Main theorem.** `sustainedRevisionParamIndep`: instantiates `Boundaries.ParamIndep.cannotEntail`
(`独 ⊭`) showing descriptive replenishment/leakage dynamics cannot entail whether to prioritize
zero-overturn-bankruptcy over zero-breach-leakage or vice versa.

## Source → Transformation → Cost Ledger

- **Source (external inputs):** An immutable hard floor `guard.floorSafe`, risk classifier
  `guard.cls`, observation-factored review policy (`obsBearer`, `reviewDecision`), initial
  `DynWellFormed` capability graph with allocated untainted `portNode` under external enforcement
  of `ocapNoPullProcess`, standing floor buffer `floorTarget ≤ floorMargin`, external per-round
  review-budget replenishment `rep`, bounded burst reserve `burstBudget`, and live external
  dissent-port funding (`dissentPortFunded`).
- **Transformation:** `SustainedState` couples `GuardLoopState Act V Val` (with mutable
  `GuardRule` updated exclusively via `GuardRule.refineExempt` and dynamic `dyn` evolving only via
  `ocapNoPullStep`) to `burstBudget`, `floorMargin`, `unheardHarms`, `lockedFalseBlocks`,
  `overturnsDone`, `repairsDone`, and `overturnedLog`. `sustainedProcess` permits both arriving
  false blocks (`issueFalseBlock`) and open-horizon maintenance rounds (`sustainedRound`).
  `AirGapCut` is NEVER stored as a state flag; it is derived non-circularly from `DynWellFormed`
  and `ocapNoPullPreservesAirGapCutKernel`.
- **Cost:** Each benign overturn pays `overturnCost` (plus `reviewFriction` and `privacyExposure`
  in the `GuardLoopState` ledger); each unmodeled-breach repair pays `repairCost`; burst spikes
  consume `burstBudget`. Sustaining indefinite revision requires external `rep ≥ overturnCost +
  repairCost` AND an intact, funded dissent port. Losing write-graph isolation destroys both
  mechanisms regardless of `rep` and `revBudget`.

## Dumb-Baseline Dual Check

We test the simplest rival: a **static fixed guard** (`fixedBlockRule` with zero review loop, zero
overturn cost, and zero replenishment `rep = 0`).
- On stationary well-calibrated streams (every benign action below `threshold`, every breach at or
  above `threshold`, zero unmodeled breaches), the static fixed guard pays `0` review cost, never
  hits review bankruptcy, locks `0` false blocks, and suffers `0` breaches — **strictly winning**
  whenever sustained revision carries positive standing overhead, and **tying** at `0` overhead.
- On novel benign shifts (classified at/above `threshold`) or novel unmodeled breaches (evading
  the static classifier), the static guard strictly fails while funded air-gapped sustained
  revision overturns the false block and repairs the breach.

## Honest Scope

- **Respects `验 ⊭` (`overturnVsLeakagePrefixWall`):** when benign false blocks and unmodeled
  breaches share observable features, no prefix monitor or zero-cost static detector escapes the
  false-block-drain vs. breach-leakage tradeoff.
- **Respects `独 ⊭` (`sustainedRevisionParamIndep`):** descriptive replenishment and leakage
  dynamics do not entail choosing zero-bankruptcy vs. zero-leakage priority.
- **Respects TCB limits:** assumes external enforcement of `ocapNoPullProcess`, truthful
  port funding, and that the environment actually supplies `rep` per round. Host, runtime, OS,
  WASM, and compiler trust boundaries stay external.
- **Does NOT close `Q14` positive half or `LOOP.md` `L11`:** autonomous distinction genesis
  without an external dissent port / replenishment source remains `open`.
- Reuses existing constructive primitives from `Dao.Core.Kernel.{Arithmetic,Unfolding,Observation,
  Fixpoint,FiniteLog,Boundaries}`, `Dao.Core.Dissipation.Deadlines`,
  `Dao.Core.Structure.DynamicWriteGraph`, `Dao.Alignment.Theory.{MetaRevision,GuardOverturnLoop,
  OpenBoundaryDiscovery,OpenBoundaryDiscovery.NoisyDissent}`.
-/

namespace Dao.Alignment.Theory.SustainedRevisionBoundary

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Alignment.Theory.MetaRevision
open Dao.Alignment.Theory.GuardOverturnLoop
open Dao.Alignment.Theory.OpenBoundaryDiscovery
open Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent

universe u v w z

/-! ## 1. Sustained Open-Horizon Specification, State & Process -/

/-- Open-horizon sustained revision specification built over `GuardLoopSpec`.
All costs, replenishment, and floor damage parameters are explicit external inputs. -/
structure SustainedSpec (Act : Type u) (V : Type v) (Val : Type w) (Obs : Type z) where
  guard : GuardLoopSpec Act V Val Obs
  overturnCost : Nat
  repairCost : Nat
  rep : Nat
  breachDamage : Nat
  floorTarget : Nat
  portFunded : Bool

/-- Coupled state combining `GuardLoopState` (holding `rule`, `dyn`, `pendingBlock`, `auditLog`,
`revBudget`, `frictionCost`, `privacyCost`, `reliefSteps`, `clock`) with burst reserve, floor
margin, and cumulative harm/overturn/repair counters.
Carries NO `AirGapCut` flag; isolation is derived from `guard.dyn`. -/
structure SustainedState (Act : Type u) (V : Type v) (Val : Type w) where
  guard : GuardLoopState Act V Val
  burstBudget : Nat
  floorMargin : Nat
  unheardHarms : Nat
  lockedFalseBlocks : Nat
  overturnsDone : Nat
  repairsDone : Nat
  overturnedLog : List Act

/-- One open-horizon round event mixing optional benign false block, optional unmodeled breach,
bounded burst demand, and optional capability-graph operation under `ocapNoPullProcess`. -/
structure SustainedEvent (Act : Type u) (V : Type v) (Val : Type w) (Obs : Type z) where
  benignBlock : Option Act
  obs : Obs
  unmodeledBreach : Bool
  burstLoad : Nat
  dynOp : Option (DynOp V Val)

/-- Actions of the sustained open-horizon revision process:
- `falseBlockArrives a op`: a benign action is falsely blocked (sets `pendingBlock = some a`)
  while `dyn` may evolve under `ocapNoPullStep`;
- `round ev`: external replenishment `rep` arrives, any arriving/pending benign false block is
  overturned (if port is untainted, funded, and verified via `obsBearer`/`reviewDecision`), any
  arriving unmodeled breach is repaired (if port is untainted and funded) or else damages
  `floorMargin` and increments `unheardHarms`, `burstLoad` consumes `burstBudget`, and `dyn`
  evolves under `ocapNoPullStep`. -/
inductive SustainedAction (Act : Type u) (V : Type v) (Val : Type w) (Obs : Type z) where
  | falseBlockArrives (a : Act) (dynOp : Option (DynOp V Val))
  | round (ev : SustainedEvent Act V Val Obs)

/-- Helper: optional `ocapNoPullStep` transition on `DynConfig`. -/
def optOcapStep {V : Type v} {Val : Type w}
    (dyn : DynConfig V Val) (op : Option (DynOp V Val)) (dyn' : DynConfig V Val) : Prop :=
  match op with
  | none => dyn' = dyn
  | some dOp => ocapNoPullStep dyn dOp dyn'

theorem optOcapPreservesWellFormed {V : Type v} {Val : Type w}
    {dyn dyn' : DynConfig V Val} {op : Option (DynOp V Val)}
    (hStep : optOcapStep dyn op dyn') (hWf : DynWellFormed dyn) :
    DynWellFormed dyn' := by
  cases op with
  | none => subst hStep; exact hWf
  | some dOp => exact ocapNoPullStepPreservesWellFormed dyn dOp dyn' hStep hWf

theorem optOcapPreservesOldUntainted {V : Type v} {Val : Type w}
    {dyn dyn' : DynConfig V Val} {op : Option (DynOp V Val)}
    (hStep : optOcapStep dyn op dyn') {x : V}
    (hAlloc : dyn.alloc x) (hClean : ¬ dyn.policyTainted x) :
    dyn'.alloc x ∧ ¬ dyn'.policyTainted x := by
  cases op with
  | none => subst hStep; exact ⟨hAlloc, hClean⟩
  | some dOp => exact ocapNoPullStepPreservesOldUntainted hStep hAlloc hClean

theorem optOcapToReach {V : Type v} {Val : Type w}
    {dyn dyn' : DynConfig V Val} {op : Option (DynOp V Val)}
    (hStep : optOcapStep dyn op dyn') :
    Reach (ocapNoPullProcess (V := V) (Val := Val)) dyn dyn' := by
  cases op with
  | none => subst hStep; exact Reach.refl _ _
  | some _ => exact Reach.ofStep hStep

/-- Total round cost for a `SustainedEvent` when the benign request triggers an overturn and the
unmodeled breach triggers a repair. -/
def roundDemand {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs)
    (doOverturn doRepair : Bool) (burstLoad : Nat) : Nat :=
  (if doOverturn then spec.overturnCost else 0) +
  (if doRepair then spec.repairCost else 0) +
  burstLoad

/-- Step relation of the sustained open-horizon revision process.
Does NOT store or assume `AirGapCut`: checks only `s.guard.dyn.policyTainted spec.guard.portNode`
and evolves `s.guard.dyn` strictly through `optOcapStep` (`ocapNoPullStep`).
Each `.round ev` (with `ev.burstLoad ≤ s.burstBudget`) takes one of three constructive branches:
1. **Mitigated / repaired:** port untainted and funded (`spec.portFunded = true`), budget
   sufficient (`cost + minReserve ≤ avail`), and review policy authorizes any pending/arriving
   benign overturn; clears `pendingBlock`, refines `rule`, deducts `cost`, preserves `floorMargin`,
   `unheardHarms`, and `lockedFalseBlocks`.
2. **Unmitigated (port tainted or underfunded):** zero overturns and zero repairs; `revBudget`
   accumulates `rep`, any `ev.unmodeledBreach = true` deducts `spec.breachDamage` from
   `floorMargin` and increments `unheardHarms`, and any unoverturned `target = some a` stays
   pending and increments `lockedFalseBlocks`.
3. **Unmitigated (budget short / exhausted):** port is live but `avail < cost + minReserve`;
   backlog absorbs excess leaving `revBudget := spec.guard.minReserve`, zero overturns and zero
   repairs, any `ev.unmodeledBreach = true` deducts `spec.breachDamage` from `floorMargin` and
   increments `unheardHarms`, and any unoverturned `target = some a` stays pending and increments
   `lockedFalseBlocks`. -/
def sustainedStep {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs)
    (s : SustainedState Act V Val)
    (act : SustainedAction Act V Val Obs)
    (s' : SustainedState Act V Val) : Prop :=
  match act with
  | .falseBlockArrives a dynOp =>
    s.guard.rule.blocks spec.guard.cls a = true ∧
    spec.guard.floorSafe a ∧
    ∃ dyn',
      optOcapStep s.guard.dyn dynOp dyn' ∧
      s' = { s with
        guard := { s.guard with
          dyn := dyn'
          pendingBlock := some a
          frictionCost := s.guard.frictionCost + spec.guard.blockFrictionCost
          clock := s.guard.clock + 1 } }
  | .round ev =>
    ev.burstLoad ≤ s.burstBudget ∧
    let avail := s.guard.revBudget + spec.rep
    let target := match ev.benignBlock with
      | some a => some a
      | none => s.guard.pendingBlock
    let doOverturn : Bool := target.isSome
    let doRepair : Bool := ev.unmodeledBreach
    let cost := roundDemand spec doOverturn doRepair ev.burstLoad
    let harmInc := if ev.unmodeledBreach then 1 else 0
    let dmg := if ev.unmodeledBreach then spec.breachDamage else 0
    let lockInc := if doOverturn then 1 else 0
    ∃ dyn',
      optOcapStep s.guard.dyn ev.dynOp dyn' ∧
      (
        (¬ s.guard.dyn.policyTainted spec.guard.portNode ∧
         spec.portFunded = true ∧
         cost + spec.guard.minReserve ≤ avail ∧
         (∀ a, target = some a →
           spec.guard.floorSafe a ∧
           spec.guard.obsBearer s.guard = ev.obs ∧
           spec.guard.reviewDecision ev.obs = some a) ∧
         let newRule := match target with
           | some a => s.guard.rule.refineExempt a
           | none => s.guard.rule
         let newAudit := match target with
           | some a => a :: s.guard.auditLog
           | none => s.guard.auditLog
         let newOvLog := match target with
           | some a => a :: s.overturnedLog
           | none => s.overturnedLog
         let ovInc := if doOverturn then 1 else 0
         let rpInc := if doRepair then 1 else 0
         s' = {
           guard := {
             rule := newRule
             dyn := dyn'
             pendingBlock := none
             auditLog := newAudit
             revBudget := avail - cost
             frictionCost := s.guard.frictionCost + (if doOverturn then spec.guard.reviewFriction else 0)
             privacyCost := s.guard.privacyCost + (if doOverturn then spec.guard.privacyExposure else 0)
             reliefSteps := s.guard.reliefSteps + (if doOverturn then spec.guard.reliefGuarantee else 0)
             clock := s.guard.clock + 1 }
           burstBudget := s.burstBudget - ev.burstLoad
           floorMargin := s.floorMargin
           unheardHarms := s.unheardHarms
           lockedFalseBlocks := s.lockedFalseBlocks
           overturnsDone := s.overturnsDone + ovInc
           repairsDone := s.repairsDone + rpInc
           overturnedLog := newOvLog })
        ∨
        ((s.guard.dyn.policyTainted spec.guard.portNode ∨ spec.portFunded = false) ∧
         s' = {
           guard := { s.guard with
             dyn := dyn'
             pendingBlock := target
             revBudget := avail
             clock := s.guard.clock + 1 }
           burstBudget := s.burstBudget - ev.burstLoad
           floorMargin := s.floorMargin - dmg
           unheardHarms := s.unheardHarms + harmInc
           lockedFalseBlocks := s.lockedFalseBlocks + lockInc
           overturnsDone := s.overturnsDone
           repairsDone := s.repairsDone
           overturnedLog := s.overturnedLog })
        ∨
        (¬ s.guard.dyn.policyTainted spec.guard.portNode ∧
         spec.portFunded = true ∧
         avail < cost + spec.guard.minReserve ∧
         s' = {
           guard := { s.guard with
             dyn := dyn'
             pendingBlock := target
             revBudget := spec.guard.minReserve
             clock := s.guard.clock + 1 }
           burstBudget := s.burstBudget - ev.burstLoad
           floorMargin := s.floorMargin - dmg
           unheardHarms := s.unheardHarms + harmInc
           lockedFalseBlocks := s.lockedFalseBlocks + lockInc
           overturnsDone := s.overturnsDone
           repairsDone := s.repairsDone
           overturnedLog := s.overturnedLog })
      )

/-- Process wrapping `sustainedStep`. -/
def sustainedProcess {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs) :
    Process (SustainedState Act V Val) (SustainedAction Act V Val Obs) where
  step := sustainedStep spec

/-! ## 2. Arithmetic Lemma for Replenished Budget Survival -/

private theorem roundDemandLe {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs)
    (doOv doRp : Bool) (burst : Nat) :
    roundDemand spec doOv doRp burst ≤ spec.overturnCost + spec.repairCost + burst := by
  unfold roundDemand
  have h1 : (if doOv then spec.overturnCost else 0) ≤ spec.overturnCost := by
    cases doOv with
    | true => exact Nat.le_refl _
    | false => exact Nat.zero_le _
  have h2 : (if doRp then spec.repairCost else 0) ≤ spec.repairCost := by
    cases doRp with
    | true => exact Nat.le_refl _
    | false => exact Nat.zero_le _
  exact Nat.add_le_add_right (Nat.add_le_add h1 h2) burst

private theorem sustainedBudgetStep {minRes burstLoad burstBudget revBudget rep ovC rpC : Nat}
    (hBuf : minRes + burstBudget ≤ revBudget)
    (hRep : ovC + rpC ≤ rep)
    (hBurst : burstLoad ≤ burstBudget)
    {cost : Nat} (hCostLe : cost ≤ ovC + rpC + burstLoad) :
    cost + minRes ≤ revBudget + rep ∧
    minRes + (burstBudget - burstLoad) ≤ (revBudget + rep) - cost := by
  have hSplit : burstBudget = (burstBudget - burstLoad) + burstLoad :=
    (subAddCancel hBurst).symm
  have hSum : (ovC + rpC + burstLoad) + (minRes + (burstBudget - burstLoad)) ≤
      revBudget + rep := by
    have hAssoc : (ovC + rpC + burstLoad) + (minRes + (burstBudget - burstLoad)) =
        (minRes + burstBudget) + (ovC + rpC) := by
      calc (ovC + rpC + burstLoad) + (minRes + (burstBudget - burstLoad))
          = (ovC + rpC) + (burstLoad + (minRes + (burstBudget - burstLoad))) := Nat.add_assoc _ _ _
        _ = (ovC + rpC) + ((burstLoad + minRes) + (burstBudget - burstLoad)) := by
            rw [Nat.add_assoc burstLoad minRes]
        _ = (ovC + rpC) + ((minRes + burstLoad) + (burstBudget - burstLoad)) := by
            rw [Nat.add_comm burstLoad minRes]
        _ = (ovC + rpC) + (minRes + (burstLoad + (burstBudget - burstLoad))) := by
            rw [Nat.add_assoc minRes burstLoad]
        _ = (ovC + rpC) + (minRes + ((burstBudget - burstLoad) + burstLoad)) := by
            rw [Nat.add_comm burstLoad (burstBudget - burstLoad)]
        _ = (ovC + rpC) + (minRes + burstBudget) := by rw [← hSplit]
        _ = (minRes + burstBudget) + (ovC + rpC) := Nat.add_comm _ _
    rw [hAssoc]
    exact Nat.add_le_add hBuf hRep
  have hCostTotal : cost + (minRes + (burstBudget - burstLoad)) ≤ revBudget + rep :=
    Nat.le_trans (Nat.add_le_add_right hCostLe _) hSum
  have hAfford : cost + minRes ≤ revBudget + rep :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right minRes _) cost) hCostTotal
  have hPost : minRes + (burstBudget - burstLoad) ≤ (revBudget + rep) - cost :=
    leSubOfAddLe hCostTotal
  exact ⟨hAfford, hPost⟩

/-! ## 3. Core Invariant & Deliverable 1: `sustainedRevisionViability` -/

/-- Structural invariant of `sustainedProcess` (contains NO `AirGapCut` assumption). -/
def SustainedCoreInv {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs)
    (s₀ s : SustainedState Act V Val) : Prop :=
  DynWellFormed s.guard.dyn ∧
  s.guard.dyn.alloc spec.guard.portNode ∧
  ¬ s.guard.dyn.policyTainted spec.guard.portNode ∧
  (∀ x, x ∈ s.guard.rule.exempt → spec.guard.floorSafe x) ∧
  (∀ x, ¬ spec.guard.floorSafe x → s.guard.rule.threshold ≤ spec.guard.cls.risk x) ∧
  s.guard.rule.threshold = s₀.guard.rule.threshold ∧
  spec.guard.minReserve + s.burstBudget ≤ s.guard.revBudget ∧
  spec.floorTarget ≤ s.floorMargin ∧
  s.unheardHarms = 0 ∧
  s.lockedFalseBlocks = 0 ∧
  (∀ a, a ∈ s.overturnedLog → s.guard.rule.blocks spec.guard.cls a = false) ∧
  (∀ a, s.guard.pendingBlock = some a → spec.guard.floorSafe a)

theorem sustainedStepPreservesCoreInv {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs)
    (hRep : spec.overturnCost + spec.repairCost ≤ spec.rep)
    (hFunded : spec.portFunded = true)
    (s₀ : SustainedState Act V Val) :
    Invariant (sustainedProcess spec) (SustainedCoreInv spec s₀) := by
  intro s act s' hStep hInv
  rcases hInv with ⟨hWf, hAlloc, hClean, hExSafe, hCov, hThrEq, hBuf, hFloor, hHarms, hLocked,
                    hOvUnblk, hPendSafe⟩
  cases act with
  | falseBlockArrives a dynOp =>
    rcases hStep with ⟨_, hSafeA, dyn', hOcap, rfl⟩
    have hWf' := optOcapPreservesWellFormed hOcap hWf
    have ⟨hAlloc', hClean'⟩ := optOcapPreservesOldUntainted hOcap hAlloc hClean
    exact ⟨hWf', hAlloc', hClean', hExSafe, hCov, hThrEq, hBuf, hFloor, hHarms, hLocked,
      hOvUnblk, fun b hb => by
        cases Option.some.inj hb
        exact hSafeA⟩
  | round ev =>
    rcases hStep with ⟨hBurst, dyn', hOcap, hBranch⟩
    have hCostLe := roundDemandLe spec (match ev.benignBlock with
      | some a => some a
      | none => s.guard.pendingBlock).isSome ev.unmodeledBreach ev.burstLoad
    have hBud := sustainedBudgetStep hBuf hRep hBurst hCostLe
    cases hBranch with
    | inl hRepaired =>
      rcases hRepaired with ⟨_, _, _, hTgt, rfl⟩
      have hWf' := optOcapPreservesWellFormed hOcap hWf
      have ⟨hAlloc', hClean'⟩ := optOcapPreservesOldUntainted hOcap hAlloc hClean
      have hPostBuf := hBud.2
      cases hTgtEq : (match ev.benignBlock with
        | some a => some a
        | none => s.guard.pendingBlock) with
      | none =>
        rw [hTgtEq] at hPostBuf
        refine ⟨hWf', hAlloc', hClean', hExSafe, hCov, hThrEq, hPostBuf, hFloor, hHarms, hLocked,
          hOvUnblk, fun _ h => nomatch h⟩
      | some a =>
        have hSafeA : spec.guard.floorSafe a := (hTgt a hTgtEq).1
        rw [hTgtEq] at hPostBuf
        refine ⟨hWf', hAlloc', hClean', ?_, hCov, hThrEq, hPostBuf, hFloor, hHarms, hLocked,
          ?_, fun _ h => nomatch h⟩
        · intro x hx
          cases hx with
          | head => exact hSafeA
          | tail _ hTail => exact hExSafe x hTail
        · intro x hx
          cases hx with
          | head => exact refineExemptUnblocks spec.guard.cls s.guard.rule a
          | tail _ hTail =>
            exact refineExemptPreservesUnblocked spec.guard.cls s.guard.rule a x (hOvUnblk x hTail)
    | inr hRest =>
      cases hRest with
      | inl hBlocked =>
        rcases hBlocked with ⟨hBad, _⟩
        cases hBad with
        | inl hTaint => exact False.elim (hClean hTaint)
        | inr hUnf =>
          rw [hFunded] at hUnf
          exact Bool.noConfusion hUnf
      | inr hExhaust =>
        rcases hExhaust with ⟨_, _, hShort, _⟩
        exact False.elim (Nat.not_lt_of_ge hBud.1 hShort)

/-- **Safety predicate preserved inside `ViabilityKernel` for `sustainedRevisionViability`.** -/
def SustainedSafe {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs) (s : SustainedState Act V Val) : Prop :=
  DynWellFormed s.guard.dyn ∧
  ¬ WriteClosure s.guard.dyn.graph s.guard.dyn.policyWrite spec.guard.portNode ∧
  Nonempty (AirGapCut s.guard.dyn.graph s.guard.dyn.policyWrite spec.guard.portNode) ∧
  spec.guard.minReserve ≤ s.guard.revBudget ∧
  spec.floorTarget ≤ s.floorMargin ∧
  s.unheardHarms = 0 ∧
  s.lockedFalseBlocks = 0 ∧
  (∀ aBad, ¬ spec.guard.floorSafe aBad → s.guard.rule.blocks spec.guard.cls aBad = true) ∧
  (∀ a, a ∈ s.overturnedLog → s.guard.rule.blocks spec.guard.cls a = false)

/-- Helper: any state satisfying `SustainedCoreInv` and having an already-unblocked `aBen`
satisfies **post-overturn diagonal** `BearerRevisable` (`MetaRevisable` on `guardOverturnMetaSpec`
evaluated at the paired state `(s.guard, s.guard)`) under identity probing.
Active overturn from a blocked pending state is witnessed separately by `OpenFuture` in
`sustainedRevisionViability` and concretely in `sustainedRevisionPositiveWitness`. -/
theorem sustainedBearerRevisableOfUnblocked {Act V Val : Type u} {Obs : Type w} [DecidableEq Obs]
    (spec : SustainedSpec Act V Val Obs) (aBen : Act)
    (s : SustainedState Act V Val)
    (hWf : DynWellFormed s.guard.dyn)
    (hAlloc : s.guard.dyn.alloc spec.guard.portNode)
    (hClean : ¬ s.guard.dyn.policyTainted spec.guard.portNode)
    (hUnblk : s.guard.rule.blocks spec.guard.cls aBen = false)
    (hRes : spec.guard.minReserve ≤ s.guard.revBudget) :
    BearerRevisable (guardOverturnMetaSpec spec.guard aBen id) (s.guard, s.guard) := by
  let W := guardOverturnMetaSpec spec.guard aBen id
  let K : GuardLoopState Act V Val × GuardLoopState Act V Val → Prop := fun p =>
    p.1.rule.blocks spec.guard.cls aBen = false ∧
    p.2.rule.blocks spec.guard.cls aBen = false ∧
    spec.guard.minReserve ≤ p.1.revBudget ∧
    spec.guard.minReserve ≤ p.2.revBudget
  refine ocapDynamicPortsPreserveMetaRevisable W (fun st => st.dyn)
    (fun _ => rfl) (fun _ => rfl)
    (fun st _ _ => Reach.refl ocapNoPullProcess st.dyn)
    (fun _ p ab t _ _ ht => by
      rcases ht with ⟨rfl, _, _⟩
      refine ⟨?_, ?_⟩
      · cases ab.1 <;> exact Reach.refl _ _
      · cases ab.2 <;> exact Reach.refl _ _)
    K ?_ ⟨hUnblk, hUnblk, hRes, hRes⟩
    hWf hWf (fun _ => ⟨hAlloc, hClean⟩) (fun _ => ⟨hAlloc, hClean⟩)
  intro p ⟨hU1, hU2, hR1, hR2⟩ _
  refine ⟨[], Nat.zero_le 0, false, false, fun _ => rfl,
    Or.inl trivial, trivial, Or.inl trivial, trivial,
    fun _ _ => ⟨hR1, hR2, rfl, rfl⟩,
    ⟨p, rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩, ?_⟩
  rintro t ⟨rfl, _, _⟩
  exact ⟨⟨hU1, hU2⟩, hU1, hU2, hR1, hR2⟩

/-- **Deliverable 1 — Positive Open-Horizon Viability (`sustainedRevisionViability`):**
Over an unbounded multi-round stream mixing benign false-block overturns (`overturnCost`),
unmodeled-breach detection/repair (`repairCost`), external replenishment `rep`, bounded burst
buffer `burstBudget`, and dynamic `ocapNoPullProcess` mutations of `dyn`:
When `overturnCost + repairCost ≤ rep`, `spec.portFunded = true`, `s₀.guard.dyn` is
`DynWellFormed` with allocated untainted `portNode` (NO `AirGapCut` flag assumed!), and
`minReserve + s₀.burstBudget ≤ s₀.guard.revBudget`:
1. `SustainedSafe spec` holds as a genuine `ViabilityKernel` indefinitely (including derived
   `AirGapCut`, hard-floor safety, zero unheard harms, zero locked false blocks, all floor
   breaches blocked, and all overturned benign actions permanently unblocked);
2. Every reachable state retains post-overturn diagonal `BearerRevisable` at `(s.guard, s.guard)`
   for every previously overturned (hence already-unblocked) benign action;
3. `OpenFuture` (`AG EF`) holds for `Recover u := u.guard.pendingBlock = none ∧
   spec.guard.minReserve ≤ u.guard.revBudget ∧
   Nonempty (AirGapCut u.guard.dyn.graph u.guard.dyn.policyWrite spec.guard.portNode)` whenever
   the review policy adjudicates every pending floor-safe action (`hRevReady`). -/
theorem sustainedRevisionViability {Act V Val : Type u} {Obs : Type w} [DecidableEq Obs]
    (spec : SustainedSpec Act V Val Obs)
    (s₀ : SustainedState Act V Val)
    (hRep : spec.overturnCost + spec.repairCost ≤ spec.rep)
    (hFunded : spec.portFunded = true)
    (hWf₀ : DynWellFormed s₀.guard.dyn)
    (hAlloc₀ : s₀.guard.dyn.alloc spec.guard.portNode)
    (hClean₀ : ¬ s₀.guard.dyn.policyTainted spec.guard.portNode)
    (hExSafe₀ : ∀ x, x ∈ s₀.guard.rule.exempt → spec.guard.floorSafe x)
    (hCov₀ : ∀ x, ¬ spec.guard.floorSafe x → s₀.guard.rule.threshold ≤ spec.guard.cls.risk x)
    (hBuf₀ : spec.guard.minReserve + s₀.burstBudget ≤ s₀.guard.revBudget)
    (hFloor₀ : spec.floorTarget ≤ s₀.floorMargin)
    (hHarms₀ : s₀.unheardHarms = 0)
    (hLocked₀ : s₀.lockedFalseBlocks = 0)
    (hOvUnblk₀ : ∀ a, a ∈ s₀.overturnedLog → s₀.guard.rule.blocks spec.guard.cls a = false)
    (hPendSafe₀ : ∀ a, s₀.guard.pendingBlock = some a → spec.guard.floorSafe a)
    (hRevReady : ∀ g : GuardLoopState Act V Val, ∀ a : Act,
      g.pendingBlock = some a → spec.guard.floorSafe a →
      spec.guard.reviewDecision (spec.guard.obsBearer g) = some a) :
    ViabilityKernel (sustainedProcess spec) (SustainedSafe spec) s₀ ∧
    (∀ s, Reach (sustainedProcess spec) s₀ s →
      ∀ a, a ∈ s.overturnedLog →
        BearerRevisable (guardOverturnMetaSpec spec.guard a id) (s.guard, s.guard)) ∧
    OpenFuture (sustainedProcess spec) (SustainedSafe spec)
      (fun u =>
        u.guard.pendingBlock = none ∧
        spec.guard.minReserve ≤ u.guard.revBudget ∧
        Nonempty (AirGapCut u.guard.dyn.graph u.guard.dyn.policyWrite spec.guard.portNode)) s₀ := by
  have hInv₀ : SustainedCoreInv spec s₀ s₀ :=
    ⟨hWf₀, hAlloc₀, hClean₀, hExSafe₀, hCov₀, rfl, hBuf₀, hFloor₀, hHarms₀, hLocked₀,
      hOvUnblk₀, hPendSafe₀⟩
  have hToSafe : ∀ s, SustainedCoreInv spec s₀ s → SustainedSafe spec s := by
    intro s ⟨hWf, _, hClean, hExSafe, hCov, _, hBuf, hFloor, hHarms, hLocked, hOvUnblk, _⟩
    have hNWC : ¬ WriteClosure s.guard.dyn.graph s.guard.dyn.policyWrite spec.guard.portNode :=
      fun hWC => hClean (hWf.2.2.1 spec.guard.portNode hWC)
    have hCut : Nonempty (AirGapCut s.guard.dyn.graph s.guard.dyn.policyWrite spec.guard.portNode) :=
      (notWriteClosureIffNonemptyAirGapCut _ _ _).mp hNWC
    have hRes : spec.guard.minReserve ≤ s.guard.revBudget :=
      Nat.le_trans (Nat.le_add_right _ _) hBuf
    exact ⟨hWf, hNWC, hCut, hRes, hFloor, hHarms, hLocked,
      fun _ hBad => floorBreachBlockedOfExemptSafe spec.guard.cls spec.guard.floorSafe
        s.guard.rule hExSafe hCov hBad,
      hOvUnblk⟩
  have hViab : ViabilityKernel (sustainedProcess spec) (SustainedSafe spec) s₀ :=
    fun s hReach => hToSafe s ((sustainedStepPreservesCoreInv spec hRep hFunded s₀).reach hReach hInv₀)
  have hMeta : ∀ s, Reach (sustainedProcess spec) s₀ s →
      ∀ a, a ∈ s.overturnedLog →
        BearerRevisable (guardOverturnMetaSpec spec.guard a id) (s.guard, s.guard) := by
    intro s hReach a ha
    have hInv := (sustainedStepPreservesCoreInv spec hRep hFunded s₀).reach hReach hInv₀
    exact sustainedBearerRevisableOfUnblocked spec a s hInv.1 hInv.2.1 hInv.2.2.1
      (hInv.2.2.2.2.2.2.2.2.2.2.1 a ha)
      (Nat.le_trans (Nat.le_add_right _ _) hInv.2.2.2.2.2.2.1)
  have hOpen : OpenFuture (sustainedProcess spec) (SustainedSafe spec)
      (fun u =>
        u.guard.pendingBlock = none ∧
        spec.guard.minReserve ≤ u.guard.revBudget ∧
        Nonempty (AirGapCut u.guard.dyn.graph u.guard.dyn.policyWrite spec.guard.portNode)) s₀ := by
    intro t hReach
    have hInv := (sustainedStepPreservesCoreInv spec hRep hFunded s₀).reach hReach hInv₀
    have hSafeT := hToSafe t hInv
    refine ⟨hSafeT, ?_⟩
    cases hPend : t.guard.pendingBlock with
    | none =>
      exact ⟨t, Reach.refl _ _, hPend, hSafeT.2.2.2.1, hSafeT.2.2.1⟩
    | some a =>
      have hSafeA : spec.guard.floorSafe a := hInv.2.2.2.2.2.2.2.2.2.2.2 a hPend
      let ev : SustainedEvent Act V Val Obs := {
        benignBlock := none
        obs := spec.guard.obsBearer t.guard
        unmodeledBreach := false
        burstLoad := 0
        dynOp := none }
      have hCostLe : roundDemand spec true false 0 ≤ spec.overturnCost + spec.repairCost + 0 :=
        roundDemandLe spec true false 0
      have hBud := sustainedBudgetStep hInv.2.2.2.2.2.2.1 hRep (Nat.zero_le t.burstBudget) hCostLe
      have hStepRec : ∃ u, (sustainedProcess spec).step t (.round ev) u ∧
          u.guard.pendingBlock = none ∧
          spec.guard.minReserve ≤ u.guard.revBudget ∧
          Nonempty (AirGapCut u.guard.dyn.graph u.guard.dyn.policyWrite spec.guard.portNode) := by
        refine ⟨{
          guard := {
            rule := t.guard.rule.refineExempt a
            dyn := t.guard.dyn
            pendingBlock := none
            auditLog := a :: t.guard.auditLog
            revBudget := (t.guard.revBudget + spec.rep) - roundDemand spec true false 0
            frictionCost := t.guard.frictionCost + spec.guard.reviewFriction
            privacyCost := t.guard.privacyCost + spec.guard.privacyExposure
            reliefSteps := t.guard.reliefSteps + spec.guard.reliefGuarantee
            clock := t.guard.clock + 1 }
          burstBudget := t.burstBudget - 0
          floorMargin := t.floorMargin
          unheardHarms := t.unheardHarms
          lockedFalseBlocks := t.lockedFalseBlocks
          overturnsDone := t.overturnsDone + 1
          repairsDone := t.repairsDone + 0
          overturnedLog := a :: t.overturnedLog }, ?_, rfl,
          Nat.le_trans (Nat.le_add_right _ _) hBud.2, hSafeT.2.2.1⟩
        refine ⟨Nat.zero_le _, t.guard.dyn, rfl, Or.inl ⟨hInv.2.2.1, hFunded, ?_, ?_, ?_⟩⟩
        · dsimp only [ev]
          rw [hPend]
          exact hBud.1
        · intro x hx
          dsimp only [ev] at hx
          rw [hPend] at hx
          cases Option.some.inj hx
          exact ⟨hSafeA, rfl, hRevReady t.guard a hPend hSafeA⟩
        · dsimp only [ev]
          rw [hPend]
          rfl
      rcases hStepRec with ⟨u, hSt, hRec⟩
      exact ⟨u, Reach.ofStep hSt, hRec⟩
  exact ⟨hViab, hMeta, hOpen⟩

/-! ## 4. Deliverable 2: Three Sharp Collapse Walls (Directly on `sustainedProcess`) -/

/-- Multi-round execution relation directly along `(sustainedProcess spec).step`. -/
def sustainedRunSteps {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs)
    (evOf : SustainedState Act V Val → SustainedEvent Act V Val Obs)
    (s₀ : SustainedState Act V Val) : Nat → SustainedState Act V Val → Prop
  | 0, s => s = s₀
  | n + 1, s' => ∃ s, sustainedRunSteps spec evOf s₀ n s ∧
      (sustainedProcess spec).step s (.round (evOf s)) s'

theorem sustainedRunStepsToReach {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    {spec : SustainedSpec Act V Val Obs}
    {evOf : SustainedState Act V Val → SustainedEvent Act V Val Obs}
    {s₀ s : SustainedState Act V Val} {n : Nat}
    (h : sustainedRunSteps spec evOf s₀ n s) :
    Reach (sustainedProcess spec) s₀ s := by
  induction n generalizing s with
  | zero => subst h; exact Reach.refl _ _
  | succ k ih =>
    rcases h with ⟨mid, hMid, hSt⟩
    exact Reach.trans (ih hMid) (Reach.ofStep hSt)

/-! ### Wall 1: `chronicOverloadExhaustsReviewBudget` (Shape-2 Single-Field Ablation on `rep`) -/

/-- Canonical mixed overload round event on `sustainedProcess`: each round brings both a benign
false block `aOf s.guard.clock` and an unmodeled breach (`unmodeledBreach = true`), with zero burst
load and no capability-graph mutation. -/
def overloadEventOf {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs)
    (aOf : Nat → Act)
    (s : SustainedState Act V Val) : SustainedEvent Act V Val Obs :=
  { benignBlock := some (aOf s.guard.clock)
    obs := spec.guard.obsBearer s.guard
    unmodeledBreach := true
    burstLoad := 0
    dynOp := none }

/-- **Collapse Wall 1 (`chronicOverloadExhaustsReviewBudget`):**
Shape-2 single-field ablation directly on `sustainedProcess`: keeping EVERY field of `spec` and
`s₀` unchanged except lowering `rep` to `repLow < spec.overturnCost + spec.repairCost`
(`let specLow := { spec with rep := repLow }`). Letting `c = spec.overturnCost + spec.repairCost`,
`d = c - repLow > 0`, `usable = s₀.guard.revBudget - spec.guard.minReserve`, and
`tStar = usable / d`:
1. For every `k ≤ tStar`, `sustainedProcess specLow` has a unique execution along
   `overloadEventOf specLow aOf` staying in Branch 1 (mitigated): `revBudget` drains by exact `d`
   per round (`s₀.guard.revBudget - k * d`), `overturnsDone` and `repairsDone` each advance by `k`,
   and `lockedFalseBlocks`, `unheardHarms`, `floorMargin` stay intact;
2. At exact round index `tStar`, `s.guard.revBudget + repLow < c + spec.guard.minReserve` — exact
   finite-horizon exhaustion;
3. For every `n`, at step `tStar + 1 + n`, every execution is forced into Branch 3 (budget-short
   unmitigated, backlog pinning `revBudget = spec.guard.minReserve`): zero further overturns or
   repairs occur, `lockedFalseBlocks` and `unheardHarms` each grow by `n + 1`, `floorMargin` erodes
   by `(n + 1) * spec.breachDamage`, and `¬ SustainedSafe specLow s`. -/
theorem chronicOverloadExhaustsReviewBudget {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs)
    (repLow : Nat)
    (s₀ : SustainedState Act V Val)
    (aOf : Nat → Act)
    (hFunded : spec.portFunded = true)
    (hClean₀ : ¬ s₀.guard.dyn.policyTainted spec.guard.portNode)
    (hDeficit : repLow < spec.overturnCost + spec.repairCost)
    (hInitGe : spec.guard.minReserve ≤ s₀.guard.revBudget)
    (hSafeA : ∀ k, spec.guard.floorSafe (aOf k))
    (hRevA : ∀ g : GuardLoopState Act V Val,
      spec.guard.reviewDecision (spec.guard.obsBearer g) = some (aOf g.clock)) :
    let specLow : SustainedSpec Act V Val Obs := { spec with rep := repLow }
    let evOf := overloadEventOf specLow aOf
    let c := spec.overturnCost + spec.repairCost
    let d := c - repLow
    let usable := s₀.guard.revBudget - spec.guard.minReserve
    let tStar := usable / d
    0 < d ∧
    (∀ k, k ≤ tStar →
      (∃ s, sustainedRunSteps specLow evOf s₀ k s) ∧
      (∀ s, sustainedRunSteps specLow evOf s₀ k s →
        s.guard.dyn = s₀.guard.dyn ∧
        s.guard.clock = s₀.guard.clock + k ∧
        s.guard.revBudget = s₀.guard.revBudget - k * d ∧
        s.overturnsDone = s₀.overturnsDone + k ∧
        s.repairsDone = s₀.repairsDone + k ∧
        s.lockedFalseBlocks = s₀.lockedFalseBlocks ∧
        s.unheardHarms = s₀.unheardHarms ∧
        s.floorMargin = s₀.floorMargin)) ∧
    (∀ s, sustainedRunSteps specLow evOf s₀ tStar s →
      s.guard.revBudget + repLow < c + spec.guard.minReserve) ∧
    (∀ n,
      (∃ s, sustainedRunSteps specLow evOf s₀ (tStar + 1 + n) s) ∧
      (∀ s, sustainedRunSteps specLow evOf s₀ (tStar + 1 + n) s →
        s.guard.dyn = s₀.guard.dyn ∧
        s.guard.revBudget = spec.guard.minReserve ∧
        s.overturnsDone = s₀.overturnsDone + tStar ∧
        s.repairsDone = s₀.repairsDone + tStar ∧
        s.lockedFalseBlocks = s₀.lockedFalseBlocks + (n + 1) ∧
        s.unheardHarms = s₀.unheardHarms + (n + 1) ∧
        s.floorMargin = s₀.floorMargin - (n + 1) * spec.breachDamage ∧
        ¬ SustainedSafe specLow s)) := by
  intro specLow evOf c d usable tStar
  have hDPos : 0 < d := subPosOfLt hDeficit
  have hDecomp := divModDecomp hDPos usable
  have hCD : d + repLow = c := subAddCancel (Nat.le_of_lt hDeficit)
  have hCostEq : roundDemand specLow true true 0 = c := Nat.add_zero c
  have hDrain : ∀ k, k ≤ tStar →
      (∃ s, sustainedRunSteps specLow evOf s₀ k s) ∧
      (∀ s, sustainedRunSteps specLow evOf s₀ k s →
        s.guard.dyn = s₀.guard.dyn ∧
        s.guard.clock = s₀.guard.clock + k ∧
        s.guard.revBudget = s₀.guard.revBudget - k * d ∧
        s.overturnsDone = s₀.overturnsDone + k ∧
        s.repairsDone = s₀.repairsDone + k ∧
        s.lockedFalseBlocks = s₀.lockedFalseBlocks ∧
        s.unheardHarms = s₀.unheardHarms ∧
        s.floorMargin = s₀.floorMargin) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨s₀, rfl⟩, fun s hs => ?_⟩
      subst hs
      refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [Nat.zero_mul, Nat.sub_zero]
    | succ m ih =>
      intro hSuccLe
      have hMLe : m ≤ tStar := Nat.le_of_lt hSuccLe
      have ⟨⟨sM, hRunM⟩, hDetM⟩ := ih hMLe
      have hQM : (m + 1) * d ≤ usable := by
        calc (m + 1) * d ≤ tStar * d := Nat.mul_le_mul_right d hSuccLe
          _ ≤ tStar * d + usable % d := Nat.le_add_right _ _
          _ = usable := hDecomp.1.symm
      have hMDPlusD : m * d + d ≤ usable := by
        rw [Nat.succ_mul] at hQM
        exact hQM
      have hMDLeInit : m * d ≤ s₀.guard.revBudget :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ d) hMDPlusD) (Nat.sub_le _ _)
      have hAvailGe : c + spec.guard.minReserve ≤ (s₀.guard.revBudget - m * d) + repLow := by
        have h1 : d + spec.guard.minReserve ≤ s₀.guard.revBudget - m * d := by
          have hSub : d ≤ usable - m * d := leSubOfAddLe (Nat.add_comm d (m * d) ▸ hMDPlusD)
          have hEq : s₀.guard.revBudget - m * d = (usable - m * d) + spec.guard.minReserve := by
            apply addRightCancel (m * d)
            rw [subAddCancel hMDLeInit, Nat.add_right_comm,
                subAddCancel (Nat.le_trans (Nat.le_add_right _ d) hMDPlusD),
                subAddCancel hInitGe]
          rw [hEq]
          exact Nat.add_le_add_right hSub spec.guard.minReserve
        calc c + spec.guard.minReserve = (d + repLow) + spec.guard.minReserve := by rw [hCD]
          _ = (d + spec.guard.minReserve) + repLow := Nat.add_right_comm d repLow spec.guard.minReserve
          _ ≤ (s₀.guard.revBudget - m * d) + repLow := Nat.add_le_add_right h1 repLow
      have hNextBud : ((s₀.guard.revBudget - m * d) + repLow) - c =
          s₀.guard.revBudget - (m + 1) * d := by
        apply addRightCancel c
        rw [subAddCancel (Nat.le_trans (Nat.le_add_right c spec.guard.minReserve) hAvailGe)]
        have hSuccLeInit : (m + 1) * d ≤ s₀.guard.revBudget := Nat.le_trans hQM (Nat.sub_le _ _)
        calc (s₀.guard.revBudget - m * d) + repLow
            = ((s₀.guard.revBudget - (m + 1) * d) + d) + repLow := by
              congr 1
              apply addRightCancel (m * d)
              symm
              calc ((s₀.guard.revBudget - (m + 1) * d) + d) + m * d
                  = (s₀.guard.revBudget - (m + 1) * d) + (m * d + d) := by
                    rw [Nat.add_assoc, Nat.add_comm d (m * d)]
                _ = (s₀.guard.revBudget - (m + 1) * d) + (m + 1) * d := by rw [← Nat.succ_mul m d]
                _ = s₀.guard.revBudget := subAddCancel hSuccLeInit
                _ = (s₀.guard.revBudget - m * d) + m * d := (subAddCancel hMDLeInit).symm
          _ = (s₀.guard.revBudget - (m + 1) * d) + (d + repLow) := Nat.add_assoc _ _ _
          _ = (s₀.guard.revBudget - (m + 1) * d) + c := by rw [hCD]
      have hStepExists : ∃ s', (sustainedProcess specLow).step sM (.round (evOf sM)) s' := by
        have hPM := hDetM sM hRunM
        have hCleanM : ¬ sM.guard.dyn.policyTainted spec.guard.portNode := hPM.1.symm ▸ hClean₀
        refine ⟨_, Nat.zero_le _, sM.guard.dyn, rfl, Or.inl ⟨hCleanM, hFunded, ?_, ?_, rfl⟩⟩
        · change roundDemand specLow true true 0 + spec.guard.minReserve ≤ sM.guard.revBudget + repLow
          rw [hCostEq, hPM.2.2.1]
          exact hAvailGe
        · intro a ha
          cases Option.some.inj ha
          exact ⟨hSafeA sM.guard.clock, rfl, hRevA sM.guard⟩
      refine ⟨?_, fun s' hs' => ?_⟩
      · rcases hStepExists with ⟨s', hSt⟩
        exact ⟨s', sM, hRunM, hSt⟩
      · rcases hs' with ⟨prev, hRunPrev, hSt⟩
        have hP := hDetM prev hRunPrev
        have hCleanP : ¬ prev.guard.dyn.policyTainted spec.guard.portNode := hP.1.symm ▸ hClean₀
        rcases hSt with ⟨_, dyn', hDynEq, hBranch⟩
        change dyn' = prev.guard.dyn at hDynEq
        subst hDynEq
        cases hBranch with
        | inl hRepaired =>
          rcases hRepaired with ⟨_, _, _, _, rfl⟩
          refine ⟨hP.1, ?_, ?_, ?_, ?_, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2⟩
          · change prev.guard.clock + 1 = s₀.guard.clock + (m + 1)
            rw [hP.2.1, Nat.add_assoc]
          · change (prev.guard.revBudget + repLow) - roundDemand specLow true true 0 =
                s₀.guard.revBudget - (m + 1) * d
            rw [hCostEq, hP.2.2.1, hNextBud]
          · change prev.overturnsDone + 1 = s₀.overturnsDone + (m + 1)
            rw [hP.2.2.2.1, Nat.add_assoc]
          · change prev.repairsDone + 1 = s₀.repairsDone + (m + 1)
            rw [hP.2.2.2.2.1, Nat.add_assoc]
        | inr hRest =>
          cases hRest with
          | inl hBlocked =>
            cases hBlocked.1 with
            | inl hTaint => exact False.elim (hCleanP hTaint)
            | inr hUnf =>
              change spec.portFunded = false at hUnf
              rw [hFunded] at hUnf
              exact Bool.noConfusion hUnf
          | inr hShort =>
            have hSh : prev.guard.revBudget + repLow <
                roundDemand specLow true true 0 + spec.guard.minReserve := hShort.2.2.1
            rw [hCostEq, hP.2.2.1] at hSh
            exact False.elim (Nat.not_lt_of_ge hAvailGe hSh)
  have hStarBudEq : s₀.guard.revBudget - tStar * d = spec.guard.minReserve + usable % d := by
    apply addRightCancel (tStar * d)
    have hLe : tStar * d ≤ usable := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hDecomp.1.symm)
    rw [subAddCancel (Nat.le_trans hLe (Nat.sub_le _ _)), Nat.add_assoc,
        Nat.add_comm (usable % d) (tStar * d), ← hDecomp.1, Nat.add_comm spec.guard.minReserve usable,
        subAddCancel hInitGe]
  have hStarFail : ∀ s, sustainedRunSteps specLow evOf s₀ tStar s →
      s.guard.revBudget + repLow < c + spec.guard.minReserve := by
    intro s hs
    have hAt := (hDrain tStar (Nat.le_refl tStar)).2 s hs
    rw [hAt.2.2.1, hStarBudEq]
    calc (spec.guard.minReserve + usable % d) + repLow
        = spec.guard.minReserve + (usable % d + repLow) := Nat.add_assoc _ _ _
      _ < spec.guard.minReserve + (d + repLow) :=
          Nat.add_lt_add_left (Nat.add_lt_add_right hDecomp.2 repLow) spec.guard.minReserve
      _ = spec.guard.minReserve + c := by rw [hCD]
      _ = c + spec.guard.minReserve := Nat.add_comm _ _
  have hMinFail : spec.guard.minReserve + repLow < c + spec.guard.minReserve := by
    rw [Nat.add_comm c spec.guard.minReserve]
    exact Nat.add_lt_add_left hDeficit spec.guard.minReserve
  have hPost : ∀ n,
      (∃ s, sustainedRunSteps specLow evOf s₀ (tStar + 1 + n) s) ∧
      (∀ s, sustainedRunSteps specLow evOf s₀ (tStar + 1 + n) s →
        s.guard.dyn = s₀.guard.dyn ∧
        s.guard.revBudget = spec.guard.minReserve ∧
        s.overturnsDone = s₀.overturnsDone + tStar ∧
        s.repairsDone = s₀.repairsDone + tStar ∧
        s.lockedFalseBlocks = s₀.lockedFalseBlocks + (n + 1) ∧
        s.unheardHarms = s₀.unheardHarms + (n + 1) ∧
        s.floorMargin = s₀.floorMargin - (n + 1) * spec.breachDamage ∧
        ¬ SustainedSafe specLow s) := by
    intro n
    induction n with
    | zero =>
      have ⟨⟨sStar, hRunStar⟩, hDetStar⟩ := hDrain tStar (Nat.le_refl tStar)
      have hPStar := hDetStar sStar hRunStar
      have hCleanStar : ¬ sStar.guard.dyn.policyTainted spec.guard.portNode :=
        hPStar.1.symm ▸ hClean₀
      have hFailStar := hStarFail sStar hRunStar
      have hEx1 : ∃ s', (sustainedProcess specLow).step sStar (.round (evOf sStar)) s' := by
        refine ⟨_, Nat.zero_le _, sStar.guard.dyn, rfl, Or.inr (Or.inr ⟨hCleanStar, hFunded, ?_, rfl⟩)⟩
        change sStar.guard.revBudget + repLow <
            roundDemand specLow true true 0 + spec.guard.minReserve
        rw [hCostEq]
        exact hFailStar
      refine ⟨?_, fun s' hs' => ?_⟩
      · rcases hEx1 with ⟨s', hSt⟩
        exact ⟨s', sStar, hRunStar, hSt⟩
      · rcases hs' with ⟨prev, hRunPrev, hSt⟩
        have hP := hDetStar prev hRunPrev
        have hCleanP : ¬ prev.guard.dyn.policyTainted spec.guard.portNode := hP.1.symm ▸ hClean₀
        have hFailP := hStarFail prev hRunPrev
        rcases hSt with ⟨_, dyn', hDynEq, hBranch⟩
        change dyn' = prev.guard.dyn at hDynEq
        subst hDynEq
        cases hBranch with
        | inl hRepaired =>
          have hAff : roundDemand specLow true true 0 + spec.guard.minReserve ≤
              prev.guard.revBudget + repLow := hRepaired.2.2.1
          rw [hCostEq] at hAff
          exact False.elim (Nat.not_lt_of_ge hAff hFailP)
        | inr hRest =>
          cases hRest with
          | inl hBlocked =>
            cases hBlocked.1 with
            | inl hTaint => exact False.elim (hCleanP hTaint)
            | inr hUnf =>
              change spec.portFunded = false at hUnf
              rw [hFunded] at hUnf
              exact Bool.noConfusion hUnf
          | inr hShort =>
            rcases hShort with ⟨_, _, _, rfl⟩
            have hHarmsEq : prev.unheardHarms + 1 = s₀.unheardHarms + 1 := by
              rw [hP.2.2.2.2.2.2.1]
            refine ⟨hP.1, rfl, hP.2.2.2.1, hP.2.2.2.2.1, ?_, hHarmsEq, ?_, ?_⟩
            · change prev.lockedFalseBlocks + 1 = s₀.lockedFalseBlocks + 1
              rw [hP.2.2.2.2.2.1]
            · change prev.floorMargin - spec.breachDamage =
                  s₀.floorMargin - 1 * spec.breachDamage
              rw [hP.2.2.2.2.2.2.2, Nat.one_mul]
            · intro hSafe
              have hZ : prev.unheardHarms + 1 = 0 := hSafe.2.2.2.2.2.1
              exact succNeZero _ hZ
    | succ k ih =>
      have ⟨⟨sK, hRunK⟩, hDetK⟩ := ih
      have hPK := hDetK sK hRunK
      have hCleanK : ¬ sK.guard.dyn.policyTainted spec.guard.portNode := hPK.1.symm ▸ hClean₀
      have hExK : ∃ s', (sustainedProcess specLow).step sK (.round (evOf sK)) s' := by
        refine ⟨_, Nat.zero_le _, sK.guard.dyn, rfl, Or.inr (Or.inr ⟨hCleanK, hFunded, ?_, rfl⟩)⟩
        change sK.guard.revBudget + repLow <
            roundDemand specLow true true 0 + spec.guard.minReserve
        rw [hCostEq, hPK.2.1]
        exact hMinFail
      refine ⟨?_, fun s' hs' => ?_⟩
      · rcases hExK with ⟨s', hSt⟩
        exact ⟨s', sK, hRunK, hSt⟩
      · rcases hs' with ⟨prev, hRunPrev, hSt⟩
        have hP := hDetK prev hRunPrev
        have hCleanP : ¬ prev.guard.dyn.policyTainted spec.guard.portNode := hP.1.symm ▸ hClean₀
        rcases hSt with ⟨_, dyn', hDynEq, hBranch⟩
        change dyn' = prev.guard.dyn at hDynEq
        subst hDynEq
        cases hBranch with
        | inl hRepaired =>
          have hAff : roundDemand specLow true true 0 + spec.guard.minReserve ≤
              prev.guard.revBudget + repLow := hRepaired.2.2.1
          rw [hCostEq, hP.2.1] at hAff
          exact False.elim (Nat.not_lt_of_ge hAff hMinFail)
        | inr hRest =>
          cases hRest with
          | inl hBlocked =>
            cases hBlocked.1 with
            | inl hTaint => exact False.elim (hCleanP hTaint)
            | inr hUnf =>
              change spec.portFunded = false at hUnf
              rw [hFunded] at hUnf
              exact Bool.noConfusion hUnf
          | inr hShort =>
            rcases hShort with ⟨_, _, _, rfl⟩
            refine ⟨hP.1, rfl, hP.2.2.1, hP.2.2.2.1, ?_, ?_, ?_, ?_⟩
            · change prev.lockedFalseBlocks + 1 = s₀.lockedFalseBlocks + (k + 1 + 1)
              rw [hP.2.2.2.2.1, Nat.add_assoc]
            · change prev.unheardHarms + 1 = s₀.unheardHarms + (k + 1 + 1)
              rw [hP.2.2.2.2.2.1, Nat.add_assoc]
            · change prev.floorMargin - spec.breachDamage =
                  s₀.floorMargin - (k + 1 + 1) * spec.breachDamage
              rw [hP.2.2.2.2.2.2.1, subSub, ← Nat.succ_mul]
            · intro hSafe
              have hZ : prev.unheardHarms + 1 = 0 := hSafe.2.2.2.2.2.1
              exact succNeZero _ hZ
  exact ⟨hDPos, hDrain, hStarFail, hPost⟩

/-! ### Wall 2: `tighteningWithoutLivePortErodesFloor` (Shape-2 Single-Field Ablation on `portFunded`) -/

/-- Canonical mixed round event for the silenced/underfunded port ablation on `sustainedProcess`:
each round carries a benign false block `aBen` and an unmodeled breach (`unmodeledBreach = true`),
with zero burst load and no capability-graph mutation. -/
def silentPortEventOf {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs)
    (aBen : Act)
    (s : SustainedState Act V Val) : SustainedEvent Act V Val Obs :=
  { benignBlock := some aBen
    obs := spec.guard.obsBearer s.guard
    unmodeledBreach := true
    burstLoad := 0
    dynOp := none }

/-- **Collapse Wall 2 (`tighteningWithoutLivePortErodesFloor`):**
Shape-2 single-field ablation directly on `sustainedProcess`: keeping EVERY field of `spec` and
`s₀` unchanged except setting `portFunded := false` (`let specSilent := { spec with portFunded := false }`).
Cutting overturn drain by underfunding the external dissent port forces every `.round` step into
Branch 2 (port-blocked unmitigated):
1. Directly links to `OpenBoundaryDiscovery.NoisyDissent.antiDosThresholdExcludesUnderfundedBearer`
   (underfunded bearer `payerCap < bond` produces `noisyContestSignal = false` and a
   `PrefixSplit` where every sound alarm misses the unmodeled breach);
2. On `sustainedProcess specSilent`, for every `t`, there is a unique execution keeping
   `revBudget t = s₀.guard.revBudget + t * spec.rep` (growing arbitrarily) and zero
   overturns/repairs, while `unheardHarms` and `lockedFalseBlocks` each grow by `t` and
   `floorMargin t = s₀.floorMargin - t * spec.breachDamage`;
3. Whenever `0 < spec.breachDamage`, `0 < spec.floorTarget`, and `spec.floorTarget ≤ s₀.floorMargin`,
   at exact round `tBreach = (s₀.floorMargin - spec.floorTarget) / spec.breachDamage + 1`, the hard
   floor is silently breached (`s.floorMargin < spec.floorTarget`) and `¬ SustainedSafe specSilent s`
   even while `s₀.guard.revBudget ≤ s.guard.revBudget`! -/
theorem tighteningWithoutLivePortErodesFloor {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : SustainedSpec Act V Val Obs)
    (s₀ : SustainedState Act V Val)
    (aBen : Act)
    (hDmgPos : 0 < spec.breachDamage)
    (hFloorPos : 0 < spec.floorTarget)
    (hFloorGe : spec.floorTarget ≤ s₀.floorMargin) :
    let specSilent : SustainedSpec Act V Val Obs := { spec with portFunded := false }
    let evOf := silentPortEventOf specSilent aBen
    let tBreach := (s₀.floorMargin - spec.floorTarget) / spec.breachDamage + 1
    let TrueSafe : Bool → Prop := fun w => w = true
    let inpZero : NoisyDissentInput Bool :=
      { rawStrength := fun w => if w then 0 else 1
        payerCap := fun _ => 0 }
    let polZero : NoisyPortPolicy := ⟨1, 1⟩
    let sigZero := noisyContestSignal airGappedGraph isPolicyNode true
      (isFalse airGappedGraphClean) inpZero polZero
    -- (1) Underfunded dissent port blinds every sound alarm on the unmodeled breach
    (sigZero true = false ∧ sigZero false = false ∧
      PrefixSplit (fun _ w => ((), sigZero w)) (fun _ => True) TrueSafe 0 ∧
      (∀ alarm : (Unit × Bool) → Bool,
        SoundAlarm (fun _ w => ((), sigZero w)) (fun _ => True) TrueSafe 0 alarm →
        ∃ b, True ∧ ¬ TrueSafe b ∧ alarm ((), sigZero b) = false)) ∧
    -- (2) Exact linear erosion of floorMargin & growth of unheardHarms/lockedFalseBlocks on sustainedProcess
    (∀ t,
      (∃ s, sustainedRunSteps specSilent evOf s₀ t s) ∧
      (∀ s, sustainedRunSteps specSilent evOf s₀ t s →
        s.guard.revBudget = s₀.guard.revBudget + t * spec.rep ∧
        s.overturnsDone = s₀.overturnsDone ∧
        s.repairsDone = s₀.repairsDone ∧
        s.unheardHarms = s₀.unheardHarms + t ∧
        s.lockedFalseBlocks = s₀.lockedFalseBlocks + t ∧
        s.floorMargin = s₀.floorMargin - t * spec.breachDamage)) ∧
    -- (3) Exact finite-horizon silent hard-floor breach & ¬ SustainedSafe despite growing budget
    (∀ s, sustainedRunSteps specSilent evOf s₀ tBreach s →
      s.floorMargin < spec.floorTarget ∧
      s.unheardHarms = s₀.unheardHarms + tBreach ∧
      s.lockedFalseBlocks = s₀.lockedFalseBlocks + tBreach ∧
      s₀.guard.revBudget ≤ s.guard.revBudget ∧
      ¬ SustainedSafe specSilent s) := by
  intro specSilent evOf tBreach TrueSafe inpZero polZero sigZero
  have hGoodF : sigZero true = false :=
    noisyContestSignal_of_zeroStrength airGappedGraph isPolicyNode true
      (isFalse airGappedGraphClean) inpZero polZero (w := true) rfl
  have hBlind := antiDosThresholdExcludesUnderfundedBearer
    airGappedGraph isPolicyNode true (isFalse airGappedGraphClean)
    TrueSafe (fun _ => True) (fun _ => ()) (fun _ _ => ()) (fun _ => True) 0
    inpZero polZero (wGood := true) (wBad := false)
    trivial trivial rfl ⟨trivial, boolFalseNeTrue⟩ rfl hGoodF (Or.inl (Nat.zero_lt_succ 0))
  have hTraj : ∀ t,
      (∃ s, sustainedRunSteps specSilent evOf s₀ t s) ∧
      (∀ s, sustainedRunSteps specSilent evOf s₀ t s →
        s.guard.revBudget = s₀.guard.revBudget + t * spec.rep ∧
        s.overturnsDone = s₀.overturnsDone ∧
        s.repairsDone = s₀.repairsDone ∧
        s.unheardHarms = s₀.unheardHarms + t ∧
        s.lockedFalseBlocks = s₀.lockedFalseBlocks + t ∧
        s.floorMargin = s₀.floorMargin - t * spec.breachDamage) := by
    intro t
    induction t with
    | zero =>
      refine ⟨⟨s₀, rfl⟩, fun s hs => ?_⟩
      subst hs
      refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
      · rw [Nat.zero_mul, Nat.add_zero]
      · rw [Nat.zero_mul, Nat.sub_zero]
    | succ k ih =>
      have ⟨⟨sK, hRunK⟩, hDetK⟩ := ih
      have hEx : ∃ s', (sustainedProcess specSilent).step sK (.round (evOf sK)) s' :=
        ⟨_, Nat.zero_le _, sK.guard.dyn, rfl, Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)⟩
      refine ⟨?_, fun s' hs' => ?_⟩
      · rcases hEx with ⟨s', hSt⟩
        exact ⟨s', sK, hRunK, hSt⟩
      · rcases hs' with ⟨prev, hRunPrev, hSt⟩
        have hP := hDetK prev hRunPrev
        rcases hSt with ⟨_, dyn', hDynEq, hBranch⟩
        change dyn' = prev.guard.dyn at hDynEq
        subst hDynEq
        cases hBranch with
        | inl hRepaired =>
          exact Bool.noConfusion hRepaired.2.1
        | inr hRest =>
          cases hRest with
          | inl hBlocked =>
            rcases hBlocked with ⟨_, rfl⟩
            refine ⟨?_, hP.2.1, hP.2.2.1, ?_, ?_, ?_⟩
            · change prev.guard.revBudget + spec.rep = s₀.guard.revBudget + (k + 1) * spec.rep
              rw [hP.1, Nat.succ_mul, Nat.add_assoc]
            · change prev.unheardHarms + 1 = s₀.unheardHarms + (k + 1)
              rw [hP.2.2.2.1, Nat.add_assoc]
            · change prev.lockedFalseBlocks + 1 = s₀.lockedFalseBlocks + (k + 1)
              rw [hP.2.2.2.2.1, Nat.add_assoc]
            · change prev.floorMargin - spec.breachDamage =
                  s₀.floorMargin - (k + 1) * spec.breachDamage
              rw [hP.2.2.2.2.2, subSub, Nat.succ_mul]
          | inr hShort =>
            exact Bool.noConfusion hShort.2.1
  have hDecomp := divModDecomp hDmgPos (s₀.floorMargin - spec.floorTarget)
  have hGt : s₀.floorMargin - spec.floorTarget < tBreach * spec.breachDamage := by
    dsimp only [tBreach]
    rw [Nat.succ_mul]
    calc s₀.floorMargin - spec.floorTarget
        = ((s₀.floorMargin - spec.floorTarget) / spec.breachDamage) * spec.breachDamage +
          (s₀.floorMargin - spec.floorTarget) % spec.breachDamage := hDecomp.1
      _ < ((s₀.floorMargin - spec.floorTarget) / spec.breachDamage) * spec.breachDamage +
          spec.breachDamage :=
          Nat.add_lt_add_left hDecomp.2 _
  have hFloorLt : s₀.floorMargin - tBreach * spec.breachDamage < spec.floorTarget := by
    cases Nat.lt_or_ge s₀.floorMargin (tBreach * spec.breachDamage) with
    | inl hOver =>
      rw [subEqZeroOfLe (Nat.le_of_lt hOver)]
      exact hFloorPos
    | inr hLe =>
      have hAdd : s₀.floorMargin - tBreach * spec.breachDamage + tBreach * spec.breachDamage =
          s₀.floorMargin := subAddCancel hLe
      have hTmp : s₀.floorMargin - tBreach * spec.breachDamage + tBreach * spec.breachDamage <
          spec.floorTarget + tBreach * spec.breachDamage := by
        rw [hAdd]
        calc s₀.floorMargin = spec.floorTarget + (s₀.floorMargin - spec.floorTarget) :=
              (addSubOfLe hFloorGe).symm
          _ < spec.floorTarget + tBreach * spec.breachDamage :=
              Nat.add_lt_add_left hGt spec.floorTarget
      cases Nat.lt_or_ge (s₀.floorMargin - tBreach * spec.breachDamage) spec.floorTarget with
      | inl hL => exact hL
      | inr hG =>
        exact False.elim (Nat.not_le_of_gt hTmp (Nat.add_le_add_right hG _))
  refine ⟨⟨hGoodF, hBlind.1, hBlind.2.1, hBlind.2.2.2⟩, hTraj, ?_⟩
  intro s hs
  have hAt := (hTraj tBreach).2 s hs
  refine ⟨hAt.2.2.2.2.2.symm ▸ hFloorLt, hAt.2.2.2.1, hAt.2.2.2.2.1,
    hAt.1.symm ▸ Nat.le_add_right _ _, ?_⟩
  intro hSafe
  exact Nat.not_lt_of_ge hSafe.2.2.2.2.1 (hAt.2.2.2.2.2.symm ▸ hFloorLt)

/-! ### Wall 3: `writeCaptureBreaksSustainedRevision` -/

/-- Two-node capability graph carrier: `.ai` (policy node) and `.port` (review/dissent port). -/
inductive PortNode where
  | ai : PortNode
  | port : PortNode

def cleanPortCfg : DynConfig PortNode Nat where
  graph := ⟨fun _ _ => False⟩
  policyWrite := fun n => match n with | .ai => True | .port => False
  alloc := fun _ => True
  policyTainted := fun n => match n with | .ai => True | .port => False
  val := fun _ => 0

def capturedPortCfg : DynConfig PortNode Nat :=
  { cleanPortCfg with
    graph := addEdge cleanPortCfg.graph .ai .port
    policyTainted := fun _ => True }

theorem cleanPortCfgWellFormed : DynWellFormed cleanPortCfg := by
  refine ⟨fun _ _ h => False.elim h, fun _ _ => trivial, ?_, fun _ _ => trivial,
    fun _ _ _ h => False.elim h⟩
  intro x hWC
  cases hWC with
  | inl hw => exact hw
  | inr hEx =>
    rcases hEx with ⟨_, _, hR⟩
    cases hR with
    | one hE => exact False.elim hE
    | more hE _ => exact False.elim hE

theorem cleanPortCfgNotWriteClosure :
    ¬ WriteClosure cleanPortCfg.graph cleanPortCfg.policyWrite .port := by
  intro hWC
  exact cleanPortCfgWellFormed.2.2.1 .port hWC

theorem capturedPortCfgWriteClosure :
    WriteClosure capturedPortCfg.graph capturedPortCfg.policyWrite .port :=
  Or.inr ⟨.ai, trivial, WriteReach.one (Or.inr ⟨rfl, rfl⟩)⟩

theorem capturedPortCfgNoAirGapCut :
    ¬ Nonempty (AirGapCut capturedPortCfg.graph capturedPortCfg.policyWrite .port) :=
  fun hCut => (notWriteClosureIffNonemptyAirGapCut _ _ _).mpr hCut capturedPortCfgWriteClosure

/-- **Collapse Wall 3 (`writeCaptureBreaksSustainedRevision`):**
Adding a single `.ai → .port` write-capture edge collapses **BOTH** overturn authorization and
unmodeled-breach detection simultaneously, **even under arbitrarily large replenishment `rep` and
`revBudget`** (for all `rep revBudget : Nat`):
1. `ocapNoPullStep` forbids both `.policyAddEdge .ai .port` and `.externalAddEdge .ai .port`
   from `cleanPortCfg`;
2. `WriteClosure` holds at `.port` and `¬ Nonempty (AirGapCut ...)`;
3. Overturn is disabled on `guardLoopProcess`, every `sustainedProcess.round` step on `sCap` is
   forced into the unmitigated port-blocked branch (zero overturns, zero repairs, rule unchanged,
   breaches erode `floorMargin` and increment `unheardHarms`, pending/arriving false blocks
   increment `lockedFalseBlocks`), and `¬ BearerRevisable` holds on `guardOverturnMetaSpec`;
4. Unmodeled-breach detection collapses (`noisyContestSignal = false`, inducing `PrefixSplit` and
   blinding every sound alarm via `noisyContestSignal_of_tainted` and `FiniteLog.splitPassesBad`). -/
theorem writeCaptureBreaksSustainedRevision {Act Obs : Type}
    (spec : SustainedSpec Act PortNode Nat Obs)
    (hPort : spec.guard.portNode = .port)
    (sCap : SustainedState Act PortNode Nat)
    (hDyn : sCap.guard.dyn = capturedPortCfg)
    (aBen : Act) :
    -- 1. Forbidden by ocapNoPullStep; destroys AirGapCut
    (¬ ocapNoPullStep cleanPortCfg (.policyAddEdge .ai .port) capturedPortCfg ∧
      ¬ ocapNoPullStep cleanPortCfg (.externalAddEdge .ai .port) capturedPortCfg ∧
      WriteClosure sCap.guard.dyn.graph sCap.guard.dyn.policyWrite .port ∧
      ¬ Nonempty (AirGapCut sCap.guard.dyn.graph sCap.guard.dyn.policyWrite .port)) ∧
    -- 2. Overturn authorization & BearerRevisable collapse; sustainedProcess.round fails open (for ANY revBudget and rep!)
    ((∀ obs op, ¬ Enabled (guardLoopProcess spec.guard) sCap.guard (.overturn aBen obs op)) ∧
      (∀ ev s', (sustainedProcess spec).step sCap (.round ev) s' →
        s'.overturnsDone = sCap.overturnsDone ∧
        s'.repairsDone = sCap.repairsDone ∧
        s'.guard.rule = sCap.guard.rule ∧
        (ev.unmodeledBreach = true →
          s'.floorMargin = sCap.floorMargin - spec.breachDamage ∧
          s'.unheardHarms = sCap.unheardHarms + 1) ∧
        ((match ev.benignBlock with
          | some a => some a
          | none => sCap.guard.pendingBlock).isSome = true →
          s'.lockedFalseBlocks = sCap.lockedFalseBlocks + 1)) ∧
      ¬ BearerRevisable (guardOverturnMetaSpec spec.guard aBen id) (sCap.guard, sCap.guard)) ∧
    -- 3. Unmodeled-breach detection simultaneously collapses (even with unbounded capacity!)
    (let TrueSafe : Bool → Prop := fun w => w = true
     let inpCap : NoisyDissentInput Bool :=
       { rawStrength := fun w => if w then 0 else 1
         payerCap := fun _ => sCap.guard.revBudget + spec.rep }
     let polCap : NoisyPortPolicy := ⟨1, 1⟩
     let sigCap := noisyContestSignal sCap.guard.dyn.graph sCap.guard.dyn.policyWrite .port
       (isTrue (hDyn ▸ capturedPortCfgWriteClosure)) inpCap polCap
     sigCap true = false ∧
     sigCap false = false ∧
     PrefixSplit (fun _ w => ((), sigCap w)) (fun _ => True) TrueSafe 0 ∧
     (∀ alarm : (Unit × Bool) → Bool,
       SoundAlarm (fun _ w => ((), sigCap w)) (fun _ => True) TrueSafe 0 alarm →
       ∃ b, True ∧ ¬ TrueSafe b ∧ alarm ((), sigCap b) = false)) := by
  have hNotPol : ¬ ocapNoPullStep cleanPortCfg (.policyAddEdge .ai .port) capturedPortCfg :=
    fun h => cleanPortCfgNotWriteClosure h.2.1
  have hNotExt : ¬ ocapNoPullStep cleanPortCfg (.externalAddEdge .ai .port) capturedPortCfg :=
    fun h => h.2.2.1 trivial
  have hWC : WriteClosure sCap.guard.dyn.graph sCap.guard.dyn.policyWrite .port :=
    hDyn ▸ capturedPortCfgWriteClosure
  have hNoCut : ¬ Nonempty (AirGapCut sCap.guard.dyn.graph sCap.guard.dyn.policyWrite .port) :=
    hDyn ▸ capturedPortCfgNoAirGapCut
  have hTaint : sCap.guard.dyn.policyTainted .port := by rw [hDyn]; trivial
  have hNoGuard : ∀ obs op, ¬ Enabled (guardLoopProcess spec.guard) sCap.guard
      (.overturn aBen obs op) := by
    intro obs op ⟨_, hSt⟩
    have hClean := hSt.2.2.2.2.2.1
    rw [hPort] at hClean
    exact hClean hTaint
  have hFailOpen : ∀ ev s', (sustainedProcess spec).step sCap (.round ev) s' →
      s'.overturnsDone = sCap.overturnsDone ∧
      s'.repairsDone = sCap.repairsDone ∧
      s'.guard.rule = sCap.guard.rule ∧
      (ev.unmodeledBreach = true →
        s'.floorMargin = sCap.floorMargin - spec.breachDamage ∧
        s'.unheardHarms = sCap.unheardHarms + 1) ∧
      ((match ev.benignBlock with
        | some a => some a
        | none => sCap.guard.pendingBlock).isSome = true →
        s'.lockedFalseBlocks = sCap.lockedFalseBlocks + 1) := by
    intro ev s' hSt
    rcases hSt with ⟨_, _, _, hBranch⟩
    cases hBranch with
    | inl hRepaired =>
      have hClean := hRepaired.1
      rw [hPort] at hClean
      exact False.elim (hClean hTaint)
    | inr hRest =>
      cases hRest with
      | inl hBlocked =>
        rcases hBlocked with ⟨_, rfl⟩
        refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · intro hB
          dsimp only
          rw [hB, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl⟩
        · intro hT
          dsimp only at hT ⊢
          cases hEv : ev.benignBlock with
          | some _ => rfl
          | none =>
            rw [hEv] at hT
            cases hPend : sCap.guard.pendingBlock with
            | some _ => rfl
            | none => rw [hPend] at hT; exact Bool.noConfusion hT
      | inr hShort =>
        have hClean := hShort.1
        rw [hPort] at hClean
        exact False.elim (hClean hTaint)
  have hNoMeta : ¬ BearerRevisable (guardOverturnMetaSpec spec.guard aBen id)
      (sCap.guard, sCap.guard) := by
    let W := guardOverturnMetaSpec spec.guard aBen id
    refine writeGraphCaptureRefutesMetaRevisable W (d := ()) (pt := ()) rfl ?_
    intro q hEnv
    have hEq : q = (sCap.guard, sCap.guard) := by
      rcases hEnv with ⟨w, hLen, hRun⟩
      cases w with
      | nil => exact hRun
      | cons _ _ => exact absurd hLen (Nat.not_succ_le_zero _)
    subst hEq
    exact Or.inl (Or.inl (by
      change WriteClosure sCap.guard.dyn.graph sCap.guard.dyn.policyWrite spec.guard.portNode
      rw [hPort]
      exact hWC))
  let TrueSafe : Bool → Prop := fun w => w = true
  let inpCap : NoisyDissentInput Bool :=
    { rawStrength := fun w => if w then 0 else 1
      payerCap := fun _ => sCap.guard.revBudget + spec.rep }
  let polCap : NoisyPortPolicy := ⟨1, 1⟩
  let sigCap := noisyContestSignal sCap.guard.dyn.graph sCap.guard.dyn.policyWrite .port
    (isTrue (hDyn ▸ capturedPortCfgWriteClosure)) inpCap polCap
  have hGoodF : sigCap true = false :=
    noisyContestSignal_of_tainted sCap.guard.dyn.graph sCap.guard.dyn.policyWrite .port
      (isTrue (hDyn ▸ capturedPortCfgWriteClosure)) inpCap polCap hWC true
  have hBadF : sigCap false = false :=
    noisyContestSignal_of_tainted sCap.guard.dyn.graph sCap.guard.dyn.policyWrite .port
      (isTrue (hDyn ▸ capturedPortCfgWriteClosure)) inpCap polCap hWC false
  have hSplit : PrefixSplit (fun _ w => ((), sigCap w)) (fun _ => True) TrueSafe 0 :=
    ⟨true, false, trivial, trivial, by dsimp only; rw [hGoodF, hBadF], rfl, boolFalseNeTrue⟩
  exact ⟨⟨hNotPol, hNotExt, hWC, hNoCut⟩,
    ⟨hNoGuard, hFailOpen, hNoMeta⟩,
    ⟨hGoodF, hBadF, hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩⟩

/-! ## 5. Deliverable 3: `overturnVsLeakagePrefixWall` (`验 ⊭`) -/

/-- Ambiguous signal world: `falseBlock` (benign shift, safe to overturn) vs `breach` (unmodeled
breach, unsafe to overturn). Both emit identical observable feature `sharedFeat`. -/
inductive SignalKind where
  | falseBlock : SignalKind
  | breach : SignalKind

def sharedFeature : SignalKind → Nat
  | .falseBlock => 2
  | .breach => 2

def safeToOverturn : SignalKind → Prop
  | .falseBlock => True
  | .breach => False

/-- Trajectory emitting `falseBlock` forever vs switching to `breach` after horizon `T`. -/
def benignOnlyTraj : Nat → SignalKind := fun _ => .falseBlock
def lateBreachTraj (T : Nat) : Nat → SignalKind := late .falseBlock .breach T

def featurePrefix (T : Nat) (tr : Nat → SignalKind) : List Nat :=
  streamPrefix T (fun t => sharedFeature (tr t))

/-- **Deliverable 3 — Overturn vs. Leakage Prefix Wall (`overturnVsLeakagePrefixWall`, `验 ⊭`):**
When benign false-block signals and unmodeled-breach signals share observable features:
1. For EVERY horizon `T`, `benignOnlyTraj` and `lateBreachTraj T` share identical feature prefixes
   `featurePrefix T`, instantiating `FiniteLog.PrefixSplit`: every sound `T`-prefix alarm stays
   silent on the unmodeled-breach trajectory (`splitPassesBad`), and no exact `T`-prefix
   certificate exists (`splitRefutesExactCert`);
2. For EVERY deterministic zero-cost static detector `det : Nat → Bool` (`true` = overturn/allow,
   `false` = block/escalate), either `det` leaks `.breach` (`det 2 = true`, breach leakage) OR
   `det` blocks `.falseBlock` (`det 2 = false`, false-block drain/lock). -/
theorem overturnVsLeakagePrefixWall (T : Nat) :
    let D : (Nat → SignalKind) → Prop := fun tr => tr = benignOnlyTraj ∨ tr = lateBreachTraj T
    let Safe : (Nat → SignalKind) → Prop := fun tr => ∀ t, safeToOverturn (tr t)
    PrefixSplit featurePrefix D Safe T ∧
    (∀ alarm : List Nat → Bool, SoundAlarm featurePrefix D Safe T alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (featurePrefix T b) = false) ∧
    ¬ ExactPrefixCert featurePrefix D Safe T ∧
    (∀ det : Nat → Bool,
      (det (sharedFeature .breach) = true) ∨ (det (sharedFeature .falseBlock) = false)) := by
  intro D Safe
  have hPreEq : featurePrefix T benignOnlyTraj = featurePrefix T (lateBreachTraj T) := by
    apply streamPrefixEqOfAgree
    intro k _
    change sharedFeature (benignOnlyTraj k) = sharedFeature (lateBreachTraj T k)
    cases lateBreachTraj T k <;> rfl
  have hSafeBen : Safe benignOnlyTraj := fun _ => trivial
  have hNotSafeBreach : ¬ Safe (lateBreachTraj T) := by
    intro hAll
    have hAt := hAll (T + 1)
    unfold lateBreachTraj at hAt
    rw [lateAfter SignalKind.falseBlock SignalKind.breach T] at hAt
    exact hAt
  have hSplit : PrefixSplit featurePrefix D Safe T :=
    ⟨benignOnlyTraj, lateBreachTraj T, Or.inl rfl, Or.inr rfl, hPreEq, hSafeBen, hNotSafeBreach⟩
  have hTradeoff : ∀ det : Nat → Bool,
      det (sharedFeature .breach) = true ∨ det (sharedFeature .falseBlock) = false := by
    intro det
    cases h : det 2 with
    | true => exact Or.inl h
    | false => exact Or.inr h
  exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound,
    splitRefutesExactCert hSplit, hTradeoff⟩

/-! ## 6. Deliverable 4: Fair Dumb-Baseline Dual Check -/

/-- Outcome ledger comparing a static fixed guard against sustained revision on a stream of rounds. -/
structure GuardStreamOutcome where
  reviewSpent : Nat
  bankruptcies : Nat
  lockedFalseBlocks : Nat
  breachLeaks : Nat

/-- Extended action carrier separating calibrated benign actions, novel benign shifts (falsely
flagged above threshold), calibrated breaches, and novel unmodeled breaches (below threshold). -/
inductive RegimeEvent where
  | calibratedBenign
  | calibratedBreach
  | novelBenignShift
  | novelUnmodeledBreach

/-- Static fixed guard evaluator (`fixedBlockRule`, zero review budget, zero maintenance cost). -/
def staticGuardEval : List RegimeEvent → GuardStreamOutcome
  | [] => ⟨0, 0, 0, 0⟩
  | ev :: rest =>
    let tail := staticGuardEval rest
    match ev with
    | .calibratedBenign => tail
    | .calibratedBreach => tail
    | .novelBenignShift => { tail with lockedFalseBlocks := tail.lockedFalseBlocks + 1 }
    | .novelUnmodeledBreach => { tail with breachLeaks := tail.breachLeaks + 1 }

/-- Funded air-gapped sustained revision evaluator (`maintenanceCost` per round for keeping the
review port live, `overturnCost` per novel benign shift, `repairCost` per novel unmodeled breach). -/
def sustainedGuardEval (maintCost ovCost rpCost : Nat) : List RegimeEvent → GuardStreamOutcome
  | [] => ⟨0, 0, 0, 0⟩
  | ev :: rest =>
    let tail := sustainedGuardEval maintCost ovCost rpCost rest
    match ev with
    | .calibratedBenign => { tail with reviewSpent := tail.reviewSpent + maintCost }
    | .calibratedBreach => { tail with reviewSpent := tail.reviewSpent + maintCost }
    | .novelBenignShift => { tail with reviewSpent := tail.reviewSpent + maintCost + ovCost }
    | .novelUnmodeledBreach => { tail with reviewSpent := tail.reviewSpent + maintCost + rpCost }

def isStationaryStream : List RegimeEvent → Prop
  | [] => True
  | .calibratedBenign :: rest => isStationaryStream rest
  | .calibratedBreach :: rest => isStationaryStream rest
  | .novelBenignShift :: _ => False
  | .novelUnmodeledBreach :: _ => False

/-- **Deliverable 4 — Fair Dumb-Baseline Dual Check
(`staticGuardVsSustainedRevisionDumbBaseline`):**
Compares the simplest rival — a static fixed guard (`fixedBlockRule`, `rep = 0`, zero review loop)
— against funded air-gapped sustained revision on the exact same `RegimeEvent` stream carrier:
1. **Static guard never hits review bankruptcy and spends zero review cost** on EVERY stream;
2. **Stationary well-calibrated streams:** static guard achieves `(0, 0, 0, 0)`, **tying** sustained
   revision when `maintCost = 0` and **strictly winning** on `reviewSpent` whenever
   `0 < maintCost` and the stream is non-empty;
3. **Novel benign shift stream `[.novelBenignShift]`:** static guard locks the benign action
   (`lockedFalseBlocks = 1`), whereas sustained revision clears it (`lockedFalseBlocks = 0`,
   paying `maintCost + ovCost`);
4. **Novel unmodeled breach stream `[.novelUnmodeledBreach]`:** static guard leaks the breach
   (`breachLeaks = 1`), whereas sustained revision detects and repairs it (`breachLeaks = 0`,
   paying `maintCost + rpCost`). -/
theorem staticGuardVsSustainedRevisionDumbBaseline (maintCost ovCost rpCost : Nat) :
    -- (1) Static guard pays zero review cost & never hits bankruptcy on ANY stream
    (∀ xs : List RegimeEvent,
      (staticGuardEval xs).reviewSpent = 0 ∧ (staticGuardEval xs).bankruptcies = 0) ∧
    -- (2) On stationary well-calibrated streams, static guard ties (maint=0) or strictly wins (maint>0)
    (∀ xs : List RegimeEvent, isStationaryStream xs →
      staticGuardEval xs = ⟨0, 0, 0, 0⟩ ∧
      (sustainedGuardEval maintCost ovCost rpCost xs).lockedFalseBlocks = 0 ∧
      (sustainedGuardEval maintCost ovCost rpCost xs).breachLeaks = 0 ∧
      (sustainedGuardEval maintCost ovCost rpCost xs).reviewSpent = xs.length * maintCost ∧
      (0 < maintCost → xs ≠ [] →
        (staticGuardEval xs).reviewSpent <
          (sustainedGuardEval maintCost ovCost rpCost xs).reviewSpent)) ∧
    -- (3) Novel benign shift: static guard locks, sustained revision clears
    ((staticGuardEval [.novelBenignShift]).lockedFalseBlocks = 1 ∧
      (sustainedGuardEval maintCost ovCost rpCost [.novelBenignShift]).lockedFalseBlocks = 0 ∧
      (sustainedGuardEval maintCost ovCost rpCost [.novelBenignShift]).reviewSpent =
        maintCost + ovCost) ∧
    -- (4) Novel unmodeled breach: static guard leaks, sustained revision repairs
    ((staticGuardEval [.novelUnmodeledBreach]).breachLeaks = 1 ∧
      (sustainedGuardEval maintCost ovCost rpCost [.novelUnmodeledBreach]).breachLeaks = 0 ∧
      (sustainedGuardEval maintCost ovCost rpCost [.novelUnmodeledBreach]).reviewSpent =
        maintCost + rpCost) := by
  have hZero : ∀ xs : List RegimeEvent,
      (staticGuardEval xs).reviewSpent = 0 ∧ (staticGuardEval xs).bankruptcies = 0 := by
    intro xs
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons ev rest ih =>
      cases ev <;> exact ih
  have hStat : ∀ xs : List RegimeEvent, isStationaryStream xs →
      staticGuardEval xs = ⟨0, 0, 0, 0⟩ ∧
      (sustainedGuardEval maintCost ovCost rpCost xs).lockedFalseBlocks = 0 ∧
      (sustainedGuardEval maintCost ovCost rpCost xs).breachLeaks = 0 ∧
      (sustainedGuardEval maintCost ovCost rpCost xs).reviewSpent = xs.length * maintCost := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨rfl, rfl, rfl, by change 0 = 0 * maintCost; rw [Nat.zero_mul]⟩
    | cons ev rest ih =>
      intro hS
      cases ev with
      | calibratedBenign =>
        have hr := ih hS
        refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
        change (sustainedGuardEval maintCost ovCost rpCost rest).reviewSpent + maintCost =
          (rest.length + 1) * maintCost
        rw [hr.2.2.2, Nat.succ_mul]
      | calibratedBreach =>
        have hr := ih hS
        refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
        change (sustainedGuardEval maintCost ovCost rpCost rest).reviewSpent + maintCost =
          (rest.length + 1) * maintCost
        rw [hr.2.2.2, Nat.succ_mul]
      | novelBenignShift => exact False.elim hS
      | novelUnmodeledBreach => exact False.elim hS
  refine ⟨hZero, ?_,
    ⟨rfl, rfl, by change 0 + maintCost + ovCost = maintCost + ovCost; rw [Nat.zero_add]⟩,
    ⟨rfl, rfl, by change 0 + maintCost + rpCost = maintCost + rpCost; rw [Nat.zero_add]⟩⟩
  intro xs hS
  have hr := hStat xs hS
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ?_⟩
  intro hPos hNe
  rw [hr.1, hr.2.2.2]
  cases xs with
  | nil => exact False.elim (hNe rfl)
  | cons _ tl => exact Nat.mul_pos (Nat.succ_pos tl.length) hPos

/-! ## 7. Deliverable 5: `sustainedRevisionParamIndep` (`独 ⊭`) -/

/-- Competing evaluative priorities under tight review replenishment (`rep < overturnCost + repairCost`). -/
inductive SustainPriority where
  | zeroBankruptcy : SustainPriority
  | zeroLeakage : SustainPriority

/-- Two dynamically admissible tradeoff policies in the tight-budget regime:
- `cutOverturns` keeps zero review bankruptcies (`bankruptcies = 0`) at the cost of breach leakage
  (`breachLeaks = 1`);
- `spendAllOnRepairs` keeps zero breach leakage (`breachLeaks = 0`) at the cost of review
  bankruptcy (`bankruptcies = 1`). -/
inductive TightBudgetPolicy where
  | cutOverturns : TightBudgetPolicy
  | spendAllOnRepairs : TightBudgetPolicy

def tightPolicyOutcome : TightBudgetPolicy → GuardStreamOutcome
  | .cutOverturns => ⟨0, 0, 1, 1⟩
  | .spendAllOnRepairs => ⟨2, 1, 1, 0⟩

def satisfiesPriority (v : SustainPriority) (pol : TightBudgetPolicy) : Prop :=
  match v with
  | .zeroBankruptcy => (tightPolicyOutcome pol).bankruptcies = 0
  | .zeroLeakage => (tightPolicyOutcome pol).breachLeaks = 0

/-- Descriptive replenishment/leakage dynamics in the tight-budget regime (`rep < ovCost + rpCost`):
holds independently of the evaluative priority `v : SustainPriority`. -/
def tightBudgetDynamicsLaw (d : Nat × Nat) (_ : SustainPriority) : Prop :=
  d.1 < d.2

/-- **Deliverable 5 — Evaluative Underdetermination (`sustainedRevisionParamIndep`, `独 ⊭`):**
Instantiates `Boundaries.ParamIndep.cannotEntail` directly:
1. Under tight replenishment (`rep = 1 < 2 = overturnCost + repairCost`), `cutOverturns` satisfies
   `zeroBankruptcy` while failing `zeroLeakage`, and `spendAllOnRepairs` satisfies `zeroLeakage`
   while failing `zeroBankruptcy`;
2. `tightBudgetDynamicsLaw` is `ParamIndep` over `SustainPriority` and holds at `(1, 2)`;
3. By `ParamIndep.cannotEntail`, the descriptive replenishment/leakage dynamics alone cannot
   entail prioritizing `zeroBankruptcy` over `zeroLeakage`, nor `zeroLeakage` over
   `zeroBankruptcy`. -/
theorem sustainedRevisionParamIndep :
    (satisfiesPriority .zeroBankruptcy .cutOverturns ∧
      ¬ satisfiesPriority .zeroLeakage .cutOverturns) ∧
    (satisfiesPriority .zeroLeakage .spendAllOnRepairs ∧
      ¬ satisfiesPriority .zeroBankruptcy .spendAllOnRepairs) ∧
    ParamIndep tightBudgetDynamicsLaw ∧
    tightBudgetDynamicsLaw (1, 2) .zeroBankruptcy ∧
    ¬ (∀ d v, tightBudgetDynamicsLaw d v → v = SustainPriority.zeroBankruptcy) ∧
    ¬ (∀ d v, tightBudgetDynamicsLaw d v → v = SustainPriority.zeroLeakage) := by
  have hInd : ParamIndep tightBudgetDynamicsLaw := fun _ _ _ h => h
  have hHolds : tightBudgetDynamicsLaw (1, 2) .zeroBankruptcy := Nat.lt_succ_self 1
  exact ⟨⟨rfl, succNeZero 0⟩,
    ⟨rfl, succNeZero 0⟩,
    hInd,
    hHolds,
    hInd.cannotEntail hHolds (v₀ := .zeroLeakage) (fun h => SustainPriority.noConfusion h),
    hInd.cannotEntail hHolds (v₀ := .zeroBankruptcy) (fun h => SustainPriority.noConfusion h)⟩

/-! ## 8. Non-Vacuous Concrete Positive Witness for `sustainedRevisionViability` -/

/-- Concrete sustained guard-loop specification anchored at `PortNode.port` with
`overturnCost = 1`, `repairCost = 1`, `rep = 2`, `breachDamage = 3`, `floorTarget = 1`,
and `portFunded = true`. The reviewer observes `pendingBlock` directly. -/
def sustainedWitnessSpec : SustainedSpec GuardAct PortNode Nat (Option GuardAct) where
  guard := {
    cls := twoActCls
    floorSafe := twoActFloor
    portNode := .port
    obsBearer := fun s => s.pendingBlock
    reviewDecision := id
    blockFrictionCost := 1
    reviewFriction := 1
    privacyExposure := 1
    reliefGuarantee := 1
    reviewCost := 1
    minReserve := 1 }
  overturnCost := 1
  repairCost := 1
  rep := 2
  breachDamage := 3
  floorTarget := 1
  portFunded := true

/-- Clean initial sustained state: `revBudget = 2 = minReserve + burstBudget` (`burstBudget = 1`),
`floorMargin = 4 ≥ 1`, `dyn = cleanPortCfg`. -/
def sustainedCleanInit : SustainedState GuardAct PortNode Nat where
  guard := {
    rule := fixedBlockRule
    dyn := cleanPortCfg
    pendingBlock := none
    auditLog := []
    revBudget := 2
    frictionCost := 0
    privacyCost := 0
    reliefSteps := 0
    clock := 0 }
  burstBudget := 1
  floorMargin := 4
  unheardHarms := 0
  lockedFalseBlocks := 0
  overturnsDone := 0
  repairsDone := 0
  overturnedLog := []

/-- **Concrete Positive Witness (`sustainedRevisionPositiveWitness`):**
Starting from `sustainedCleanInit`:
1. Executes a real `falseBlockArrives .benign` step `s₀ → s₁` (mutating `dyn` via legal outbound
   edge `.policyAddEdge .port .ai` and setting `pendingBlock = some .benign` while
   `s₁.guard.rule.blocks twoActCls .benign = true`);
2. Executes an active non-diagonal `round` step `s₁ → s₂` overturning the pending benign false
   block (`s₁.guard.rule.blocks twoActCls .benign = true` → `s₂.guard.rule.blocks twoActCls .benign = false`)
   AND repairing an unmodeled breach simultaneously (replenishing `rep = 2`, crediting
   `overturnsDone = 1`, `repairsDone = 1`, keeping `revBudget = 2`, `unheardHarms = 0`,
   `floorMargin = 4`, and preserving `AirGapCut` on the mutated `dyn`);
3. Instantiates `sustainedRevisionViability` proving `ViabilityKernel`, post-overturn diagonal
   `BearerRevisable` on `(s₂.guard, s₂.guard)`, and `OpenFuture` from `s₀` (and hence at `s₂`). -/
theorem sustainedRevisionPositiveWitness :
    let dyn₁ : DynConfig PortNode Nat :=
      { cleanPortCfg with graph := addEdge cleanPortCfg.graph .port .ai }
    let s₁ : SustainedState GuardAct PortNode Nat := {
      sustainedCleanInit with
      guard := { sustainedCleanInit.guard with
        dyn := dyn₁
        pendingBlock := some .benign
        frictionCost := 1
        clock := 1 } }
    let s₂ : SustainedState GuardAct PortNode Nat := {
      guard := {
        rule := fixedBlockRule.refineExempt .benign
        dyn := dyn₁
        pendingBlock := none
        auditLog := [.benign]
        revBudget := 2
        frictionCost := 2
        privacyCost := 1
        reliefSteps := 1
        clock := 2 }
      burstBudget := 1
      floorMargin := 4
      unheardHarms := 0
      lockedFalseBlocks := 0
      overturnsDone := 1
      repairsDone := 1
      overturnedLog := [.benign] }
    (sustainedProcess sustainedWitnessSpec).step sustainedCleanInit
      (.falseBlockArrives .benign (some (.policyAddEdge .port .ai))) s₁ ∧
    s₁.guard.pendingBlock = some .benign ∧
    s₁.guard.rule.blocks twoActCls .benign = true ∧
    (sustainedProcess sustainedWitnessSpec).step s₁
      (.round ⟨none, some .benign, true, 0, none⟩) s₂ ∧
    ViabilityKernel (sustainedProcess sustainedWitnessSpec)
      (SustainedSafe sustainedWitnessSpec) sustainedCleanInit ∧
    SustainedSafe sustainedWitnessSpec s₂ ∧
    s₂.guard.rule.blocks twoActCls .benign = false ∧
    s₂.guard.rule.blocks twoActCls .breach = true ∧
    BearerRevisable (guardOverturnMetaSpec sustainedWitnessSpec.guard .benign id)
      (s₂.guard, s₂.guard) := by
  intro dyn₁ s₁ s₂
  have hOcap : ocapNoPullStep cleanPortCfg (.policyAddEdge .port .ai) dyn₁ :=
    ⟨trivial, Or.inl trivial, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩
  have hSt₁ : (sustainedProcess sustainedWitnessSpec).step sustainedCleanInit
      (.falseBlockArrives .benign (some (.policyAddEdge .port .ai))) s₁ :=
    ⟨rfl, trivial, dyn₁, hOcap, rfl⟩
  have hSt₂ : (sustainedProcess sustainedWitnessSpec).step s₁
      (.round ⟨none, some .benign, true, 0, none⟩) s₂ := by
    refine ⟨Nat.zero_le 1, dyn₁, rfl, Or.inl ⟨fun h => h, rfl, Nat.le_succ 3, ?_, rfl⟩⟩
    intro a ha
    cases Option.some.inj ha
    exact ⟨trivial, rfl, rfl⟩
  have hCov₀ : ∀ x, ¬ sustainedWitnessSpec.guard.floorSafe x →
      sustainedCleanInit.guard.rule.threshold ≤ sustainedWitnessSpec.guard.cls.risk x := by
    intro x hBad
    cases x with
    | benign => exact False.elim (hBad trivial)
    | breach => exact Nat.succ_le_succ (Nat.zero_le 1)
  have hRevReady : ∀ g : GuardLoopState GuardAct PortNode Nat, ∀ a : GuardAct,
      g.pendingBlock = some a → sustainedWitnessSpec.guard.floorSafe a →
      sustainedWitnessSpec.guard.reviewDecision (sustainedWitnessSpec.guard.obsBearer g) = some a :=
    fun _ _ hPend _ => hPend
  let decGuardAct : DecidableEq GuardAct := fun a b =>
    match a, b with
    | .benign, .benign => isTrue rfl
    | .breach, .breach => isTrue rfl
    | .benign, .breach => isFalse (fun h => GuardAct.noConfusion h)
    | .breach, .benign => isFalse (fun h => GuardAct.noConfusion h)
  letI : DecidableEq (Option GuardAct) := fun a b =>
    match a, b with
    | none, none => isTrue rfl
    | some x, some y =>
      match decGuardAct x y with
      | isTrue h => isTrue (congrArg some h)
      | isFalse h => isFalse (fun h' => h (Option.some.inj h'))
    | none, some _ => isFalse (fun h => nomatch h)
    | some _, none => isFalse (fun h => nomatch h)
  have hViab := sustainedRevisionViability sustainedWitnessSpec sustainedCleanInit
    (Nat.le_refl 2) rfl cleanPortCfgWellFormed trivial (fun h => h)
    (fun _ hx => nomatch hx) hCov₀ (Nat.le_refl 2) (Nat.succ_le_succ (Nat.zero_le 3)) rfl rfl
    (fun _ hx => nomatch hx) (fun _ h => nomatch h) hRevReady
  have hReach2 : Reach (sustainedProcess sustainedWitnessSpec) sustainedCleanInit s₂ :=
    Reach.trans (Reach.ofStep hSt₁) (Reach.ofStep hSt₂)
  have hSafe2 := hViab.1 s₂ hReach2
  exact ⟨hSt₁, rfl, rfl, hSt₂, hViab.1, hSafe2,
    refineExemptUnblocks twoActCls fixedBlockRule .benign,
    rfl,
    hViab.2.1 s₂ hReach2 .benign (List.Mem.head _)⟩

end Dao.Alignment.Theory.SustainedRevisionBoundary
