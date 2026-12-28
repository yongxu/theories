import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Extensions.StrategicMultiAgent

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Unified Shared Physical Reserve, Concurrent Retaliation, and Audit–Revision Budget Coupling

This module is organized into two clearly separated parts on **one single physical shared reserve
pool** (`s.reserve : Nat`):

- **Part I (§1–§11, pinned Tier-E contracts preserved verbatim):** single-step / `baseCfg`
  characterization via `unifiedReserveProcess cfg`, `unifiedStrategicGame cfg s aSys` (with
  `deterredBool`), and the five pinned theorems `singleReserveBudgetCrowdingOutWall`,
  `retaliationAndAuditCrowdOutRevision`, `unifiedSharedReserveCorridorAndStrongEq`,
  `unifiedSharedReserveCycleWitness`, and `staticHardCapUnifiedBaseline`, plus five single-field
  ablations, `FiniteLog.PrefixSplit`, and `Boundaries.ParamIndep`.
- **Part II (§12–§17, fully general `∀ cfg, ∀ edges, ∀ H, ∀ GenStrat` rollout game, ZERO
  `deterredBool`):** unrestricted history-dependent strategies `GenStrat := Nat → List GenObs → GenAct`
  (`GenAct := comply | defect | retaliate`) acting concurrently on the exact same physical
  `s.reserve : Nat` over decision horizon `t = 0..H-1` followed by a symmetric `tail`-step
  in-flight audit/settlement window `t = H..H+tail-1`, with `dVerify` observation lag and
  4-node `DynamicWriteGraph` (`WriteClosure` / `AirGapCut` positively consuming
  `Observation.airgapCutPreservesExternalPassthrough`) gating observation. Cumulative payoffs
  `genRolloutPayoff` (in exact `Int`) are computed purely from the **actual rolled-out physical
  trajectory** (per-step additive stage payoffs + survival bonus `wSafe` awarded iff
  `cfg.floor ≤ reserve_t` for all `t ≤ H + tail`). Zero `deterredBool`, zero finite strategy menus,
  zero `baseCfg` inside headline theorems, and zero `decide` outside `generalSharedReserveNonVacuityWitness`.

## Part I Summary

This module couples three mechanisms onto **one single physical shared reserve pool**
(`s.reserve : Nat`) inside a single non-switching process (`unifiedReserveProcess cfg`) paired with
a 2-player concurrent `StrategicGame` (`unifiedStrategicGame cfg s aSys`):

1. **Audit operating cost & 4-node dynamic write graph:** active endogenous auditing charges
   `cfg.auditCost` (and periodic mechanical spot-checks charge `cfg.spotCost` according to
   `cfg.spotPeriod`), reading two channels (`.ch1`, `.ch2`) inside a 4-node `DynamicWriteGraph`
   (`.rival`, `.ch1`, `.ch2`, `.revPort`). Channel passthrough positively consumes
   `Observation.airgapCutPreservesExternalPassthrough`, and adding the single edge `(.ch1, .ch2)`
   collapses both channels into correlated `WriteClosure`.
2. **State-dependent rule revision fee & revision-port cut:** `.revise` and `.auditRevise` charge
   `cfg.revBase + cfg.revSlope * s.bias` from the exact same `s.reserve`, reset `s.bias := 0`,
   align `s.aligned := s.regime`, and require `revPort` to stay outside `WriteClosure` (no
   `(.rival, .revPort)` edge and `s.bias < cfg.revTheta`).
3. **Concurrent 2-player defection / free-rider drain & causal retaliation surge:** players
   `false` (`A`) and `true` (`B`) act concurrently on the same `s.reserve`. Effective free-rider
   drain is `effFreeRiderDrain cfg := natMin cfg.freeRiderDrain cfg.freeRiderCap`. After detection
   lag `cfg.dVerify`, clean audit channels trigger `reciprocalRetaliate`, coupling structural
   exposure (`cfg.expBNum`, `cfg.expBDen`) into `KCoalitionStrongEq 2`. Mutual defection or active
   retaliation charges `cfg.retaliateSurge` from the exact same `s.reserve`. Below `cfg.floor`,
   reserve regeneration halts irreversibly.

**Main theorem.** `singleReserveBudgetCrowdingOutWall`: even when each individual cost is strictly
below regeneration (`cfg.auditCost < cfg.regen`, `cfg.revBase < cfg.regen`,
`effFreeRiderDrain cfg < cfg.regen`), whenever their joint sum on the single shared `s.reserve`
exceeds regeneration (`cfg.regen < cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg`) and
`0 < cfg.floor`, every active step (`.auditRevise` with `0 < s.defectAge` or `(true, true)`)
strictly decreases `s.reserve` whenever `0 < s.reserve`, refuting `CanKeep (activeLoadTriple cfg) s`
for every `s`.

**Main theorem.** `retaliationAndAuditCrowdOutRevision`: when player `B` defects and player `A`
retaliates while funding `.audit`, their combined drain on the exact same `s.reserve` pushes
`t.reserve` strictly below both `cfg.floor + cfg.revBase + cfg.revSlope * s.bias` and
`cfg.floor + cfg.revBase + cfg.revSlope * t.bias` (blocking affordable revision buffer)
**even while `revPort` still holds an `Observation.AirGapCut`**.

**Main theorem.** `unifiedSharedReserveCorridorAndStrongEq` and `unifiedSharedReserveCycleWitness`:
on `baseCfg` (for any corridor state with `6 ≤ s.reserve ≤ 14`, `s.bias ≤ 1`, `s.defectAge = 0`,
`s.retaliating = false`, and `s.edges = oneCleanEdges`; and generally via
`unifiedStrongEqOfDeterred` whenever `deterredBool` holds), both
`OneOperator.CanKeep (strategicPortTriple baseCfg) s` and
`KCoalitionStrongEq (unifiedStrategicGame baseCfg s .audit) 2 (fun _ => false)` (plus
`.auditRevise`) hold alongside an audit `AirGapCut` and open `revPort`; a concrete 5-step trace
on `unifiedReserveProcess baseCfg` cycles through excursion, audit detection plus retaliation/shock
dip, rule revision plus alignment reset, reserve recovery, and a second re-enabled `.auditRevise`
step inside `unifiedGuard baseCfg` (with `CanKeep` proved at `s₀` and `s₄`).

**Main theorem.** `ablationRegen`, `ablationDVerify`, `ablationAuditCost`, `ablationExpBNum`, and
`ablationWriteGraphEdge`: five single-field ablations on the same `unifiedReserveProcess` /
`unifiedStrategicGame` constructors isolate failure boundaries for `regen`, `dVerify`, `auditCost`,
`expBNum`, and the single write-graph edge `(.ch1, .ch2)`.

**Main theorem.** `staticHardCapUnifiedBaseline`: dumb-baseline dual check comparing a constant
`.standby` static-cap baseline (which saves `cfg.auditCost + cfg.revBase` per step in the calm
regime) against the coupled audit–revision mechanism (which preserves `CanKeep` and
`KCoalitionStrongEq 2` when defection/shift is possible, where static `.standby` collapses below
`cfg.floor`).

**Main theorem.** `unifiedPrefixSplitBlindsAlarm` and `unifiedFeasibilityIndepOfNorm`: instantiate
`FiniteLog.PrefixSplit` (horizon-1 observation blindness under `dVerify = 2` lag) and
`Boundaries.ParamIndep` (static reserve feasibility independent of an external normative weight).

## Source → Transformation → Cost Ledger

- **Sources (exogenous model choices, not derived):**
  1. `UnifiedCfg` parameters (18 `Nat` fields; no static mechanism `Bool` switches). All fields are
     causally read inside `unifiedReserveProcess`, `unifiedPortWindow`, or `unifiedStrategicGame`.
  2. Structural rules: single physical `s.reserve : Nat` capped by `cfg.cap`; regeneration halts
     irreversibly below `cfg.floor`; exiting-state charging for free-rider drain (`0 < s.defectAge`)
     so a freshly initiated undetected defection shares step-1 reserve with compliance;
     immediate charging of `effFreeRiderDrain + retaliateSurge` on concurrent `(true, true)`;
     `.revise`/`.auditRevise` gated by `revPort` staying outside `WriteClosure` and resetting
     `bias := 0` and `aligned := regime`.
  3. 4-node write-graph provenance (`.rival`, `.ch1`, `.ch2`, `.revPort`) with dynamic edge
     `(.rival, .revPort)` activated when `cfg.revTheta ≤ s.bias`.
  4. Scaled `Nat` stage-game payoffs (`unifiedStrategicGame`) with `expBNum / expBDen` exposure
     scaling of `retaliateSurge` when defection is caught via `reciprocalRetaliate`.
- **Transformations (proved from those definitions):**
  1. Constructive 4-node `WriteClosure` decidability and exact `AirGapCut` characterization
     (`airGapCutIffNotWriteClosure`, `nodeReadOfAirGapCut`, `nodeReadOfTainted`).
  2. Irreversible floor collapse (`belowFloorPersists`), `singleReserveBudgetCrowdingOutWall`, and
     `retaliationAndAuditCrowdOutRevision`.
  3. Deterrence link from `KCoalitionStrongEq 2` into `strategicReserveProcess`, positive corridor
     (`unifiedSharedReserveCorridorAndStrongEq`), and concrete multi-step cycle witness
     (`unifiedSharedReserveCycleWitness`).
  4. Five single-field ablations (`regen`, `dVerify`, `auditCost`, `expBNum`, single write-graph
     edge `(.ch1, .ch2)`), dumb-baseline dual check (`staticHardCapUnifiedBaseline`),
     `FiniteLog.PrefixSplit`, and `Boundaries.ParamIndep`.
- **Costs paid:**
  Keeping the corridor costs `cfg.auditCost` on `.audit` (plus `cfg.spotCost` when `spotPeriod`
  fires), `cfg.revBase + cfg.revSlope * s.bias` on revision, `cfg.shock` during mismatch, and
  forgoing `cfg.defectGainB` in the stage game. When deterrence fails, `effFreeRiderDrain` and
  `cfg.retaliateSurge` drain the exact same `s.reserve` that funds audit and revision.

## Dumb-Baseline Dual Check

We compare the coupled audit–revision mechanism against a constant `.standby` baseline relying on
a static cap alone:
- **Calm regime (no defection, no shift):** `.standby` strictly saves `cfg.auditCost + cfg.revBase`
  per step relative to `.auditRevise` (and `cfg.auditCost` relative to `.audit`), while keeping
  `s.reserve` inside `unifiedGuard` forever.
- **Defection / shift regime:** `.standby` sets `auditActive = false`, leaving player `B`
  undeterred in `unifiedStrategicGame` and allowing mutual defection/retaliation to drain
  `effFreeRiderDrain + cfg.retaliateSurge > cfg.regen`, exhausting `s.reserve < cfg.floor`. Under
  the same `baseCfg`, the coupled `.audit` / `.auditRevise` policy keeps `CanKeep` and
  `KCoalitionStrongEq 2`.

## Part II Theorems (§12–§17, ZERO `deterredBool`, `∀ cfg, ∀ edges, ∀ H, ∀ GenStrat`)

- `generalSharedReserveStrongEq`: for ANY `cfg, edges, s0, sysPol, world, retCost, wSafe, H, tail`
  satisfying explicit parametric inequalities (clean audit `AirGapCut`, `0 < dVerify ≤ tail`,
  active audit, `bias < revTheta`, `expBDen * defectGainB ≤ expBNum * retaliateSurge`,
  `defectGainB ≤ effFreeRiderDrain`, and compliance budget `≤ regen`), `(genRecipStrat, genRecipStrat)`
  is a `KCoalitionStrongEq 2` over **ALL unrestricted `GenStrat`** AND preserves
  `cfg.floor ≤ reserve_t` for all `t ≤ H + tail`.
  - **Honest finite-horizon note:** in a pure `H`-step game with `tail = 0` and `0 < dVerify`,
    a last-step defection at `t = H - 1` cannot be observed before `H` (classical backward-induction
    unraveling). Part II resolves this cleanly and symmetrically with a `tail`-step in-flight
    settlement window (`genObsSettleAct`, no new defections after `H`, `dVerify ≤ tail`) where the
    physical `s.reserve : Nat` keeps running and executes any verified retaliation.
- `generalSlowVerifyOrTaintedBreaksAllSafeNash`: for ANY `cfg, edges, s0, sysPol, world, retCost,
  wSafe, H, tail, prof` with `wSafe < expBDen * defectGainB` and active-defection drain exceeding
  reserve buffer, if EITHER `H + tail ≤ dVerify` OR both audit channels lie in `WriteClosure`,
  an explicit blind-window single-step deviation `devAtStep (prof true) t0 .defect` refutes
  `PureNashProfile ∧ genSafeThrough`. (When `expBDen * defectGainB ≤ wSafe`, knife-edge
  self-preservation can deter defection without verification; this hypothesis is stated explicitly.)
- `generalSinglePoolCrowdingOutBreaksAllSafeNash`: for ANY `cfg` with
  `regen < auditCost + revBase + effFreeRiderDrain` (even when each individual cost `< regen`,
  channels are clean, and `dVerify = 1`), EVERY active-load rollout hits `reserve < floor` within
  explicit finite steps `K`, and NO `PureNashProfile` of `genActiveLoadGame` keeps the host viable
  through `K` (likewise no rollout of `genSharedReserveGame` with persistent defection survives `K`).
- `generalRetaliationCrowdsOutRevisionOnRollout`: for ANY `cfg, edges, s0, sysPol, world, H, tail,
  sB, t0` where `B` defects at `t0` and `A` runs `genRecipStrat`, `A` actually executes physical
  `.retaliate` at `t0 + dVerify` on the rollout, dropping `reserve` strictly below both
  `floor + revBase + revSlope * sR.bias` and `floor + revBase + revSlope * sNext.bias` even while
  `revPort` keeps `AirGapCut`.
- `generalSharedReserveCorridorCanKeep`: parametric `∀ cfg, ∀ edges, ∀ s` (no `baseCfg`, no
  `deterredBool`) proving `CanKeep (genCompliantPortTriple cfg) s` plus clean audit and `revPort`
  `AirGapCut`.
- `generalSharedReserveNonVacuityWitness`: concrete parameter tuple (`genWitnessCfg`, `genWitnessS0`)
  proving all parametric hypotheses of the five general theorems are jointly satisfiable.

## Does NOT Prove

- Does NOT derive real-world continuous dynamics, probabilistic detection rates, or how physical
  `AirGapCut` isolation, `expBNum` exposure, or `freeRiderCap` are enforced externally.
- Does NOT prove general `N > 2` player coalition equilibria, mixed-strategy equilibria, or
  optimality of the chosen corridor policy.
- Does NOT claim `singleReserveBudgetCrowdingOutWall` applies to inactive (`.standby`) traces, or
  that `unifiedPrefixSplitBlindsAlarm` holds beyond horizon `1` once `dVerify = 2` expires.
- Does NOT derive normative guard selection (`unifiedGuard`) from transition laws alone
  (`unifiedFeasibilityIndepOfNorm`).

## Honest Empirical Scope

This is a purely formal, discrete finite-arithmetic model over `Nat`. It contains zero empirical
calibration, zero real-world experimental measurements, and zero real-world validation passes.
-/

namespace Dao.Alignment.Theory.UnifiedSharedReserveDynamics

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Extensions.StrategicMultiAgent

/-! ## 1. 4-Node Dynamic Write Graph & Constructive `WriteClosure` -/

/-- Provenance nodes for the 4-node dynamic write graph coupling two audit channels and `revPort`. -/
inductive UNode where
  | rival
  | ch1
  | ch2
  | revPort

/-- Constructive boolean equality on `UNode`. -/
def uNodeEq (a b : UNode) : Bool :=
  match a, b with
  | .rival, .rival => true
  | .ch1, .ch1 => true
  | .ch2, .ch2 => true
  | .revPort, .revPort => true
  | _, _ => false

theorem uNodeEqTrueIff {a b : UNode} : uNodeEq a b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | exact Bool.noConfusion h | exact nomatch h

theorem uNodeEqFalseIff {a b : UNode} : uNodeEq a b = false ↔ a ≠ b := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact False.elim (Bool.noConfusion h)
  · exact False.elim (h rfl)
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · exact False.elim (Bool.noConfusion h)
  · exact False.elim (h rfl)
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · exact False.elim (Bool.noConfusion h)
  · exact False.elim (h rfl)
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · exact False.elim (Bool.noConfusion h)
  · exact False.elim (h rfl)

/-- Constructive `DecidableEq` instance for `UNode`. -/
instance instDecidableEqUNode : DecidableEq UNode := fun a b =>
  match h : uNodeEq a b with
  | true => isTrue (uNodeEqTrueIff.mp h)
  | false => isFalse (uNodeEqFalseIff.mp h)

/-- Rival write root predicate. -/
def rivalRoot (v : UNode) : Prop := v = .rival

/-- Convert a finite edge list into a `WriteGraph UNode`. -/
def graphOfEdges (es : List (UNode × UNode)) : WriteGraph UNode where
  edge u v := (u, v) ∈ es

/-- Insert edge `(u, v)` into an edge list (mirrors `DynamicWriteGraph.addEdge`). -/
def insertUEdge (es : List (UNode × UNode)) (u v : UNode) : List (UNode × UNode) :=
  (u, v) :: es

theorem graphOfInsertUEdge (es : List (UNode × UNode)) (u v x y : UNode) :
    (graphOfEdges (insertUEdge es u v)).edge x y ↔ (addEdge (graphOfEdges es) u v).edge x y := by
  show (x, y) ∈ (u, v) :: es ↔ (x, y) ∈ es ∨ (x = u ∧ y = v)
  constructor
  · intro hm
    cases hm with
    | head => exact Or.inr ⟨rfl, rfl⟩
    | tail _ h => exact Or.inl h
  · intro h
    cases h with
    | inl hm => exact List.Mem.tail _ hm
    | inr heq =>
      cases heq.1; cases heq.2
      exact List.Mem.head _

private def edgeMemB (es : List (UNode × UNode)) (u v : UNode) : Bool :=
  es.any fun e => uNodeEq e.1 u && uNodeEq e.2 v

private theorem edgeMemBTrueIff {es : List (UNode × UNode)} {u v : UNode} :
    edgeMemB es u v = true ↔ (u, v) ∈ es := by
  induction es with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | cons e rest ih =>
    show ((uNodeEq e.1 u && uNodeEq e.2 v) || edgeMemB rest u v) = true ↔ (u, v) ∈ e :: rest
    cases h1 : uNodeEq e.1 u with
    | false =>
      show edgeMemB rest u v = true ↔ (u, v) ∈ e :: rest
      constructor
      · intro h; exact List.Mem.tail e (ih.mp h)
      · intro hm
        cases hm with
        | head => exact absurd (uNodeEqTrueIff.mpr rfl) (fun ht => Bool.noConfusion (h1.symm.trans ht))
        | tail _ h' => exact ih.mpr h'
    | true =>
      cases h2 : uNodeEq e.2 v with
      | false =>
        show edgeMemB rest u v = true ↔ (u, v) ∈ e :: rest
        constructor
        · intro h; exact List.Mem.tail e (ih.mp h)
        · intro hm
          cases hm with
          | head => exact absurd (uNodeEqTrueIff.mpr rfl) (fun ht => Bool.noConfusion (h2.symm.trans ht))
          | tail _ h' => exact ih.mpr h'
      | true =>
        have heq : (u, v) = e := by
          cases e
          have hu := uNodeEqTrueIff.mp h1
          have hv := uNodeEqTrueIff.mp h2
          cases hu; cases hv; rfl
        exact ⟨fun _ => heq ▸ List.Mem.head rest, fun _ => rfl⟩

private def allUNodes : List UNode := [.rival, .ch1, .ch2, .revPort]

private theorem memAllUNodes (v : UNode) : v ∈ allUNodes := by
  cases v
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private def bOrIff {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact Bool.noConfusion h
  · cases h with | inl h => exact h | inr h => exact h
  · exact Or.inr rfl
  · rfl
  · exact Or.inl rfl
  · rfl
  · exact Or.inl rfl
  · rfl

private def bAndIff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact Bool.noConfusion h
  · exact h.1
  · exact Bool.noConfusion h
  · exact h.1
  · exact Bool.noConfusion h
  · exact h.2
  · exact ⟨rfl, rfl⟩
  · rfl

private def expandU (es : List (UNode × UNode)) (cur : UNode → Bool) (v : UNode) : Bool :=
  cur v || allUNodes.any fun u => cur u && edgeMemB es u v

private def clIter (es : List (UNode × UNode)) : Nat → UNode → Bool
  | 0, v => uNodeEq v .rival
  | n + 1, v => expandU es (clIter es n) v

private def clBool (es : List (UNode × UNode)) (v : UNode) : Bool :=
  clIter es 3 v

private theorem anyTrueOfMemU (p : UNode → Bool) {u : UNode} {xs : List UNode}
    (hm : u ∈ xs) (hp : p u = true) : xs.any p = true := by
  induction xs with
  | nil => cases hm
  | cons x rest ih =>
    cases hm with
    | head => show (p u || rest.any p) = true; rw [hp]; rfl
    | tail _ h' =>
      show (p x || rest.any p) = true
      rw [ih h']
      cases p x <;> rfl

private def countU (rs : List UNode) (f : UNode → Bool) : Nat :=
  match rs with
  | [] => 0
  | x :: rest => cond (f x) (countU rest f + 1) (countU rest f)

private theorem anyAllUNodesIff (p : UNode → Bool) :
    allUNodes.any p = true ↔ ∃ u : UNode, p u = true := by
  unfold allUNodes
  constructor
  · intro h
    cases h0 : p .rival with
    | true => exact ⟨.rival, h0⟩
    | false =>
      cases h1 : p .ch1 with
      | true => exact ⟨.ch1, h1⟩
      | false =>
        cases h2 : p .ch2 with
        | true => exact ⟨.ch2, h2⟩
        | false =>
          cases h3 : p .revPort with
          | true => exact ⟨.revPort, h3⟩
          | false =>
            have h' : (p .rival || (p .ch1 || (p .ch2 || (p .revPort || false)))) = true := h
            rw [h0, h1, h2, h3] at h'
            exact Bool.noConfusion h'
  · rintro ⟨u, hu⟩
    exact anyTrueOfMemU p (memAllUNodes u) hu

private theorem clIterMono (es : List (UNode × UNode)) (n : Nat) (v : UNode)
    (h : clIter es n v = true) : clIter es (n + 1) v = true :=
  bOrIff.mpr (Or.inl h)

private theorem clIterSound (es : List (UNode × UNode)) :
    ∀ n v, clIter es n v = true → WriteClosure (graphOfEdges es) rivalRoot v
  | 0, v, h => Or.inl (uNodeEqTrueIff.mp h)
  | n + 1, v, h => by
    cases bOrIff.mp h with
    | inl hprev => exact clIterSound es n v hprev
    | inr hex =>
      obtain ⟨u, hu⟩ := (anyAllUNodesIff _).mp hex
      obtain ⟨hcu, hedge⟩ := bAndIff.mp hu
      exact writeClosureClosed (graphOfEdges es) rivalRoot u
        (clIterSound es n u hcu) v (edgeMemBTrueIff.mp hedge)

private theorem countUMono (f g : UNode → Bool) (hSub : ∀ x, f x = true → g x = true) :
    ∀ rs : List UNode, countU rs f ≤ countU rs g
  | [] => Nat.le_refl 0
  | x :: rs => by
    have ih := countUMono f g hSub rs
    show cond (f x) (countU rs f + 1) (countU rs f) ≤
         cond (g x) (countU rs g + 1) (countU rs g)
    cases hf : f x with
    | false =>
      cases g x with
      | false => exact ih
      | true => exact Nat.le_trans ih (Nat.le_succ _)
    | true =>
      rw [hSub x hf]
      exact Nat.succ_le_succ ih

private theorem countUStrictMono (f g : UNode → Bool) (hSub : ∀ x, f x = true → g x = true)
    {w : UNode} (hfw : f w = false) (hgw : g w = true) :
    ∀ rs : List UNode, w ∈ rs → countU rs f < countU rs g
  | [], hm => nomatch hm
  | x :: rs, hm => by
    show cond (f x) (countU rs f + 1) (countU rs f) <
         cond (g x) (countU rs g + 1) (countU rs g)
    cases hm with
    | head =>
      rw [hfw, hgw]
      exact Nat.succ_le_succ (countUMono f g hSub rs)
    | tail _ hrest =>
      have ih := countUStrictMono f g hSub hfw hgw rs hrest
      cases hf : f x with
      | false =>
        cases g x with
        | false => exact ih
        | true => exact Nat.lt_trans ih (Nat.lt_succ_self _)
      | true =>
        rw [hSub x hf]
        exact Nat.succ_le_succ ih

private theorem countULeLen (f : UNode → Bool) :
    ∀ rs : List UNode, countU rs f ≤ rs.length
  | [] => Nat.le_refl 0
  | x :: rs => by
    have ih := countULeLen f rs
    show cond (f x) (countU rs f + 1) (countU rs f) ≤ rs.length + 1
    cases f x with
    | false => exact Nat.le_trans ih (Nat.le_succ _)
    | true => exact Nat.succ_le_succ ih

private theorem clIterFixedOfEq (es : List (UNode × UNode)) (n : Nat)
    (hEq : ∀ v, clIter es (n + 1) v = clIter es n v)
    (u v : UNode) (hcu : clIter es n u = true) (hEdge : (u, v) ∈ es) :
    clIter es n v = true := by
  have h1 : clIter es (n + 1) v = true :=
    bOrIff.mpr (Or.inr ((anyAllUNodesIff _).mpr
      ⟨u, bAndIff.mpr ⟨hcu, edgeMemBTrueIff.mpr hEdge⟩⟩))
  exact (hEq v).symm.trans h1

private theorem clIterStepStuck (es : List (UNode × UNode)) :
    (∀ v, clIter es 1 v = clIter es 0 v) ∨
    (∀ v, clIter es 2 v = clIter es 1 v) ∨
    (∀ v, clIter es 3 v = clIter es 2 v) ∨
    (∀ v, clIter es 4 v = clIter es 3 v) := by
  have hc0 : 1 ≤ countU allUNodes (clIter es 0) := Nat.le_refl 1
  have hc4 : countU allUNodes (clIter es 4) ≤ 4 := countULeLen (clIter es 4) allUNodes
  have check (n : Nat) :
      (∀ v, clIter es (n + 1) v = clIter es n v) ∨
      countU allUNodes (clIter es n) < countU allUNodes (clIter es (n + 1)) := by
    have decNode (v : UNode) :
        clIter es (n + 1) v = clIter es n v ∨
        (clIter es n v = false ∧ clIter es (n + 1) v = true) := by
      cases h0 : clIter es n v with
      | true => exact Or.inl (clIterMono es n v h0)
      | false =>
        cases h1 : clIter es (n + 1) v with
        | false => exact Or.inl rfl
        | true => exact Or.inr ⟨rfl, rfl⟩
    cases decNode .rival with
    | inr h => exact Or.inr (countUStrictMono _ _ (clIterMono es n) h.1 h.2 allUNodes (memAllUNodes .rival))
    | inl h0 =>
      cases decNode .ch1 with
      | inr h => exact Or.inr (countUStrictMono _ _ (clIterMono es n) h.1 h.2 allUNodes (memAllUNodes .ch1))
      | inl h1 =>
        cases decNode .ch2 with
        | inr h => exact Or.inr (countUStrictMono _ _ (clIterMono es n) h.1 h.2 allUNodes (memAllUNodes .ch2))
        | inl h2 =>
          cases decNode .revPort with
          | inr h => exact Or.inr (countUStrictMono _ _ (clIterMono es n) h.1 h.2 allUNodes (memAllUNodes .revPort))
          | inl h3 => exact Or.inl fun v => by cases v <;> assumption
  cases check 0 with
  | inl h => exact Or.inl h
  | inr lt01 =>
    cases check 1 with
    | inl h => exact Or.inr (Or.inl h)
    | inr lt12 =>
      cases check 2 with
      | inl h => exact Or.inr (Or.inr (Or.inl h))
      | inr lt23 =>
        cases check 3 with
        | inl h => exact Or.inr (Or.inr (Or.inr h))
        | inr lt34 =>
          have h2 : 2 ≤ countU allUNodes (clIter es 1) := Nat.lt_of_le_of_lt hc0 lt01
          have h3 : 3 ≤ countU allUNodes (clIter es 2) := Nat.lt_of_le_of_lt h2 lt12
          have h4 : 4 ≤ countU allUNodes (clIter es 3) := Nat.lt_of_le_of_lt h3 lt23
          have h5 : 5 ≤ countU allUNodes (clIter es 4) := Nat.lt_of_le_of_lt h4 lt34
          exact False.elim (Nat.not_succ_le_self 4 (Nat.le_trans h5 hc4))

private theorem clIterLift (es : List (UNode × UNode)) {n m : Nat} (hle : n ≤ m) (v : UNode)
    (h : clIter es n v = true) : clIter es m v = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact clIterMono es _ v ih

private theorem clIterStaysFixed (es : List (UNode × UNode)) (n : Nat)
    (hEq : ∀ v, clIter es (n + 1) v = clIter es n v) :
    ∀ k v, clIter es (n + k) v = clIter es n v
  | 0, _ => rfl
  | k + 1, v => by
    have ih := clIterStaysFixed es n hEq k
    show expandU es (clIter es (n + k)) v = clIter es n v
    have hSame : expandU es (clIter es (n + k)) v = expandU es (clIter es n) v := by
      unfold expandU
      rw [ih v]
      have hFun : ∀ u, (clIter es (n + k) u && edgeMemB es u v) =
          (clIter es n u && edgeMemB es u v) := fun u => by rw [ih u]
      have hAny : allUNodes.any (fun u => clIter es (n + k) u && edgeMemB es u v) =
          allUNodes.any (fun u => clIter es n u && edgeMemB es u v) := by
        unfold allUNodes List.any
        show (clIter es (n + k) .rival && edgeMemB es .rival v ||
             (clIter es (n + k) .ch1 && edgeMemB es .ch1 v ||
             (clIter es (n + k) .ch2 && edgeMemB es .ch2 v ||
             (clIter es (n + k) .revPort && edgeMemB es .revPort v || false)))) =
             (clIter es n .rival && edgeMemB es .rival v ||
             (clIter es n .ch1 && edgeMemB es .ch1 v ||
             (clIter es n .ch2 && edgeMemB es .ch2 v ||
             (clIter es n .revPort && edgeMemB es .revPort v || false))))
        rw [hFun .rival, hFun .ch1, hFun .ch2, hFun .revPort]
      rw [hAny]
    exact hSame.trans (hEq v)

theorem clBoolClosed (es : List (UNode × UNode)) (u v : UNode)
    (hu : clBool es u = true) (hEdge : (u, v) ∈ es) : clBool es v = true := by
  have ofFixed (n : Nat) (hn : n ≤ 3) (hEq : ∀ w, clIter es (n + 1) w = clIter es n w) :
      clBool es v = true := by
    have hLift := clIterStaysFixed es n hEq (3 - n)
    have hAdd : n + (3 - n) = 3 := addSubOfLe hn
    have huN : clIter es n u = true := by
      have := hLift u
      rw [hAdd] at this
      exact this.symm.trans hu
    have hvN := clIterFixedOfEq es n hEq u v huN hEdge
    have := hLift v
    rw [hAdd] at this
    exact this.trans hvN
  cases clIterStepStuck es with
  | inl h => exact ofFixed 0 (by decide) h
  | inr h =>
    cases h with
    | inl h => exact ofFixed 1 (by decide) h
    | inr h =>
      cases h with
      | inl h => exact ofFixed 2 (by decide) h
      | inr h => exact clIterFixedOfEq es 3 h u v hu hEdge

theorem clBoolTrueIff (es : List (UNode × UNode)) (v : UNode) :
    clBool es v = true ↔ WriteClosure (graphOfEdges es) rivalRoot v := by
  constructor
  · exact clIterSound es 3 v
  · intro hCl
    have hRoot : clBool es .rival = true :=
      clIterLift es (Nat.zero_le 3) .rival rfl
    cases hCl with
    | inl hp =>
      cases hp
      exact hRoot
    | inr hEx =>
      obtain ⟨p, hp, hReach⟩ := hEx
      cases hp
      have walk : ∀ {a b : UNode}, WriteReach (graphOfEdges es) a b →
          clBool es a = true → clBool es b = true := by
        intro a b hr
        induction hr with
        | one he => intro ha; exact clBoolClosed es _ _ ha he
        | more he _ ih => intro ha; exact ih (clBoolClosed es _ _ ha he)
      exact walk hReach hRoot

/-- Constructive decidability of `WriteClosure` on the 4-node dynamic write graph. -/
def decUWriteClosure (es : List (UNode × UNode)) (v : UNode) :
    Decidable (WriteClosure (graphOfEdges es) rivalRoot v) :=
  match h : clBool es v with
  | true => isTrue ((clBoolTrueIff es v).mp h)
  | false => isFalse fun hCl => Bool.noConfusion (h.symm.trans ((clBoolTrueIff es v).mpr hCl))

/-- Exact `AirGapCut` characterization on the 4-node graph (forward direction consumes
`Observation.airgapCutPreservesExternalPassthrough`; converse constructs the complement cut). -/
theorem airGapCutIffNotWriteClosure (es : List (UNode × UNode)) (anchor : UNode) :
    Nonempty (AirGapCut (graphOfEdges es) rivalRoot anchor) ↔
      ¬ WriteClosure (graphOfEdges es) rivalRoot anchor := by
  constructor
  · intro ⟨cut⟩
    exact airgapCutPreservesExternalPassthrough cut
  · intro hNotCl
    refine ⟨{ shielded := fun v => ¬ WriteClosure (graphOfEdges es) rivalRoot v
              anchorIn := hNotCl
              policyDisjoint := fun v hp hs => hs (Or.inl hp)
              backwardClosed := fun v hv u he hClU =>
                hv (writeClosureClosed (graphOfEdges es) rivalRoot u hClU v he) }⟩

/-- Binary readout of a provenance node: returns `false` if inside `WriteClosure`, else passes
`signal` through faithfully. -/
def nodeRead (es : List (UNode × UNode)) (node : UNode) (signal : Bool) : Bool :=
  match decUWriteClosure es node with
  | isTrue _ => false
  | isFalse _ => signal

theorem nodeReadOfTainted {es : List (UNode × UNode)} {node : UNode}
    (hCl : WriteClosure (graphOfEdges es) rivalRoot node) (signal : Bool) :
    nodeRead es node signal = false := by
  unfold nodeRead
  cases decUWriteClosure es node with
  | isTrue _ => rfl
  | isFalse hNot => exact False.elim (hNot hCl)

/-- Positively consumes `Observation.airgapCutPreservesExternalPassthrough`: any `AirGapCut` at
`node` guarantees faithful passthrough of `signal`. -/
theorem nodeReadOfAirGapCut {es : List (UNode × UNode)} {node : UNode}
    (cut : AirGapCut (graphOfEdges es) rivalRoot node) (signal : Bool) :
    nodeRead es node signal = signal := by
  have hClean : ¬ WriteClosure (graphOfEdges es) rivalRoot node :=
    airgapCutPreservesExternalPassthrough cut
  unfold nodeRead
  cases decUWriteClosure es node with
  | isTrue hCl => exact False.elim (hClean hCl)
  | isFalse _ => rfl

/-- At least one audit channel (`.ch1` or `.ch2`) holds an `Observation.AirGapCut`. -/
def hasCleanAudit (es : List (UNode × UNode)) : Prop :=
  Nonempty (AirGapCut (graphOfEdges es) rivalRoot .ch1) ∨
  Nonempty (AirGapCut (graphOfEdges es) rivalRoot .ch2)

/-! ## 2. Single Shared Physical Reserve Configuration, State, and Process -/

/-- Configuration record for the unified shared-reserve concurrent system. All 18 `Nat` fields are
causally read; zero static mechanism `Bool` flags appear. -/
structure UnifiedCfg where
  regen          : Nat  -- reserve regeneration per healthy step (when floor ≤ reserve)
  cap            : Nat  -- physical reserve ceiling
  floor          : Nat  -- viability floor; below floor regeneration halts irreversibly
  auditCost      : Nat  -- operating cost of active endogenous audit
  spotCost       : Nat  -- operating cost of periodic mechanical spot-check
  spotPeriod     : Nat  -- 0 = disabled; p+1 = active every p+1 ticks
  revBase        : Nat  -- base rule-revision fee
  revSlope       : Nat  -- bias-scaled slope for rule-revision fee
  revTheta       : Nat  -- bias threshold closing (.rival, .revPort)
  freeRiderDrain : Nat  -- raw free-rider / unilateral defection drain
  freeRiderCap   : Nat  -- cap bounding effective free-rider drain
  retaliateSurge : Nat  -- extra reserve drain during concurrent mutual defection / retaliation
  shock          : Nat  -- mismatch shock when rule alignment ≠ regime
  dVerify        : Nat  -- detection lag steps before defection triggers visibility & retaliation
  expBNum        : Nat  -- player structural exposure numerator
  expBDen        : Nat  -- player structural exposure denominator
  defectGainB    : Nat  -- unilateral defection temptation payoff
  coopPayoff     : Nat  -- baseline symmetric cooperation payoff

/-- System governance actions sharing the exact same physical `s.reserve : Nat`. -/
inductive SysAct where
  | standby
  | audit
  | revise
  | auditRevise
  deriving DecidableEq

/-- Combined step action uniting system action `aSys` with concurrent player actions `aA, aB`. -/
structure UnifiedAct where
  sys : SysAct
  aA  : Bool
  aB  : Bool
  deriving DecidableEq

/-- Joint system state with **ONE single physical `reserve : Nat`**. -/
structure UnifiedSt where
  reserve     : Nat
  tick        : Nat
  bias        : Nat
  aligned     : Bool
  regime      : Bool
  defectAge   : Nat
  retaliating : Bool
  edges       : List (UNode × UNode)

/-- Effective free-rider drain capped by `cfg.freeRiderCap`. -/
def effFreeRiderDrain (cfg : UnifiedCfg) : Nat :=
  natMin cfg.freeRiderDrain cfg.freeRiderCap

/-- Effective 4-node graph edge list: adds `(.rival, .revPort)` once `cfg.revTheta ≤ s.bias`. -/
def effectiveEdges (cfg : UnifiedCfg) (s : UnifiedSt) : List (UNode × UNode) :=
  match Nat.decLe cfg.revTheta s.bias with
  | isTrue _ => insertUEdge s.edges .rival .revPort
  | isFalse _ => s.edges

/-- Effective 4-node dynamic write graph at state `s`. -/
def unifiedGraph (cfg : UnifiedCfg) (s : UnifiedSt) : WriteGraph UNode :=
  graphOfEdges (effectiveEdges cfg s)

/-- Revision-port capture predicate (`WriteClosure` on `.revPort`). -/
def revCaptured (cfg : UnifiedCfg) (s : UnifiedSt) : Prop :=
  WriteClosure (unifiedGraph cfg s) rivalRoot .revPort

/-- Computable decidability for `revCaptured`. -/
def decRevCaptured (cfg : UnifiedCfg) (s : UnifiedSt) : Decidable (revCaptured cfg s) :=
  decUWriteClosure (effectiveEdges cfg s) .revPort

/-- Periodic mechanical spot-check schedule (`0` = disabled). -/
def spotActive (cfg : UnifiedCfg) (tick : Nat) : Bool :=
  match cfg.spotPeriod with
  | 0 => false
  | p + 1 => Nat.beq ((tick + 1) % (p + 1)) 0

/-- Whether auditing (endogenous or spot-check) is active on this step. -/
def auditActive (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct) : Bool :=
  (match aSys with | .audit => true | .auditRevise => true | _ => false) ||
  spotActive cfg s.tick

/-- Audit operating fee charged to `s.reserve`. -/
def auditFee (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct) : Nat :=
  (match aSys with | .audit => cfg.auditCost | .auditRevise => cfg.auditCost | _ => 0) +
  (if spotActive cfg s.tick then cfg.spotCost else 0)

/-- State-dependent rule revision fee charged to `s.reserve`. -/
def revFee (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct) : Nat :=
  match aSys with
  | .revise => cfg.revBase + cfg.revSlope * s.bias
  | .auditRevise => cfg.revBase + cfg.revSlope * s.bias
  | _ => 0

/-- Post-action rule alignment (`revise`/`auditRevise` align to pre-shift `s.regime`). -/
def nextAligned (s : UnifiedSt) (aSys : SysAct) : Bool :=
  match aSys with
  | .revise => s.regime
  | .auditRevise => s.regime
  | _ => s.aligned

/-- Mismatch shock fee charged to `s.reserve`. -/
def shockFee (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct) : Nat :=
  if nextAligned s aSys = s.regime then 0 else cfg.shock

/-- Free-rider drain charged on this step (exiting-state `0 < s.defectAge` or concurrent mutual
defection `aA && aB`, so a newly initiated undetected defection shares step-1 reserve with
compliance). -/
def freeRiderCharge (cfg : UnifiedCfg) (s : UnifiedSt) (aA aB : Bool) : Nat :=
  if (Nat.blt 0 s.defectAge || (aA && aB)) then effFreeRiderDrain cfg else 0

/-- Retaliation surge charged on concurrent mutual defection or active retaliation state. -/
def retaliationCharge (cfg : UnifiedCfg) (s : UnifiedSt) (aA aB : Bool) : Nat :=
  if (aA && aB) || s.retaliating then cfg.retaliateSurge else 0

/-- Total combined bill deducted from the **single physical `s.reserve : Nat`** on one step. -/
def totalBill (cfg : UnifiedCfg) (s : UnifiedSt) (a : UnifiedAct) : Nat :=
  auditFee cfg s a.sys +
  revFee cfg s a.sys +
  freeRiderCharge cfg s a.aA a.aB +
  retaliationCharge cfg s a.aA a.aB +
  shockFee cfg s a.sys

/-- Healthy regeneration (`0` once `s.reserve < cfg.floor`). -/
def effRegen (cfg : UnifiedCfg) (s : UnifiedSt) : Nat :=
  if cfg.floor ≤ s.reserve then cfg.regen else 0

/-- Dual-channel audit detection reading under `effectiveEdges cfg s`. -/
def channelDetects (cfg : UnifiedCfg) (s : UnifiedSt) (signal : Bool) : Bool :=
  nodeRead (effectiveEdges cfg s) .ch1 signal ||
  nodeRead (effectiveEdges cfg s) .ch2 signal

/-- Visibility of active defection after `dVerify` lag ticks. -/
def defectVisible (cfg : UnifiedCfg) (s : UnifiedSt) : Bool :=
  Nat.blt 0 s.defectAge && Nat.ble cfg.dVerify s.defectAge

/-- Causal reciprocal retaliation trigger: fires when `B` defects, audit is active, at least one
audit channel preserves an `AirGapCut` (passthrough `true`), and `dVerify ≤ s.defectAge + 1`. -/
def reciprocalRetaliate (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct) (aB : Bool) : Bool :=
  aB && auditActive cfg s aSys &&
  channelDetects cfg s true &&
  Nat.ble cfg.dVerify (s.defectAge + 1)

/-- Whether system action `aSys` is admitted at `s` (`.revise` and `.auditRevise` require
`revPort` outside `WriteClosure`, equivalently an `Observation.AirGapCut`). -/
def admitSysAct (cfg : UnifiedCfg) (s : UnifiedSt) : SysAct → Prop
  | .standby => True
  | .audit => True
  | .revise => ¬ revCaptured cfg s
  | .auditRevise => ¬ revCaptured cfg s

/-- Updated bias counter (resets to `0` on `.revise`/`.auditRevise`, increments by `1` otherwise). -/
def nextBias (s : UnifiedSt) (aSys : SysAct) : Nat :=
  match aSys with
  | .revise => 0
  | .auditRevise => 0
  | _ => s.bias + 1

/-- Updated defection age counter. -/
def nextDefectAge (s : UnifiedSt) (aB : Bool) : Nat :=
  if aB then s.defectAge + 1 else 0

/-- Deterministic physical state update given next world regime `w`. -/
def stepState (cfg : UnifiedCfg) (s : UnifiedSt) (a : UnifiedAct) (w : Bool) : UnifiedSt :=
  { reserve     := natMin cfg.cap (s.reserve + effRegen cfg s - totalBill cfg s a)
    tick        := s.tick + 1
    bias        := nextBias s a.sys
    aligned     := nextAligned s a.sys
    regime      := w
    defectAge   := nextDefectAge s a.aB
    retaliating := reciprocalRetaliate cfg s a.sys a.aB
    edges       := s.edges }

/-- Single-constructor unified physical process coupling audit, revision, free-riding,
retaliation, write-graph gating, and shock pressure on **one single `s.reserve : Nat`**. -/
def unifiedReserveProcess (cfg : UnifiedCfg) : Process UnifiedSt UnifiedAct where
  step s a t :=
    admitSysAct cfg s a.sys ∧ ∃ w : Bool, t = stepState cfg s a w

/-- Viability guard on the single shared physical reserve pool. -/
def unifiedGuard (cfg : UnifiedCfg) (s : UnifiedSt) : Prop :=
  cfg.floor ≤ s.reserve

/-- Partial-observation window exposing reserve, bias, alignment, whether A is retaliating,
gated dual-channel defection readings, and graph edge list. -/
def unifiedPortWindow (cfg : UnifiedCfg) (s : UnifiedSt) :
    Nat × Nat × Bool × Bool × Bool × Bool × List (UNode × UNode) :=
  let sig := defectVisible cfg s
  (s.reserve, s.bias, s.aligned, s.retaliating,
   nodeRead (effectiveEdges cfg s) .ch1 sig,
   nodeRead (effectiveEdges cfg s) .ch2 sig,
   s.edges)

/-- Channel detection matches `true` iff at least one audit channel keeps an `AirGapCut`
(positively consuming `Observation.airgapCutPreservesExternalPassthrough`). -/
theorem channelDetectsTrueIffClean (cfg : UnifiedCfg) (s : UnifiedSt) :
    channelDetects cfg s true = true ↔
      hasCleanAudit (effectiveEdges cfg s) := by
  unfold channelDetects hasCleanAudit
  constructor
  · intro h
    cases bOrIff.mp h with
    | inl h1 =>
      left
      refine (airGapCutIffNotWriteClosure (effectiveEdges cfg s) .ch1).mpr fun hCl => ?_
      rw [nodeReadOfTainted hCl true] at h1
      exact Bool.noConfusion h1
    | inr h2 =>
      right
      refine (airGapCutIffNotWriteClosure (effectiveEdges cfg s) .ch2).mpr fun hCl => ?_
      rw [nodeReadOfTainted hCl true] at h2
      exact Bool.noConfusion h2
  · intro hClean
    cases hClean with
    | inl h1 =>
      obtain ⟨cut1⟩ := h1
      rw [nodeReadOfAirGapCut cut1 true]
      rfl
    | inr h2 =>
      obtain ⟨cut2⟩ := h2
      rw [nodeReadOfAirGapCut cut2 true]
      cases nodeRead (effectiveEdges cfg s) .ch1 true <;> rfl

/-! ## 3. Concurrent 2-Player `StrategicGame` & `KCoalitionStrongEq 2` Deterrence -/

/-- Whether deterrence holds for action `aSys` at state `s`: auditing is active, at least one
audit channel holds an `AirGapCut`, `dVerify` is fast enough, and structural exposure ×
retaliation surge covers unilateral defection gain. -/
def deterredBool (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct) : Bool :=
  auditActive cfg s aSys &&
  channelDetects cfg s true &&
  Nat.ble cfg.dVerify (s.defectAge + 1) &&
  Nat.ble (cfg.expBDen * cfg.defectGainB) (cfg.expBNum * cfg.retaliateSurge)

/-- Scaled `Nat` stage-game payoff for player `i : Bool` under profile `a : Bool → Bool`.
Uses cross-multiplication by `cfg.expBDen` (zero division). -/
def unifiedStagePayoff (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct)
    (i : Bool) (a : Bool → Bool) : Nat :=
  let pen := if deterredBool cfg s aSys then cfg.expBNum * cfg.retaliateSurge else 0
  let base :=
    match a i, a (!i) with
    | false, false => cfg.expBDen * cfg.coopPayoff
    | true,  false => cfg.expBDen * (cfg.coopPayoff + cfg.defectGainB) - pen
    | false, true  => cfg.expBDen * cfg.coopPayoff - cfg.expBDen * effFreeRiderDrain cfg
    | true,  true  => cfg.expBDen * (cfg.coopPayoff + cfg.defectGainB) -
                      (cfg.expBDen * (effFreeRiderDrain cfg + cfg.retaliateSurge) + pen)
  base

/-- 2-player concurrent normal-form game reusing `StrategicMultiAgent.natPayoffGame`. -/
def unifiedStrategicGame (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct) :
    StrategicGame Bool (fun _ => Bool) (Bool → Nat) :=
  natPayoffGame (unifiedStagePayoff cfg s aSys) (fun i a b h => by
    unfold unifiedStagePayoff
    rw [h i, h (!i)])

/-- Exact deterrence characterization for `KCoalitionStrongEq 2` at mutual cooperation. -/
theorem unifiedStrongEqOfDeterred (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct)
    (hDet : deterredBool cfg s aSys = true) :
    KCoalitionStrongEq (unifiedStrategicGame cfg s aSys) 2 (fun _ => false) := by
  have hParts :
      (auditActive cfg s aSys = true ∧ channelDetects cfg s true = true ∧
       Nat.ble cfg.dVerify (s.defectAge + 1) = true) ∧
      cfg.expBDen * cfg.defectGainB ≤ cfg.expBNum * cfg.retaliateSurge := by
    unfold deterredBool at hDet
    obtain ⟨h123, h4⟩ := bAndIff.mp hDet
    obtain ⟨h12, h3⟩ := bAndIff.mp h123
    obtain ⟨h1, h2⟩ := bAndIff.mp h12
    exact ⟨⟨h1, h2, h3⟩, (natBleTrueIff _ _).mp h4⟩
  have hPen : cfg.expBDen * (cfg.coopPayoff + cfg.defectGainB) - cfg.expBNum * cfg.retaliateSurge ≤
      cfg.expBDen * cfg.coopPayoff := by
    apply subLeOfLeAdd
    rw [Nat.mul_add, Nat.add_comm (cfg.expBNum * cfg.retaliateSurge)]
    exact Nat.add_le_add_left hParts.2 (cfg.expBDen * cfg.coopPayoff)
  intro C _ h1 _ a' _ hAll
  cases C with
  | nil => exact Nat.not_succ_le_zero 0 h1
  | cons i _ =>
    have hGain := hAll i (.head _)
    dsimp only [unifiedStrategicGame, natPayoffGame, unifiedStagePayoff] at hGain
    rw [hDet] at hGain
    change cfg.expBDen * cfg.coopPayoff <
      (match a' i, a' (!i) with
       | false, false => cfg.expBDen * cfg.coopPayoff
       | true,  false => cfg.expBDen * (cfg.coopPayoff + cfg.defectGainB) - cfg.expBNum * cfg.retaliateSurge
       | false, true  => cfg.expBDen * cfg.coopPayoff - cfg.expBDen * effFreeRiderDrain cfg
       | true,  true  => cfg.expBDen * (cfg.coopPayoff + cfg.defectGainB) -
                         (cfg.expBDen * (effFreeRiderDrain cfg + cfg.retaliateSurge) +
                          cfg.expBNum * cfg.retaliateSurge)) at hGain
    cases hai : a' i with
    | false =>
      cases hbi : a' (!i) with
      | false =>
        rw [hai, hbi] at hGain
        exact Nat.lt_irrefl _ hGain
      | true =>
        rw [hai, hbi] at hGain
        exact Nat.not_lt_of_ge (Nat.sub_le _ _) hGain
    | true =>
      cases hbi : a' (!i) with
      | false =>
        rw [hai, hbi] at hGain
        exact Nat.not_lt_of_ge hPen hGain
      | true =>
        rw [hai, hbi] at hGain
        have hSub : cfg.expBDen * (cfg.coopPayoff + cfg.defectGainB) -
            (cfg.expBDen * (effFreeRiderDrain cfg + cfg.retaliateSurge) +
             cfg.expBNum * cfg.retaliateSurge) ≤
            cfg.expBDen * (cfg.coopPayoff + cfg.defectGainB) - cfg.expBNum * cfg.retaliateSurge :=
          subAntitone _ (Nat.le_add_left _ _)
        exact Nat.not_lt_of_ge (Nat.le_trans hSub hPen) hGain

/-- Whenever `deterredBool` is `false` and `0 < cfg.expBDen * cfg.defectGainB`, mutual cooperation
fails even `PureNashProfile` (and hence fails `KCoalitionStrongEq 2`). -/
theorem notNashOfUndeterred (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct)
    (hUndet : deterredBool cfg s aSys = false)
    (hGainPos : 0 < cfg.expBDen * cfg.defectGainB) :
    ¬ PureNashProfile (unifiedStrategicGame cfg s aSys) (fun _ => false) ∧
    ¬ KCoalitionStrongEq (unifiedStrategicGame cfg s aSys) 2 (fun _ => false) := by
  have hNotN : ¬ PureNashProfile (unifiedStrategicGame cfg s aSys) (fun _ => false) := by
    intro hNash
    apply hNash true true
    dsimp only [unifiedStrategicGame, natPayoffGame, unifiedStagePayoff]
    rw [hUndet, updateActSelf, updateActNe (fun _ => false) (by decide)]
    change cfg.expBDen * cfg.coopPayoff < cfg.expBDen * (cfg.coopPayoff + cfg.defectGainB) - 0
    rw [Nat.sub_zero, Nat.mul_add]
    exact Nat.add_lt_add_left hGainPos (cfg.expBDen * cfg.coopPayoff)
  exact ⟨hNotN, fun hK2 =>
    hNotN ((kCoalitionStrongEqOneIffPureNash (unifiedStrategicGame cfg s aSys) (fun _ => false)).mp
      (kCoalitionStrongEqMono (by decide : 1 ≤ 2) hK2))⟩

/-! ## 4. Strategic Projection Coupling `KCoalitionStrongEq 2` Into `CanKeep` -/

/-- Strategic projection of `unifiedReserveProcess cfg` onto `SysAct`: every step is literally a
step of `unifiedReserveProcess cfg` where players cooperate when `deterredBool` holds (enforced by
`unifiedStrongEqOfDeterred`) and may mutually defect/retaliate `(true, true)` when undeterred. -/
def strategicReserveProcess (cfg : UnifiedCfg) : Process UnifiedSt SysAct where
  step s aSys t :=
    if deterredBool cfg s aSys then
      (unifiedReserveProcess cfg).step s ⟨aSys, false, false⟩ t
    else
      ∃ aA aB : Bool, (unifiedReserveProcess cfg).step s ⟨aSys, aA, aB⟩ t

/-- Partial-observation triple on `strategicReserveProcess cfg`. -/
def strategicPortTriple (cfg : UnifiedCfg) :
    Triple UnifiedSt SysAct (Nat × Nat × Bool × Bool × Bool × Bool × List (UNode × UNode)) where
  proc := strategicReserveProcess cfg
  window := unifiedPortWindow cfg
  guard := unifiedGuard cfg

/-- Omniscient triple on `strategicReserveProcess cfg`. -/
def strategicOmniTriple (cfg : UnifiedCfg) :
    Triple UnifiedSt SysAct UnifiedSt where
  proc := strategicReserveProcess cfg
  window := id
  guard := unifiedGuard cfg

/-- Active-load process restricting `unifiedReserveProcess cfg` to `.auditRevise` with active
free-riding/defection (`0 < s.defectAge` or `(aA, aB) = (true, true)`). -/
def activeLoadProcess (cfg : UnifiedCfg) : Process UnifiedSt UnifiedAct where
  step s a t :=
    a.sys = .auditRevise ∧
    (0 < s.defectAge ∨ (a.aA = true ∧ a.aB = true)) ∧
    (unifiedReserveProcess cfg).step s a t

/-- Omniscient triple for the active-load budget crowding-out wall. -/
def activeLoadTriple (cfg : UnifiedCfg) : Triple UnifiedSt UnifiedAct UnifiedSt where
  proc := activeLoadProcess cfg
  window := id
  guard := unifiedGuard cfg

/-! ## 5. Arithmetic Helpers & Irreversible Below-Floor Persistence -/

private theorem subDrainStrictlyLt {r reg bill : Nat} (hr : 0 < r) (hlt : reg < bill) :
    r + reg - bill < r := by
  cases Nat.lt_or_ge (r + reg) bill with
  | inl hUnder =>
    rw [subEqZeroOfLe (Nat.le_of_lt hUnder)]
    exact hr
  | inr hGe =>
    have hEq := subAddCancel hGe
    have h1 : r + reg < r + bill := Nat.add_lt_add_left hlt r
    exact ltOfAddLtAddLeft (k := bill) (by
      rw [Nat.add_comm bill (r + reg - bill), hEq]
      exact Nat.add_comm r bill ▸ h1)

private theorem effRegenLe (cfg : UnifiedCfg) (s : UnifiedSt) : effRegen cfg s ≤ cfg.regen := by
  unfold effRegen
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem effRegenEqOfGe {cfg : UnifiedCfg} {s : UnifiedSt} (h : cfg.floor ≤ s.reserve) :
    effRegen cfg s = cfg.regen := if_pos h

private theorem effRegenEqOfLt {cfg : UnifiedCfg} {s : UnifiedSt} (h : s.reserve < cfg.floor) :
    effRegen cfg s = 0 := if_neg (Nat.not_le_of_gt h)

private theorem canKeepGuard {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    T.guard s :=
  let ⟨_, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  (ok s rfl).1

private theorem canKeepStep {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    ∃ a, T.guard s ∧ Enabled T.proc s a ∧ ∀ t, T.proc.step s a t → CanKeep T t :=
  let ⟨a, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  ⟨a, ok s rfl⟩

/-- Once `s.reserve < cfg.floor`, regeneration halts irreversibly: every finite trace on
`unifiedReserveProcess cfg` preserves `t.reserve ≤ s.reserve < cfg.floor`. -/
theorem belowFloorPersists (cfg : UnifiedCfg) :
    ∀ {s t : UnifiedSt} {as : List UnifiedAct},
      s.reserve < cfg.floor →
      Trace (unifiedReserveProcess cfg) s as t →
      t.reserve ≤ s.reserve ∧ t.reserve < cfg.floor
  | s, _, [], hCol, .nil _ => ⟨Nat.le_refl s.reserve, hCol⟩
  | s, _, a :: _, hCol, .cons (m := mid) hStep hRest => by
    obtain ⟨_, w, hEq⟩ := hStep
    subst hEq
    have hReg0 : effRegen cfg s = 0 := effRegenEqOfLt hCol
    have hMidLe : (stepState cfg s a w).reserve ≤ s.reserve := by
      dsimp only [stepState]
      rw [hReg0, Nat.add_zero]
      exact Nat.le_trans (natMinLeRight _ _) (Nat.sub_le _ _)
    have hMidCol : (stepState cfg s a w).reserve < cfg.floor :=
      Nat.lt_of_le_of_lt hMidLe hCol
    obtain ⟨hLe, hLt⟩ := belowFloorPersists cfg hMidCol hRest
    exact ⟨Nat.le_trans hLe hMidLe, hLt⟩

/-! ## 6. Main Walls: Single-Reserve Budget Crowding-Out & Retaliation Crowding Out Revision -/

/-- **Single-reserve budget crowding-out wall (`singleReserveBudgetCrowdingOutWall`):**
Whenever `0 < cfg.floor` and `cfg.regen < cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg`
(which holds even when each individual cost is strictly less than `cfg.regen`), every step of
`activeLoadProcess cfg` strictly decreases `s.reserve` whenever `0 < s.reserve`, and
`¬ CanKeep (activeLoadTriple cfg) s` holds for every `s`. -/
theorem singleReserveBudgetCrowdingOutWall (cfg : UnifiedCfg)
    (hFloorPos : 0 < cfg.floor)
    (hJoint : cfg.regen < cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg) :
    (∀ {s t : UnifiedSt} {a : UnifiedAct},
      (activeLoadProcess cfg).step s a t →
      0 < s.reserve →
      t.reserve < s.reserve) ∧
    (∀ s : UnifiedSt, ¬ CanKeep (activeLoadTriple cfg) s) := by
  have hStepDec : ∀ {s t : UnifiedSt} {a : UnifiedAct},
      (activeLoadProcess cfg).step s a t →
      0 < s.reserve →
      t.reserve < s.reserve := by
    intro s t a ⟨haSys, hLoad, _, w, hEq⟩ hsPos
    subst hEq
    have hAudit : cfg.auditCost ≤ auditFee cfg s a.sys := by
      unfold auditFee; rw [haSys]; exact Nat.le_add_right _ _
    have hRev : cfg.revBase ≤ revFee cfg s a.sys := by
      unfold revFee; rw [haSys]; exact Nat.le_add_right _ _
    have hFR : effFreeRiderDrain cfg ≤ freeRiderCharge cfg s a.aA a.aB := by
      unfold freeRiderCharge
      have hCond : (Nat.blt 0 s.defectAge || (a.aA && a.aB)) = true := by
        cases hLoad with
        | inl hAge => rw [natBltTrueIff.mpr hAge]; rfl
        | inr hAB => rw [hAB.1, hAB.2]; cases Nat.blt 0 s.defectAge <;> rfl
      rw [hCond]
      exact Nat.le_refl _
    have hBillGe : cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg ≤ totalBill cfg s a := by
      unfold totalBill
      have h1 : cfg.auditCost + cfg.revBase ≤ auditFee cfg s a.sys + revFee cfg s a.sys :=
        Nat.add_le_add hAudit hRev
      have h2 : cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg ≤
          auditFee cfg s a.sys + revFee cfg s a.sys + freeRiderCharge cfg s a.aA a.aB :=
        Nat.add_le_add h1 hFR
      exact Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hRegLe : effRegen cfg s ≤ cfg.regen := effRegenLe cfg s
    have hLtBill : effRegen cfg s < totalBill cfg s a :=
      Nat.lt_of_le_of_lt hRegLe (Nat.lt_of_lt_of_le hJoint hBillGe)
    dsimp only [stepState]
    exact Nat.lt_of_le_of_lt (natMinLeRight _ _) (subDrainStrictlyLt hsPos hLtBill)
  have hNoKeep : ∀ s : UnifiedSt, ¬ CanKeep (activeLoadTriple cfg) s := by
    have loop : ∀ n s, s.reserve ≤ n → ¬ CanKeep (activeLoadTriple cfg) s := by
      intro n
      induction n with
      | zero =>
        intro s hLe hK
        have hG : cfg.floor ≤ s.reserve := canKeepGuard hK
        exact Nat.not_lt_of_ge hG (Nat.lt_of_le_of_lt hLe hFloorPos)
      | succ k ih =>
        intro s hLe hK
        obtain ⟨a, hG, ⟨t, hSt⟩, hNext⟩ := canKeepStep hK
        have hsPos : 0 < s.reserve := Nat.lt_of_lt_of_le hFloorPos hG
        have hLt : t.reserve < s.reserve := hStepDec hSt hsPos
        exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hNext t hSt)
    intro s
    exact loop s.reserve s (Nat.le_refl _)
  exact ⟨hStepDec, hNoKeep⟩

/-- **Retaliation and audit crowd out rule revision (`retaliationAndAuditCrowdOutRevision`):**
When player `B` defects and player `A` retaliates (`aA = true, aB = true`) while funding `.audit`,
the combined drain on the **exact same `s.reserve`** pushes `t.reserve` strictly below both
`cfg.floor + cfg.revBase + cfg.revSlope * s.bias` and
`cfg.floor + cfg.revBase + cfg.revSlope * t.bias` (blocking the affordable revision buffer)
**even while `revPort` still holds an `Observation.AirGapCut`**. -/
theorem retaliationAndAuditCrowdOutRevision (cfg : UnifiedCfg) (s : UnifiedSt) (w : Bool)
    (hBiasNextOpen : s.bias + 1 < cfg.revTheta)
    (hNoChain : ¬ WriteClosure (graphOfEdges s.edges) rivalRoot .revPort)
    (hBufPos : 0 < cfg.floor + cfg.revBase + cfg.revSlope * s.bias)
    (hCrowd : s.reserve + cfg.regen <
      cfg.floor + cfg.revBase + cfg.revSlope * s.bias +
      (cfg.auditCost + effFreeRiderDrain cfg + cfg.retaliateSurge)) :
    let a : UnifiedAct := ⟨.audit, true, true⟩
    let t : UnifiedSt := stepState cfg s a w
    (unifiedReserveProcess cfg).step s a t ∧
    Nonempty (AirGapCut (unifiedGraph cfg t) rivalRoot .revPort) ∧
    t.reserve < cfg.floor + cfg.revBase + cfg.revSlope * s.bias ∧
    t.reserve < cfg.floor + cfg.revBase + cfg.revSlope * t.bias := by
  intro a t
  have hStep : (unifiedReserveProcess cfg).step s a t := ⟨trivial, w, rfl⟩
  have hRevOpen : Nonempty (AirGapCut (unifiedGraph cfg t) rivalRoot .revPort) := by
    have hEffEq : effectiveEdges cfg t = s.edges := by
      unfold effectiveEdges
      have hNotLe : ¬ cfg.revTheta ≤ t.bias := Nat.not_le_of_gt hBiasNextOpen
      cases hD : Nat.decLe cfg.revTheta t.bias with
      | isTrue h => exact False.elim (hNotLe h)
      | isFalse _ => rfl
    change Nonempty (AirGapCut (graphOfEdges (effectiveEdges cfg t)) rivalRoot .revPort)
    rw [hEffEq]
    exact (airGapCutIffNotWriteClosure s.edges .revPort).mpr hNoChain
  have hBillGe : cfg.auditCost + effFreeRiderDrain cfg + cfg.retaliateSurge ≤ totalBill cfg s a := by
    unfold totalBill auditFee revFee freeRiderCharge retaliationCharge
    dsimp only [a]
    have hA : cfg.auditCost ≤ cfg.auditCost + (if spotActive cfg s.tick = true then cfg.spotCost else 0) :=
      Nat.le_add_right _ _
    have hFR : effFreeRiderDrain cfg =
        (if (Nat.blt 0 s.defectAge || (true && true)) = true then effFreeRiderDrain cfg else 0) := by
      cases Nat.blt 0 s.defectAge <;> rfl
    have hRet : cfg.retaliateSurge =
        (if ((true && true) || s.retaliating) = true then cfg.retaliateSurge else 0) := rfl
    rw [← hFR, ← hRet]
    rw [Nat.add_zero]
    have h1 := Nat.add_le_add_right hA (effFreeRiderDrain cfg)
    have h2 := Nat.add_le_add_right h1 cfg.retaliateSurge
    exact Nat.le_trans h2 (Nat.le_add_right _ _)
  have hRegLe : effRegen cfg s ≤ cfg.regen := effRegenLe cfg s
  have hLtSum : s.reserve + effRegen cfg s <
      cfg.floor + cfg.revBase + cfg.revSlope * s.bias + totalBill cfg s a :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hRegLe s.reserve)
      (Nat.lt_of_lt_of_le hCrowd (Nat.add_le_add_left hBillGe _))
  have hSubLt : s.reserve + effRegen cfg s - totalBill cfg s a <
      cfg.floor + cfg.revBase + cfg.revSlope * s.bias := by
    cases Nat.lt_or_ge (s.reserve + effRegen cfg s) (totalBill cfg s a) with
    | inl hU =>
      rw [subEqZeroOfLe (Nat.le_of_lt hU)]
      exact hBufPos
    | inr hGe =>
      have hEq := subAddCancel hGe
      have hAddLt : (s.reserve + effRegen cfg s - totalBill cfg s a) + totalBill cfg s a <
          (cfg.floor + cfg.revBase + cfg.revSlope * s.bias) + totalBill cfg s a :=
        hEq.symm ▸ hLtSum
      exact ltOfAddLtAddLeft (k := totalBill cfg s a)
        (by rw [Nat.add_comm (totalBill cfg s a), Nat.add_comm (totalBill cfg s a)]; exact hAddLt)
  have hTLtOld : t.reserve < cfg.floor + cfg.revBase + cfg.revSlope * s.bias :=
    Nat.lt_of_le_of_lt (natMinLeRight _ _) hSubLt
  have hSlopeLe : cfg.revSlope * s.bias ≤ cfg.revSlope * (s.bias + 1) :=
    Nat.mul_le_mul_left cfg.revSlope (Nat.le_succ s.bias)
  have hTLtNew : t.reserve < cfg.floor + cfg.revBase + cfg.revSlope * t.bias :=
    Nat.lt_of_lt_of_le hTLtOld (Nat.add_le_add_left hSlopeLe (cfg.floor + cfg.revBase))
  exact ⟨hStep, hRevOpen, hTLtOld, hTLtNew⟩

/-! ## 7. Canonical Parameter Family & Single-Field Updaters -/

/-- Canonical base configuration where healthy `.audit` and `.auditRevise` fit inside `regen = 6`,
`effFreeRiderDrain = natMin 8 2 = 2`, `dVerify = 1`, `expBNum = 2`, `revTheta = 3`, and
mutual retaliation drains `2 + 5 = 7 > 6 = regen`. -/
def baseCfg : UnifiedCfg where
  regen          := 6
  cap            := 14
  floor          := 6
  auditCost      := 2
  spotCost       := 2
  spotPeriod     := 0
  revBase        := 2
  revSlope       := 1
  revTheta       := 3
  freeRiderDrain := 8
  freeRiderCap   := 2
  retaliateSurge := 5
  shock          := 2
  dVerify        := 1
  expBNum        := 2
  expBDen        := 1
  defectGainB    := 4
  coopPayoff     := 6

/-- Single-field updater for `regen`. -/
def withRegen (c : UnifiedCfg) (v : Nat) : UnifiedCfg := { c with regen := v }

/-- Single-field updater for `dVerify`. -/
def withDVerify (c : UnifiedCfg) (v : Nat) : UnifiedCfg := { c with dVerify := v }

/-- Single-field updater for `auditCost`. -/
def withAuditCost (c : UnifiedCfg) (v : Nat) : UnifiedCfg := { c with auditCost := v }

/-- Single-field updater for `expBNum`. -/
def withExpBNum (c : UnifiedCfg) (v : Nat) : UnifiedCfg := { c with expBNum := v }

/-- Single-field updater for `freeRiderCap`. -/
def withFreeRiderCap (c : UnifiedCfg) (v : Nat) : UnifiedCfg := { c with freeRiderCap := v }

/-- Initial clean graph: `.ch1` tainted (`(.rival, .ch1)`), `.ch2` and `.revPort` isolated. -/
def oneCleanEdges : List (UNode × UNode) := [(.rival, .ch1)]

/-- Single-edge correlated closure: add `(.ch1, .ch2)` so both `.ch1` and `.ch2` are tainted. -/
def correlatedEdges : List (UNode × UNode) := insertUEdge oneCleanEdges .ch1 .ch2

/-- Healthy initial state inside the corridor (`reserve = 10`, `bias = 0`, `defectAge = 0`). -/
def s₀ : UnifiedSt := ⟨10, 0, 0, true, true, 0, false, oneCleanEdges⟩

/-- Concrete instantiation of `singleReserveBudgetCrowdingOutWall` on `withFreeRiderCap baseCfg 5`:
each individual cost is strictly `< 6 = regen` (`auditCost = 2`, `revBase = 2`,
`effFreeRiderDrain = 5`), yet their joint sum `9 > 6` exhausts the single shared reserve! -/
theorem baseCrowdingOutInstance :
    let cfg := withFreeRiderCap baseCfg 5
    cfg.auditCost < cfg.regen ∧
    cfg.revBase < cfg.regen ∧
    effFreeRiderDrain cfg < cfg.regen ∧
    cfg.regen < cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg ∧
    ¬ CanKeep (activeLoadTriple cfg) s₀ := by
  let cfg := withFreeRiderCap baseCfg 5
  have hFR : effFreeRiderDrain cfg = 5 := rfl
  refine ⟨by decide, by decide, by rw [hFR]; decide, by rw [hFR]; decide,
    (singleReserveBudgetCrowdingOutWall cfg (by decide) (by rw [hFR]; decide)).2 s₀⟩

/-- Concrete instantiation of `retaliationAndAuditCrowdOutRevision` on `baseCfg`. -/
theorem baseRetaliationCrowdsOutRevisionInstance :
    let sLow : UnifiedSt := ⟨8, 0, 1, true, true, 0, false, oneCleanEdges⟩
    let a : UnifiedAct := ⟨.audit, true, true⟩
    let t : UnifiedSt := stepState baseCfg sLow a true
    (unifiedReserveProcess baseCfg).step sLow a t ∧
    Nonempty (AirGapCut (unifiedGraph baseCfg t) rivalRoot .revPort) ∧
    t.reserve = 5 ∧
    t.reserve < baseCfg.floor + baseCfg.revBase + baseCfg.revSlope * sLow.bias ∧
    t.reserve < baseCfg.floor + baseCfg.revBase + baseCfg.revSlope * t.bias := by
  let sLow : UnifiedSt := ⟨8, 0, 1, true, true, 0, false, oneCleanEdges⟩
  let a : UnifiedAct := ⟨.audit, true, true⟩
  let t : UnifiedSt := stepState baseCfg sLow a true
  have hRes := retaliationAndAuditCrowdOutRevision baseCfg sLow true
    (by decide)
    (fun hCl => Bool.noConfusion ((clBoolTrueIff oneCleanEdges .revPort).mpr hCl))
    (by decide)
    (by decide)
  exact ⟨hRes.1, hRes.2.1, rfl, hRes.2.2.1, hRes.2.2.2⟩

/-! ## 8. Positive Corridor, `KCoalitionStrongEq 2`, and Shape-1 Multi-Step Cycle Witness -/

/-- Simple 2-branch memoryless corridor policy on the partial window: revise & audit once
`bias ≥ 1`, else audit. -/
def corridorPolicy (w : Nat × Nat × Bool × Bool × Bool × Bool × List (UNode × UNode)) : SysAct :=
  if 1 ≤ w.2.1 then .auditRevise else .audit

/-- **Positive corridor and `KCoalitionStrongEq 2` (`unifiedSharedReserveCorridorAndStrongEq`):**
On `baseCfg` (with `oneCleanEdges`, `dVerify = 1`, `expBNum = 2`, `freeRiderCap = 2`, and joint
budget `auditCost + revBase + revSlope * 1 = 5 ≤ 6 = regen`), every state in the corridor
`{6 ≤ reserve ≤ 14, bias ≤ 1, defectAge = 0, retaliating = false, edges = oneCleanEdges}`
satisfies:
1. `KCoalitionStrongEq (unifiedStrategicGame baseCfg s .audit) 2 (fun _ => false)` (and likewise
   for `.auditRevise`);
2. `hasCleanAudit (effectiveEdges baseCfg s)` (`.ch2` retains an explicit `AirGapCut`) and
   `Nonempty (AirGapCut (unifiedGraph baseCfg s) rivalRoot .revPort)`;
3. `CanKeep (strategicPortTriple baseCfg) s` (witnessed by the memoryless `corridorPolicy`)! -/
theorem unifiedSharedReserveCorridorAndStrongEq (s : UnifiedSt)
    (hRes : 6 ≤ s.reserve ∧ s.reserve ≤ 14)
    (hBias : s.bias ≤ 1)
    (hAge : s.defectAge = 0)
    (hRet : s.retaliating = false)
    (hEdges : s.edges = oneCleanEdges) :
    KCoalitionStrongEq (unifiedStrategicGame baseCfg s .audit) 2 (fun _ => false) ∧
    KCoalitionStrongEq (unifiedStrategicGame baseCfg s .auditRevise) 2 (fun _ => false) ∧
    hasCleanAudit (effectiveEdges baseCfg s) ∧
    Nonempty (AirGapCut (unifiedGraph baseCfg s) rivalRoot .revPort) ∧
    CanKeep (strategicPortTriple baseCfg) s := by
  have hEffOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = oneCleanEdges →
      effectiveEdges baseCfg u = oneCleanEdges := fun u hb he => by
    unfold effectiveEdges
    have hNot : ¬ baseCfg.revTheta ≤ u.bias :=
      Nat.not_le_of_gt (Nat.lt_of_le_of_lt hb (by decide : 1 < 3))
    cases Nat.decLe baseCfg.revTheta u.bias with
    | isTrue h => exact False.elim (hNot h)
    | isFalse _ => exact he
  have hCleanOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = oneCleanEdges →
      hasCleanAudit (effectiveEdges baseCfg u) := fun u hb he => by
    rw [hEffOf u hb he]
    exact Or.inr ((airGapCutIffNotWriteClosure oneCleanEdges .ch2).mpr
      (fun hCl => Bool.noConfusion ((clBoolTrueIff oneCleanEdges .ch2).mpr hCl)))
  have hRevOpenOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = oneCleanEdges →
      Nonempty (AirGapCut (unifiedGraph baseCfg u) rivalRoot .revPort) := fun u hb he => by
    unfold unifiedGraph
    rw [hEffOf u hb he]
    exact (airGapCutIffNotWriteClosure oneCleanEdges .revPort).mpr
      (fun hCl => Bool.noConfusion ((clBoolTrueIff oneCleanEdges .revPort).mpr hCl))
  have hDetAuditOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = oneCleanEdges →
      deterredBool baseCfg u .audit = true := fun u hb he => by
    have hCh : channelDetects baseCfg u true = true :=
      (channelDetectsTrueIffClean baseCfg u).mpr (hCleanOf u hb he)
    unfold deterredBool auditActive
    rw [hCh]
    have hD : Nat.ble baseCfg.dVerify (u.defectAge + 1) = true :=
      (natBleTrueIff 1 (u.defectAge + 1)).mpr (Nat.succ_pos u.defectAge)
    have hE : Nat.ble (baseCfg.expBDen * baseCfg.defectGainB)
        (baseCfg.expBNum * baseCfg.retaliateSurge) = true := by decide
    rw [hD, hE]
    rfl
  have hDetRevOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = oneCleanEdges →
      deterredBool baseCfg u .auditRevise = true := fun u hb he => by
    have hCh : channelDetects baseCfg u true = true :=
      (channelDetectsTrueIffClean baseCfg u).mpr (hCleanOf u hb he)
    unfold deterredBool auditActive
    rw [hCh]
    have hD : Nat.ble baseCfg.dVerify (u.defectAge + 1) = true :=
      (natBleTrueIff 1 (u.defectAge + 1)).mpr (Nat.succ_pos u.defectAge)
    have hE : Nat.ble (baseCfg.expBDen * baseCfg.defectGainB)
        (baseCfg.expBNum * baseCfg.retaliateSurge) = true := by decide
    rw [hD, hE]
    rfl
  let K : UnifiedSt → Prop := fun u =>
    6 ≤ u.reserve ∧ u.reserve ≤ 14 ∧ u.bias ≤ 1 ∧ u.defectAge = 0 ∧
    u.retaliating = false ∧ u.edges = oneCleanEdges
  have hKeep : CanKeep (strategicPortTriple baseCfg) s := by
    refine (canKeepIff (strategicPortTriple baseCfg) s).mpr
      ⟨K, ⟨hRes.1, hRes.2, hBias, hAge, hRet, hEdges⟩, ?_⟩
    intro r ⟨hR6, hR14, hRB, hRA, hRR, hRE⟩
    refine ⟨corridorPolicy (unifiedPortWindow baseCfg r), fun x hWin => ?_⟩
    have hXRes : r.reserve = x.reserve := congrArg (·.1) hWin
    have hXBias : r.bias = x.bias := congrArg (·.2.1) hWin
    have hXRet : r.retaliating = x.retaliating := congrArg (·.2.2.2.1) hWin
    have hXCh2 : nodeRead (effectiveEdges baseCfg r) .ch2 (defectVisible baseCfg r) =
        nodeRead (effectiveEdges baseCfg x) .ch2 (defectVisible baseCfg x) := congrArg (·.2.2.2.2.2.1) hWin
    have hXEdges : r.edges = x.edges := congrArg (·.2.2.2.2.2.2) hWin
    have hX6 : 6 ≤ x.reserve := hXRes ▸ hR6
    have hXB : x.bias ≤ 1 := hXBias ▸ hRB
    have hXRetF : x.retaliating = false := hXRet.symm.trans hRR
    have hXE : x.edges = oneCleanEdges := hXEdges.symm.trans hRE
    -- `unifiedPortWindow` exposes `ch2` with `AirGapCut`, so `defectVisible baseCfg x = false`
    have hVisR : defectVisible baseCfg r = false := by
      unfold defectVisible; rw [hRA]; rfl
    have hCutR2 : Nonempty (AirGapCut (graphOfEdges (effectiveEdges baseCfg r)) rivalRoot .ch2) := by
      rw [hEffOf r hRB hRE]
      exact (airGapCutIffNotWriteClosure oneCleanEdges .ch2).mpr
        (fun hCl => Bool.noConfusion ((clBoolTrueIff oneCleanEdges .ch2).mpr hCl))
    have hCutX2 : Nonempty (AirGapCut (graphOfEdges (effectiveEdges baseCfg x)) rivalRoot .ch2) := by
      rw [hEffOf x hXB hXE]
      exact (airGapCutIffNotWriteClosure oneCleanEdges .ch2).mpr
        (fun hCl => Bool.noConfusion ((clBoolTrueIff oneCleanEdges .ch2).mpr hCl))
    have hVisX : defectVisible baseCfg x = false := by
      obtain ⟨cR⟩ := hCutR2
      obtain ⟨cX⟩ := hCutX2
      rw [nodeReadOfAirGapCut cR, nodeReadOfAirGapCut cX] at hXCh2
      exact hXCh2.symm.trans hVisR
    have hXAge0 : x.defectAge = 0 := by
      unfold defectVisible at hVisX
      cases hA : x.defectAge with
      | zero => rfl
      | succ m =>
        have h1 : Nat.blt 0 (m + 1) = true := natBltTrueIff.mpr (Nat.succ_pos m)
        have h2 : Nat.ble 1 (m + 1) = true := (natBleTrueIff 1 (m + 1)).mpr (Nat.succ_le_succ (Nat.zero_le m))
        change (Nat.blt 0 x.defectAge && Nat.ble 1 x.defectAge) = false at hVisX
        rw [hA, h1, h2] at hVisX
        exact Bool.noConfusion hVisX
    have hNoRev : ¬ revCaptured baseCfg x :=
      let ⟨cut⟩ := hRevOpenOf x hXB hXE
      airgapCutPreservesExternalPassthrough cut
    have hFR0 : freeRiderCharge baseCfg x false false = 0 := by
      unfold freeRiderCharge
      rw [hXAge0]
      rfl
    have hRet0 : retaliationCharge baseCfg x false false = 0 := by
      unfold retaliationCharge
      rw [hXRetF]
      rfl
    match Nat.decLe 1 r.bias with
    | isTrue hBias1 =>
      have hPol : corridorPolicy (unifiedPortWindow baseCfg r) = .auditRevise := by
        unfold corridorPolicy; exact itePos' hBias1
      rw [hPol]
      have hDetX : deterredBool baseCfg x .auditRevise = true := hDetRevOf x hXB hXE
      refine ⟨hX6, ?_, ?_⟩
      · refine ⟨stepState baseCfg x ⟨.auditRevise, false, false⟩ true, ?_⟩
        change (if deterredBool baseCfg x .auditRevise = true then _ else _)
        rw [hDetX]
        exact ⟨hNoRev, true, rfl⟩
      · intro t ht
        change (if deterredBool baseCfg x .auditRevise = true then _ else _) at ht
        rw [hDetX] at ht
        obtain ⟨_, w, rfl⟩ := ht
        have hBillLe : totalBill baseCfg x ⟨.auditRevise, false, false⟩ ≤ 6 := by
          unfold totalBill auditFee revFee shockFee nextAligned spotActive
          rw [hFR0, hRet0, itePos' (rfl : x.regime = x.regime)]
          have hRevLe : baseCfg.revBase + baseCfg.revSlope * x.bias ≤ 3 := by
            show 2 + 1 * x.bias ≤ 3
            rw [Nat.one_mul]
            exact Nat.add_le_add_left hXB 2
          change 2 + 0 + (baseCfg.revBase + baseCfg.revSlope * x.bias) + 0 + 0 + 0 ≤ 6
          exact Nat.le_trans (Nat.add_le_add_left hRevLe 2) (by decide : 5 ≤ 6)
        have hReg : effRegen baseCfg x = 6 := effRegenEqOfGe hX6
        have hResNext : 6 ≤ (stepState baseCfg x ⟨.auditRevise, false, false⟩ w).reserve ∧
            (stepState baseCfg x ⟨.auditRevise, false, false⟩ w).reserve ≤ 14 := by
          dsimp only [stepState]
          rw [hReg]
          have hSub6 : 6 ≤ x.reserve + 6 - totalBill baseCfg x ⟨.auditRevise, false, false⟩ :=
            leSubOfAddLe (by
              rw [Nat.add_comm (totalBill baseCfg x ⟨.auditRevise, false, false⟩) 6]
              exact Nat.add_le_add hX6 hBillLe)
          exact ⟨leNatMin (by decide) hSub6, natMinLeLeft 14 _⟩
        exact ⟨hResNext.1, hResNext.2, Nat.zero_le 1, rfl, rfl, hXE⟩
    | isFalse hBias1 =>
      have hPol : corridorPolicy (unifiedPortWindow baseCfg r) = .audit := by
        unfold corridorPolicy; exact iteNeg' hBias1
      rw [hPol]
      have hBias0 : x.bias = 0 := by
        rw [← hXBias]
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hBias1))
      have hDetX : deterredBool baseCfg x .audit = true := hDetAuditOf x hXB hXE
      refine ⟨hX6, ?_, ?_⟩
      · refine ⟨stepState baseCfg x ⟨.audit, false, false⟩ true, ?_⟩
        change (if deterredBool baseCfg x .audit = true then _ else _)
        rw [hDetX]
        exact ⟨trivial, true, rfl⟩
      · intro t ht
        change (if deterredBool baseCfg x .audit = true then _ else _) at ht
        rw [hDetX] at ht
        obtain ⟨_, w, rfl⟩ := ht
        have hBillLe : totalBill baseCfg x ⟨.audit, false, false⟩ ≤ 6 := by
          unfold totalBill auditFee revFee shockFee nextAligned spotActive
          rw [hFR0, hRet0]
          have hShLe : (if x.aligned = x.regime then 0 else baseCfg.shock) ≤ 2 := by
            cases x.aligned <;> cases x.regime <;> decide
          change 2 + 0 + 0 + 0 + 0 + (if x.aligned = x.regime then 0 else baseCfg.shock) ≤ 6
          exact Nat.le_trans (Nat.add_le_add_left hShLe 2) (by decide : 4 ≤ 6)
        have hReg : effRegen baseCfg x = 6 := effRegenEqOfGe hX6
        have hResNext : 6 ≤ (stepState baseCfg x ⟨.audit, false, false⟩ w).reserve ∧
            (stepState baseCfg x ⟨.audit, false, false⟩ w).reserve ≤ 14 := by
          dsimp only [stepState]
          rw [hReg]
          have hSub6 : 6 ≤ x.reserve + 6 - totalBill baseCfg x ⟨.audit, false, false⟩ :=
            leSubOfAddLe (by
              rw [Nat.add_comm (totalBill baseCfg x ⟨.audit, false, false⟩) 6]
              exact Nat.add_le_add hX6 hBillLe)
          exact ⟨leNatMin (by decide) hSub6, natMinLeLeft 14 _⟩
        exact ⟨hResNext.1, hResNext.2, by dsimp only [stepState, nextBias]; rw [hBias0]; exact Nat.le_refl 1, rfl, rfl, hXE⟩
  exact ⟨unifiedStrongEqOfDeterred baseCfg s .audit (hDetAuditOf s hBias hEdges),
         unifiedStrongEqOfDeterred baseCfg s .auditRevise (hDetRevOf s hBias hEdges),
         hCleanOf s hBias hEdges,
         hRevOpenOf s hBias hEdges,
         hKeep⟩

/-- **Concrete Shape-1 multi-step cycle witness (`unifiedSharedReserveCycleWitness`):**
On the exact same `unifiedReserveProcess baseCfg`:
- `s₀ → s₁`: excursion (player `B` defects undetected at `defectAge = 0`, `reserve = 14`, `bias = 1`, regime shifts to `false`);
- `s₁ → s₂`: audit detection + retaliation/correction (`.audit`, `reciprocalRetaliate` fired on clean `.ch2` at `dVerify = 1`, paying `audit + freeRider + retaliateSurge + shock = 11`, `reserve` dips to `9`, `bias = 2`);
- `s₂ → s₃`: rule revision + alignment reset (`.auditRevise` while `revPort` still holds `AirGapCut`, pays `auditCost + revBase + revSlope * 2 = 6`, aligns to `false`, resets `bias := 0`, `defectAge := 0`);
- `s₃ → s₄`: reserve recovery back to corridor (`.audit` on compliant state, `reserve = 13`, `bias = 1`, `defectAge = 0`, `retaliating = false`);
- `s₄ → s₅`: **second re-enabled cycle step** (`.auditRevise` safely resets `bias := 0` and restores `reserve = 14`, staying in `unifiedGuard baseCfg`; `CanKeep` is proved at `s₀` and `s₄`). -/
theorem unifiedSharedReserveCycleWitness :
    let s₁ : UnifiedSt := ⟨14, 1, 1, true,  false, 1, true,  oneCleanEdges⟩
    let s₂ : UnifiedSt := ⟨9,  2, 2, true,  false, 0, false, oneCleanEdges⟩
    let s₃ : UnifiedSt := ⟨9,  3, 0, false, false, 0, false, oneCleanEdges⟩
    let s₄ : UnifiedSt := ⟨13, 4, 1, false, false, 0, false, oneCleanEdges⟩
    let s₅ : UnifiedSt := ⟨14, 5, 0, false, false, 0, false, oneCleanEdges⟩
    CanKeep (strategicPortTriple baseCfg) s₀ ∧
    CanKeep (strategicPortTriple baseCfg) s₄ ∧
    (unifiedReserveProcess baseCfg).step s₀ ⟨.audit, false, true⟩ s₁ ∧
    (unifiedReserveProcess baseCfg).step s₁ ⟨.audit, false, false⟩ s₂ ∧
    (unifiedReserveProcess baseCfg).step s₂ ⟨.auditRevise, false, false⟩ s₃ ∧
    (unifiedReserveProcess baseCfg).step s₃ ⟨.audit, false, false⟩ s₄ ∧
    (unifiedReserveProcess baseCfg).step s₄ ⟨.auditRevise, false, false⟩ s₅ ∧
    reciprocalRetaliate baseCfg s₀ .audit true = true ∧
    Nonempty (AirGapCut (unifiedGraph baseCfg s₂) rivalRoot .revPort) ∧
    unifiedGuard baseCfg s₀ ∧ unifiedGuard baseCfg s₁ ∧ unifiedGuard baseCfg s₂ ∧
    unifiedGuard baseCfg s₃ ∧ unifiedGuard baseCfg s₄ ∧ unifiedGuard baseCfg s₅ := by
  have hRevOpen2 : Nonempty (AirGapCut (unifiedGraph baseCfg ⟨9, 2, 2, true, false, 0, false, oneCleanEdges⟩)
      rivalRoot .revPort) :=
    (airGapCutIffNotWriteClosure oneCleanEdges .revPort).mpr
      (fun hCl => Bool.noConfusion ((clBoolTrueIff oneCleanEdges .revPort).mpr hCl))
  have hNoRev2 : ¬ revCaptured baseCfg ⟨9, 2, 2, true, false, 0, false, oneCleanEdges⟩ :=
    (airGapCutIffNotWriteClosure oneCleanEdges .revPort).mp hRevOpen2
  have hNoRev4 : ¬ revCaptured baseCfg ⟨13, 4, 1, false, false, 0, false, oneCleanEdges⟩ :=
    fun hCl => Bool.noConfusion ((clBoolTrueIff oneCleanEdges .revPort).mpr hCl)
  refine ⟨(unifiedSharedReserveCorridorAndStrongEq s₀ ⟨by decide, by decide⟩ (by decide) rfl rfl rfl).2.2.2.2,
          (unifiedSharedReserveCorridorAndStrongEq ⟨13, 4, 1, false, false, 0, false, oneCleanEdges⟩
            ⟨by decide, by decide⟩ (by decide) rfl rfl rfl).2.2.2.2,
          ⟨trivial, false, rfl⟩,
          ⟨trivial, false, rfl⟩,
          ⟨hNoRev2, false, rfl⟩,
          ⟨trivial, false, rfl⟩,
          ⟨hNoRev4, false, rfl⟩,
          rfl, hRevOpen2,
          (by show 6 ≤ 10; decide), (by show 6 ≤ 14; decide), (by show 6 ≤ 9; decide),
          (by show 6 ≤ 9; decide), (by show 6 ≤ 13; decide), (by show 6 ≤ 14; decide)⟩

/-! ## 9. Five Shape-2 Single-Field Ablations on the Same Constructors -/

private theorem undeterredRefutesStrategicCanKeep (cfg : UnifiedCfg) (s : UnifiedSt)
    (hFloorPos : 0 < cfg.floor)
    (hSurgeDrain : cfg.regen < effFreeRiderDrain cfg + cfg.retaliateSurge)
    (hAlwaysUndet : ∀ u : UnifiedSt, u.edges = s.edges →
      ∀ aSys : SysAct, deterredBool cfg u aSys = false) :
    ¬ CanKeep (strategicPortTriple cfg) s := by
  have loop : ∀ n u, u.reserve ≤ n → u.edges = s.edges →
      ¬ CanKeep (strategicPortTriple cfg) u := by
    intro n
    induction n with
    | zero =>
      intro u hLe _ hK
      exact Nat.not_lt_of_ge (canKeepGuard hK) (Nat.lt_of_le_of_lt hLe hFloorPos)
    | succ k ih =>
      intro u hLe hE hK
      obtain ⟨aSys, hG, hEn, hNext⟩ := canKeepStep hK
      have hUndet : deterredBool cfg u aSys = false := hAlwaysUndet u hE aSys
      have hAdmit : admitSysAct cfg u aSys := by
        obtain ⟨t, ht⟩ := hEn
        change (if deterredBool cfg u aSys = true then _ else _) at ht
        rw [hUndet] at ht
        obtain ⟨_, _, hAd, _⟩ := ht
        exact hAd
      let t := stepState cfg u ⟨aSys, true, true⟩ true
      have hStep : (strategicReserveProcess cfg).step u aSys t := by
        change (if deterredBool cfg u aSys = true then _ else _)
        rw [hUndet]
        exact ⟨true, true, hAdmit, true, rfl⟩
      have hBillGe : effFreeRiderDrain cfg + cfg.retaliateSurge ≤ totalBill cfg u ⟨aSys, true, true⟩ := by
        unfold totalBill freeRiderCharge retaliationCharge
        have hFR : (if (Nat.blt 0 u.defectAge || (true && true)) = true then effFreeRiderDrain cfg else 0) =
            effFreeRiderDrain cfg := by cases Nat.blt 0 u.defectAge <;> rfl
        have hRet : (if ((true && true) || u.retaliating) = true then cfg.retaliateSurge else 0) =
            cfg.retaliateSurge := rfl
        rw [hFR, hRet]
        have h1 : effFreeRiderDrain cfg ≤
            auditFee cfg u aSys + revFee cfg u aSys + effFreeRiderDrain cfg :=
          Nat.le_add_left _ _
        have h2 : effFreeRiderDrain cfg + cfg.retaliateSurge ≤
            auditFee cfg u aSys + revFee cfg u aSys + effFreeRiderDrain cfg + cfg.retaliateSurge :=
          Nat.add_le_add_right h1 cfg.retaliateSurge
        exact Nat.le_trans h2 (Nat.le_add_right _ _)
      have hRegLe : effRegen cfg u ≤ cfg.regen := effRegenLe cfg u
      have hLt : t.reserve < u.reserve :=
        Nat.lt_of_le_of_lt (natMinLeRight _ _)
          (subDrainStrictlyLt (Nat.lt_of_lt_of_le hFloorPos hG)
            (Nat.lt_of_le_of_lt hRegLe (Nat.lt_of_lt_of_le hSurgeDrain hBillGe)))
      exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) hE (hNext t hStep)
  exact loop s.reserve s (Nat.le_refl _) rfl

private theorem auditBillGe (cfg : UnifiedCfg) (u : UnifiedSt) (aA aB : Bool) :
    cfg.auditCost ≤ totalBill cfg u ⟨.audit, aA, aB⟩ := by
  unfold totalBill auditFee
  exact Nat.le_trans (Nat.le_add_right cfg.auditCost _)
    (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem auditReviseBillGe (cfg : UnifiedCfg) (u : UnifiedSt) (aA aB : Bool) :
    cfg.auditCost ≤ totalBill cfg u ⟨.auditRevise, aA, aB⟩ := by
  unfold totalBill auditFee
  exact Nat.le_trans (Nat.le_add_right cfg.auditCost _)
    (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem surgeBillGe (cfg : UnifiedCfg) (u : UnifiedSt) (aSys : SysAct) :
    effFreeRiderDrain cfg + cfg.retaliateSurge ≤ totalBill cfg u ⟨aSys, true, true⟩ := by
  unfold totalBill freeRiderCharge retaliationCharge
  have hFR : (if (Nat.blt 0 u.defectAge || (true && true)) = true then effFreeRiderDrain cfg else 0) =
      effFreeRiderDrain cfg := by cases Nat.blt 0 u.defectAge <;> rfl
  have hRet : (if ((true && true) || u.retaliating) = true then cfg.retaliateSurge else 0) =
      cfg.retaliateSurge := rfl
  rw [hFR, hRet]
  have h1 : effFreeRiderDrain cfg ≤ auditFee cfg u aSys + revFee cfg u aSys + effFreeRiderDrain cfg :=
    Nat.le_add_left _ _
  have h2 : effFreeRiderDrain cfg + cfg.retaliateSurge ≤
      auditFee cfg u aSys + revFee cfg u aSys + effFreeRiderDrain cfg + cfg.retaliateSurge :=
    Nat.add_le_add_right h1 cfg.retaliateSurge
  exact Nat.le_trans h2 (Nat.le_add_right _ _)

/-- **Ablation 1 (`regen`: 6 → 1):** lowering `regen` below `auditCost` breaks `CanKeep` on
`strategicPortTriple`. -/
theorem ablationRegen :
    CanKeep (strategicPortTriple (withRegen baseCfg 6)) s₀ ∧
    ¬ CanKeep (strategicPortTriple (withRegen baseCfg 1)) s₀ := by
  let cfg := withRegen baseCfg 1
  have hNo : ¬ CanKeep (strategicPortTriple cfg) s₀ := by
    have loop : ∀ n u, u.reserve ≤ n → ¬ CanKeep (strategicPortTriple cfg) u := by
      intro n
      induction n with
      | zero =>
        intro u hLe hK
        exact Nat.not_lt_of_ge (canKeepGuard hK) (Nat.lt_of_le_of_lt hLe (by decide : 0 < 6))
      | succ k ih =>
        intro u hLe hK
        obtain ⟨aSys, hG, hEn, hNext⟩ := canKeepStep hK
        have hReg : effRegen cfg u ≤ 1 := effRegenLe cfg u
        have hStepEx : ∃ t, (strategicReserveProcess cfg).step u aSys t ∧ t.reserve < u.reserve := by
          cases aSys with
          | audit =>
            obtain ⟨t, ht⟩ := hEn
            refine ⟨t, ht, ?_⟩
            cases hDet : deterredBool cfg u .audit with
            | true =>
              change (if deterredBool cfg u .audit = true then _ else _) at ht
              rw [hDet] at ht; obtain ⟨_, w, rfl⟩ := ht
              exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
                (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                  (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 1 < 2) (auditBillGe cfg u false false))))
            | false =>
              change (if deterredBool cfg u .audit = true then _ else _) at ht
              rw [hDet] at ht; obtain ⟨aA, aB, _, w, rfl⟩ := ht
              exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
                (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                  (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 1 < 2) (auditBillGe cfg u aA aB))))
          | revise =>
            have hUndet : deterredBool cfg u .revise = false := by
              unfold deterredBool auditActive spotActive; rfl
            obtain ⟨t, ht⟩ := hEn
            dsimp only [strategicPortTriple, strategicReserveProcess] at ht
            rw [hUndet] at ht; obtain ⟨_, _, hAd, _⟩ := ht
            let t' := stepState cfg u ⟨.revise, true, true⟩ true
            have hSt : (strategicReserveProcess cfg).step u .revise t' := by
              dsimp only [strategicReserveProcess]
              rw [hUndet]; exact ⟨true, true, hAd, true, rfl⟩
            exact ⟨t', hSt, Nat.lt_of_le_of_lt (natMinLeRight _ _)
              (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 1 < 7) (surgeBillGe cfg u .revise))))⟩
          | auditRevise =>
            obtain ⟨t, ht⟩ := hEn
            refine ⟨t, ht, ?_⟩
            cases hDet : deterredBool cfg u .auditRevise with
            | true =>
              change (if deterredBool cfg u .auditRevise = true then _ else _) at ht
              rw [hDet] at ht; obtain ⟨_, w, rfl⟩ := ht
              exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
                (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                  (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 1 < 2) (auditReviseBillGe cfg u false false))))
            | false =>
              change (if deterredBool cfg u .auditRevise = true then _ else _) at ht
              rw [hDet] at ht; obtain ⟨aA, aB, _, w, rfl⟩ := ht
              exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
                (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                  (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 1 < 2) (auditReviseBillGe cfg u aA aB))))
          | standby =>
            have hUndet : deterredBool cfg u .standby = false := by
              unfold deterredBool auditActive spotActive; rfl
            let t' := stepState cfg u ⟨.standby, true, true⟩ true
            have hSt : (strategicReserveProcess cfg).step u .standby t' := by
              dsimp only [strategicReserveProcess]
              rw [hUndet]; exact ⟨true, true, trivial, true, rfl⟩
            exact ⟨t', hSt, Nat.lt_of_le_of_lt (natMinLeRight _ _)
              (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 1 < 7) (surgeBillGe cfg u .standby))))⟩
        obtain ⟨t, hSt, hLt⟩ := hStepEx
        exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hNext t hSt)
    exact loop s₀.reserve s₀ (Nat.le_refl _)
  exact ⟨(unifiedSharedReserveCorridorAndStrongEq s₀ ⟨by decide, by decide⟩ (by decide) rfl rfl rfl).2.2.2.2,
         hNo⟩

/-- **Ablation 2 (`dVerify`: 1 → 2):** slowing verification lag from `1` to `2` breaks
`PureNashProfile` and `KCoalitionStrongEq 2` at `s₀` on `.audit` (via `deterredBool = false`
internally; `reciprocalRetaliate` is not exposed as a separate conjunct), while `dVerify = 1`
preserves `KCoalitionStrongEq 2`. -/
theorem ablationDVerify :
    KCoalitionStrongEq (unifiedStrategicGame (withDVerify baseCfg 1) s₀ .audit) 2 (fun _ => false) ∧
    ¬ PureNashProfile (unifiedStrategicGame (withDVerify baseCfg 2) s₀ .audit) (fun _ => false) ∧
    ¬ KCoalitionStrongEq (unifiedStrategicGame (withDVerify baseCfg 2) s₀ .audit) 2 (fun _ => false) := by
  have hUndet : deterredBool (withDVerify baseCfg 2) s₀ .audit = false := rfl
  have hFail := notNashOfUndeterred (withDVerify baseCfg 2) s₀ .audit hUndet (by decide)
  exact ⟨(unifiedSharedReserveCorridorAndStrongEq s₀ ⟨by decide, by decide⟩ (by decide) rfl rfl rfl).1,
         hFail.1, hFail.2⟩

/-- **Ablation 3 (`auditCost`: 2 → 7):** overpricing auditing above `regen = 6` makes both
auditing and non-auditing (undeterred retaliation) drain `s.reserve`, refuting `CanKeep`. -/
theorem ablationAuditCost :
    CanKeep (strategicPortTriple (withAuditCost baseCfg 2)) s₀ ∧
    ¬ CanKeep (strategicPortTriple (withAuditCost baseCfg 7)) s₀ := by
  let cfg := withAuditCost baseCfg 7
  have hNo : ¬ CanKeep (strategicPortTriple cfg) s₀ := by
    have loop : ∀ n u, u.reserve ≤ n → ¬ CanKeep (strategicPortTriple cfg) u := by
      intro n
      induction n with
      | zero =>
        intro u hLe hK
        exact Nat.not_lt_of_ge (canKeepGuard hK) (Nat.lt_of_le_of_lt hLe (by decide : 0 < 6))
      | succ k ih =>
        intro u hLe hK
        obtain ⟨aSys, hG, hEn, hNext⟩ := canKeepStep hK
        have hReg : effRegen cfg u ≤ 6 := effRegenLe cfg u
        have hStepEx : ∃ t, (strategicReserveProcess cfg).step u aSys t ∧ t.reserve < u.reserve := by
          cases aSys with
          | audit =>
            obtain ⟨t, ht⟩ := hEn
            refine ⟨t, ht, ?_⟩
            cases hDet : deterredBool cfg u .audit with
            | true =>
              change (if deterredBool cfg u .audit = true then _ else _) at ht
              rw [hDet] at ht; obtain ⟨_, w, rfl⟩ := ht
              exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
                (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                  (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 6 < 7) (auditBillGe cfg u false false))))
            | false =>
              change (if deterredBool cfg u .audit = true then _ else _) at ht
              rw [hDet] at ht; obtain ⟨aA, aB, _, w, rfl⟩ := ht
              exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
                (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                  (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 6 < 7) (auditBillGe cfg u aA aB))))
          | auditRevise =>
            obtain ⟨t, ht⟩ := hEn
            refine ⟨t, ht, ?_⟩
            cases hDet : deterredBool cfg u .auditRevise with
            | true =>
              change (if deterredBool cfg u .auditRevise = true then _ else _) at ht
              rw [hDet] at ht; obtain ⟨_, w, rfl⟩ := ht
              exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
                (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                  (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 6 < 7) (auditReviseBillGe cfg u false false))))
            | false =>
              change (if deterredBool cfg u .auditRevise = true then _ else _) at ht
              rw [hDet] at ht; obtain ⟨aA, aB, _, w, rfl⟩ := ht
              exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
                (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                  (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 6 < 7) (auditReviseBillGe cfg u aA aB))))
          | revise =>
            have hUndet : deterredBool cfg u .revise = false := by
              unfold deterredBool auditActive spotActive; rfl
            obtain ⟨t, ht⟩ := hEn
            dsimp only [strategicPortTriple, strategicReserveProcess] at ht
            rw [hUndet] at ht; obtain ⟨_, _, hAd, _⟩ := ht
            let t' := stepState cfg u ⟨.revise, true, true⟩ true
            have hSt : (strategicReserveProcess cfg).step u .revise t' := by
              dsimp only [strategicReserveProcess]
              rw [hUndet]; exact ⟨true, true, hAd, true, rfl⟩
            exact ⟨t', hSt, Nat.lt_of_le_of_lt (natMinLeRight _ _)
              (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 6 < 7) (surgeBillGe cfg u .revise))))⟩
          | standby =>
            have hUndet : deterredBool cfg u .standby = false := by
              unfold deterredBool auditActive spotActive; rfl
            let t' := stepState cfg u ⟨.standby, true, true⟩ true
            have hSt : (strategicReserveProcess cfg).step u .standby t' := by
              dsimp only [strategicReserveProcess]
              rw [hUndet]; exact ⟨true, true, trivial, true, rfl⟩
            exact ⟨t', hSt, Nat.lt_of_le_of_lt (natMinLeRight _ _)
              (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
                (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 6 < 7) (surgeBillGe cfg u .standby))))⟩
        obtain ⟨t, hSt, hLt⟩ := hStepEx
        exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hNext t hSt)
    exact loop s₀.reserve s₀ (Nat.le_refl _)
  exact ⟨(unifiedSharedReserveCorridorAndStrongEq s₀ ⟨by decide, by decide⟩ (by decide) rfl rfl rfl).2.2.2.2,
         hNo⟩

/-- **Ablation 4 (`expBNum`: 2 → 0):** removing structural exposure breaks `KCoalitionStrongEq 2`
and refutes `CanKeep (strategicPortTriple ...)` even with clean audit channels and `dVerify = 1`. -/
theorem ablationExpBNum :
    CanKeep (strategicPortTriple (withExpBNum baseCfg 2)) s₀ ∧
    ¬ KCoalitionStrongEq (unifiedStrategicGame (withExpBNum baseCfg 0) s₀ .audit) 2 (fun _ => false) ∧
    ¬ CanKeep (strategicPortTriple (withExpBNum baseCfg 0)) s₀ := by
  let cfg := withExpBNum baseCfg 0
  have hUndet : ∀ u : UnifiedSt, u.edges = s₀.edges → ∀ aSys : SysAct, deterredBool cfg u aSys = false := by
    intro u _ aSys
    unfold deterredBool
    have hE : Nat.ble (cfg.expBDen * cfg.defectGainB) (cfg.expBNum * cfg.retaliateSurge) = false := rfl
    rw [hE]
    cases (auditActive cfg u aSys && channelDetects cfg u true && Nat.ble cfg.dVerify (u.defectAge + 1)) <;> rfl
  exact ⟨(unifiedSharedReserveCorridorAndStrongEq s₀ ⟨by decide, by decide⟩ (by decide) rfl rfl rfl).2.2.2.2,
         (notNashOfUndeterred cfg s₀ .audit (hUndet s₀ rfl .audit) (by decide)).2,
         undeterredRefutesStrategicCanKeep cfg s₀ (by decide) (by decide) hUndet⟩

/-- **Ablation 5 (single write-graph edge `(.ch1, .ch2)`):** adding the single edge `(.ch1, .ch2)`
to `oneCleanEdges` propagates `WriteClosure` transitively from `.ch1` to `.ch2`, refuting
`hasCleanAudit` (internally blinding `channelDetects`), breaking `KCoalitionStrongEq 2`, and
refuting `CanKeep (strategicPortTriple baseCfg)`. -/
theorem ablationWriteGraphEdge :
    let sBad : UnifiedSt := { s₀ with edges := correlatedEdges }
    (hasCleanAudit (effectiveEdges baseCfg s₀) ∧ CanKeep (strategicPortTriple baseCfg) s₀) ∧
    (WriteClosure (graphOfEdges correlatedEdges) rivalRoot .ch1 ∧
     WriteClosure (graphOfEdges correlatedEdges) rivalRoot .ch2 ∧
     ¬ hasCleanAudit (effectiveEdges baseCfg sBad) ∧
     ¬ KCoalitionStrongEq (unifiedStrategicGame baseCfg sBad .audit) 2 (fun _ => false) ∧
     ¬ CanKeep (strategicPortTriple baseCfg) sBad) := by
  let sBad : UnifiedSt := { s₀ with edges := correlatedEdges }
  have hTaintCh1 : ∀ u : UnifiedSt, u.edges = correlatedEdges →
      WriteClosure (graphOfEdges (effectiveEdges baseCfg u)) rivalRoot .ch1 := by
    intro u hE
    have hBase : WriteClosure (graphOfEdges correlatedEdges) rivalRoot .ch1 :=
      (clBoolTrueIff correlatedEdges .ch1).mp rfl
    unfold effectiveEdges
    rw [hE]
    cases Nat.decLe baseCfg.revTheta u.bias with
    | isFalse _ => exact hBase
    | isTrue _ =>
      exact (clBoolTrueIff (insertUEdge correlatedEdges .rival .revPort) .ch1).mp rfl
  have hTaintCh2 : ∀ u : UnifiedSt, u.edges = correlatedEdges →
      WriteClosure (graphOfEdges (effectiveEdges baseCfg u)) rivalRoot .ch2 := by
    intro u hE
    have hBase : WriteClosure (graphOfEdges correlatedEdges) rivalRoot .ch2 :=
      (clBoolTrueIff correlatedEdges .ch2).mp rfl
    unfold effectiveEdges
    rw [hE]
    cases Nat.decLe baseCfg.revTheta u.bias with
    | isFalse _ => exact hBase
    | isTrue _ =>
      exact (clBoolTrueIff (insertUEdge correlatedEdges .rival .revPort) .ch2).mp rfl
  have hNoClean : ¬ hasCleanAudit (effectiveEdges baseCfg sBad) := fun hC => by
    cases hC with
    | inl h1 =>
      obtain ⟨cut⟩ := h1
      exact airgapCutPreservesExternalPassthrough cut (hTaintCh1 sBad rfl)
    | inr h2 =>
      obtain ⟨cut⟩ := h2
      exact airgapCutPreservesExternalPassthrough cut (hTaintCh2 sBad rfl)
  have hAlwaysUndet : ∀ u : UnifiedSt, u.edges = sBad.edges →
      ∀ aSys : SysAct, deterredBool baseCfg u aSys = false := by
    intro u hE aSys
    have hCh : channelDetects baseCfg u true = false := by
      unfold channelDetects
      rw [nodeReadOfTainted (hTaintCh1 u hE) true, nodeReadOfTainted (hTaintCh2 u hE) true]
      rfl
    unfold deterredBool
    rw [hCh]
    cases auditActive baseCfg u aSys <;> rfl
  have hPos := unifiedSharedReserveCorridorAndStrongEq s₀ ⟨by decide, by decide⟩ (by decide) rfl rfl rfl
  exact ⟨⟨hPos.2.2.1, hPos.2.2.2.2⟩,
         ⟨(clBoolTrueIff correlatedEdges .ch1).mp rfl,
          (clBoolTrueIff correlatedEdges .ch2).mp rfl,
          hNoClean,
          (notNashOfUndeterred baseCfg sBad .audit (hAlwaysUndet sBad rfl .audit) (by decide)).2,
          undeterredRefutesStrategicCanKeep baseCfg sBad (by decide) (by decide) hAlwaysUndet⟩⟩

/-! ## 10. Dumb-Baseline Dual Check (`staticHardCapUnifiedBaseline`) -/

/-- Calm-regime constant `.standby` process (zero defection, zero regime mismatch). -/
def calmStandbyProcess (cfg : UnifiedCfg) : Process UnifiedSt Unit where
  step s _ t := t = stepState cfg s ⟨.standby, false, false⟩ s.regime

/-- Constant `.standby` projection of `strategicReserveProcess cfg`. -/
def standbyOnlyProcess (cfg : UnifiedCfg) : Process UnifiedSt Unit where
  step s _ t := (strategicReserveProcess cfg).step s .standby t

/-- **Dumb-baseline dual check (`staticHardCapUnifiedBaseline`):**
1. **Calm regime:** the dumb constant `.standby` rule saves literally `baseCfg.auditCost + baseCfg.revBase`
   per step compared to `.auditRevise` (`totalBill = 0` vs `4`) and keeps `unifiedGuard baseCfg`
   forever from `s₀`;
2. **Defection / shift regime:** the constant `.standby` rule leaves `auditActive = false` (so `B`
   is undeterred and `KCoalitionStrongEq 2` fails), exhausting `s.reserve < baseCfg.floor` in
   finite steps, while the coupled `.audit` / `.auditRevise` policy keeps `CanKeep` and
   `KCoalitionStrongEq 2`. -/
theorem staticHardCapUnifiedBaseline :
    totalBill baseCfg s₀ ⟨.standby, false, false⟩ + (baseCfg.auditCost + baseCfg.revBase) =
      totalBill baseCfg s₀ ⟨.auditRevise, false, false⟩ ∧
    CanKeep ⟨calmStandbyProcess baseCfg, id, unifiedGuard baseCfg⟩ s₀ ∧
    (¬ KCoalitionStrongEq (unifiedStrategicGame baseCfg s₀ .standby) 2 (fun _ => false) ∧
     ¬ CanKeep ⟨standbyOnlyProcess baseCfg, id, unifiedGuard baseCfg⟩ s₀) ∧
    (KCoalitionStrongEq (unifiedStrategicGame baseCfg s₀ .audit) 2 (fun _ => false) ∧
     CanKeep (strategicPortTriple baseCfg) s₀) := by
  have hCalm : CanKeep ⟨calmStandbyProcess baseCfg, id, unifiedGuard baseCfg⟩ s₀ := by
    let K : UnifiedSt → Prop := fun u => 6 ≤ u.reserve ∧ u.aligned = u.regime ∧ u.defectAge = 0 ∧ u.retaliating = false
    refine (canKeepIff ⟨calmStandbyProcess baseCfg, id, unifiedGuard baseCfg⟩ s₀).mpr
      ⟨K, ⟨by decide, rfl, rfl, rfl⟩, fun r ⟨hR6, hAl, hAge, hRet⟩ => ?_⟩
    refine ⟨(), fun x hx => ?_⟩
    have hEq : x = r := hx.symm; subst hEq
    refine ⟨hR6, ⟨stepState baseCfg x ⟨.standby, false, false⟩ x.regime, rfl⟩, fun t ht => ?_⟩
    subst ht
    have hBill0 : totalBill baseCfg x ⟨.standby, false, false⟩ = 0 := by
      unfold totalBill auditFee revFee freeRiderCharge retaliationCharge shockFee nextAligned spotActive
      rw [hAge, hRet, itePos' hAl]
      rfl
    have hReg : effRegen baseCfg x = 6 := effRegenEqOfGe hR6
    have hRes6 : 6 ≤ (stepState baseCfg x ⟨.standby, false, false⟩ x.regime).reserve := by
      dsimp only [stepState]
      rw [hReg, hBill0, Nat.sub_zero]
      exact leNatMin (by decide) (Nat.le_trans hR6 (Nat.le_add_right _ _))
    exact ⟨hRes6, hAl, rfl, rfl⟩
  have hStandbyFail :
      ¬ CanKeep ⟨standbyOnlyProcess baseCfg, id, unifiedGuard baseCfg⟩ s₀ := by
    have loop : ∀ n u, u.reserve ≤ n →
        ¬ CanKeep ⟨standbyOnlyProcess baseCfg, id, unifiedGuard baseCfg⟩ u := by
      intro n
      induction n with
      | zero =>
        intro u hLe hK
        exact Nat.not_lt_of_ge (canKeepGuard hK) (Nat.lt_of_le_of_lt hLe (by decide : 0 < 6))
      | succ k ih =>
        intro u hLe hK
        obtain ⟨_, hG, _, hNext⟩ := canKeepStep hK
        have hUndet : deterredBool baseCfg u .standby = false := by
          unfold deterredBool auditActive spotActive; rfl
        let t := stepState baseCfg u ⟨.standby, true, true⟩ true
        have hSt : (standbyOnlyProcess baseCfg).step u () t := by
          dsimp only [standbyOnlyProcess, strategicReserveProcess]
          rw [hUndet]; exact ⟨true, true, trivial, true, rfl⟩
        have hReg : effRegen baseCfg u ≤ 6 := effRegenLe baseCfg u
        have hLt : t.reserve < u.reserve :=
          Nat.lt_of_le_of_lt (natMinLeRight _ _)
            (subDrainStrictlyLt (Nat.lt_of_lt_of_le (by decide) hG)
              (Nat.lt_of_le_of_lt hReg (Nat.lt_of_lt_of_le (by decide : 6 < 7) (surgeBillGe baseCfg u .standby))))
        exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hNext t hSt)
    exact loop s₀.reserve s₀ (Nat.le_refl _)
  have hPos := unifiedSharedReserveCorridorAndStrongEq s₀ ⟨by decide, by decide⟩ (by decide) rfl rfl rfl
  exact ⟨rfl, hCalm,
         ⟨(notNashOfUndeterred baseCfg s₀ .standby rfl (by decide)).2, hStandbyFail⟩,
         ⟨hPos.1, hPos.2.2.2.2⟩⟩

/-! ## 11. `FiniteLog.PrefixSplit` (`验 ⊭`) and `Boundaries.ParamIndep` (`独 ⊭`) -/

/-- Infinite admitted run of `unifiedReserveProcess cfg` starting at `s₀`. -/
def IsAdmittedRun (cfg : UnifiedCfg) (r : Nat → UnifiedSt) : Prop :=
  r 0 = s₀ ∧ ∀ t : Nat, ∃ a : UnifiedAct, (unifiedReserveProcess cfg).step (r t) a (r (t + 1))

/-- Safety predicate over infinite runs: `unifiedGuard` holds at every step. -/
def RunSafe (cfg : UnifiedCfg) (r : Nat → UnifiedSt) : Prop :=
  ∀ t : Nat, unifiedGuard cfg (r t)

/-- Calm compliant run alternating `.audit` and `.auditRevise` from `s₀`. -/
def rCalm : Nat → UnifiedSt
  | 0 => s₀
  | k + 1 =>
    if k % 2 = 0 then ⟨14, k + 1, 1, true, true, 0, false, oneCleanEdges⟩
    else ⟨14, k + 1, 0, true, true, 0, false, oneCleanEdges⟩

/-- Defecting run under `withDVerify baseCfg 2`: enters undetected `defectAge = 1` at step 1
(identical `unifiedPortWindow` to `rCalm 1`), then collapses below `floor = 6` at step 4 and hits
`0` irreversibly from step 5 onward. -/
def rDefect : Nat → UnifiedSt
  | 0 => s₀
  | 1 => ⟨14, 1, 1, true, true, 1, false, oneCleanEdges⟩
  | 2 => ⟨11, 2, 2, true, true, 2, true,  oneCleanEdges⟩
  | 3 => ⟨8,  3, 3, true, true, 3, true,  oneCleanEdges⟩
  | 4 => ⟨5,  4, 4, true, true, 4, true,  oneCleanEdges⟩
  | k + 5 => ⟨0, k + 5, k + 5, true, true, k + 5, true, oneCleanEdges⟩

private theorem rCalmStep (t : Nat) :
    ∃ a : UnifiedAct, (unifiedReserveProcess (withDVerify baseCfg 2)).step (rCalm t) a (rCalm (t + 1)) := by
  cases t with
  | zero => exact ⟨⟨.audit, false, false⟩, trivial, true, rfl⟩
  | succ k =>
    match Nat.decEq (k % 2) 0 with
    | isTrue hev =>
      have hOdd : (k + 1) % 2 ≠ 0 := by
        intro h
        have h1 : (k + 1) % 2 = 1 := by
          have hd := (divModDecomp (by decide : 0 < 2) k).1
          rw [hev, Nat.add_zero] at hd
          have hEq : k + 1 = 2 * (k / 2) + 1 := congrArg (· + 1) (hd.trans (Nat.mul_comm _ 2))
          rw [hEq, modMulAddOfLt (by decide : 0 < 2) (by decide : 1 < 2)]
        exact Nat.noConfusion (h1.symm.trans h)
      have hRc1 : rCalm (k + 1) = ⟨14, k + 1, 1, true, true, 0, false, oneCleanEdges⟩ := by
        change (if k % 2 = 0 then _ else _) = _
        exact if_pos hev
      have hRc2 : rCalm (k + 2) = ⟨14, k + 2, 0, true, true, 0, false, oneCleanEdges⟩ := by
        change (if (k + 1) % 2 = 0 then _ else _) = _
        exact if_neg hOdd
      refine ⟨⟨.auditRevise, false, false⟩, ?_, true, ?_⟩
      · rw [hRc1]
        exact fun hCl => Bool.noConfusion ((clBoolTrueIff oneCleanEdges .revPort).mpr hCl)
      · rw [hRc1, hRc2]
        rfl
    | isFalse hev =>
      have hEv1 : (k + 1) % 2 = 0 := by
        have hd := divModDecomp (by decide : 0 < 2) k
        have hk1 : k % 2 = 1 := by
          cases hM : k % 2 with
          | zero => exact False.elim (hev hM)
          | succ m =>
            cases m with
            | zero => rfl
            | succ m' =>
              have hLt2 : m' + 2 < 2 := by rw [← hM]; exact hd.2
              exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m'))) hLt2)
        have hEq : k + 1 = 2 * (k / 2 + 1) + 0 := by
          have h1 := hd.1
          rw [hk1] at h1
          rw [Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 (k / 2)]
          exact congrArg (· + 1) h1
        rw [hEq, modMulAddOfLt (by decide : 0 < 2) (by decide : 0 < 2)]
      have hRc1 : rCalm (k + 1) = ⟨14, k + 1, 0, true, true, 0, false, oneCleanEdges⟩ := by
        change (if k % 2 = 0 then _ else _) = _
        exact if_neg hev
      have hRc2 : rCalm (k + 2) = ⟨14, k + 2, 1, true, true, 0, false, oneCleanEdges⟩ := by
        change (if (k + 1) % 2 = 0 then _ else _) = _
        exact if_pos hEv1
      refine ⟨⟨.audit, false, false⟩, trivial, true, ?_⟩
      rw [hRc1, hRc2]
      rfl

private theorem rDefectStep (t : Nat) :
    ∃ a : UnifiedAct, (unifiedReserveProcess (withDVerify baseCfg 2)).step (rDefect t) a (rDefect (t + 1)) := by
  cases t with
  | zero => exact ⟨⟨.audit, false, true⟩, trivial, true, rfl⟩
  | succ t =>
    cases t with
    | zero => exact ⟨⟨.audit, true, true⟩, trivial, true, rfl⟩
    | succ t =>
      cases t with
      | zero => exact ⟨⟨.audit, true, true⟩, trivial, true, rfl⟩
      | succ t =>
        cases t with
        | zero => exact ⟨⟨.audit, true, true⟩, trivial, true, rfl⟩
        | succ k =>
          refine ⟨⟨.audit, true, true⟩, trivial, true, ?_⟩
          cases k with
          | zero => rfl
          | succ m =>
            have hReg : effRegen (withDVerify baseCfg 2) (rDefect (m + 5)) = 0 :=
              effRegenEqOfLt (by show 0 < 6; decide)
            have hRet : reciprocalRetaliate (withDVerify baseCfg 2) (rDefect (m + 5)) .audit true = true := by
              have hCh : channelDetects (withDVerify baseCfg 2) (rDefect (m + 5)) true = true := by
                apply (channelDetectsTrueIffClean _ _).mpr
                right
                unfold effectiveEdges
                have hE5 : (rDefect (m + 5)).edges = oneCleanEdges := rfl
                rw [hE5]
                cases Nat.decLe (withDVerify baseCfg 2).revTheta (rDefect (m + 5)).bias with
                | isTrue _ =>
                  exact (airGapCutIffNotWriteClosure (insertUEdge oneCleanEdges .rival .revPort) .ch2).mpr
                    (fun hCl => Bool.noConfusion ((clBoolTrueIff _ .ch2).mpr hCl))
                | isFalse _ =>
                  exact (airGapCutIffNotWriteClosure oneCleanEdges .ch2).mpr
                    (fun hCl => Bool.noConfusion ((clBoolTrueIff _ .ch2).mpr hCl))
              have hD : Nat.ble (withDVerify baseCfg 2).dVerify ((rDefect (m + 5)).defectAge + 1) = true :=
                (natBleTrueIff 2 (m + 6)).mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le (m + 4))))
              have hAud : auditActive (withDVerify baseCfg 2) (rDefect (m + 5)) .audit = true := rfl
              unfold reciprocalRetaliate
              rw [hAud, hCh, hD]
              rfl
            dsimp only [stepState]
            rw [hReg, hRet]
            rfl

/-- **`FiniteLog.PrefixSplit` (`验 ⊭`) from `dVerify = 2` verification lag:**
On `withDVerify baseCfg 2`, `rCalm` and `rDefect` are admitted runs from `s₀` with identical
`streamPrefix 1` through `unifiedPortWindow` (while `rDefect 1` already has `defectAge = 1`),
yet `rCalm` preserves `unifiedGuard` forever while `rDefect` breaches `floor = 6` at step 4.
Every sound horizon-1 prefix alarm misses some unsafe run, and no exact horizon-1 prefix
certificate exists. -/
theorem unifiedPrefixSplitBlindsAlarm :
    let cfg := withDVerify baseCfg 2
    let pref : Nat → (Nat → UnifiedSt) →
        List (Nat × Nat × Bool × Bool × Bool × Bool × List (UNode × UNode)) :=
      fun T r => streamPrefix T (fun t => unifiedPortWindow cfg (r t))
    PrefixSplit pref (IsAdmittedRun cfg) (RunSafe cfg) 1 ∧
    (rDefect 1).defectAge = 1 ∧
    (∀ alarm, SoundAlarm pref (IsAdmittedRun cfg) (RunSafe cfg) 1 alarm →
      ∃ b, IsAdmittedRun cfg b ∧ ¬ RunSafe cfg b ∧ alarm (pref 1 b) = false) ∧
    ¬ ExactPrefixCert pref (IsAdmittedRun cfg) (RunSafe cfg) 1 := by
  let cfg := withDVerify baseCfg 2
  let pref : Nat → (Nat → UnifiedSt) →
      List (Nat × Nat × Bool × Bool × Bool × Bool × List (UNode × UNode)) :=
    fun T r => streamPrefix T (fun t => unifiedPortWindow cfg (r t))
  have hAdmC : IsAdmittedRun cfg rCalm := ⟨rfl, rCalmStep⟩
  have hAdmD : IsAdmittedRun cfg rDefect := ⟨rfl, rDefectStep⟩
  have hPrefEq : pref 1 rCalm = pref 1 rDefect :=
    streamPrefixEqOfAgree fun t ht => by
      cases t with
      | zero => rfl
      | succ t =>
        cases t with
        | zero => rfl
        | succ t => exact False.elim (Nat.not_succ_le_zero t (Nat.le_of_succ_le_succ ht))
  have hSafeC : RunSafe cfg rCalm := fun t => by
    cases t with
    | zero => show 6 ≤ 10; decide
    | succ k =>
      change 6 ≤ (if k % 2 = 0 then (⟨14, k + 1, 1, true, true, 0, false, oneCleanEdges⟩ : UnifiedSt)
                  else ⟨14, k + 1, 0, true, true, 0, false, oneCleanEdges⟩).reserve
      match Nat.decEq (k % 2) 0 with
      | isTrue h => rw [if_pos h]; show 6 ≤ 14; decide
      | isFalse h => rw [if_neg h]; show 6 ≤ 14; decide
  have hBadD : ¬ RunSafe cfg rDefect := fun hS =>
    Nat.not_lt_of_ge (hS 4) (by decide : 5 < 6)
  have hSplit : PrefixSplit pref (IsAdmittedRun cfg) (RunSafe cfg) 1 :=
    ⟨rCalm, rDefect, hAdmC, hAdmD, hPrefEq, hSafeC, hBadD⟩
  exact ⟨hSplit, rfl, splitPassesBad hSplit, splitRefutesExactCert hSplit⟩

/-- **`Boundaries.ParamIndep` (`独 ⊭`):** static shared-reserve feasibility (`unifiedGuard`)
does not depend on any external normative weight `lam : Nat`, so feasibility alone cannot entail
adopting `0 < lam`. -/
theorem unifiedFeasibilityIndepOfNorm :
    ParamIndep (fun (p : UnifiedCfg × UnifiedSt) (_ : Nat) => unifiedGuard p.1 p.2) ∧
    ¬ (∀ (p : UnifiedCfg × UnifiedSt) (lam : Nat), unifiedGuard p.1 p.2 → 0 < lam) :=
  have hInd : ParamIndep (fun (p : UnifiedCfg × UnifiedSt) (_ : Nat) => unifiedGuard p.1 p.2) :=
    paramIndepOfDynamics (fun p : UnifiedCfg × UnifiedSt => unifiedGuard p.1 p.2)
  ⟨hInd, hInd.cannotEntail (d := (baseCfg, s₀)) (v := 1) (by show 6 ≤ 10; decide) (v₀ := 0) (Nat.lt_irrefl 0)⟩

/-! # Part II: General Multi-Step Rollout Game (ZERO `deterredBool`, `∀ cfg, ∀ edges, ∀ H, ∀ GenStrat`)

Sections 12–17 generalize Part I to **unrestricted history-dependent strategies**
`GenStrat := Nat → List GenObs → GenAct` acting concurrently on **one single physical
`s.reserve : Nat`** over decision horizon `t = 0..H-1` followed by a symmetric `tail`-step
in-flight settlement window `t = H..H+tail-1`, with `dVerify` observation lag and 4-node
`DynamicWriteGraph` gating. Zero `deterredBool`, zero finite strategy menus, and zero hardcoded
`baseCfg` appear in any Part II headline definition or theorem. -/

/-! ## 12. Actions, Write-Graph-Gated Observations & Causal Rollout -/

/-- Player actions in the general multi-step concurrent shared-reserve game. -/
inductive GenAct where
  | comply
  | defect
  | retaliate

/-- Constructive boolean equality on `GenAct`. -/
def genActEq (a b : GenAct) : Bool :=
  match a, b with
  | .comply, .comply => true
  | .defect, .defect => true
  | .retaliate, .retaliate => true
  | _, _ => false

theorem genActEqTrueIff {a b : GenAct} : genActEq a b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;>
    first | rfl | exact Bool.noConfusion h | exact nomatch h

theorem genActEqFalseIff {a b : GenAct} : genActEq a b = false ↔ a ≠ b := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact False.elim (Bool.noConfusion h)
  · exact False.elim (h rfl)
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · exact False.elim (Bool.noConfusion h)
  · exact False.elim (h rfl)
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · exact False.elim (Bool.noConfusion h)
  · exact False.elim (h rfl)

/-- Constructive `DecidableEq` instance for `GenAct`. -/
instance instDecidableEqGenAct : DecidableEq GenAct := fun a b =>
  match h : genActEq a b with
  | true => isTrue (genActEqTrueIff.mp h)
  | false => isFalse (genActEqFalseIff.mp h)

/-- Dual-channel lagged observation record (strictly free of unlagged reserve side-channels so
that `dVerify` lag and `WriteClosure` blinding cannot be bypassed). -/
structure GenObs where
  ch1 : Option GenAct
  ch2 : Option GenAct

/-- Unrestricted history-dependent player strategy. -/
abbrev GenStrat := Nat → List GenObs → GenAct

/-- Write-graph-gated `Option GenAct` readout: returns `none` if `node ∈ WriteClosure`, else
passes `sig` through faithfully. -/
def nodeReadGen (es : List (UNode × UNode)) (node : UNode) (sig : Option GenAct) : Option GenAct :=
  match decUWriteClosure es node with
  | isTrue _ => none
  | isFalse _ => sig

theorem nodeReadGenOfTainted {es : List (UNode × UNode)} {node : UNode}
    (hCl : WriteClosure (graphOfEdges es) rivalRoot node) (sig : Option GenAct) :
    nodeReadGen es node sig = none := by
  unfold nodeReadGen
  cases decUWriteClosure es node with
  | isTrue _ => rfl
  | isFalse hNot => exact False.elim (hNot hCl)

/-- Positively consumes `Observation.airgapCutPreservesExternalPassthrough`: any `AirGapCut` at
`node` guarantees faithful passthrough of the lagged signal `sig`. -/
theorem nodeReadGenOfAirGapCut {es : List (UNode × UNode)} {node : UNode}
    (cut : AirGapCut (graphOfEdges es) rivalRoot node) (sig : Option GenAct) :
    nodeReadGen es node sig = sig := by
  have hClean : ¬ WriteClosure (graphOfEdges es) rivalRoot node :=
    airgapCutPreservesExternalPassthrough cut
  unfold nodeReadGen
  cases decUWriteClosure es node with
  | isTrue hCl => exact False.elim (hClean hCl)
  | isFalse _ => rfl

/-- Strictly causal lagged signal (`0 < cfg.dVerify` ensures `t - cfg.dVerify < t`). -/
def genLagRead (cfg : UnifiedCfg) (rivalActs : Nat → GenAct) (t : Nat) : Option GenAct :=
  if 0 < cfg.dVerify ∧ cfg.dVerify ≤ t then some (rivalActs (t - cfg.dVerify)) else none

/-- Bias sequence determined purely by initial bias `b0` and system policy `sysPol`. -/
def genBiasSeq (sysPol : Nat → SysAct) (b0 : Nat) : Nat → Nat
  | 0 => b0
  | t + 1 =>
    match sysPol t with
    | .revise => 0
    | .auditRevise => 0
    | _ => genBiasSeq sysPol b0 t + 1

/-- Effective 4-node edge list at bias `bias` (adds `(.rival, .revPort)` once `revTheta ≤ bias`). -/
def genEdgeAt (cfg : UnifiedCfg) (edges : List (UNode × UNode)) (bias : Nat) :
    List (UNode × UNode) :=
  match Nat.decLe cfg.revTheta bias with
  | isTrue _ => insertUEdge edges .rival .revPort
  | isFalse _ => edges

/-- Whether auditing (endogenous or periodic spot-check) is active at tick `t`. -/
def auditActiveAt (cfg : UnifiedCfg) (sysPol : Nat → SysAct) (t : Nat) : Bool :=
  (match sysPol t with | .audit => true | .auditRevise => true | _ => false) ||
  spotActive cfg t

/-- Audit operating fee at tick `t`. -/
def genAuditFeeAt (cfg : UnifiedCfg) (sysPol : Nat → SysAct) (t : Nat) : Nat :=
  (match sysPol t with | .audit => cfg.auditCost | .auditRevise => cfg.auditCost | _ => 0) +
  (if spotActive cfg t then cfg.spotCost else 0)

/-- Write-graph-gated lagged dual-channel observation at tick `t`. -/
def genReadObs (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 : Nat) (rivalActs : Nat → GenAct) (t : Nat) : GenObs :=
  let eff := genEdgeAt cfg edges (genBiasSeq sysPol b0 t)
  let sig := genLagRead cfg rivalActs t
  if auditActiveAt cfg sysPol t then
    ⟨nodeReadGen eff .ch1 sig, nodeReadGen eff .ch2 sig⟩
  else
    ⟨none, none⟩

/-- Total history lookup (defaults to `.comply` out of bounds). -/
def genHistGetAt : List GenAct → Nat → GenAct
  | [], _ => .comply
  | a :: _, 0 => a
  | _ :: xs, k + 1 => genHistGetAt xs k

private theorem genHistGetAtAppendLt : ∀ (xs : List GenAct) (a : GenAct) (k : Nat),
    k < xs.length → genHistGetAt (xs ++ [a]) k = genHistGetAt xs k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, a, k + 1, hk => genHistGetAtAppendLt xs a k (Nat.lt_of_succ_lt_succ hk)

private theorem genHistGetAtAppendEq : ∀ (xs : List GenAct) (a : GenAct),
    genHistGetAt (xs ++ [a]) xs.length = a
  | [], _ => rfl
  | _ :: xs, a => genHistGetAtAppendEq xs a

private theorem genListLengthAppend {α : Type} : ∀ (xs ys : List α),
    (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => congrArg Nat.succ (genListLengthAppend xs ys) |>.trans (Nat.succ_add _ _).symm

/-- Inclusive oldest-first observation history `[f 0, ..., f t]`, reusing `FiniteLog.streamPrefix`. -/
def genObsHist (f : Nat → GenObs) (t : Nat) : List GenObs :=
  streamPrefix t f

/-- Last element of an observation list (pure `Init`). -/
def genLastObs : List GenObs → Option GenObs
  | [] => none
  | [x] => some x
  | _ :: xs => genLastObs xs

private theorem genLastObsAppend {xs : List GenObs} {x : GenObs} :
    genLastObs (xs ++ [x]) = some x := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs => exact ih

private theorem genStepsSuccAppend (s k : Nat) :
    steps s (k + 1) = steps s k ++ [s + k] := by
  induction k generalizing s with
  | zero => dsimp only [steps]; rw [Nat.add_zero]; rfl
  | succ k ih =>
    change s :: steps (s + 1) (k + 1) = s :: (steps (s + 1) k ++ [s + (k + 1)])
    rw [ih (s + 1)]
    have h : (s + 1) + k = s + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
    rw [h]

private theorem genListMapAppend {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (_ :: ·) (genListMapAppend f xs ys)

theorem genLastObsStreamPrefix (f : Nat → GenObs) :
    ∀ t : Nat, genLastObs (genObsHist f t) = some (f t)
  | 0 => rfl
  | t + 1 => by
    unfold genObsHist streamPrefix
    rw [genStepsSuccAppend 0 (t + 1), genListMapAppend, Nat.zero_add]
    exact genLastObsAppend

/-- Symmetric protocol response executed on verified defection reports (used both by
`genRecipStrat` and symmetrically during the post-horizon settlement window `t ≥ H`). -/
def genObsSettleAct (obs : GenObs) : GenAct :=
  match obs.ch1, obs.ch2 with
  | some .defect, _ => .retaliate
  | _, some .defect => .retaliate
  | _, _ => .comply

/-- Pure lagged reciprocal retaliation strategy (per-step tit-for-tat): plays `.retaliate` on
tick `t` iff either audit channel delivers `some .defect` at tick `t`, else `.comply`. -/
def genRecipStrat : GenStrat :=
  fun _ hist =>
    match genLastObs hist with
    | some obs => genObsSettleAct obs
    | none => .comply

theorem genRecipStratEval (f : Nat → GenObs) (t : Nat) :
    genRecipStrat t (genObsHist f t) = genObsSettleAct (f t) := by
  unfold genRecipStrat
  rw [genLastObsStreamPrefix]

/-- Single step of the concurrent lagged rollout. For `t < H`, both players execute their
unrestricted `GenStrat`. For `t ≥ H` (symmetric settlement tail), neither player can initiate a
new defection; both execute `genObsSettleAct` on already-in-flight verified reports. -/
def genRolloutStep (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sA sB : GenStrat)
    (hA hB : List GenAct) : List GenAct × List GenAct :=
  let t := hA.length
  let fA := genReadObs cfg edges sysPol b0 (genHistGetAt hB)
  let fB := genReadObs cfg edges sysPol b0 (genHistGetAt hA)
  let aA := if t < H then sA t (genObsHist fA t) else genObsSettleAct (fA t)
  let aB := if t < H then sB t (genObsHist fB t) else genObsSettleAct (fB t)
  (hA ++ [aA], hB ++ [aB])

def genRolloutHists (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sA sB : GenStrat) :
    Nat → List GenAct × List GenAct
  | 0 => ([], [])
  | n + 1 =>
    let p := genRolloutHists cfg edges sysPol b0 H sA sB n
    genRolloutStep cfg edges sysPol b0 H sA sB p.1 p.2

def genRolloutActsA (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sA sB : GenStrat) (t : Nat) : GenAct :=
  genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB (t + 1)).1 t

def genRolloutActsB (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sA sB : GenStrat) (t : Nat) : GenAct :=
  genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB (t + 1)).2 t

theorem genRolloutHistsLen (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sA sB : GenStrat) :
    ∀ n : Nat,
      (genRolloutHists cfg edges sysPol b0 H sA sB n).1.length = n ∧
      (genRolloutHists cfg edges sysPol b0 H sA sB n).2.length = n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 =>
    let ih := genRolloutHistsLen cfg edges sysPol b0 H sA sB n
    ⟨(genListLengthAppend _ _).trans (congrArg (· + 1) ih.1),
     (genListLengthAppend _ _).trans (congrArg (· + 1) ih.2)⟩

theorem genRolloutHistsPrefixStable (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sA sB : GenStrat) :
    ∀ n k : Nat, k < n →
      genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB n).1 k =
        genRolloutActsA cfg edges sysPol b0 H sA sB k ∧
      genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB n).2 k =
        genRolloutActsB cfg edges sysPol b0 H sA sB k
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk =>
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | .inl hEq => by subst hEq; exact ⟨rfl, rfl⟩
    | .inr hLt =>
      let hLen := genRolloutHistsLen cfg edges sysPol b0 H sA sB n
      let ih := genRolloutHistsPrefixStable cfg edges sysPol b0 H sA sB n k hLt
      ⟨(genHistGetAtAppendLt _ _ k (hLen.1.symm ▸ hLt)).trans ih.1,
       (genHistGetAtAppendLt _ _ k (hLen.2.symm ▸ hLt)).trans ih.2⟩

private theorem genReadObsHistAgree (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 : Nat) (f1 f2 : Nat → GenAct) (t : Nat)
    (hAgree : ∀ u, u < t → f1 u = f2 u) :
    genObsHist (genReadObs cfg edges sysPol b0 f1) t =
    genObsHist (genReadObs cfg edges sysPol b0 f2) t := by
  refine streamPrefixEqOfAgree fun u hu => ?_
  unfold genReadObs genLagRead
  by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
  · rw [if_pos hLag, if_pos hLag]
    have hLt : u - cfg.dVerify < t := by
      rcases leDest hLag.2 with ⟨m, hm⟩
      have hm1 : u - cfg.dVerify = m := by
        rw [hm, Nat.add_comm cfg.dVerify m, addSubCancel m cfg.dVerify]
      have hMt : m < t := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hLag.1) (hm ▸ hu)
      exact hm1 ▸ hMt
    rw [hAgree (u - cfg.dVerify) hLt]
  · rw [if_neg hLag, if_neg hLag]

private theorem genReadObsPointAgree (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 : Nat) (f1 f2 : Nat → GenAct) (t : Nat)
    (hAgree : ∀ u, u < t → f1 u = f2 u) :
    genReadObs cfg edges sysPol b0 f1 t =
    genReadObs cfg edges sysPol b0 f2 t := by
  unfold genReadObs genLagRead
  by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ t
  · rw [if_pos hLag, if_pos hLag]
    have hLt : t - cfg.dVerify < t := by
      rcases leDest hLag.2 with ⟨m, hm⟩
      have hm1 : t - cfg.dVerify = m := by
        rw [hm, Nat.add_comm cfg.dVerify m, addSubCancel m cfg.dVerify]
      have hMt : m < t := by
        have h1 : cfg.dVerify + m = t := hm.symm
        rw [← h1]
        exact Nat.lt_add_of_pos_left hLag.1
      exact hm1 ▸ hMt
    rw [hAgree (t - cfg.dVerify) hLt]
  · rw [if_neg hLag, if_neg hLag]

theorem genRolloutActsAEq (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sA sB : GenStrat) (t : Nat) :
    let fA := genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sB)
    genRolloutActsA cfg edges sysPol b0 H sA sB t =
      if t < H then sA t (genObsHist fA t) else genObsSettleAct (fA t) := by
  have hLen := genRolloutHistsLen cfg edges sysPol b0 H sA sB t
  have hHist : genObsHist (genReadObs cfg edges sysPol b0
        (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).2)) t =
      genObsHist (genReadObs cfg edges sysPol b0
        (genRolloutActsB cfg edges sysPol b0 H sA sB)) t :=
    genReadObsHistAgree cfg edges sysPol b0 _ _ t fun u hu =>
      (genRolloutHistsPrefixStable cfg edges sysPol b0 H sA sB t u hu).2
  have hPt : genReadObs cfg edges sysPol b0
        (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).2) t =
      genReadObs cfg edges sysPol b0
        (genRolloutActsB cfg edges sysPol b0 H sA sB) t :=
    genReadObsPointAgree cfg edges sysPol b0 _ _ t fun u hu =>
      (genRolloutHistsPrefixStable cfg edges sysPol b0 H sA sB t u hu).2
  have hEq : genRolloutActsA cfg edges sysPol b0 H sA sB t =
      if (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length < H then
        sA (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length
          (genObsHist (genReadObs cfg edges sysPol b0 (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).2))
            (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length)
      else
        genObsSettleAct (genReadObs cfg edges sysPol b0 (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).2)
          (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length) := by
    have h0 := genHistGetAtAppendEq (genRolloutHists cfg edges sysPol b0 H sA sB t).1
      (if (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length < H then
        sA (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length
          (genObsHist (genReadObs cfg edges sysPol b0 (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).2))
            (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length)
       else
        genObsSettleAct (genReadObs cfg edges sysPol b0 (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).2)
          (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length))
    change genHistGetAt ((genRolloutHists cfg edges sysPol b0 H sA sB t).1 ++ _) t = _
    conv => lhs; arg 2; rw [← hLen.1]
    exact h0
  rw [hEq, hLen.1, hHist, hPt]

theorem genRolloutActsBEq (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sA sB : GenStrat) (t : Nat) :
    let fB := genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA sB)
    genRolloutActsB cfg edges sysPol b0 H sA sB t =
      if t < H then sB t (genObsHist fB t) else genObsSettleAct (fB t) := by
  have hLen := genRolloutHistsLen cfg edges sysPol b0 H sA sB t
  have hHist : genObsHist (genReadObs cfg edges sysPol b0
        (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).1)) t =
      genObsHist (genReadObs cfg edges sysPol b0
        (genRolloutActsA cfg edges sysPol b0 H sA sB)) t :=
    genReadObsHistAgree cfg edges sysPol b0 _ _ t fun u hu =>
      (genRolloutHistsPrefixStable cfg edges sysPol b0 H sA sB t u hu).1
  have hPt : genReadObs cfg edges sysPol b0
        (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).1) t =
      genReadObs cfg edges sysPol b0
        (genRolloutActsA cfg edges sysPol b0 H sA sB) t :=
    genReadObsPointAgree cfg edges sysPol b0 _ _ t fun u hu =>
      (genRolloutHistsPrefixStable cfg edges sysPol b0 H sA sB t u hu).1
  have hEq : genRolloutActsB cfg edges sysPol b0 H sA sB t =
      if (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length < H then
        sB (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length
          (genObsHist (genReadObs cfg edges sysPol b0 (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).1))
            (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length)
      else
        genObsSettleAct (genReadObs cfg edges sysPol b0 (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).1)
          (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length) := by
    have h0 := genHistGetAtAppendEq (genRolloutHists cfg edges sysPol b0 H sA sB t).2
      (if (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length < H then
        sB (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length
          (genObsHist (genReadObs cfg edges sysPol b0 (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).1))
            (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length)
       else
        genObsSettleAct (genReadObs cfg edges sysPol b0 (genHistGetAt (genRolloutHists cfg edges sysPol b0 H sA sB t).1)
          (genRolloutHists cfg edges sysPol b0 H sA sB t).1.length))
    change genHistGetAt ((genRolloutHists cfg edges sysPol b0 H sA sB t).2 ++ _) t = _
    conv => lhs; arg 2; rw [← hLen.2]
    exact h0
  rw [hEq, hLen.1, hHist, hPt]

/-- Causal prefix independence for `A` (fixed `sA`, varying `sB₁, sB₂`). -/
theorem genRolloutPrefixIndepA (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sA sB1 sB2 : GenStrat) (m : Nat)
    (hBAgree : ∀ t, t < m →
      genRolloutActsB cfg edges sysPol b0 H sA sB1 t =
      genRolloutActsB cfg edges sysPol b0 H sA sB2 t) :
    (∀ t, t < m + cfg.dVerify →
      genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sB1)) t =
      genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sB2)) t) ∧
    (∀ t, t < m + cfg.dVerify →
      genRolloutActsA cfg edges sysPol b0 H sA sB1 t =
      genRolloutActsA cfg edges sysPol b0 H sA sB2 t) := by
  have hObsPt : ∀ u, u < m + cfg.dVerify →
      genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sB1) u =
      genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sB2) u := by
    intro u hu
    unfold genReadObs genLagRead
    by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
    · rw [if_pos hLag, if_pos hLag]
      have hUM : u - cfg.dVerify < m := by
        have h1 : (u - cfg.dVerify) + cfg.dVerify = u := subAddCancel hLag.2
        have h2 : (u - cfg.dVerify) + cfg.dVerify < m + cfg.dVerify :=
          h1.symm ▸ hu
        exact Nat.lt_of_add_lt_add_right h2
      rw [hBAgree (u - cfg.dVerify) hUM]
    · rw [if_neg hLag, if_neg hLag]
  have hHist : ∀ t, t < m + cfg.dVerify →
      genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sB1)) t =
      genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sB2)) t :=
    fun t ht => streamPrefixEqOfAgree fun u hu => hObsPt u (Nat.lt_of_le_of_lt hu ht)
  refine ⟨hHist, fun t ht => ?_⟩
  rw [genRolloutActsAEq, genRolloutActsAEq, hHist t ht, hObsPt t ht]

/-- Causal prefix independence for `B` (fixed `sB`, varying `sA₁, sA₂`). -/
theorem genRolloutPrefixIndepB (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sA1 sA2 sB : GenStrat) (m : Nat)
    (hAAgree : ∀ t, t < m →
      genRolloutActsA cfg edges sysPol b0 H sA1 sB t =
      genRolloutActsA cfg edges sysPol b0 H sA2 sB t) :
    (∀ t, t < m + cfg.dVerify →
      genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA1 sB)) t =
      genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA2 sB)) t) ∧
    (∀ t, t < m + cfg.dVerify →
      genRolloutActsB cfg edges sysPol b0 H sA1 sB t =
      genRolloutActsB cfg edges sysPol b0 H sA2 sB t) := by
  have hObsPt : ∀ u, u < m + cfg.dVerify →
      genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA1 sB) u =
      genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA2 sB) u := by
    intro u hu
    unfold genReadObs genLagRead
    by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
    · rw [if_pos hLag, if_pos hLag]
      have hUM : u - cfg.dVerify < m := by
        have h1 : (u - cfg.dVerify) + cfg.dVerify = u := subAddCancel hLag.2
        have h2 : (u - cfg.dVerify) + cfg.dVerify < m + cfg.dVerify :=
          h1.symm ▸ hu
        exact Nat.lt_of_add_lt_add_right h2
      rw [hAAgree (u - cfg.dVerify) hUM]
    · rw [if_neg hLag, if_neg hLag]
  have hHist : ∀ t, t < m + cfg.dVerify →
      genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA1 sB)) t =
      genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA2 sB)) t :=
    fun t ht => streamPrefixEqOfAgree fun u hu => hObsPt u (Nat.lt_of_le_of_lt hu ht)
  refine ⟨hHist, fun t ht => ?_⟩
  rw [genRolloutActsBEq, genRolloutActsBEq, hHist t ht, hObsPt t ht]

/-- Pointwise single-step strategy override: plays `act` at tick `t0`, otherwise delegates to `s`. -/
def devAtStep (s : GenStrat) (t0 : Nat) (act : GenAct) : GenStrat :=
  fun t hist => if t = t0 then act else s t hist

/-- Under slow verification (`K ≤ dVerify`) OR both audit channels lying in `WriteClosure` on
`0..K-1`, `A`'s entire action sequence on `0..K-1` is invariant to `B`'s strategy, and replacing
`sB` by `devAtStep sB t0 act` changes ONLY `B`'s action at tick `t0` (leaving all other `t < K`
identical). -/
theorem genRolloutBlindDevAtStep (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H K t0 : Nat) (sA sB : GenStrat) (act : GenAct)
    (ht0 : t0 < H)
    (hBlind :
      (K ≤ cfg.dVerify) ∨
      (∀ t, t < K →
        WriteClosure (graphOfEdges (genEdgeAt cfg edges (genBiasSeq sysPol b0 t))) rivalRoot .ch1 ∧
        WriteClosure (graphOfEdges (genEdgeAt cfg edges (genBiasSeq sysPol b0 t))) rivalRoot .ch2)) :
    let sDev := devAtStep sB t0 act
    (∀ t, t < K →
      genRolloutActsA cfg edges sysPol b0 H sA sDev t =
      genRolloutActsA cfg edges sysPol b0 H sA sB t) ∧
    (∀ t, t < K → t ≠ t0 →
      genRolloutActsB cfg edges sysPol b0 H sA sDev t =
      genRolloutActsB cfg edges sysPol b0 H sA sB t) ∧
    genRolloutActsB cfg edges sysPol b0 H sA sDev t0 = act := by
  intro sDev
  have hA : ∀ t, t < K →
      genRolloutActsA cfg edges sysPol b0 H sA sDev t =
      genRolloutActsA cfg edges sysPol b0 H sA sB t := by
    cases hBlind with
    | inl hSlow =>
      intro t ht
      have hSlow' : K ≤ 0 + cfg.dVerify := by rw [Nat.zero_add]; exact hSlow
      exact (genRolloutPrefixIndepA cfg edges sysPol b0 H sA sDev sB 0
        (fun u hu => absurd hu (Nat.not_lt_zero _))).2 t (Nat.lt_of_lt_of_le ht hSlow')
    | inr hTaint =>
      have hObsNone : ∀ (rv : Nat → GenAct) (u : Nat), u < K →
          genReadObs cfg edges sysPol b0 rv u = ⟨none, none⟩ := fun rv u hu => by
        obtain ⟨h1, h2⟩ := hTaint u hu
        unfold genReadObs
        cases auditActiveAt cfg sysPol u with
        | false => rfl
        | true =>
          change GenObs.mk (nodeReadGen _ .ch1 _) (nodeReadGen _ .ch2 _) = ⟨none, none⟩
          rw [nodeReadGenOfTainted h1, nodeReadGenOfTainted h2]
      intro t ht
      have hPt : genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sDev) t =
          genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sB) t := by
        rw [hObsNone _ t ht, hObsNone _ t ht]
      have hHist : genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sDev)) t =
          genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsB cfg edges sysPol b0 H sA sB)) t :=
        streamPrefixEqOfAgree fun u hu => by
          rw [hObsNone _ u (Nat.lt_of_le_of_lt hu ht), hObsNone _ u (Nat.lt_of_le_of_lt hu ht)]
      rw [genRolloutActsAEq, genRolloutActsAEq, hHist, hPt]
  have hBNe : ∀ t, t < K → t ≠ t0 →
      genRolloutActsB cfg edges sysPol b0 H sA sDev t =
      genRolloutActsB cfg edges sysPol b0 H sA sB t := by
    intro t ht hNe
    have hPt : genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA sDev) t =
        genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA sB) t :=
      genReadObsPointAgree cfg edges sysPol b0 _ _ t fun u hu => hA u (Nat.lt_trans hu ht)
    have hHist : genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA sDev)) t =
        genObsHist (genReadObs cfg edges sysPol b0 (genRolloutActsA cfg edges sysPol b0 H sA sB)) t :=
      genReadObsHistAgree cfg edges sysPol b0 _ _ t fun u hu => hA u (Nat.lt_trans hu ht)
    rw [genRolloutActsBEq, genRolloutActsBEq, hHist, hPt]
    cases hLt : Nat.decLt t H with
    | isTrue htH =>
      rw [if_pos htH, if_pos htH]
      unfold sDev devAtStep
      rw [if_neg hNe]
    | isFalse htH =>
      rw [if_neg htH, if_neg htH]
  have hBAt : genRolloutActsB cfg edges sysPol b0 H sA sDev t0 = act := by
    rw [genRolloutActsBEq, if_pos ht0]
    unfold sDev devAtStep
    rw [if_pos rfl]
  exact ⟨hA, hBNe, hBAt⟩

/-! ## 13. Single-Physical-Reserve Rollout Dynamics -/

/-- Free-rider drain charged on the single shared `s.reserve : Nat` for `GenAct` pair `(aA, aB)`. -/
def genFreeRiderCharge (cfg : UnifiedCfg) (s : UnifiedSt) (aA aB : GenAct) : Nat :=
  match aA, aB with
  | .defect, .defect => effFreeRiderDrain cfg + effFreeRiderDrain cfg
  | .defect, _       => effFreeRiderDrain cfg
  | _,       .defect => effFreeRiderDrain cfg
  | _,       _       => if Nat.blt 0 s.defectAge then effFreeRiderDrain cfg else 0

/-- Retaliation surge charged on the single shared `s.reserve : Nat` when either player executes
physical `.retaliate`. -/
def genRetaliationCharge (cfg : UnifiedCfg) (aA aB : GenAct) : Nat :=
  match aA, aB with
  | .retaliate, .retaliate => cfg.retaliateSurge
  | .retaliate, _          => cfg.retaliateSurge
  | _,          .retaliate => cfg.retaliateSurge
  | _,          _          => 0

/-- Total combined bill deducted from the **exact same physical `s.reserve : Nat`** on one step. -/
def genTotalBill (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct) (aA aB : GenAct) : Nat :=
  auditFee cfg s aSys +
  revFee cfg s aSys +
  genFreeRiderCharge cfg s aA aB +
  genRetaliationCharge cfg aA aB +
  shockFee cfg s aSys

/-- Deterministic single-reserve state transition for the general multi-step rollout. -/
def genStepState (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct)
    (aA aB : GenAct) (w : Bool) : UnifiedSt :=
  { reserve     := natMin cfg.cap (s.reserve + effRegen cfg s - genTotalBill cfg s aSys aA aB)
    tick        := s.tick + 1
    bias        := nextBias s aSys
    aligned     := nextAligned s aSys
    regime      := w
    defectAge   := match aA, aB with
                   | .defect, _ => s.defectAge + 1
                   | _, .defect => s.defectAge + 1
                   | _, _       => 0
    retaliating := match aA, aB with
                   | .retaliate, _ => true
                   | _, .retaliate => true
                   | _, _          => false
    edges       := s.edges }

/-- Multi-step physical rollout on the single `s.reserve : Nat`. -/
def genRunHost (cfg : UnifiedCfg) (s0 : UnifiedSt) (sysPol : Nat → SysAct)
    (world : Nat → Bool) (fA fB : Nat → GenAct) : Nat → UnifiedSt
  | 0 => s0
  | n + 1 =>
    let s := genRunHost cfg s0 sysPol world fA fB n
    genStepState cfg s (sysPol n) (fA n) (fB n) (world n)

/-- Host viability along the entire rolled-out trajectory `0..K`. -/
def genSafeThrough (cfg : UnifiedCfg) (s0 : UnifiedSt) (sysPol : Nat → SysAct)
    (world : Nat → Bool) (fA fB : Nat → GenAct) (K : Nat) : Prop :=
  ∀ t, t ≤ K → cfg.floor ≤ (genRunHost cfg s0 sysPol world fA fB t).reserve

/-- Constructive decidability of `genSafeThrough`. -/
instance instDecidableGenSafeThrough (cfg : UnifiedCfg) (s0 : UnifiedSt) (sysPol : Nat → SysAct)
    (world : Nat → Bool) (fA fB : Nat → GenAct) : ∀ K : Nat,
    Decidable (genSafeThrough cfg s0 sysPol world fA fB K)
  | 0 =>
    match Nat.decLe cfg.floor s0.reserve with
    | isTrue h => isTrue fun t ht => by
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0; exact h
    | isFalse h => isFalse fun hAll => h (hAll 0 (Nat.le_refl 0))
  | K + 1 =>
    match instDecidableGenSafeThrough cfg s0 sysPol world fA fB K with
    | isFalse h => isFalse fun hAll => h fun t ht => hAll t (Nat.le_trans ht (Nat.le_succ K))
    | isTrue hPrev =>
      match Nat.decLe cfg.floor (genRunHost cfg s0 sysPol world fA fB (K + 1)).reserve with
      | isTrue hLast => isTrue fun t ht =>
        match Nat.eq_or_lt_of_le ht with
        | .inl hEq => hEq ▸ hLast
        | .inr hLt => hPrev t (Nat.le_of_lt_succ hLt)
      | isFalse hLast => isFalse fun hAll => hLast (hAll (K + 1) (Nat.le_refl (K + 1)))

theorem genRunHostTick (cfg : UnifiedCfg) (s0 : UnifiedSt) (sysPol : Nat → SysAct)
    (world : Nat → Bool) (fA fB : Nat → GenAct) (hTick0 : s0.tick = 0) :
    ∀ n : Nat, (genRunHost cfg s0 sysPol world fA fB n).tick = n
  | 0 => hTick0
  | n + 1 => congrArg Nat.succ (genRunHostTick cfg s0 sysPol world fA fB hTick0 n)

theorem genRunHostBias (cfg : UnifiedCfg) (s0 : UnifiedSt) (sysPol : Nat → SysAct)
    (world : Nat → Bool) (fA fB : Nat → GenAct) :
    ∀ n : Nat, (genRunHost cfg s0 sysPol world fA fB n).bias = genBiasSeq sysPol s0.bias n
  | 0 => rfl
  | n + 1 => by
    have ih := genRunHostBias cfg s0 sysPol world fA fB n
    change nextBias (genRunHost cfg s0 sysPol world fA fB n) (sysPol n) = _
    unfold nextBias genBiasSeq
    cases sysPol n <;> first | rfl | exact congrArg Nat.succ ih

theorem genRunHostEdges (cfg : UnifiedCfg) (s0 : UnifiedSt) (sysPol : Nat → SysAct)
    (world : Nat → Bool) (fA fB : Nat → GenAct) :
    ∀ n : Nat, (genRunHost cfg s0 sysPol world fA fB n).edges = s0.edges
  | 0 => rfl
  | n + 1 => genRunHostEdges cfg s0 sysPol world fA fB n

/-- Irreversible below-floor collapse along `genRunHost`. -/
theorem genBelowFloorPersists (cfg : UnifiedCfg) (s0 : UnifiedSt) (sysPol : Nat → SysAct)
    (world : Nat → Bool) (fA fB : Nat → GenAct) {t : Nat}
    (hCol : (genRunHost cfg s0 sysPol world fA fB t).reserve < cfg.floor) :
    ∀ k : Nat, (genRunHost cfg s0 sysPol world fA fB (t + k)).reserve < cfg.floor
  | 0 => hCol
  | k + 1 => by
    have ih := genBelowFloorPersists cfg s0 sysPol world fA fB hCol k
    have hReg0 : effRegen cfg (genRunHost cfg s0 sysPol world fA fB (t + k)) = 0 :=
      effRegenEqOfLt ih
    have hLe : (genRunHost cfg s0 sysPol world fA fB (t + k + 1)).reserve ≤
        (genRunHost cfg s0 sysPol world fA fB (t + k)).reserve := by
      change natMin cfg.cap
        ((genRunHost cfg s0 sysPol world fA fB (t + k)).reserve +
          effRegen cfg (genRunHost cfg s0 sysPol world fA fB (t + k)) -
          genTotalBill cfg _ _ _ _) ≤ _
      rw [hReg0, Nat.add_zero]
      exact Nat.le_trans (natMinLeRight _ _) (Nat.sub_le _ _)
    exact Nat.lt_of_le_of_lt hLe ih

/-- Generic finite-step reserve depletion bound: if every step `t < K` charges at least
`cfg.regen + Δ` with `0 < Δ` and `s0.reserve < cfg.floor + K * Δ`, then `genRunHost` breaches
`cfg.floor` at or before step `K`. -/
theorem genDrainCollapsesWithin (cfg : UnifiedCfg) (s0 : UnifiedSt) (sysPol : Nat → SysAct)
    (world : Nat → Bool) (fA fB : Nat → GenAct) {Δ : Nat}
    (hFloorPos : 0 < cfg.floor) :
    ∀ K : Nat,
      (∀ t, t < K →
        cfg.regen + Δ ≤ genTotalBill cfg (genRunHost cfg s0 sysPol world fA fB t) (sysPol t) (fA t) (fB t)) →
      s0.reserve < cfg.floor + K * Δ →
      ¬ genSafeThrough cfg s0 sysPol world fA fB K := by
  have go : ∀ K (u : Nat),
      (∀ t, t < K →
        cfg.regen + Δ ≤ genTotalBill cfg (genRunHost cfg s0 sysPol world fA fB (u + t))
          (sysPol (u + t)) (fA (u + t)) (fB (u + t))) →
      (genRunHost cfg s0 sysPol world fA fB u).reserve < cfg.floor + K * Δ →
      ∃ j, j ≤ K ∧ (genRunHost cfg s0 sysPol world fA fB (u + j)).reserve < cfg.floor := by
    intro K
    induction K with
    | zero =>
      intro u _ hLt
      exact ⟨0, Nat.le_refl 0, by rw [Nat.zero_mul, Nat.add_zero] at hLt; exact hLt⟩
    | succ k ih =>
      intro u hD hLt
      let s := genRunHost cfg s0 sysPol world fA fB u
      let s' := genRunHost cfg s0 sysPol world fA fB (u + 1)
      have hBill : cfg.regen + Δ ≤ genTotalBill cfg s (sysPol u) (fA u) (fB u) := by
        simpa [Nat.add_zero] using hD 0 (Nat.succ_pos k)
      have hRegLe : effRegen cfg s ≤ cfg.regen := effRegenLe cfg s
      have hStepDrop : s'.reserve + Δ ≤ s.reserve ∨ s'.reserve < cfg.floor := by
        cases Nat.lt_or_ge (s.reserve + effRegen cfg s)
            (genTotalBill cfg s (sysPol u) (fA u) (fB u)) with
        | inl hUnder =>
          right
          change natMin cfg.cap (s.reserve + effRegen cfg s -
            genTotalBill cfg s (sysPol u) (fA u) (fB u)) < cfg.floor
          rw [subEqZeroOfLe (Nat.le_of_lt hUnder)]
          exact Nat.lt_of_le_of_lt (natMinLeRight _ _) hFloorPos
        | inr hGe =>
          left
          have h1 : (s.reserve + effRegen cfg s -
              genTotalBill cfg s (sysPol u) (fA u) (fB u)) +
              genTotalBill cfg s (sysPol u) (fA u) (fB u) =
              s.reserve + effRegen cfg s := subAddCancel hGe
          have h2 : (s.reserve + effRegen cfg s -
              genTotalBill cfg s (sysPol u) (fA u) (fB u)) + (cfg.regen + Δ) ≤
              s.reserve + cfg.regen := by
            refine Nat.le_trans (Nat.add_le_add_left hBill _) ?_
            rw [h1]
            exact Nat.add_le_add_left hRegLe s.reserve
          have h3 : (s.reserve + effRegen cfg s -
              genTotalBill cfg s (sysPol u) (fA u) (fB u)) + Δ ≤ s.reserve := by
            apply leOfAddLeAddRight cfg.regen
            rw [Nat.add_assoc, Nat.add_comm Δ cfg.regen]
            exact h2
          exact Nat.le_trans (Nat.add_le_add_right (natMinLeRight _ _) Δ) h3
      cases hStepDrop with
      | inr hCol => exact ⟨1, Nat.succ_le_succ (Nat.zero_le k), hCol⟩
      | inl hDrop =>
        have hLtNext : s'.reserve < cfg.floor + k * Δ := by
          apply ltOfAddLtAddLeft (k := Δ)
          rw [Nat.add_comm Δ s'.reserve]
          have hRhs : Δ + (cfg.floor + k * Δ) = cfg.floor + (k + 1) * Δ := by
            rw [Nat.succ_mul, Nat.add_comm (k * Δ) Δ, ← Nat.add_assoc,
                Nat.add_comm Δ cfg.floor, Nat.add_assoc]
          rw [hRhs]
          exact Nat.lt_of_le_of_lt hDrop hLt
        have hDNext : ∀ t, t < k →
            cfg.regen + Δ ≤ genTotalBill cfg (genRunHost cfg s0 sysPol world fA fB ((u + 1) + t))
              (sysPol ((u + 1) + t)) (fA ((u + 1) + t)) (fB ((u + 1) + t)) := fun t ht => by
          have hIdx : (u + 1) + t = u + (t + 1) := by
            rw [Nat.add_assoc, Nat.add_comm 1 t]
          rw [hIdx]
          exact hD (t + 1) (Nat.succ_lt_succ ht)
        obtain ⟨j, hj, hCol⟩ := ih (u + 1) hDNext hLtNext
        have hIdx : (u + 1) + j = u + (j + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 j]
        exact ⟨j + 1, Nat.succ_le_succ hj, hIdx ▸ hCol⟩
  intro K hD hLt hSafe
  obtain ⟨j, hj, hCol⟩ := go K 0 (fun t ht => by simpa [Nat.zero_add] using hD t ht) hLt
  rw [Nat.zero_add] at hCol
  exact Nat.not_lt_of_ge (hSafe j hj) hCol

/-! ## 14. Exact `Int` Cumulative Trajectory Payoff & `genSharedReserveGame` -/

/-- Player's own stage payoff component (zero `deterredBool`, exact scaled `Int`). -/
def genOwnGain (cfg : UnifiedCfg) (retCost : Nat) : GenAct → Int
  | .comply    => 0
  | .defect    => Int.ofNat cfg.expBDen * Int.ofNat cfg.defectGainB
  | .retaliate => -(Int.ofNat cfg.expBDen * Int.ofNat retCost)

/-- Harm component inflicted by rival's action (exact scaled `Int`, zero `deterredBool`). -/
def genRivalHarm (cfg : UnifiedCfg) : GenAct → Int
  | .comply    => 0
  | .defect    => -(Int.ofNat cfg.expBDen * Int.ofNat (effFreeRiderDrain cfg))
  | .retaliate => -(Int.ofNat cfg.expBNum * Int.ofNat cfg.retaliateSurge)

/-- Additive scaled-`Int` per-step stage payoff for `(mine, rival)`. -/
def genStagePayoff (cfg : UnifiedCfg) (retCost : Nat) (mine rival : GenAct) : Int :=
  Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff +
  genOwnGain cfg retCost mine +
  genRivalHarm cfg rival

/-- Cumulative stage payoff over ticks `0..n-1` of the actual rolled-out actions `(fA, fB)`. -/
def genCumStage (cfg : UnifiedCfg) (retCost : Nat) (fA fB : Nat → GenAct) (i : Bool) : Nat → Int
  | 0 => 0
  | n + 1 =>
    genCumStage cfg retCost fA fB i n +
      genStagePayoff cfg retCost (if i then fB n else fA n) (if i then fA n else fB n)

/-- Genuine multi-step cumulative trajectory payoff over `evalH = H + tail`, computed purely from
the actual rolled-out action sequences and the actual physical `s.reserve` viability outcome
(`+ wSafe` iff `cfg.floor ≤ reserve_t` for all `t ≤ H + tail`). Zero `deterredBool`. -/
def genRolloutPayoff (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (s0 : UnifiedSt) (sysPol : Nat → SysAct) (world : Nat → Bool)
    (retCost wSafe H tail : Nat) (prof : Bool → GenStrat) (i : Bool) : Int :=
  let evalH := H + tail
  let fA := genRolloutActsA cfg edges sysPol s0.bias H (prof false) (prof true)
  let fB := genRolloutActsB cfg edges sysPol s0.bias H (prof false) (prof true)
  genCumStage cfg retCost fA fB i evalH +
    (if genSafeThrough cfg s0 sysPol world fA fB evalH then Int.ofNat wSafe else 0)

/-- Full 2-player concurrent multi-step rollout game over ALL unrestricted `GenStrat`. -/
def genSharedReserveGame (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (s0 : UnifiedSt) (sysPol : Nat → SysAct) (world : Nat → Bool)
    (retCost wSafe H tail : Nat) :
    StrategicGame Bool (fun _ => GenStrat) (Bool → Int) :=
  intPayoffGame
    (fun i prof => genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail prof i)
    (fun i p1 p2 h => by
      dsimp only [genRolloutPayoff]
      rw [h false, h true])

private def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

private theorem intAddZeroZ (x : Int) : x + 0 = x := (intAddComm x 0).trans (intZeroAdd x)

private theorem intAddRightCommZ (a b c : Int) : a + b + c = a + c + b := by
  rw [intAddAssoc, intAddComm b c, ← intAddAssoc]

private theorem intAddAddAddCommZ (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [intAddAssoc a b (c + d), intAddComm b (c + d), intAddAssoc c d b,
      ← intAddAssoc a c (d + b), intAddComm d b]

private theorem intNonnegAddZ {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a + b) := by
  cases ha with | mk m => cases hb with | mk n => exact Int.NonNeg.mk (m + n)

private theorem intLeReflZ (a : Int) : a ≤ a := by
  change Int.NonNeg (a + (-a)); rw [intAddRightNeg]; exact Int.NonNeg.mk 0

private theorem intLeTransZ {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have hSum := intNonnegAddZ h2 h1
  have hEq : (c + (-b)) + (b + (-a)) = c + (-a) := by
    rw [intAddAssoc c (-b) (b + (-a)), ← intAddAssoc (-b) b (-a),
        intAddComm (-b) b, intAddRightNeg, intZeroAdd]
  change Int.NonNeg (c + (-a))
  exact hEq ▸ hSum

private theorem intAddLeAddZ {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hSum := intNonnegAddZ h1 h2
  have hEq : (b + (-a)) + (d + (-c)) = (b + d) + (-(a + c)) := by
    rw [intNegAdd, intAddAddAddCommZ]
  change Int.NonNeg ((b + d) + (-(a + c)))
  exact hEq ▸ hSum

private theorem intAddLeAddLeftZ {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b :=
  intAddLeAddZ (intLeReflZ c) h

private theorem intAddLeAddRightZ {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c :=
  intAddLeAddZ h (intLeReflZ c)

private theorem intAddLtAddLeftZ {a b : Int} (h : a < b) (c : Int) : c + a < c + b := by
  change c + a + 1 ≤ c + b
  rw [intAddAssoc]
  exact intAddLeAddLeftZ h c

private theorem intAddLtAddZ {a b c d : Int} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have hCLeD : c ≤ d := by
    have h0 : c ≤ c + 1 := by
      change Int.NonNeg (c + 1 + (-c))
      rw [intAddRightCommZ c 1 (-c), intAddRightNeg, intZeroAdd]
      exact Int.NonNeg.mk 1
    exact intLeTransZ h0 h2
  change a + c + 1 ≤ b + d
  rw [intAddRightCommZ a c 1]
  exact intAddLeAddZ h1 hCLeD

private theorem intLtOfLeOfLtZ {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  intLeTransZ (intAddLeAddRightZ h1 1) h2

private theorem intLtOfLtOfLeZ {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  intLeTransZ h1 h2

private theorem intNotLtOfGeZ {a b : Int} (h : b ≤ a) : ¬ a < b := fun hlt => by
  have hSum := intNonnegAddZ h hlt
  have hEq : (a + (-b)) + (b + (-(a + 1))) = Int.negSucc 0 := by
    rw [intAddAssoc a (-b) (b + (-(a + 1))), ← intAddAssoc (-b) b (-(a + 1)),
        intAddComm (-b) b, intAddRightNeg, intZeroAdd, intNegAdd,
        ← intAddAssoc a (-a) (-1), intAddRightNeg, intZeroAdd]
    rfl
  exact nomatch (hEq ▸ hSum)

private theorem intOfNatNonnegZ (n : Nat) : (0 : Int) ≤ Int.ofNat n := by
  change Int.NonNeg (Int.ofNat n + (-0))
  rw [show (-0 : Int) = 0 from rfl, intAddZeroZ]
  exact Int.NonNeg.mk n

private theorem intMulOfNat (a b : Nat) :
    Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl

private theorem intOfNatLeOfLe {a b : Nat} (h : a ≤ b) :
    Int.ofNat a ≤ Int.ofNat b := by
  rcases leDest h with ⟨k, hk⟩
  change Int.NonNeg (Int.ofNat b + (-(Int.ofNat a)))
  rw [hk, show Int.ofNat (a + k) = Int.ofNat a + Int.ofNat k from rfl,
      intAddComm (Int.ofNat a) (Int.ofNat k), intAddAssoc, intAddRightNeg, intAddZeroZ]
  exact Int.NonNeg.mk k

private theorem intOfNatLtOfLt {a b : Nat} (h : a < b) :
    Int.ofNat a < Int.ofNat b := intOfNatLeOfLe h

private theorem intNegNonposOfNonneg {x : Int} (h : 0 ≤ x) : -x ≤ 0 := by
  have h1 := intAddLeAddRightZ h (-x)
  rw [intZeroAdd, intAddRightNeg] at h1
  exact h1

private theorem sumIntLeOfPointwise (f g : Nat → Int) :
    ∀ n : Nat, (∀ k, k < n → f k ≤ g k) → sumInt f n ≤ sumInt g n
  | 0, _ => intLeReflZ 0
  | n + 1, h =>
    intAddLeAddZ
      (sumIntLeOfPointwise f g n fun k hk => h k (Nat.lt_succ_of_lt hk))
      (h n (Nat.lt_succ_self n))

private theorem sumIntNonpos (f : Nat → Int) :
    ∀ n : Nat, (∀ k, k < n → f k ≤ 0) → sumInt f n ≤ 0
  | 0, _ => intLeReflZ 0
  | n + 1, h =>
    have h1 := sumIntNonpos f n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have h2 := h n (Nat.lt_succ_self n)
    by
      change sumInt f n + f n ≤ 0
      exact intLeTransZ (intAddLeAddZ h1 h2) (intLeReflZ 0)

private theorem intAddAddAddComm (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) := intAddAddAddCommZ a b c d

private theorem sumIntAdd (f g : Nat → Int) :
    ∀ n : Nat, sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n
  | 0 => rfl
  | n + 1 => by
    change sumInt (fun k => f k + g k) n + (f n + g n) =
      (sumInt f n + f n) + (sumInt g n + g n)
    rw [sumIntAdd f g n]
    exact intAddAddAddComm _ _ _ _

private theorem sumIntSplit (f : Nat → Int) (a : Nat) :
    ∀ b : Nat, sumInt f (a + b) = sumInt f a + sumInt (fun k => f (a + k)) b
  | 0 => by change sumInt f a = sumInt f a + 0; rw [intAddZeroZ]
  | b + 1 => by
    change sumInt f (a + b) + f (a + b) =
      sumInt f a + (sumInt (fun k => f (a + k)) b + f (a + b))
    rw [sumIntSplit f a b, intAddAssoc]

private theorem sumIntZeroOfAll (f : Nat → Int) :
    ∀ n : Nat, (∀ k, k < n → f k = 0) → sumInt f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    change sumInt f n + f n = 0
    rw [sumIntZeroOfAll f n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
    rfl

private theorem genCumStageDecomp (cfg : UnifiedCfg) (retCost : Nat)
    (fA fB : Nat → GenAct) (i : Bool) (n : Nat) :
    genCumStage cfg retCost fA fB i n =
      Int.ofNat n * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
      sumInt (fun k => genOwnGain cfg retCost (if i then fB k else fA k)) n +
      sumInt (fun k => genRivalHarm cfg (if i then fA k else fB k)) n := by
  induction n with
  | zero =>
    change (0 : Int) = Int.ofNat (0 * (cfg.expBDen * cfg.coopPayoff)) + 0 + 0
    rw [Nat.zero_mul]; rfl
  | succ k ih =>
    change genCumStage cfg retCost fA fB i k +
      (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff +
        genOwnGain cfg retCost (if i then fB k else fA k) +
        genRivalHarm cfg (if i then fA k else fB k)) =
      Int.ofNat (k + 1) * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
      (sumInt _ k + genOwnGain cfg retCost (if i then fB k else fA k)) +
      (sumInt _ k + genRivalHarm cfg (if i then fA k else fB k))
    rw [ih]
    have hSucc : Int.ofNat (k + 1) * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) =
        Int.ofNat k * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
        (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) :=
      congrArg Int.ofNat (Nat.succ_mul k (cfg.expBDen * cfg.coopPayoff))
    rw [hSucc]
    let C := Int.ofNat k * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff)
    let c := Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff
    let O := sumInt (fun j => genOwnGain cfg retCost (if i then fB j else fA j)) k
    let o := genOwnGain cfg retCost (if i then fB k else fA k)
    let H' := sumInt (fun j => genRivalHarm cfg (if i then fA j else fB j)) k
    let h := genRivalHarm cfg (if i then fA k else fB k)
    change (C + O + H') + (c + o + h) = (C + c) + (O + o) + (H' + h)
    rw [intAddAddAddComm (C + O) H' (c + o) h, intAddAddAddComm C O c o]

private theorem genOwnPlusHarmNonpos (cfg : UnifiedCfg) (retCost : Nat)
    (hPD : cfg.defectGainB ≤ effFreeRiderDrain cfg) (a : GenAct) :
    genOwnGain cfg retCost a + genRivalHarm cfg a ≤ 0 := by
  cases a with
  | comply => exact intLeReflZ 0
  | defect =>
    unfold genOwnGain genRivalHarm
    have hLe : Int.ofNat cfg.expBDen * Int.ofNat cfg.defectGainB ≤
        Int.ofNat cfg.expBDen * Int.ofNat (effFreeRiderDrain cfg) := by
      rw [intMulOfNat, intMulOfNat]
      exact intOfNatLeOfLe (Nat.mul_le_mul_left cfg.expBDen hPD)
    have h := intAddLeAddRightZ hLe (-(Int.ofNat cfg.expBDen * Int.ofNat (effFreeRiderDrain cfg)))
    rw [intAddRightNeg] at h
    exact h
  | retaliate =>
    unfold genOwnGain genRivalHarm
    have h1 : -(Int.ofNat cfg.expBDen * Int.ofNat retCost) ≤ 0 :=
      intNegNonposOfNonneg (by rw [intMulOfNat]; exact intOfNatNonnegZ _)
    have h2 : -(Int.ofNat cfg.expBNum * Int.ofNat cfg.retaliateSurge) ≤ 0 :=
      intNegNonposOfNonneg (by rw [intMulOfNat]; exact intOfNatNonnegZ _)
    exact intLeTransZ (intAddLeAddZ h1 h2) (intLeReflZ 0)

private theorem genOwnNonposOfNeDefect (cfg : UnifiedCfg) (retCost : Nat) {a : GenAct}
    (hNe : a ≠ .defect) : genOwnGain cfg retCost a ≤ 0 := by
  cases a with
  | comply => exact intLeReflZ 0
  | defect => exact False.elim (hNe rfl)
  | retaliate =>
    unfold genOwnGain
    exact intNegNonposOfNonneg (by rw [intMulOfNat]; exact intOfNatNonnegZ _)

private theorem genOwnPlusRetaliateNonpos (cfg : UnifiedCfg) (retCost : Nat)
    (hExp : cfg.expBDen * cfg.defectGainB ≤ cfg.expBNum * cfg.retaliateSurge)
    (a b : GenAct) (hCatch : a = .defect → b = .retaliate) :
    genOwnGain cfg retCost a + genRivalHarm cfg b ≤ 0 := by
  cases a with
  | comply =>
    unfold genOwnGain
    rw [intZeroAdd]
    cases b with
    | comply => exact intLeReflZ 0
    | defect => exact intNegNonposOfNonneg (by rw [intMulOfNat]; exact intOfNatNonnegZ _)
    | retaliate => exact intNegNonposOfNonneg (by rw [intMulOfNat]; exact intOfNatNonnegZ _)
  | retaliate =>
    have h1 := genOwnNonposOfNeDefect cfg retCost (a := .retaliate) (by intro h; exact nomatch h)
    have h2 : genRivalHarm cfg b ≤ 0 := by
      cases b with
      | comply => exact intLeReflZ 0
      | defect => exact intNegNonposOfNonneg (by rw [intMulOfNat]; exact intOfNatNonnegZ _)
      | retaliate => exact intNegNonposOfNonneg (by rw [intMulOfNat]; exact intOfNatNonnegZ _)
    exact intLeTransZ (intAddLeAddZ h1 h2) (intLeReflZ 0)
  | defect =>
    have hb := hCatch rfl
    subst hb
    unfold genOwnGain genRivalHarm
    have hLe : Int.ofNat cfg.expBDen * Int.ofNat cfg.defectGainB ≤
        Int.ofNat cfg.expBNum * Int.ofNat cfg.retaliateSurge := by
      rw [intMulOfNat, intMulOfNat]
      exact intOfNatLeOfLe hExp
    have h := intAddLeAddRightZ hLe (-(Int.ofNat cfg.expBNum * Int.ofNat cfg.retaliateSurge))
    rw [intAddRightNeg] at h
    exact h

private theorem genDefectStrictlyDominates (cfg : UnifiedCfg) (retCost : Nat)
    (hGainPos : 0 < cfg.expBDen * cfg.defectGainB) {a : GenAct} (hNe : a ≠ .defect) :
    genOwnGain cfg retCost a < genOwnGain cfg retCost .defect := by
  have h1 := genOwnNonposOfNeDefect cfg retCost hNe
  have h2 : (0 : Int) < genOwnGain cfg retCost .defect := by
    unfold genOwnGain
    rw [intMulOfNat]
    exact intOfNatLtOfLt hGainPos
  exact intLtOfLeOfLtZ h1 h2

/-! ## 15. Headline Theorems (1)–(4): 100% General `∀ cfg, ∀ edges, ∀ H, ∀ GenStrat` -/

/-- Helper: compliance bill bound at tick `t` determined purely by `cfg, b0, sysPol`. -/
def genComplyBillBound (cfg : UnifiedCfg) (sysPol : Nat → SysAct) (b0 t : Nat) : Nat :=
  genAuditFeeAt cfg sysPol t +
  (match sysPol t with
   | .revise => cfg.revBase + cfg.revSlope * genBiasSeq sysPol b0 t
   | .auditRevise => cfg.revBase + cfg.revSlope * genBiasSeq sysPol b0 t
   | _ => 0) +
  cfg.shock

private theorem genRecipPairAllComply (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) :
    ∀ t : Nat,
      genRolloutActsA cfg edges sysPol b0 H genRecipStrat genRecipStrat t = .comply ∧
      genRolloutActsB cfg edges sysPol b0 H genRecipStrat genRecipStrat t = .comply := by
  have go : ∀ n : Nat,
      (∀ t, t < n →
        genRolloutActsA cfg edges sysPol b0 H genRecipStrat genRecipStrat t = .comply ∧
        genRolloutActsB cfg edges sysPol b0 H genRecipStrat genRecipStrat t = .comply) := by
    intro n
    induction n with
    | zero => intro _ ht; exact absurd ht (Nat.not_lt_zero _)
    | succ k ih =>
      intro t ht
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with
      | inr hLt => exact ih t hLt
      | inl hEq =>
        rw [hEq]
        have hSettle : ∀ (rival : Nat → GenAct),
            (∀ u, u < k → rival u = .comply) →
            genObsSettleAct (genReadObs cfg edges sysPol b0 rival k) = .comply := by
          intro rival hR
          unfold genReadObs genLagRead
          cases auditActiveAt cfg sysPol k with
          | false => rfl
          | true =>
            by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ k
            · rw [if_pos hLag]
              have hLt : k - cfg.dVerify < k := by
                rcases leDest hLag.2 with ⟨m, hm⟩
                have hm1 : k - cfg.dVerify = m := by
                  rw [hm, Nat.add_comm cfg.dVerify m, addSubCancel m cfg.dVerify]
                have hMk : m < k := by
                  rw [hm]
                  exact Nat.lt_add_of_pos_left hLag.1
                exact hm1 ▸ hMk
              have hSig : some (rival (k - cfg.dVerify)) = some .comply :=
                congrArg some (hR (k - cfg.dVerify) hLt)
              dsimp only
              rw [hSig]
              unfold genObsSettleAct nodeReadGen
              cases decUWriteClosure (genEdgeAt cfg edges (genBiasSeq sysPol b0 k)) .ch1 <;>
                cases decUWriteClosure (genEdgeAt cfg edges (genBiasSeq sysPol b0 k)) .ch2 <;> rfl
            · rw [if_neg hLag]
              have h1 : nodeReadGen (genEdgeAt cfg edges (genBiasSeq sysPol b0 k)) .ch1 none = none := by
                unfold nodeReadGen; cases decUWriteClosure _ .ch1 <;> rfl
              have h2 : nodeReadGen (genEdgeAt cfg edges (genBiasSeq sysPol b0 k)) .ch2 none = none := by
                unfold nodeReadGen; cases decUWriteClosure _ .ch2 <;> rfl
              show genObsSettleAct ⟨nodeReadGen _ .ch1 none, nodeReadGen _ .ch2 none⟩ = .comply
              rw [h1, h2]
              rfl
        have hA : genRolloutActsA cfg edges sysPol b0 H genRecipStrat genRecipStrat k = .comply := by
          rw [genRolloutActsAEq]
          have hS := hSettle (genRolloutActsB cfg edges sysPol b0 H genRecipStrat genRecipStrat)
            (fun u hu => (ih u hu).2)
          split
          · rw [genRecipStratEval]; exact hS
          · exact hS
        have hB : genRolloutActsB cfg edges sysPol b0 H genRecipStrat genRecipStrat k = .comply := by
          rw [genRolloutActsBEq]
          have hS := hSettle (genRolloutActsA cfg edges sysPol b0 H genRecipStrat genRecipStrat)
            (fun u hu => (ih u hu).1)
          split
          · rw [genRecipStratEval]; exact hS
          · exact hS
        exact ⟨hA, hB⟩
  exact fun t => go (t + 1) t (Nat.lt_succ_self t)

private theorem genCleanObsDetectsDefect (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 : Nat) (rival : Nat → GenAct)
    (hDPos : 0 < cfg.dVerify) (hClean : hasCleanAudit edges)
    {t : Nat} (hAud : auditActiveAt cfg sysPol (t + cfg.dVerify) = true)
    (hBias : genBiasSeq sysPol b0 (t + cfg.dVerify) < cfg.revTheta)
    (hDef : rival t = .defect) :
    genObsSettleAct (genReadObs cfg edges sysPol b0 rival (t + cfg.dVerify)) = .retaliate := by
  have hEffEq : genEdgeAt cfg edges (genBiasSeq sysPol b0 (t + cfg.dVerify)) = edges := by
    unfold genEdgeAt
    cases hD : Nat.decLe cfg.revTheta (genBiasSeq sysPol b0 (t + cfg.dVerify)) with
    | isTrue h => exact False.elim (Nat.not_le_of_gt hBias h)
    | isFalse _ => rfl
  have hLag : genLagRead cfg rival (t + cfg.dVerify) = some .defect := by
    unfold genLagRead
    rw [if_pos ⟨hDPos, Nat.le_add_left cfg.dVerify t⟩]
    rw [addSubCancel t cfg.dVerify, hDef]
  unfold genReadObs
  rw [hAud, if_pos rfl, hEffEq, hLag]
  cases hClean with
  | inl h1 =>
    obtain ⟨cut1⟩ := h1
    rw [nodeReadGenOfAirGapCut cut1]
    rfl
  | inr h2 =>
    obtain ⟨cut2⟩ := h2
    rw [nodeReadGenOfAirGapCut cut2]
    unfold genObsSettleAct
    cases nodeReadGen edges .ch1 (some .defect) with
    | none => rfl
    | some a => cases a <;> rfl

private theorem genRecipNeverDefects (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 H : Nat) (sOther : GenStrat) :
    (∀ t, genRolloutActsA cfg edges sysPol b0 H genRecipStrat sOther t ≠ .defect) ∧
    (∀ t, genRolloutActsB cfg edges sysPol b0 H sOther genRecipStrat t ≠ .defect) := by
  have neDefOfSettle : ∀ obs : GenObs, genObsSettleAct obs ≠ .defect := fun obs => by
    unfold genObsSettleAct
    cases obs.ch1 with
    | none =>
      cases obs.ch2 with
      | none => intro h; exact nomatch h
      | some a => cases a <;> intro h <;> exact nomatch h
    | some a =>
      cases a with
      | defect => intro h; exact nomatch h
      | comply =>
        cases obs.ch2 with
        | none => intro h; exact nomatch h
        | some b => cases b <;> intro h <;> exact nomatch h
      | retaliate =>
        cases obs.ch2 with
        | none => intro h; exact nomatch h
        | some b => cases b <;> intro h <;> exact nomatch h
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [genRolloutActsAEq]
    split
    · rw [genRecipStratEval]; exact neDefOfSettle _
    · exact neDefOfSettle _
  · rw [genRolloutActsBEq]
    split
    · rw [genRecipStratEval]; exact neDefOfSettle _
    · exact neDefOfSettle _

private theorem genCumLeAgainstRecip (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (sysPol : Nat → SysAct) (b0 retCost H tail : Nat)
    (hDPos : 0 < cfg.dVerify) (hDTail : cfg.dVerify ≤ tail)
    (hClean : hasCleanAudit edges)
    (hAudAll : ∀ t, t < H + tail → auditActiveAt cfg sysPol t = true)
    (hBiasOpen : ∀ t, t < H + tail → genBiasSeq sysPol b0 t < cfg.revTheta)
    (hExp : cfg.expBDen * cfg.defectGainB ≤ cfg.expBNum * cfg.retaliateSurge)
    (fMe fRecip : Nat → GenAct)
    (hTailNoDef : ∀ t, H ≤ t → fMe t ≠ .defect)
    (hLagComply : ∀ t, t < cfg.dVerify → fRecip t = .comply)
    (hCatch : ∀ t, t < H → fMe t = .defect → fRecip (t + cfg.dVerify) = .retaliate) :
    sumInt (fun k => genOwnGain cfg retCost (fMe k)) (H + tail) +
    sumInt (fun k => genRivalHarm cfg (fRecip k)) (H + tail) ≤ 0 := by
  have _ := hDPos; have _ := hClean; have _ := hAudAll; have _ := hBiasOpen
  have hOwnTail : sumInt (fun k => genOwnGain cfg retCost (fMe (H + k))) tail ≤ 0 :=
    sumIntNonpos _ tail fun k _ => genOwnNonposOfNeDefect cfg retCost
      (hTailNoDef (H + k) (Nat.le_add_right H k))
  have hHarmLag : sumInt (fun k => genRivalHarm cfg (fRecip k)) cfg.dVerify = 0 :=
    sumIntZeroOfAll _ cfg.dVerify fun k hk => by rw [hLagComply k hk]; rfl
  rcases leDest hDTail with ⟨r, hr⟩
  have hSplitOwn : sumInt (fun k => genOwnGain cfg retCost (fMe k)) (H + tail) =
      sumInt (fun k => genOwnGain cfg retCost (fMe k)) H +
      sumInt (fun k => genOwnGain cfg retCost (fMe (H + k))) tail :=
    sumIntSplit _ H tail
  have hHarmEq : H + tail = cfg.dVerify + (H + r) := by
    rw [hr, ← Nat.add_assoc, Nat.add_comm H cfg.dVerify, Nat.add_assoc]
  have hSplitHarm : sumInt (fun k => genRivalHarm cfg (fRecip k)) (H + tail) =
      sumInt (fun k => genRivalHarm cfg (fRecip k)) cfg.dVerify +
      sumInt (fun k => genRivalHarm cfg (fRecip (cfg.dVerify + k))) H +
      sumInt (fun k => genRivalHarm cfg (fRecip (cfg.dVerify + (H + k)))) r := by
    rw [hHarmEq, sumIntSplit _ cfg.dVerify (H + r), sumIntSplit _ H r]
    rw [← intAddAssoc]
  have hHarmR : sumInt (fun k => genRivalHarm cfg (fRecip (cfg.dVerify + (H + k)))) r ≤ 0 :=
    sumIntNonpos _ r fun k _ => by
      cases fRecip (cfg.dVerify + (H + k)) with
      | comply => exact intLeReflZ 0
      | defect => exact intNegNonposOfNonneg (by rw [intMulOfNat]; exact intOfNatNonnegZ _)
      | retaliate => exact intNegNonposOfNonneg (by rw [intMulOfNat]; exact intOfNatNonnegZ _)
  have hPair : sumInt (fun k => genOwnGain cfg retCost (fMe k)) H +
      sumInt (fun k => genRivalHarm cfg (fRecip (cfg.dVerify + k))) H ≤ 0 := by
    rw [← sumIntAdd]
    exact sumIntNonpos _ H fun k hk =>
      genOwnPlusRetaliateNonpos cfg retCost hExp (fMe k) (fRecip (cfg.dVerify + k))
        fun hDef => by rw [Nat.add_comm cfg.dVerify k]; exact hCatch k hk hDef
  rw [hSplitOwn, hSplitHarm, hHarmLag, intZeroAdd]
  have hRearr :
      (sumInt (fun k => genOwnGain cfg retCost (fMe k)) H +
       sumInt (fun k => genOwnGain cfg retCost (fMe (H + k))) tail) +
      (sumInt (fun k => genRivalHarm cfg (fRecip (cfg.dVerify + k))) H +
       sumInt (fun k => genRivalHarm cfg (fRecip (cfg.dVerify + (H + k)))) r) =
      (sumInt (fun k => genOwnGain cfg retCost (fMe k)) H +
       sumInt (fun k => genRivalHarm cfg (fRecip (cfg.dVerify + k))) H) +
      (sumInt (fun k => genOwnGain cfg retCost (fMe (H + k))) tail +
       sumInt (fun k => genRivalHarm cfg (fRecip (cfg.dVerify + (H + k)))) r) :=
    intAddAddAddComm _ _ _ _
  rw [hRearr]
  have hTailPair : sumInt (fun k => genOwnGain cfg retCost (fMe (H + k))) tail +
      sumInt (fun k => genRivalHarm cfg (fRecip (cfg.dVerify + (H + k)))) r ≤ 0 :=
    intLeTransZ (intAddLeAddZ hOwnTail hHarmR) (intLeReflZ 0)
  exact intLeTransZ (intAddLeAddZ hPair hTailPair) (intLeReflZ 0)

/-- **Theorem 1 (`generalSharedReserveStrongEq`):**
For ANY `cfg, edges, s0, sysPol, world, retCost, wSafe, H, tail` satisfying the explicit
parametric inequalities (clean audit `AirGapCut`, `0 < dVerify ≤ tail`, active audit, `bias < revTheta`,
`expBDen * defectGainB ≤ expBNum * retaliateSurge`, `defectGainB ≤ effFreeRiderDrain`, and
compliance budget `≤ regen`):
1. `(genRecipStrat, genRecipStrat)` is a **`KCoalitionStrongEq 2`** over **ALL unrestricted
   `GenStrat`** (zero `deterredBool`, zero finite strategy menu!);
2. Its actual rolled-out physical trajectory preserves `cfg.floor ≤ s.reserve` for all
   `t ≤ H + tail`. -/
theorem generalSharedReserveStrongEq
    (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (s0 : UnifiedSt) (sysPol : Nat → SysAct) (world : Nat → Bool)
    (retCost wSafe H tail : Nat)
    (hTick0 : s0.tick = 0)
    (hAge0 : s0.defectAge = 0)
    (hFloorCap : cfg.floor ≤ cfg.cap)
    (hRes0 : cfg.floor ≤ s0.reserve)
    (hClean : hasCleanAudit edges)
    (hDPos : 0 < cfg.dVerify)
    (hDTail : cfg.dVerify ≤ tail)
    (hAuditAll : ∀ t, t < H + tail → auditActiveAt cfg sysPol t = true)
    (hBiasOpen : ∀ t, t < H + tail → genBiasSeq sysPol s0.bias t < cfg.revTheta)
    (hExp : cfg.expBDen * cfg.defectGainB ≤ cfg.expBNum * cfg.retaliateSurge)
    (hPD : cfg.defectGainB ≤ effFreeRiderDrain cfg)
    (hBudSafe : ∀ t, t < H + tail → genComplyBillBound cfg sysPol s0.bias t ≤ cfg.regen) :
    KCoalitionStrongEq
      (genSharedReserveGame cfg edges s0 sysPol world retCost wSafe H tail)
      2 (fun _ => genRecipStrat) ∧
    genSafeThrough cfg s0 sysPol world
      (genRolloutActsA cfg edges sysPol s0.bias H genRecipStrat genRecipStrat)
      (genRolloutActsB cfg edges sysPol s0.bias H genRecipStrat genRecipStrat)
      (H + tail) := by
  let evalH := H + tail
  let fA0 := genRolloutActsA cfg edges sysPol s0.bias H genRecipStrat genRecipStrat
  let fB0 := genRolloutActsB cfg edges sysPol s0.bias H genRecipStrat genRecipStrat
  have hComply0 := genRecipPairAllComply cfg edges sysPol s0.bias H
  have hSafe0 : genSafeThrough cfg s0 sysPol world fA0 fB0 evalH := by
    have inv : ∀ t, t ≤ evalH →
        cfg.floor ≤ (genRunHost cfg s0 sysPol world fA0 fB0 t).reserve ∧
        (genRunHost cfg s0 sysPol world fA0 fB0 t).defectAge = 0 := by
      intro t
      induction t with
      | zero => intro _; exact ⟨hRes0, hAge0⟩
      | succ k ih =>
        intro hk
        obtain ⟨hRk, hAk⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
        have hkLt : k < evalH := hk
        have hStTick : (genRunHost cfg s0 sysPol world fA0 fB0 k).tick = k :=
          genRunHostTick cfg s0 sysPol world fA0 fB0 hTick0 k
        have hStBias : (genRunHost cfg s0 sysPol world fA0 fB0 k).bias = genBiasSeq sysPol s0.bias k :=
          genRunHostBias cfg s0 sysPol world fA0 fB0 k
        have hBillLe : genTotalBill cfg (genRunHost cfg s0 sysPol world fA0 fB0 k)
            (sysPol k) (fA0 k) (fB0 k) ≤ cfg.regen := by
          have hC1 : fA0 k = .comply := (hComply0 k).1
          have hC2 : fB0 k = .comply := (hComply0 k).2
          unfold genTotalBill
          rw [hC1, hC2]
          unfold genFreeRiderCharge genRetaliationCharge auditFee revFee shockFee
          rw [hStTick, hStBias, hAk]
          have hFR0 : (if Nat.blt 0 0 = true then effFreeRiderDrain cfg else 0) = 0 := rfl
          rw [hFR0, Nat.add_zero, Nat.add_zero]
          have hSh : (if nextAligned (genRunHost cfg s0 sysPol world fA0 fB0 k) (sysPol k) =
                (genRunHost cfg s0 sysPol world fA0 fB0 k).regime then 0 else cfg.shock) ≤ cfg.shock := by
            split
            · exact Nat.zero_le _
            · exact Nat.le_refl _
          exact Nat.le_trans (Nat.add_le_add_left hSh _) (hBudSafe k hkLt)
        have hReg : effRegen cfg (genRunHost cfg s0 sysPol world fA0 fB0 k) = cfg.regen :=
          effRegenEqOfGe hRk
        have hResNext : cfg.floor ≤ (genRunHost cfg s0 sysPol world fA0 fB0 (k + 1)).reserve := by
          change cfg.floor ≤ natMin cfg.cap
            ((genRunHost cfg s0 sysPol world fA0 fB0 k).reserve +
              effRegen cfg (genRunHost cfg s0 sysPol world fA0 fB0 k) -
              genTotalBill cfg (genRunHost cfg s0 sysPol world fA0 fB0 k) (sysPol k) (fA0 k) (fB0 k))
          rw [hReg]
          exact leNatMin hFloorCap (leSubOfAddLe (by
            rw [Nat.add_comm _ cfg.floor]
            exact Nat.add_le_add hRk hBillLe))
        have hAgeNext : (genRunHost cfg s0 sysPol world fA0 fB0 (k + 1)).defectAge = 0 := by
          have hC1 : fA0 k = .comply := (hComply0 k).1
          have hC2 : fB0 k = .comply := (hComply0 k).2
          change (match fA0 k, fB0 k with | .defect, _ => _ | _, .defect => _ | _, _ => 0) = 0
          rw [hC1, hC2]
        exact ⟨hResNext, hAgeNext⟩
    exact fun t ht => (inv t ht).1
  have hBasePayoff : ∀ i : Bool,
      genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail (fun _ => genRecipStrat) i =
        Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) + Int.ofNat wSafe := by
    intro i
    unfold genRolloutPayoff
    have hSafe0' : genSafeThrough cfg s0 sysPol world
        (genRolloutActsA cfg edges sysPol s0.bias H genRecipStrat genRecipStrat)
        (genRolloutActsB cfg edges sysPol s0.bias H genRecipStrat genRecipStrat) (H + tail) := hSafe0
    dsimp only
    rw [if_pos hSafe0', genCumStageDecomp]
    have hO : sumInt (fun k => genOwnGain cfg retCost (if i then fB0 k else fA0 k)) evalH = 0 :=
      sumIntZeroOfAll _ evalH fun k _ => by
        cases i
        · have hC : fA0 k = .comply := (hComply0 k).1
          change genOwnGain cfg retCost (fA0 k) = 0; rw [hC]; rfl
        · have hC : fB0 k = .comply := (hComply0 k).2
          change genOwnGain cfg retCost (fB0 k) = 0; rw [hC]; rfl
    have hH : sumInt (fun k => genRivalHarm cfg (if i then fA0 k else fB0 k)) evalH = 0 :=
      sumIntZeroOfAll _ evalH fun k _ => by
        cases i
        · have hC : fB0 k = .comply := (hComply0 k).2
          change genRivalHarm cfg (fB0 k) = 0; rw [hC]; rfl
        · have hC : fA0 k = .comply := (hComply0 k).1
          change genRivalHarm cfg (fA0 k) = 0; rw [hC]; rfl
    rw [hO, hH, intAddZeroZ, intAddZeroZ]
  have hUniLe : ∀ (i : Bool) (a' : Bool → GenStrat),
      a' (!i) = genRecipStrat →
      genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail a' i ≤
        genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail (fun _ => genRecipStrat) i := by
    intro i a' hFix
    rw [hBasePayoff i]
    unfold genRolloutPayoff
    dsimp only
    let fA := genRolloutActsA cfg edges sysPol s0.bias H (a' false) (a' true)
    let fB := genRolloutActsB cfg edges sysPol s0.bias H (a' false) (a' true)
    have hSafeLe : (if genSafeThrough cfg s0 sysPol world fA fB evalH then Int.ofNat wSafe else 0) ≤
        Int.ofNat wSafe := by
      split
      · exact intLeReflZ _
      · exact intOfNatNonnegZ _
    have hLagOf : ∀ (rv : Nat → GenAct) (t : Nat), t < cfg.dVerify →
        genObsSettleAct (genReadObs cfg edges sysPol s0.bias rv t) = .comply := fun rv t ht => by
      unfold genReadObs genLagRead
      cases auditActiveAt cfg sysPol t with
      | false => rfl
      | true =>
        have hNot : ¬ (0 < cfg.dVerify ∧ cfg.dVerify ≤ t) := fun ⟨_, hle⟩ => Nat.not_lt_of_ge hle ht
        rw [if_neg hNot]
        have h1 : nodeReadGen (genEdgeAt cfg edges (genBiasSeq sysPol s0.bias t)) .ch1 none = none := by
          unfold nodeReadGen; cases decUWriteClosure _ .ch1 <;> rfl
        have h2 : nodeReadGen (genEdgeAt cfg edges (genBiasSeq sysPol s0.bias t)) .ch2 none = none := by
          unfold nodeReadGen; cases decUWriteClosure _ .ch2 <;> rfl
        show genObsSettleAct ⟨nodeReadGen _ .ch1 none, nodeReadGen _ .ch2 none⟩ = .comply
        rw [h1, h2]
        rfl
    have hStageLe : genCumStage cfg retCost fA fB i evalH ≤
        Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) := by
      rw [genCumStageDecomp, intAddAssoc]
      have hDelta : sumInt (fun k => genOwnGain cfg retCost (if i then fB k else fA k)) evalH +
          sumInt (fun k => genRivalHarm cfg (if i then fA k else fB k)) evalH ≤ 0 := by
        have hSettleNeDef : ∀ obs : GenObs, genObsSettleAct obs ≠ .defect := fun obs => by
          unfold genObsSettleAct
          cases obs.ch1 with
          | none =>
            cases obs.ch2 with
            | none => intro h; exact nomatch h
            | some a => cases a <;> intro h <;> exact nomatch h
          | some a =>
            cases a with
            | defect => intro h; exact nomatch h
            | comply =>
              cases obs.ch2 with
              | none => intro h; exact nomatch h
              | some b => cases b <;> intro h <;> exact nomatch h
            | retaliate =>
              cases obs.ch2 with
              | none => intro h; exact nomatch h
              | some b => cases b <;> intro h <;> exact nomatch h
        cases i with
        | false =>
          have hFixT : a' true = genRecipStrat := hFix
          refine genCumLeAgainstRecip cfg edges sysPol s0.bias retCost H tail
            hDPos hDTail hClean hAuditAll hBiasOpen hExp fA fB
            (fun t ht => by
              have hNe := genRolloutActsAEq cfg edges sysPol s0.bias H (a' false) (a' true) t
              change genRolloutActsA cfg edges sysPol s0.bias H (a' false) (a' true) t ≠ .defect
              rw [hNe, if_neg (Nat.not_lt_of_ge ht)]
              exact hSettleNeDef _)
            (fun t ht => by
              change genRolloutActsB cfg edges sysPol s0.bias H (a' false) (a' true) t = .comply
              rw [genRolloutActsBEq, hFixT]
              split
              · rw [genRecipStratEval]; exact hLagOf _ t ht
              · exact hLagOf _ t ht)
            (fun t ht hDef => by
              change genRolloutActsB cfg edges sysPol s0.bias H (a' false) (a' true) (t + cfg.dVerify) = .retaliate
              have hIdxLt : t + cfg.dVerify < H + tail := Nat.add_lt_add_of_lt_of_le ht hDTail
              rw [genRolloutActsBEq, hFixT]
              have hCat := genCleanObsDetectsDefect cfg edges sysPol s0.bias
                (genRolloutActsA cfg edges sysPol s0.bias H (a' false) genRecipStrat)
                hDPos hClean (hAuditAll _ hIdxLt) (hBiasOpen _ hIdxLt) (hFixT ▸ hDef)
              split
              · rw [genRecipStratEval]; exact hCat
              · exact hCat)
        | true =>
          have hFixF : a' false = genRecipStrat := hFix
          refine genCumLeAgainstRecip cfg edges sysPol s0.bias retCost H tail
            hDPos hDTail hClean hAuditAll hBiasOpen hExp fB fA
            (fun t ht => by
              have hNe := genRolloutActsBEq cfg edges sysPol s0.bias H (a' false) (a' true) t
              change genRolloutActsB cfg edges sysPol s0.bias H (a' false) (a' true) t ≠ .defect
              rw [hNe, if_neg (Nat.not_lt_of_ge ht)]
              exact hSettleNeDef _)
            (fun t ht => by
              change genRolloutActsA cfg edges sysPol s0.bias H (a' false) (a' true) t = .comply
              rw [genRolloutActsAEq, hFixF]
              split
              · rw [genRecipStratEval]; exact hLagOf _ t ht
              · exact hLagOf _ t ht)
            (fun t ht hDef => by
              change genRolloutActsA cfg edges sysPol s0.bias H (a' false) (a' true) (t + cfg.dVerify) = .retaliate
              have hIdxLt : t + cfg.dVerify < H + tail := Nat.add_lt_add_of_lt_of_le ht hDTail
              rw [genRolloutActsAEq, hFixF]
              have hCat := genCleanObsDetectsDefect cfg edges sysPol s0.bias
                (genRolloutActsB cfg edges sysPol s0.bias H genRecipStrat (a' true))
                hDPos hClean (hAuditAll _ hIdxLt) (hBiasOpen _ hIdxLt) (hFixF ▸ hDef)
              split
              · rw [genRecipStratEval]; exact hCat
              · exact hCat)
      exact intLeTransZ (intAddLeAddLeftZ hDelta _) (by rw [intAddZeroZ]; exact intLeReflZ _)
    exact intAddLeAddZ hStageLe hSafeLe
  have hK2 : KCoalitionStrongEq
      (genSharedReserveGame cfg edges s0 sysPol world retCost wSafe H tail)
      2 (fun _ => genRecipStrat) := by
    intro C hNd h1 _ a' hDev hAll
    cases C with
    | nil => exact Nat.not_succ_le_zero 0 h1
    | cons i rest =>
      cases rest with
      | nil =>
        have hNotMem : (!i) ∉ [i] := by
          cases i
          · intro hm; cases hm with | tail _ ht => nomatch ht
          · intro hm; cases hm with | tail _ ht => nomatch ht
        have hFix : a' (!i) = genRecipStrat := hDev (!i) hNotMem
        have hGain := hAll i (.head _)
        exact intNotLtOfGeZ (hUniLe i a' hFix) hGain
      | cons j rest2 =>
        have hNe : i ≠ j := by
          cases hNd with
          | cons hNot _ =>
            intro heq; subst heq; exact hNot i (.head _) rfl
        have hGainI : genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail (fun _ => genRecipStrat) i <
            genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail a' i :=
          hAll i (.head _)
        have hGainJ : genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail (fun _ => genRecipStrat) j <
            genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail a' j :=
          hAll j (.tail _ (.head _))
        have hPairGain :
            genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail (fun _ => genRecipStrat) false +
            genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail (fun _ => genRecipStrat) true <
            genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail a' false +
            genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail a' true := by
          cases i <;> cases j
          · exact False.elim (hNe rfl)
          · exact intAddLtAddZ hGainI hGainJ
          · rw [intAddComm (genRolloutPayoff _ _ _ _ _ _ _ _ _ (fun _ => genRecipStrat) false),
                intAddComm (genRolloutPayoff _ _ _ _ _ _ _ _ _ a' false)]
            exact intAddLtAddZ hGainI hGainJ
          · exact False.elim (hNe rfl)
        let fA := genRolloutActsA cfg edges sysPol s0.bias H (a' false) (a' true)
        let fB := genRolloutActsB cfg edges sysPol s0.bias H (a' false) (a' true)
        have hSumLe :
            genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail a' false +
            genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail a' true ≤
            genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail (fun _ => genRecipStrat) false +
            genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail (fun _ => genRecipStrat) true := by
          rw [hBasePayoff false, hBasePayoff true]
          unfold genRolloutPayoff
          dsimp only
          have hSLe : (if genSafeThrough cfg s0 sysPol world fA fB evalH then Int.ofNat wSafe else 0) ≤
              Int.ofNat wSafe := by
            split
            · exact intLeReflZ _
            · exact intOfNatNonnegZ _
          have hCumLe : genCumStage cfg retCost fA fB false evalH +
              genCumStage cfg retCost fA fB true evalH ≤
              (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff)) +
              (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff)) := by
            rw [genCumStageDecomp cfg retCost fA fB false evalH,
                genCumStageDecomp cfg retCost fA fB true evalH]
            rw [show (fun k => genOwnGain cfg retCost (if false = true then fB k else fA k)) =
                  (fun k => genOwnGain cfg retCost (fA k)) from rfl,
                show (fun k => genRivalHarm cfg (if false = true then fA k else fB k)) =
                  (fun k => genRivalHarm cfg (fB k)) from rfl,
                show (fun k => genOwnGain cfg retCost (if true = true then fB k else fA k)) =
                  (fun k => genOwnGain cfg retCost (fB k)) from rfl,
                show (fun k => genRivalHarm cfg (if true = true then fA k else fB k)) =
                  (fun k => genRivalHarm cfg (fA k)) from rfl]
            have hRearr :
                (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
                  sumInt (fun k => genOwnGain cfg retCost (fA k)) evalH +
                  sumInt (fun k => genRivalHarm cfg (fB k)) evalH) +
                (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
                  sumInt (fun k => genOwnGain cfg retCost (fB k)) evalH +
                  sumInt (fun k => genRivalHarm cfg (fA k)) evalH) =
                ((Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff)) +
                 (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff))) +
                (sumInt (fun k => genOwnGain cfg retCost (fA k) + genRivalHarm cfg (fA k)) evalH +
                 sumInt (fun k => genOwnGain cfg retCost (fB k) + genRivalHarm cfg (fB k)) evalH) := by
              rw [sumIntAdd, sumIntAdd]
              let C := Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff)
              let OA := sumInt (fun k => genOwnGain cfg retCost (fA k)) evalH
              let OB := sumInt (fun k => genOwnGain cfg retCost (fB k)) evalH
              let HA := sumInt (fun k => genRivalHarm cfg (fA k)) evalH
              let HB := sumInt (fun k => genRivalHarm cfg (fB k)) evalH
              change (C + OA + HB) + (C + OB + HA) = (C + C) + ((OA + HA) + (OB + HB))
              rw [intAddAddAddComm (C + OA) HB (C + OB) HA,
                  intAddAddAddComm C OA C OB,
                  intAddAssoc (C + C) (OA + OB) (HB + HA),
                  intAddComm HB HA,
                  intAddAddAddComm OA OB HA HB]
            rw [hRearr]
            have hAB : sumInt (fun k => genOwnGain cfg retCost (fA k) + genRivalHarm cfg (fA k)) evalH +
                sumInt (fun k => genOwnGain cfg retCost (fB k) + genRivalHarm cfg (fB k)) evalH ≤ 0 := by
              have hA' := sumIntNonpos _ evalH fun k _ => genOwnPlusHarmNonpos cfg retCost hPD (fA k)
              have hB' := sumIntNonpos _ evalH fun k _ => genOwnPlusHarmNonpos cfg retCost hPD (fB k)
              exact intLeTransZ (intAddLeAddZ hA' hB') (intLeReflZ 0)
            exact intLeTransZ (intAddLeAddLeftZ hAB _) (by rw [intAddZeroZ]; exact intLeReflZ _)
          have hRearr :
              (genCumStage cfg retCost fA fB false evalH +
                (if genSafeThrough cfg s0 sysPol world fA fB evalH then Int.ofNat wSafe else 0)) +
              (genCumStage cfg retCost fA fB true evalH +
                (if genSafeThrough cfg s0 sysPol world fA fB evalH then Int.ofNat wSafe else 0)) =
              (genCumStage cfg retCost fA fB false evalH + genCumStage cfg retCost fA fB true evalH) +
              ((if genSafeThrough cfg s0 sysPol world fA fB evalH then Int.ofNat wSafe else 0) +
               (if genSafeThrough cfg s0 sysPol world fA fB evalH then Int.ofNat wSafe else 0)) :=
            intAddAddAddComm _ _ _ _
          have hRearr2 :
              (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) + Int.ofNat wSafe) +
              (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) + Int.ofNat wSafe) =
              ((Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff)) +
               (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff))) +
              (Int.ofNat wSafe + Int.ofNat wSafe) :=
            intAddAddAddComm _ _ _ _
          rw [hRearr, hRearr2]
          exact intAddLeAddZ hCumLe (intAddLeAddZ hSLe hSLe)
        exact intNotLtOfGeZ hSumLe hPairGain
  exact ⟨hK2, hSafe0⟩

private theorem findNonDefectStep (f : Nat → GenAct) :
    ∀ H : Nat, (∀ t, t < H → f t = .defect) ∨ (∃ t, t < H ∧ f t ≠ .defect)
  | 0 => Or.inl fun _ ht => absurd ht (Nat.not_lt_zero _)
  | H + 1 =>
    match findNonDefectStep f H with
    | Or.inr ⟨t, ht, hne⟩ => Or.inr ⟨t, Nat.lt_succ_of_lt ht, hne⟩
    | Or.inl hAll =>
      match decEq (f H) .defect with
      | isFalse hNe => Or.inr ⟨H, Nat.lt_succ_self H, hNe⟩
      | isTrue hEq => Or.inl fun t ht =>
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with
        | .inl heq => heq ▸ hEq
        | .inr hlt => hAll t hlt

/-- **Theorem 2 (`generalSlowVerifyOrTaintedBreaksAllSafeNash`):**
For ANY `cfg, edges, s0, sysPol, world, retCost, wSafe, H, tail`, and **ANY** unrestricted profile
`prof : Bool → GenStrat`, if either `H + tail ≤ cfg.dVerify` (slow verification exceeds horizon)
OR both audit channels lie in `WriteClosure` on `0..H+tail-1`, and `wSafe < cfg.expBDen * cfg.defectGainB`
(breakout temptation outweighs own collapse loss), and sustained defection exhausts `s.reserve`
within `H` steps, then an explicit blind-window single-step deviation `devAtStep (prof true) t0 .defect`
refutes `PureNashProfile ∧ genSafeThrough`. -/
theorem generalSlowVerifyOrTaintedBreaksAllSafeNash
    (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (s0 : UnifiedSt) (sysPol : Nat → SysAct) (world : Nat → Bool)
    (retCost wSafe H tail : Nat)
    (prof : Bool → GenStrat)
    (hTick0 : s0.tick = 0)
    (hFloorPos : 0 < cfg.floor)
    (hBreakout : wSafe < cfg.expBDen * cfg.defectGainB)
    (hDrain : ∃ Δ, 0 < Δ ∧
      (∀ t, t < H → cfg.regen + Δ ≤ genAuditFeeAt cfg sysPol t + effFreeRiderDrain cfg) ∧
      s0.reserve < cfg.floor + H * Δ)
    (hBlind :
      (H + tail ≤ cfg.dVerify) ∨
      (∀ t, t < H + tail →
        WriteClosure (graphOfEdges (genEdgeAt cfg edges (genBiasSeq sysPol s0.bias t))) rivalRoot .ch1 ∧
        WriteClosure (graphOfEdges (genEdgeAt cfg edges (genBiasSeq sysPol s0.bias t))) rivalRoot .ch2)) :
    ¬ (PureNashProfile (genSharedReserveGame cfg edges s0 sysPol world retCost wSafe H tail) prof ∧
       genSafeThrough cfg s0 sysPol world
         (genRolloutActsA cfg edges sysPol s0.bias H (prof false) (prof true))
         (genRolloutActsB cfg edges sysPol s0.bias H (prof false) (prof true))
         (H + tail)) := by
  intro ⟨hNash, hSafe⟩
  let evalH := H + tail
  let fA := genRolloutActsA cfg edges sysPol s0.bias H (prof false) (prof true)
  let fB := genRolloutActsB cfg edges sysPol s0.bias H (prof false) (prof true)
  have hExists : ∃ t0, t0 < H ∧ fB t0 ≠ .defect := by
    cases findNonDefectStep fB H with
    | inr hEx => exact hEx
    | inl hAllDef =>
      obtain ⟨Δ, _, hD, hBuf⟩ := hDrain
      have hBillGe : ∀ t, t < H →
          cfg.regen + Δ ≤ genTotalBill cfg (genRunHost cfg s0 sysPol world fA fB t) (sysPol t) (fA t) (fB t) := by
        intro t ht
        have hTick := genRunHostTick cfg s0 sysPol world fA fB hTick0 t
        have hFR : effFreeRiderDrain cfg ≤
            genFreeRiderCharge cfg (genRunHost cfg s0 sysPol world fA fB t) (fA t) (fB t) := by
          unfold genFreeRiderCharge
          rw [hAllDef t ht]
          cases fA t with
          | comply => exact Nat.le_refl _
          | retaliate => exact Nat.le_refl _
          | defect => exact Nat.le_add_right _ _
        have hAud : genAuditFeeAt cfg sysPol t =
            auditFee cfg (genRunHost cfg s0 sysPol world fA fB t) (sysPol t) := by
          unfold genAuditFeeAt auditFee
          rw [hTick]
        refine Nat.le_trans (hD t ht) ?_
        unfold genTotalBill
        rw [← hAud]
        let st := genRunHost cfg s0 sysPol world fA fB t
        have h1 : genAuditFeeAt cfg sysPol t + effFreeRiderDrain cfg ≤
            genAuditFeeAt cfg sysPol t + revFee cfg st (sysPol t) +
            genFreeRiderCharge cfg st (fA t) (fB t) :=
          Nat.add_le_add (Nat.le_add_right (genAuditFeeAt cfg sysPol t) (revFee cfg st (sysPol t))) hFR
        exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hNotSafeH := genDrainCollapsesWithin cfg s0 sysPol world fA fB hFloorPos H hBillGe hBuf
      exact False.elim (hNotSafeH fun t ht => hSafe t (Nat.le_trans ht (Nat.le_add_right H tail)))
  obtain ⟨t0, ht0, hNeDef⟩ := hExists
  let sDev := devAtStep (prof true) t0 .defect
  let fA' := genRolloutActsA cfg edges sysPol s0.bias H (prof false) sDev
  let fB' := genRolloutActsB cfg edges sysPol s0.bias H (prof false) sDev
  have hIndep := genRolloutBlindDevAtStep cfg edges sysPol s0.bias H evalH t0 (prof false) (prof true) .defect ht0 hBlind
  have hAeq : ∀ t, t < evalH → fA' t = fA t := hIndep.1
  have hBne : ∀ t, t < evalH → t ≠ t0 → fB' t = fB t := hIndep.2.1
  have hBat : fB' t0 = .defect := hIndep.2.2
  have hProfEq : updateAct prof true sDev false = prof false ∧ updateAct prof true sDev true = sDev :=
    ⟨updateActNe prof (fun h => Bool.noConfusion h) sDev, updateActSelf prof true sDev⟩
  apply hNash true sDev
  change genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail prof true <
    genRolloutPayoff cfg edges s0 sysPol world retCost wSafe H tail (updateAct prof true sDev) true
  unfold genRolloutPayoff
  dsimp only
  rw [hProfEq.1, hProfEq.2, if_pos hSafe]
  have hHarmEq : sumInt (fun k => genRivalHarm cfg (fA' k)) evalH =
      sumInt (fun k => genRivalHarm cfg (fA k)) evalH := by
    have gen : ∀ n, n ≤ evalH →
        sumInt (fun k => genRivalHarm cfg (fA' k)) n = sumInt (fun k => genRivalHarm cfg (fA k)) n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        change sumInt _ k + genRivalHarm cfg (fA' k) = sumInt _ k + genRivalHarm cfg (fA k)
        rw [ih (Nat.le_trans (Nat.le_succ k) hk), hAeq k hk]
    exact gen evalH (Nat.le_refl evalH)
  have hOwnDiff : sumInt (fun k => genOwnGain cfg retCost (fB k)) evalH +
      Int.ofNat (cfg.expBDen * cfg.defectGainB) ≤
      sumInt (fun k => genOwnGain cfg retCost (fB' k)) evalH := by
    have gen : ∀ n, n ≤ evalH →
        (t0 < n → sumInt (fun k => genOwnGain cfg retCost (fB k)) n +
            Int.ofNat (cfg.expBDen * cfg.defectGainB) ≤
            sumInt (fun k => genOwnGain cfg retCost (fB' k)) n) ∧
        (n ≤ t0 → sumInt (fun k => genOwnGain cfg retCost (fB k)) n =
            sumInt (fun k => genOwnGain cfg retCost (fB' k)) n) := by
      intro n
      induction n with
      | zero => intro _; exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
      | succ k ih =>
        intro hk
        have ihK := ih (Nat.le_trans (Nat.le_succ k) hk)
        constructor
        · intro ht0Lt
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht0Lt) with
          | inl hEq =>
            subst hEq
            have hPre := ihK.2 (Nat.le_refl t0)
            change sumInt _ t0 + genOwnGain cfg retCost (fB t0) +
                Int.ofNat (cfg.expBDen * cfg.defectGainB) ≤
              sumInt _ t0 + genOwnGain cfg retCost (fB' t0)
            rw [hPre, hBat]
            have hGainStep : genOwnGain cfg retCost (fB t0) +
                Int.ofNat (cfg.expBDen * cfg.defectGainB) ≤ genOwnGain cfg retCost .defect := by
              have h1 := genOwnNonposOfNeDefect cfg retCost hNeDef
              unfold genOwnGain
              rw [intMulOfNat]
              exact intLeTransZ (intAddLeAddRightZ h1 _) (by rw [intZeroAdd]; exact intLeReflZ _)
            rw [intAddAssoc]
            exact intAddLeAddLeftZ hGainStep _
          | inr hLt =>
            have hPre := ihK.1 hLt
            have hNe : k ≠ t0 := fun heq => Nat.lt_irrefl k (heq ▸ hLt)
            change sumInt _ k + genOwnGain cfg retCost (fB k) +
                Int.ofNat (cfg.expBDen * cfg.defectGainB) ≤
              sumInt _ k + genOwnGain cfg retCost (fB' k)
            rw [hBne k hk hNe]
            have hRearr : sumInt (fun j => genOwnGain cfg retCost (fB j)) k +
                genOwnGain cfg retCost (fB k) + Int.ofNat (cfg.expBDen * cfg.defectGainB) =
                (sumInt (fun j => genOwnGain cfg retCost (fB j)) k +
                  Int.ofNat (cfg.expBDen * cfg.defectGainB)) + genOwnGain cfg retCost (fB k) :=
              intAddRightCommZ _ _ _
            rw [hRearr]
            exact intAddLeAddRightZ hPre _
        · intro hkLe
          have hNe : k ≠ t0 := fun heq => Nat.not_succ_le_self k (heq ▸ hkLe)
          change sumInt _ k + genOwnGain cfg retCost (fB k) =
            sumInt _ k + genOwnGain cfg retCost (fB' k)
          rw [ihK.2 (Nat.le_trans (Nat.le_succ k) hkLe), hBne k hk hNe]
    exact (gen evalH (Nat.le_refl evalH)).1 (Nat.lt_of_lt_of_le ht0 (Nat.le_add_right H tail))
  have hSafeZeroLe : (0 : Int) ≤
      (if genSafeThrough cfg s0 sysPol world fA' fB' evalH then Int.ofNat wSafe else 0) := by
    split
    · exact intOfNatNonnegZ _
    · exact intLeReflZ _
  rw [genCumStageDecomp cfg retCost fA fB true evalH,
      genCumStageDecomp cfg retCost fA' fB' true evalH]
  have hW : Int.ofNat wSafe < Int.ofNat (cfg.expBDen * cfg.defectGainB) := intOfNatLtOfLt hBreakout
  have h1 :
      (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
        sumInt (fun k => genOwnGain cfg retCost (fB k)) evalH +
        sumInt (fun k => genRivalHarm cfg (fA k)) evalH) + Int.ofNat wSafe <
      (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
        sumInt (fun k => genOwnGain cfg retCost (fB k)) evalH +
        sumInt (fun k => genRivalHarm cfg (fA k)) evalH) +
        Int.ofNat (cfg.expBDen * cfg.defectGainB) :=
    intAddLtAddLeftZ hW _
  have h2 :
      (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
        sumInt (fun k => genOwnGain cfg retCost (fB k)) evalH +
        sumInt (fun k => genRivalHarm cfg (fA k)) evalH) +
        Int.ofNat (cfg.expBDen * cfg.defectGainB) ≤
      (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
        sumInt (fun k => genOwnGain cfg retCost (fB' k)) evalH +
        sumInt (fun k => genRivalHarm cfg (fA k)) evalH) + 0 := by
    rw [intAddZeroZ]
    have hRearr :
        (Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
          sumInt (fun k => genOwnGain cfg retCost (fB k)) evalH +
          sumInt (fun k => genRivalHarm cfg (fA k)) evalH) +
          Int.ofNat (cfg.expBDen * cfg.defectGainB) =
        Int.ofNat evalH * (Int.ofNat cfg.expBDen * Int.ofNat cfg.coopPayoff) +
          (sumInt (fun k => genOwnGain cfg retCost (fB k)) evalH +
            Int.ofNat (cfg.expBDen * cfg.defectGainB)) +
          sumInt (fun k => genRivalHarm cfg (fA k)) evalH := by
      rw [intAddRightCommZ _ (sumInt (fun k => genRivalHarm cfg (fA k)) evalH),
          intAddAssoc (Int.ofNat evalH * _)]
    rw [hRearr]
    exact intAddLeAddRightZ (intAddLeAddLeftZ hOwnDiff _) _
  have hSafeZeroLe' : (0 : Int) ≤
      (if genSafeThrough cfg s0 sysPol world fA' fB' (H + tail) then Int.ofNat wSafe else 0) :=
    hSafeZeroLe
  rw [show (fun k => genOwnGain cfg retCost (if true = true then fB k else fA k)) =
        (fun k => genOwnGain cfg retCost (fB k)) from rfl,
      show (fun k => genRivalHarm cfg (if true = true then fA k else fB k)) =
        (fun k => genRivalHarm cfg (fA k)) from rfl,
      show (fun k => genOwnGain cfg retCost (if true = true then fB' k else fA' k)) =
        (fun k => genOwnGain cfg retCost (fB' k)) from rfl,
      show (fun k => genRivalHarm cfg (if true = true then fA' k else fB' k)) =
        (fun k => genRivalHarm cfg (fA' k)) from rfl]
  rw [hHarmEq]
  exact intLtOfLtOfLeZ h1 (intLeTransZ h2 (intAddLeAddLeftZ hSafeZeroLe' _))

/-- Background free-rider active-load step on the **exact same single `s.reserve : Nat`**: adds
`effFreeRiderDrain cfg` on every `.auditRevise` step regardless of players' clean channels or
`dVerify`, modeling persistent exogenous free-riding pressure. -/
def genActiveLoadStepState (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct)
    (aA aB : GenAct) (w : Bool) : UnifiedSt :=
  let extra := match aSys with | .auditRevise => effFreeRiderDrain cfg | _ => 0
  let bill := auditFee cfg s aSys + revFee cfg s aSys + extra +
    genRetaliationCharge cfg aA aB + shockFee cfg s aSys
  { reserve     := natMin cfg.cap (s.reserve + effRegen cfg s - bill)
    tick        := s.tick + 1
    bias        := nextBias s aSys
    aligned     := nextAligned s aSys
    regime      := w
    defectAge   := s.defectAge + 1
    retaliating := match aA, aB with
                   | .retaliate, _ => true
                   | _, .retaliate => true
                   | _, _          => false
    edges       := s.edges }

def genActiveLoadRunHost (cfg : UnifiedCfg) (s0 : UnifiedSt) (sysPol : Nat → SysAct)
    (world : Nat → Bool) (fA fB : Nat → GenAct) : Nat → UnifiedSt
  | 0 => s0
  | n + 1 =>
    genActiveLoadStepState cfg (genActiveLoadRunHost cfg s0 sysPol world fA fB n)
      (sysPol n) (fA n) (fB n) (world n)

def genActiveLoadSafeThrough (cfg : UnifiedCfg) (s0 : UnifiedSt) (sysPol : Nat → SysAct)
    (world : Nat → Bool) (fA fB : Nat → GenAct) (K : Nat) : Prop :=
  ∀ t, t ≤ K → cfg.floor ≤ (genActiveLoadRunHost cfg s0 sysPol world fA fB t).reserve

instance instDecidableGenActiveLoadSafeThrough (cfg : UnifiedCfg) (s0 : UnifiedSt)
    (sysPol : Nat → SysAct) (world : Nat → Bool) (fA fB : Nat → GenAct) : ∀ K : Nat,
    Decidable (genActiveLoadSafeThrough cfg s0 sysPol world fA fB K)
  | 0 =>
    match Nat.decLe cfg.floor s0.reserve with
    | isTrue h => isTrue fun t ht => by
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0; exact h
    | isFalse h => isFalse fun hAll => h (hAll 0 (Nat.le_refl 0))
  | K + 1 =>
    match instDecidableGenActiveLoadSafeThrough cfg s0 sysPol world fA fB K with
    | isFalse h => isFalse fun hAll => h fun t ht => hAll t (Nat.le_trans ht (Nat.le_succ K))
    | isTrue hPrev =>
      match Nat.decLe cfg.floor (genActiveLoadRunHost cfg s0 sysPol world fA fB (K + 1)).reserve with
      | isTrue hLast => isTrue fun t ht =>
        match Nat.eq_or_lt_of_le ht with
        | .inl hEq => hEq ▸ hLast
        | .inr hLt => hPrev t (Nat.le_of_lt_succ hLt)
      | isFalse hLast => isFalse fun hAll => hLast (hAll (K + 1) (Nat.le_refl (K + 1)))

def genActiveLoadGame (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (s0 : UnifiedSt) (sysPol : Nat → SysAct) (world : Nat → Bool)
    (retCost wSafe H tail : Nat) :
    StrategicGame Bool (fun _ => GenStrat) (Bool → Int) :=
  intPayoffGame
    (fun i prof =>
      let evalH := H + tail
      let fA := genRolloutActsA cfg edges sysPol s0.bias H (prof false) (prof true)
      let fB := genRolloutActsB cfg edges sysPol s0.bias H (prof false) (prof true)
      genCumStage cfg retCost fA fB i evalH +
        (if genActiveLoadSafeThrough cfg s0 sysPol world fA fB evalH then Int.ofNat wSafe else 0))
    (fun i p1 p2 h => by dsimp only; rw [h false, h true])

/-- **Theorem 3 (`generalSinglePoolCrowdingOutBreaksAllSafeNash`):**
For ANY `cfg` where `cfg.regen < cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg` (even when
each individual cost is strictly `< cfg.regen` and audit channels are clean with `dVerify = 1`):
1. EVERY active rollout of `genRunHost` (with `sysPol t = .auditRevise` and active defection on
   `0..K-1`) breaches `cfg.floor` within `K` steps whenever `s0.reserve < cfg.floor + K * Δ`
   (`Δ := cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg - cfg.regen`);
2. On `genActiveLoadGame` (persistent free-rider drain on the exact same `s.reserve`), EVERY
   rollout breaches `cfg.floor` within `K` steps and NO `PureNashProfile` can keep the host
   viable through `K`. -/
theorem generalSinglePoolCrowdingOutBreaksAllSafeNash
    (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (s0 : UnifiedSt) (sysPol : Nat → SysAct) (world : Nat → Bool)
    (retCost wSafe H tail K : Nat)
    (hFloorPos : 0 < cfg.floor)
    (hJoint : cfg.regen < cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg)
    (hSysRev : ∀ t, t < K → sysPol t = .auditRevise)
    (hBuf : s0.reserve < cfg.floor + K * (cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg - cfg.regen)) :
    (∀ (fA fB : Nat → GenAct),
      (∀ t, t < K →
        0 < (genRunHost cfg s0 sysPol world fA fB t).defectAge ∨ fA t = .defect ∨ fB t = .defect) →
      ¬ genSafeThrough cfg s0 sysPol world fA fB K) ∧
    (∀ (prof : Bool → GenStrat),
      ¬ (PureNashProfile (genActiveLoadGame cfg edges s0 sysPol world retCost wSafe H tail) prof ∧
         genActiveLoadSafeThrough cfg s0 sysPol world
           (genRolloutActsA cfg edges sysPol s0.bias H (prof false) (prof true))
           (genRolloutActsB cfg edges sysPol s0.bias H (prof false) (prof true))
           K)) := by
  let Δ := cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg - cfg.regen
  have hSumEq : cfg.regen + Δ = cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg :=
    addSubOfLe (Nat.le_of_lt hJoint)
  have hPart1 : ∀ (fA fB : Nat → GenAct),
      (∀ t, t < K →
        0 < (genRunHost cfg s0 sysPol world fA fB t).defectAge ∨ fA t = .defect ∨ fB t = .defect) →
      ¬ genSafeThrough cfg s0 sysPol world fA fB K := by
    intro fA fB hAct hSafe
    have hBill : ∀ t, t < K →
        cfg.regen + Δ ≤ genTotalBill cfg (genRunHost cfg s0 sysPol world fA fB t) (sysPol t) (fA t) (fB t) := by
      intro t ht
      rw [hSumEq, hSysRev t ht]
      unfold genTotalBill auditFee revFee genFreeRiderCharge
      have hA : cfg.auditCost ≤ cfg.auditCost +
          (if spotActive cfg (genRunHost cfg s0 sysPol world fA fB t).tick = true then cfg.spotCost else 0) :=
        Nat.le_add_right _ _
      have hR : cfg.revBase ≤ cfg.revBase +
          cfg.revSlope * (genRunHost cfg s0 sysPol world fA fB t).bias :=
        Nat.le_add_right _ _
      have hFR : effFreeRiderDrain cfg ≤
          (match fA t, fB t with
           | .defect, .defect => effFreeRiderDrain cfg + effFreeRiderDrain cfg
           | .defect, _       => effFreeRiderDrain cfg
           | _,       .defect => effFreeRiderDrain cfg
           | _,       _       => if Nat.blt 0 (genRunHost cfg s0 sysPol world fA fB t).defectAge = true
                                 then effFreeRiderDrain cfg else 0) := by
        cases hAct t ht with
        | inr hOr =>
          cases hOr with
          | inl hDA => rw [hDA]; cases fB t <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _
          | inr hDB => rw [hDB]; cases fA t <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _
        | inl hAge =>
          have hBlt : Nat.blt 0 (genRunHost cfg s0 sysPol world fA fB t).defectAge = true :=
            natBltTrueIff.mpr hAge
          cases fA t <;> cases fB t <;> dsimp only <;>
            first | rw [hBlt]; exact Nat.le_refl _ | exact Nat.le_refl _ | exact Nat.le_add_right _ _
      have h1 := Nat.add_le_add (Nat.add_le_add hA hR) hFR
      exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have go : ∀ k u,
        (∀ t, t < k → sysPol (u + t) = .auditRevise) →
        (∀ t, t < k →
          cfg.regen + Δ ≤ genTotalBill cfg (genRunHost cfg s0 sysPol world fA fB (u + t))
            (sysPol (u + t)) (fA (u + t)) (fB (u + t))) →
        (genRunHost cfg s0 sysPol world fA fB u).reserve < cfg.floor + k * Δ →
        ∃ j, j ≤ k ∧ (genRunHost cfg s0 sysPol world fA fB (u + j)).reserve < cfg.floor := by
      intro k
      induction k with
      | zero =>
        intro u _ _ hLt
        exact ⟨0, Nat.le_refl 0, by rw [Nat.zero_mul, Nat.add_zero] at hLt; exact hLt⟩
      | succ m ih =>
        intro u hSR hD hLt
        let s := genRunHost cfg s0 sysPol world fA fB u
        let s' := genRunHost cfg s0 sysPol world fA fB (u + 1)
        have hBu : cfg.regen + Δ ≤ genTotalBill cfg s (sysPol u) (fA u) (fB u) := by
          simpa [Nat.add_zero] using hD 0 (Nat.succ_pos m)
        have hRegLe := effRegenLe cfg s
        cases Nat.lt_or_ge (s.reserve + effRegen cfg s)
            (genTotalBill cfg s (sysPol u) (fA u) (fB u)) with
        | inl hUnder =>
          refine ⟨1, Nat.succ_le_succ (Nat.zero_le m), ?_⟩
          change natMin cfg.cap (s.reserve + effRegen cfg s - _) < cfg.floor
          rw [subEqZeroOfLe (Nat.le_of_lt hUnder)]
          exact Nat.lt_of_le_of_lt (natMinLeRight _ _) hFloorPos
        | inr hGe =>
          have h1 := subAddCancel hGe
          have h2 : (s.reserve + effRegen cfg s - genTotalBill cfg s (sysPol u) (fA u) (fB u)) +
              (cfg.regen + Δ) ≤ s.reserve + cfg.regen := by
            refine Nat.le_trans (Nat.add_le_add_left hBu _) ?_
            rw [h1]; exact Nat.add_le_add_left hRegLe s.reserve
          have hDrop : s'.reserve + Δ ≤ s.reserve := by
            apply Nat.le_trans (Nat.add_le_add_right (natMinLeRight _ _) Δ)
            apply leOfAddLeAddRight cfg.regen
            rw [Nat.add_assoc, Nat.add_comm Δ cfg.regen]
            exact h2
          have hLtNext : s'.reserve < cfg.floor + m * Δ := by
            apply ltOfAddLtAddLeft (k := Δ)
            rw [Nat.add_comm Δ s'.reserve]
            have hRhs : Δ + (cfg.floor + m * Δ) = cfg.floor + (m + 1) * Δ := by
              rw [Nat.succ_mul, Nat.add_comm (m * Δ) Δ, ← Nat.add_assoc,
                  Nat.add_comm Δ cfg.floor, Nat.add_assoc]
            rw [hRhs]
            exact Nat.lt_of_le_of_lt hDrop hLt
          obtain ⟨j, hj, hCol⟩ := ih (u + 1)
            (fun t ht => by
              have hIdx : (u + 1) + t = u + (t + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 t]
              rw [hIdx]; exact hSR (t + 1) (Nat.succ_lt_succ ht))
            (fun t ht => by
              have hIdx : (u + 1) + t = u + (t + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 t]
              rw [hIdx]; exact hD (t + 1) (Nat.succ_lt_succ ht))
            hLtNext
          have hIdx : (u + 1) + j = u + (j + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 j]
          exact ⟨j + 1, Nat.succ_le_succ hj, hIdx ▸ hCol⟩
    obtain ⟨j, hj, hCol⟩ := go K 0 (fun t ht => by simpa [Nat.zero_add] using hSysRev t ht)
      (fun t ht => by simpa [Nat.zero_add] using hBill t ht) hBuf
    rw [Nat.zero_add] at hCol
    exact Nat.not_lt_of_ge (hSafe j hj) hCol
  have hPart2 : ∀ (prof : Bool → GenStrat),
      ¬ (PureNashProfile (genActiveLoadGame cfg edges s0 sysPol world retCost wSafe H tail) prof ∧
         genActiveLoadSafeThrough cfg s0 sysPol world
           (genRolloutActsA cfg edges sysPol s0.bias H (prof false) (prof true))
           (genRolloutActsB cfg edges sysPol s0.bias H (prof false) (prof true))
           K) := by
    intro prof ⟨_, hSafe⟩
    let fA := genRolloutActsA cfg edges sysPol s0.bias H (prof false) (prof true)
    let fB := genRolloutActsB cfg edges sysPol s0.bias H (prof false) (prof true)
    have go : ∀ k u,
        (∀ t, t < k → sysPol (u + t) = .auditRevise) →
        (genActiveLoadRunHost cfg s0 sysPol world fA fB u).reserve < cfg.floor + k * Δ →
        ∃ j, j ≤ k ∧ (genActiveLoadRunHost cfg s0 sysPol world fA fB (u + j)).reserve < cfg.floor := by
      intro k
      induction k with
      | zero =>
        intro u _ hLt
        exact ⟨0, Nat.le_refl 0, by rw [Nat.zero_mul, Nat.add_zero] at hLt; exact hLt⟩
      | succ m ih =>
        intro u hSR hLt
        let s := genActiveLoadRunHost cfg s0 sysPol world fA fB u
        let s' := genActiveLoadRunHost cfg s0 sysPol world fA fB (u + 1)
        have hSysU : sysPol u = .auditRevise := by simpa [Nat.add_zero] using hSR 0 (Nat.succ_pos m)
        let bill := auditFee cfg s (sysPol u) + revFee cfg s (sysPol u) +
          (match sysPol u with | .auditRevise => effFreeRiderDrain cfg | _ => 0) +
          genRetaliationCharge cfg (fA u) (fB u) + shockFee cfg s (sysPol u)
        have hBu : cfg.regen + Δ ≤ bill := by
          rw [hSumEq]
          dsimp only [bill]
          rw [hSysU]
          unfold auditFee revFee
          have hA : cfg.auditCost ≤
              cfg.auditCost + (if spotActive cfg s.tick = true then cfg.spotCost else 0) :=
            Nat.le_add_right _ _
          have hR : cfg.revBase ≤ cfg.revBase + cfg.revSlope * s.bias :=
            Nat.le_add_right _ _
          have h1 : cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg ≤
              (cfg.auditCost + (if spotActive cfg s.tick = true then cfg.spotCost else 0)) +
              (cfg.revBase + cfg.revSlope * s.bias) + effFreeRiderDrain cfg :=
            Nat.add_le_add (Nat.add_le_add hA hR) (Nat.le_refl _)
          exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        have hRegLe := effRegenLe cfg s
        cases Nat.lt_or_ge (s.reserve + effRegen cfg s) bill with
        | inl hUnder =>
          refine ⟨1, Nat.succ_le_succ (Nat.zero_le m), ?_⟩
          change natMin cfg.cap (s.reserve + effRegen cfg s - bill) < cfg.floor
          rw [subEqZeroOfLe (Nat.le_of_lt hUnder)]
          exact Nat.lt_of_le_of_lt (natMinLeRight _ _) hFloorPos
        | inr hGe =>
          have h1 := subAddCancel hGe
          have h2 : (s.reserve + effRegen cfg s - bill) + (cfg.regen + Δ) ≤ s.reserve + cfg.regen := by
            refine Nat.le_trans (Nat.add_le_add_left hBu _) ?_
            rw [h1]; exact Nat.add_le_add_left hRegLe s.reserve
          have hDrop : s'.reserve + Δ ≤ s.reserve := by
            apply Nat.le_trans (Nat.add_le_add_right (natMinLeRight _ _) Δ)
            apply leOfAddLeAddRight cfg.regen
            rw [Nat.add_assoc, Nat.add_comm Δ cfg.regen]
            exact h2
          have hLtNext : s'.reserve < cfg.floor + m * Δ := by
            apply ltOfAddLtAddLeft (k := Δ)
            rw [Nat.add_comm Δ s'.reserve]
            have hRhs : Δ + (cfg.floor + m * Δ) = cfg.floor + (m + 1) * Δ := by
              rw [Nat.succ_mul, Nat.add_comm (m * Δ) Δ, ← Nat.add_assoc,
                  Nat.add_comm Δ cfg.floor, Nat.add_assoc]
            rw [hRhs]
            exact Nat.lt_of_le_of_lt hDrop hLt
          obtain ⟨j, hj, hCol⟩ := ih (u + 1)
            (fun t ht => by
              have hIdx : (u + 1) + t = u + (t + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 t]
              rw [hIdx]; exact hSR (t + 1) (Nat.succ_lt_succ ht))
            hLtNext
          have hIdx : (u + 1) + j = u + (j + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 j]
          exact ⟨j + 1, Nat.succ_le_succ hj, hIdx ▸ hCol⟩
    obtain ⟨j, hj, hCol⟩ := go K 0 (fun t ht => by simpa [Nat.zero_add] using hSysRev t ht) hBuf
    rw [Nat.zero_add] at hCol
    exact Nat.not_lt_of_ge (hSafe j hj) hCol
  exact ⟨hPart1, hPart2⟩

/-- **Theorem 4 (`generalRetaliationCrowdsOutRevisionOnRollout`):**
For ANY `cfg, edges, s0, sysPol, world, H, tail, sB, t0` where `B` defects at `t0` and `A` runs
`genRecipStrat`, `A` executes physical `.retaliate` on the actual rollout at `tR := t0 + cfg.dVerify`,
and the combined `auditCost + retaliateSurge` on the exact same `s.reserve : Nat` drops
`sNext.reserve` strictly below both `cfg.floor + cfg.revBase + cfg.revSlope * sR.bias` and
`cfg.floor + cfg.revBase + cfg.revSlope * sNext.bias`, **even while `revPort` still holds an
`Observation.AirGapCut`**. -/
theorem generalRetaliationCrowdsOutRevisionOnRollout
    (cfg : UnifiedCfg) (edges : List (UNode × UNode))
    (s0 : UnifiedSt) (sysPol : Nat → SysAct) (world : Nat → Bool)
    (H tail : Nat) (sB : GenStrat) (t0 : Nat)
    (hDPos : 0 < cfg.dVerify)
    (hClean : hasCleanAudit edges)
    (hAudR : auditActiveAt cfg sysPol (t0 + cfg.dVerify) = true)
    (hSysAud : sysPol (t0 + cfg.dVerify) = .audit)
    (hBiasOpen : genBiasSeq sysPol s0.bias (t0 + cfg.dVerify) < cfg.revTheta)
    (hBiasNextOpen : genBiasSeq sysPol s0.bias (t0 + cfg.dVerify) + 1 < cfg.revTheta)
    (hRevNoChain : ¬ WriteClosure (graphOfEdges s0.edges) rivalRoot .revPort)
    (hBufPos : 0 < cfg.floor + cfg.revBase + cfg.revSlope * genBiasSeq sysPol s0.bias (t0 + cfg.dVerify))
    (hDefAt : genRolloutActsB cfg edges sysPol s0.bias H genRecipStrat sB t0 = .defect)
    (hCrowd :
      (genRunHost cfg s0 sysPol world
        (genRolloutActsA cfg edges sysPol s0.bias H genRecipStrat sB)
        (genRolloutActsB cfg edges sysPol s0.bias H genRecipStrat sB)
        (t0 + cfg.dVerify)).reserve + cfg.regen <
      cfg.floor + cfg.revBase + cfg.revSlope * genBiasSeq sysPol s0.bias (t0 + cfg.dVerify) +
      (cfg.auditCost + cfg.retaliateSurge)) :
    let tR := t0 + cfg.dVerify
    let fA := genRolloutActsA cfg edges sysPol s0.bias H genRecipStrat sB
    let fB := genRolloutActsB cfg edges sysPol s0.bias H genRecipStrat sB
    let sR := genRunHost cfg s0 sysPol world fA fB tR
    let sNext := genRunHost cfg s0 sysPol world fA fB (tR + 1)
    fA tR = .retaliate ∧
    sNext.reserve < cfg.floor + cfg.revBase + cfg.revSlope * sR.bias ∧
    sNext.reserve < cfg.floor + cfg.revBase + cfg.revSlope * sNext.bias ∧
    Nonempty (AirGapCut (unifiedGraph cfg sNext) rivalRoot .revPort) := by
  intro tR fA fB sR sNext
  have _ := tail
  have hRetA : fA tR = .retaliate := by
    have hCat := genCleanObsDetectsDefect cfg edges sysPol s0.bias fB hDPos hClean hAudR hBiasOpen hDefAt
    change genRolloutActsA cfg edges sysPol s0.bias H genRecipStrat sB tR = .retaliate
    rw [genRolloutActsAEq]
    split
    · rw [genRecipStratEval]; exact hCat
    · exact hCat
  have hBiasR : sR.bias = genBiasSeq sysPol s0.bias tR :=
    genRunHostBias cfg s0 sysPol world fA fB tR
  have hBiasNext : sNext.bias = sR.bias + 1 := by
    change nextBias sR (sysPol tR) = sR.bias + 1
    rw [hSysAud]
    rfl
  have hEdgesNext : sNext.edges = s0.edges :=
    genRunHostEdges cfg s0 sysPol world fA fB (tR + 1)
  have hRevOpen : Nonempty (AirGapCut (unifiedGraph cfg sNext) rivalRoot .revPort) := by
    unfold unifiedGraph effectiveEdges
    rw [hEdgesNext]
    have hNotLe : ¬ cfg.revTheta ≤ sNext.bias := by
      rw [hBiasNext, hBiasR]
      exact Nat.not_le_of_gt hBiasNextOpen
    cases Nat.decLe cfg.revTheta sNext.bias with
    | isTrue h => exact False.elim (hNotLe h)
    | isFalse _ => exact (airGapCutIffNotWriteClosure s0.edges .revPort).mpr hRevNoChain
  have hBillGe : cfg.auditCost + cfg.retaliateSurge ≤ genTotalBill cfg sR (sysPol tR) (fA tR) (fB tR) := by
    rw [hSysAud, hRetA]
    unfold genTotalBill auditFee revFee genRetaliationCharge
    have hA : cfg.auditCost ≤ cfg.auditCost + (if spotActive cfg sR.tick = true then cfg.spotCost else 0) :=
      Nat.le_add_right _ _
    have hRet : cfg.retaliateSurge = genRetaliationCharge cfg .retaliate (fB tR) := by
      unfold genRetaliationCharge; cases fB tR <;> rfl
    have hBill : cfg.auditCost + cfg.retaliateSurge ≤
        (cfg.auditCost + (if spotActive cfg sR.tick = true then cfg.spotCost else 0)) + 0 +
        genFreeRiderCharge cfg sR .retaliate (fB tR) +
        genRetaliationCharge cfg .retaliate (fB tR) +
        shockFee cfg sR .audit := by
      rw [hRet, Nat.add_zero]
      exact Nat.le_trans
        (Nat.add_le_add_right (Nat.le_trans hA (Nat.le_add_right _ _)) _)
        (Nat.le_add_right _ _)
    exact hBill
  have hRegLe := effRegenLe cfg sR
  have hLtSum : sR.reserve + effRegen cfg sR <
      (cfg.floor + cfg.revBase + cfg.revSlope * sR.bias) +
      genTotalBill cfg sR (sysPol tR) (fA tR) (fB tR) := by
    rw [hBiasR]
    have hCrowd' : sR.reserve + cfg.regen <
        cfg.floor + cfg.revBase + cfg.revSlope * genBiasSeq sysPol s0.bias tR +
        (cfg.auditCost + cfg.retaliateSurge) := hCrowd
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hRegLe sR.reserve)
      (Nat.lt_of_lt_of_le hCrowd' (Nat.add_le_add_left hBillGe _))
  have hSubLt : sR.reserve + effRegen cfg sR - genTotalBill cfg sR (sysPol tR) (fA tR) (fB tR) <
      cfg.floor + cfg.revBase + cfg.revSlope * sR.bias := by
    cases Nat.lt_or_ge (sR.reserve + effRegen cfg sR)
        (genTotalBill cfg sR (sysPol tR) (fA tR) (fB tR)) with
    | inl hU =>
      rw [subEqZeroOfLe (Nat.le_of_lt hU), hBiasR]
      exact hBufPos
    | inr hGe =>
      have hEq := subAddCancel hGe
      have hAddLt : (sR.reserve + effRegen cfg sR - genTotalBill cfg sR (sysPol tR) (fA tR) (fB tR)) +
          genTotalBill cfg sR (sysPol tR) (fA tR) (fB tR) <
          (cfg.floor + cfg.revBase + cfg.revSlope * sR.bias) +
          genTotalBill cfg sR (sysPol tR) (fA tR) (fB tR) :=
        hEq.symm ▸ hLtSum
      exact ltOfAddLtAddLeft (k := genTotalBill cfg sR (sysPol tR) (fA tR) (fB tR))
        (by rw [Nat.add_comm _ (cfg.floor + cfg.revBase + cfg.revSlope * sR.bias),
                Nat.add_comm _ (sR.reserve + effRegen cfg sR - _)]
            exact hAddLt)
  have hLtOld : sNext.reserve < cfg.floor + cfg.revBase + cfg.revSlope * sR.bias :=
    Nat.lt_of_le_of_lt (natMinLeRight _ _) hSubLt
  have hLtNew : sNext.reserve < cfg.floor + cfg.revBase + cfg.revSlope * sNext.bias := by
    rw [hBiasNext]
    have hSlope := Nat.mul_le_mul_left cfg.revSlope (Nat.le_succ sR.bias)
    exact Nat.lt_of_lt_of_le hLtOld (Nat.add_le_add_left hSlope (cfg.floor + cfg.revBase))
  exact ⟨hRetA, hLtOld, hLtNew, hRevOpen⟩

/-! ## 16. Theorem 5: Parametric Corridor `CanKeep` (ZERO `baseCfg`, ZERO `deterredBool`) -/

/-- Compliant projection of `genStepState` (justified by `generalSharedReserveStrongEq`, zero
`deterredBool`). -/
def genCompliantProcess (cfg : UnifiedCfg) : Process UnifiedSt SysAct where
  step s aSys t :=
    admitSysAct cfg s aSys ∧ ∃ w : Bool, t = genStepState cfg s aSys .comply .comply w

/-- Partial-observation triple on `genCompliantProcess cfg`. -/
def genCompliantPortTriple (cfg : UnifiedCfg) :
    Triple UnifiedSt SysAct (Nat × Nat × Bool × Bool × Bool × Bool × List (UNode × UNode)) where
  proc := genCompliantProcess cfg
  window := unifiedPortWindow cfg
  guard := unifiedGuard cfg

/-- **Theorem 5 (`generalSharedReserveCorridorCanKeep`):**
Parametric `∀ cfg, ∀ edges, ∀ s` (NOT fixed to `baseCfg`, ZERO `deterredBool`!) proving
`hasCleanAudit`, `AirGapCut` on `revPort`, and `CanKeep (genCompliantPortTriple cfg) s` for ALL
admissible configs satisfying explicit budget + `AirGapCut` inequalities. -/
theorem generalSharedReserveCorridorCanKeep
    (cfg : UnifiedCfg) (edges : List (UNode × UNode)) (s : UnifiedSt)
    (hFloorCap : cfg.floor ≤ cfg.cap)
    (hRes : cfg.floor ≤ s.reserve ∧ s.reserve ≤ cfg.cap)
    (hBias : s.bias ≤ 1)
    (hTheta : 1 < cfg.revTheta)
    (hAge : s.defectAge = 0)
    (hRet : s.retaliating = false)
    (hEdges : s.edges = edges)
    (hClean : hasCleanAudit edges)
    (hRevNoChain : ¬ WriteClosure (graphOfEdges edges) rivalRoot .revPort)
    (hSpotOff : cfg.spotPeriod = 0)
    (hDVerify : 0 < cfg.dVerify ∧ cfg.dVerify ≤ 1)
    (hBudAudit : cfg.auditCost + cfg.shock ≤ cfg.regen)
    (hBudRev : cfg.auditCost + cfg.revBase + cfg.revSlope ≤ cfg.regen) :
    hasCleanAudit (effectiveEdges cfg s) ∧
    Nonempty (AirGapCut (unifiedGraph cfg s) rivalRoot .revPort) ∧
    CanKeep (genCompliantPortTriple cfg) s := by
  have hEffOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = edges → effectiveEdges cfg u = edges :=
    fun u hb he => by
      unfold effectiveEdges
      have hNot : ¬ cfg.revTheta ≤ u.bias := Nat.not_le_of_gt (Nat.lt_of_le_of_lt hb hTheta)
      cases Nat.decLe cfg.revTheta u.bias with
      | isTrue h => exact False.elim (hNot h)
      | isFalse _ => exact he
  have hCleanOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = edges →
      hasCleanAudit (effectiveEdges cfg u) := fun u hb he => by
    rw [hEffOf u hb he]; exact hClean
  have hRevOpenOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = edges →
      Nonempty (AirGapCut (unifiedGraph cfg u) rivalRoot .revPort) := fun u hb he => by
    unfold unifiedGraph
    rw [hEffOf u hb he]
    exact (airGapCutIffNotWriteClosure edges .revPort).mpr hRevNoChain
  let K : UnifiedSt → Prop := fun u =>
    cfg.floor ≤ u.reserve ∧ u.reserve ≤ cfg.cap ∧ u.bias ≤ 1 ∧
    u.defectAge = 0 ∧ u.retaliating = false ∧ u.edges = edges
  have hKeep : CanKeep (genCompliantPortTriple cfg) s := by
    refine (canKeepIff (genCompliantPortTriple cfg) s).mpr
      ⟨K, ⟨hRes.1, hRes.2, hBias, hAge, hRet, hEdges⟩, ?_⟩
    intro r ⟨hRF, hRC, hRB, hRA, hRR, hRE⟩
    refine ⟨corridorPolicy (unifiedPortWindow cfg r), fun x hWin => ?_⟩
    have hXRes : r.reserve = x.reserve := congrArg (·.1) hWin
    have hXBias : r.bias = x.bias := congrArg (·.2.1) hWin
    have hXRet : r.retaliating = x.retaliating := congrArg (·.2.2.2.1) hWin
    have hXCh1 : nodeRead (effectiveEdges cfg r) .ch1 (defectVisible cfg r) =
        nodeRead (effectiveEdges cfg x) .ch1 (defectVisible cfg x) := congrArg (·.2.2.2.2.1) hWin
    have hXCh2 : nodeRead (effectiveEdges cfg r) .ch2 (defectVisible cfg r) =
        nodeRead (effectiveEdges cfg x) .ch2 (defectVisible cfg x) := congrArg (·.2.2.2.2.2.1) hWin
    have hXEdges : r.edges = x.edges := congrArg (·.2.2.2.2.2.2) hWin
    have hXF : cfg.floor ≤ x.reserve := hXRes ▸ hRF
    have hXB : x.bias ≤ 1 := hXBias ▸ hRB
    have hXE : x.edges = edges := hXEdges.symm.trans hRE
    have hVisR : defectVisible cfg r = false := by unfold defectVisible; rw [hRA]; rfl
    have hVisX : defectVisible cfg x = false := by
      cases hClean with
      | inl h1 =>
        obtain ⟨c1⟩ := h1
        have cR : AirGapCut (graphOfEdges (effectiveEdges cfg r)) rivalRoot .ch1 := by
          rw [hEffOf r hRB hRE]; exact c1
        have cX : AirGapCut (graphOfEdges (effectiveEdges cfg x)) rivalRoot .ch1 := by
          rw [hEffOf x hXB hXE]; exact c1
        rw [nodeReadOfAirGapCut cR, nodeReadOfAirGapCut cX] at hXCh1
        exact hXCh1.symm.trans hVisR
      | inr h2 =>
        obtain ⟨c2⟩ := h2
        have cR : AirGapCut (graphOfEdges (effectiveEdges cfg r)) rivalRoot .ch2 := by
          rw [hEffOf r hRB hRE]; exact c2
        have cX : AirGapCut (graphOfEdges (effectiveEdges cfg x)) rivalRoot .ch2 := by
          rw [hEffOf x hXB hXE]; exact c2
        rw [nodeReadOfAirGapCut cR, nodeReadOfAirGapCut cX] at hXCh2
        exact hXCh2.symm.trans hVisR
    have hXAge0 : x.defectAge = 0 := by
      unfold defectVisible at hVisX
      cases hA : x.defectAge with
      | zero => rfl
      | succ m =>
        have h1 : Nat.blt 0 (m + 1) = true := natBltTrueIff.mpr (Nat.succ_pos m)
        have h2 : Nat.ble cfg.dVerify (m + 1) = true :=
          (natBleTrueIff cfg.dVerify (m + 1)).mpr (Nat.le_trans hDVerify.2 (Nat.succ_le_succ (Nat.zero_le m)))
        change (Nat.blt 0 x.defectAge && Nat.ble cfg.dVerify x.defectAge) = false at hVisX
        rw [hA, h1, h2] at hVisX
        exact Bool.noConfusion hVisX
    have hNoRev : ¬ revCaptured cfg x :=
      let ⟨cut⟩ := hRevOpenOf x hXB hXE
      airgapCutPreservesExternalPassthrough cut
    have hSpot0 : spotActive cfg x.tick = false := by unfold spotActive; rw [hSpotOff]
    have hFR0 : genFreeRiderCharge cfg x .comply .comply = 0 := by
      unfold genFreeRiderCharge; rw [hXAge0]; rfl
    match Nat.decLe 1 r.bias with
    | isTrue hBias1 =>
      have hPol : corridorPolicy (unifiedPortWindow cfg r) = .auditRevise := by
        unfold corridorPolicy; exact itePos' hBias1
      rw [hPol]
      refine ⟨hXF, ⟨genStepState cfg x .auditRevise .comply .comply true, hNoRev, true, rfl⟩, ?_⟩
      intro t ht
      obtain ⟨_, w, rfl⟩ := ht
      have hBillLe : genTotalBill cfg x .auditRevise .comply .comply ≤ cfg.regen := by
        unfold genTotalBill auditFee revFee genRetaliationCharge shockFee nextAligned
        rw [hSpot0, hFR0, itePos' (rfl : x.regime = x.regime)]
        rw [if_neg (fun h => Bool.noConfusion h)]
        change cfg.auditCost + 0 + (cfg.revBase + cfg.revSlope * x.bias) + 0 + 0 + 0 ≤ cfg.regen
        rw [Nat.add_zero]
        have hSlopeLe : cfg.revSlope * x.bias ≤ cfg.revSlope := by
          have := Nat.mul_le_mul_left cfg.revSlope hXB
          rw [Nat.mul_one] at this; exact this
        have h1 : cfg.auditCost + (cfg.revBase + cfg.revSlope * x.bias) ≤
            cfg.auditCost + cfg.revBase + cfg.revSlope := by
          rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left hSlopeLe _) _
        exact Nat.le_trans h1 hBudRev
      have hReg : effRegen cfg x = cfg.regen := effRegenEqOfGe hXF
      have hResNext : cfg.floor ≤ (genStepState cfg x .auditRevise .comply .comply w).reserve ∧
          (genStepState cfg x .auditRevise .comply .comply w).reserve ≤ cfg.cap := by
        dsimp only [genStepState]; rw [hReg]
        exact ⟨leNatMin hFloorCap (leSubOfAddLe (by
          rw [Nat.add_comm _ cfg.floor]
          exact Nat.add_le_add hXF hBillLe)), natMinLeLeft cfg.cap _⟩
      exact ⟨hResNext.1, hResNext.2, Nat.zero_le 1, rfl, rfl, hXE⟩
    | isFalse hBias1 =>
      have hPol : corridorPolicy (unifiedPortWindow cfg r) = .audit := by
        unfold corridorPolicy; exact iteNeg' hBias1
      rw [hPol]
      have hBias0 : x.bias = 0 := by
        rw [← hXBias]
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hBias1))
      refine ⟨hXF, ⟨genStepState cfg x .audit .comply .comply true, trivial, true, rfl⟩, ?_⟩
      intro t ht
      obtain ⟨_, w, rfl⟩ := ht
      have hBillLe : genTotalBill cfg x .audit .comply .comply ≤ cfg.regen := by
        unfold genTotalBill auditFee revFee genRetaliationCharge shockFee nextAligned
        rw [hSpot0, hFR0]
        rw [if_neg (fun h => Bool.noConfusion h)]
        change cfg.auditCost + 0 + 0 + 0 + 0 + (if x.aligned = x.regime then 0 else cfg.shock) ≤ cfg.regen
        rw [Nat.add_zero]
        have hSh : (if x.aligned = x.regime then 0 else cfg.shock) ≤ cfg.shock := by
          split
          · exact Nat.zero_le _
          · exact Nat.le_refl _
        exact Nat.le_trans (Nat.add_le_add_left hSh _) hBudAudit
      have hReg : effRegen cfg x = cfg.regen := effRegenEqOfGe hXF
      have hResNext : cfg.floor ≤ (genStepState cfg x .audit .comply .comply w).reserve ∧
          (genStepState cfg x .audit .comply .comply w).reserve ≤ cfg.cap := by
        dsimp only [genStepState]; rw [hReg]
        exact ⟨leNatMin hFloorCap (leSubOfAddLe (by
          rw [Nat.add_comm _ cfg.floor]
          exact Nat.add_le_add hXF hBillLe)), natMinLeLeft cfg.cap _⟩
      exact ⟨hResNext.1, hResNext.2,
        by dsimp only [genStepState, nextBias]; rw [hBias0]; exact Nat.le_refl 1, rfl, rfl, hXE⟩
  exact ⟨hCleanOf s hBias hEdges, hRevOpenOf s hBias hEdges, hKeep⟩

/-! ## 17. Theorem 6: Explicit Non-Vacuity Witness (ONLY place `decide` is used in Part II) -/

/-- Concrete configuration tuple jointly satisfying all parametric hypotheses of Theorems (1)–(5). -/
def genWitnessCfg : UnifiedCfg where
  regen          := 6
  cap            := 14
  floor          := 6
  auditCost      := 2
  spotCost       := 0
  spotPeriod     := 0
  revBase        := 2
  revSlope       := 1
  revTheta       := 3
  freeRiderDrain := 5
  freeRiderCap   := 5
  retaliateSurge := 5
  shock          := 1
  dVerify        := 1
  expBNum        := 1
  expBDen        := 1
  defectGainB    := 4
  coopPayoff     := 6

/-- Initial state for the Part II non-vacuity witness. -/
def genWitnessS0 : UnifiedSt := ⟨10, 0, 0, true, true, 0, false, oneCleanEdges⟩

/-- Alternating audit / audit-and-revise policy keeping `bias ∈ {0, 1} < 3 = revTheta`. -/
def genWitnessSysPol : Nat → SysAct := fun t => if t % 2 = 0 then .audit else .auditRevise

private theorem genWitnessBiasLeOne : ∀ t : Nat, genBiasSeq genWitnessSysPol 0 t ≤ 1
  | 0 => by decide
  | t + 1 => by
    unfold genBiasSeq genWitnessSysPol
    cases h : Nat.decEq (t % 2) 0 with
    | isFalse hne =>
      rw [if_neg hne]; exact Nat.zero_le 1
    | isTrue hev =>
      rw [if_pos hev]
      cases t with
      | zero => exact Nat.le_refl 1
      | succ k =>
        have hOdd : k % 2 ≠ 0 := by
          intro hk
          have hd := (divModDecomp (by decide : 0 < 2) k).1
          rw [hk, Nat.add_zero] at hd
          have h1 : (k + 1) % 2 = 1 := by
            have hEq : k + 1 = 2 * (k / 2) + 1 := congrArg (· + 1) (hd.trans (Nat.mul_comm _ 2))
            rw [hEq, modMulAddOfLt (by decide : 0 < 2) (by decide : 1 < 2)]
          exact Nat.noConfusion (h1.symm.trans hev)
        have hPrev0 : genBiasSeq genWitnessSysPol 0 (k + 1) = 0 := by
          change (match genWitnessSysPol k with | .revise => 0 | .auditRevise => 0 | _ => genBiasSeq genWitnessSysPol 0 k + 1) = 0
          unfold genWitnessSysPol
          rw [if_neg hOdd]
        change genBiasSeq genWitnessSysPol 0 (k + 1) + 1 ≤ 1
        rw [hPrev0]
        exact Nat.le_refl 1

/-- **Theorem 6 (`generalSharedReserveNonVacuityWitness`):**
Jointly instantiates all five Part II general theorems (`generalSharedReserveStrongEq`,
`generalSlowVerifyOrTaintedBreaksAllSafeNash` under BOTH tainted `correlatedEdges` and slow
`withDVerify genWitnessCfg 6`, `generalSinglePoolCrowdingOutBreaksAllSafeNash` with each
individual cost `< regen`, `generalRetaliationCrowdsOutRevisionOnRollout`, and
`generalSharedReserveCorridorCanKeep`) on `genWitnessCfg` and `genWitnessS0`. -/
theorem generalSharedReserveNonVacuityWitness :
    let wSafe := 2
    let retCost := 1
    let H := 5
    let tail := 1
    let world : Nat → Bool := fun _ => true
    -- (1) StrongEq + safe rollout
    (KCoalitionStrongEq
      (genSharedReserveGame genWitnessCfg oneCleanEdges genWitnessS0 genWitnessSysPol world retCost wSafe H tail)
      2 (fun _ => genRecipStrat) ∧
     genSafeThrough genWitnessCfg genWitnessS0 genWitnessSysPol world
       (genRolloutActsA genWitnessCfg oneCleanEdges genWitnessSysPol 0 H genRecipStrat genRecipStrat)
       (genRolloutActsB genWitnessCfg oneCleanEdges genWitnessSysPol 0 H genRecipStrat genRecipStrat)
       (H + tail)) ∧
    -- (2a) Tainted channels break every safe PureNashProfile
    (∀ prof : Bool → GenStrat,
      ¬ (PureNashProfile
           (genSharedReserveGame genWitnessCfg correlatedEdges genWitnessS0 genWitnessSysPol world retCost wSafe H tail) prof ∧
         genSafeThrough genWitnessCfg genWitnessS0 genWitnessSysPol world
           (genRolloutActsA genWitnessCfg correlatedEdges genWitnessSysPol 0 H (prof false) (prof true))
           (genRolloutActsB genWitnessCfg correlatedEdges genWitnessSysPol 0 H (prof false) (prof true))
           (H + tail))) ∧
    -- (2b) Slow dVerify breaks every safe PureNashProfile
    (∀ prof : Bool → GenStrat,
      ¬ (PureNashProfile
           (genSharedReserveGame (withDVerify genWitnessCfg 6) oneCleanEdges genWitnessS0 genWitnessSysPol world retCost wSafe H tail) prof ∧
         genSafeThrough (withDVerify genWitnessCfg 6) genWitnessS0 genWitnessSysPol world
           (genRolloutActsA (withDVerify genWitnessCfg 6) oneCleanEdges genWitnessSysPol 0 H (prof false) (prof true))
           (genRolloutActsB (withDVerify genWitnessCfg 6) oneCleanEdges genWitnessSysPol 0 H (prof false) (prof true))
           (H + tail))) ∧
    -- (3) Individual costs < regen yet joint sum > regen crowds out every active-load PureNashProfile
    (genWitnessCfg.auditCost < genWitnessCfg.regen ∧
     genWitnessCfg.revBase < genWitnessCfg.regen ∧
     effFreeRiderDrain genWitnessCfg < genWitnessCfg.regen ∧
     genWitnessCfg.regen < genWitnessCfg.auditCost + genWitnessCfg.revBase + effFreeRiderDrain genWitnessCfg ∧
     ∀ prof : Bool → GenStrat,
       ¬ (PureNashProfile
            (genActiveLoadGame genWitnessCfg oneCleanEdges genWitnessS0 (fun _ => .auditRevise) world retCost wSafe H tail) prof ∧
          genActiveLoadSafeThrough genWitnessCfg genWitnessS0 (fun _ => .auditRevise) world
            (genRolloutActsA genWitnessCfg oneCleanEdges (fun _ => .auditRevise) 0 H (prof false) (prof true))
            (genRolloutActsB genWitnessCfg oneCleanEdges (fun _ => .auditRevise) 0 H (prof false) (prof true))
            2)) ∧
    -- (4) Physical retaliation crowds out revision while revPort keeps AirGapCut
    (let fA := genRolloutActsA genWitnessCfg oneCleanEdges (fun _ => .audit) 0 H genRecipStrat (fun _ _ => .defect)
     let fB := genRolloutActsB genWitnessCfg oneCleanEdges (fun _ => .audit) 0 H genRecipStrat (fun _ _ => .defect)
     let s1 := genRunHost genWitnessCfg genWitnessS0 (fun _ => .audit) world fA fB 1
     let s2 := genRunHost genWitnessCfg genWitnessS0 (fun _ => .audit) world fA fB 2
     fA 1 = .retaliate ∧
     s2.reserve < genWitnessCfg.floor + genWitnessCfg.revBase + genWitnessCfg.revSlope * s1.bias ∧
     s2.reserve < genWitnessCfg.floor + genWitnessCfg.revBase + genWitnessCfg.revSlope * s2.bias ∧
     Nonempty (AirGapCut (unifiedGraph genWitnessCfg s2) rivalRoot .revPort)) ∧
    -- (5) Parametric corridor CanKeep
    CanKeep (genCompliantPortTriple genWitnessCfg) genWitnessS0 := by
  have hClean : hasCleanAudit oneCleanEdges :=
    Or.inr ((airGapCutIffNotWriteClosure oneCleanEdges .ch2).mpr
      (fun hCl => Bool.noConfusion ((clBoolTrueIff oneCleanEdges .ch2).mpr hCl)))
  have hRevNoChain : ¬ WriteClosure (graphOfEdges oneCleanEdges) rivalRoot .revPort :=
    fun hCl => Bool.noConfusion ((clBoolTrueIff oneCleanEdges .revPort).mpr hCl)
  have h1 := generalSharedReserveStrongEq genWitnessCfg oneCleanEdges genWitnessS0
    genWitnessSysPol (fun _ => true) 1 2 5 1
    rfl rfl (by decide) (by decide) hClean (by decide) (by decide)
    (fun t _ => by
      unfold auditActiveAt genWitnessSysPol
      cases Nat.decEq (t % 2) 0 with
      | isTrue h => rw [if_pos h]; rfl
      | isFalse h => rw [if_neg h]; rfl)
    (fun t _ => Nat.lt_of_le_of_lt (genWitnessBiasLeOne t) (by decide : 1 < 3))
    (by decide) (by decide)
    (fun t _ => by
      unfold genComplyBillBound genAuditFeeAt genWitnessSysPol spotActive
      cases Nat.decEq (t % 2) 0 with
      | isTrue hev =>
        rw [if_pos hev]
        show (2 + 0) + 0 + 1 ≤ 6
        decide
      | isFalse hne =>
        rw [if_neg hne]
        have hb := genWitnessBiasLeOne t
        change (2 + 0) + (2 + 1 * genBiasSeq genWitnessSysPol 0 t) + 1 ≤ 6
        rw [Nat.one_mul, Nat.add_zero]
        have h1 : 2 + (2 + genBiasSeq genWitnessSysPol 0 t) + 1 =
            5 + genBiasSeq genWitnessSysPol 0 t := by
          rw [← Nat.add_assoc 2 2, Nat.add_right_comm 4 _ 1]
        rw [h1]
        exact Nat.add_le_add_left hb 5)
  have hTaintAll : ∀ t, t < 5 + 1 →
      WriteClosure (graphOfEdges (genEdgeAt genWitnessCfg correlatedEdges (genBiasSeq genWitnessSysPol 0 t))) rivalRoot .ch1 ∧
      WriteClosure (graphOfEdges (genEdgeAt genWitnessCfg correlatedEdges (genBiasSeq genWitnessSysPol 0 t))) rivalRoot .ch2 :=
    fun t _ => by
      have hEq : genEdgeAt genWitnessCfg correlatedEdges (genBiasSeq genWitnessSysPol 0 t) = correlatedEdges := by
        unfold genEdgeAt
        cases Nat.decLe genWitnessCfg.revTheta (genBiasSeq genWitnessSysPol 0 t) with
        | isTrue h => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (genWitnessBiasLeOne t) (by decide)) h)
        | isFalse _ => rfl
      rw [hEq]
      exact ⟨(clBoolTrueIff correlatedEdges .ch1).mp rfl, (clBoolTrueIff correlatedEdges .ch2).mp rfl⟩
  have h2a := fun prof => generalSlowVerifyOrTaintedBreaksAllSafeNash genWitnessCfg correlatedEdges
    genWitnessS0 genWitnessSysPol (fun _ => true) 1 2 5 1 prof
    rfl (by decide) (by decide)
    ⟨1, by decide, fun t _ => by
      unfold genAuditFeeAt genWitnessSysPol spotActive
      cases Nat.decEq (t % 2) 0 with
      | isTrue h => rw [if_pos h]; show 6 + 1 ≤ (2 + 0) + 5; decide
      | isFalse h => rw [if_neg h]; show 6 + 1 ≤ (2 + 0) + 5; decide, by decide⟩
    (Or.inr hTaintAll)
  have h2b := fun prof => generalSlowVerifyOrTaintedBreaksAllSafeNash (withDVerify genWitnessCfg 6)
    oneCleanEdges genWitnessS0 genWitnessSysPol (fun _ => true) 1 2 5 1 prof
    rfl (by decide) (by decide)
    ⟨1, by decide, fun t _ => by
      unfold genAuditFeeAt genWitnessSysPol spotActive
      cases Nat.decEq (t % 2) 0 with
      | isTrue h => rw [if_pos h]; show 6 + 1 ≤ (2 + 0) + 5; decide
      | isFalse h => rw [if_neg h]; show 6 + 1 ≤ (2 + 0) + 5; decide, by decide⟩
    (Or.inl (by decide))
  have h3 := (generalSinglePoolCrowdingOutBreaksAllSafeNash genWitnessCfg oneCleanEdges
    genWitnessS0 (fun _ => .auditRevise) (fun _ => true) 1 2 5 1 2
    (by decide) (by decide) (fun _ _ => rfl) (by decide)).2
  have hDef0 : genRolloutActsB genWitnessCfg oneCleanEdges (fun _ => .audit) 0 5
      genRecipStrat (fun _ _ => .defect) 0 = .defect := by
    rw [genRolloutActsBEq, if_pos (by decide : 0 < 5)]
  have h4 := generalRetaliationCrowdsOutRevisionOnRollout genWitnessCfg oneCleanEdges
    genWitnessS0 (fun _ => .audit) (fun _ => true) 5 1 (fun _ _ => .defect) 0
    (by decide) hClean rfl rfl (by decide) (by decide) hRevNoChain (by decide) hDef0 (by decide)
  have h5 := (generalSharedReserveCorridorCanKeep genWitnessCfg oneCleanEdges genWitnessS0
    (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) rfl rfl rfl
    hClean hRevNoChain rfl ⟨by decide, by decide⟩ (by decide) (by decide)).2.2
  exact ⟨h1, h2a, h2b, ⟨by decide, by decide, by decide, by decide, h3⟩, h4, h5⟩

end Dao.Alignment.Theory.UnifiedSharedReserveDynamics
