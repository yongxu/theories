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

end Dao.Alignment.Theory.UnifiedSharedReserveDynamics
