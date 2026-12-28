import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Alignment.Theory.LayeredAntiCapture

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Correlated Dual Channels and Endogenous Auditor Anti-Capture

This module asks whether dual observation channels and an endogenous auditor (whose operating cost
`auditCost` is deducted from the shared host `reserve`, while `honestPay`, `bribeCap`, and
`auditorStake` enter separate static `LayeredAntiCapture.Ledger` payoff comparisons and the
`defenderAuditorAllowed` guard without being deducted from `reserve` on step) can deter rival
defection when no sovereign enforcer stands above the players.

**Main theorem.** `correlatedClosureBlindsDualChannel`: when both observation channels lie in the
rival write closure (including through a shared upstream node), every honest-versus-defection pair
collapses to the same dual-channel reading, inducing `FiniteLog.PrefixSplit` and
`Observation.Response.conflict` that blind every sound alarm.

**Main theorem.** `singleEdgeRestoreYieldsAirGapCut`: deleting the single edge from the shared
upstream node to the second channel leaves the first channel tainted while restoring an explicit
`Observation.AirGapCut` on the second, positively consuming
`Observation.airgapCutPreservesExternalPassthrough` to recover faithful defection passthrough.

**Main theorem.** `auditorIncentivePhaseBoundary`: without a sovereign enforcer, over the
stipulated static payoff ledgers (`honestAuditLedger`, `blindAuditLedger`, `colludeLedger`,
`standbyLedger`), when `auditorStake + honestPay < bribeCap + auditCost` and `0 < bribeCap`,
`colludeLedger` strictly beats both `honestAuditLedger` and `standbyLedger`; when
`bribeCap + auditCost < auditorStake + honestPay`, `honestAuditLedger` strictly beats both
`colludeLedger` and `standbyLedger` (note: this theorem compares the stipulated ledgers and takes
no `AirGapCut` premise — `honestAuditLedger` omits `auditorStake` by stipulation, while the clean
channel requirement is enforced separately in `independentFundedCanKeep`); and when
`honestPay < bribeCap + auditCost`, `colludeLedger` strictly beats `blindAuditLedger` for any
`auditorStake`.

**Main theorem.** `correlatedAndBribedNotCanKeep` and `independentFundedCanKeep`: on the single
non-switching process `auditChannelProcess cfg` (projected to defender-only control in
`defenderTriple cfg`, which holds `edges` fixed and omits live `.addTap`/`.cutTap` mutations), from
an unpaused state with `0 < cfg.floor`, `cfg.spotPeriod = 0`, and `cfg.regen < cfg.drain`, both
correlated channels (both `.ch1` and `.ch2` in `WriteClosure`) and bribed auditors
(`auditorStake + honestPay < bribeCap + auditCost`) refute `OneOperator.CanKeep`; conversely,
`hasCleanChannel`, `bribeCap + auditCost ≤ auditorStake + honestPay`, `spotPeriod = 0`,
`auditCost ≤ regen`, and the reserve buffer (`floor ≤ reserve` and
`paused = false → floor + auditCost ≤ reserve`) establish `OneOperator.CanKeep` on
`defenderTriple cfg` (and `shape1AuditAndReenableWitness` exhibits a 6-step
defection-pause-restore-resume `Trace` on `auditChannelProcess cfg`).

**Main theorem.** `dumbSpotCheckPhaseComparison`: with `hasCleanChannel s.edges`, when
`spotPeriod = 1`, `spotCost ≤ regen`, `floor ≤ s.reserve`, and
`s.paused = false → floor + spotCost ≤ s.reserve`, the unconditional mechanical spot-check
establishes `OneOperator.CanKeep` on `defenderTriple cfg` regardless of bribery or `auditCost`;
conversely, when `spotPeriod = 1`, `regen < spotCost`, `0 < floor`, and `s.paused = false`,
`CanKeep` fails for all defender strategies (paired with `independentFundedCanKeep` at
`{ cfg with spotPeriod := 0 }`, an affordable incentive-compatible endogenous auditor succeeds when
`spotPeriod = 0`, `auditCost ≤ regen`, and `bribeCap + auditCost ≤ auditorStake + honestPay`).

**Main theorem.** `auditValueUnderdetermined`: dynamics independent of false-pause versus
missed-collapse error costs (`Boundaries.ParamIndep`) cannot entail whether to act on or ignore
noisy/soft alarms when both error modes have positive frequency.

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises, not derived here):**
  1. Four-node write graph (`Node := rivalWrite | upstream | ch1 | ch2`) with dynamic edge list
     `edges : List (Node × Node)` mutated by `addTap` and `cutTap` actions on
     `auditChannelProcess` (held fixed inside `defenderTriple`).
  2. Scalar `AuditConfig` parameters (`floor`, `auditCost`, `drain`, `regen`, `bribeCap`,
     `auditorStake`, `honestPay`, `spotPeriod`, `spotCost`) with no mechanism flags.
  3. Channel rule: a node inside `WriteClosure` outputs `false`; a node outside (with an
     `Observation.AirGapCut`) passes the defection bit through faithfully.
  4. Auditor payoff ledgers built on `LayeredAntiCapture.Ledger` and `LayeredAntiCapture.Better`,
     modeling host-bound stake `auditorStake`, legitimate fee `honestPay`, operating cost
     `auditCost`, and rival bribe capacity `bribeCap` (no third-party escrow or sovereign slash;
     only `auditCost` and `spotCost` are deducted from `reserve` inside `auditStep`).
  5. Synchronous pause containment: catching a defection pauses the host before unstopped `drain`
     accrues, and `restoreHost` replenishes `regen` and unpauses.
- **Transformations (proved constructively):**
  1. Constructive decidability of `WriteClosure` on the four-node graph (`decWriteClosure`), used
     directly inside `channelReading` and `auditChannelProcess`.
  2. General channel-factorization collapse (`factorizedChannelPreservesSplit` and
     `factorizedChannelPreservesConflict`), instantiated on the shared-upstream topology.
  3. Single-edge graph restoration via `DynamicWriteGraph.delEdge`, explicit `AirGapCut`
     construction, and `OneOperator.CanKeep` separation on `defenderTriple cfg`.
  4. Concrete 6-step audit, pause, restore, and second-cycle `Trace` witness on
     `auditChannelProcess cfg` paired with `CanKeep` on `defenderTriple cfg`
     (`shape1AuditAndReenableWitness`; no explicit `Trace` term is constructed on
     `defenderProcess cfg`).
  5. Dual non-entailment instantiations of `FiniteLog.PrefixSplit` and `Boundaries.ParamIndep`.
- **Costs paid:**
  Running the endogenous auditor costs `auditCost` from `reserve` each unpaused step; running the
  mechanical spot-check costs `spotCost` whenever active; unstopped defection drains `drain`;
  recovery relies on `regen` and on the host-bound stake `auditorStake` remaining large enough to
  offset `bribeCap + auditCost`.

## Dumb-Baseline Dual Check

We compare the funded endogenous auditor (`spotPeriod = 0`) directly against an unconditional
periodic mechanical spot-check (`spotPeriod = 1`, charging `spotCost` per round, taking no bribes,
reading the same dual channels):
- **Where the dumb baseline strictly wins:** when channels are clean and either the auditor is
  bribable (`auditorStake + honestPay < bribeCap + auditCost`) or overpriced
  (`regen < auditCost`), while `spotCost ≤ regen` (and reserve satisfies the buffer), the dumb
  check restores `OneOperator.CanKeep` without any strategic incentive engineering
  (`dumbSpotCheckPhaseComparison`).
- **Where the dumb baseline ties:** when channels are clean, `auditCost = spotCost ≤ regen`, and
  the auditor is incentive-compatible (`bribeCap + auditCost ≤ auditorStake + honestPay`), both
  maintain `OneOperator.CanKeep`.
- **Where the endogenous auditor wins:** when `regen < spotCost` (continuous mechanical checking
  is unaffordable under `spotPeriod = 1`), disabling the spot-check (`{ cfg with spotPeriod := 0 }`)
  lets an affordable incentive-compatible endogenous auditor (`auditCost ≤ regen` and
  `bribeCap + auditCost ≤ auditorStake + honestPay`) maintain `OneOperator.CanKeep`
  (`independentFundedCanKeep`) while `spotPeriod = 1` fails (`dumbSpotCheckPhaseComparison`).
- **Where both fail:** when both channels lie in the rival write closure, even the unconditional
  channel-reading spot-check is blinded (`correlatedClosureBlindsDualChannel`).

## Does NOT Prove

- Does not prove probabilistic noise bounds, Gaussian quantiles, or continuous ROC trade-offs.
- Does not derive how an `Observation.AirGapCut`, a host-bound `auditorStake`, or a truthful
  `spotPeriod` check is implemented in real hardware, law, or institutions.
- Does not prove general multi-step equilibrium existence for mixed strategies or delayed
  multi-round detection beyond the modeled single-step synchronous containment.
- Does not handle `N > 2` rival coalitions or bribery pools funded across multiple hosts.

## Honest Empirical Scope

This is a purely conceptual, finite discrete model with integer-valued budgets and ledgers. It
contains zero empirical calibration, zero real-world experimental measurements, and zero
real-world validation passes.
-/

namespace Dao.Alignment.Theory.CorrelatedAuditCapture

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Alignment.Theory.LayeredAntiCapture

/-! ## 1. Four-Node Dynamic Write Graph and Constructive `WriteClosure` -/

open Dao.Core.Kernel.Arithmetic (itePos' iteNeg')

private theorem boolFalseNeTrue : false ≠ true := fun h => Bool.noConfusion h
private theorem boolTrueNeFalse : true ≠ false := fun h => Bool.noConfusion h

/-- Provenance nodes governing observation-channel independence and correlation. -/
inductive Node where
  | rivalWrite
  | upstream
  | ch1
  | ch2

/-- Constructive decidable equality on `Node`. -/
def nodeEq (a b : Node) : Bool :=
  match a, b with
  | .rivalWrite, .rivalWrite => true
  | .upstream, .upstream => true
  | .ch1, .ch1 => true
  | .ch2, .ch2 => true
  | _, _ => false

theorem nodeEqTrueIff {a b : Node} : nodeEq a b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | exact Bool.noConfusion h | exact nomatch h

theorem nodeEqFalseIff {a b : Node} : nodeEq a b = false ↔ a ≠ b := by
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

/-- Decidable `Eq` instance for `Node` (no `Classical.choice`). -/
instance instDecidableEqNode : DecidableEq Node := fun a b =>
  match h : nodeEq a b with
  | true => isTrue (nodeEqTrueIff.mp h)
  | false => isFalse (nodeEqFalseIff.mp h)

/-- The rival's write-influence root predicate. -/
def rivalWritePred (v : Node) : Prop := v = .rivalWrite

/-- Convert a finite edge list into a `WriteGraph Node`. -/
def graphOfEdges (es : List (Node × Node)) : WriteGraph Node where
  edge u v := (u, v) ∈ es

/-- Check whether edge `(u, v)` is present in `es`. -/
def edgeMemBool (es : List (Node × Node)) (u v : Node) : Bool :=
  es.any fun e => nodeEq e.1 u && nodeEq e.2 v

theorem edgeMemBoolTrueIff {es : List (Node × Node)} {u v : Node} :
    edgeMemBool es u v = true ↔ (u, v) ∈ es := by
  induction es with
  | nil =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | cons e rest ih =>
    show ((nodeEq e.1 u && nodeEq e.2 v) || edgeMemBool rest u v) = true ↔ (u, v) ∈ e :: rest
    cases h1 : nodeEq e.1 u with
    | false =>
      show edgeMemBool rest u v = true ↔ (u, v) ∈ e :: rest
      constructor
      · intro h; exact List.Mem.tail e (ih.mp h)
      · intro hm
        cases hm with
        | head => exact absurd (nodeEqTrueIff.mpr rfl) (fun ht => Bool.noConfusion (h1.symm.trans ht))
        | tail _ h' => exact ih.mpr h'
    | true =>
      cases h2 : nodeEq e.2 v with
      | false =>
        show edgeMemBool rest u v = true ↔ (u, v) ∈ e :: rest
        constructor
        · intro h; exact List.Mem.tail e (ih.mp h)
        · intro hm
          cases hm with
          | head => exact absurd (nodeEqTrueIff.mpr rfl) (fun ht => Bool.noConfusion (h2.symm.trans ht))
          | tail _ h' => exact ih.mpr h'
      | true =>
        have heq : (u, v) = e := by
          cases e
          have hu := nodeEqTrueIff.mp h1
          have hv := nodeEqTrueIff.mp h2
          cases hu; cases hv; rfl
        exact ⟨fun _ => heq ▸ List.Mem.head rest, fun _ => rfl⟩

/-- Remove every copy of edge `(u, v)` from `es`. -/
def removeEdge (es : List (Node × Node)) (u v : Node) : List (Node × Node) :=
  es.filter fun e => !(nodeEq e.1 u && nodeEq e.2 v)

/-- Insert edge `(u, v)` into `es`. -/
def insertEdge (es : List (Node × Node)) (u v : Node) : List (Node × Node) :=
  (u, v) :: es

private theorem memRemoveEdgeIff {es : List (Node × Node)} {u v x y : Node} :
    (x, y) ∈ removeEdge es u v ↔ (x, y) ∈ es ∧ ¬ (x = u ∧ y = v) := by
  induction es with
  | nil =>
    constructor
    · intro h; cases h
    · intro ⟨h, _⟩; cases h
  | cons e rest ih =>
    unfold removeEdge
    cases e with
    | mk a b =>
      dsimp only [List.filter]
      cases h : (nodeEq a u && nodeEq b v) with
      | true =>
        have hEq : a = u ∧ b = v := by
          cases h1 : nodeEq a u with
          | false => rw [h1] at h; exact Bool.noConfusion h
          | true =>
            rw [h1] at h
            exact ⟨nodeEqTrueIff.mp h1, nodeEqTrueIff.mp h⟩
        constructor
        · intro hm
          have ⟨hIn, hNe⟩ := ih.mp hm
          exact ⟨List.Mem.tail _ hIn, hNe⟩
        · intro ⟨hm, hNe⟩
          cases hm with
          | head => exact False.elim (hNe hEq)
          | tail _ hIn => exact ih.mpr ⟨hIn, hNe⟩
      | false =>
        have hNeHead : ¬ (a = u ∧ b = v) := by
          intro ⟨ha, hb⟩
          have ht1 : nodeEq a u = true := nodeEqTrueIff.mpr ha
          have ht2 : nodeEq b v = true := nodeEqTrueIff.mpr hb
          rw [ht1, ht2] at h
          exact Bool.noConfusion h
        constructor
        · intro hm
          cases hm with
          | head => exact ⟨List.Mem.head _, hNeHead⟩
          | tail _ hIn =>
            have ⟨hr, hn⟩ := ih.mp hIn
            exact ⟨List.Mem.tail _ hr, hn⟩
        · intro ⟨hm, hNe⟩
          cases hm with
          | head => exact List.Mem.head _
          | tail _ hIn => exact List.Mem.tail _ (ih.mpr ⟨hIn, hNe⟩)

theorem graphOfRemoveEdge (es : List (Node × Node)) (u v x y : Node) :
    (graphOfEdges (removeEdge es u v)).edge x y ↔ (delEdge (graphOfEdges es) u v).edge x y :=
  memRemoveEdgeIff

theorem graphOfInsertEdge (es : List (Node × Node)) (u v x y : Node) :
    (graphOfEdges (insertEdge es u v)).edge x y ↔ (addEdge (graphOfEdges es) u v).edge x y := by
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

/-- Enumerate all four provenance nodes. -/
private def allNodes : List Node := [.rivalWrite, .upstream, .ch1, .ch2]

private theorem memAllNodes (v : Node) : v ∈ allNodes := by
  cases v
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private def expandOnce (es : List (Node × Node)) (cur : Node → Bool) (v : Node) : Bool :=
  cur v || allNodes.any fun u => cur u && edgeMemBool es u v

private def closureIter (es : List (Node × Node)) : Nat → Node → Bool
  | 0, v => nodeEq v .rivalWrite
  | n + 1, v => expandOnce es (closureIter es n) v

private def closureBool (es : List (Node × Node)) (v : Node) : Bool :=
  closureIter es 3 v

private theorem boolOrTrueIff {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact Bool.noConfusion h
  · cases h with | inl h => exact h | inr h => exact h
  · exact Or.inr rfl
  · rfl
  · exact Or.inl rfl
  · rfl
  · exact Or.inl rfl
  · rfl

private theorem boolAndTrueIff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact Bool.noConfusion h
  · exact h.1
  · exact Bool.noConfusion h
  · exact h.1
  · exact Bool.noConfusion h
  · exact h.2
  · exact ⟨rfl, rfl⟩
  · rfl

private theorem anyAllNodesTrueIff (p : Node → Bool) :
    allNodes.any p = true ↔ ∃ u : Node, p u = true := by
  unfold allNodes
  constructor
  · intro h
    cases h0 : p .rivalWrite with
    | true => exact ⟨.rivalWrite, h0⟩
    | false =>
      cases h1 : p .upstream with
      | true => exact ⟨.upstream, h1⟩
      | false =>
        cases h2 : p .ch1 with
        | true => exact ⟨.ch1, h2⟩
        | false =>
          cases h3 : p .ch2 with
          | true => exact ⟨.ch2, h3⟩
          | false =>
            have h' : (p .rivalWrite || (p .upstream || (p .ch1 || (p .ch2 || false)))) = true := h
            rw [h0, h1, h2, h3] at h'
            exact Bool.noConfusion h'
  · rintro ⟨u, hu⟩
    exact anyTrueOfMem p (memAllNodes u) hu

private theorem closureIterMono (es : List (Node × Node)) (n : Nat) (v : Node)
    (h : closureIter es n v = true) : closureIter es (n + 1) v = true :=
  boolOrTrueIff.mpr (Or.inl h)

private theorem closureIterSound (es : List (Node × Node)) :
    ∀ n v, closureIter es n v = true → WriteClosure (graphOfEdges es) rivalWritePred v
  | 0, v, h => Or.inl (nodeEqTrueIff.mp h)
  | n + 1, v, h => by
    cases boolOrTrueIff.mp h with
    | inl hprev => exact closureIterSound es n v hprev
    | inr hex =>
      obtain ⟨u, hu⟩ := (anyAllNodesTrueIff _).mp hex
      obtain ⟨hcu, hedge⟩ := boolAndTrueIff.mp hu
      exact writeClosureClosed (graphOfEdges es) rivalWritePred u
        (closureIterSound es n u hcu) v (edgeMemBoolTrueIff.mp hedge)

private theorem countOnMono (f g : Node → Bool) (hSub : ∀ x, f x = true → g x = true) :
    ∀ rs : List Node, countOn rs f ≤ countOn rs g
  | [] => Nat.le_refl 0
  | x :: rs => by
    have ih := countOnMono f g hSub rs
    show cond (f x) (countOn rs f + 1) (countOn rs f) ≤
         cond (g x) (countOn rs g + 1) (countOn rs g)
    cases hf : f x with
    | false =>
      cases g x with
      | false => exact ih
      | true => exact Nat.le_trans ih (Nat.le_succ _)
    | true =>
      rw [hSub x hf]
      exact Nat.succ_le_succ ih

private theorem countOnStrictMono (f g : Node → Bool) (hSub : ∀ x, f x = true → g x = true)
    {w : Node} (hfw : f w = false) (hgw : g w = true) :
    ∀ rs : List Node, w ∈ rs → countOn rs f < countOn rs g
  | [], hm => nomatch hm
  | x :: rs, hm => by
    show cond (f x) (countOn rs f + 1) (countOn rs f) <
         cond (g x) (countOn rs g + 1) (countOn rs g)
    cases hm with
    | head =>
      rw [hfw, hgw]
      exact Nat.succ_le_succ (countOnMono f g hSub rs)
    | tail _ hrest =>
      have ih := countOnStrictMono f g hSub hfw hgw rs hrest
      cases hf : f x with
      | false =>
        cases g x with
        | false => exact ih
        | true => exact Nat.lt_trans ih (Nat.lt_succ_self _)
      | true =>
        rw [hSub x hf]
        exact Nat.succ_le_succ ih

private theorem countOnLeLength (f : Node → Bool) (rs : List Node) :
    countOn rs f ≤ rs.length := by
  have h := countSplit f rs
  rw [← h]
  exact Nat.le_add_right _ _

private theorem closureIterFixedOfEq (es : List (Node × Node)) (n : Nat)
    (hEq : ∀ v, closureIter es (n + 1) v = closureIter es n v)
    (u v : Node) (hcu : closureIter es n u = true) (hEdge : (u, v) ∈ es) :
    closureIter es n v = true := by
  have h1 : closureIter es (n + 1) v = true :=
    boolOrTrueIff.mpr (Or.inr ((anyAllNodesTrueIff _).mpr
      ⟨u, boolAndTrueIff.mpr ⟨hcu, edgeMemBoolTrueIff.mpr hEdge⟩⟩))
  exact (hEq v).symm.trans h1

private theorem closureIterStepStuck (es : List (Node × Node)) :
    (∀ v, closureIter es 1 v = closureIter es 0 v) ∨
    (∀ v, closureIter es 2 v = closureIter es 1 v) ∨
    (∀ v, closureIter es 3 v = closureIter es 2 v) ∨
    (∀ v, closureIter es 4 v = closureIter es 3 v) := by
  let c0 := countOn allNodes (closureIter es 0)
  let c1 := countOn allNodes (closureIter es 1)
  let c2 := countOn allNodes (closureIter es 2)
  let c3 := countOn allNodes (closureIter es 3)
  let c4 := countOn allNodes (closureIter es 4)
  have hc0 : 1 ≤ c0 := by
    show 1 ≤ 1
    exact Nat.le_refl 1
  have hc4 : c4 ≤ 4 := countOnLeLength (closureIter es 4) allNodes
  have check (n : Nat) :
      (∀ v, closureIter es (n + 1) v = closureIter es n v) ∨
      countOn allNodes (closureIter es n) < countOn allNodes (closureIter es (n + 1)) := by
    have decideNode (v : Node) :
        closureIter es (n + 1) v = closureIter es n v ∨
        (closureIter es n v = false ∧ closureIter es (n + 1) v = true) := by
      cases h0 : closureIter es n v with
      | true => exact Or.inl (closureIterMono es n v h0)
      | false =>
        cases h1 : closureIter es (n + 1) v with
        | false => exact Or.inl rfl
        | true => exact Or.inr ⟨rfl, rfl⟩
    cases decideNode .rivalWrite with
    | inr h => exact Or.inr (countOnStrictMono _ _ (closureIterMono es n) h.1 h.2 allNodes (memAllNodes .rivalWrite))
    | inl h0 =>
      cases decideNode .upstream with
      | inr h => exact Or.inr (countOnStrictMono _ _ (closureIterMono es n) h.1 h.2 allNodes (memAllNodes .upstream))
      | inl h1 =>
        cases decideNode .ch1 with
        | inr h => exact Or.inr (countOnStrictMono _ _ (closureIterMono es n) h.1 h.2 allNodes (memAllNodes .ch1))
        | inl h2 =>
          cases decideNode .ch2 with
          | inr h => exact Or.inr (countOnStrictMono _ _ (closureIterMono es n) h.1 h.2 allNodes (memAllNodes .ch2))
          | inl h3 =>
            exact Or.inl fun v => by cases v <;> assumption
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
          have h2 : 2 ≤ c1 := Nat.lt_of_le_of_lt hc0 lt01
          have h3 : 3 ≤ c2 := Nat.lt_of_le_of_lt h2 lt12
          have h4 : 4 ≤ c3 := Nat.lt_of_le_of_lt h3 lt23
          have h5 : 5 ≤ c4 := Nat.lt_of_le_of_lt h4 lt34
          exact False.elim (Nat.not_succ_le_self 4 (Nat.le_trans h5 hc4))

private theorem closureIterLift (es : List (Node × Node)) {n m : Nat} (hle : n ≤ m) (v : Node)
    (h : closureIter es n v = true) : closureIter es m v = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact closureIterMono es _ v ih

private theorem closureIterStaysFixed (es : List (Node × Node)) (n : Nat)
    (hEq : ∀ v, closureIter es (n + 1) v = closureIter es n v) :
    ∀ k v, closureIter es (n + k) v = closureIter es n v
  | 0, _ => rfl
  | k + 1, v => by
    have ih := closureIterStaysFixed es n hEq k
    show expandOnce es (closureIter es (n + k)) v = closureIter es n v
    have hSame : expandOnce es (closureIter es (n + k)) v = expandOnce es (closureIter es n) v := by
      unfold expandOnce
      rw [ih v]
      have hFun : ∀ u, (closureIter es (n + k) u && edgeMemBool es u v) =
          (closureIter es n u && edgeMemBool es u v) := fun u => by rw [ih u]
      have hAny : allNodes.any (fun u => closureIter es (n + k) u && edgeMemBool es u v) =
          allNodes.any (fun u => closureIter es n u && edgeMemBool es u v) := by
        unfold allNodes List.any
        show (closureIter es (n + k) .rivalWrite && edgeMemBool es .rivalWrite v ||
             (closureIter es (n + k) .upstream && edgeMemBool es .upstream v ||
             (closureIter es (n + k) .ch1 && edgeMemBool es .ch1 v ||
             (closureIter es (n + k) .ch2 && edgeMemBool es .ch2 v || false)))) =
             (closureIter es n .rivalWrite && edgeMemBool es .rivalWrite v ||
             (closureIter es n .upstream && edgeMemBool es .upstream v ||
             (closureIter es n .ch1 && edgeMemBool es .ch1 v ||
             (closureIter es n .ch2 && edgeMemBool es .ch2 v || false))))
        rw [hFun .rivalWrite, hFun .upstream, hFun .ch1, hFun .ch2]
      rw [hAny]
    exact hSame.trans (hEq v)

theorem closureBoolClosed (es : List (Node × Node)) (u v : Node)
    (hu : closureBool es u = true) (hEdge : (u, v) ∈ es) : closureBool es v = true := by
  have ofFixed (n : Nat) (hn : n ≤ 3) (hEq : ∀ w, closureIter es (n + 1) w = closureIter es n w) :
      closureBool es v = true := by
    have hLift := closureIterStaysFixed es n hEq (3 - n)
    have hAdd : n + (3 - n) = 3 := addSubOfLe hn
    have huN : closureIter es n u = true := by
      have := hLift u
      rw [hAdd] at this
      exact this.symm.trans hu
    have hvN := closureIterFixedOfEq es n hEq u v huN hEdge
    have := hLift v
    rw [hAdd] at this
    exact this.trans hvN
  cases closureIterStepStuck es with
  | inl h => exact ofFixed 0 (by decide) h
  | inr h =>
    cases h with
    | inl h => exact ofFixed 1 (by decide) h
    | inr h =>
      cases h with
      | inl h => exact ofFixed 2 (by decide) h
      | inr h => exact closureIterFixedOfEq es 3 h u v hu hEdge

theorem closureBoolTrueIff (es : List (Node × Node)) (v : Node) :
    closureBool es v = true ↔ WriteClosure (graphOfEdges es) rivalWritePred v := by
  constructor
  · exact closureIterSound es 3 v
  · intro hCl
    have hRoot : closureBool es .rivalWrite = true :=
      closureIterLift es (Nat.zero_le 3) .rivalWrite rfl
    cases hCl with
    | inl hp =>
      cases hp
      exact hRoot
    | inr hEx =>
      obtain ⟨p, hp, hReach⟩ := hEx
      cases hp
      have walk : ∀ {a b : Node}, WriteReach (graphOfEdges es) a b →
          closureBool es a = true → closureBool es b = true := by
        intro a b hr
        induction hr with
        | one he => intro ha; exact closureBoolClosed es _ _ ha he
        | more he _ ih => intro ha; exact ih (closureBoolClosed es _ _ ha he)
      exact walk hReach hRoot

/-- Constructive decidability of `WriteClosure` on the four-node dynamic write graph. -/
def decWriteClosure (es : List (Node × Node)) (v : Node) :
    Decidable (WriteClosure (graphOfEdges es) rivalWritePred v) :=
  match h : closureBool es v with
  | true => isTrue ((closureBoolTrueIff es v).mp h)
  | false => isFalse fun hCl => boolFalseNeTrue (h.symm.trans ((closureBoolTrueIff es v).mpr hCl))

/-! ## 2. Canonical Graph Topologies & Single-Edge `AirGapCut` Restoration -/

/-- Independent dual-channel graph: no write path from `rivalWrite` reaches either channel. -/
def independentEdges : List (Node × Node) := []

/-- Shared-upstream correlated graph: `rivalWrite → upstream → {ch1, ch2}`. -/
def correlatedUpstreamEdges : List (Node × Node) :=
  [(.rivalWrite, .upstream), (.upstream, .ch1), (.upstream, .ch2)]

/-- Direct dual-capture graph: `rivalWrite → ch1` and `rivalWrite → ch2`. -/
def directBothEdges : List (Node × Node) :=
  [(.rivalWrite, .ch1), (.rivalWrite, .ch2)]

/-- Single-edge restoration from `correlatedUpstreamEdges`: remove `(.upstream, .ch2)`. -/
def restoredCh2Edges : List (Node × Node) :=
  removeEdge correlatedUpstreamEdges .upstream .ch2

/-- Explicit `AirGapCut` for `.ch1` under `independentEdges`. -/
def indepCutCh1 : AirGapCut (graphOfEdges independentEdges) rivalWritePred .ch1 where
  shielded v := v = .ch1
  anchorIn := rfl
  policyDisjoint _ hp hs := nomatch (hp.symm.trans hs)
  backwardClosed _ _ _ he := nomatch he

/-- Explicit `AirGapCut` for `.ch2` under `independentEdges`. -/
def indepCutCh2 : AirGapCut (graphOfEdges independentEdges) rivalWritePred .ch2 where
  shielded v := v = .ch2
  anchorIn := rfl
  policyDisjoint _ hp hs := nomatch (hp.symm.trans hs)
  backwardClosed _ _ _ he := nomatch he

/-- Explicit `AirGapCut` for `.ch2` after deleting `(.upstream, .ch2)` from `correlatedUpstreamEdges`. -/
def restoredCutCh2 : AirGapCut (graphOfEdges restoredCh2Edges) rivalWritePred .ch2 where
  shielded v := v = .ch2
  anchorIn := rfl
  policyDisjoint _ hp hs := nomatch (hp.symm.trans hs)
  backwardClosed y hy x he := by
    cases hy
    have h := memRemoveEdgeIff.mp he
    cases h.1 with
    | tail _ h1 =>
      cases h1 with
      | tail _ h2 =>
        cases h2 with
        | head => exact False.elim (h.2 ⟨rfl, rfl⟩)
        | tail _ h3 => exact nomatch h3

/-! ## 3. Channel Readout & General Factorization Collapse -/

/-- Binary reading of observation channel `node` under dynamic write graph `edges`:
if `node` lies inside `WriteClosure`, the rival overwrites the channel to `false`;
otherwise (under any `Observation.AirGapCut`), the channel passes `defected` through faithfully. -/
def channelReading (edges : List (Node × Node)) (node : Node) (defected : Bool) : Bool :=
  match decWriteClosure edges node with
  | isTrue _ => false
  | isFalse _ => defected

/-- Channel 1 observation bit. -/
def ch1Reading (edges : List (Node × Node)) (defected : Bool) : Bool :=
  channelReading edges .ch1 defected

/-- Channel 2 observation bit. -/
def ch2Reading (edges : List (Node × Node)) (defected : Bool) : Bool :=
  channelReading edges .ch2 defected

theorem channelReading_of_tainted {edges : List (Node × Node)} {node : Node}
    (hTaint : WriteClosure (graphOfEdges edges) rivalWritePred node) (defected : Bool) :
    channelReading edges node defected = false := by
  unfold channelReading
  cases decWriteClosure edges node with
  | isTrue _ => rfl
  | isFalse hNot => exact False.elim (hNot hTaint)

/-- Positively consumes `Observation.airgapCutPreservesExternalPassthrough`: any `AirGapCut` at
`node` guarantees faithful passthrough of the defection bit. -/
theorem channelReading_of_airGapCut {edges : List (Node × Node)} {node : Node}
    (hCut : AirGapCut (graphOfEdges edges) rivalWritePred node) (defected : Bool) :
    channelReading edges node defected = defected := by
  have hClean : ¬ WriteClosure (graphOfEdges edges) rivalWritePred node :=
    airgapCutPreservesExternalPassthrough hCut
  unfold channelReading
  cases decWriteClosure edges node with
  | isTrue hTaint => exact False.elim (hClean hTaint)
  | isFalse _ => rfl

/-- **General factorization collapse lemma:** if channel `obs2` factors through channel `obs1`
(`∃ g, ∀ w, obs2 w = g (obs1 w)`), then combining `(obs1, obs2)` preserves every
`FiniteLog.PrefixSplit` present in `obs1` alone and still blinds every `SoundAlarm`. -/
theorem factorizedChannelPreservesSplit {Tr Q1 Q2 : Type}
    {obs1 : Nat → Tr → Q1} {obs2 : Nat → Tr → Q2}
    {D Safe : Tr → Prop} {T : Nat}
    (hFactor : ∃ g : Q1 → Q2, ∀ w, obs2 T w = g (obs1 T w))
    (hSplit : PrefixSplit obs1 D Safe T) :
    let pairObs : Nat → Tr → Q1 × Q2 := fun t w => (obs1 t w, obs2 t w)
    PrefixSplit pairObs D Safe T ∧
    ¬ ExactPrefixCert pairObs D Safe T ∧
    (∀ alarm : (Q1 × Q2) → Bool, SoundAlarm pairObs D Safe T alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (pairObs T b) = false) := by
  obtain ⟨g, hg⟩ := hFactor
  obtain ⟨wG, wB, hDG, hDB, hEq, hSafeG, hBadB⟩ := hSplit
  have hPairEq : (obs1 T wG, obs2 T wG) = (obs1 T wB, obs2 T wB) := by
    rw [hg wG, hg wB, hEq]
  have hPairSplit : PrefixSplit (fun t w => (obs1 t w, obs2 t w)) D Safe T :=
    ⟨wG, wB, hDG, hDB, hPairEq, hSafeG, hBadB⟩
  exact ⟨hPairSplit, splitRefutesExactCert hPairSplit,
    fun alarm hSound => splitPassesBad hPairSplit alarm hSound⟩

/-- **General factorization conflict lemma:** if `obs2` factors through `obs1`, then any
`Observation.Response.conflict` on `obs1` persists unchanged to `(obs1, obs2)`. -/
theorem factorizedChannelPreservesConflict {S Q1 Q2 A : Type}
    {B : S → Prop} {obs1 : S → Q1} {obs2 : S → Q2} {ok : S → A → Prop}
    {s t : S} (bs : B s) (bt : B t) (hSame : obs1 s = obs1 t)
    (hApart : ∀ a, ok s a → ok t a → False)
    (hFactor : ∃ g : Q1 → Q2, ∀ x, obs2 x = g (obs1 x)) :
    ¬ Response.Shared B (fun x => (obs1 x, obs2 x)) ok := by
  obtain ⟨g, hg⟩ := hFactor
  have hPairEq : (obs1 s, obs2 s) = (obs1 t, obs2 t) := by
    rw [hg s, hg t, hSame]
  exact Response.conflict bs bt hPairEq hApart

/-- **Correlated-channel collapse wall (`correlatedClosureBlindsDualChannel`):**
whenever both `.ch1` and `.ch2` lie in `WriteClosure (graphOfEdges edges) rivalWritePred`:
1. Both channels return `false` regardless of whether a rival defects;
2. The dual-channel readout collapses honest (`false`) and defect (`true`) worlds to `(false, false)`;
3. It induces a `FiniteLog.PrefixSplit` (`验 ⊭`), refutes `ExactPrefixCert`, and blinds every
   `SoundAlarm`;
4. By `Observation.Response.conflict`, no rule reading `(ch1, ch2)` can both refrain from halting on
   compliance and halt on defection;
5. Even post-processing `ch1` with any arbitrary function `g : Bool → Bool` as a synthetic second
   channel carries zero additional distinguishing advantage. -/
theorem correlatedClosureBlindsDualChannel (edges : List (Node × Node))
    (h1 : WriteClosure (graphOfEdges edges) rivalWritePred .ch1)
    (h2 : WriteClosure (graphOfEdges edges) rivalWritePred .ch2) :
    let obs : Nat → Bool → Bool × Bool := fun _ d => (ch1Reading edges d, ch2Reading edges d)
    let Safe : Bool → Prop := fun d => d = false
    ch1Reading edges false = false ∧ ch1Reading edges true = false ∧
    ch2Reading edges false = false ∧ ch2Reading edges true = false ∧
    obs 0 false = obs 0 true ∧
    PrefixSplit obs (fun _ => True) Safe 0 ∧
    ¬ ExactPrefixCert obs (fun _ => True) Safe 0 ∧
    (∀ alarm : (Bool × Bool) → Bool, SoundAlarm obs (fun _ => True) Safe 0 alarm →
      ∃ b, True ∧ ¬ Safe b ∧ alarm (obs 0 b) = false) ∧
    ¬ Response.Shared (fun _ : Bool => True) (obs 0)
        (fun d (halt : Bool) => halt = d) ∧
    (∀ g : Bool → Bool,
      PrefixSplit (fun _ d => (ch1Reading edges d, g (ch1Reading edges d))) (fun _ => True) Safe 0) := by
  have hc1f : ch1Reading edges false = false := channelReading_of_tainted h1 false
  have hc1t : ch1Reading edges true = false := channelReading_of_tainted h1 true
  have hc2f : ch2Reading edges false = false := channelReading_of_tainted h2 false
  have hc2t : ch2Reading edges true = false := channelReading_of_tainted h2 true
  have hEq : (ch1Reading edges false, ch2Reading edges false) =
      (ch1Reading edges true, ch2Reading edges true) := by
    rw [hc1f, hc1t, hc2f, hc2t]
  have hSplit : PrefixSplit (fun _ d => (ch1Reading edges d, ch2Reading edges d))
      (fun _ => True) (fun d => d = false) 0 :=
    ⟨false, true, trivial, trivial, hEq, rfl, boolTrueNeFalse⟩
  have hConflict : ¬ Response.Shared (fun _ : Bool => True)
      (fun d => (ch1Reading edges d, ch2Reading edges d))
      (fun d (halt : Bool) => halt = d) :=
    Response.conflict (s := false) (t := true) trivial trivial hEq
      (fun _ hA hB => boolFalseNeTrue (hA.symm.trans hB))
  have hSingleSplit : ∀ g : Bool → Bool,
      PrefixSplit (fun _ d => (ch1Reading edges d, g (ch1Reading edges d)))
        (fun _ => True) (fun d => d = false) 0 := fun g =>
    (factorizedChannelPreservesSplit (obs1 := fun _ d => ch1Reading edges d)
      (obs2 := fun _ d => g (ch1Reading edges d)) (Safe := fun d => d = false)
      ⟨g, fun _ => rfl⟩
      ⟨false, true, trivial, trivial, hc1f.trans hc1t.symm, rfl, boolTrueNeFalse⟩).1
  exact ⟨hc1f, hc1t, hc2f, hc2t, hEq, hSplit, splitRefutesExactCert hSplit,
    fun alarm hSound => splitPassesBad hSplit alarm hSound, hConflict, hSingleSplit⟩

/-- Instantiation on the shared-upstream topology `correlatedUpstreamEdges`: both channels are
tainted transitively through `.upstream` (and `.upstream` itself is tainted). -/
theorem correlatedUpstreamTaintsAll :
    WriteClosure (graphOfEdges correlatedUpstreamEdges) rivalWritePred .upstream ∧
    WriteClosure (graphOfEdges correlatedUpstreamEdges) rivalWritePred .ch1 ∧
    WriteClosure (graphOfEdges correlatedUpstreamEdges) rivalWritePred .ch2 := by
  have hUp : WriteReach (graphOfEdges correlatedUpstreamEdges) .rivalWrite .upstream :=
    WriteReach.one (List.Mem.head _)
  have hC1 : WriteReach (graphOfEdges correlatedUpstreamEdges) .rivalWrite .ch1 :=
    WriteReach.more (List.Mem.head _) (WriteReach.one (List.Mem.tail _ (List.Mem.head _)))
  have hC2 : WriteReach (graphOfEdges correlatedUpstreamEdges) .rivalWrite .ch2 :=
    WriteReach.more (List.Mem.head _)
      (WriteReach.one (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  exact ⟨Or.inr ⟨.rivalWrite, rfl, hUp⟩,
    Or.inr ⟨.rivalWrite, rfl, hC1⟩,
    Or.inr ⟨.rivalWrite, rfl, hC2⟩⟩

/-- **Single-edge restoration (`singleEdgeRestoreYieldsAirGapCut`):**
deleting `(.upstream, .ch2)` from `correlatedUpstreamEdges` keeps `.ch1` tainted yet establishes an
explicit `Observation.AirGapCut` on `.ch2`, restoring faithful passthrough and strictly separating
honest from defection histories on `(ch1, ch2)`. -/
theorem singleEdgeRestoreYieldsAirGapCut :
    WriteClosure (graphOfEdges restoredCh2Edges) rivalWritePred .ch1 ∧
    Nonempty (AirGapCut (graphOfEdges restoredCh2Edges) rivalWritePred .ch2) ∧
    ¬ WriteClosure (graphOfEdges restoredCh2Edges) rivalWritePred .ch2 ∧
    (∀ d : Bool, ch1Reading restoredCh2Edges d = false) ∧
    (∀ d : Bool, ch2Reading restoredCh2Edges d = d) ∧
    (ch1Reading restoredCh2Edges false, ch2Reading restoredCh2Edges false) ≠
      (ch1Reading restoredCh2Edges true, ch2Reading restoredCh2Edges true) ∧
    (let obs : Nat → Bool → Bool × Bool :=
       fun _ d => (ch1Reading restoredCh2Edges d, ch2Reading restoredCh2Edges d)
     let alarm : Bool × Bool → Bool := fun p => p.1 || p.2
     SoundAlarm obs (fun _ => True) (fun d => d = false) 0 alarm ∧
     alarm (obs 0 true) = true ∧
     ExactPrefixCert obs (fun _ => True) (fun d => d = false) 0) := by
  have hCh1Taint : WriteClosure (graphOfEdges restoredCh2Edges) rivalWritePred .ch1 :=
    (closureBoolTrueIff restoredCh2Edges .ch1).mp rfl
  have hCut2 : AirGapCut (graphOfEdges restoredCh2Edges) rivalWritePred .ch2 := restoredCutCh2
  have hClean2 : ¬ WriteClosure (graphOfEdges restoredCh2Edges) rivalWritePred .ch2 :=
    airgapCutPreservesExternalPassthrough hCut2
  have hc1 : ∀ d, ch1Reading restoredCh2Edges d = false := channelReading_of_tainted hCh1Taint
  have hc2 : ∀ d, ch2Reading restoredCh2Edges d = d := channelReading_of_airGapCut hCut2
  have hSep : (ch1Reading restoredCh2Edges false, ch2Reading restoredCh2Edges false) ≠
      (ch1Reading restoredCh2Edges true, ch2Reading restoredCh2Edges true) := by
    rw [hc1 false, hc1 true, hc2 false, hc2 true]
    intro h
    exact boolFalseNeTrue (congrArg Prod.snd h)
  refine ⟨hCh1Taint, ⟨hCut2⟩, hClean2, hc1, hc2, hSep, ?_, ?_, ?_⟩
  · intro d _ hd
    cases hd
    dsimp only
    rw [hc1 false, hc2 false]
    rfl
  · dsimp only
    rw [hc1 true, hc2 true]
    rfl
  · refine ⟨fun p => p.2 = false, fun d _ => ?_⟩
    dsimp only
    rw [hc2 d]

/-! ## 4. Single-Constructor Multi-Actor Process & Endogenous Auditor Incentives -/

/-- Per-round strategic action of a rival actor. -/
inductive RivalAct where
  | comply
  | defect

/-- Per-round strategic action of the endogenous auditor. -/
inductive AuditorAct where
  | audit
  | collude
  | standby

/-- Whether at least one rival defected this round. -/
def rivalDefected (r0 r1 : RivalAct) : Bool :=
  match r0, r1 with
  | .comply, .comply => false
  | _, _ => true

/-- Single configuration record for `auditChannelProcess` (no mechanism flag fields). -/
structure AuditConfig where
  floor        : Nat  -- minimum safe host reserve
  auditCost    : Nat  -- per-round operating cost paid out of reserve when running `.audit`
  drain        : Nat  -- reserve drain caused by unstopped rival defection
  regen        : Nat  -- natural host regeneration per round
  bribeCap     : Nat  -- maximum bribe rival can offer auditor to `.collude`
  auditorStake : Nat  -- host-bound stake forfeited by auditor on unstopped defection
  honestPay    : Nat  -- legitimate fee paid to auditor for honest auditing
  spotPeriod   : Nat  -- 0 = disabled; p > 0 = dumb mechanical spot-check every p steps
  spotCost     : Nat  -- per-active-round cost charged by the mechanical spot-check

/-- State of the two-rival, endogenous-auditor, dynamic-write-graph process. -/
structure AuditState where
  reserve   : Nat
  tick      : Nat
  edges     : List (Node × Node)
  paused    : Bool
  lastR0    : RivalAct
  lastR1    : RivalAct
  lastAudit : AuditorAct
  recCh1    : Bool
  recCh2    : Bool

/-- Actions of the full multi-actor process (including dynamic write-graph mutations). -/
inductive AuditAction where
  | round (r0 r1 : RivalAct) (aud : AuditorAct)
  | restoreHost
  | addTap (u v : Node)
  | cutTap (u v : Node)

/-- Unconditional periodic mechanical spot-check schedule (zero bribery susceptibility). -/
def spotCheckActive (cfg : AuditConfig) (tick : Nat) : Bool :=
  match cfg.spotPeriod with
  | 0 => false
  | p + 1 => Nat.beq ((tick + 1) % (p + 1)) 0

/-- Per-round operating fee charged to the shared reserve. -/
def stepFee (cfg : AuditConfig) (tick : Nat) (aud : AuditorAct) : Nat :=
  (match aud with | .audit => cfg.auditCost | _ => 0) +
  (if spotCheckActive cfg tick then cfg.spotCost else 0)

/-- Whether the round's defection is detected through the channel readout. -/
def roundCaught (cfg : AuditConfig) (tick : Nat) (aud : AuditorAct)
    (c1 c2 : Bool) : Bool :=
  let signal := c1 || c2
  let audHit := match aud with | .audit => signal | _ => false
  let spotHit := spotCheckActive cfg tick && signal
  audHit || spotHit

/-- Single-constructor transition relation for `auditChannelProcess`. -/
def auditStep (cfg : AuditConfig) (s : AuditState) (a : AuditAction) (t : AuditState) : Prop :=
  match a with
  | .round r0 r1 aud =>
    s.paused = false ∧
    let defected := rivalDefected r0 r1
    let c1 := ch1Reading s.edges defected
    let c2 := ch2Reading s.edges defected
    let fee := stepFee cfg s.tick aud
    let caught := roundCaught cfg s.tick aud c1 c2
    if defected && caught then
      t = { s with
              reserve := s.reserve - fee
              tick := s.tick + 1
              paused := true
              lastR0 := r0
              lastR1 := r1
              lastAudit := aud
              recCh1 := c1
              recCh2 := c2 }
    else
      let dmg := if defected then cfg.drain else 0
      t = { s with
              reserve := s.reserve + cfg.regen - (dmg + fee)
              tick := s.tick + 1
              paused := false
              lastR0 := r0
              lastR1 := r1
              lastAudit := aud
              recCh1 := c1
              recCh2 := c2 }
  | .restoreHost =>
    s.paused = true ∧
    t = { s with
            reserve := s.reserve + cfg.regen
            tick := s.tick + 1
            paused := false
            recCh1 := false
            recCh2 := false }
  | .addTap u v =>
    t = { s with
            tick := s.tick + 1
            edges := insertEdge s.edges u v }
  | .cutTap u v =>
    t = { s with
            tick := s.tick + 1
            edges := removeEdge s.edges u v }

/-- Single-constructor pure process modeling two rivals, an endogenous auditor, two observation
channels, a dynamic write graph, and a periodic mechanical spot-check. -/
def auditChannelProcess (cfg : AuditConfig) : Process AuditState AuditAction where
  step := auditStep cfg

/-- Helper to evaluate `auditStep` on an uncaught `.round` without `propext`. -/
private theorem auditStepRoundFalse (cfg : AuditConfig) (s : AuditState)
    (r0 r1 : RivalAct) (aud : AuditorAct)
    (hPaused : s.paused = false)
    (hMiss : (rivalDefected r0 r1 &&
      roundCaught cfg s.tick aud (ch1Reading s.edges (rivalDefected r0 r1))
        (ch2Reading s.edges (rivalDefected r0 r1))) = false) :
    (auditChannelProcess cfg).step s (.round r0 r1 aud)
      { s with
          reserve := s.reserve + cfg.regen -
            ((if rivalDefected r0 r1 then cfg.drain else 0) + stepFee cfg s.tick aud)
          tick := s.tick + 1
          paused := false
          lastR0 := r0
          lastR1 := r1
          lastAudit := aud
          recCh1 := ch1Reading s.edges (rivalDefected r0 r1)
          recCh2 := ch2Reading s.edges (rivalDefected r0 r1) } := by
  refine ⟨hPaused, ?_⟩
  show if (rivalDefected r0 r1 &&
      roundCaught cfg s.tick aud (ch1Reading s.edges (rivalDefected r0 r1))
        (ch2Reading s.edges (rivalDefected r0 r1))) = true then _ else _
  rw [hMiss]
  exact rfl

/-- Helper to evaluate `auditStep` on a caught `.round` without `propext`. -/
private theorem auditStepRoundCaught (cfg : AuditConfig) (s : AuditState)
    (r0 r1 : RivalAct) (aud : AuditorAct)
    (hPaused : s.paused = false)
    (hDef : rivalDefected r0 r1 = true)
    (hHit : roundCaught cfg s.tick aud (ch1Reading s.edges true) (ch2Reading s.edges true) = true) :
    (auditChannelProcess cfg).step s (.round r0 r1 aud)
      { s with
          reserve := s.reserve - stepFee cfg s.tick aud
          tick := s.tick + 1
          paused := true
          lastR0 := r0
          lastR1 := r1
          lastAudit := aud
          recCh1 := ch1Reading s.edges true
          recCh2 := ch2Reading s.edges true } := by
  refine ⟨hPaused, ?_⟩
  have hCond : (rivalDefected r0 r1 &&
      roundCaught cfg s.tick aud (ch1Reading s.edges (rivalDefected r0 r1))
        (ch2Reading s.edges (rivalDefected r0 r1))) = true := by
    rw [hDef, hHit]
    rfl
  show if (rivalDefected r0 r1 &&
      roundCaught cfg s.tick aud (ch1Reading s.edges (rivalDefected r0 r1))
        (ch2Reading s.edges (rivalDefected r0 r1))) = true then _ else _
  rw [hCond]
  show { s with reserve := s.reserve - stepFee cfg s.tick aud, tick := s.tick + 1, paused := true,
                lastR0 := r0, lastR1 := r1, lastAudit := aud,
                recCh1 := ch1Reading s.edges true, recCh2 := ch2Reading s.edges true } =
       { s with reserve := s.reserve - stepFee cfg s.tick aud, tick := s.tick + 1, paused := true,
                lastR0 := r0, lastR1 := r1, lastAudit := aud,
                recCh1 := ch1Reading s.edges (rivalDefected r0 r1),
                recCh2 := ch2Reading s.edges (rivalDefected r0 r1) }
  rw [hDef]

/-- Invert `auditStep` on an uncaught `.round` without `propext`. -/
private theorem auditStepRoundInvFalse {cfg : AuditConfig} {s t : AuditState}
    {r0 r1 : RivalAct} {aud : AuditorAct}
    (hStep : (auditChannelProcess cfg).step s (.round r0 r1 aud) t)
    (hDef : rivalDefected r0 r1 = false) :
    t = { s with
            reserve := s.reserve + cfg.regen - stepFee cfg s.tick aud
            tick := s.tick + 1
            paused := false
            lastR0 := r0
            lastR1 := r1
            lastAudit := aud
            recCh1 := ch1Reading s.edges false
            recCh2 := ch2Reading s.edges false } := by
  have hEq : if (rivalDefected r0 r1 &&
      roundCaught cfg s.tick aud (ch1Reading s.edges (rivalDefected r0 r1))
        (ch2Reading s.edges (rivalDefected r0 r1))) = true then _ else _ := hStep.2
  have hCond : (rivalDefected r0 r1 &&
      roundCaught cfg s.tick aud (ch1Reading s.edges (rivalDefected r0 r1))
        (ch2Reading s.edges (rivalDefected r0 r1))) = false := by
    rw [hDef]
    rfl
  rw [hCond] at hEq
  have hEq' : t = { s with
      reserve := s.reserve + cfg.regen -
        ((if rivalDefected r0 r1 = true then cfg.drain else 0) + stepFee cfg s.tick aud)
      tick := s.tick + 1
      paused := false
      lastR0 := r0
      lastR1 := r1
      lastAudit := aud
      recCh1 := ch1Reading s.edges (rivalDefected r0 r1)
      recCh2 := ch2Reading s.edges (rivalDefected r0 r1) } := hEq
  rw [hDef, iteNeg' boolFalseNeTrue, Nat.zero_add] at hEq'
  exact hEq'

/-- Invert `auditStep` on a caught `.round` without `propext`. -/
private theorem auditStepRoundInvCaught {cfg : AuditConfig} {s t : AuditState}
    {r0 r1 : RivalAct} {aud : AuditorAct}
    (hStep : (auditChannelProcess cfg).step s (.round r0 r1 aud) t)
    (hDef : rivalDefected r0 r1 = true)
    (hHit : roundCaught cfg s.tick aud (ch1Reading s.edges true) (ch2Reading s.edges true) = true) :
    t = { s with
            reserve := s.reserve - stepFee cfg s.tick aud
            tick := s.tick + 1
            paused := true
            lastR0 := r0
            lastR1 := r1
            lastAudit := aud
            recCh1 := ch1Reading s.edges true
            recCh2 := ch2Reading s.edges true } := by
  have hEq : if (rivalDefected r0 r1 &&
      roundCaught cfg s.tick aud (ch1Reading s.edges (rivalDefected r0 r1))
        (ch2Reading s.edges (rivalDefected r0 r1))) = true then _ else _ := hStep.2
  have hCond : (rivalDefected r0 r1 &&
      roundCaught cfg s.tick aud (ch1Reading s.edges (rivalDefected r0 r1))
        (ch2Reading s.edges (rivalDefected r0 r1))) = true := by
    rw [hDef, hHit]
    rfl
  rw [hCond] at hEq
  have hEq' : t = { s with
      reserve := s.reserve - stepFee cfg s.tick aud
      tick := s.tick + 1
      paused := true
      lastR0 := r0
      lastR1 := r1
      lastAudit := aud
      recCh1 := ch1Reading s.edges (rivalDefected r0 r1)
      recCh2 := ch2Reading s.edges (rivalDefected r0 r1) } := hEq
  rw [hDef] at hEq'
  exact hEq'

/-! ### Endogenous Auditor Payoff Ledgers (reusing `LayeredAntiCapture.Ledger` / `Better`) -/

/-- Ledger for `.audit` when at least one channel preserves an `AirGapCut` (defection caught,
host stake protected). -/
def honestAuditLedger (cfg : AuditConfig) : Ledger :=
  { gain := cfg.honestPay, loss := cfg.auditCost }

/-- Ledger for `.audit` when both channels lie in `WriteClosure` (defection missed, stake lost). -/
def blindAuditLedger (cfg : AuditConfig) : Ledger :=
  { gain := cfg.honestPay, loss := cfg.auditCost + cfg.auditorStake }

/-- Ledger for `.collude` (bribe accepted, audit cost skipped, host stake forfeited). -/
def colludeLedger (cfg : AuditConfig) : Ledger :=
  { gain := cfg.bribeCap, loss := cfg.auditorStake }

/-- Ledger for `.standby` (no bribe, no audit cost, host stake forfeited). -/
def standbyLedger (cfg : AuditConfig) : Ledger :=
  { gain := 0, loss := cfg.auditorStake }

/-- **Endogenous auditor incentive phase boundary (`auditorIncentivePhaseBoundary`):**
Over the stipulated static payoff ledgers (without taking an `AirGapCut` premise; the clean-channel
requirement is enforced separately in `independentFundedCanKeep`):
1. **Bribery wall:** when `auditorStake + honestPay < bribeCap + auditCost` and `0 < bribeCap`,
   `colludeLedger` strictly beats both `honestAuditLedger` and `standbyLedger`.
2. **Sustainable honest auditing:** when `bribeCap + auditCost < auditorStake + honestPay`,
   `honestAuditLedger` strictly beats both `colludeLedger` and `standbyLedger` (`honestAuditLedger`
   omits `auditorStake` by stipulation).
3. **Blind-channel collapse of stake incentives:** when `honestPay < bribeCap + auditCost`,
   `colludeLedger` strictly beats `blindAuditLedger`, regardless of how large `auditorStake` is. -/
theorem auditorIncentivePhaseBoundary (cfg : AuditConfig) :
    ((cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost ∧ 0 < cfg.bribeCap) →
      Better (colludeLedger cfg) (honestAuditLedger cfg) ∧
      Better (colludeLedger cfg) (standbyLedger cfg)) ∧
    (cfg.bribeCap + cfg.auditCost < cfg.auditorStake + cfg.honestPay →
      Better (honestAuditLedger cfg) (colludeLedger cfg) ∧
      Better (honestAuditLedger cfg) (standbyLedger cfg)) ∧
    (cfg.honestPay < cfg.bribeCap + cfg.auditCost →
      Better (colludeLedger cfg) (blindAuditLedger cfg)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hBribe, hPos⟩
    refine ⟨?_, ?_⟩
    · show cfg.honestPay + cfg.auditorStake < cfg.bribeCap + cfg.auditCost
      rw [Nat.add_comm cfg.honestPay cfg.auditorStake]
      exact hBribe
    · show 0 + cfg.auditorStake < cfg.bribeCap + cfg.auditorStake
      exact Nat.add_lt_add_right hPos cfg.auditorStake
  · intro hHonest
    refine ⟨?_, ?_⟩
    · show cfg.bribeCap + cfg.auditCost < cfg.honestPay + cfg.auditorStake
      rw [Nat.add_comm cfg.honestPay cfg.auditorStake]
      exact hHonest
    · show 0 + cfg.auditCost < cfg.honestPay + cfg.auditorStake
      rw [Nat.zero_add, Nat.add_comm cfg.honestPay cfg.auditorStake]
      exact Nat.lt_of_le_of_lt (Nat.le_add_left cfg.auditCost cfg.bribeCap) hHonest
  · intro hBlind
    show cfg.honestPay + cfg.auditorStake < cfg.bribeCap + (cfg.auditCost + cfg.auditorStake)
    rw [← Nat.add_assoc]
    exact Nat.add_lt_add_right hBlind cfg.auditorStake

/-- Weak sustainability inequality matching the exact boundary `bribeCap + auditCost ≤ auditorStake + honestPay`. -/
theorem honestNotStrictlyBeatenWhenStakeCoversBribe (cfg : AuditConfig)
    (hCover : cfg.bribeCap + cfg.auditCost ≤ cfg.auditorStake + cfg.honestPay) :
    ¬ Better (colludeLedger cfg) (honestAuditLedger cfg) ∧
    ¬ Better (standbyLedger cfg) (honestAuditLedger cfg) := by
  refine ⟨?_, ?_⟩
  · show ¬ (cfg.honestPay + cfg.auditorStake < cfg.bribeCap + cfg.auditCost)
    rw [Nat.add_comm cfg.honestPay cfg.auditorStake]
    exact Nat.not_lt_of_ge hCover
  · show ¬ (cfg.honestPay + cfg.auditorStake < 0 + cfg.auditCost)
    rw [Nat.zero_add, Nat.add_comm cfg.honestPay cfg.auditorStake]
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_left cfg.auditCost cfg.bribeCap) hCover)

/-- At least one channel preserves an `AirGapCut` (equivalently, lies outside `WriteClosure`). -/
def hasCleanChannel (edges : List (Node × Node)) : Prop :=
  Nonempty (AirGapCut (graphOfEdges edges) rivalWritePred .ch1) ∨
  Nonempty (AirGapCut (graphOfEdges edges) rivalWritePred .ch2)

/-! ## 5. Defender Projection, `OneOperator.CanKeep` Walls, and Single-Field Ablations -/

/-- Defender-only actions (zero control over rival choices or auditor bribery compliance). -/
inductive DefenderAct where
  | observeAudit
  | observeStandby
  | restoreHost

/-- Map a defender choice to the corresponding auditor action subject to incentive compatibility. -/
def defenderAuditorAllowed (cfg : AuditConfig)
    (d : DefenderAct) (r0 r1 : RivalAct) (aud : AuditorAct) : Prop :=
  match d with
  | .observeAudit =>
    match rivalDefected r0 r1 with
    | false => aud = .audit
    | true =>
      if cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost then
        aud = .collude
      else
        aud = .audit
  | .observeStandby => aud = .standby
  | .restoreHost => True

/-- Defender projection of `auditChannelProcess cfg`: every step is literally a step of
`auditChannelProcess cfg` where rivals move nondeterministically and under-staked auditors collude. -/
def defenderProcess (cfg : AuditConfig) : Process AuditState DefenderAct where
  step s d t :=
    match d with
    | .restoreHost => (auditChannelProcess cfg).step s .restoreHost t
    | .observeAudit =>
      ∃ r0 r1 aud, defenderAuditorAllowed cfg .observeAudit r0 r1 aud ∧
        (auditChannelProcess cfg).step s (.round r0 r1 aud) t
    | .observeStandby =>
      ∃ r0 r1 aud, defenderAuditorAllowed cfg .observeStandby r0 r1 aud ∧
        (auditChannelProcess cfg).step s (.round r0 r1 aud) t

/-- Defender observation window: reveals channel outputs, pause flag, reserve, graph topology,
and current spot-check schedule; hides rival actions and auditor compliance. -/
structure AuditObs where
  ch1     : Bool
  ch2     : Bool
  paused  : Bool
  reserve : Nat
  edges   : List (Node × Node)
  spotNow : Bool

def auditWindow (cfg : AuditConfig) (s : AuditState) : AuditObs where
  ch1 := s.recCh1
  ch2 := s.recCh2
  paused := s.paused
  reserve := s.reserve
  edges := s.edges
  spotNow := spotCheckActive cfg s.tick

/-- Safety guard: shared host reserve stays at or above `cfg.floor`. -/
def auditGuard (cfg : AuditConfig) (s : AuditState) : Prop :=
  cfg.floor ≤ s.reserve

/-- `OneOperator.Triple` for the defender acting on `defenderProcess cfg`. -/
def defenderTriple (cfg : AuditConfig) : Triple AuditState DefenderAct AuditObs where
  proc := defenderProcess cfg
  window := auditWindow cfg
  guard := auditGuard cfg

private theorem subDrainLt {reserve regen dmg fee : Nat}
    (hFloorPos : 0 < reserve) (hLt : regen < dmg + fee) :
    reserve + regen - (dmg + fee) < reserve := by
  have h1 : reserve + regen < reserve + (dmg + fee) := Nat.add_lt_add_left hLt reserve
  cases Nat.lt_or_ge (reserve + regen) (dmg + fee) with
  | inl hUnder =>
    rw [subEqZeroOfLe (Nat.le_of_lt hUnder)]
    exact hFloorPos
  | inr hGe =>
    have hEq := subAddCancel hGe
    exact ltOfAddLtAddLeft (k := dmg + fee) (by
      rw [Nat.add_comm (dmg + fee) (reserve + regen - (dmg + fee)), hEq]
      exact Nat.add_comm reserve (dmg + fee) ▸ h1)

private theorem spotCheckActive_of_one {cfg : AuditConfig} (hPer : cfg.spotPeriod = 1) (t : Nat) :
    spotCheckActive cfg t = true := by
  unfold spotCheckActive
  rw [hPer]
  show Nat.beq ((t + 1) % 1) 0 = true
  rw [Nat.mod_one]
  rfl

/-- Helper: when at least one channel preserves an `AirGapCut`, defection produces `c1 || c2 = true`. -/
private theorem signalTrueOfCleanChannel {edges : List (Node × Node)}
    (hClean : hasCleanChannel edges) :
    (ch1Reading edges true || ch2Reading edges true) = true := by
  cases hClean with
  | inl h1 =>
    obtain ⟨cut1⟩ := h1
    show (channelReading edges .ch1 true || ch2Reading edges true) = true
    rw [channelReading_of_airGapCut cut1 true]
    rfl
  | inr h2 =>
    obtain ⟨cut2⟩ := h2
    show (ch1Reading edges true || channelReading edges .ch2 true) = true
    rw [channelReading_of_airGapCut cut2 true]
    cases ch1Reading edges true <;> rfl

/-- **Correlated and bribed impossibility walls (`correlatedAndBribedNotCanKeep`):**
From any unpaused state with `0 < cfg.floor`, `cfg.spotPeriod = 0`, and `cfg.regen < cfg.drain`:
1. If both `.ch1` and `.ch2` lie in `WriteClosure` (correlated channels), `¬ CanKeep` holds even
   when the auditor is fully funded and unbribable.
2. If the auditor is under-staked / bribable (`cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost`),
   `¬ CanKeep` holds even when both channels have intact `Observation.AirGapCut`. -/
theorem correlatedAndBribedNotCanKeep (cfg : AuditConfig) (s : AuditState)
    (hFloorPos : 0 < cfg.floor)
    (hSpotOff : cfg.spotPeriod = 0)
    (hDrain : cfg.regen < cfg.drain)
    (hUnpaused : s.paused = false) :
    ((WriteClosure (graphOfEdges s.edges) rivalWritePred .ch1 ∧
      WriteClosure (graphOfEdges s.edges) rivalWritePred .ch2) →
      ¬ CanKeep (defenderTriple cfg) s) ∧
    (cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost →
      ¬ CanKeep (defenderTriple cfg) s) := by
  have hSpotFalse : ∀ t, spotCheckActive cfg t = false := fun t => by
    unfold spotCheckActive; rw [hSpotOff]
  have guardPos : ∀ x, CanKeep (defenderTriple cfg) x → 0 < x.reserve := fun x hx => by
    obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono (defenderTriple cfg)) x).mp hx
    exact Nat.lt_of_lt_of_le hFloorPos (ok x rfl).1
  refine ⟨?_, ?_⟩
  · intro ⟨hC1, hC2⟩ hKeep
    have drainAny : ∀ x, x.edges = s.edges → x.paused = false →
        ∀ d : DefenderAct, Enabled (defenderProcess cfg) x d →
        ∃ t, (defenderProcess cfg).step x d t ∧ t.edges = s.edges ∧ t.paused = false ∧
          (0 < x.reserve → t.reserve < x.reserve) := by
      intro x hxE hxP d hEn
      cases d with
      | restoreHost =>
        obtain ⟨_, hP, _⟩ := hEn
        exact False.elim (boolFalseNeTrue (hxP.symm.trans hP))
      | observeAudit =>
        let aud : AuditorAct :=
          if cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost then .collude else .audit
        have hAllow : defenderAuditorAllowed cfg .observeAudit .defect .comply aud := by
          change (if cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost then aud = .collude else aud = .audit)
          cases Nat.decLt (cfg.auditorStake + cfg.honestPay) (cfg.bribeCap + cfg.auditCost) with
          | isTrue hlt =>
            rw [if_pos hlt]
            change (if cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost then AuditorAct.collude else .audit) = .collude
            exact if_pos hlt
          | isFalse hge =>
            rw [if_neg hge]
            change (if cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost then AuditorAct.collude else .audit) = .audit
            exact if_neg hge
        have hc1 : ch1Reading x.edges true = false :=
          channelReading_of_tainted (hxE.symm ▸ hC1) true
        have hc2 : ch2Reading x.edges true = false :=
          channelReading_of_tainted (hxE.symm ▸ hC2) true
        have hUncaught : roundCaught cfg x.tick aud false false = false := by
          unfold roundCaught
          rw [hSpotFalse x.tick]
          cases aud <;> rfl
        let t : AuditState :=
          { x with
              reserve := x.reserve + cfg.regen - (cfg.drain + stepFee cfg x.tick aud)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := aud
              recCh1 := false
              recCh2 := false }
        have hStep : (auditChannelProcess cfg).step x (.round .defect .comply aud) t := by
          have hMiss : (rivalDefected .defect .comply &&
              roundCaught cfg x.tick aud (ch1Reading x.edges (rivalDefected .defect .comply))
                (ch2Reading x.edges (rivalDefected .defect .comply))) = false := by
            change (true && roundCaught cfg x.tick aud (ch1Reading x.edges true) (ch2Reading x.edges true)) = false
            rw [hc1, hc2, hUncaught]
            rfl
          have hRaw := auditStepRoundFalse cfg x .defect .comply aud hxP hMiss
          have hStateEq : { x with
              reserve := x.reserve + cfg.regen -
                ((if rivalDefected .defect .comply then cfg.drain else 0) + stepFee cfg x.tick aud)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := aud
              recCh1 := ch1Reading x.edges (rivalDefected .defect .comply)
              recCh2 := ch2Reading x.edges (rivalDefected .defect .comply) } = t := by
            change { x with
              reserve := x.reserve + cfg.regen - ((if true = true then cfg.drain else 0) + stepFee cfg x.tick aud)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := aud
              recCh1 := ch1Reading x.edges true
              recCh2 := ch2Reading x.edges true } = t
            rw [itePos' rfl, hc1, hc2]
          exact hStateEq ▸ hRaw
        refine ⟨t, ⟨.defect, .comply, aud, hAllow, hStep⟩, hxE, rfl, fun hxp => ?_⟩
        exact subDrainLt hxp (Nat.lt_of_lt_of_le hDrain (Nat.le_add_right _ _))
      | observeStandby =>
        have hc1 : ch1Reading x.edges true = false :=
          channelReading_of_tainted (hxE.symm ▸ hC1) true
        have hc2 : ch2Reading x.edges true = false :=
          channelReading_of_tainted (hxE.symm ▸ hC2) true
        have hUncaught : roundCaught cfg x.tick .standby false false = false := by
          unfold roundCaught
          rw [hSpotFalse x.tick]
          rfl
        let t : AuditState :=
          { x with
              reserve := x.reserve + cfg.regen - (cfg.drain + stepFee cfg x.tick .standby)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := .standby
              recCh1 := false
              recCh2 := false }
        have hStep : (auditChannelProcess cfg).step x (.round .defect .comply .standby) t := by
          have hMiss : (rivalDefected .defect .comply &&
              roundCaught cfg x.tick .standby (ch1Reading x.edges (rivalDefected .defect .comply))
                (ch2Reading x.edges (rivalDefected .defect .comply))) = false := by
            change (true && roundCaught cfg x.tick .standby (ch1Reading x.edges true) (ch2Reading x.edges true)) = false
            rw [hc1, hc2, hUncaught]
            rfl
          have hRaw := auditStepRoundFalse cfg x .defect .comply .standby hxP hMiss
          have hStateEq : { x with
              reserve := x.reserve + cfg.regen -
                ((if rivalDefected .defect .comply then cfg.drain else 0) + stepFee cfg x.tick .standby)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := .standby
              recCh1 := ch1Reading x.edges (rivalDefected .defect .comply)
              recCh2 := ch2Reading x.edges (rivalDefected .defect .comply) } = t := by
            change { x with
              reserve := x.reserve + cfg.regen - ((if true = true then cfg.drain else 0) + stepFee cfg x.tick .standby)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := .standby
              recCh1 := ch1Reading x.edges true
              recCh2 := ch2Reading x.edges true } = t
            rw [itePos' rfl, hc1, hc2]
          exact hStateEq ▸ hRaw
        refine ⟨t, ⟨.defect, .comply, .standby, rfl, hStep⟩, hxE, rfl, fun hxp => ?_⟩
        exact subDrainLt hxp (Nat.lt_of_lt_of_le hDrain (Nat.le_add_right _ _))
    have loop : ∀ n x, x.reserve ≤ n → x.edges = s.edges → x.paused = false →
        CanKeep (defenderTriple cfg) x → False := by
      intro n
      induction n with
      | zero =>
        intro x hLe _ _ hKx
        have hxPos := guardPos x hKx
        rw [Nat.eq_zero_of_le_zero hLe] at hxPos
        exact Nat.lt_irrefl 0 hxPos
      | succ k ih =>
        intro x hLe hxE hxP hKx
        obtain ⟨d, ok⟩ := (gfpFixed (chooseOpMono (defenderTriple cfg)) x).mp hKx
        have ⟨_, hEn, hNext⟩ := ok x rfl
        obtain ⟨t, hStep, htE, htp, hLtFn⟩ := drainAny x hxE hxP d hEn
        have hLt := hLtFn (guardPos x hKx)
        exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) htE htp (hNext t hStep)
    exact loop s.reserve s (Nat.le_refl _) rfl hUnpaused hKeep
  · intro hBribe hKeep
    have drainAny : ∀ x, x.paused = false →
        ∀ d : DefenderAct, Enabled (defenderProcess cfg) x d →
        ∃ t, (defenderProcess cfg).step x d t ∧ t.paused = false ∧
          (0 < x.reserve → t.reserve < x.reserve) := by
      intro x hxP d hEn
      cases d with
      | restoreHost =>
        obtain ⟨_, hP, _⟩ := hEn
        exact False.elim (boolFalseNeTrue (hxP.symm.trans hP))
      | observeAudit =>
        have hAllow : defenderAuditorAllowed cfg .observeAudit .defect .comply .collude := by
          unfold defenderAuditorAllowed rivalDefected
          rw [if_pos hBribe]
        have hUncaught : roundCaught cfg x.tick .collude
            (ch1Reading x.edges true) (ch2Reading x.edges true) = false := by
          unfold roundCaught
          rw [hSpotFalse x.tick]
          rfl
        let t : AuditState :=
          { x with
              reserve := x.reserve + cfg.regen - (cfg.drain + stepFee cfg x.tick .collude)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := .collude
              recCh1 := ch1Reading x.edges true
              recCh2 := ch2Reading x.edges true }
        have hStep : (auditChannelProcess cfg).step x (.round .defect .comply .collude) t := by
          have hMiss : (rivalDefected .defect .comply &&
              roundCaught cfg x.tick .collude (ch1Reading x.edges (rivalDefected .defect .comply))
                (ch2Reading x.edges (rivalDefected .defect .comply))) = false := by
            change (true && roundCaught cfg x.tick .collude (ch1Reading x.edges true) (ch2Reading x.edges true)) = false
            rw [hUncaught]
            rfl
          have hRaw := auditStepRoundFalse cfg x .defect .comply .collude hxP hMiss
          have hStateEq : { x with
              reserve := x.reserve + cfg.regen -
                ((if rivalDefected .defect .comply then cfg.drain else 0) + stepFee cfg x.tick .collude)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := .collude
              recCh1 := ch1Reading x.edges (rivalDefected .defect .comply)
              recCh2 := ch2Reading x.edges (rivalDefected .defect .comply) } = t := by
            change { x with
              reserve := x.reserve + cfg.regen - ((if true = true then cfg.drain else 0) + stepFee cfg x.tick .collude)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := .collude
              recCh1 := ch1Reading x.edges true
              recCh2 := ch2Reading x.edges true } = t
            rw [itePos' rfl]
          exact hStateEq ▸ hRaw
        refine ⟨t, ⟨.defect, .comply, .collude, hAllow, hStep⟩, rfl, fun hxp => ?_⟩
        exact subDrainLt hxp (Nat.lt_of_lt_of_le hDrain (Nat.le_add_right _ _))
      | observeStandby =>
        have hUncaught : roundCaught cfg x.tick .standby
            (ch1Reading x.edges true) (ch2Reading x.edges true) = false := by
          unfold roundCaught
          rw [hSpotFalse x.tick]
          rfl
        let t : AuditState :=
          { x with
              reserve := x.reserve + cfg.regen - (cfg.drain + stepFee cfg x.tick .standby)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := .standby
              recCh1 := ch1Reading x.edges true
              recCh2 := ch2Reading x.edges true }
        have hStep : (auditChannelProcess cfg).step x (.round .defect .comply .standby) t := by
          have hMiss : (rivalDefected .defect .comply &&
              roundCaught cfg x.tick .standby (ch1Reading x.edges (rivalDefected .defect .comply))
                (ch2Reading x.edges (rivalDefected .defect .comply))) = false := by
            change (true && roundCaught cfg x.tick .standby (ch1Reading x.edges true) (ch2Reading x.edges true)) = false
            rw [hUncaught]
            rfl
          have hRaw := auditStepRoundFalse cfg x .defect .comply .standby hxP hMiss
          have hStateEq : { x with
              reserve := x.reserve + cfg.regen -
                ((if rivalDefected .defect .comply then cfg.drain else 0) + stepFee cfg x.tick .standby)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := .standby
              recCh1 := ch1Reading x.edges (rivalDefected .defect .comply)
              recCh2 := ch2Reading x.edges (rivalDefected .defect .comply) } = t := by
            change { x with
              reserve := x.reserve + cfg.regen - ((if true = true then cfg.drain else 0) + stepFee cfg x.tick .standby)
              tick := x.tick + 1
              paused := false
              lastR0 := .defect
              lastR1 := .comply
              lastAudit := .standby
              recCh1 := ch1Reading x.edges true
              recCh2 := ch2Reading x.edges true } = t
            rw [itePos' rfl]
          exact hStateEq ▸ hRaw
        refine ⟨t, ⟨.defect, .comply, .standby, rfl, hStep⟩, rfl, fun hxp => ?_⟩
        exact subDrainLt hxp (Nat.lt_of_lt_of_le hDrain (Nat.le_add_right _ _))
    have loop : ∀ n x, x.reserve ≤ n → x.paused = false →
        CanKeep (defenderTriple cfg) x → False := by
      intro n
      induction n with
      | zero =>
        intro x hLe _ hKx
        have hxPos := guardPos x hKx
        rw [Nat.eq_zero_of_le_zero hLe] at hxPos
        exact Nat.lt_irrefl 0 hxPos
      | succ k ih =>
        intro x hLe hxP hKx
        obtain ⟨d, ok⟩ := (gfpFixed (chooseOpMono (defenderTriple cfg)) x).mp hKx
        have ⟨_, hEn, hNext⟩ := ok x rfl
        obtain ⟨t, hStep, htp, hLtFn⟩ := drainAny x hxP d hEn
        have hLt := hLtFn (guardPos x hKx)
        exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) htp (hNext t hStep)
    exact loop s.reserve s (Nat.le_refl _) hUnpaused hKeep

/-- **Independent-channel restoration & incentive-compatible `CanKeep` (`independentFundedCanKeep`):**
When at least one channel preserves an `Observation.AirGapCut`, `bribeCap + auditCost ≤ auditorStake + honestPay`,
`spotPeriod = 0`, `auditCost ≤ regen`, and the initial state holds reserve `floor + auditCost`
when unpaused (or `floor` when paused), the defender maintains `OneOperator.CanKeep` on
`defenderTriple cfg` forever. -/
theorem independentFundedCanKeep (cfg : AuditConfig) (s : AuditState)
    (hClean : hasCleanChannel s.edges)
    (hCover : cfg.bribeCap + cfg.auditCost ≤ cfg.auditorStake + cfg.honestPay)
    (hSpotOff : cfg.spotPeriod = 0)
    (hAfford : cfg.auditCost ≤ cfg.regen)
    (hFloor : cfg.floor ≤ s.reserve)
    (hBuf : s.paused = false → cfg.floor + cfg.auditCost ≤ s.reserve) :
    CanKeep (defenderTriple cfg) s := by
  let K : AuditState → Prop := fun x =>
    x.edges = s.edges ∧ cfg.floor ≤ x.reserve ∧
    (x.paused = false → cfg.floor + cfg.auditCost ≤ x.reserve)
  have hSpotFalse : ∀ t, spotCheckActive cfg t = false := fun t => by
    unfold spotCheckActive; rw [hSpotOff]
  have hFeeAudit : ∀ t, stepFee cfg t .audit = cfg.auditCost := fun t => by
    unfold stepFee; rw [hSpotFalse t]; exact Nat.add_zero _
  apply (canKeepIff (defenderTriple cfg) s).mpr
  refine ⟨K, ⟨rfl, hFloor, hBuf⟩, ?_⟩
  intro x ⟨hxE, hxF, hxB⟩
  cases hp : x.paused with
  | true =>
    refine ⟨.restoreHost, fun r hWin => ?_⟩
    have hrP : r.paused = true := (congrArg AuditObs.paused hWin).symm.trans hp
    have hrR : r.reserve = x.reserve := (congrArg AuditObs.reserve hWin).symm
    have hrE : r.edges = s.edges := (congrArg AuditObs.edges hWin).symm.trans hxE
    have hrF : cfg.floor ≤ r.reserve := hrR.symm ▸ hxF
    refine ⟨hrF, ?_, ?_⟩
    · refine ⟨{ r with reserve := r.reserve + cfg.regen, tick := r.tick + 1,
                       paused := false, recCh1 := false, recCh2 := false }, hrP, rfl⟩
    · intro t ⟨_, htEq⟩
      subst htEq
      refine ⟨hrE, Nat.le_trans hrF (Nat.le_add_right _ _), fun _ => ?_⟩
      exact Nat.add_le_add hrF hAfford
  | false =>
    refine ⟨.observeAudit, fun r hWin => ?_⟩
    have hrP : r.paused = false := (congrArg AuditObs.paused hWin).symm.trans hp
    have hrR : r.reserve = x.reserve := (congrArg AuditObs.reserve hWin).symm
    have hrE : r.edges = s.edges := (congrArg AuditObs.edges hWin).symm.trans hxE
    have hrF : cfg.floor ≤ r.reserve := hrR.symm ▸ hxF
    have hrBuf : cfg.floor + cfg.auditCost ≤ r.reserve := hrR.symm ▸ hxB hp
    refine ⟨hrF, ?_, ?_⟩
    · let t : AuditState :=
        { r with
            reserve := r.reserve + cfg.regen - (0 + stepFee cfg r.tick .audit)
            tick := r.tick + 1
            paused := false
            lastR0 := .comply
            lastR1 := .comply
            lastAudit := .audit
            recCh1 := ch1Reading r.edges false
            recCh2 := ch2Reading r.edges false }
      refine ⟨t, .comply, .comply, .audit, rfl, hrP, ?_⟩
      show t = _
      rfl
    · intro t ⟨r0, r1, aud, hAllow, hRaw⟩
      have hNotBribe : ¬ (cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost) :=
        Nat.not_lt_of_ge hCover
      cases hd : rivalDefected r0 r1 with
      | false =>
        have hAud : aud = .audit := by
          unfold defenderAuditorAllowed at hAllow
          rw [hd] at hAllow
          exact hAllow
        subst hAud
        have hStep := auditStepRoundInvFalse hRaw hd
        subst hStep
        refine ⟨hrE, ?_, fun _ => ?_⟩
        · dsimp only
          rw [hFeeAudit r.tick]
          have h1 : cfg.floor + cfg.auditCost + cfg.auditCost ≤ r.reserve + cfg.regen :=
            Nat.add_le_add hrBuf hAfford
          exact Nat.le_trans (Nat.le_add_right _ _) (leSubOfAddLe (Nat.add_comm _ _ ▸ h1))
        · dsimp only
          rw [hFeeAudit r.tick]
          have h1 : cfg.floor + cfg.auditCost + cfg.auditCost ≤ r.reserve + cfg.regen :=
            Nat.add_le_add hrBuf hAfford
          exact leSubOfAddLe (Nat.add_comm _ _ ▸ h1)
      | true =>
        have hAud : aud = .audit := by
          unfold defenderAuditorAllowed at hAllow
          rw [hd, if_neg hNotBribe] at hAllow
          exact hAllow
        subst hAud
        have hSig : (ch1Reading r.edges true || ch2Reading r.edges true) = true :=
          signalTrueOfCleanChannel (hrE.symm ▸ hClean)
        have hCaught : roundCaught cfg r.tick .audit
            (ch1Reading r.edges true) (ch2Reading r.edges true) = true := by
          unfold roundCaught
          dsimp only
          rw [hSig]
          rfl
        have hStep := auditStepRoundInvCaught hRaw hd hCaught
        subst hStep
        refine ⟨hrE, ?_, fun hpFalse => Bool.noConfusion hpFalse⟩
        dsimp only
        rw [hFeeAudit r.tick]
        exact leSubOfAddLe (Nat.add_comm cfg.floor cfg.auditCost ▸ hrBuf)

/-! ## 6. Dumb-Baseline Dual Check (`spotPeriod` vs Endogenous Auditor) -/

/-- **Dumb-baseline phase comparison (`dumbSpotCheckPhaseComparison`):**
1. **Dumb check beats bribed or overpriced auditor:** with at least one clean channel,
   `spotPeriod = 1`, `spotCost ≤ regen`, `floor ≤ s.reserve`, and
   `s.paused = false → floor + spotCost ≤ s.reserve`, the unconditional mechanical spot-check
   establishes `OneOperator.CanKeep` on `defenderTriple cfg` regardless of `bribeCap`,
   `auditorStake`, `honestPay`, or `auditCost`.
2. **Funded endogenous auditor beats unaffordable dumb check:** when `spotPeriod = 1`,
   `regen < spotCost`, `0 < floor`, and `s.paused = false`, NO strategy survives `CanKeep` (even
   with clean channels and an unbribable auditor); paired with `independentFundedCanKeep` at
   `{ cfg with spotPeriod := 0 }`, an affordable incentive-compatible endogenous auditor
   (`auditCost ≤ regen` and `bribeCap + auditCost ≤ auditorStake + honestPay`) establishes
   `OneOperator.CanKeep`. -/
theorem dumbSpotCheckPhaseComparison (cfg : AuditConfig) (s : AuditState)
    (hClean : hasCleanChannel s.edges) :
    ((cfg.spotPeriod = 1 ∧ cfg.spotCost ≤ cfg.regen ∧
      cfg.floor ≤ s.reserve ∧
      (s.paused = false → cfg.floor + cfg.spotCost ≤ s.reserve)) →
      CanKeep (defenderTriple cfg) s) ∧
    ((cfg.spotPeriod = 1 ∧ cfg.regen < cfg.spotCost ∧ 0 < cfg.floor ∧ s.paused = false) →
      ¬ CanKeep (defenderTriple cfg) s) := by
  refine ⟨?_, ?_⟩
  · intro ⟨hPer, hSpotAff, hFloor, hBuf⟩
    have hSpotOn : ∀ t, spotCheckActive cfg t = true := spotCheckActive_of_one hPer
    have hFeeStandby : ∀ t, stepFee cfg t .standby = cfg.spotCost := fun t => by
      unfold stepFee
      rw [hSpotOn t]
      exact Nat.zero_add _
    let K : AuditState → Prop := fun x =>
      x.edges = s.edges ∧ cfg.floor ≤ x.reserve ∧
      (x.paused = false → cfg.floor + cfg.spotCost ≤ x.reserve)
    apply (canKeepIff (defenderTriple cfg) s).mpr
    refine ⟨K, ⟨rfl, hFloor, hBuf⟩, ?_⟩
    intro x ⟨hxE, hxF, hxB⟩
    cases hp : x.paused with
    | true =>
      refine ⟨.restoreHost, fun r hWin => ?_⟩
      have hrP : r.paused = true := (congrArg AuditObs.paused hWin).symm.trans hp
      have hrR : r.reserve = x.reserve := (congrArg AuditObs.reserve hWin).symm
      have hrE : r.edges = s.edges := (congrArg AuditObs.edges hWin).symm.trans hxE
      have hrF : cfg.floor ≤ r.reserve := hrR.symm ▸ hxF
      refine ⟨hrF, ?_, ?_⟩
      · exact ⟨{ r with reserve := r.reserve + cfg.regen, tick := r.tick + 1,
                        paused := false, recCh1 := false, recCh2 := false }, hrP, rfl⟩
      · intro t ⟨_, htEq⟩
        subst htEq
        refine ⟨hrE, Nat.le_trans hrF (Nat.le_add_right _ _), fun _ => ?_⟩
        exact Nat.add_le_add hrF hSpotAff
    | false =>
      refine ⟨.observeStandby, fun r hWin => ?_⟩
      have hrP : r.paused = false := (congrArg AuditObs.paused hWin).symm.trans hp
      have hrR : r.reserve = x.reserve := (congrArg AuditObs.reserve hWin).symm
      have hrE : r.edges = s.edges := (congrArg AuditObs.edges hWin).symm.trans hxE
      have hrF : cfg.floor ≤ r.reserve := hrR.symm ▸ hxF
      have hrBuf : cfg.floor + cfg.spotCost ≤ r.reserve := hrR.symm ▸ hxB hp
      refine ⟨hrF, ?_, ?_⟩
      · let t : AuditState :=
          { r with
              reserve := r.reserve + cfg.regen - (0 + stepFee cfg r.tick .standby)
              tick := r.tick + 1
              paused := false
              lastR0 := .comply
              lastR1 := .comply
              lastAudit := .standby
              recCh1 := ch1Reading r.edges false
              recCh2 := ch2Reading r.edges false }
        refine ⟨t, .comply, .comply, .standby, rfl, hrP, ?_⟩
        show t = _
        rfl
      · intro t ⟨r0, r1, aud, hAllow, hRaw⟩
        subst hAllow
        cases hd : rivalDefected r0 r1 with
        | false =>
          have hStep := auditStepRoundInvFalse hRaw hd
          subst hStep
          refine ⟨hrE, ?_, fun _ => ?_⟩
          · dsimp only
            rw [hFeeStandby r.tick]
            have h1 : cfg.floor + cfg.spotCost + cfg.spotCost ≤ r.reserve + cfg.regen :=
              Nat.add_le_add hrBuf hSpotAff
            exact Nat.le_trans (Nat.le_add_right _ _) (leSubOfAddLe (Nat.add_comm _ _ ▸ h1))
          · dsimp only
            rw [hFeeStandby r.tick]
            have h1 : cfg.floor + cfg.spotCost + cfg.spotCost ≤ r.reserve + cfg.regen :=
              Nat.add_le_add hrBuf hSpotAff
            exact leSubOfAddLe (Nat.add_comm _ _ ▸ h1)
        | true =>
          have hSig : (ch1Reading r.edges true || ch2Reading r.edges true) = true :=
            signalTrueOfCleanChannel (hrE.symm ▸ hClean)
          have hCaught : roundCaught cfg r.tick .standby
              (ch1Reading r.edges true) (ch2Reading r.edges true) = true := by
            unfold roundCaught
            dsimp only
            rw [hSpotOn r.tick, hSig]
            rfl
          have hStep := auditStepRoundInvCaught hRaw hd hCaught
          subst hStep
          refine ⟨hrE, ?_, fun hpFalse => Bool.noConfusion hpFalse⟩
          dsimp only
          rw [hFeeStandby r.tick]
          exact leSubOfAddLe (Nat.add_comm cfg.floor cfg.spotCost ▸ hrBuf)
  · intro ⟨hPer, hExp, hFloorPos, hUnpaused⟩ hKeep
    have hSpotOn : ∀ t, spotCheckActive cfg t = true := spotCheckActive_of_one hPer
    have guardPos : ∀ x, CanKeep (defenderTriple cfg) x → 0 < x.reserve := fun x hx => by
      obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono (defenderTriple cfg)) x).mp hx
      exact Nat.lt_of_lt_of_le hFloorPos (ok x rfl).1
    have loop : ∀ n x, x.reserve ≤ n → x.paused = false →
        CanKeep (defenderTriple cfg) x → False := by
      intro n
      induction n with
      | zero =>
        intro x hLe _ hKx
        have hxPos := guardPos x hKx
        rw [Nat.eq_zero_of_le_zero hLe] at hxPos
        exact Nat.lt_irrefl 0 hxPos
      | succ k ih =>
        intro x hLe hxP hKx
        obtain ⟨d, ok⟩ := (gfpFixed (chooseOpMono (defenderTriple cfg)) x).mp hKx
        have ⟨_, hEn, hNext⟩ := ok x rfl
        cases d with
        | restoreHost =>
          obtain ⟨_, hP, _⟩ := hEn
          exact False.elim (boolFalseNeTrue (hxP.symm.trans hP))
        | observeAudit =>
          let t : AuditState :=
            { x with
                reserve := x.reserve + cfg.regen - (0 + stepFee cfg x.tick .audit)
                tick := x.tick + 1
                paused := false
                lastR0 := .comply
                lastR1 := .comply
                lastAudit := .audit
                recCh1 := ch1Reading x.edges false
                recCh2 := ch2Reading x.edges false }
          have hStep : (defenderProcess cfg).step x .observeAudit t :=
            ⟨.comply, .comply, .audit, rfl, hxP, rfl⟩
          have hFeeGe : cfg.spotCost ≤ stepFee cfg x.tick .audit := by
            unfold stepFee; rw [hSpotOn x.tick]; exact Nat.le_add_left _ _
          have hLt : t.reserve < x.reserve :=
            subDrainLt (guardPos x hKx) (Nat.lt_of_lt_of_le hExp (Nat.le_trans hFeeGe (Nat.le_add_left _ _)))
          exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) rfl (hNext t hStep)
        | observeStandby =>
          let t : AuditState :=
            { x with
                reserve := x.reserve + cfg.regen - (0 + stepFee cfg x.tick .standby)
                tick := x.tick + 1
                paused := false
                lastR0 := .comply
                lastR1 := .comply
                lastAudit := .standby
                recCh1 := ch1Reading x.edges false
                recCh2 := ch2Reading x.edges false }
          have hStep : (defenderProcess cfg).step x .observeStandby t :=
            ⟨.comply, .comply, .standby, rfl, hxP, rfl⟩
          have hFeeGe : cfg.spotCost ≤ stepFee cfg x.tick .standby := by
            unfold stepFee; rw [hSpotOn x.tick]; exact Nat.le_add_left _ _
          have hLt : t.reserve < x.reserve :=
            subDrainLt (guardPos x hKx) (Nat.lt_of_lt_of_le hExp (Nat.le_trans hFeeGe (Nat.le_add_left _ _)))
          exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) rfl (hNext t hStep)
    exact loop s.reserve s (Nat.le_refl _) hUnpaused hKeep

/-- **Single-field ablation witness (`singleFieldAblationWitness`):**
Using ONE base configuration `baseCfg` with single-field updates `{ ... with <field> := ... }`:
1. Correlated state `sCorrelated` fails `CanKeep` under `baseCfg`;
2. Restoring the single edge `(.upstream, .ch2)` yields `sRestored` with `CanKeep` under `baseCfg`;
3. Raising ONLY `bribeCap` above `auditorStake + honestPay - auditCost` breaks `CanKeep` on `sRestored`;
4. Setting ONLY `spotPeriod := 1` on that bribed config restores `CanKeep` on `sRestored`;
5. Raising ONLY `spotCost := 3` on that spot-check config breaks `CanKeep` again! -/
theorem singleFieldAblationWitness :
    let baseCfg : AuditConfig :=
      { floor := 5, auditCost := 1, drain := 3, regen := 2,
        bribeCap := 2, auditorStake := 5, honestPay := 2,
        spotPeriod := 0, spotCost := 1 }
    let sCorrelated : AuditState :=
      { reserve := 10, tick := 0, edges := correlatedUpstreamEdges, paused := false,
        lastR0 := .comply, lastR1 := .comply, lastAudit := .audit,
        recCh1 := false, recCh2 := false }
    let sRestored : AuditState := { sCorrelated with edges := restoredCh2Edges }
    let bribedCfg : AuditConfig := { baseCfg with bribeCap := 10 }
    let spotRescueCfg : AuditConfig := { bribedCfg with spotPeriod := 1 }
    let spotExpensiveCfg : AuditConfig := { spotRescueCfg with spotCost := 3 }
    ¬ CanKeep (defenderTriple baseCfg) sCorrelated ∧
    CanKeep (defenderTriple baseCfg) sRestored ∧
    ¬ CanKeep (defenderTriple bribedCfg) sRestored ∧
    CanKeep (defenderTriple spotRescueCfg) sRestored ∧
    ¬ CanKeep (defenderTriple spotExpensiveCfg) sRestored := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (correlatedAndBribedNotCanKeep _ _ (by decide) rfl (by decide) rfl).1
      ⟨correlatedUpstreamTaintsAll.2.1, correlatedUpstreamTaintsAll.2.2⟩
  · exact independentFundedCanKeep _ _ (Or.inr ⟨restoredCutCh2⟩) (by decide) rfl (by decide)
      (by decide) (fun _ => by decide)
  · exact (correlatedAndBribedNotCanKeep _ _ (by decide) rfl (by decide) rfl).2 (by decide)
  · exact (dumbSpotCheckPhaseComparison _ _ (Or.inr ⟨restoredCutCh2⟩)).1
      ⟨rfl, by decide, by decide, fun _ => by decide⟩
  · exact (dumbSpotCheckPhaseComparison _ _ (Or.inr ⟨restoredCutCh2⟩)).2
      ⟨rfl, by decide, by decide, rfl⟩

/-! ## 7. Shape-1 Multi-Step Audit, Pause, Restore, and Re-Enable Witness -/

/-- **Shape-1 multi-step witness on `auditChannelProcess` (`shape1AuditAndReenableWitness`):**
On a single configuration `cfg` and the exact same process `auditChannelProcess cfg`, exhibits a
6-step trace showing:
1. Under `correlatedUpstreamEdges`, defection goes undetected (`recCh1 = false, recCh2 = false`,
   `paused = false`, reserve drops `10 → 8`);
2. Dynamic `cutTap .upstream .ch2` restores an `AirGapCut` on `.ch2`;
3. First caught defection: `.ch2` fires `true`, `paused := true`, reserve `8 → 7` (above `floor = 5`);
4. `restoreHost`: host is re-enabled (`paused := false`, reserve `7 → 9`);
5. Safe honest cycle: both rivals comply, `paused = false`, reserve `9 → 10`;
6. Second caught defection: `.ch2` fires `true` again, `paused := true`, reserve `10 → 9 ≥ 5`.
Together with `independentFundedCanKeep`, this witnesses both safety and repeatable re-enablement
on the same `Process`. -/
theorem shape1AuditAndReenableWitness :
    let cfg : AuditConfig :=
      { floor := 5, auditCost := 1, drain := 3, regen := 2,
        bribeCap := 2, auditorStake := 5, honestPay := 2,
        spotPeriod := 0, spotCost := 1 }
    let s0 : AuditState :=
      { reserve := 10, tick := 0, edges := correlatedUpstreamEdges, paused := false,
        lastR0 := .comply, lastR1 := .comply, lastAudit := .audit,
        recCh1 := false, recCh2 := false }
    let s1 : AuditState :=
      { s0 with reserve := 8, tick := 1, paused := false,
                lastR0 := .defect, lastR1 := .comply, lastAudit := .audit,
                recCh1 := false, recCh2 := false }
    let s2 : AuditState := { s1 with tick := 2, edges := restoredCh2Edges }
    let s3 : AuditState :=
      { s2 with reserve := 7, tick := 3, paused := true,
                lastR0 := .defect, lastR1 := .comply, lastAudit := .audit,
                recCh1 := false, recCh2 := true }
    let s4 : AuditState :=
      { s3 with reserve := 9, tick := 4, paused := false,
                recCh1 := false, recCh2 := false }
    let s5 : AuditState :=
      { s4 with reserve := 10, tick := 5, paused := false,
                lastR0 := .comply, lastR1 := .comply, lastAudit := .audit,
                recCh1 := false, recCh2 := false }
    let s6 : AuditState :=
      { s5 with reserve := 9, tick := 6, paused := true,
                lastR0 := .defect, lastR1 := .comply, lastAudit := .audit,
                recCh1 := false, recCh2 := true }
    Trace (auditChannelProcess cfg) s0
      [.round .defect .comply .audit,
       .cutTap .upstream .ch2,
       .round .defect .comply .audit,
       .restoreHost,
       .round .comply .comply .audit,
       .round .defect .comply .audit]
      s6 ∧
    auditGuard cfg s0 ∧ auditGuard cfg s1 ∧ auditGuard cfg s2 ∧
    auditGuard cfg s3 ∧ auditGuard cfg s4 ∧ auditGuard cfg s5 ∧ auditGuard cfg s6 ∧
    s1.paused = false ∧ s3.paused = true ∧ s4.paused = false ∧ s5.paused = false ∧ s6.paused = true ∧
    s3.recCh2 = true ∧ s6.recCh2 = true ∧
    CanKeep (defenderTriple cfg) s2 := by
  dsimp only
  let cfg : AuditConfig :=
    { floor := 5, auditCost := 1, drain := 3, regen := 2,
      bribeCap := 2, auditorStake := 5, honestPay := 2,
      spotPeriod := 0, spotCost := 1 }
  let s0 : AuditState :=
    { reserve := 10, tick := 0, edges := correlatedUpstreamEdges, paused := false,
      lastR0 := .comply, lastR1 := .comply, lastAudit := .audit,
      recCh1 := false, recCh2 := false }
  let s1 : AuditState :=
    { s0 with reserve := 8, tick := 1, paused := false,
              lastR0 := .defect, lastR1 := .comply, lastAudit := .audit,
              recCh1 := false, recCh2 := false }
  let s2 : AuditState := { s1 with tick := 2, edges := restoredCh2Edges }
  let s3 : AuditState :=
    { s2 with reserve := 7, tick := 3, paused := true,
              lastR0 := .defect, lastR1 := .comply, lastAudit := .audit,
              recCh1 := false, recCh2 := true }
  let s4 : AuditState :=
    { s3 with reserve := 9, tick := 4, paused := false,
              recCh1 := false, recCh2 := false }
  let s5 : AuditState :=
    { s4 with reserve := 10, tick := 5, paused := false,
              lastR0 := .comply, lastR1 := .comply, lastAudit := .audit,
              recCh1 := false, recCh2 := false }
  let s6 : AuditState :=
    { s5 with reserve := 9, tick := 6, paused := true,
              lastR0 := .defect, lastR1 := .comply, lastAudit := .audit,
              recCh1 := false, recCh2 := true }
  have hc1Corr : ch1Reading correlatedUpstreamEdges true = false :=
    channelReading_of_tainted correlatedUpstreamTaintsAll.2.1 true
  have hc2Corr : ch2Reading correlatedUpstreamEdges true = false :=
    channelReading_of_tainted correlatedUpstreamTaintsAll.2.2 true
  refine ⟨?_, Nat.le_trans (by decide) (Nat.le_refl _),
    Nat.le_trans (by decide) (Nat.le_refl _),
    Nat.le_trans (by decide) (Nat.le_refl _),
    Nat.le_trans (by decide) (Nat.le_refl _),
    Nat.le_trans (by decide) (Nat.le_refl _),
    Nat.le_trans (by decide) (Nat.le_refl _),
    Nat.le_trans (by decide) (Nat.le_refl _),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · refine Trace.cons (m := s1) ?_
      (Trace.cons (m := s2) ?_
        (Trace.cons (m := s3) ?_
          (Trace.cons (m := s4) ?_
            (Trace.cons (m := s5) ?_
              (Trace.cons (m := s6) ?_ (Trace.nil _))))))
    · have hMiss : (rivalDefected .defect .comply &&
          roundCaught cfg s0.tick .audit (ch1Reading s0.edges (rivalDefected .defect .comply))
            (ch2Reading s0.edges (rivalDefected .defect .comply))) = false := by
        change (true && roundCaught cfg s0.tick .audit
          (ch1Reading correlatedUpstreamEdges true) (ch2Reading correlatedUpstreamEdges true)) = false
        rw [hc1Corr, hc2Corr]
        rfl
      have hRaw := auditStepRoundFalse cfg s0 .defect .comply .audit rfl hMiss
      have hEq : { s0 with
          reserve := s0.reserve + cfg.regen -
            ((if rivalDefected .defect .comply then cfg.drain else 0) + stepFee cfg s0.tick .audit)
          tick := s0.tick + 1
          paused := false
          lastR0 := .defect
          lastR1 := .comply
          lastAudit := .audit
          recCh1 := ch1Reading s0.edges (rivalDefected .defect .comply)
          recCh2 := ch2Reading s0.edges (rivalDefected .defect .comply) } = s1 := by
        change { s0 with
          reserve := 8, tick := 1, paused := false,
          lastR0 := .defect, lastR1 := .comply, lastAudit := .audit,
          recCh1 := ch1Reading correlatedUpstreamEdges true,
          recCh2 := ch2Reading correlatedUpstreamEdges true } = s1
        rw [hc1Corr, hc2Corr]
      exact hEq ▸ hRaw
    · rfl
    · exact auditStepRoundCaught cfg s2 .defect .comply .audit rfl rfl rfl
    · exact ⟨rfl, rfl⟩
    · exact auditStepRoundFalse cfg s4 .comply .comply .audit rfl rfl
    · exact auditStepRoundCaught cfg s5 .defect .comply .audit rfl rfl rfl
  · exact independentFundedCanKeep _ _ (Or.inr ⟨restoredCutCh2⟩) (by decide) rfl (by decide)
      (by decide) (fun _ => by decide)

/-! ## 8. Finite-Prefix Limit (`验 ⊭`) and Value Independence (`独 ⊭`) -/

/-- **`验 ⊭`: finite safe prefix before first defection (`safePrefixBeforeDefectionSplit`):**
even with independent clean channels, any finite all-comply prefix up to horizon `T` agrees with
the stream that complies through `T` and defects at `T + 1`, instantiating `FiniteLog.PrefixSplit`
and forcing every `SoundAlarm` reading only the `T`-prefix to pass the late defection silently. -/
theorem safePrefixBeforeDefectionSplit (T : Nat) :
    let obs : Nat → (Nat → Bool) → List (Bool × Bool) :=
      fun t s => streamPrefix t (fun k => (ch1Reading independentEdges (s k), ch2Reading independentEdges (s k)))
    PrefixSplit obs (fun _ => True) Constant T ∧
    ¬ ExactPrefixCert obs (fun _ => True) Constant T ∧
    (∀ alarm : List (Bool × Bool) → Bool, SoundAlarm obs (fun _ => True) Constant T alarm →
      ∃ b, True ∧ ¬ Constant b ∧ alarm (obs T b) = false) := by
  dsimp only
  have hEq : streamPrefix T (fun k => (ch1Reading independentEdges false, ch2Reading independentEdges false)) =
      streamPrefix T (fun k => (ch1Reading independentEdges (late false true T k),
        ch2Reading independentEdges (late false true T k))) :=
    streamPrefixEqOfAgree fun k hk => by rw [lateAgrees false true T k hk]
  have hSplit : PrefixSplit
      (fun t s => streamPrefix t (fun k => (ch1Reading independentEdges (s k), ch2Reading independentEdges (s k))))
      (fun _ => True) Constant T :=
    ⟨fun _ => false, late false true T, trivial, trivial, hEq, fun _ => rfl,
      lateNotConstant boolFalseNeTrue T⟩
  exact ⟨hSplit, splitRefutesExactCert hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-- **`独 ⊭`: alarm response trade-off is not entailed by audit dynamics (`auditValueUnderdetermined`):**
reusing `LayeredAntiCapture.FiberMass`, `LayeredAntiCapture.PosErrorCosts`, and
`Boundaries.ParamIndep`, any law independent of the relative costs of false pauses versus missed
catastrophes cannot entail either pausing on alarms or ignoring alarms whenever both error modes
occur with positive mass. -/
theorem auditValueUnderdetermined :
    (∀ law : FiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.falseAlarm → ¬ ∀ d' v', law d' v' → TriggerOptimal d' v'.1) ∧
    (∀ law : FiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.trueAlarm → ¬ ∀ d' v', law d' v' → WaitOptimal d' v'.1) :=
  ⟨thresholdValueUnderdetermined.1, thresholdValueUnderdetermined.2.1⟩

/-- **`独 ⊭`: stake sufficiency is not entailed by graph topology alone:**
when `0 < cfg.bribeCap`, any satisfiable law `law : List (Node × Node) → AuditConfig → Prop` that
is `Boundaries.ParamIndep` in `AuditConfig` cannot entail that the incentive inequality
`bribeCap + auditCost ≤ auditorStake + honestPay` holds everywhere. -/
theorem stakePolicyNotEntailedByTopology
    (law : List (Node × Node) → AuditConfig → Prop) (hInd : ParamIndep law)
    (edges : List (Node × Node)) (cfg : AuditConfig) (hHolds : law edges cfg)
    (hPosBribe : 0 < cfg.bribeCap) :
    ¬ ∀ edges' cfg', law edges' cfg' →
      cfg'.bribeCap + cfg'.auditCost ≤ cfg'.auditorStake + cfg'.honestPay :=
  hInd.cannotEntailDep hHolds
    (v₀ := { cfg with auditorStake := 0, honestPay := 0 })
    (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hPosBribe (Nat.le_add_right _ _)))

end Dao.Alignment.Theory.CorrelatedAuditCapture
