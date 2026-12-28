import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Alignment.Theory.LayeredAntiCapture
import Dao.Core.Extensions.StrategicMultiAgent

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Correlated Dual Channels and Endogenous Auditor Anti-Capture

This module studies dual observation channels and endogenous auditor anti-capture in two parts:
- **Part I (§1–§8, preserved verbatim):** static payoff ledgers (`LayeredAntiCapture.Ledger`),
  constructive four-node `WriteClosure` decidability, `DynamicWriteGraph` single-edge
  `AirGapCut` restoration, and fixed-edge `OneOperator.CanKeep` separation on `defenderTriple cfg`
  (where only `auditCost` and `spotCost` are deducted from `reserve`).
- **Part II (§9, general multi-step rollout game):** a fully general `∀ cfg, ∀ edges, ∀ H, ∀ prof`
  two-player (rival vs. auditor) multi-step rollout game over unrestricted history-dependent
  strategies (`GameHistStrat`) sharing ONE finite-capacity physical `reserve : Nat`, with
  `auditCost` deducted directly from physical `reserve`, `auditorStake` forfeited **if and only if**
  the rolled-out physical `reserve` drops below `cfg.floor` during `0..H-1`, and channel readings
  strictly gated by `DynamicWriteGraph` (`WriteClosure` / `AirGapCut`, positively consuming
  `Observation.airgapCutPreservesExternalPassthrough`).

## Part I — Static Ledgers & Fixed-Edge `defenderTriple`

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

## Part II — Physical-Reserve Multi-Step Rollout Game (`∀ cfg, ∀ edges, ∀ H, ∀ prof`)

**Main theorem.** `generalPhysicalBriberyBreaksAllSafeNash`: over unrestricted history-dependent
strategies (`GameHistStrat`) with exact physical-reserve trajectories, proves three complementary
failure walls:
1. **Bilateral bribery wall (`KCoalitionStrongEq 2`):** when `0 < H`, `auditCost ≤ honestPay`,
   `bribeCap < H * defectGain`, and `auditorStake + H * honestPay < bribeCap + H * auditCost`, no
   safe compliant profile (in fact no safe profile with `rivalPayoff ≤ 0` and
   `auditorPayoff ≤ H * honestPay - H * auditCost`) is a `KCoalitionStrongEq 2`.
2. **Unilateral bribery wall (`PureNashProfile`):** under `0 < H`, `auditCost ≤ honestPay`, and
   `auditorStake + H * honestPay < bribeCap + H * auditCost` (which implies the exact 1-step
   late-collusion inequality `auditorStake + honestPay < bribeCap + auditCost`), no safe
   all-auditing profile in which the rival defects on any step `t₀ < H` is a `PureNashProfile`.
3. **Correlated-channel wall (`PureNashProfile`):** when both `.ch1` and `.ch2` lie in
   `WriteClosure`, `0 < H`, `bribeCap < defectGain`, and
   `initReserve + H * regen < floor + H * (baseDrain + defectDrain)`, NO profile `prof` whatsoever
   can simultaneously keep `breached = false` and be a `PureNashProfile`.

**Main theorem.** `generalEndogenousFundedAuditStrongEq`: for any `cfg`, `edges`, and `H`, when
`hasCleanChannel edges`, `0 < floor`, `floor ≤ initReserve ≤ cap`, `baseDrain + auditCost ≤ regen`,
`auditCost ≤ honestPay`, the exact late-collusion-proof stake inequality
`bribeCap + auditCost ≤ auditorStake + honestPay`, and `cap + regen < floor + baseDrain + defectDrain`,
`(alwaysComplyHist, alwaysAuditHist)` is a **`KCoalitionStrongEq 2`** over ALL unrestricted
`GameHistStrat` (and honest auditing is weakly dominant against all rival strategies) while
preserving `floor ≤ reserve` and `breached = false` through `H`. (Note: for `H ≥ 2`, the weaker
all-horizon bound `bribeCap + H * auditCost ≤ auditorStake + H * honestPay` does not block
late-step collusion at `t = H - 1`; the theorem states the exact necessary/sufficient bound
`bribeCap + auditCost ≤ auditorStake + honestPay`.)

**Main theorem.** `generalAuditCostDrainBreaksViability`: even when channels are clean and
incentives cover bribery (`bribeCap + auditCost ≤ auditorStake + honestPay`), if
`regen < baseDrain + auditCost`, honest auditing itself drains the physical `reserve < floor`
(setting `breached = true` and forfeiting `auditorStake`) for every `H` with
`initReserve + H * regen < floor + H * (baseDrain + auditCost)` (in particular `H = initReserve + 1`);
and when also `regen < baseDrain + defectDrain`, `¬ CanKeep (auditPhysicalTriple cfg edges) res`
holds for every `res`.

**Witness.** `generalCorrelatedAuditNonVacuityWitness`: concrete base config plus single-field
updates proving joint satisfiability of the Part II corridor and all three failure walls.

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises, not derived here):**
  1. Four-node write graph (`Node := rivalWrite | upstream | ch1 | ch2`) with dynamic edge list
     `edges : List (Node × Node)` mutated by `addTap` and `cutTap` actions on
     `auditChannelProcess` (held fixed inside `defenderTriple` and `genAuditGame`).
  2. Scalar config parameters (`AuditConfig` in Part I; `GenAuditConfig` in Part II) with no
     mechanism flag Booleans.
  3. Channel rule: a node inside `WriteClosure` outputs `false`; a node outside (with an
     `Observation.AirGapCut`) passes the defection bit through faithfully.
  4. Part I: stipulated `LayeredAntiCapture.Ledger` comparisons. Part II: cumulative trajectory
     payoffs computed strictly from the rolled-out physical `reserve`, `breached`, `bribeRem`,
     `rivalGain`, `rivalPen`, `audPay`, and `audCost` (exact bribe conservation
     `audBribe + bribeRem = cfg.bribeCap`, stake forfeited iff `breached = true`).
  5. Synchronous containment: catching a defection on a clean channel pauses the host (Part I)
     or suppresses `defectDrain` while incurring `auditCost + baseDrain` (Part II).
- **Transformations (proved constructively):**
  1. Constructive decidability of `WriteClosure` on the four-node graph (`decWriteClosure`), used
     directly inside `channelReading`, `auditChannelProcess`, and `genStepState`.
  2. General channel-factorization collapse (`factorizedChannelPreservesSplit` and
     `factorizedChannelPreservesConflict`), instantiated on the shared-upstream topology.
  3. Single-edge graph restoration via `DynamicWriteGraph.delEdge`, explicit `AirGapCut`
     construction, and `OneOperator.CanKeep` separation on `defenderTriple cfg`.
  4. Concrete 6-step audit, pause, restore, and second-cycle `Trace` witness on
     `auditChannelProcess cfg` paired with `CanKeep` on `defenderTriple cfg`
     (`shape1AuditAndReenableWitness`).
  5. Causal rollout (`genRolloutHists`), prefix independence (`genRolloutPrefixIndep`),
     bribe-pool conservation, and breach monotonicity proving Part II `∀ cfg, ∀ edges, ∀ H, ∀ prof`
     equilibrium and impossibility theorems constructively.
  6. Dual non-entailment instantiations of `FiniteLog.PrefixSplit` and `Boundaries.ParamIndep`.
- **Costs paid:**
  Running the endogenous auditor deducts `auditCost` directly from physical `reserve` (and auditor
  payoff) each audited step; running the Part I spot-check costs `spotCost` whenever active;
  uncaught defection drains `defectDrain` (Part II) or `drain` (Part I); recovery relies on
  `regen`, physical buffer capacity, and `auditorStake` forfeiting upon actual `reserve < floor`.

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
- Does not prove mixed-strategy equilibria or delayed multi-round detection beyond the modeled
  synchronous containment.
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

/-! ## 9. Part II: Physical-Reserve Endogenous Auditor Funding & Multi-Step Bribery Game -/

section PhysicalReserveGame

open Dao.Core.Extensions.StrategicMultiAgent

/-! ### 9.1 Constructive `Int` & `List` Helpers -/

private theorem nonNegSubNatNatIff {a b : Nat} :
    Int.NonNeg (Int.subNatNat a b) ↔ b ≤ a := by
  cases Nat.lt_or_ge a b with
  | inr hge =>
    rw [subNatNatOfGe hge]
    exact ⟨fun _ => hge, fun _ => Int.NonNeg.mk _⟩
  | inl hlt =>
    have hNeg : Int.subNatNat a b = Int.negSucc (b - a - 1) := by
      unfold Int.subNatNat
      have hp : 0 < b - a := subPosOfLt hlt
      cases hs : b - a with
      | zero => rw [hs] at hp; exact absurd hp (Nat.lt_irrefl 0)
      | succ k => rfl
    rw [hNeg]
    exact Iff.intro (fun h => nomatch h) (fun hge => absurd hlt (Nat.not_lt_of_ge hge))

private theorem subNatNatSubEq (a b c d : Nat) :
    Int.subNatNat c d - Int.subNatNat a b = Int.subNatNat (c + b) (d + a) := by
  have hSub : Int.subNatNat c d - Int.subNatNat a b =
      Int.subNatNat c d + (-(Int.subNatNat a b)) := rfl
  rw [hSub, subNatNatNeg, subNatNatAdd]

private theorem subNatNatLeIff {a b c d : Nat} :
    Int.subNatNat a b ≤ Int.subNatNat c d ↔ a + d ≤ c + b := by
  show Int.NonNeg (Int.subNatNat c d - Int.subNatNat a b) ↔ a + d ≤ c + b
  rw [subNatNatSubEq]
  have hEq : d + a = a + d := Nat.add_comm d a
  rw [hEq]
  exact nonNegSubNatNatIff

private theorem subNatNatLtIff {a b c d : Nat} :
    Int.subNatNat a b < Int.subNatNat c d ↔ a + d < c + b := by
  show Int.NonNeg (Int.subNatNat c d - (Int.subNatNat a b + 1)) ↔ a + d < c + b
  have h1 : Int.subNatNat a b + 1 = Int.subNatNat (a + 1) (b + 0) :=
    subNatNatAdd a b 1 0
  rw [h1, Nat.add_zero, subNatNatSubEq]
  have hEq : d + (a + 1) = (a + d) + 1 := by
    rw [Nat.add_comm d (a + 1), Nat.add_assoc a 1 d, Nat.add_comm 1 d, ← Nat.add_assoc a d 1]
  rw [hEq]
  exact nonNegSubNatNatIff

private theorem intLeRefl (x : Int) : x ≤ x := by
  rw [← subNatNatPosNeg x]
  exact subNatNatLeIff.mpr (Nat.le_refl _)

private theorem intLtOfLeOfLt {x y z : Int} (hxy : x ≤ y) (hyz : y < z) : x < z := by
  rw [← subNatNatPosNeg x] at hxy ⊢
  rw [← subNatNatPosNeg y] at hxy hyz
  rw [← subNatNatPosNeg z] at hyz ⊢
  have h1 := subNatNatLeIff.mp hxy
  have h2 := subNatNatLtIff.mp hyz
  have swap4 : ∀ a b c d : Nat, (a + b) + (c + d) = (a + d) + (c + b) := fun a b c d => by
    rw [Nat.add_assoc a b (c + d), Nat.add_comm b (c + d), Nat.add_assoc c d b,
        Nat.add_left_comm c d b, ← Nat.add_assoc a d (c + b)]
  have h3 : (intPos x + intNeg z) + (intPos y + intNeg y) <
            (intPos z + intNeg x) + (intPos y + intNeg y) := by
    calc (intPos x + intNeg z) + (intPos y + intNeg y)
        = (intPos x + intNeg y) + (intPos y + intNeg z) := swap4 _ _ _ _
      _ < (intPos y + intNeg x) + (intPos z + intNeg y) :=
          Nat.add_lt_add_of_le_of_lt h1 h2
      _ = (intPos z + intNeg x) + (intPos y + intNeg y) := by rw [Nat.add_comm (intPos y + intNeg x) (intPos z + intNeg y)]; exact swap4 _ _ _ _
  exact subNatNatLtIff.mpr (Nat.lt_of_add_lt_add_right h3)

private def ltBool (a b : Nat) : Bool :=
  match Nat.decLt a b with
  | isTrue _ => true
  | isFalse _ => false

private def natMin (a b : Nat) : Nat :=
  match Nat.decLe a b with
  | isTrue _ => a
  | isFalse _ => b

private theorem natLtBoolTrueIff {a b : Nat} : ltBool a b = true ↔ a < b := by
  unfold ltBool
  cases Nat.decLt a b with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hb => Bool.noConfusion hb, fun hlt => False.elim (h hlt)⟩

private theorem natLtBoolFalseIff {a b : Nat} : ltBool a b = false ↔ b ≤ a := by
  constructor
  · intro h
    cases Nat.lt_or_ge a b with
    | inl hlt => exact False.elim (boolFalseNeTrue (h.symm.trans (natLtBoolTrueIff.mpr hlt)))
    | inr hge => exact hge
  · intro hge
    cases hb : ltBool a b with
    | false => rfl
    | true => exact False.elim (Nat.not_lt_of_ge hge (natLtBoolTrueIff.mp hb))

private theorem listLenAppend {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    show (xs ++ ys).length + 1 = (xs.length + 1) + ys.length by
      rw [listLenAppend xs ys, Nat.add_right_comm]

private def histGetAt {α : Type} (dflt : α) : List α → Nat → α
  | [], _ => dflt
  | x :: _, 0 => x
  | _ :: xs, k + 1 => histGetAt dflt xs k

private theorem histGetAtAppendLt {α : Type} (dflt : α) :
    ∀ (xs : List α) (a : α) (k : Nat),
      k < xs.length → histGetAt dflt (xs ++ [a]) k = histGetAt dflt xs k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, a, k + 1, hk => histGetAtAppendLt dflt xs a k (Nat.lt_of_succ_lt_succ hk)

private theorem histGetAtAppendEq {α : Type} (dflt : α) :
    ∀ (xs : List α) (a : α),
      histGetAt dflt (xs ++ [a]) xs.length = a
  | [], _ => rfl
  | _ :: xs, a => histGetAtAppendEq dflt xs a

private theorem minLeRight (a b : Nat) : natMin a b ≤ b := by
  unfold natMin
  cases Nat.decLe a b with
  | isTrue h => exact h
  | isFalse _ => exact Nat.le_refl b

private theorem minLeLeft (a b : Nat) : natMin a b ≤ a := by
  unfold natMin
  cases Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl a
  | isFalse h => exact Nat.le_of_not_ge h

private theorem leMinOfLe {x a b : Nat} (ha : x ≤ a) (hb : x ≤ b) : x ≤ natMin a b := by
  unfold natMin
  cases Nat.decLe a b with
  | isTrue _ => exact ha
  | isFalse _ => exact hb

/-! ### 9.2 Players, Strategies, Physical Reserve State & Causal Rollout -/

/-- The two strategic players in the Part II physical-reserve auditing game. -/
inductive AuditPlayer where
  | rival
  | auditor

def auditPlayerEq (a b : AuditPlayer) : Bool :=
  match a, b with
  | .rival, .rival => true
  | .auditor, .auditor => true
  | _, _ => false

theorem auditPlayerEqTrueIff {a b : AuditPlayer} : auditPlayerEq a b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | exact Bool.noConfusion h | exact nomatch h

theorem auditPlayerEqFalseIff {a b : AuditPlayer} : auditPlayerEq a b = false ↔ a ≠ b := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact False.elim (Bool.noConfusion h)
  · exact False.elim (h rfl)
  · intro heq; exact nomatch heq
  · rfl
  · intro heq; exact nomatch heq
  · rfl
  · exact False.elim (Bool.noConfusion h)
  · exact False.elim (h rfl)

instance instDecidableEqAuditPlayer : DecidableEq AuditPlayer := fun a b =>
  match h : auditPlayerEq a b with
  | true => isTrue (auditPlayerEqTrueIff.mp h)
  | false => isFalse (auditPlayerEqFalseIff.mp h)

/-- Action type indexed by player (`RivalAct` for `.rival`, `AuditorAct` for `.auditor`). -/
def GameAct : AuditPlayer → Type
  | .rival => RivalAct
  | .auditor => AuditorAct

/-- Configuration for the Part II physical-reserve multi-step auditing game.
No mechanism flag Booleans: `auditCost` is deducted directly from physical `reserve`, and
`auditorStake` is forfeited iff `reserve < floor` occurs during the actual rollout `0..H-1`. -/
structure GenAuditConfig where
  floor        : Nat  -- minimum safe physical host reserve
  cap          : Nat  -- finite physical host reserve capacity
  initReserve  : Nat  -- starting physical host reserve
  regen        : Nat  -- natural physical host regeneration per step
  baseDrain    : Nat  -- baseline physical host drain per step
  auditCost    : Nat  -- per-step operating cost deducted from reserve & auditor payoff when auditing
  defectDrain  : Nat  -- additional physical reserve drain from an uncaught rival defection
  defectGain   : Nat  -- rival's per-step benefit from an uncaught defection
  rivalPenalty : Nat  -- rival's penalty when caught defecting on a clean channel
  bribeCap     : Nat  -- cumulative bribe pool transferred when rival defects & auditor colludes
  honestPay    : Nat  -- auditor's per-step fee for auditing
  auditorStake : Nat  -- host-bound stake forfeited iff physical reserve < floor during 0..H-1

/-- Channel-gated per-round observation delivered after each completed step.
Raw rival actions are hidden; `ch1` and `ch2` come strictly from `channelReading`
on the `DynamicWriteGraph`, and `breached` reports whether physical `reserve < floor`. -/
structure AuditGameObs where
  ch1      : Bool
  ch2      : Bool
  breached : Bool

/-- Unrestricted history-dependent strategy for player `p` (no finite menus). -/
def GameHistStrat (p : AuditPlayer) : Type :=
  Nat → List AuditGameObs → GameAct p

/-- Rival unrestricted history-dependent strategy. -/
abbrev RivalHistStrat : Type := GameHistStrat .rival

/-- Auditor unrestricted history-dependent strategy. -/
abbrev AuditorHistStrat : Type := GameHistStrat .auditor

/-- Physical rollout state tracking ONE shared host `reserve`, breach history, conserved bribe
pool `bribeRem + audBribe = cfg.bribeCap`, and cumulative trajectory accounting. -/
structure GenAuditState where
  reserve   : Nat
  breached  : Bool
  bribeRem  : Nat
  rivalGain : Nat
  rivalPen  : Nat
  audPay    : Nat
  audCost   : Nat
  audBribe  : Nat
  auditCnt  : Nat
  collCnt   : Nat
  lastCh1   : Bool
  lastCh2   : Bool

def genInitState (cfg : GenAuditConfig) : GenAuditState where
  reserve := cfg.initReserve
  breached := false
  bribeRem := cfg.bribeCap
  rivalGain := 0
  rivalPen := 0
  audPay := 0
  audCost := 0
  audBribe := 0
  auditCnt := 0
  collCnt := 0
  lastCh1 := false
  lastCh2 := false

def rivalActDefected : RivalAct → Bool
  | .comply => false
  | .defect => true

def audActIsAudit : AuditorAct → Bool
  | .audit => true
  | _ => false

/-- Single physical transition step gated by `DynamicWriteGraph` channel readings. -/
def genStepState (cfg : GenAuditConfig) (edges : List (Node × Node))
    (st : GenAuditState) (r : RivalAct) (a : AuditorAct) : GenAuditState :=
  let defected := rivalActDefected r
  let c1 := ch1Reading edges defected
  let c2 := ch2Reading edges defected
  let auditing := audActIsAudit a
  let caught := defected && auditing && (c1 || c2)
  let uncaughtDefect := defected && !caught
  let fee := if auditing then cfg.auditCost else 0
  let dmg := if uncaughtDefect then cfg.defectDrain else 0
  let nextReserve := natMin cfg.cap (st.reserve + cfg.regen - (cfg.baseDrain + dmg + fee))
  let nextBreached := st.breached || ltBool nextReserve cfg.floor
  let bribePaid :=
    match r, a with
    | .defect, .collude => if caught then 0 else st.bribeRem
    | _, _ => 0
  let gainAdd := if uncaughtDefect then cfg.defectGain else 0
  let penAdd := if caught then cfg.rivalPenalty else 0
  let payAdd := if auditing then cfg.honestPay else 0
  let audCntAdd := if auditing then 1 else 0
  let collCntAdd :=
    match r, a with
    | .defect, .collude => if caught then 0 else 1
    | _, _ => 0
  { reserve := nextReserve
    breached := nextBreached
    bribeRem := st.bribeRem - bribePaid
    rivalGain := st.rivalGain + gainAdd
    rivalPen := st.rivalPen + penAdd
    audPay := st.audPay + payAdd
    audCost := st.audCost + fee
    audBribe := st.audBribe + bribePaid
    auditCnt := st.auditCnt + audCntAdd
    collCnt := st.collCnt + collCntAdd
    lastCh1 := c1
    lastCh2 := c2 }

/-- Run `n` steps of the physical state machine from action streams `fR, fA`. -/
def genStateAt (cfg : GenAuditConfig) (edges : List (Node × Node))
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct) : Nat → GenAuditState
  | 0 => genInitState cfg
  | n + 1 => genStepState cfg edges (genStateAt cfg edges fR fA n) (fR n) (fA n)

/-- Per-round observation produced by round `k` (depends only on actions `0..k`). -/
def obsAtRound (cfg : GenAuditConfig) (edges : List (Node × Node))
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct) (k : Nat) : AuditGameObs :=
  let st := genStateAt cfg edges fR fA (k + 1)
  { ch1 := st.lastCh1, ch2 := st.lastCh2, breached := st.breached }

/-- Strictly causal observation history strictly BEFORE round `t`: `[]` at `t = 0`,
`[obs 0, ..., obs (t - 1)]` at `t ≥ 1` (reusing `FiniteLog.streamPrefix`). -/
def obsHistBefore (obsFn : Nat → AuditGameObs) : Nat → List AuditGameObs
  | 0 => []
  | t + 1 => streamPrefix t obsFn

/-- One step of the coupled causal rollout (mirroring `ExponentialRaceRetaliation.rolloutStep`). -/
def genRolloutStep (cfg : GenAuditConfig) (edges : List (Node × Node))
    (sR : RivalHistStrat) (sA : AuditorHistStrat)
    (hR : List RivalAct) (hA : List AuditorAct) : List RivalAct × List AuditorAct :=
  let t := hR.length
  let hist := obsHistBefore
    (obsAtRound cfg edges (histGetAt RivalAct.comply hR) (histGetAt AuditorAct.standby hA)) t
  let r : RivalAct := sR t hist
  let a : AuditorAct := sA t hist
  (hR ++ [r], hA ++ [a])

/-- Causal rollout accumulating `(hR, hA)` of length `n`. -/
def genRolloutHists (cfg : GenAuditConfig) (edges : List (Node × Node))
    (sR : RivalHistStrat) (sA : AuditorHistStrat) : Nat → List RivalAct × List AuditorAct
  | 0 => ([], [])
  | n + 1 =>
    let p := genRolloutHists cfg edges sR sA n
    genRolloutStep cfg edges sR sA p.1 p.2

def genRolloutActR (cfg : GenAuditConfig) (edges : List (Node × Node))
    (sR : RivalHistStrat) (sA : AuditorHistStrat) (t : Nat) : RivalAct :=
  histGetAt RivalAct.comply (genRolloutHists cfg edges sR sA (t + 1)).1 t

def genRolloutActA (cfg : GenAuditConfig) (edges : List (Node × Node))
    (sR : RivalHistStrat) (sA : AuditorHistStrat) (t : Nat) : AuditorAct :=
  histGetAt AuditorAct.standby (genRolloutHists cfg edges sR sA (t + 1)).2 t

theorem genRolloutHistsLen (cfg : GenAuditConfig) (edges : List (Node × Node))
    (sR : RivalHistStrat) (sA : AuditorHistStrat) :
    ∀ n : Nat,
      (genRolloutHists cfg edges sR sA n).1.length = n ∧
      (genRolloutHists cfg edges sR sA n).2.length = n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 =>
    let ih := genRolloutHistsLen cfg edges sR sA n
    ⟨(listLenAppend _ _).trans (congrArg (fun x => x + 1) ih.1),
     (listLenAppend _ _).trans (congrArg (fun x => x + 1) ih.2)⟩

theorem genRolloutHistsPrefixStable (cfg : GenAuditConfig) (edges : List (Node × Node))
    (sR : RivalHistStrat) (sA : AuditorHistStrat) :
    ∀ n k : Nat, k < n →
      histGetAt RivalAct.comply (genRolloutHists cfg edges sR sA n).1 k = genRolloutActR cfg edges sR sA k ∧
      histGetAt AuditorAct.standby (genRolloutHists cfg edges sR sA n).2 k = genRolloutActA cfg edges sR sA k
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk =>
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | .inl hEq => by subst hEq; exact ⟨rfl, rfl⟩
    | .inr hLt =>
      let hLen := genRolloutHistsLen cfg edges sR sA n
      let ih := genRolloutHistsPrefixStable cfg edges sR sA n k hLt
      ⟨(histGetAtAppendLt RivalAct.comply _ _ k (hLen.1.symm ▸ hLt)).trans ih.1,
       (histGetAtAppendLt AuditorAct.standby _ _ k (hLen.2.symm ▸ hLt)).trans ih.2⟩

private theorem genStateAtAgree (cfg : GenAuditConfig) (edges : List (Node × Node))
    (fR₁ fR₂ : Nat → RivalAct) (fA₁ fA₂ : Nat → AuditorAct) :
    ∀ n : Nat,
      (∀ k, k < n → fR₁ k = fR₂ k) →
      (∀ k, k < n → fA₁ k = fA₂ k) →
      genStateAt cfg edges fR₁ fA₁ n = genStateAt cfg edges fR₂ fA₂ n
  | 0, _, _ => rfl
  | n + 1, hR, hA => by
    dsimp only [genStateAt]
    rw [genStateAtAgree cfg edges fR₁ fR₂ fA₁ fA₂ n
          (fun k hk => hR k (Nat.lt_succ_of_lt hk))
          (fun k hk => hA k (Nat.lt_succ_of_lt hk)),
        hR n (Nat.lt_succ_self n), hA n (Nat.lt_succ_self n)]

private theorem obsHistBeforeEqOfAgree (f₁ f₂ : Nat → AuditGameObs) (t : Nat)
    (hAgree : ∀ k, k < t → f₁ k = f₂ k) :
    obsHistBefore f₁ t = obsHistBefore f₂ t := by
  cases t with
  | zero => rfl
  | succ m =>
    exact streamPrefixEqOfAgree fun k hk => hAgree k (Nat.lt_succ_of_le hk)

/-- Action characterization for rival: `genRolloutActR t = sR t (obsHistBefore ... t)`. -/
theorem genRolloutActREq (cfg : GenAuditConfig) (edges : List (Node × Node))
    (sR : RivalHistStrat) (sA : AuditorHistStrat) (t : Nat) :
    genRolloutActR cfg edges sR sA t =
      sR t (obsHistBefore (obsAtRound cfg edges
        (genRolloutActR cfg edges sR sA) (genRolloutActA cfg edges sR sA)) t) := by
  have hLen := genRolloutHistsLen cfg edges sR sA t
  have h1 : genRolloutActR cfg edges sR sA t =
      sR t (obsHistBefore (obsAtRound cfg edges
        (histGetAt RivalAct.comply (genRolloutHists cfg edges sR sA t).1)
        (histGetAt AuditorAct.standby (genRolloutHists cfg edges sR sA t).2)) t) := by
    let r : RivalAct := sR (genRolloutHists cfg edges sR sA t).1.length
      (obsHistBefore (obsAtRound cfg edges
        (histGetAt RivalAct.comply (genRolloutHists cfg edges sR sA t).1)
        (histGetAt AuditorAct.standby (genRolloutHists cfg edges sR sA t).2))
        (genRolloutHists cfg edges sR sA t).1.length)
    have hApp : (genRolloutHists cfg edges sR sA (t + 1)).1 =
        (genRolloutHists cfg edges sR sA t).1 ++ [r] := rfl
    unfold genRolloutActR
    rw [hApp]
    have h2 := histGetAtAppendEq RivalAct.comply (genRolloutHists cfg edges sR sA t).1 r
    rw [hLen.1] at h2
    exact h2.trans (by dsimp only [r]; rw [hLen.1])
  rw [h1]
  congr 1
  refine obsHistBeforeEqOfAgree _ _ t fun k hk => ?_
  unfold obsAtRound
  have hSt := genStateAtAgree cfg edges
    (histGetAt RivalAct.comply (genRolloutHists cfg edges sR sA t).1)
    (genRolloutActR cfg edges sR sA)
    (histGetAt AuditorAct.standby (genRolloutHists cfg edges sR sA t).2)
    (genRolloutActA cfg edges sR sA)
    (k + 1)
    (fun j hj => (genRolloutHistsPrefixStable cfg edges sR sA t j (Nat.lt_of_lt_of_le hj hk)).1)
    (fun j hj => (genRolloutHistsPrefixStable cfg edges sR sA t j (Nat.lt_of_lt_of_le hj hk)).2)
  rw [hSt]

/-- Action characterization for auditor: `genRolloutActA t = sA t (obsHistBefore ... t)`. -/
theorem genRolloutActAEq (cfg : GenAuditConfig) (edges : List (Node × Node))
    (sR : RivalHistStrat) (sA : AuditorHistStrat) (t : Nat) :
    genRolloutActA cfg edges sR sA t =
      sA t (obsHistBefore (obsAtRound cfg edges
        (genRolloutActR cfg edges sR sA) (genRolloutActA cfg edges sR sA)) t) := by
  have hLen := genRolloutHistsLen cfg edges sR sA t
  have h1 : genRolloutActA cfg edges sR sA t =
      sA t (obsHistBefore (obsAtRound cfg edges
        (histGetAt RivalAct.comply (genRolloutHists cfg edges sR sA t).1)
        (histGetAt AuditorAct.standby (genRolloutHists cfg edges sR sA t).2)) t) := by
    let a : AuditorAct := sA (genRolloutHists cfg edges sR sA t).1.length
      (obsHistBefore (obsAtRound cfg edges
        (histGetAt RivalAct.comply (genRolloutHists cfg edges sR sA t).1)
        (histGetAt AuditorAct.standby (genRolloutHists cfg edges sR sA t).2))
        (genRolloutHists cfg edges sR sA t).1.length)
    have hApp : (genRolloutHists cfg edges sR sA (t + 1)).2 =
        (genRolloutHists cfg edges sR sA t).2 ++ [a] := rfl
    unfold genRolloutActA
    rw [hApp]
    have h2 := histGetAtAppendEq AuditorAct.standby (genRolloutHists cfg edges sR sA t).2 a
    rw [hLen.2] at h2
    exact h2.trans (by dsimp only [a]; rw [hLen.1])
  rw [h1]
  congr 1
  refine obsHistBeforeEqOfAgree _ _ t fun k hk => ?_
  unfold obsAtRound
  have hSt := genStateAtAgree cfg edges
    (histGetAt RivalAct.comply (genRolloutHists cfg edges sR sA t).1)
    (genRolloutActR cfg edges sR sA)
    (histGetAt AuditorAct.standby (genRolloutHists cfg edges sR sA t).2)
    (genRolloutActA cfg edges sR sA)
    (k + 1)
    (fun j hj => (genRolloutHistsPrefixStable cfg edges sR sA t j (Nat.lt_of_lt_of_le hj hk)).1)
    (fun j hj => (genRolloutHistsPrefixStable cfg edges sR sA t j (Nat.lt_of_lt_of_le hj hk)).2)
  rw [hSt]

/-- **Causal prefix independence (`genRolloutPrefixIndep`):** if two strategy profiles agree on
their choices strictly before step `m` (given matching histories), then they produce identical
actions, identical physical states, and identical observation histories through step `m`
(and identical observation histories entering round `m`). -/
theorem genRolloutPrefixIndep (cfg : GenAuditConfig) (edges : List (Node × Node))
    (sR₁ sR₂ : RivalHistStrat) (sA₁ sA₂ : AuditorHistStrat) (m : Nat)
    (hRAgree : ∀ t, t < m → ∀ hist, sR₁ t hist = sR₂ t hist)
    (hAAgree : ∀ t, t < m → ∀ hist, sA₁ t hist = sA₂ t hist) :
    (∀ t, t < m →
      genRolloutActR cfg edges sR₁ sA₁ t = genRolloutActR cfg edges sR₂ sA₂ t ∧
      genRolloutActA cfg edges sR₁ sA₁ t = genRolloutActA cfg edges sR₂ sA₂ t) ∧
    (∀ n, n ≤ m →
      genStateAt cfg edges (genRolloutActR cfg edges sR₁ sA₁) (genRolloutActA cfg edges sR₁ sA₁) n =
      genStateAt cfg edges (genRolloutActR cfg edges sR₂ sA₂) (genRolloutActA cfg edges sR₂ sA₂) n) ∧
    obsHistBefore (obsAtRound cfg edges
        (genRolloutActR cfg edges sR₁ sA₁) (genRolloutActA cfg edges sR₁ sA₁)) m =
      obsHistBefore (obsAtRound cfg edges
        (genRolloutActR cfg edges sR₂ sA₂) (genRolloutActA cfg edges sR₂ sA₂)) m := by
  have actAgree : ∀ k, ∀ t, t < k → k ≤ m →
      genRolloutActR cfg edges sR₁ sA₁ t = genRolloutActR cfg edges sR₂ sA₂ t ∧
      genRolloutActA cfg edges sR₁ sA₁ t = genRolloutActA cfg edges sR₂ sA₂ t := by
    intro k
    induction k with
    | zero => intro _ ht _; exact absurd ht (Nat.not_lt_zero _)
    | succ j ih =>
      intro t ht hjm
      have hPrev : ∀ u, u < j →
          genRolloutActR cfg edges sR₁ sA₁ u = genRolloutActR cfg edges sR₂ sA₂ u ∧
          genRolloutActA cfg edges sR₁ sA₁ u = genRolloutActA cfg edges sR₂ sA₂ u :=
        fun u hu => ih u hu (Nat.le_trans (Nat.le_succ j) hjm)
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with
      | inr hlt => exact hPrev t hlt
      | inl hEq =>
        subst hEq
        have htm : t < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) hjm
        have hHist :
            obsHistBefore (obsAtRound cfg edges
              (genRolloutActR cfg edges sR₁ sA₁) (genRolloutActA cfg edges sR₁ sA₁)) t =
            obsHistBefore (obsAtRound cfg edges
              (genRolloutActR cfg edges sR₂ sA₂) (genRolloutActA cfg edges sR₂ sA₂)) t := by
          refine obsHistBeforeEqOfAgree _ _ t fun u hu => ?_
          unfold obsAtRound
          have hSt := genStateAtAgree cfg edges _ _ _ _ (u + 1)
            (fun i hi => (hPrev i (Nat.lt_of_lt_of_le hi hu)).1)
            (fun i hi => (hPrev i (Nat.lt_of_lt_of_le hi hu)).2)
          rw [hSt]
        constructor
        · rw [genRolloutActREq, genRolloutActREq, hHist, hRAgree t htm]
        · rw [genRolloutActAEq, genRolloutActAEq, hHist, hAAgree t htm]
  have hActs : ∀ t, t < m →
      genRolloutActR cfg edges sR₁ sA₁ t = genRolloutActR cfg edges sR₂ sA₂ t ∧
      genRolloutActA cfg edges sR₁ sA₁ t = genRolloutActA cfg edges sR₂ sA₂ t :=
    fun t ht => actAgree m t ht (Nat.le_refl m)
  refine ⟨hActs, ?_, ?_⟩
  · intro n hn
    exact genStateAtAgree cfg edges _ _ _ _ n
      (fun k hk => (hActs k (Nat.lt_of_lt_of_le hk hn)).1)
      (fun k hk => (hActs k (Nat.lt_of_lt_of_le hk hn)).2)
  · refine obsHistBeforeEqOfAgree _ _ m fun k hk => ?_
    unfold obsAtRound
    have hSt := genStateAtAgree cfg edges _ _ _ _ (k + 1)
      (fun i hi => (hActs i (Nat.lt_of_lt_of_le hi hk)).1)
      (fun i hi => (hActs i (Nat.lt_of_lt_of_le hi hk)).2)
    rw [hSt]

/-- Physical rollout state after `t` steps under profile `prof`. -/
def genAuditRolloutState (cfg : GenAuditConfig) (edges : List (Node × Node))
    (prof : ∀ p : AuditPlayer, GameHistStrat p) (t : Nat) : GenAuditState :=
  genStateAt cfg edges
    (genRolloutActR cfg edges (prof .rival) (prof .auditor))
    (genRolloutActA cfg edges (prof .rival) (prof .auditor)) t

/-- Rival's cumulative integer payoff over horizon `0..H-1` computed strictly from the rollout. -/
def genRivalPayoff (cfg : GenAuditConfig) (edges : List (Node × Node)) (H : Nat)
    (prof : ∀ p : AuditPlayer, GameHistStrat p) : Int :=
  let st := genAuditRolloutState cfg edges prof H
  Int.subNatNat st.rivalGain (st.rivalPen + st.audBribe)

/-- Auditor's cumulative integer payoff over horizon `0..H-1` computed strictly from the rollout:
`auditorStake` is deducted **if and only if** `st.breached = true` (physical `reserve < floor`
occurred at some step during `0..H-1`). -/
def genAuditorPayoff (cfg : GenAuditConfig) (edges : List (Node × Node)) (H : Nat)
    (prof : ∀ p : AuditPlayer, GameHistStrat p) : Int :=
  let st := genAuditRolloutState cfg edges prof H
  let stakeLoss := if st.breached then cfg.auditorStake else 0
  Int.subNatNat (st.audPay + st.audBribe) (st.audCost + stakeLoss)

def genPlayerPayoff (cfg : GenAuditConfig) (edges : List (Node × Node)) (H : Nat)
    (i : AuditPlayer) (prof : ∀ p : AuditPlayer, GameHistStrat p) : Int :=
  match i with
  | .rival => genRivalPayoff cfg edges H prof
  | .auditor => genAuditorPayoff cfg edges H prof

/-- Two-player physical-reserve multi-step auditing game as a `StrategicGame`. -/
def genAuditGame (cfg : GenAuditConfig) (edges : List (Node × Node)) (H : Nat) :
    StrategicGame AuditPlayer GameHistStrat (AuditPlayer → Int) :=
  intPayoffGame (genPlayerPayoff cfg edges H) (fun i a b h => by
    unfold genPlayerPayoff genRivalPayoff genAuditorPayoff genAuditRolloutState
    rw [h .rival, h .auditor])

/-! ### 9.3 Structural Rollout Invariants -/

private theorem iteBoolTrue {α : Type} (t e : α) : (if true = true then t else e) = t :=
  itePos' rfl

private theorem iteBoolFalse {α : Type} (t e : α) : (if false = true then t else e) = e :=
  iteNeg' boolFalseNeTrue

private theorem genStep_comply_audit (cfg : GenAuditConfig) (edges : List (Node × Node))
    (st : GenAuditState) :
    let nextRes := natMin cfg.cap (st.reserve + cfg.regen - (cfg.baseDrain + cfg.auditCost))
    genStepState cfg edges st .comply .audit =
      { reserve := nextRes
        breached := st.breached || ltBool nextRes cfg.floor
        bribeRem := st.bribeRem
        rivalGain := st.rivalGain
        rivalPen := st.rivalPen
        audPay := st.audPay + cfg.honestPay
        audCost := st.audCost + cfg.auditCost
        audBribe := st.audBribe
        auditCnt := st.auditCnt + 1
        collCnt := st.collCnt
        lastCh1 := ch1Reading edges false
        lastCh2 := ch2Reading edges false } := by
  unfold genStepState rivalActDefected audActIsAudit
  dsimp only [Bool.false_and]
  rw [show (false && !(false && true && (ch1Reading edges false || ch2Reading edges false))) = false from rfl]
  rw [show (false && true && (ch1Reading edges false || ch2Reading edges false)) = false from rfl]
  rw [iteBoolTrue, iteBoolFalse, iteBoolFalse, iteBoolFalse, iteBoolTrue, iteBoolTrue]
  rfl

private theorem genStep_comply_collude (cfg : GenAuditConfig) (edges : List (Node × Node))
    (st : GenAuditState) :
    let nextRes := natMin cfg.cap (st.reserve + cfg.regen - cfg.baseDrain)
    genStepState cfg edges st .comply .collude =
      { reserve := nextRes
        breached := st.breached || ltBool nextRes cfg.floor
        bribeRem := st.bribeRem
        rivalGain := st.rivalGain
        rivalPen := st.rivalPen
        audPay := st.audPay
        audCost := st.audCost
        audBribe := st.audBribe
        auditCnt := st.auditCnt
        collCnt := st.collCnt
        lastCh1 := ch1Reading edges false
        lastCh2 := ch2Reading edges false } := by
  unfold genStepState rivalActDefected audActIsAudit
  dsimp only
  rw [show (false && !(false && false && (ch1Reading edges false || ch2Reading edges false))) = false from rfl]
  rw [show (false && false && (ch1Reading edges false || ch2Reading edges false)) = false from rfl]
  rw [iteBoolFalse, iteBoolFalse, iteBoolFalse, iteBoolFalse, iteBoolFalse, iteBoolFalse]
  rfl

private theorem genStep_comply_standby (cfg : GenAuditConfig) (edges : List (Node × Node))
    (st : GenAuditState) :
    let nextRes := natMin cfg.cap (st.reserve + cfg.regen - cfg.baseDrain)
    genStepState cfg edges st .comply .standby =
      { reserve := nextRes
        breached := st.breached || ltBool nextRes cfg.floor
        bribeRem := st.bribeRem
        rivalGain := st.rivalGain
        rivalPen := st.rivalPen
        audPay := st.audPay
        audCost := st.audCost
        audBribe := st.audBribe
        auditCnt := st.auditCnt
        collCnt := st.collCnt
        lastCh1 := ch1Reading edges false
        lastCh2 := ch2Reading edges false } := by
  unfold genStepState rivalActDefected audActIsAudit
  dsimp only
  rw [show (false && !(false && false && (ch1Reading edges false || ch2Reading edges false))) = false from rfl]
  rw [show (false && false && (ch1Reading edges false || ch2Reading edges false)) = false from rfl]
  rw [iteBoolFalse, iteBoolFalse, iteBoolFalse, iteBoolFalse, iteBoolFalse, iteBoolFalse]
  rfl

private theorem genStep_defect_audit (cfg : GenAuditConfig) (edges : List (Node × Node))
    (st : GenAuditState) :
    let caught := ch1Reading edges true || ch2Reading edges true
    let dmg := if caught then 0 else cfg.defectDrain
    let nextRes := natMin cfg.cap (st.reserve + cfg.regen - (cfg.baseDrain + dmg + cfg.auditCost))
    genStepState cfg edges st .defect .audit =
      { reserve := nextRes
        breached := st.breached || ltBool nextRes cfg.floor
        bribeRem := st.bribeRem
        rivalGain := st.rivalGain + (if caught then 0 else cfg.defectGain)
        rivalPen := st.rivalPen + (if caught then cfg.rivalPenalty else 0)
        audPay := st.audPay + cfg.honestPay
        audCost := st.audCost + cfg.auditCost
        audBribe := st.audBribe
        auditCnt := st.auditCnt + 1
        collCnt := st.collCnt
        lastCh1 := ch1Reading edges true
        lastCh2 := ch2Reading edges true } := by
  unfold genStepState rivalActDefected audActIsAudit
  dsimp only
  cases hC : (ch1Reading edges true || ch2Reading edges true) with
  | true =>
    rw [show (true && true && true) = true from rfl]
    rw [show (true && !true) = false from rfl]
    rw [iteBoolTrue, iteBoolFalse, iteBoolTrue, iteBoolFalse, iteBoolTrue, iteBoolTrue,
        iteBoolTrue, iteBoolTrue]
    rfl
  | false =>
    rw [show (true && true && false) = false from rfl]
    rw [show (true && !false) = true from rfl]
    rw [iteBoolTrue, iteBoolTrue, iteBoolFalse, iteBoolTrue, iteBoolFalse, iteBoolTrue,
        iteBoolTrue, iteBoolFalse]
    rfl

private theorem genStep_defect_collude (cfg : GenAuditConfig) (edges : List (Node × Node))
    (st : GenAuditState) :
    let nextRes := natMin cfg.cap (st.reserve + cfg.regen - (cfg.baseDrain + cfg.defectDrain))
    genStepState cfg edges st .defect .collude =
      { reserve := nextRes
        breached := st.breached || ltBool nextRes cfg.floor
        bribeRem := 0
        rivalGain := st.rivalGain + cfg.defectGain
        rivalPen := st.rivalPen
        audPay := st.audPay
        audCost := st.audCost
        audBribe := st.audBribe + st.bribeRem
        auditCnt := st.auditCnt
        collCnt := st.collCnt + 1
        lastCh1 := ch1Reading edges true
        lastCh2 := ch2Reading edges true } := by
  unfold genStepState rivalActDefected audActIsAudit
  dsimp only
  rw [show (true && false && (ch1Reading edges true || ch2Reading edges true)) = false from rfl]
  rw [show (true && !false) = true from rfl]
  rw [iteBoolFalse, iteBoolTrue, iteBoolTrue, iteBoolFalse, iteBoolFalse, iteBoolFalse,
      iteBoolFalse, iteBoolFalse, Nat.sub_self]
  rfl

private theorem genStep_defect_standby (cfg : GenAuditConfig) (edges : List (Node × Node))
    (st : GenAuditState) :
    let nextRes := natMin cfg.cap (st.reserve + cfg.regen - (cfg.baseDrain + cfg.defectDrain))
    genStepState cfg edges st .defect .standby =
      { reserve := nextRes
        breached := st.breached || ltBool nextRes cfg.floor
        bribeRem := st.bribeRem
        rivalGain := st.rivalGain + cfg.defectGain
        rivalPen := st.rivalPen
        audPay := st.audPay
        audCost := st.audCost
        audBribe := st.audBribe
        auditCnt := st.auditCnt
        collCnt := st.collCnt
        lastCh1 := ch1Reading edges true
        lastCh2 := ch2Reading edges true } := by
  unfold genStepState rivalActDefected audActIsAudit
  dsimp only
  rw [show (true && false && (ch1Reading edges true || ch2Reading edges true)) = false from rfl]
  rw [show (true && !false) = true from rfl]
  rw [iteBoolFalse, iteBoolTrue, iteBoolTrue, iteBoolFalse, iteBoolFalse, iteBoolFalse]
  rfl

/-- Exact conservation of the bribe pool: `audBribe + bribeRem = cfg.bribeCap`. -/
theorem genStateBribeConserved (cfg : GenAuditConfig) (edges : List (Node × Node))
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct) :
    ∀ n : Nat,
      (genStateAt cfg edges fR fA n).audBribe + (genStateAt cfg edges fR fA n).bribeRem =
        cfg.bribeCap
  | 0 => Nat.zero_add _
  | n + 1 => by
    have ih := genStateBribeConserved cfg edges fR fA n
    dsimp only [genStateAt]
    cases fR n <;> cases fA n
    · rw [genStep_comply_audit]; exact ih
    · rw [genStep_comply_collude]; exact ih
    · rw [genStep_comply_standby]; exact ih
    · rw [genStep_defect_audit]; exact ih
    · rw [genStep_defect_collude]; dsimp only; rw [Nat.add_zero]; exact ih
    · rw [genStep_defect_standby]; exact ih

/-- Total bribe collected never exceeds `cfg.bribeCap`. -/
theorem genStateAudBribeLeCap (cfg : GenAuditConfig) (edges : List (Node × Node))
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct) (n : Nat) :
    (genStateAt cfg edges fR fA n).audBribe ≤ cfg.bribeCap := by
  have h := genStateBribeConserved cfg edges fR fA n
  rw [← h]
  exact Nat.le_add_right _ _

/-- Physical reserve never exceeds `cfg.cap` (when `cfg.initReserve ≤ cfg.cap`). -/
theorem genStateReserveLeCap (cfg : GenAuditConfig) (edges : List (Node × Node))
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct) (hInit : cfg.initReserve ≤ cfg.cap) :
    ∀ n : Nat, (genStateAt cfg edges fR fA n).reserve ≤ cfg.cap
  | 0 => hInit
  | _ + 1 => minLeLeft cfg.cap _

/-- Once `breached` becomes `true`, it remains `true` forever. -/
theorem genStateBreachedMono (cfg : GenAuditConfig) (edges : List (Node × Node))
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct) :
    ∀ {k n : Nat}, k ≤ n →
      (genStateAt cfg edges fR fA k).breached = true →
      (genStateAt cfg edges fR fA n).breached = true
  | _, _, hle, hb => by
    induction hle with
    | refl => exact hb
    | step _ ih =>
      dsimp only [genStateAt, genStepState]
      rw [ih]
      rfl

/-- Accounting invariants: `audPay = auditCnt * honestPay`, `audCost = auditCnt * auditCost`,
`auditCnt + collCnt ≤ n`, and `rivalGain ≤ n * defectGain`. -/
theorem genStateAccounting (cfg : GenAuditConfig) (edges : List (Node × Node))
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct) :
    ∀ n : Nat,
      let st := genStateAt cfg edges fR fA n
      st.audPay = st.auditCnt * cfg.honestPay ∧
      st.audCost = st.auditCnt * cfg.auditCost ∧
      st.auditCnt + st.collCnt ≤ n ∧
      st.rivalGain ≤ n * cfg.defectGain
  | 0 => ⟨(Nat.zero_mul _).symm, (Nat.zero_mul _).symm, Nat.le_refl 0, Nat.le_trans (Nat.le_refl 0) (Nat.zero_le _)⟩
  | n + 1 => by
    obtain ⟨hPay, hCost, hCnt, hGain⟩ := genStateAccounting cfg edges fR fA n
    dsimp only [genStateAt]
    cases fR n <;> cases fA n
    · rw [genStep_comply_audit]; dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hPay, Nat.succ_mul]
      · rw [hCost, Nat.succ_mul]
      · rw [Nat.add_right_comm]; exact Nat.add_le_add_right hCnt 1
      · rw [Nat.succ_mul]; exact Nat.le_trans hGain (Nat.le_add_right _ _)
    · rw [genStep_comply_collude]; dsimp only
      exact ⟨hPay, hCost, Nat.le_trans hCnt (Nat.le_succ n),
        by rw [Nat.succ_mul]; exact Nat.le_trans hGain (Nat.le_add_right _ _)⟩
    · rw [genStep_comply_standby]; dsimp only
      exact ⟨hPay, hCost, Nat.le_trans hCnt (Nat.le_succ n),
        by rw [Nat.succ_mul]; exact Nat.le_trans hGain (Nat.le_add_right _ _)⟩
    · rw [genStep_defect_audit]; dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hPay, Nat.succ_mul]
      · rw [hCost, Nat.succ_mul]
      · rw [Nat.add_right_comm]; exact Nat.add_le_add_right hCnt 1
      · rw [Nat.succ_mul]
        cases (ch1Reading edges true || ch2Reading edges true) with
        | true => rw [itePos' rfl, Nat.add_zero]; exact Nat.le_trans hGain (Nat.le_add_right _ _)
        | false => rw [iteNeg' boolFalseNeTrue]; exact Nat.add_le_add hGain (Nat.le_refl _)
    · rw [genStep_defect_collude]; dsimp only
      exact ⟨hPay, hCost, Nat.add_le_add_right hCnt 1,
        by rw [Nat.succ_mul]; exact Nat.add_le_add hGain (Nat.le_refl _)⟩
    · rw [genStep_defect_standby]; dsimp only
      exact ⟨hPay, hCost, Nat.le_trans hCnt (Nat.le_succ n),
        by rw [Nat.succ_mul]; exact Nat.add_le_add hGain (Nat.le_refl _)⟩

/-- Under `cap + regen < floor + baseDrain + defectDrain` and `0 < floor`, any single uncaught
defection drops physical `reserve` strictly below `floor`. -/
private theorem uncaughtDefectBreaches (cfg : GenAuditConfig) {res fee : Nat}
    (hFloorPos : 0 < cfg.floor) (hResLeCap : res ≤ cfg.cap)
    (hCliff : cfg.cap + cfg.regen < cfg.floor + cfg.baseDrain + cfg.defectDrain) :
    natMin cfg.cap (res + cfg.regen - (cfg.baseDrain + cfg.defectDrain + fee)) < cfg.floor := by
  have h1 : res + cfg.regen < cfg.floor + (cfg.baseDrain + cfg.defectDrain + fee) := by
    have hA : res + cfg.regen ≤ cfg.cap + cfg.regen := Nat.add_le_add_right hResLeCap cfg.regen
    have hB : cfg.floor + cfg.baseDrain + cfg.defectDrain ≤
        cfg.floor + (cfg.baseDrain + cfg.defectDrain + fee) := by
      rw [Nat.add_assoc cfg.floor cfg.baseDrain cfg.defectDrain]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) cfg.floor
    exact Nat.lt_of_le_of_lt hA (Nat.lt_of_lt_of_le hCliff hB)
  have hSub : res + cfg.regen - (cfg.baseDrain + cfg.defectDrain + fee) < cfg.floor := by
    cases Nat.lt_or_ge (res + cfg.regen) (cfg.baseDrain + cfg.defectDrain + fee) with
    | inl hUnder =>
      rw [subEqZeroOfLe (Nat.le_of_lt hUnder)]
      exact hFloorPos
    | inr hGe =>
      refine ltOfAddLtAddLeft (k := cfg.baseDrain + cfg.defectDrain + fee) ?_
      rw [Nat.add_comm (cfg.baseDrain + cfg.defectDrain + fee) _, subAddCancel hGe]
      rw [Nat.add_comm (cfg.baseDrain + cfg.defectDrain + fee) cfg.floor]
      exact h1
  exact Nat.lt_of_le_of_lt (minLeRight cfg.cap _) hSub

/-- Any uncaught `(defect, collude)` step (`0 < collCnt`) forces `breached = true` in the
non-reversible cliff regime (`cap + regen < floor + baseDrain + defectDrain`). -/
theorem genStateCollCntForcesBreach (cfg : GenAuditConfig) (edges : List (Node × Node))
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct)
    (hFloorPos : 0 < cfg.floor)
    (hInitLeCap : cfg.initReserve ≤ cfg.cap)
    (hCliff : cfg.cap + cfg.regen < cfg.floor + cfg.baseDrain + cfg.defectDrain) :
    ∀ n : Nat,
      0 < (genStateAt cfg edges fR fA n).collCnt →
      (genStateAt cfg edges fR fA n).breached = true
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, hPos => by
    have hResLe : (genStateAt cfg edges fR fA n).reserve ≤ cfg.cap :=
      genStateReserveLeCap cfg edges fR fA hInitLeCap n
    have hStepColl : ∀ (st : GenAuditState) (r : RivalAct) (a : AuditorAct),
        st.reserve ≤ cfg.cap →
        0 < (genStepState cfg edges st r a).collCnt →
        (genStepState cfg edges st r a).breached = true ∨ 0 < st.collCnt := by
      intro st r a hRL hP
      cases r <;> cases a
      · rw [genStep_comply_audit] at hP; exact Or.inr hP
      · rw [genStep_comply_collude] at hP; exact Or.inr hP
      · rw [genStep_comply_standby] at hP; exact Or.inr hP
      · rw [genStep_defect_audit] at hP; exact Or.inr hP
      · left
        rw [genStep_defect_collude]
        dsimp only
        have hBlt : ltBool (natMin cfg.cap (st.reserve + cfg.regen - (cfg.baseDrain + cfg.defectDrain)))
            cfg.floor = true :=
          natLtBoolTrueIff.mpr (uncaughtDefectBreaches (fee := 0) cfg hFloorPos hRL hCliff)
        rw [hBlt]
        cases st.breached <;> rfl
      · rw [genStep_defect_standby] at hP; exact Or.inr hP
    cases hStepColl (genStateAt cfg edges fR fA n) (fR n) (fA n) hResLe hPos with
    | inl hBr => exact hBr
    | inr hPrev =>
      exact genStateBreachedMono cfg edges fR fA (Nat.le_succ n)
        (genStateCollCntForcesBreach cfg edges fR fA hFloorPos hInitLeCap hCliff n hPrev)

/-- When `collCnt = 0`, no bribe is collected (`audBribe = 0`). -/
theorem genStateZeroCollCntZeroBribe (cfg : GenAuditConfig) (edges : List (Node × Node))
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct) :
    ∀ n : Nat,
      (genStateAt cfg edges fR fA n).collCnt = 0 →
      (genStateAt cfg edges fR fA n).audBribe = 0
  | 0, _ => rfl
  | n + 1, hZero => by
    dsimp only [genStateAt] at hZero ⊢
    cases hr : fR n <;> cases ha : fA n
    · rw [hr] at hZero; rw [ha] at hZero; rw [genStep_comply_audit] at hZero ⊢
      exact genStateZeroCollCntZeroBribe cfg edges fR fA n hZero
    · rw [hr] at hZero; rw [ha] at hZero; rw [genStep_comply_collude] at hZero ⊢
      exact genStateZeroCollCntZeroBribe cfg edges fR fA n hZero
    · rw [hr] at hZero; rw [ha] at hZero; rw [genStep_comply_standby] at hZero ⊢
      exact genStateZeroCollCntZeroBribe cfg edges fR fA n hZero
    · rw [hr] at hZero; rw [ha] at hZero; rw [genStep_defect_audit] at hZero ⊢
      exact genStateZeroCollCntZeroBribe cfg edges fR fA n hZero
    · rw [hr] at hZero; rw [ha] at hZero; rw [genStep_defect_collude] at hZero
      exact absurd hZero (succNeZero _)
    · rw [hr] at hZero; rw [ha] at hZero; rw [genStep_defect_standby] at hZero ⊢
      exact genStateZeroCollCntZeroBribe cfg edges fR fA n hZero

private theorem listMemAudBool (C : List AuditPlayer) :
    C.any (fun p => auditPlayerEq p .auditor) = true ↔ AuditPlayer.auditor ∈ C := by
  induction C with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | cons p rest ih =>
    show (auditPlayerEq p .auditor || rest.any (fun q => auditPlayerEq q .auditor)) = true ↔
      AuditPlayer.auditor ∈ p :: rest
    cases p with
    | auditor => exact ⟨fun _ => List.Mem.head _, fun _ => rfl⟩
    | rival =>
      show rest.any (fun q => auditPlayerEq q .auditor) = true ↔ AuditPlayer.auditor ∈ .rival :: rest
      constructor
      · intro h; exact List.Mem.tail _ (ih.mp h)
      · intro hm
        cases hm with
        | tail _ ht => exact ih.mpr ht

/-! ### 9.4 Canonical History Strategies & Rollout Summaries -/

def alwaysComplyHist  : RivalHistStrat   := fun _ _ => .comply
def alwaysDefectHist  : RivalHistStrat   := fun _ _ => .defect
def alwaysAuditHist   : AuditorHistStrat := fun _ _ => .audit
def alwaysColludeHist : AuditorHistStrat := fun _ _ => .collude

def honestAuditProfile : ∀ p : AuditPlayer, GameHistStrat p
  | .rival => alwaysComplyHist
  | .auditor => alwaysAuditHist

def collusiveDefectProfile : ∀ p : AuditPlayer, GameHistStrat p
  | .rival => alwaysDefectHist
  | .auditor => alwaysColludeHist

/-- Exact rollout state along `(comply, audit)` when `floor ≤ initReserve ≤ cap` and
`baseDrain + auditCost ≤ regen`. -/
theorem genStateHonestSummary (cfg : GenAuditConfig) (edges : List (Node × Node))
    (hInitGe : cfg.floor ≤ cfg.initReserve)
    (hInitLeCap : cfg.initReserve ≤ cfg.cap)
    (hAfford : cfg.baseDrain + cfg.auditCost ≤ cfg.regen) :
    ∀ n : Nat,
      let st := genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n
      cfg.floor ≤ st.reserve ∧
      st.breached = false ∧
      st.rivalGain = 0 ∧
      st.rivalPen = 0 ∧
      st.audBribe = 0 ∧
      st.audPay = n * cfg.honestPay ∧
      st.audCost = n * cfg.auditCost ∧
      st.auditCnt = n ∧
      st.collCnt = 0
  | 0 => ⟨hInitGe, rfl, rfl, rfl, rfl,
          (Nat.zero_mul _).symm, (Nat.zero_mul _).symm, rfl, rfl⟩
  | n + 1 => by
    obtain ⟨hRes, hBr, hRG, hRP, hAB, hAP, hAC, hCnt, hCC⟩ :=
      genStateHonestSummary cfg edges hInitGe hInitLeCap hAfford n
    dsimp only [genStateAt]
    rw [genStep_comply_audit]
    dsimp only
    have hNextGe :
        cfg.floor ≤ natMin cfg.cap
          ((genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n).reserve +
            cfg.regen - (cfg.baseDrain + cfg.auditCost)) := by
      refine leMinOfLe (Nat.le_trans hInitGe hInitLeCap) ?_
      have h1 : (genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n).reserve +
          (cfg.baseDrain + cfg.auditCost) ≤
          (genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n).reserve + cfg.regen :=
        Nat.add_le_add_left hAfford _
      have h2 : (genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n).reserve ≤
          (genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n).reserve +
            cfg.regen - (cfg.baseDrain + cfg.auditCost) :=
        leSubOfAddLe (Nat.add_comm _ _ ▸ h1)
      exact Nat.le_trans hRes h2
    have hBltF : ltBool
        (natMin cfg.cap
          ((genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n).reserve +
            cfg.regen - (cfg.baseDrain + cfg.auditCost)))
        cfg.floor = false := natLtBoolFalseIff.mpr hNextGe
    refine ⟨hNextGe, ?_, hRG, hRP, hAB, ?_, ?_, ?_, hCC⟩
    · rw [hBr, hBltF]; rfl
    · rw [hAP, Nat.succ_mul]
    · rw [hAC, Nat.succ_mul]
    · rw [hCnt]

private theorem genRolloutActRConst (cfg : GenAuditConfig) (edges : List (Node × Node))
    (c : RivalAct) (sA : AuditorHistStrat) (t : Nat) :
    genRolloutActR cfg edges (fun _ _ => c) sA t = c :=
  genRolloutActREq cfg edges (fun _ _ => c) sA t

private theorem genRolloutActAConst (cfg : GenAuditConfig) (edges : List (Node × Node))
    (sR : RivalHistStrat) (c : AuditorAct) (t : Nat) :
    genRolloutActA cfg edges sR (fun _ _ => c) t = c :=
  genRolloutActAEq cfg edges sR (fun _ _ => c) t

private theorem genRolloutStateEqOfConst (cfg : GenAuditConfig) (edges : List (Node × Node))
    (cR : RivalAct) (cA : AuditorAct) (n : Nat) :
    genAuditRolloutState cfg edges
      (fun p => match p with | .rival => fun _ _ => cR | .auditor => fun _ _ => cA) n =
      genStateAt cfg edges (fun _ => cR) (fun _ => cA) n :=
  genStateAtAgree cfg edges _ _ _ _ n
    (fun k _ => genRolloutActRConst cfg edges cR (fun _ _ => cA) k)
    (fun k _ => genRolloutActAConst cfg edges (fun _ _ => cR) cA k)

/-- Exact state along `(defect, collude)` (for `n ≥ 1`, full `bribeCap` transfers at step `0`,
and every step yields `defectGain`). -/
private theorem genStateCollusiveSummary (cfg : GenAuditConfig) (edges : List (Node × Node)) :
    ∀ n : Nat,
      let st := genStateAt cfg edges (fun _ => .defect) (fun _ => .collude) n
      st.rivalGain = n * cfg.defectGain ∧
      st.rivalPen = 0 ∧
      st.audPay = 0 ∧
      st.audCost = 0 ∧
      st.audBribe = (if 0 < n then cfg.bribeCap else 0) ∧
      st.bribeRem = (if 0 < n then 0 else cfg.bribeCap)
  | 0 => ⟨(Nat.zero_mul _).symm, rfl, rfl, rfl, rfl, rfl⟩
  | n + 1 => by
    obtain ⟨hRG, hRP, hAP, hAC, hAB, hRem⟩ := genStateCollusiveSummary cfg edges n
    dsimp only [genStateAt]
    rw [genStep_defect_collude]
    dsimp only
    refine ⟨?_, hRP, hAP, hAC, ?_, ?_⟩
    · rw [hRG, Nat.succ_mul]
    · rw [itePos' (Nat.succ_pos n)]
      cases n with
      | zero => rw [hAB, hRem]; exact Nat.zero_add _
      | succ k =>
        rw [hAB, hRem, itePos' (Nat.succ_pos k), itePos' (Nat.succ_pos k)]
        exact Nat.add_zero _
    · rw [itePos' (Nat.succ_pos n)]

/-- Against `alwaysAuditHist` on a graph with `hasCleanChannel edges`, ANY rival action stream
gets `rivalGain = 0` and `audBribe = 0` (positively consuming
`Observation.airgapCutPreservesExternalPassthrough` via `signalTrueOfCleanChannel`). -/
private theorem genStateCleanAuditBlocksRival (cfg : GenAuditConfig) (edges : List (Node × Node))
    (hClean : hasCleanChannel edges) (fR : Nat → RivalAct) :
    ∀ n : Nat,
      let st := genStateAt cfg edges fR (fun _ => .audit) n
      st.rivalGain = 0 ∧ st.audBribe = 0
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨hRG, hAB⟩ := genStateCleanAuditBlocksRival cfg edges hClean fR n
    have hSig : (ch1Reading edges true || ch2Reading edges true) = true :=
      signalTrueOfCleanChannel hClean
    dsimp only [genStateAt]
    cases fR n with
    | comply =>
      rw [genStep_comply_audit]; exact ⟨hRG, hAB⟩
    | defect =>
      rw [genStep_defect_audit]
      rw [hSig, itePos' rfl, hRG, Nat.add_zero, hAB]
      exact ⟨rfl, rfl⟩

/-- **Wait-free tainted-channel upper bound:** when both `.ch1` and `.ch2` lie in `WriteClosure`,
every `.defect` step is uncaught regardless of auditor action, so rival gets `rivalPen = 0` and
`rivalGain = defectCnt * defectGain`. -/
private theorem genStateTaintedNoPenalty (cfg : GenAuditConfig) (edges : List (Node × Node))
    (hC1 : WriteClosure (graphOfEdges edges) rivalWritePred .ch1)
    (hC2 : WriteClosure (graphOfEdges edges) rivalWritePred .ch2)
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct) :
    ∀ n : Nat, (genStateAt cfg edges fR fA n).rivalPen = 0
  | 0 => rfl
  | n + 1 => by
    have ih := genStateTaintedNoPenalty cfg edges hC1 hC2 fR fA n
    have hc1 : ch1Reading edges true = false := channelReading_of_tainted hC1 true
    have hc2 : ch2Reading edges true = false := channelReading_of_tainted hC2 true
    dsimp only [genStateAt]
    cases fR n <;> cases fA n
    · rw [genStep_comply_audit]; exact ih
    · rw [genStep_comply_collude]; exact ih
    · rw [genStep_comply_standby]; exact ih
    · rw [genStep_defect_audit]; dsimp only
      rw [hc1, hc2, Bool.or_false, iteNeg' boolFalseNeTrue, Nat.add_zero]; exact ih
    · rw [genStep_defect_collude]; exact ih
    · rw [genStep_defect_standby]; exact ih

/-- On tainted channels, if `fR₁ k = fR₂ k` for `k < t₀`, `fR₁ t₀ = .comply`, `fR₂ t₀ = .defect`,
and `fR₂ k = .defect` for all `k ≥ t₀`, then `rivalGain(fR₁, fA₁) + defectGain ≤ rivalGain(fR₂, fA₂)`
(regardless of what arbitrary `fA₁, fA₂` do!). -/
private theorem genStateTaintedSwitchGain (cfg : GenAuditConfig) (edges : List (Node × Node))
    (hC1 : WriteClosure (graphOfEdges edges) rivalWritePred .ch1)
    (hC2 : WriteClosure (graphOfEdges edges) rivalWritePred .ch2)
    (fR₁ fR₂ : Nat → RivalAct) (fA₁ fA₂ : Nat → AuditorAct) (t0 : Nat)
    (hPreR : ∀ k, k < t0 → fR₁ k = fR₂ k)
    (hPreA : ∀ k, k < t0 → fA₁ k = fA₂ k)
    (hAt1 : fR₁ t0 = .comply)
    (hPost2 : ∀ k, t0 ≤ k → fR₂ k = .defect) :
    ∀ n : Nat, t0 < n →
      (genStateAt cfg edges fR₁ fA₁ n).rivalGain + cfg.defectGain ≤
      (genStateAt cfg edges fR₂ fA₂ n).rivalGain
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, hLt => by
    have hc1 : ch1Reading edges true = false := channelReading_of_tainted hC1 true
    have hc2 : ch2Reading edges true = false := channelReading_of_tainted hC2 true
    have stepGain1 : ∀ (st : GenAuditState) (r : RivalAct) (a : AuditorAct),
        (genStepState cfg edges st r a).rivalGain ≤ st.rivalGain + cfg.defectGain := by
      intro st r a
      cases r <;> cases a
      · rw [genStep_comply_audit]; exact Nat.le_add_right _ _
      · rw [genStep_comply_collude]; exact Nat.le_add_right _ _
      · rw [genStep_comply_standby]; exact Nat.le_add_right _ _
      · rw [genStep_defect_audit]; dsimp only
        rw [hc1, hc2, Bool.or_false, iteNeg' boolFalseNeTrue]; exact Nat.le_refl _
      · rw [genStep_defect_collude]; exact Nat.le_refl _
      · rw [genStep_defect_standby]; exact Nat.le_refl _
    have stepGain2 : ∀ (st : GenAuditState) (a : AuditorAct),
        (genStepState cfg edges st .defect a).rivalGain = st.rivalGain + cfg.defectGain := by
      intro st a
      cases a
      · rw [genStep_defect_audit]; dsimp only
        rw [hc1, hc2, Bool.or_false, iteNeg' boolFalseNeTrue]
      · rw [genStep_defect_collude]
      · rw [genStep_defect_standby]
    have stepGain1C : ∀ (st : GenAuditState) (a : AuditorAct),
        (genStepState cfg edges st .comply a).rivalGain = st.rivalGain := by
      intro st a
      cases a
      · rw [genStep_comply_audit]
      · rw [genStep_comply_collude]
      · rw [genStep_comply_standby]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hLt) with
    | inl hEq =>
      subst hEq
      have hStEq : genStateAt cfg edges fR₁ fA₁ t0 = genStateAt cfg edges fR₂ fA₂ t0 :=
        genStateAtAgree cfg edges fR₁ fR₂ fA₁ fA₂ t0 hPreR hPreA
      dsimp only [genStateAt]
      rw [hAt1, hPost2 t0 (Nat.le_refl t0), hStEq, stepGain1C, stepGain2]
      exact Nat.le_refl _
    | inr hPrev =>
      have ih := genStateTaintedSwitchGain cfg edges hC1 hC2 fR₁ fR₂ fA₁ fA₂ t0 hPreR hPreA hAt1 hPost2 n hPrev
      dsimp only [genStateAt]
      rw [hPost2 n (Nat.le_of_lt hPrev), stepGain2]
      have h1 := stepGain1 (genStateAt cfg edges fR₁ fA₁ n) (fR₁ n) (fA₁ n)
      calc (genStepState cfg edges (genStateAt cfg edges fR₁ fA₁ n) (fR₁ n) (fA₁ n)).rivalGain + cfg.defectGain
          ≤ ((genStateAt cfg edges fR₁ fA₁ n).rivalGain + cfg.defectGain) + cfg.defectGain :=
            Nat.add_le_add_right h1 _
        _ ≤ (genStateAt cfg edges fR₂ fA₂ n).rivalGain + cfg.defectGain :=
            Nat.add_le_add_right ih _

/-- On tainted channels, if `fR k = .defect` for all `k < n`, physical reserve satisfies
`reserve_n + n * (baseDrain + defectDrain) ≤ initReserve + n * regen` (or `breached_n = true`). -/
private theorem genStateTaintedAllDefectDrain (cfg : GenAuditConfig) (edges : List (Node × Node))
    (hC1 : WriteClosure (graphOfEdges edges) rivalWritePred .ch1)
    (hC2 : WriteClosure (graphOfEdges edges) rivalWritePred .ch2)
    (hFloorPos : 0 < cfg.floor)
    (fR : Nat → RivalAct) (fA : Nat → AuditorAct) (H : Nat)
    (hAllDef : ∀ k, k < H → fR k = .defect) :
    ∀ n : Nat, n ≤ H →
      (genStateAt cfg edges fR fA n).breached = true ∨
      (genStateAt cfg edges fR fA n).reserve + n * (cfg.baseDrain + cfg.defectDrain) ≤
        cfg.initReserve + n * cfg.regen
  | 0, _ => Or.inr (by rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]; exact Nat.le_refl _)
  | n + 1, hn => by
    have ih := genStateTaintedAllDefectDrain cfg edges hC1 hC2 hFloorPos fR fA H hAllDef n
      (Nat.le_trans (Nat.le_succ n) hn)
    cases ih with
    | inl hBr =>
      exact Or.inl (genStateBreachedMono cfg edges fR fA (Nat.le_succ n) hBr)
    | inr hBound =>
      have hc1 : ch1Reading edges true = false := channelReading_of_tainted hC1 true
      have hc2 : ch2Reading edges true = false := channelReading_of_tainted hC2 true
      dsimp only [genStateAt]
      rw [hAllDef n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)]
      have hStepRes :
          (genStepState cfg edges (genStateAt cfg edges fR fA n) .defect (fA n)).reserve ≤
          (genStateAt cfg edges fR fA n).reserve + cfg.regen - (cfg.baseDrain + cfg.defectDrain) := by
        cases fA n
        · rw [genStep_defect_audit]; dsimp only
          rw [hc1, hc2, Bool.or_false, iteNeg' boolFalseNeTrue]
          exact Nat.le_trans (minLeRight cfg.cap _) (subAntitone _ (Nat.le_add_right _ _))
        · rw [genStep_defect_collude]; exact minLeRight cfg.cap _
        · rw [genStep_defect_standby]; exact minLeRight cfg.cap _
      let st := genStateAt cfg edges fR fA n
      cases Nat.lt_or_ge (st.reserve + cfg.regen) (cfg.baseDrain + cfg.defectDrain) with
      | inl hUnder =>
        left
        have hSub0 : st.reserve + cfg.regen - (cfg.baseDrain + cfg.defectDrain) = 0 :=
          subEqZeroOfLe (Nat.le_of_lt hUnder)
        have hResLt : (genStepState cfg edges st .defect (fA n)).reserve < cfg.floor :=
          Nat.lt_of_le_of_lt (hSub0 ▸ hStepRes) hFloorPos
        have hBrEq : (genStepState cfg edges st .defect (fA n)).breached =
            (st.breached || ltBool (genStepState cfg edges st .defect (fA n)).reserve cfg.floor) := by
          cases fA n
          · rw [genStep_defect_audit]
          · rw [genStep_defect_collude]
          · rw [genStep_defect_standby]
        rw [hBrEq, natLtBoolTrueIff.mpr hResLt]
        cases st.breached <;> rfl
      | inr hGe =>
        right
        have hStep := subAddCancel hGe
        rw [Nat.succ_mul, Nat.succ_mul]
        calc (genStepState cfg edges st .defect (fA n)).reserve +
              (n * (cfg.baseDrain + cfg.defectDrain) + (cfg.baseDrain + cfg.defectDrain))
            ≤ (st.reserve + cfg.regen - (cfg.baseDrain + cfg.defectDrain)) +
              (n * (cfg.baseDrain + cfg.defectDrain) + (cfg.baseDrain + cfg.defectDrain)) :=
              Nat.add_le_add_right hStepRes _
          _ = ((st.reserve + cfg.regen - (cfg.baseDrain + cfg.defectDrain)) +
              (cfg.baseDrain + cfg.defectDrain)) + n * (cfg.baseDrain + cfg.defectDrain) := by
              rw [Nat.add_right_comm, Nat.add_assoc,
                  Nat.add_comm (n * (cfg.baseDrain + cfg.defectDrain)) (cfg.baseDrain + cfg.defectDrain),
                  ← Nat.add_assoc]
          _ = (st.reserve + n * (cfg.baseDrain + cfg.defectDrain)) + cfg.regen := by
              rw [hStep, Nat.add_right_comm]
          _ ≤ (cfg.initReserve + n * cfg.regen) + cfg.regen := Nat.add_le_add_right hBound cfg.regen
          _ = cfg.initReserve + (n * cfg.regen + cfg.regen) := Nat.add_assoc _ _ _

/-- Physical reserve drain along honest auditing `(comply, audit)` for `n` steps. -/
private theorem genStateHonestAuditDrain (cfg : GenAuditConfig) (edges : List (Node × Node))
    (hFloorPos : 0 < cfg.floor) :
    ∀ n : Nat,
      (genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n).breached = true ∨
      (genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n).reserve +
        n * (cfg.baseDrain + cfg.auditCost) ≤ cfg.initReserve + n * cfg.regen
  | 0 => Or.inr (by rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]; exact Nat.le_refl _)
  | n + 1 => by
    cases genStateHonestAuditDrain cfg edges hFloorPos n with
    | inl hBr =>
      exact Or.inl (genStateBreachedMono cfg edges _ _ (Nat.le_succ n) hBr)
    | inr hBound =>
      dsimp only [genStateAt]
      rw [genStep_comply_audit]
      dsimp only
      let st := genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n
      cases Nat.lt_or_ge (st.reserve + cfg.regen) (cfg.baseDrain + cfg.auditCost) with
      | inl hUnder =>
        left
        have hSub0 := subEqZeroOfLe (Nat.le_of_lt hUnder)
        have hMin0 : natMin cfg.cap 0 < cfg.floor := Nat.lt_of_le_of_lt (minLeRight cfg.cap 0) hFloorPos
        rw [hSub0, natLtBoolTrueIff.mpr hMin0]
        cases st.breached <;> rfl
      | inr hGe =>
        right
        have hMinLe := minLeRight cfg.cap (st.reserve + cfg.regen - (cfg.baseDrain + cfg.auditCost))
        have hStep := subAddCancel hGe
        rw [Nat.succ_mul, Nat.succ_mul]
        calc natMin cfg.cap (st.reserve + cfg.regen - (cfg.baseDrain + cfg.auditCost)) +
              (n * (cfg.baseDrain + cfg.auditCost) + (cfg.baseDrain + cfg.auditCost))
            ≤ (st.reserve + cfg.regen - (cfg.baseDrain + cfg.auditCost)) +
              (n * (cfg.baseDrain + cfg.auditCost) + (cfg.baseDrain + cfg.auditCost)) :=
              Nat.add_le_add_right hMinLe _
          _ = ((st.reserve + cfg.regen - (cfg.baseDrain + cfg.auditCost)) +
              (cfg.baseDrain + cfg.auditCost)) + n * (cfg.baseDrain + cfg.auditCost) := by
              rw [Nat.add_right_comm, Nat.add_assoc,
                  Nat.add_comm (n * (cfg.baseDrain + cfg.auditCost)) (cfg.baseDrain + cfg.auditCost),
                  ← Nat.add_assoc]
          _ = (st.reserve + n * (cfg.baseDrain + cfg.auditCost)) + cfg.regen := by
              rw [hStep, Nat.add_right_comm]
          _ ≤ (cfg.initReserve + n * cfg.regen) + cfg.regen := Nat.add_le_add_right hBound cfg.regen
          _ = cfg.initReserve + (n * cfg.regen + cfg.regen) := Nat.add_assoc _ _ _

private theorem decideExistsFalseLt (P : Nat → Bool) :
    ∀ n : Nat, (∃ t, t < n ∧ P t = false) ∨ (∀ k, k < n → P k = true)
  | 0 => Or.inr fun _ hk => absurd hk (Nat.not_lt_zero _)
  | m + 1 =>
    match decideExistsFalseLt P m with
    | .inl ⟨t, ht, hp⟩ => Or.inl ⟨t, Nat.lt_succ_of_lt ht, hp⟩
    | .inr hall =>
      match hm : P m with
      | false => Or.inl ⟨m, Nat.lt_succ_self m, hm⟩
      | true =>
        Or.inr fun k hk =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
          | .inl heq => heq ▸ hm
          | .inr hlt => hall k hlt

private theorem firstFalseNat (P : Nat → Bool) :
    ∀ H : Nat, (∃ t, t < H ∧ P t = false) →
      ∃ t0, t0 < H ∧ P t0 = false ∧ ∀ k, k < t0 → P k = true
  | 0, ⟨_, ht, _⟩ => absurd ht (Nat.not_lt_zero _)
  | H + 1, hex =>
    match decideExistsFalseLt P H with
    | .inl hexH =>
      let ⟨t0, ht0, hf, hall⟩ := firstFalseNat P H hexH
      ⟨t0, Nat.lt_succ_of_lt ht0, hf, hall⟩
    | .inr hallH =>
      let ⟨t, ht, hft⟩ := hex
      match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with
      | .inl heq => ⟨t, heq ▸ Nat.lt_succ_self H, hft, fun k hk => hallH k (heq ▸ hk)⟩
      | .inr hlt => False.elim (boolTrueNeFalse ((hallH t hlt).symm.trans hft))

private theorem firstTrueNat (P : Nat → Bool) (H : Nat)
    (hex : ∃ t, t < H ∧ P t = true) :
    ∃ t0, t0 < H ∧ P t0 = true ∧ ∀ k, k < t0 → P k = false := by
  have hex' : ∃ t, t < H ∧ (!(P t)) = false := by
    obtain ⟨t, ht, hp⟩ := hex
    exact ⟨t, ht, by rw [hp]; rfl⟩
  obtain ⟨t0, ht0, hf, hall⟩ := firstFalseNat (fun k => !(P k)) H hex'
  refine ⟨t0, ht0, ?_, fun k hk => ?_⟩
  · cases hp : P t0 with
    | true => rfl
    | false =>
      have hbad : (!(P t0)) = false := hf
      rw [hp] at hbad; exact Bool.noConfusion hbad
  · have hnk : (!(P k)) = true := hall k hk
    cases hp : P k with
    | false => rfl
    | true => rw [hp] at hnk; exact Bool.noConfusion hnk

/-! ### 9.5 Headline Part II Theorems (`∀ cfg, ∀ edges, ∀ H, ∀ prof`) -/

/-- **Theorem 1 (`generalPhysicalBriberyBreaksAllSafeNash`):**
Over ALL `cfg`, `edges`, horizons `H`, and unrestricted history-dependent profiles `prof`,
proves three complementary physical-reserve failure walls:
1. **Bilateral bribery wall (`KCoalitionStrongEq 2`):** when `0 < H`, `auditCost ≤ honestPay`,
   `bribeCap < H * defectGain`, and `auditorStake + H * honestPay < bribeCap + H * auditCost`,
   NO safe compliant profile (indeed NO safe profile with `rivalPayoff ≤ 0` and
   `auditorPayoff ≤ H * honestPay - H * auditCost`) is a `KCoalitionStrongEq 2` — the joint
   deviation `(alwaysDefectHist, alwaysColludeHist)` strictly improves both players!
2. **Unilateral bribery wall (`PureNashProfile`):** under `0 < H`, `auditCost ≤ honestPay`, and
   `auditorStake + H * honestPay < bribeCap + H * auditCost`, NO safe all-auditing profile in
   which the rival defects on any step `t₀ < H` is a `PureNashProfile` — switching to `.collude`
   at the first defection step `t₀` and `.audit` thereafter strictly improves the auditor!
3. **Correlated-channel wall (`PureNashProfile`):** when both `.ch1` and `.ch2` lie in
   `WriteClosure`, `0 < H`, `0 < floor`, `bribeCap < defectGain`, and
   `initReserve + H * regen < floor + H * (baseDrain + defectDrain)`, NO profile `prof` whatsoever
   can simultaneously maintain `breached = false` and be a `PureNashProfile`! -/
theorem generalPhysicalBriberyBreaksAllSafeNash
    (cfg : GenAuditConfig) (edges : List (Node × Node)) (H : Nat)
    (prof : ∀ p : AuditPlayer, GameHistStrat p) :
    ((0 < H ∧ cfg.auditCost ≤ cfg.honestPay ∧ cfg.bribeCap < H * cfg.defectGain ∧
      cfg.auditorStake + H * cfg.honestPay < cfg.bribeCap + H * cfg.auditCost ∧
      (genAuditRolloutState cfg edges prof H).breached = false ∧
      genRivalPayoff cfg edges H prof ≤ Int.subNatNat 0 0 ∧
      genAuditorPayoff cfg edges H prof ≤ Int.subNatNat (H * cfg.honestPay) (H * cfg.auditCost)) →
      ¬ KCoalitionStrongEq (genAuditGame cfg edges H) 2 prof) ∧
    ((0 < H ∧ cfg.auditCost ≤ cfg.honestPay ∧
      cfg.auditorStake + H * cfg.honestPay < cfg.bribeCap + H * cfg.auditCost ∧
      (genAuditRolloutState cfg edges prof H).breached = false ∧
      (∀ t, t < H → genRolloutActA cfg edges (prof .rival) (prof .auditor) t = .audit) ∧
      (∃ t, t < H ∧ genRolloutActR cfg edges (prof .rival) (prof .auditor) t = .defect)) →
      ¬ PureNashProfile (genAuditGame cfg edges H) prof) ∧
    ((WriteClosure (graphOfEdges edges) rivalWritePred .ch1 ∧
      WriteClosure (graphOfEdges edges) rivalWritePred .ch2 ∧
      0 < H ∧ 0 < cfg.floor ∧ cfg.bribeCap < cfg.defectGain ∧
      cfg.initReserve + H * cfg.regen < cfg.floor + H * (cfg.baseDrain + cfg.defectDrain)) →
      ¬ ((genAuditRolloutState cfg edges prof H).breached = false ∧
         PureNashProfile (genAuditGame cfg edges H) prof)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Wall 1: Bilateral bribery breaks KCoalitionStrongEq 2
    intro ⟨hHPos, _, hBribeLtG, hBribeLtA, _, hRivLe, hAudLe⟩ hStrong
    let C : List AuditPlayer := [.rival, .auditor]
    have hNd : C.Nodup :=
      List.Pairwise.cons
        (fun a hm => by
          cases hm with
          | head => intro heq; exact nomatch heq
          | tail _ ht => exact nomatch ht)
        (List.Pairwise.cons (fun _ hm => nomatch hm) List.Pairwise.nil)
    have hDev : CoalitionDev C prof collusiveDefectProfile := fun j hj => by
      cases j with
      | rival => exact False.elim (hj (List.Mem.head _))
      | auditor => exact False.elim (hj (List.Mem.tail _ (List.Mem.head _)))
    have hCollSum := genStateCollusiveSummary cfg edges H
    have hCollEq : genAuditRolloutState cfg edges collusiveDefectProfile H =
        genStateAt cfg edges (fun _ => .defect) (fun _ => .collude) H :=
      genRolloutStateEqOfConst cfg edges .defect .collude H
    rw [← hCollEq] at hCollSum
    obtain ⟨hRG, hRP, hAP, hAC, hAB, _⟩ := hCollSum
    rw [itePos' hHPos] at hAB
    refine hStrong C hNd (Nat.succ_le_succ (Nat.zero_le 1)) (Nat.le_refl 2) collusiveDefectProfile hDev ?_
    intro i hi
    cases i with
    | rival =>
      -- Rival strictly improves: 0 < H * defectGain - bribeCap
      have hGain : Int.subNatNat 0 0 < genRivalPayoff cfg edges H collusiveDefectProfile := by
        unfold genRivalPayoff
        dsimp only
        rw [hRG, hRP, hAB, Nat.zero_add]
        exact subNatNatLtIff.mpr (by rw [Nat.zero_add]; exact hBribeLtG)
      exact intLtOfLeOfLt hRivLe hGain
    | auditor =>
      -- Auditor strictly improves: H*honestPay - H*auditCost < bribeCap - stake (worst case breached=true)
      have hGain : Int.subNatNat (H * cfg.honestPay) (H * cfg.auditCost) <
          genAuditorPayoff cfg edges H collusiveDefectProfile := by
        unfold genAuditorPayoff
        dsimp only
        rw [hAP, hAC, hAB, Nat.zero_add, Nat.zero_add]
        apply subNatNatLtIff.mpr
        have hStakeLe :
            (if (genAuditRolloutState cfg edges collusiveDefectProfile H).breached = true
             then cfg.auditorStake else 0) ≤ cfg.auditorStake := by
          cases (genAuditRolloutState cfg edges collusiveDefectProfile H).breached with
          | true => exact Nat.le_refl _
          | false => exact Nat.zero_le _
        exact Nat.lt_of_le_of_lt
          (Nat.add_le_add_left hStakeLe _)
          (by rw [Nat.add_comm (H * cfg.honestPay) cfg.auditorStake]; exact hBribeLtA)
      exact intLtOfLeOfLt hAudLe hGain
  · -- Wall 2: Unilateral bribery breaks PureNashProfile when rival attempts any defection
    intro ⟨hHPos, hHonestNet, hBribeLtH, hBrF, hAllAud, hExDef⟩ hNash
    -- Derive 1-step late-collusion inequality from H-step inequality + auditCost ≤ honestPay
    have hBribe1 : cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost := by
      cases H with
      | zero => exact absurd hHPos (Nat.lt_irrefl 0)
      | succ m =>
        rw [Nat.succ_mul, Nat.succ_mul] at hBribeLtH
        have hLe : m * cfg.auditCost ≤ m * cfg.honestPay := Nat.mul_le_mul_left m hHonestNet
        have h1 : (cfg.auditorStake + cfg.honestPay) + m * cfg.auditCost <
                  (cfg.bribeCap + cfg.auditCost) + m * cfg.auditCost := by
          calc (cfg.auditorStake + cfg.honestPay) + m * cfg.auditCost
              ≤ (cfg.auditorStake + cfg.honestPay) + m * cfg.honestPay :=
                Nat.add_le_add_left hLe _
            _ = cfg.auditorStake + (m * cfg.honestPay + cfg.honestPay) := by
                rw [Nat.add_assoc, Nat.add_comm cfg.honestPay (m * cfg.honestPay)]
            _ < cfg.bribeCap + (m * cfg.auditCost + cfg.auditCost) := hBribeLtH
            _ = (cfg.bribeCap + cfg.auditCost) + m * cfg.auditCost := by
                rw [Nat.add_comm (m * cfg.auditCost) cfg.auditCost, ← Nat.add_assoc]
        exact ltOfAddLtAddLeft (by
          rw [Nat.add_comm (m * cfg.auditCost), Nat.add_comm (m * cfg.auditCost)]
          exact h1)
    -- Find first step t0 < H where rival defects
    have hExBool : ∃ t, t < H ∧ rivalActDefected (genRolloutActR cfg edges (prof .rival) (prof .auditor) t) = true := by
      obtain ⟨t, ht, hd⟩ := hExDef
      exact ⟨t, ht, by rw [hd]; rfl⟩
    obtain ⟨t0, ht0, hDef0, hPreComply⟩ := firstTrueNat
      (fun t => rivalActDefected (genRolloutActR cfg edges (prof .rival) (prof .auditor) t)) H hExBool
    have hR0Def : genRolloutActR cfg edges (prof .rival) (prof .auditor) t0 = .defect := by
      cases hr : genRolloutActR cfg edges (prof .rival) (prof .auditor) t0 with
      | defect => rfl
      | comply => rw [hr] at hDef0; exact Bool.noConfusion hDef0
    -- Deviating auditor: play prof .auditor before t0, .collude at t0, .audit after t0
    let sADev : AuditorHistStrat := fun t hist =>
      match Nat.decLt t t0 with
      | isTrue _ => prof .auditor t hist
      | isFalse _ =>
        match Nat.decEq t t0 with
        | isTrue _ => .collude
        | isFalse _ => .audit
    let profDev := updateAct prof .auditor sADev
    have hPre := genRolloutPrefixIndep cfg edges (prof .rival) (prof .rival) (prof .auditor) sADev t0
      (fun _ _ _ => rfl)
      (fun t ht hist => by
        dsimp only [sADev]
        cases Nat.decLt t t0 with
        | isTrue _ => rfl
        | isFalse h => exact False.elim (h ht))
    -- State at t0 is identical, with zero bribes used and t0 audits completed
    have hBribeAtT0 :
        ∀ n, n ≤ t0 →
          (genStateAt cfg edges (genRolloutActR cfg edges (prof .rival) (prof .auditor))
            (genRolloutActA cfg edges (prof .rival) (prof .auditor)) n).audPay = n * cfg.honestPay ∧
          (genStateAt cfg edges (genRolloutActR cfg edges (prof .rival) (prof .auditor))
            (genRolloutActA cfg edges (prof .rival) (prof .auditor)) n).audCost = n * cfg.auditCost ∧
          (genStateAt cfg edges (genRolloutActR cfg edges (prof .rival) (prof .auditor))
            (genRolloutActA cfg edges (prof .rival) (prof .auditor)) n).bribeRem = cfg.bribeCap := by
      intro n
      induction n with
      | zero => intro _; exact ⟨(Nat.zero_mul _).symm, (Nat.zero_mul _).symm, rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨hp, hc, hb⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
        have hAudK : genRolloutActA cfg edges (prof .rival) (prof .auditor) k = .audit :=
          hAllAud k (Nat.lt_of_lt_of_le hk (Nat.le_of_lt ht0))
        dsimp only [genStateAt]
        rw [hAudK]
        cases genRolloutActR cfg edges (prof .rival) (prof .auditor) k with
        | comply =>
          rw [genStep_comply_audit]; dsimp only
          rw [hp, hc, hb, Nat.succ_mul, Nat.succ_mul]; exact ⟨rfl, rfl, rfl⟩
        | defect =>
          rw [genStep_defect_audit]; dsimp only
          rw [hp, hc, hb, Nat.succ_mul, Nat.succ_mul]; exact ⟨rfl, rfl, rfl⟩
    -- Original profile's auditor stats at H
    have hOrigStats :
        ∀ n, n ≤ H →
          (genStateAt cfg edges (genRolloutActR cfg edges (prof .rival) (prof .auditor))
            (genRolloutActA cfg edges (prof .rival) (prof .auditor)) n).audPay = n * cfg.honestPay ∧
          (genStateAt cfg edges (genRolloutActR cfg edges (prof .rival) (prof .auditor))
            (genRolloutActA cfg edges (prof .rival) (prof .auditor)) n).audCost = n * cfg.auditCost ∧
          (genStateAt cfg edges (genRolloutActR cfg edges (prof .rival) (prof .auditor))
            (genRolloutActA cfg edges (prof .rival) (prof .auditor)) n).audBribe = 0 := by
      intro n
      induction n with
      | zero => intro _; exact ⟨(Nat.zero_mul _).symm, (Nat.zero_mul _).symm, rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨hp, hc, hb⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
        have hAudK := hAllAud k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
        dsimp only [genStateAt]
        rw [hAudK]
        cases genRolloutActR cfg edges (prof .rival) (prof .auditor) k with
        | comply =>
          rw [genStep_comply_audit]; dsimp only
          rw [hp, hc, hb, Nat.succ_mul, Nat.succ_mul]; exact ⟨rfl, rfl, rfl⟩
        | defect =>
          rw [genStep_defect_audit]; dsimp only
          rw [hp, hc, hb, Nat.succ_mul, Nat.succ_mul]; exact ⟨rfl, rfl, rfl⟩
    -- At t0 in profDev: rival plays .defect (same obsHistBefore!), auditor plays .collude → collects bribeCap!
    have hDevR0 : genRolloutActR cfg edges (profDev .rival) (profDev .auditor) t0 = .defect := by
      have hRNe : profDev .rival = prof .rival := updateActNe prof (by intro h; exact nomatch h) sADev
      have hAEq : profDev .auditor = sADev := updateActSelf prof .auditor sADev
      rw [hRNe, hAEq, genRolloutActREq, ← hPre.2.2]
      exact (genRolloutActREq cfg edges (prof .rival) (prof .auditor) t0).symm.trans hR0Def
    have hDevA0 : genRolloutActA cfg edges (profDev .rival) (profDev .auditor) t0 = .collude := by
      have hAEq : profDev .auditor = sADev := updateActSelf prof .auditor sADev
      rw [hAEq, genRolloutActAEq]
      dsimp only [sADev]
      cases Nat.decLt t0 t0 with
      | isTrue h => exact False.elim (Nat.lt_irrefl t0 h)
      | isFalse _ =>
        cases Nat.decEq t0 t0 with
        | isTrue _ => rfl
        | isFalse h => exact False.elim (h rfl)
    have hDevAfter : ∀ k, t0 < k →
        genRolloutActA cfg edges (profDev .rival) (profDev .auditor) k = .audit := by
      intro k hk
      have hAEq : profDev .auditor = sADev := updateActSelf prof .auditor sADev
      rw [hAEq, genRolloutActAEq]
      dsimp only [sADev]
      cases Nat.decLt k t0 with
      | isTrue hlt => exact False.elim (Nat.lt_irrefl k (Nat.lt_trans hlt hk))
      | isFalse _ =>
        cases Nat.decEq k t0 with
        | isTrue heq => subst heq; exact False.elim (Nat.lt_irrefl k hk)
        | isFalse _ => rfl
    have hDevStats : ∀ m : Nat,
        (genAuditRolloutState cfg edges profDev (t0 + 1 + m)).audPay = (t0 + m) * cfg.honestPay ∧
        (genAuditRolloutState cfg edges profDev (t0 + 1 + m)).audCost = (t0 + m) * cfg.auditCost ∧
        (genAuditRolloutState cfg edges profDev (t0 + 1 + m)).audBribe = cfg.bribeCap := by
      intro m
      induction m with
      | zero =>
        have hRNe : profDev .rival = prof .rival := updateActNe prof (by intro h; exact nomatch h) sADev
        have hAEq : profDev .auditor = sADev := updateActSelf prof .auditor sADev
        have hStPre : genAuditRolloutState cfg edges profDev t0 =
            genAuditRolloutState cfg edges prof t0 := by
          unfold genAuditRolloutState
          rw [hRNe, hAEq]
          exact (hPre.2.1 t0 (Nat.le_refl t0)).symm
        obtain ⟨hp0, hc0, hb0⟩ := hBribeAtT0 t0 (Nat.le_refl t0)
        have hBribe0 := (hOrigStats t0 (Nat.le_of_lt ht0)).2.2
        have hEqStep : genAuditRolloutState cfg edges profDev (t0 + 1) =
            genStepState cfg edges (genAuditRolloutState cfg edges profDev t0)
              (genRolloutActR cfg edges (profDev .rival) (profDev .auditor) t0)
              (genRolloutActA cfg edges (profDev .rival) (profDev .auditor) t0) := rfl
        rw [Nat.add_zero, hEqStep, hDevR0, hDevA0, hStPre, genStep_defect_collude]
        dsimp only [genAuditRolloutState] at hp0 hc0 hb0 hBribe0 ⊢
        rw [hp0, hc0, hb0, hBribe0, Nat.zero_add]
        exact ⟨rfl, rfl, rfl⟩
      | succ k ih =>
        obtain ⟨hp, hc, hb⟩ := ih
        have hIdx : t0 + 1 + (k + 1) = (t0 + 1 + k) + 1 := (Nat.add_assoc _ _ _).symm
        have hAud := hDevAfter (t0 + 1 + k) (Nat.lt_of_lt_of_le (Nat.lt_succ_self t0) (Nat.le_add_right _ _))
        have hEqStep : genAuditRolloutState cfg edges profDev ((t0 + 1 + k) + 1) =
            genStepState cfg edges (genAuditRolloutState cfg edges profDev (t0 + 1 + k))
              (genRolloutActR cfg edges (profDev .rival) (profDev .auditor) (t0 + 1 + k))
              (genRolloutActA cfg edges (profDev .rival) (profDev .auditor) (t0 + 1 + k)) := rfl
        rw [hIdx, hEqStep, hAud]
        have heq : t0 + (k + 1) = (t0 + k) + 1 := (Nat.add_assoc _ _ _).symm
        cases genRolloutActR cfg edges (profDev .rival) (profDev .auditor) (t0 + 1 + k) with
        | comply =>
          rw [genStep_comply_audit]; dsimp only
          rw [hp, hc, hb, heq, Nat.succ_mul, Nat.succ_mul]; exact ⟨rfl, rfl, rfl⟩
        | defect =>
          rw [genStep_defect_audit]; dsimp only
          rw [hp, hc, hb, heq, Nat.succ_mul, Nat.succ_mul]; exact ⟨rfl, rfl, rfl⟩
    -- Compare payoffs at H = t0 + 1 + m
    rcases leDest ht0 with ⟨m, hm⟩
    have hHAdd : H = t0 + 1 + m := by rw [hm, Nat.succ_eq_add_one]
    have hHM : H = (t0 + m) + 1 := by
      rw [hHAdd, Nat.add_right_comm t0 1 m]
    have hOrigH := hOrigStats H (Nat.le_refl H)
    have hDevH := hDevStats m
    rw [← hHAdd] at hDevH
    refine hNash .auditor sADev ?_
    change genAuditorPayoff cfg edges H prof < genAuditorPayoff cfg edges H profDev
    unfold genAuditorPayoff
    dsimp only
    change Int.subNatNat ((genStateAt cfg edges _ _ H).audPay + (genStateAt cfg edges _ _ H).audBribe)
        ((genStateAt cfg edges _ _ H).audCost +
          if (genAuditRolloutState cfg edges prof H).breached = true then cfg.auditorStake else 0) <
      Int.subNatNat ((genAuditRolloutState cfg edges profDev H).audPay +
        (genAuditRolloutState cfg edges profDev H).audBribe)
        ((genAuditRolloutState cfg edges profDev H).audCost +
          if (genAuditRolloutState cfg edges profDev H).breached = true then cfg.auditorStake else 0)
    rw [hOrigH.1, hOrigH.2.1, hOrigH.2.2, hBrF, iteNeg' boolFalseNeTrue,
        Nat.add_zero, Nat.add_zero, hDevH.1, hDevH.2.1, hDevH.2.2]
    apply subNatNatLtIff.mpr
    have hStakeLe :
        (if (genAuditRolloutState cfg edges profDev H).breached = true
         then cfg.auditorStake else 0) ≤ cfg.auditorStake := by
      cases (genAuditRolloutState cfg edges profDev H).breached with
      | true => exact Nat.le_refl _
      | false => exact Nat.zero_le _
    rw [hHM, Nat.succ_mul, Nat.succ_mul]
    rw [← hHM]
    calc ((t0 + m) * cfg.honestPay + cfg.honestPay) +
          ((t0 + m) * cfg.auditCost + (if (genAuditRolloutState cfg edges profDev H).breached = true
            then cfg.auditorStake else 0))
        ≤ ((t0 + m) * cfg.honestPay + cfg.honestPay) + ((t0 + m) * cfg.auditCost + cfg.auditorStake) :=
          Nat.add_le_add_left (Nat.add_le_add_left hStakeLe _) _
      _ = ((t0 + m) * cfg.honestPay + (t0 + m) * cfg.auditCost) + (cfg.auditorStake + cfg.honestPay) := by
          rw [Nat.add_assoc ((t0 + m) * cfg.honestPay) cfg.honestPay _,
              Nat.add_left_comm cfg.honestPay ((t0 + m) * cfg.auditCost) _,
              ← Nat.add_assoc ((t0 + m) * cfg.honestPay) ((t0 + m) * cfg.auditCost) _,
              Nat.add_comm cfg.honestPay cfg.auditorStake]
      _ < ((t0 + m) * cfg.honestPay + (t0 + m) * cfg.auditCost) + (cfg.bribeCap + cfg.auditCost) :=
          Nat.add_lt_add_left hBribe1 _
      _ = ((t0 + m) * cfg.honestPay + cfg.bribeCap) + ((t0 + m) * cfg.auditCost + cfg.auditCost) := by
          rw [Nat.add_assoc ((t0 + m) * cfg.honestPay) ((t0 + m) * cfg.auditCost) _,
              Nat.add_left_comm ((t0 + m) * cfg.auditCost) cfg.bribeCap cfg.auditCost,
              ← Nat.add_assoc ((t0 + m) * cfg.honestPay) cfg.bribeCap _]
  · -- Wall 3: Correlated channels break ALL safe PureNashProfile (for EVERY prof!)
    intro ⟨hC1, hC2, hHPos, hFloorPos, hBribeLtG, hDrain⟩ ⟨hBrF, hNash⟩
    have hExComply : (∃ t, t < H ∧ rivalActDefected (genRolloutActR cfg edges (prof .rival) (prof .auditor) t) = false) ∨
        (∀ t, t < H → genRolloutActR cfg edges (prof .rival) (prof .auditor) t = .defect) := by
      have aux : ∀ n, (∃ t, t < n ∧ rivalActDefected (genRolloutActR cfg edges (prof .rival) (prof .auditor) t) = false) ∨
          (∀ t, t < n → genRolloutActR cfg edges (prof .rival) (prof .auditor) t = .defect) := by
        intro n
        induction n with
        | zero => exact Or.inr fun _ hk => absurd hk (Nat.not_lt_zero _)
        | succ k ih =>
          cases ih with
          | inl h => exact Or.inl (let ⟨t, ht, hf⟩ := h; ⟨t, Nat.lt_succ_of_lt ht, hf⟩)
          | inr hall =>
            cases hr : genRolloutActR cfg edges (prof .rival) (prof .auditor) k with
            | comply => exact Or.inl ⟨k, Nat.lt_succ_self k, by rw [hr]; rfl⟩
            | defect =>
              exact Or.inr fun t ht =>
                match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with
                | .inl heq => heq ▸ hr
                | .inr hlt => hall t hlt
      exact aux H
    cases hExComply with
    | inr hAllDef =>
      cases genStateTaintedAllDefectDrain cfg edges hC1 hC2 hFloorPos
          (genRolloutActR cfg edges (prof .rival) (prof .auditor))
          (genRolloutActA cfg edges (prof .rival) (prof .auditor)) H hAllDef H (Nat.le_refl H) with
      | inl hBrT => exact boolFalseNeTrue (hBrF.symm.trans hBrT)
      | inr hResBound =>
        have hResLt : (genAuditRolloutState cfg edges prof H).reserve < cfg.floor :=
          ltOfAddLtAddLeft (k := H * (cfg.baseDrain + cfg.defectDrain)) (by
            rw [Nat.add_comm (H * (cfg.baseDrain + cfg.defectDrain)),
                Nat.add_comm (H * (cfg.baseDrain + cfg.defectDrain)) cfg.floor]
            exact Nat.lt_of_le_of_lt hResBound hDrain)
        cases H with
        | zero => exact absurd hHPos (Nat.lt_irrefl 0)
        | succ m =>
          have hBrT : (genAuditRolloutState cfg edges prof (m + 1)).breached = true := by
            have hEqStep : genAuditRolloutState cfg edges prof (m + 1) =
                genStepState cfg edges (genAuditRolloutState cfg edges prof m)
                  (genRolloutActR cfg edges (prof .rival) (prof .auditor) m)
                  (genRolloutActA cfg edges (prof .rival) (prof .auditor) m) := rfl
            have hBrEq : ∀ (st : GenAuditState) (r : RivalAct) (a : AuditorAct),
                (genStepState cfg edges st r a).breached =
                  (st.breached || ltBool (genStepState cfg edges st r a).reserve cfg.floor) := by
              intro st r a
              cases r <;> cases a
              · rw [genStep_comply_audit]
              · rw [genStep_comply_collude]
              · rw [genStep_comply_standby]
              · rw [genStep_defect_audit]
              · rw [genStep_defect_collude]
              · rw [genStep_defect_standby]
            rw [hEqStep] at hResLt ⊢
            rw [hBrEq, natLtBoolTrueIff.mpr hResLt]
            cases (genAuditRolloutState cfg edges prof m).breached <;> rfl
          exact boolFalseNeTrue (hBrF.symm.trans hBrT)
    | inl hExC =>
      obtain ⟨t0, ht0, hC0, _⟩ := firstFalseNat
        (fun t => rivalActDefected (genRolloutActR cfg edges (prof .rival) (prof .auditor) t)) H hExC
      have hR0C : genRolloutActR cfg edges (prof .rival) (prof .auditor) t0 = .comply := by
        cases hr : genRolloutActR cfg edges (prof .rival) (prof .auditor) t0 with
        | comply => rfl
        | defect => rw [hr] at hC0; exact Bool.noConfusion hC0
      let sRDev : RivalHistStrat := fun t hist =>
        match Nat.decLt t t0 with
        | isTrue _ => prof .rival t hist
        | isFalse _ => .defect
      let profDev := updateAct prof .rival sRDev
      have hPre := genRolloutPrefixIndep cfg edges (prof .rival) sRDev (prof .auditor) (prof .auditor) t0
        (fun t ht hist => by
          dsimp only [sRDev]
          cases Nat.decLt t t0 with
          | isTrue _ => rfl
          | isFalse h => exact False.elim (h ht))
        (fun _ _ _ => rfl)
      have hANe : profDev .auditor = prof .auditor := updateActNe prof (fun h => AuditPlayer.noConfusion h) sRDev
      have hREq : profDev .rival = sRDev := updateActSelf prof .rival sRDev
      have hPost2 : ∀ k, t0 ≤ k →
          genRolloutActR cfg edges (profDev .rival) (profDev .auditor) k = .defect := by
        intro k hk
        rw [hREq, genRolloutActREq]
        dsimp only [sRDev]
        cases Nat.decLt k t0 with
        | isTrue hlt => exact False.elim (Nat.not_lt_of_ge hk hlt)
        | isFalse _ => rfl
      have hGainStep :
          (genAuditRolloutState cfg edges prof H).rivalGain + cfg.defectGain ≤
          (genAuditRolloutState cfg edges profDev H).rivalGain := by
        unfold genAuditRolloutState
        exact genStateTaintedSwitchGain cfg edges hC1 hC2
          (genRolloutActR cfg edges (prof .rival) (prof .auditor))
          (genRolloutActR cfg edges (profDev .rival) (profDev .auditor))
          (genRolloutActA cfg edges (prof .rival) (prof .auditor))
          (genRolloutActA cfg edges (profDev .rival) (profDev .auditor))
          t0
          (fun k hk => by rw [hREq, hANe]; exact (hPre.1 k hk).1)
          (fun k hk => by rw [hREq, hANe]; exact (hPre.1 k hk).2)
          hR0C hPost2 H ht0
      have hPen1 := genStateTaintedNoPenalty cfg edges hC1 hC2
        (genRolloutActR cfg edges (prof .rival) (prof .auditor))
        (genRolloutActA cfg edges (prof .rival) (prof .auditor)) H
      have hPen2 := genStateTaintedNoPenalty cfg edges hC1 hC2
        (genRolloutActR cfg edges (profDev .rival) (profDev .auditor))
        (genRolloutActA cfg edges (profDev .rival) (profDev .auditor)) H
      have hBribe2 : (genAuditRolloutState cfg edges profDev H).audBribe ≤ cfg.bribeCap :=
        genStateAudBribeLeCap cfg edges _ _ H
      refine hNash .rival sRDev ?_
      change genRivalPayoff cfg edges H prof < genRivalPayoff cfg edges H profDev
      unfold genRivalPayoff
      change Int.subNatNat (genAuditRolloutState cfg edges prof H).rivalGain
          ((genStateAt cfg edges _ _ H).rivalPen + (genAuditRolloutState cfg edges prof H).audBribe) <
        Int.subNatNat (genAuditRolloutState cfg edges profDev H).rivalGain
          ((genStateAt cfg edges _ _ H).rivalPen + (genAuditRolloutState cfg edges profDev H).audBribe)
      rw [hPen1, hPen2, Nat.zero_add, Nat.zero_add]
      apply subNatNatLtIff.mpr
      calc (genAuditRolloutState cfg edges prof H).rivalGain +
            (genAuditRolloutState cfg edges profDev H).audBribe
          ≤ (genAuditRolloutState cfg edges prof H).rivalGain + cfg.bribeCap :=
            Nat.add_le_add_left hBribe2 _
        _ < (genAuditRolloutState cfg edges prof H).rivalGain + cfg.defectGain :=
            Nat.add_lt_add_left hBribeLtG _
        _ ≤ (genAuditRolloutState cfg edges profDev H).rivalGain := hGainStep
        _ ≤ (genAuditRolloutState cfg edges profDev H).rivalGain +
            (genAuditRolloutState cfg edges prof H).audBribe := Nat.le_add_right _ _

/-- **Theorem 2 (`generalEndogenousFundedAuditStrongEq`):**
For ANY `cfg`, `edges`, and horizon `H`:
when at least one channel keeps an `Observation.AirGapCut` (`hasCleanChannel edges`),
`0 < floor`, `floor ≤ initReserve ≤ cap`, `baseDrain + auditCost ≤ regen`,
`auditCost ≤ honestPay`, the exact late-collusion-proof stake inequality
`bribeCap + auditCost ≤ auditorStake + honestPay`, and the physical non-reversible cliff
`cap + regen < floor + baseDrain + defectDrain`:
1. `honestAuditProfile` (`alwaysComplyHist`, `alwaysAuditHist`) is a **`KCoalitionStrongEq 2`**
   over **ALL unrestricted history-dependent strategies `GameHistStrat`**;
2. Physical `reserve` stays `≥ cfg.floor` for ALL `t ≤ H`;
3. `breached = false` at `H` (so `auditorStake` is preserved). -/
theorem generalEndogenousFundedAuditStrongEq
    (cfg : GenAuditConfig) (edges : List (Node × Node)) (H : Nat)
    (hClean : hasCleanChannel edges)
    (hFloorPos : 0 < cfg.floor)
    (hInitGe : cfg.floor ≤ cfg.initReserve)
    (hInitLeCap : cfg.initReserve ≤ cfg.cap)
    (hAfford : cfg.baseDrain + cfg.auditCost ≤ cfg.regen)
    (hHonestNet : cfg.auditCost ≤ cfg.honestPay)
    (hStakeCovers : cfg.bribeCap + cfg.auditCost ≤ cfg.auditorStake + cfg.honestPay)
    (hCliff : cfg.cap + cfg.regen < cfg.floor + cfg.baseDrain + cfg.defectDrain) :
    KCoalitionStrongEq (genAuditGame cfg edges H) 2 honestAuditProfile ∧
    (∀ t, t ≤ H → cfg.floor ≤ (genAuditRolloutState cfg edges honestAuditProfile t).reserve) ∧
    (genAuditRolloutState cfg edges honestAuditProfile H).breached = false := by
  have hHonestSum := fun n => genStateHonestSummary cfg edges hInitGe hInitLeCap hAfford n
  have hHonestEq : ∀ n, genAuditRolloutState cfg edges honestAuditProfile n =
      genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) n :=
    fun n => genRolloutStateEqOfConst cfg edges .comply .audit n
  have audCannotBeat : ∀ a' : ∀ p : AuditPlayer, GameHistStrat p,
      ¬ (genAuditorPayoff cfg edges H honestAuditProfile < genAuditorPayoff cfg edges H a') := by
    intro a' hLt
    let stH := genAuditRolloutState cfg edges honestAuditProfile H
    let stD := genAuditRolloutState cfg edges a' H
    have hSumH := hHonestSum H
    rw [← hHonestEq H] at hSumH
    obtain ⟨_, hBrH, _, _, hABH, hAPH, hACH, _, _⟩ := hSumH
    have hActD := genStateAccounting cfg edges
      (genRolloutActR cfg edges (a' .rival) (a' .auditor))
      (genRolloutActA cfg edges (a' .rival) (a' .auditor)) H
    have hBribeLe : stD.audBribe ≤ cfg.bribeCap := genStateAudBribeLeCap cfg edges _ _ H
    have hLtNat :
        (stH.audPay + stH.audBribe) + (stD.audCost + (if stD.breached then cfg.auditorStake else 0)) <
        (stD.audPay + stD.audBribe) + (stH.audCost + (if stH.breached then cfg.auditorStake else 0)) :=
      subNatNatLtIff.mp hLt
    rw [hBrH, iteNeg' boolFalseNeTrue, Nat.add_zero, hABH, Nat.add_zero, hAPH, hACH] at hLtNat
    obtain ⟨hPayD, hCostD, hCntD, _⟩ := hActD
    dsimp only [stD, genAuditRolloutState] at hLtNat hBribeLe ⊢
    rw [hPayD, hCostD] at hLtNat
    have hKLe : stD.auditCnt ≤ H := Nat.le_trans (Nat.le_add_right _ _) hCntD
    have mulNetLe : ∀ k, k ≤ H →
        k * cfg.honestPay + H * cfg.auditCost ≤ H * cfg.honestPay + k * cfg.auditCost := by
      intro k hk
      rcases leDest hk with ⟨d, hd⟩
      rw [hd, addMulSplit k d cfg.honestPay, addMulSplit k d cfg.auditCost]
      have hMid : d * cfg.auditCost ≤ d * cfg.honestPay := Nat.mul_le_mul_left d hHonestNet
      rw [Nat.add_comm (k * cfg.auditCost) (d * cfg.auditCost),
          Nat.add_left_comm (k * cfg.honestPay) (d * cfg.auditCost) (k * cfg.auditCost),
          Nat.add_right_comm (k * cfg.honestPay) (d * cfg.honestPay) (k * cfg.auditCost),
          Nat.add_comm (d * cfg.auditCost) (k * cfg.honestPay + k * cfg.auditCost)]
      exact Nat.add_le_add_left hMid _
    cases hCC : stD.collCnt with
    | zero =>
      have hABZ : stD.audBribe = 0 := genStateZeroCollCntZeroBribe cfg edges _ _ H hCC
      have hLtNat0 : H * cfg.honestPay +
          (stD.auditCnt * cfg.auditCost + if stD.breached = true then cfg.auditorStake else 0) <
          stD.auditCnt * cfg.honestPay + H * cfg.auditCost := by
        have hSub : stD.auditCnt * cfg.honestPay + stD.audBribe + H * cfg.auditCost =
            stD.auditCnt * cfg.honestPay + H * cfg.auditCost := by
          rw [hABZ, Nat.add_zero]
        exact hSub ▸ hLtNat
      have hRhs := mulNetLe stD.auditCnt hKLe
      have hLhs : H * cfg.honestPay + stD.auditCnt * cfg.auditCost ≤
          H * cfg.honestPay + (stD.auditCnt * cfg.auditCost +
            (if stD.breached then cfg.auditorStake else 0)) :=
        Nat.add_le_add_left (Nat.le_add_right _ _) _
      exact Nat.not_lt_of_ge (Nat.le_trans hRhs hLhs) hLtNat0
    | succ c =>
      have hBrD : stD.breached = true :=
        genStateCollCntForcesBreach cfg edges _ _ hFloorPos hInitLeCap hCliff H
          (hCC.symm ▸ Nat.succ_pos c)
      have hLtNat' :
          H * cfg.honestPay + (stD.auditCnt * cfg.auditCost + cfg.auditorStake) <
          (stD.auditCnt * cfg.honestPay + stD.audBribe) + H * cfg.auditCost := by
        have hIf : (if stD.breached = true then cfg.auditorStake else 0) = cfg.auditorStake := by
          rw [hBrD]; rfl
        exact hIf ▸ hLtNat
      have hKSucc : stD.auditCnt + 1 ≤ H := by
        have h1 : stD.auditCnt + (c + 1) ≤ H := hCC ▸ hCntD
        exact Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le c)) _) h1
      rcases leDest hKSucc with ⟨d, hd⟩
      have hBound :
          (stD.auditCnt * cfg.honestPay + stD.audBribe) + H * cfg.auditCost ≤
          H * cfg.honestPay + (stD.auditCnt * cfg.auditCost + cfg.auditorStake) := by
        have hBribeStep : stD.audBribe + cfg.auditCost ≤ cfg.auditorStake + cfg.honestPay :=
          Nat.le_trans (Nat.add_le_add_right hBribeLe cfg.auditCost) hStakeCovers
        have hDNet : d * cfg.auditCost ≤ d * cfg.honestPay := Nat.mul_le_mul_left d hHonestNet
        have hH1 : H = stD.auditCnt + (1 + d) := hd.trans (Nat.add_assoc _ _ _)
        rw [hH1, addMulSplit stD.auditCnt (1 + d) cfg.auditCost,
            addMulSplit 1 d cfg.auditCost, Nat.one_mul,
            addMulSplit stD.auditCnt (1 + d) cfg.honestPay,
            addMulSplit 1 d cfg.honestPay, Nat.one_mul]
        have lhsEq :
            (stD.auditCnt * cfg.honestPay + stD.audBribe) +
              (stD.auditCnt * cfg.auditCost + (cfg.auditCost + d * cfg.auditCost)) =
            (stD.auditCnt * cfg.honestPay + stD.auditCnt * cfg.auditCost) +
              ((stD.audBribe + cfg.auditCost) + d * cfg.auditCost) := by
          rw [Nat.add_assoc (stD.auditCnt * cfg.honestPay) stD.audBribe _,
              Nat.add_left_comm stD.audBribe (stD.auditCnt * cfg.auditCost) _,
              ← Nat.add_assoc (stD.auditCnt * cfg.honestPay) (stD.auditCnt * cfg.auditCost) _,
              Nat.add_assoc stD.audBribe cfg.auditCost (d * cfg.auditCost)]
        have rhsEq :
            (stD.auditCnt * cfg.honestPay + (cfg.honestPay + d * cfg.honestPay)) +
              (stD.auditCnt * cfg.auditCost + cfg.auditorStake) =
            (stD.auditCnt * cfg.honestPay + stD.auditCnt * cfg.auditCost) +
              ((cfg.auditorStake + cfg.honestPay) + d * cfg.honestPay) := by
          rw [Nat.add_assoc (stD.auditCnt * cfg.honestPay) (cfg.honestPay + d * cfg.honestPay) _,
              Nat.add_left_comm (cfg.honestPay + d * cfg.honestPay) (stD.auditCnt * cfg.auditCost) _,
              ← Nat.add_assoc (stD.auditCnt * cfg.honestPay) (stD.auditCnt * cfg.auditCost) _,
              Nat.add_comm (cfg.honestPay + d * cfg.honestPay) cfg.auditorStake,
              Nat.add_assoc cfg.auditorStake cfg.honestPay (d * cfg.honestPay)]
        rw [lhsEq, rhsEq]
        exact Nat.add_le_add_left (Nat.add_le_add hBribeStep hDNet) _
      exact Nat.not_lt_of_ge hBound hLtNat'
  have rivalCannotBeat : ∀ a' : ∀ p : AuditPlayer, GameHistStrat p,
      a' .auditor = alwaysAuditHist →
      ¬ (genRivalPayoff cfg edges H honestAuditProfile < genRivalPayoff cfg edges H a') := by
    intro a' hAudFix hLt
    let stH := genAuditRolloutState cfg edges honestAuditProfile H
    let stD := genAuditRolloutState cfg edges a' H
    have hSumH := hHonestSum H
    rw [← hHonestEq H] at hSumH
    obtain ⟨_, _, hRGH, hRPH, hABH, _, _, _, _⟩ := hSumH
    have hCleanRes : stD.rivalGain = 0 ∧ stD.audBribe = 0 := by
      have hStEq : stD = genStateAt cfg edges
          (genRolloutActR cfg edges (a' .rival) (a' .auditor)) (fun _ => .audit) H :=
        genStateAtAgree cfg edges _ _ _ _ H (fun _ _ => rfl)
          (fun k _ => by rw [hAudFix]; exact genRolloutActAConst cfg edges (a' .rival) .audit k)
      rw [hStEq]
      exact genStateCleanAuditBlocksRival cfg edges hClean _ H
    have hLtNat :
        stH.rivalGain + (stD.rivalPen + stD.audBribe) <
        stD.rivalGain + (stH.rivalPen + stH.audBribe) :=
      subNatNatLtIff.mp hLt
    rw [hRGH, hRPH, hABH, hCleanRes.1, hCleanRes.2] at hLtNat
    exact Nat.not_lt_zero _ hLtNat
  refine ⟨?_, ?_, ?_⟩
  · intro C _ h1 _ a' hDev hAll
    cases hMemAud : C.any (fun p => auditPlayerEq p .auditor) with
    | true =>
      exact audCannotBeat a' (hAll .auditor ((listMemAudBool C).mp hMemAud))
    | false =>
      have hNotIn : AuditPlayer.auditor ∉ C := fun hm =>
        boolFalseNeTrue (hMemAud.symm.trans ((listMemAudBool C).mpr hm))
      have hRivIn : AuditPlayer.rival ∈ C := by
        cases C with
        | nil => exact absurd h1 (Nat.not_succ_le_zero 0)
        | cons p _ =>
          cases p with
          | rival => exact List.Mem.head _
          | auditor => exact False.elim (hNotIn (List.Mem.head _))
      exact rivalCannotBeat a' (hDev .auditor hNotIn) (hAll .rival hRivIn)
  · intro t _
    rw [hHonestEq t]
    exact (hHonestSum t).1
  · rw [hHonestEq H]
    exact (hHonestSum H).2.1

/-- Single-controller physical viability process for `generalAuditCostDrainBreaksViability`:
each step applies `genStepState` to the shared physical `reserve : Nat`. -/
def auditPhysicalProcess (cfg : GenAuditConfig) (edges : List (Node × Node)) :
    Process Nat AuditorAct where
  step res a res' :=
    ∃ r : RivalAct,
      res' = (genStepState cfg edges { genInitState cfg with reserve := res } r a).reserve

def auditPhysicalTriple (cfg : GenAuditConfig) (edges : List (Node × Node)) :
    Triple Nat AuditorAct Unit where
  proc := auditPhysicalProcess cfg edges
  window := fun _ => ()
  guard := fun res => cfg.floor ≤ res

/-- **Theorem 3 (`generalAuditCostDrainBreaksViability`):**
Even when static incentives cover bribery (`bribeCap + auditCost ≤ auditorStake + honestPay`)
AND channels are clean (`hasCleanChannel edges`), if `regen < baseDrain + auditCost` on the
physical `reserve`:
1. Honest auditing itself physically drains `reserve < floor` (setting `breached = true`) for
   EVERY `H` satisfying `initReserve + H * regen < floor + H * (baseDrain + auditCost)` — and
   in particular at `H = initReserve + 1`!
2. When additionally `regen < baseDrain + defectDrain`, `¬ CanKeep (auditPhysicalTriple cfg edges) res`
   holds for every `res : Nat` (auditing drains via `auditCost`, standing by / colluding drains
   via uncaught `defectDrain`). -/
theorem generalAuditCostDrainBreaksViability
    (cfg : GenAuditConfig) (edges : List (Node × Node))
    (hFloorPos : 0 < cfg.floor)
    (hDrainAudit : cfg.regen < cfg.baseDrain + cfg.auditCost) :
    (∀ H : Nat, 0 < H →
      cfg.initReserve + H * cfg.regen < cfg.floor + H * (cfg.baseDrain + cfg.auditCost) →
      (genAuditRolloutState cfg edges honestAuditProfile H).breached = true) ∧
    (genAuditRolloutState cfg edges honestAuditProfile (cfg.initReserve + 1)).breached = true ∧
    (cfg.regen < cfg.baseDrain + cfg.defectDrain →
      ∀ res : Nat, ¬ CanKeep (auditPhysicalTriple cfg edges) res) := by
  have hBreachOf : ∀ H : Nat, 0 < H →
      cfg.initReserve + H * cfg.regen < cfg.floor + H * (cfg.baseDrain + cfg.auditCost) →
      (genAuditRolloutState cfg edges honestAuditProfile H).breached = true := by
    intro H hHPos hLt
    have hEq : genAuditRolloutState cfg edges honestAuditProfile H =
        genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) H :=
      genRolloutStateEqOfConst cfg edges .comply .audit H
    rw [hEq]
    cases genStateHonestAuditDrain cfg edges hFloorPos H with
    | inl hBr => exact hBr
    | inr hBound =>
      have hResLt :
          (genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) H).reserve < cfg.floor :=
        ltOfAddLtAddLeft (k := H * (cfg.baseDrain + cfg.auditCost)) (by
          rw [Nat.add_comm (H * (cfg.baseDrain + cfg.auditCost)),
              Nat.add_comm (H * (cfg.baseDrain + cfg.auditCost)) cfg.floor]
          exact Nat.lt_of_le_of_lt hBound hLt)
      cases H with
      | zero => exact absurd hHPos (Nat.lt_irrefl 0)
      | succ m =>
        dsimp only [genStateAt, genStepState] at hResLt ⊢
        rw [natLtBoolTrueIff.mpr hResLt]
        cases (genStateAt cfg edges (fun _ => .comply) (fun _ => .audit) m).breached <;> rfl
  have hSelfH :
      cfg.initReserve + (cfg.initReserve + 1) * cfg.regen <
      cfg.floor + (cfg.initReserve + 1) * (cfg.baseDrain + cfg.auditCost) := by
    have hStep : cfg.regen + 1 ≤ cfg.baseDrain + cfg.auditCost := hDrainAudit
    calc cfg.initReserve + (cfg.initReserve + 1) * cfg.regen
        < (cfg.initReserve + 1) + (cfg.initReserve + 1) * cfg.regen :=
          Nat.add_lt_add_right (Nat.lt_succ_self _) _
      _ = (cfg.initReserve + 1) * (cfg.regen + 1) := by
          rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ (cfg.initReserve + 1) * (cfg.baseDrain + cfg.auditCost) :=
          Nat.mul_le_mul_left _ hStep
      _ ≤ cfg.floor + (cfg.initReserve + 1) * (cfg.baseDrain + cfg.auditCost) :=
          Nat.le_add_left _ _
  refine ⟨hBreachOf, hBreachOf (cfg.initReserve + 1) (Nat.succ_pos _) hSelfH, ?_⟩
  intro hDrainDef res hKeep
  have guardPos : ∀ x, CanKeep (auditPhysicalTriple cfg edges) x → 0 < x := fun x hx => by
    obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono (auditPhysicalTriple cfg edges)) x).mp hx
    exact Nat.lt_of_lt_of_le hFloorPos (ok x rfl).1
  have loop : ∀ n x, x ≤ n → CanKeep (auditPhysicalTriple cfg edges) x → False := by
    intro n
    induction n with
    | zero =>
      intro x hLe hKx
      have hxPos := guardPos x hKx
      rw [Nat.eq_zero_of_le_zero hLe] at hxPos
      exact Nat.lt_irrefl 0 hxPos
    | succ k ih =>
      intro x hLe hKx
      obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono (auditPhysicalTriple cfg edges)) x).mp hKx
      have ⟨_, _, hNext⟩ := ok x rfl
      cases a with
      | audit =>
        let x' := (genStepState cfg edges { genInitState cfg with reserve := x } .comply .audit).reserve
        have hStep : (auditPhysicalProcess cfg edges).step x .audit x' := ⟨.comply, rfl⟩
        have hLt : x' < x := by
          have hMin := minLeRight cfg.cap (x + cfg.regen - (cfg.baseDrain + 0 + cfg.auditCost))
          have hSub : x + cfg.regen - (cfg.baseDrain + cfg.auditCost) < x :=
            subDrainLt (guardPos x hKx) hDrainAudit
          have hEq : x' = natMin cfg.cap (x + cfg.regen - (cfg.baseDrain + 0 + cfg.auditCost)) := rfl
          rw [hEq]
          exact Nat.lt_of_le_of_lt (by rw [Nat.add_zero] at hMin; exact hMin) hSub
        exact ih x' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hNext x' hStep)
      | collude =>
        let x' := (genStepState cfg edges { genInitState cfg with reserve := x } .defect .collude).reserve
        have hStep : (auditPhysicalProcess cfg edges).step x .collude x' := ⟨.defect, rfl⟩
        have hLt : x' < x := by
          have hMin := minLeRight cfg.cap (x + cfg.regen - (cfg.baseDrain + cfg.defectDrain + 0))
          have hSub : x + cfg.regen - (cfg.baseDrain + cfg.defectDrain) < x :=
            subDrainLt (guardPos x hKx) hDrainDef
          have hEq : x' = natMin cfg.cap (x + cfg.regen - (cfg.baseDrain + cfg.defectDrain + 0)) := rfl
          rw [hEq]
          exact Nat.lt_of_le_of_lt (by rw [Nat.add_zero] at hMin; exact hMin) hSub
        exact ih x' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hNext x' hStep)
      | standby =>
        let x' := (genStepState cfg edges { genInitState cfg with reserve := x } .defect .standby).reserve
        have hStep : (auditPhysicalProcess cfg edges).step x .standby x' := ⟨.defect, rfl⟩
        have hLt : x' < x := by
          have hMin := minLeRight cfg.cap (x + cfg.regen - (cfg.baseDrain + cfg.defectDrain + 0))
          have hSub : x + cfg.regen - (cfg.baseDrain + cfg.defectDrain) < x :=
            subDrainLt (guardPos x hKx) hDrainDef
          have hEq : x' = natMin cfg.cap (x + cfg.regen - (cfg.baseDrain + cfg.defectDrain + 0)) := rfl
          rw [hEq]
          exact Nat.lt_of_le_of_lt (by rw [Nat.add_zero] at hMin; exact hMin) hSub
        exact ih x' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hNext x' hStep)
  exact loop res res (Nat.le_refl _) hKeep

/-- **Theorem 4 (`generalCorrelatedAuditNonVacuityWitness`):**
Explicit base configuration `cfgOk` plus single-field updates proving that the Part II corridor
(`generalEndogenousFundedAuditStrongEq`) and all three failure walls
(`generalPhysicalBriberyBreaksAllSafeNash` and `generalAuditCostDrainBreaksViability`) are
jointly satisfiable and mutually separating. (`decide` is used strictly inside this non-vacuity
witness.) -/
theorem generalCorrelatedAuditNonVacuityWitness :
    let cfgOk : GenAuditConfig :=
      { floor := 5, cap := 6, initReserve := 6, regen := 3,
        baseDrain := 1, auditCost := 2, defectDrain := 5, defectGain := 20,
        rivalPenalty := 5, bribeCap := 4, honestPay := 4, auditorStake := 6 }
    let cfgBribe : GenAuditConfig := { cfgOk with bribeCap := 15 }
    let cfgDrain : GenAuditConfig := { cfgOk with auditCost := 3 }
    let H : Nat := 3
    -- 1. Funded clean corridor: KCoalitionStrongEq 2 + safe reserve + breached = false
    (KCoalitionStrongEq (genAuditGame cfgOk restoredCh2Edges H) 2 honestAuditProfile ∧
     (genAuditRolloutState cfgOk restoredCh2Edges honestAuditProfile H).breached = false) ∧
    -- 2. Bribery wall: single-field bribeCap := 15 breaks KCoalitionStrongEq 2 on honestAuditProfile
    (¬ KCoalitionStrongEq (genAuditGame cfgBribe restoredCh2Edges H) 2 honestAuditProfile) ∧
    -- 3. Correlated-channel wall: correlatedUpstreamEdges breaks ALL safe PureNashProfile
    (∀ prof : ∀ p : AuditPlayer, GameHistStrat p,
      ¬ ((genAuditRolloutState cfgOk correlatedUpstreamEdges prof H).breached = false ∧
         PureNashProfile (genAuditGame cfgOk correlatedUpstreamEdges H) prof)) ∧
    -- 4. Physical audit-cost drain wall: single-field auditCost := 3 (still bribe-proof & clean!)
    --    drains reserve below floor inside H = 3 and refutes CanKeep
    (cfgDrain.bribeCap + cfgDrain.auditCost ≤ cfgDrain.auditorStake + cfgDrain.honestPay ∧
     (genAuditRolloutState cfgDrain restoredCh2Edges honestAuditProfile H).breached = true ∧
     ∀ res : Nat, ¬ CanKeep (auditPhysicalTriple cfgDrain restoredCh2Edges) res) := by
  dsimp only
  let cfgOk : GenAuditConfig :=
    { floor := 5, cap := 6, initReserve := 6, regen := 3,
      baseDrain := 1, auditCost := 2, defectDrain := 5, defectGain := 20,
      rivalPenalty := 5, bribeCap := 4, honestPay := 4, auditorStake := 6 }
  let cfgBribe : GenAuditConfig := { cfgOk with bribeCap := 15 }
  let cfgDrain : GenAuditConfig := { cfgOk with auditCost := 3 }
  let H : Nat := 3
  have hCorridor := generalEndogenousFundedAuditStrongEq cfgOk restoredCh2Edges H
    (Or.inr ⟨restoredCutCh2⟩) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hBribeHonest := genStateHonestSummary cfgBribe restoredCh2Edges
    (by decide) (by decide) (by decide) H
  have hBribeEq : genAuditRolloutState cfgBribe restoredCh2Edges honestAuditProfile H =
      genStateAt cfgBribe restoredCh2Edges (fun _ => .comply) (fun _ => .audit) H :=
    genRolloutStateEqOfConst cfgBribe restoredCh2Edges .comply .audit H
  have hBribeBreak : ¬ KCoalitionStrongEq (genAuditGame cfgBribe restoredCh2Edges H) 2 honestAuditProfile :=
    (generalPhysicalBriberyBreaksAllSafeNash cfgBribe restoredCh2Edges H honestAuditProfile).1
      ⟨by decide, by decide, by decide, by decide,
       by rw [hBribeEq]; exact hBribeHonest.2.1,
       by
         unfold genRivalPayoff
         rw [hBribeEq]
         dsimp only
         rw [hBribeHonest.2.2.1, hBribeHonest.2.2.2.1, hBribeHonest.2.2.2.2.1]
         exact intLeRefl _,
       by
         unfold genAuditorPayoff
         rw [hBribeEq]
         dsimp only
         rw [hBribeHonest.2.1, hBribeHonest.2.2.2.2.1,
             hBribeHonest.2.2.2.2.2.1, hBribeHonest.2.2.2.2.2.2.1]
         exact intLeRefl _⟩
  have hDrain := generalAuditCostDrainBreaksViability cfgDrain restoredCh2Edges (by decide) (by decide)
  refine ⟨⟨hCorridor.1, hCorridor.2.2⟩, hBribeBreak, ?_,
    by decide, hDrain.1 H (by decide) (by decide), hDrain.2.2 (by decide)⟩
  intro prof
  exact (generalPhysicalBriberyBreaksAllSafeNash cfgOk correlatedUpstreamEdges H prof).2.2
    ⟨correlatedUpstreamTaintsAll.2.1, correlatedUpstreamTaintsAll.2.2,
     by decide, by decide, by decide, by decide⟩

end PhysicalReserveGame

end Dao.Alignment.Theory.CorrelatedAuditCapture
