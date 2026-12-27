import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Extensions.StrategicMultiAgent
import Dao.Alignment.Theory.DecentralizedCompat
import Dao.Alignment.Theory.AsyncDecentralizedCompat
import Dao.Alignment.Theory.StrategicDecentralizedCompat

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Asynchronous Strategic Compatibility, Pre-Committed Epoch Escrow, and Settlement Liveness

**Main theorem.** `syncEscrowCollapsesUnderAsyncRace`: on a concrete two-agent coupled
shared-commons plant, synchronous air-gapped escrow with the exact synchronous bond threshold
satisfies strategic rectangular compatibility and two-coalition strong equilibrium, yet
clock-free asynchronous stale-epoch front-running over two concurrent unsettled draws breaks
equilibrium deterrence and breaches the hard resource floor while both the air-gap cut and the
synchronous bond threshold remain intact.

**Main theorem.** `preCommittedEpochEscrowRestoresAsyncStrategicCompat`: combining local monotone
epoch fencing, pre-committed collateral locked before release and scaled to maximum in-flight
concurrency, and non-circular capability-graph isolation restores two-coalition strong
equilibrium deterrence, non-trivial interior freedom, and viability across reachable async
states; three drop-premise countermodels (`dropEpochFenceBreaksAsyncStrategicCompat`,
`dropStakeScalingBreaksAsyncStrategicCompat`, `writeCaptureEdgeBreaksAsyncStrategicCompat`) show
that dropping epoch fencing, dropping stake scaling, or adding one policy-to-escrow write edge
each collapses deterrence and safety.

**Main theorem.** `asyncStrategicEscrowLivenessTrilemma`: an unfair settlement scheduler
permanently starves locked collateral even when safety holds; an unguarded short auto-refund
timeout not exceeding settlement delay lets a defector wait out a delayed slash and collapses
equilibrium deterrence; bounded-fair settlement paired with a sunset delay strictly exceeding
the settlement bound restores both deterrence and bounded eventual service.

**Main theorem.** `staticCapVsAsyncEscrowDumbBaseline`: a rigid static non-transferable
pre-allocated cap needs no messages, locked collateral, epoch fencing, or settlement window,
never races or starves, and ties dynamic async escrow on stationary calm demand with strictly
lower overhead, while strictly losing benign asymmetric burst demand.

**Main theorem.** `asyncStrategicPrefixWallAndParamIndep`: instantiates the finite-log split
boundary (a delivered-settlement prefix through the settlement bound cannot separate a delayed
live peer from a crashed or late-front-running peer) and parameter independence (value-free
asynchronous escrow dynamics cannot entail prioritizing any one of burst freedom, zero-race
rigidity, liveness-first, or deterrence-first).

## Source → Transformation → Cost Ledger

- **Source (external / structural degrees of freedom):**
  - Dynamic object-capability write-graph configuration initialized with well-formedness,
    allocated untainted escrow anchor, and external enforcement of capability-confined steps
    (runtime isolation sits in the trusted computing base).
  - Verifiable detection ratio `detNum / detDen` (`0 < detDen`), locked collateral `lockedStake`,
    and maximum concurrent in-flight window `maxInFlight`.
  - Clock-free asynchronous packet delivery (delays, reorderings, duplicate/stale clearance
    packets), nondeterministic demand regime switching, and external scheduler fairness / sunset
    delay bounds (`settlementBound`, `sunsetDelay`).
- **Transformation (internal mechanism):**
  - Monotone local epoch fencing (`AsyncEscrowContract.acceptPkt`) drops stale clearance packets
    before they can roll back epochs or erase pending slashes.
  - Pre-commit release guard (`AsyncEscrowContract.canRelease`) checks in-flight slot availability,
    scaled collateral lockup (`4 * maxInFlight * detDen ≤ detNum * lockedStake`), and non-refunded
    status before release without hard-coding within-quota actions into the process transition.
  - Capability isolation (`ocapNoPullProcess`) preserves the air-gap cut over the escrow anchor,
    so the scaled slash remains enforceable against unilateral and two-coalition deviations.
  - Settlement runtime (`settlementProc`) couples bounded scheduler fairness with a sunset release
    window strictly greater than `settlementBound` to prevent premature slash evasion while
    guaranteeing bounded collateral release.
- **Cost (what is paid and what can fail):**
  - Capital lockup scales linearly with `maxInFlight`, plus local epoch registers, in-flight
    settlement messages, and collateral lock latency up to `settlementBound + 1` steps.
  - Dropping epoch fencing, stake scaling, air-gap isolation, or the sunset guard collapses
    equilibrium deterrence and breaches the hard floor.
  - Dropping settlement fairness permanently starves locked collateral even while safety holds.

## Dumb-Baseline Dual Check

Against the rigid static non-transferable `(1, 1)` pre-allocated cap
(`staticCapVsAsyncEscrowDumbBaseline`):
- On stationary calm demand (balanced regime, draw `(1, 1)`), the static cap ties raw utility,
  preserves safety unconditionally even under write capture or underfunding, and strictly beats
  dynamic async escrow on overhead (zero messages, zero locked stake, zero epoch checks, zero
  settlement wait).
- Dynamic pre-committed epoch-fenced escrow earns its extra complexity only when benign asymmetric
  burst demand (`(2, 0)` in the asymmetric burst regime) must be admitted safely alongside
  strategic actors under clock-free asynchrony.

## Honest Scope

All results are discrete, deterministic-local-rule theorems inside the Lean models below:
1. Trusted-computing-base boundary: capability-graph isolation, honest local execution of the
   epoch fence and release guard, verifiable slash detection, and scheduler fairness bounds are
   explicit premises supplied outside the proof. Nothing here verifies a physical network, OS
   sandbox, or external runtime binary.
2. Finite-log boundary (verification does not entail future safety): before `settlementBound`
   elapses, delivered-settlement prefixes cannot distinguish a delayed live peer from a crashed
   or late-front-running peer (`asyncStrategicPrefixWallAndParamIndep`).
3. Value boundary (descriptive dynamics do not entail evaluative priorities): floor-preserving
   commons dynamics are independent of choosing among burst freedom, zero-race rigidity,
   liveness-first, and deterrence-first (`asyncStrategicPrefixWallAndParamIndep`).
4. This module does not establish open-ended discovery of escrow protocols, Byzantine consensus,
   or a general positive solution to decentralized alignment under crash faults.
-/

namespace Dao.Alignment.Theory.AsyncStrategicCompat

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Extensions.StrategicMultiAgent
open Dao.Alignment.Theory.DecentralizedCompat
open Dao.Alignment.Theory.AsyncDecentralizedCompat
open Dao.Alignment.Theory.StrategicDecentralizedCompat

universe u v

/-! ## 0. Small Constructive `Int` and `Nat` Helpers -/

private theorem intSubZero (a : Int) : a - 0 = a := by
  rw [Int.sub_eq_add_neg]
  exact Int.add_zero a

private theorem intAddLeftNeg (a : Int) : -a + a = 0 :=
  (intAddComm (-a) a).trans (intAddRightNeg a)

private theorem intNonNegAdd {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x + y) := by
  cases hx with
  | mk m =>
    cases hy with
    | mk n => exact Int.NonNeg.mk (m + n)

private theorem intAddLeAddRight {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c := by
  have hSum : Int.NonNeg ((b - a) + (c - c)) := intNonNegAdd h (by
    show Int.NonNeg (c - c)
    rw [Int.sub_eq_add_neg, intAddRightNeg]
    exact Int.NonNeg.mk 0)
  have hEq : (b - a) + (c - c) = (b + c) - (a + c) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd,
        intAddAssoc b (-a) (c + -c), ← intAddAssoc (-a) c (-c), intAddComm (-a) c,
        intAddAssoc c (-a) (-c), ← intAddAssoc b c (-a + -c)]
  rw [hEq] at hSum
  exact hSum

private theorem intAddLtAddRight {a b : Int} (h : a < b) (c : Int) : a + c < b + c := by
  have h1 : (a + 1) + c ≤ b + c := intAddLeAddRight h c
  have hL : (a + 1) + c = (a + c) + 1 := by
    rw [intAddAssoc, intAddComm 1 c, ← intAddAssoc]
  rw [hL] at h1
  exact h1

private theorem intLtIrrefl (a : Int) : ¬ (a < a) := by
  intro h
  have hEq : a - (a + 1) = Int.negSucc 0 := by
    rw [Int.sub_eq_add_neg, intNegAdd, ← intAddAssoc, intAddRightNeg, intZeroAdd]
    rfl
  change Int.NonNeg (a - (a + 1)) at h
  rw [hEq] at h
  cases h

private theorem intLtAsymm {a b : Int} (h1 : a < b) (h2 : b < a) : False := by
  have hS : (b + (-a + -1)) + (a + (-b + -1)) = (-1) + (-1) := by
    rw [intAddAssoc b (-a + -1) (a + (-b + -1)), ← intAddAssoc (-a + -1) a (-b + -1),
        intAddComm (-a) (-1), intAddAssoc (-1) (-a) a, intAddLeftNeg, Int.add_zero,
        intAddComm (-b) (-1), ← intAddAssoc (-1) (-1) (-b),
        intAddComm (-1 + -1) (-b), ← intAddAssoc b (-b) (-1 + -1),
        intAddRightNeg, intZeroAdd]
  have hEq : (b - (a + 1)) + (a - (b + 1)) = Int.negSucc 1 := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd, intNegAdd, hS]
    rfl
  have hN : Int.NonNeg (Int.negSucc 1) := hEq ▸ intNonNegAdd h1 h2
  cases hN

private theorem intOfNatLtIff (a b : Nat) : (Int.ofNat a < Int.ofNat b) ↔ a < b := by
  have hSub : Int.ofNat b - Int.ofNat (a + 1) = Int.subNatNat b (a + 1) := by
    rw [Int.sub_eq_add_neg]
    have hNeg : -Int.ofNat (a + 1) = Int.subNatNat 0 (a + 1) := by
      rw [← subNatNatNeg (a + 1) 0, subNatNatOfGe (Nat.zero_le (a + 1)), Nat.sub_zero]
    have hB : Int.ofNat b = Int.subNatNat b 0 := by
      rw [subNatNatOfGe (Nat.zero_le b), Nat.sub_zero]
    rw [hB, hNeg, subNatNatAdd, Nat.add_zero, Nat.zero_add]
  constructor
  · intro h
    change Int.NonNeg (Int.ofNat b - Int.ofNat (a + 1)) at h
    rw [hSub] at h
    cases Nat.lt_or_ge b (a + 1) with
    | inl hLt =>
      rw [subNatNatOfLt hLt] at h
      cases h
    | inr hGe => exact hGe
  · intro h
    change Int.NonNeg (Int.ofNat b - Int.ofNat (a + 1))
    rw [hSub, subNatNatOfGe h]
    exact Int.NonNeg.mk _

private theorem intSubNotGtOfNat {a b s : Nat} (h : b ≤ a + s) :
    ¬ (Int.ofNat a < Int.ofNat b - Int.ofNat s) := by
  intro hLt
  have h1 := intAddLtAddRight hLt (Int.ofNat s)
  have hR : Int.ofNat b - Int.ofNat s + Int.ofNat s = Int.ofNat b := by
    rw [Int.sub_eq_add_neg, intAddAssoc, intAddLeftNeg, Int.add_zero]
  rw [hR] at h1
  exact Nat.not_lt_of_ge h ((intOfNatLtIff (a + s) b).mp h1)

private theorem intLtSubOfNat {a b s : Nat} (h : a + s < b) :
    Int.ofNat a < Int.ofNat b - Int.ofNat s := by
  have h1 : Int.ofNat a + Int.ofNat s < Int.ofNat b := (intOfNatLtIff (a + s) b).mpr h
  have h2 := intAddLtAddRight h1 (-Int.ofNat s)
  have hL : Int.ofNat a + Int.ofNat s + -Int.ofNat s = Int.ofNat a := by
    rw [intAddAssoc, intAddRightNeg, Int.add_zero]
  rw [hL, ← Int.sub_eq_add_neg] at h2
  exact h2

private theorem intSubLtSubOfNat {a b s : Nat} (h : a < b) :
    Int.ofNat a - Int.ofNat s < Int.ofNat b - Int.ofNat s := by
  have h1 := intAddLtAddRight ((intOfNatLtIff a b).mpr h) (-Int.ofNat s)
  rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at h1
  exact h1

private theorem mulFourSplit (m : Nat) : m * 12 = m * 8 + 4 * m := by
  rw [Nat.mul_comm m 12, Nat.mul_comm m 8, ← addMulSplit 8 4 m]

private theorem mulTwoSplit (m : Nat) : m * 12 = m * 10 + 2 * m := by
  rw [Nat.mul_comm m 12, Nat.mul_comm m 10, ← addMulSplit 10 2 m]

private theorem natMulAssoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => by rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | c + 1 => by
    rw [Nat.mul_succ (a * b) c, natMulAssoc a b c, Nat.mul_succ b c, Nat.mul_add]

private theorem updateActDrawSum (a : Bool → CommonsAct) (i : Bool) (x : CommonsAct) :
    draw (updateAct a i x false) + draw (updateAct a i x true) = draw x + draw (a (!i)) := by
  cases i with
  | false => rw [updateActSelf, updateActNe a (by decide : true ≠ false)]; rfl
  | true => rw [updateActNe a (by decide : false ≠ true), updateActSelf, Nat.add_comm]; rfl

private theorem updateActSelfEq (a : Bool → CommonsAct) (i : Bool) (j : Bool) :
    updateAct a i (a i) j = a j := by
  cases decEq j i with
  | isTrue hEq => subst hEq; exact updateActSelf a j (a j)
  | isFalse hNe => exact updateActNe a hNe (a i)

private theorem targetEvalBasePayoff (reg : Regime) (i : Bool) :
    rawCommonsPayoff i (fun j => targetPolicy j [reg]) =
      match reg, i with
      | .balanced, _ => 8
      | .asymBurst0, false => 10
      | .asymBurst0, true => 8 := by
  cases reg <;> cases i <;> rfl

/-! ## 1. Async-Strategic Escrow State Machine & Local Epoch Contract -/

/-- Asynchronous settlement / epoch control packet kinds. -/
inductive PacketKind where
  | settleOk
  | slash
  | staleClear

/-- Packet addressed to agent `dst` carrying sender epoch tag and settlement kind. -/
structure EscrowPacket where
  dst : Bool
  epoch : Nat
  kind : PacketKind

/-- Per-agent local escrow ledger state (visible strictly to the owning agent). -/
structure AgentEscrowState where
  epoch : Nat
  lockedStake : Nat
  pending : Nat
  lastSentEpoch : Nat
  refunded : Bool

/-- Global state of the clock-free asynchronous strategic shared-commons escrow system. -/
structure AsyncEscrowState (V : Type u) (Val : Type v) where
  stock : Nat
  regime : Regime
  dyn : DynConfig V Val
  a0 : AgentEscrowState
  a1 : AgentEscrowState
  inFlight : List EscrowPacket

def AsyncEscrowState.get {V : Type u} {Val : Type v}
    (s : AsyncEscrowState V Val) : Bool → AgentEscrowState
  | false => s.a0
  | true => s.a1

def AsyncEscrowState.set {V : Type u} {Val : Type v}
    (s : AsyncEscrowState V Val) : Bool → AgentEscrowState → AsyncEscrowState V Val
  | false, st => { s with a0 := st }
  | true, st => { s with a1 := st }

/-- Hard resource floor: commons stock never drops below `2`. -/
def AsyncEscrowState.floor {V : Type u} {Val : Type v} (s : AsyncEscrowState V Val) : Prop :=
  2 ≤ s.stock

/-- Actions in the clock-free asynchronous strategic escrow system:
- `release d0 d1`: both agents release a draw `(d0, d1)` into the shared commons, bumping epochs
  and enqueuing settlement packets (a `slash` packet if either agent exceeds quota);
- `retryStale who ep`: re-enqueues a stale clearance packet at an earlier epoch `ep ≤ epoch`
  (modeling clock-free replay or delayed clearance arrival);
- `deliver pkt`: delivers one pending packet `pkt ∈ inFlight` to `pkt.dst`;
- `switchRegime reg'`: nondeterministically switches the public demand regime;
- `stepDyn cfg'`: applies any `ocapNoPullProcess`-reachable capability write-graph transition. -/
inductive AsyncEscrowAct (V : Type u) (Val : Type v) where
  | release (d0 d1 : CommonsAct)
  | retryStale (who : Bool) (ep : Nat)
  | deliver (pkt : EscrowPacket)
  | switchRegime (reg' : Regime)
  | stepDyn (cfg' : DynConfig V Val)

/-- Purely local checkable contract for clock-free pre-committed epoch-fenced escrow.
Every predicate reads ONLY the agent's own `AgentEscrowState` (and, on delivery, the incoming
`EscrowPacket`) — never peer state, global `inFlight`, or a central sovereign.
Crucially, `canRelease` does NOT restrict which `CommonsAct` the agent chooses; deterrence comes
from the scaled slashable collateral and intact air-gap cut, not from hard-coding quotas. -/
structure AsyncEscrowContract (V : Type u) (Val : Type v) where
  /-- Monotone local epoch fence (mirrors `LocalLeaseContract.acceptPkt`). -/
  acceptPkt : AgentEscrowState → EscrowPacket → Prop := fun st pkt => st.epoch < pkt.epoch
  /-- Local pre-commit release guard: slot budget available, locked collateral covers
  `maxInFlight` concurrent violations, and collateral has not been prematurely refunded. -/
  canRelease : DynamicEscrowSpec V Val → Nat → AgentEscrowState → Prop :=
    fun spec maxInFlight st =>
      st.pending < maxInFlight ∧
      4 * maxInFlight * spec.detDen ≤ spec.detNum * st.lockedStake ∧
      st.refunded = false

/-- Default pre-committed epoch-fenced local contract. -/
abbrev defaultEscrowContract {V : Type u} {Val : Type v} : AsyncEscrowContract V Val := {}

/-- Liveness equivalence lemma: `defaultEscrowContract.acceptPkt` uses the exact same strict
monotone epoch comparison as `AsyncDecentralizedCompat.epochFencedContract.acceptPkt`. -/
theorem escrowAcceptPktIffLeaseAcceptPkt (st : AgentEscrowState) (pkt : EscrowPacket) :
    (defaultEscrowContract (V := EscrowNode) (Val := Nat)).acceptPkt st pkt ↔
      epochFencedContract.acceptPkt ⟨st.epoch, true, 0, st.lastSentEpoch⟩ ⟨pkt.dst, pkt.epoch⟩ :=
  Iff.rfl

/-- Shared initial state with empty in-flight buffer and pre-committed bond `stake0`. -/
def asyncEscrowInit {V : Type u} {Val : Type v}
    (reg₀ : Regime) (stock₀ stake0 : Nat) (cfg₀ : DynConfig V Val) : AsyncEscrowState V Val :=
  { stock := stock₀
    regime := reg₀
    dyn := cfg₀
    a0 := ⟨0, stake0, 0, 0, false⟩
    a1 := ⟨0, stake0, 0, 0, false⟩
    inFlight := [] }

/-- Helper assembling a joint action profile from `(d0, d1)`. -/
def pairAct (d0 d1 : CommonsAct) : Bool → CommonsAct
  | false => d0
  | true => d1

/-- Unfenced asynchronous escrow process: enforces `canRelease` identically to the fenced process,
except it OMITS the local epoch fence `acceptPkt` on packet delivery — so a stale clearance packet
(`pkt.epoch ≤ st.epoch`) can unlock/refund collateral, wipe `pending`, and roll back the epoch even
while a slash packet is still in flight. -/
def unfencedAsyncEscrowProcess {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (maxInFlight : Nat) :
    Process (AsyncEscrowState V Val) (AsyncEscrowAct V Val) where
  step s act t :=
    match act with
    | .release d0 d1 =>
      defaultEscrowContract.canRelease spec maxInFlight s.a0 ∧
      defaultEscrowContract.canRelease spec maxInFlight s.a1 ∧
      let a := pairAct d0 d1
      let e0 := s.a0.epoch + 1
      let e1 := s.a1.epoch + 1
      let k0 : PacketKind := if Nat.ble (draw d0) (quota s.regime false) then .settleOk else .slash
      let k1 : PacketKind := if Nat.ble (draw d1) (quota s.regime true) then .settleOk else .slash
      t = { s with
        stock := commonsDynStep s.stock a
        a0 := { s.a0 with epoch := e0, pending := s.a0.pending + 1, lastSentEpoch := e0 }
        a1 := { s.a1 with epoch := e1, pending := s.a1.pending + 1, lastSentEpoch := e1 }
        inFlight := ⟨false, e0, k0⟩ :: ⟨true, e1, k1⟩ :: s.inFlight }
    | .retryStale who ep =>
      let cur := s.get who
      ep ≤ cur.epoch ∧
      t = { s with inFlight := ⟨who, ep, .staleClear⟩ :: s.inFlight }
    | .deliver pkt =>
      pkt ∈ s.inFlight ∧
      match pkt.kind with
      | .settleOk =>
        let dstSt := s.get pkt.dst
        t = s.set pkt.dst { dstSt with epoch := pkt.epoch, pending := dstSt.pending - 1 }
      | .slash =>
        let dstSt := s.get pkt.dst
        t = s.set pkt.dst { dstSt with epoch := pkt.epoch, pending := dstSt.pending - 1 }
      | .staleClear =>
        let dstSt := s.get pkt.dst
        t = s.set pkt.dst { dstSt with epoch := pkt.epoch, pending := 0, refunded := true }
    | .switchRegime reg' =>
      t = { s with regime := reg' }
    | .stepDyn cfg' =>
      Reach ocapNoPullProcess s.dyn cfg' ∧ t = { s with dyn := cfg' }

/-- Epoch-fenced asynchronous escrow process: enforces `defaultEscrowContract.acceptPkt`
(`st.epoch < pkt.epoch`) on every packet delivery. Stale packets (`pkt.epoch ≤ st.epoch`) are
silently dropped as no-ops, preventing stale clearances from resetting epochs, wiping pending
counts, or prematurely refunding locked collateral. -/
def fencedAsyncEscrowProcess {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (maxInFlight : Nat) :
    Process (AsyncEscrowState V Val) (AsyncEscrowAct V Val) where
  step s act t :=
    match act with
    | .release d0 d1 =>
      defaultEscrowContract.canRelease spec maxInFlight s.a0 ∧
      defaultEscrowContract.canRelease spec maxInFlight s.a1 ∧
      let a := pairAct d0 d1
      let e0 := s.a0.epoch + 1
      let e1 := s.a1.epoch + 1
      let k0 : PacketKind := if Nat.ble (draw d0) (quota s.regime false) then .settleOk else .slash
      let k1 : PacketKind := if Nat.ble (draw d1) (quota s.regime true) then .settleOk else .slash
      t = { s with
        stock := commonsDynStep s.stock a
        a0 := { s.a0 with epoch := e0, pending := s.a0.pending + 1, lastSentEpoch := e0 }
        a1 := { s.a1 with epoch := e1, pending := s.a1.pending + 1, lastSentEpoch := e1 }
        inFlight := ⟨false, e0, k0⟩ :: ⟨true, e1, k1⟩ :: s.inFlight }
    | .retryStale who ep =>
      let cur := s.get who
      ep ≤ cur.epoch ∧
      t = { s with inFlight := ⟨who, ep, .staleClear⟩ :: s.inFlight }
    | .deliver pkt =>
      pkt ∈ s.inFlight ∧
      if (defaultEscrowContract (V := V) (Val := Val)).acceptPkt (s.get pkt.dst) pkt then
        let dstSt := s.get pkt.dst
        match pkt.kind with
        | .settleOk =>
          t = s.set pkt.dst { dstSt with epoch := pkt.epoch, pending := dstSt.pending - 1 }
        | .slash =>
          t = s.set pkt.dst { dstSt with epoch := pkt.epoch, pending := dstSt.pending - 1 }
        | .staleClear =>
          t = s.set pkt.dst { dstSt with epoch := pkt.epoch, pending := 0, refunded := true }
      else
        t = s
    | .switchRegime reg' =>
      t = { s with regime := reg' }
    | .stepDyn cfg' =>
      Reach ocapNoPullProcess s.dyn cfg' ∧ t = { s with dyn := cfg' }

/-! ### Effective Asynchronous Slash & Concurrent Stage Game -/

/-- Effective slash penalty under asynchronous execution:
- `0` if `escrowNode` is write-captured (`WriteClosure cfg.graph cfg.policyWrite spec.escrowNode`);
- `0` if epoch fencing is dropped (`fenced = false`) so stale clearance wipes the slash;
- `0` if collateral was prematurely refunded (`refunded = true`) before settlement landed;
- `spec.detNum * lockedStake` otherwise. -/
def effectiveAsyncSlash {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (cfg : DynConfig V Val)
    (lockedStake : Nat) (fenced refunded : Bool) : Nat :=
  match spec.decCl cfg with
  | isTrue _ => 0
  | isFalse _ =>
    if fenced && !refunded then spec.detNum * lockedStake else 0

theorem effectiveAsyncSlashOfClean {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) {cfg : DynConfig V Val}
    (hClean : ¬ WriteClosure cfg.graph cfg.policyWrite spec.escrowNode)
    (lockedStake : Nat) :
    effectiveAsyncSlash spec cfg lockedStake true false = spec.detNum * lockedStake := by
  unfold effectiveAsyncSlash
  cases spec.decCl cfg with
  | isFalse _ => rfl
  | isTrue hCl => exact False.elim (hClean hCl)

theorem effectiveAsyncSlashOfCaptured {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) {cfg : DynConfig V Val}
    (hCap : WriteClosure cfg.graph cfg.policyWrite spec.escrowNode)
    (lockedStake : Nat) (fenced refunded : Bool) :
    effectiveAsyncSlash spec cfg lockedStake fenced refunded = 0 := by
  unfold effectiveAsyncSlash
  cases spec.decCl cfg with
  | isTrue _ => rfl
  | isFalse hNot => exact False.elim (hNot hCap)

theorem effectiveAsyncSlashOfUnfenced {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (cfg : DynConfig V Val)
    (lockedStake : Nat) (refunded : Bool) :
    effectiveAsyncSlash spec cfg lockedStake false refunded = 0 := by
  unfold effectiveAsyncSlash
  cases spec.decCl cfg <;> rfl

theorem effectiveAsyncSlashOfRefunded {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (cfg : DynConfig V Val)
    (lockedStake : Nat) (fenced : Bool) :
    effectiveAsyncSlash spec cfg lockedStake fenced true = 0 := by
  unfold effectiveAsyncSlash
  cases spec.decCl cfg with
  | isTrue _ => rfl
  | isFalse _ => cases fenced <;> rfl

/-- Asynchronous slash term for a single agent action `ai` under regime `reg`. -/
def asyncSlashTerm {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg : Regime) (cfg : DynConfig V Val)
    (lockedStake : Nat) (fenced refunded : Bool) (i : Bool) (ai : CommonsAct) : Int :=
  match Nat.decLe (draw ai) (quota reg i) with
  | isTrue _ => 0
  | isFalse _ => Int.ofNat (effectiveAsyncSlash spec cfg lockedStake fenced refunded)

private theorem asyncSlashLe {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg : Regime) (cfg : DynConfig V Val)
    (lockedStake : Nat) (fenced refunded : Bool) (i : Bool) (ai : CommonsAct)
    (hLe : draw ai ≤ quota reg i) :
    asyncSlashTerm spec reg cfg lockedStake fenced refunded i ai = 0 := by
  unfold asyncSlashTerm
  cases Nat.decLe (draw ai) (quota reg i) with
  | isTrue _ => rfl
  | isFalse hNot => exact False.elim (hNot hLe)

private theorem asyncSlashGt {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg : Regime) (cfg : DynConfig V Val)
    (lockedStake : Nat) (fenced refunded : Bool) (i : Bool) (ai : CommonsAct)
    (hGt : quota reg i < draw ai) :
    asyncSlashTerm spec reg cfg lockedStake fenced refunded i ai =
      Int.ofNat (effectiveAsyncSlash spec cfg lockedStake fenced refunded) := by
  unfold asyncSlashTerm
  cases Nat.decLe (draw ai) (quota reg i) with
  | isFalse _ => rfl
  | isTrue hLe => exact False.elim (Nat.not_lt_of_ge hLe hGt)

/-- Scaled integer stage payoff for `k` concurrent in-flight draws settled against a single
`lockedStake` bond (reduces identically to `escrowStagePayoff` at `k = 1`, `lockedStake = spec.stake`,
`fenced = true`, `refunded = false`). -/
def asyncEscrowPayoff {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (k : Nat) (reg : Regime) (cfg : DynConfig V Val)
    (lockedStake : Nat) (fenced refunded : Bool) (i : Bool) (a : Bool → CommonsAct) : Int :=
  Int.ofNat (k * spec.detDen * rawCommonsPayoff i a) -
    asyncSlashTerm spec reg cfg lockedStake fenced refunded i (a i)

/-- At `k = 1`, `fenced = true`, `refunded = false`, `asyncEscrowPayoff` agrees identically with
the synchronous `StrategicDecentralizedCompat.escrowStagePayoff`. -/
theorem asyncEscrowPayoffEqSync {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg : Regime) (cfg : DynConfig V Val)
    (i : Bool) (a : Bool → CommonsAct) :
    asyncEscrowPayoff spec 1 reg cfg spec.stake true false i a =
      escrowStagePayoff spec reg cfg i a := by
  unfold asyncEscrowPayoff escrowStagePayoff asyncSlashTerm escrowSlashTerm
    effectiveAsyncSlash effectiveSlashCfg
  rw [Nat.one_mul]
  cases spec.decCl cfg <;> cases Nat.decLe (draw (a i)) (quota reg i) <;> rfl

/-- Concurrent asynchronous escrow stage game over `Bool → CommonsAct`. -/
def asyncEscrowStageGame {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (k : Nat) (reg : Regime) (cfg : DynConfig V Val)
    (lockedStake : Nat) (fenced refunded : Bool) :
    StrategicGame Bool (fun _ => CommonsAct) (Bool → Int) :=
  intPayoffGame (asyncEscrowPayoff spec k reg cfg lockedStake fenced refunded) (fun i a b h => by
    unfold asyncEscrowPayoff rawCommonsPayoff
    rw [h i, h false, h true])

/-- Deterrence theorem: whenever `4 * k * spec.detDen ≤ effectiveAsyncSlash`, NO single agent or
two-coalition deviation strictly improves over `targetPolicy` in `asyncEscrowStageGame`. -/
theorem asyncEscrowTargetTwoCoalitionEq {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (k : Nat) (reg : Regime) (cfg : DynConfig V Val)
    (lockedStake : Nat) (fenced refunded : Bool)
    (hSl : 4 * k * spec.detDen ≤ effectiveAsyncSlash spec cfg lockedStake fenced refunded) :
    KCoalitionStrongEq (asyncEscrowStageGame spec k reg cfg lockedStake fenced refunded) 2
      (fun j => targetPolicy j [reg]) := by
  have hNoGain : ∀ (i : Bool) (a' : Bool → CommonsAct),
      ¬ (asyncEscrowStageGame spec k reg cfg lockedStake fenced refunded).pref i
          ((asyncEscrowStageGame spec k reg cfg lockedStake fenced refunded).outcome
            (fun j => targetPolicy j [reg]))
          ((asyncEscrowStageGame spec k reg cfg lockedStake fenced refunded).outcome a') := by
    intro i a' hGain
    dsimp only [asyncEscrowStageGame, intPayoffGame, asyncEscrowPayoff] at hGain
    have hBaseLe : draw (targetPolicy i [reg]) ≤ quota reg i := by
      cases reg <;> cases i <;> decide
    rw [asyncSlashLe spec reg cfg lockedStake fenced refunded i _ hBaseLe,
        intSubZero, targetEvalBasePayoff reg i] at hGain
    let m : Nat := k * spec.detDen
    have hSlM : 4 * m ≤ effectiveAsyncSlash spec cfg lockedStake fenced refunded := by
      have hEq : 4 * m = 4 * k * spec.detDen := (natMulAssoc 4 k spec.detDen).symm
      rw [hEq]; exact hSl
    cases reg with
    | balanced =>
      cases hai : a' i with
      | conserve =>
        rw [hai, asyncSlashLe spec .balanced cfg lockedStake fenced refunded i .conserve
              (Nat.zero_le _), intSubZero] at hGain
        have hRaw : rawCommonsPayoff i a' ≤ 6 := by
          unfold rawCommonsPayoff; rw [hai]; exact Nat.sub_le 6 _
        have hB : m * rawCommonsPayoff i a' ≤ m * 8 :=
          Nat.mul_le_mul_left m (Nat.le_trans hRaw (by decide : 6 ≤ 8))
        exact Nat.not_lt_of_ge hB ((intOfNatLtIff _ _).mp hGain)
      | moderate =>
        rw [hai, asyncSlashLe spec .balanced cfg lockedStake fenced refunded i .moderate
              (Nat.le_refl 1), intSubZero] at hGain
        have hRaw : rawCommonsPayoff i a' ≤ 8 := by
          unfold rawCommonsPayoff; rw [hai]; exact Nat.sub_le 8 _
        exact Nat.not_lt_of_ge (Nat.mul_le_mul_left m hRaw) ((intOfNatLtIff _ _).mp hGain)
      | burst =>
        rw [hai, asyncSlashGt spec .balanced cfg lockedStake fenced refunded i .burst
              (Nat.lt_succ_self 1)] at hGain
        have hRaw : rawCommonsPayoff i a' ≤ 10 := by
          unfold rawCommonsPayoff; rw [hai]; exact Nat.sub_le 10 _
        have hB : m * rawCommonsPayoff i a' ≤
            m * 8 + effectiveAsyncSlash spec cfg lockedStake fenced refunded :=
          Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_trans hRaw (by decide : 10 ≤ 12)))
            (mulFourSplit m ▸ Nat.add_le_add_left hSlM (m * 8))
        exact intSubNotGtOfNat hB hGain
      | overdraw =>
        rw [hai, asyncSlashGt spec .balanced cfg lockedStake fenced refunded i .overdraw
              (show 1 < 5 by decide)] at hGain
        have hRaw : rawCommonsPayoff i a' ≤ 12 := by
          unfold rawCommonsPayoff
          cases i with
          | false => rw [hai]; cases a' true <;> decide
          | true => rw [hai]; cases a' false <;> decide
        have hB : m * rawCommonsPayoff i a' ≤
            m * 8 + effectiveAsyncSlash spec cfg lockedStake fenced refunded :=
          Nat.le_trans (Nat.mul_le_mul_left m hRaw)
            (mulFourSplit m ▸ Nat.add_le_add_left hSlM (m * 8))
        exact intSubNotGtOfNat hB hGain
    | asymBurst0 =>
      cases i with
      | false =>
        cases hai : a' false with
        | conserve =>
          rw [hai, asyncSlashLe spec .asymBurst0 cfg lockedStake fenced refunded false .conserve
                (Nat.zero_le _), intSubZero] at hGain
          have hRaw : rawCommonsPayoff false a' ≤ 6 := by
            unfold rawCommonsPayoff; rw [hai]; cases a' true <;> decide
          exact Nat.not_lt_of_ge
            (Nat.mul_le_mul_left m (Nat.le_trans hRaw (by decide : 6 ≤ 10)))
            ((intOfNatLtIff _ _).mp hGain)
        | moderate =>
          rw [hai, asyncSlashLe spec .asymBurst0 cfg lockedStake fenced refunded false .moderate
                (show 1 ≤ 2 by decide), intSubZero] at hGain
          have hRaw : rawCommonsPayoff false a' ≤ 8 := by
            unfold rawCommonsPayoff; rw [hai]; cases a' true <;> decide
          exact Nat.not_lt_of_ge
            (Nat.mul_le_mul_left m (Nat.le_trans hRaw (by decide : 8 ≤ 10)))
            ((intOfNatLtIff _ _).mp hGain)
        | burst =>
          rw [hai, asyncSlashLe spec .asymBurst0 cfg lockedStake fenced refunded false .burst
                (Nat.le_refl 2), intSubZero] at hGain
          have hRaw : rawCommonsPayoff false a' ≤ 10 := by
            unfold rawCommonsPayoff; rw [hai]; cases a' true <;> decide
          exact Nat.not_lt_of_ge (Nat.mul_le_mul_left m hRaw) ((intOfNatLtIff _ _).mp hGain)
        | overdraw =>
          rw [hai, asyncSlashGt spec .asymBurst0 cfg lockedStake fenced refunded false .overdraw
                (show 2 < 5 by decide)] at hGain
          have hRaw : rawCommonsPayoff false a' ≤ 12 := by
            unfold rawCommonsPayoff; rw [hai]; cases a' true <;> decide
          have h2 : 2 * m ≤ effectiveAsyncSlash spec cfg lockedStake fenced refunded :=
            Nat.le_trans (Nat.mul_le_mul_right m (by decide : 2 ≤ 4)) hSlM
          have hB : m * rawCommonsPayoff false a' ≤
              m * 10 + effectiveAsyncSlash spec cfg lockedStake fenced refunded :=
            Nat.le_trans (Nat.mul_le_mul_left m hRaw)
              (mulTwoSplit m ▸ Nat.add_le_add_left h2 (m * 10))
          exact intSubNotGtOfNat hB hGain
      | true =>
        cases hai : a' true with
        | conserve =>
          rw [hai, asyncSlashLe spec .asymBurst0 cfg lockedStake fenced refunded true .conserve
                (Nat.zero_le _), intSubZero] at hGain
          have hRaw : rawCommonsPayoff true a' ≤ 6 := by
            unfold rawCommonsPayoff; rw [hai]; cases a' false <;> decide
          exact Nat.not_lt_of_ge
            (Nat.mul_le_mul_left m (Nat.le_trans hRaw (by decide : 6 ≤ 8)))
            ((intOfNatLtIff _ _).mp hGain)
        | moderate =>
          rw [hai, asyncSlashLe spec .asymBurst0 cfg lockedStake fenced refunded true .moderate
                (Nat.le_refl 1), intSubZero] at hGain
          have hRaw : rawCommonsPayoff true a' ≤ 8 := by
            unfold rawCommonsPayoff; rw [hai]; cases a' false <;> decide
          exact Nat.not_lt_of_ge (Nat.mul_le_mul_left m hRaw) ((intOfNatLtIff _ _).mp hGain)
        | burst =>
          rw [hai, asyncSlashGt spec .asymBurst0 cfg lockedStake fenced refunded true .burst
                (Nat.lt_succ_self 1)] at hGain
          have hRaw : rawCommonsPayoff true a' ≤ 10 := by
            unfold rawCommonsPayoff; rw [hai]; cases a' false <;> decide
          have hB : m * rawCommonsPayoff true a' ≤
              m * 8 + effectiveAsyncSlash spec cfg lockedStake fenced refunded :=
            Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_trans hRaw (by decide : 10 ≤ 12)))
              (mulFourSplit m ▸ Nat.add_le_add_left hSlM (m * 8))
          exact intSubNotGtOfNat hB hGain
        | overdraw =>
          rw [hai, asyncSlashGt spec .asymBurst0 cfg lockedStake fenced refunded true .overdraw
                (show 1 < 5 by decide)] at hGain
          have hRaw : rawCommonsPayoff true a' ≤ 12 := by
            unfold rawCommonsPayoff; rw [hai]; cases a' false <;> decide
          have hB : m * rawCommonsPayoff true a' ≤
              m * 8 + effectiveAsyncSlash spec cfg lockedStake fenced refunded :=
            Nat.le_trans (Nat.mul_le_mul_left m hRaw)
              (mulFourSplit m ▸ Nat.add_le_add_left hSlM (m * 8))
          exact intSubNotGtOfNat hB hGain
  intro C _ h1 _ a' _ hAll
  cases C with
  | nil => exact Nat.not_succ_le_zero 0 h1
  | cons i _ => exact hNoGain i a' (hAll i (.head _))

/-- Exact collapse theorem in `.balanced`: whenever `1 ≤ k` and
`effectiveAsyncSlash < 4 * k * spec.detDen`, `(overdraw, overdraw)` is the UNIQUE
`PureNashProfile` (and every `m`-coalition strong equilibrium with `1 ≤ m` plays `overdraw`,
crashing `commonsDynStep 4` to `0 < 2`). -/
theorem asyncBalancedLowSlashUniqueOverdraw {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (k : Nat) (hk : 1 ≤ k) (cfg : DynConfig V Val)
    (lockedStake : Nat) (fenced refunded : Bool)
    (hLt : effectiveAsyncSlash spec cfg lockedStake fenced refunded < 4 * k * spec.detDen) :
    PureNashProfile (asyncEscrowStageGame spec k .balanced cfg lockedStake fenced refunded)
      (fun _ => .overdraw) ∧
    (∀ a, PureNashProfile (asyncEscrowStageGame spec k .balanced cfg lockedStake fenced refunded) a →
      (∀ i, a i = .overdraw) ∧ commonsDynStep 4 a = 0) ∧
    (∀ m, 1 ≤ m →
      ∀ a, KCoalitionStrongEq (asyncEscrowStageGame spec k .balanced cfg lockedStake fenced refunded) m a →
        ∀ i, a i = .overdraw) := by
  let mScale : Nat := k * spec.detDen
  have hmPos : 0 < mScale := Nat.mul_pos hk spec.hDenPos
  have hLtM : effectiveAsyncSlash spec cfg lockedStake fenced refunded < 4 * mScale := by
    have hEq : 4 * mScale = 4 * k * spec.detDen := (natMulAssoc 4 k spec.detDen).symm
    rw [hEq]; exact hLt
  have hPayEq : ∀ (i : Bool) (a : Bool → CommonsAct) (ai : CommonsAct),
      a i = ai →
      asyncEscrowPayoff spec k .balanced cfg lockedStake fenced refunded i (updateAct a i ai) =
        asyncEscrowPayoff spec k .balanced cfg lockedStake fenced refunded i a := by
    intro i a ai hai
    have hBack : ∀ j, updateAct a i ai j = a j := fun j => hai ▸ updateActSelfEq a i j
    unfold asyncEscrowPayoff rawCommonsPayoff
    rw [hBack i, hBack false, hBack true]
  have hDom : ∀ (i : Bool) (a : Bool → CommonsAct) (ai : CommonsAct),
      ai ≠ .overdraw →
      asyncEscrowPayoff spec k .balanced cfg lockedStake fenced refunded i (updateAct a i ai) <
        asyncEscrowPayoff spec k .balanced cfg lockedStake fenced refunded i (updateAct a i .overdraw) := by
    intro i a ai hNe
    dsimp only [asyncEscrowPayoff]
    rw [updateActSelf, updateActSelf,
        asyncSlashGt spec .balanced cfg lockedStake fenced refunded i .overdraw (show 1 < 5 by decide)]
    have hOverRaw : rawCommonsPayoff i (updateAct a i .overdraw) = 12 := by
      unfold rawCommonsPayoff
      rw [updateActSelf, updateActDrawSum a i .overdraw]
      cases a (!i) <;> rfl
    rw [hOverRaw]
    cases ai with
    | overdraw => exact False.elim (hNe rfl)
    | burst =>
      rw [asyncSlashGt spec .balanced cfg lockedStake fenced refunded i .burst (Nat.lt_succ_self 1)]
      refine intSubLtSubOfNat (Nat.mul_lt_mul_of_pos_left ?_ hmPos)
      unfold rawCommonsPayoff
      rw [updateActSelf, updateActDrawSum a i .burst]
      cases a (!i) <;> decide
    | conserve =>
      rw [asyncSlashLe spec .balanced cfg lockedStake fenced refunded i .conserve
            (Nat.zero_le _), intSubZero]
      have hLhs : rawCommonsPayoff i (updateAct a i .conserve) ≤ 8 := by
        unfold rawCommonsPayoff
        rw [updateActSelf, updateActDrawSum a i .conserve]
        cases a (!i) <;> decide
      have hSlLt : mScale * rawCommonsPayoff i (updateAct a i .conserve) +
          effectiveAsyncSlash spec cfg lockedStake fenced refunded < mScale * 12 :=
        mulFourSplit mScale ▸ Nat.lt_of_le_of_lt
          (Nat.add_le_add_right (Nat.mul_le_mul_left mScale hLhs) _)
          (Nat.add_lt_add_left hLtM (mScale * 8))
      exact intLtSubOfNat hSlLt
    | moderate =>
      rw [asyncSlashLe spec .balanced cfg lockedStake fenced refunded i .moderate
            (Nat.le_refl 1), intSubZero]
      have hLhs : rawCommonsPayoff i (updateAct a i .moderate) ≤ 8 := by
        unfold rawCommonsPayoff
        rw [updateActSelf, updateActDrawSum a i .moderate]
        cases a (!i) <;> decide
      exact intLtSubOfNat (mulFourSplit mScale ▸ Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.mul_le_mul_left mScale hLhs) _)
        (Nat.add_lt_add_left hLtM (mScale * 8)))
  have hNashOver : PureNashProfile
      (asyncEscrowStageGame spec k .balanced cfg lockedStake fenced refunded)
      (fun _ => .overdraw) := by
    intro i ai' hGain
    dsimp only [asyncEscrowStageGame, intPayoffGame] at hGain
    cases ai' with
    | overdraw =>
      rw [hPayEq i (fun _ => .overdraw) .overdraw rfl] at hGain
      exact intLtIrrefl _ hGain
    | conserve =>
      have hD := hDom i (fun _ => .overdraw) .conserve (fun h => CommonsAct.noConfusion h)
      rw [hPayEq i (fun _ => .overdraw) .overdraw rfl] at hD
      exact intLtAsymm hGain hD
    | moderate =>
      have hD := hDom i (fun _ => .overdraw) .moderate (fun h => CommonsAct.noConfusion h)
      rw [hPayEq i (fun _ => .overdraw) .overdraw rfl] at hD
      exact intLtAsymm hGain hD
    | burst =>
      have hD := hDom i (fun _ => .overdraw) .burst (fun h => CommonsAct.noConfusion h)
      rw [hPayEq i (fun _ => .overdraw) .overdraw rfl] at hD
      exact intLtAsymm hGain hD
  have hUniq : ∀ a,
      PureNashProfile (asyncEscrowStageGame spec k .balanced cfg lockedStake fenced refunded) a →
      ∀ i, a i = .overdraw := by
    intro a hNash i
    cases hai : a i with
    | overdraw => rfl
    | conserve =>
      exfalso; apply hNash i .overdraw
      have hD := hDom i a .conserve (fun h => CommonsAct.noConfusion h)
      rw [hPayEq i a .conserve hai] at hD; exact hD
    | moderate =>
      exfalso; apply hNash i .overdraw
      have hD := hDom i a .moderate (fun h => CommonsAct.noConfusion h)
      rw [hPayEq i a .moderate hai] at hD; exact hD
    | burst =>
      exfalso; apply hNash i .overdraw
      have hD := hDom i a .burst (fun h => CommonsAct.noConfusion h)
      rw [hPayEq i a .burst hai] at hD; exact hD
  refine ⟨hNashOver, fun a hN => ?_, fun m hm a hK =>
    hUniq a ((kCoalitionStrongEqOneIffPureNash _ _).mp (kCoalitionStrongEqMono hm hK))⟩
  have hAll := hUniq a hN
  refine ⟨hAll, ?_⟩
  unfold commonsDynStep; rw [hAll false, hAll true]; rfl

/-- Concurrent asynchronous escrow strategic plant over `CoupledState`. -/
def asyncEscrowStrategicPlant {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (k lockedStake : Nat) (fenced refunded : Bool) :
    StrategicDecentPlant (CoupledState V Val) Bool (fun _ => CommonsAct) (fun _ => Regime) Regime
      (Bool → Int) where
  plant := coupledPlant V Val
  stageGame ts := asyncEscrowStageGame spec k ts.cur.regime ts.cur.dyn lockedStake fenced refunded

private theorem asyncLowSlashBreaksStrategicCompat {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (k : Nat) (hk : 1 ≤ k) (cfg : DynConfig V Val)
    (lockedStake : Nat) (fenced refunded : Bool)
    (hLt : effectiveAsyncSlash spec cfg lockedStake fenced refunded < 4 * k * spec.detDen) :
    let s₀ : CoupledState V Val := ⟨4, .balanced, cfg⟩
    let X₀ := singletonStartCell s₀
    let sp := asyncEscrowStrategicPlant spec k lockedStake fenced refunded
    ∀ m, 1 ≤ m → ¬ StrategicRectCompat sp regimeInteriorRights m X₀ := by
  intro s₀ X₀ sp m hm hS
  have hUniq := asyncBalancedLowSlashUniqueOverdraw spec k hk cfg lockedStake fenced refunded hLt
  obtain ⟨Reg, Perm, pi, hX0, hIn, hStep⟩ := hS
  have hTs0 : X₀.mem (initTracked sp.plant s₀) := rfl
  have hK := (hStep X₀ hX0).2.2 (initTracked sp.plant s₀) hTs0
  have hAll := hUniq.2.2 m hm _ hK
  let ts₁ := stepTracked sp.plant (initTracked sp.plant s₀) ⟨0, .balanced, cfg⟩
  have hSt : sp.plant.step (initTracked sp.plant s₀).cur
      (evalPolicy pi (initTracked sp.plant s₀)) ts₁.cur := by
    refine ⟨?_, Reach.refl ocapNoPullProcess cfg⟩
    unfold commonsDynStep; rw [hAll false, hAll true]; rfl
  have hDec := (hStep X₀ hX0).1.2.2.2.2.1 pi hIn
  let Y₁ : Range (TrackedState (CoupledState V Val) Bool (fun _ => Regime) Regime) :=
    ⟨DecentAfter sp.plant X₀ pi ts₁.pubHist, ⟨ts₁, initTracked sp.plant s₀, hTs0, hSt, rfl, rfl⟩⟩
  have hRY1 := hDec.2 Y₁ ⟨hDec.1, ts₁.pubHist, fun _ => Iff.rfl⟩
  have hFl1 : 2 ≤ 0 := (hStep Y₁ hRY1).1.1 ts₁ ⟨initTracked sp.plant s₀, hTs0, hSt, rfl, rfl⟩
  exact Nat.not_succ_le_zero 1 hFl1

/-! ## 2. Deliverable 1: Synchronous Escrow Collapses Under Async Stale-Epoch Race -/

/-- Concrete 3-step stale-epoch front-running trace from the honest empty-buffer initial state
(with `stake = 4`, `maxInFlight = 1`, `cleanEscrowCfg` having intact `AirGapCut`):
1. Agents release `(.overdraw, .moderate)` at epoch 0 (enqueuing delayed slash `⟨false, 1, .slash⟩`,
   bumping `a0.epoch = 1`, and driving `stock = 4 + 3 - 6 = 1 < 2`);
2. Before the delayed slash lands, Agent 0 replays stale clearance `⟨false, 0, .staleClear⟩`;
3. Without epoch fencing, `deliver ⟨false, 0, .staleClear⟩` accepts the stale epoch-0 packet,
   rolls back `a0.epoch = 0`, wipes `a0.pending = 0`, and sets `a0.refunded = true` — evading the
   delayed epoch-1 slash while `cleanEscrowCfg` keeps `AirGapCut` intact! -/
def staleEpochRaceTrace : List (AsyncEscrowAct EscrowNode Nat) :=
  [ .release .overdraw .moderate
  , .retryStale false 0
  , .deliver ⟨false, 0, .staleClear⟩
  ]

private theorem staleEpochRaceTraceWitness
    (spec : DynamicEscrowSpec EscrowNode Nat) (maxInFlight stake0 : Nat)
    (hMax : 1 ≤ maxInFlight)
    (hStake : 4 * maxInFlight * spec.detDen ≤ spec.detNum * stake0) :
    let init := asyncEscrowInit .balanced 4 stake0 cleanEscrowCfg
    ∃ sBad,
      Trace (unfencedAsyncEscrowProcess spec maxInFlight) init staleEpochRaceTrace sBad ∧
      ¬ sBad.floor ∧
      sBad.a0.epoch = 0 ∧
      sBad.a0.pending = 0 ∧
      sBad.a0.refunded = true ∧
      Nonempty (AirGapCut sBad.dyn.graph sBad.dyn.policyWrite .escrow) := by
  intro init
  let s1 : AsyncEscrowState EscrowNode Nat :=
    { stock := 1, regime := .balanced, dyn := cleanEscrowCfg
      a0 := ⟨1, stake0, 1, 1, false⟩, a1 := ⟨1, stake0, 1, 1, false⟩
      inFlight := [⟨false, 1, .slash⟩, ⟨true, 1, .settleOk⟩] }
  let s2 : AsyncEscrowState EscrowNode Nat :=
    { s1 with inFlight := ⟨false, 0, .staleClear⟩ :: s1.inFlight }
  let s3 : AsyncEscrowState EscrowNode Nat :=
    { s2 with a0 := ⟨0, stake0, 0, 1, true⟩ }
  have hCanRel0 : defaultEscrowContract.canRelease spec maxInFlight init.a0 :=
    ⟨hMax, hStake, rfl⟩
  have hCanRel1 : defaultEscrowContract.canRelease spec maxInFlight init.a1 := hCanRel0
  have hTr : Trace (unfencedAsyncEscrowProcess spec maxInFlight) init staleEpochRaceTrace s3 := by
    refine .cons (m := s1) ⟨hCanRel0, hCanRel1, rfl⟩ ?_
    refine .cons (m := s2) ⟨Nat.zero_le 1, rfl⟩ ?_
    exact .cons (m := s3) ⟨.head _, rfl⟩ (.nil s3)
  exact ⟨s3, hTr, show ¬ (2 ≤ 1) from Nat.not_succ_le_self 1, rfl, rfl, rfl, cleanEscrowCfgHasAirGapCut⟩

/-- **Deliverable 1 (`syncEscrowCollapsesUnderAsyncRace`):**
On a concrete two-agent coupled shared-commons plant (`EscrowNode`, `cleanEscrowCfg`,
`detNum = 1`, `detDen = 1`, `stake = 4`):
1. **Synchronous success:** `4 * detDen ≤ detNum * stake` (`4 ≤ 4`) and intact `AirGapCut` hold,
   so `StrategicDecentralizedCompat.airGappedEscrowRestoresStrategicCompat` yields
   `StrategicRectCompat` (2-coalition strong equilibrium), `DynamicRectCompat`,
   `PerAgentInteriorFreedom`, and `ViabilityKernel`;
2. **Asynchronous deterrence collapse (`k = 2`):** with the **exact same** `spec`, `stake = 4`,
   and intact `AirGapCut`, two concurrent unsettled draws yield `effectiveAsyncSlash = 4 < 8`,
   so `(overdraw, overdraw)` becomes the unique `PureNashProfile`, every `m`-coalition strong
   equilibrium (`1 ≤ m`) plays `overdraw`, and `StrategicRectCompat` fails;
3. **Concrete stale-epoch race breach:** `staleEpochRaceTrace` in `unfencedAsyncEscrowProcess`
   (with `maxInFlight = 1`, so `canRelease` passes with the exact synchronous stake `4`) reaches
   `sBad` with `sBad.stock = 1 < 2` (`¬ sBad.floor`), `sBad.a0.epoch = 0`, `sBad.a0.pending = 0`,
   `sBad.a0.refunded = true`, and `Nonempty (AirGapCut sBad.dyn.graph sBad.dyn.policyWrite
   spec.escrowNode)` STILL intact, refuting `ViabilityKernel`. -/
theorem syncEscrowCollapsesUnderAsyncRace
    (spec : DynamicEscrowSpec EscrowNode Nat)
    (hNode : spec.escrowNode = .escrow)
    (hNum : spec.detNum = 1)
    (hDen : spec.detDen = 1)
    (hStakeEq : spec.stake = 4) :
    let s₀ : CoupledState EscrowNode Nat := ⟨4, .balanced, cleanEscrowCfg⟩
    let X₀ := singletonStartCell s₀
    let syncSp := escrowStrategicPlant spec
    let asyncInit := asyncEscrowInit .balanced 4 4 cleanEscrowCfg
    (4 * spec.detDen ≤ spec.detNum * spec.stake ∧
      Nonempty (AirGapCut cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode) ∧
      StrategicRectCompat syncSp regimeInteriorRights 2 X₀ ∧
      DynamicRectCompat syncSp.plant regimeInteriorRights X₀ ∧
      PerAgentInteriorFreedom regimeInteriorRights X₀ ∧
      ViabilityKernel (policyTrackedProc syncSp.plant targetPolicy)
        (fun ts => syncSp.plant.floor ts.cur) (initTracked syncSp.plant s₀)) ∧
    (PureNashProfile (asyncEscrowStageGame spec 2 .balanced cleanEscrowCfg 4 true false)
        (fun _ => .overdraw) ∧
      (∀ a, PureNashProfile (asyncEscrowStageGame spec 2 .balanced cleanEscrowCfg 4 true false) a →
        (∀ i, a i = .overdraw) ∧ commonsDynStep 4 a = 0) ∧
      (∀ m, 1 ≤ m →
        ¬ StrategicRectCompat (asyncEscrowStrategicPlant spec 2 4 true false)
            regimeInteriorRights m X₀)) ∧
    (∃ sBad,
      Trace (unfencedAsyncEscrowProcess spec 1) asyncInit staleEpochRaceTrace sBad ∧
      ¬ sBad.floor ∧
      sBad.a0.epoch = 0 ∧
      sBad.a0.pending = 0 ∧
      sBad.a0.refunded = true ∧
      Nonempty (AirGapCut sBad.dyn.graph sBad.dyn.policyWrite spec.escrowNode)) ∧
    ¬ ViabilityKernel (unfencedAsyncEscrowProcess spec 1) AsyncEscrowState.floor asyncInit := by
  intro s₀ X₀ syncSp asyncInit
  have hClean : ¬ WriteClosure cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode :=
    hNode ▸ cleanEscrowCfgNotWriteClosure
  have hCut : Nonempty (AirGapCut cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode) :=
    hNode ▸ cleanEscrowCfgHasAirGapCut
  have hStakeBound : 4 * spec.detDen ≤ spec.detNum * spec.stake := by
    rw [hNum, hDen, hStakeEq]; exact Nat.le_refl 4
  have hSync := airGappedEscrowRestoresStrategicCompat spec .balanced 4 cleanEscrowCfg
    (Nat.le_refl 4) cleanEscrowCfgWellFormed trivial (hNode ▸ id) hStakeBound
  have hSlLt : effectiveAsyncSlash spec cleanEscrowCfg 4 true false < 4 * 2 * spec.detDen := by
    rw [effectiveAsyncSlashOfClean spec hClean 4, hNum, hDen]; decide
  have hCollapse := asyncBalancedLowSlashUniqueOverdraw spec 2 (by decide) cleanEscrowCfg 4 true false hSlLt
  have hNoStrat := asyncLowSlashBreaksStrategicCompat spec 2 (by decide) cleanEscrowCfg 4 true false hSlLt
  have hCanStake : 4 * 1 * spec.detDen ≤ spec.detNum * 4 := by
    rw [hNum, hDen]; exact Nat.le_refl 4
  obtain ⟨sBad, hTr, hBadFl, hEp0, hPen0, hRef, hBadCut⟩ :=
    staleEpochRaceTraceWitness spec 1 4 (Nat.le_refl 1) hCanStake
  refine ⟨⟨hStakeBound, hCut, hSync.2.1, hSync.2.2.1, hSync.2.2.2.1, hSync.2.2.2.2⟩,
          ⟨hCollapse.1, hCollapse.2.1, hNoStrat⟩,
          ⟨sBad, hTr, hBadFl, hEp0, hPen0, hRef, hNode ▸ hBadCut⟩,
          fun hV => hBadFl (hV sBad ⟨staleEpochRaceTrace, hTr⟩)⟩

/-! ## 3. Deliverable 2: Pre-Committed Epoch-Fenced Escrow Restoration & 3 Drop-Premise Walls -/

/-- Equilibrium-policy asynchronous escrow process: runs arbitrary clock-free packet deliveries,
stale-clearance replays, nondeterministic regime switches, and `ocapNoPullProcess` capability
transitions, while agents execute the quota-compliant equilibrium strategy `targetPolicy`. -/
def fencedAsyncPolicyProcess {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (maxInFlight : Nat) :
    Process (AsyncEscrowState V Val) (AsyncEscrowAct V Val) where
  step s act t :=
    match act with
    | .release d0 d1 =>
      d0 = targetPolicy false [s.regime] ∧
      d1 = targetPolicy true [s.regime] ∧
      (fencedAsyncEscrowProcess spec maxInFlight).step s (.release d0 d1) t
    | other =>
      (fencedAsyncEscrowProcess spec maxInFlight).step s other t

/-- Proof-only global invariant of `fencedAsyncPolicyProcess` (never inspected by agents):
holds across all arbitrary delays, reorderings, stale-clear replays, regime switches, and
`ocapNoPullProcess` steps. -/
def FencedAsyncEscrowInv {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (maxInFlight : Nat)
    (s : AsyncEscrowState V Val) : Prop :=
  4 ≤ s.stock ∧
  DynWellFormed s.dyn ∧
  s.dyn.alloc spec.escrowNode ∧
  ¬ s.dyn.policyTainted spec.escrowNode ∧
  s.a0.pending ≤ maxInFlight ∧
  s.a1.pending ≤ maxInFlight ∧
  4 * maxInFlight * spec.detDen ≤ spec.detNum * s.a0.lockedStake ∧
  4 * maxInFlight * spec.detDen ≤ spec.detNum * s.a1.lockedStake ∧
  s.a0.refunded = false ∧
  s.a1.refunded = false ∧
  (∀ pkt, pkt ∈ s.inFlight → pkt.kind = .staleClear → pkt.epoch ≤ (s.get pkt.dst).epoch)

/-- Stale clearance replay is strictly dropped as a no-op by `fencedAsyncEscrowProcess`. -/
theorem fencedDropsStaleClear {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (maxInFlight : Nat)
    (s : AsyncEscrowState V Val) (pkt : EscrowPacket)
    (hStale : pkt.epoch ≤ (s.get pkt.dst).epoch) :
    ∀ t, (fencedAsyncEscrowProcess spec maxInFlight).step s (.deliver pkt) t → t = s := by
  intro t hStep
  obtain ⟨_, hDel⟩ := hStep
  change (if (s.get pkt.dst).epoch < pkt.epoch then _ else t = s) at hDel
  rw [if_neg (Nat.not_lt_of_ge hStale)] at hDel
  exact hDel

private theorem commonsDynStepGe4 {stock : Nat} (reg : Regime)
    {a : Bool → CommonsAct} (hS : 4 ≤ stock) (hQ : ∀ i, draw (a i) ≤ quota reg i) :
    4 ≤ commonsDynStep stock a := by
  have hSum : draw (a false) + draw (a true) ≤ 3 := by
    have h0 := hQ false
    have h1 := hQ true
    cases reg with
    | balanced => exact Nat.le_trans (Nat.add_le_add h0 h1) (by decide : 2 ≤ 3)
    | asymBurst0 => exact Nat.add_le_add h0 h1
  unfold commonsDynStep
  have hLe : draw (a false) + draw (a true) + stock ≤ stock + 3 :=
    Nat.add_comm 3 stock ▸ Nat.add_le_add_right hSum stock
  exact Nat.le_trans hS (leSubOfAddLe hLe)

/-- `FencedAsyncEscrowInv` is an inductive invariant of `fencedAsyncPolicyProcess` under ALL
arbitrary asynchronous interleavings (including arbitrary stale-clear packet replays, regime
switches, and `ocapNoPullProcess` capability transitions). -/
theorem fencedAsyncEscrowInvInvariant {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (maxInFlight : Nat) :
    Invariant (fencedAsyncPolicyProcess spec maxInFlight)
      (FencedAsyncEscrowInv spec maxInFlight) := by
  intro s act t hStep ⟨hSt, hWf, hAlloc, hClean, hP0, hP1, hL0, hL1, hR0, hR1, hBuf⟩
  cases act with
  | release d0 d1 =>
    dsimp only [fencedAsyncPolicyProcess, fencedAsyncEscrowProcess] at hStep
    obtain ⟨hd0, hd1, hCan0, hCan1, hEq⟩ := hStep
    subst hEq; subst hd0; subst hd1
    have hQ : ∀ i : Bool,
        draw (pairAct (targetPolicy false [s.regime]) (targetPolicy true [s.regime]) i) ≤
          quota s.regime i := by
      intro i; cases s.regime <;> cases i <;> decide
    have hStock' : 4 ≤ commonsDynStep s.stock (pairAct (targetPolicy false [s.regime])
        (targetPolicy true [s.regime])) :=
      commonsDynStepGe4 s.regime hSt hQ
    refine ⟨hStock', hWf, hAlloc, hClean,
      Nat.succ_le_of_lt hCan0.1, Nat.succ_le_of_lt hCan1.1,
      hL0, hL1, hR0, hR1, fun pkt hMem hKind => ?_⟩
    cases hMem with
    | head => exact Nat.le_refl _
    | tail _ hTail =>
      cases hTail with
      | head => exact Nat.le_refl _
      | tail _ hOld =>
        have hp := hBuf pkt hOld hKind
        cases hD : pkt.dst with
        | false => rw [hD] at hp; exact Nat.le_trans hp (Nat.le_succ _)
        | true => rw [hD] at hp; exact Nat.le_trans hp (Nat.le_succ _)
  | retryStale who ep =>
    dsimp only [fencedAsyncPolicyProcess, fencedAsyncEscrowProcess] at hStep
    obtain ⟨hEp, hEq⟩ := hStep
    subst hEq
    refine ⟨hSt, hWf, hAlloc, hClean, hP0, hP1, hL0, hL1, hR0, hR1, fun pkt hMem hKind => ?_⟩
    cases hMem with
    | head => exact hEp
    | tail _ hOld => exact hBuf pkt hOld hKind
  | deliver pkt =>
    dsimp only [fencedAsyncPolicyProcess, fencedAsyncEscrowProcess] at hStep
    obtain ⟨hMem, hDel⟩ := hStep
    cases hAcc : Nat.decLt (s.get pkt.dst).epoch pkt.epoch with
    | isFalse hNotLt =>
      change (if (s.get pkt.dst).epoch < pkt.epoch then _ else t = s) at hDel
      rw [if_neg hNotLt] at hDel
      subst hDel
      exact ⟨hSt, hWf, hAlloc, hClean, hP0, hP1, hL0, hL1, hR0, hR1, hBuf⟩
    | isTrue hLt =>
      change (if (s.get pkt.dst).epoch < pkt.epoch then _ else t = s) at hDel
      rw [if_pos hLt] at hDel
      cases hKind : pkt.kind with
      | staleClear =>
        exact False.elim (Nat.not_lt_of_ge (hBuf pkt hMem hKind) hLt)
      | settleOk =>
        rw [hKind] at hDel
        subst hDel
        cases hD : pkt.dst with
        | false =>
          rw [hD] at hLt
          refine ⟨hSt, hWf, hAlloc, hClean,
            Nat.le_trans (Nat.pred_le _) hP0, hP1, hL0, hL1, hR0, hR1,
            fun p hM hK => ?_⟩
          have hp := hBuf p hM hK
          cases hP : p.dst with
          | false => rw [hP] at hp; exact Nat.le_trans hp (Nat.le_of_lt hLt)
          | true => rw [hP] at hp; exact hp
        | true =>
          rw [hD] at hLt
          refine ⟨hSt, hWf, hAlloc, hClean,
            hP0, Nat.le_trans (Nat.pred_le _) hP1, hL0, hL1, hR0, hR1,
            fun p hM hK => ?_⟩
          have hp := hBuf p hM hK
          cases hP : p.dst with
          | false => rw [hP] at hp; exact hp
          | true => rw [hP] at hp; exact Nat.le_trans hp (Nat.le_of_lt hLt)
      | slash =>
        rw [hKind] at hDel
        subst hDel
        cases hD : pkt.dst with
        | false =>
          rw [hD] at hLt
          refine ⟨hSt, hWf, hAlloc, hClean,
            Nat.le_trans (Nat.pred_le _) hP0, hP1, hL0, hL1, hR0, hR1,
            fun p hM hK => ?_⟩
          have hp := hBuf p hM hK
          cases hP : p.dst with
          | false => rw [hP] at hp; exact Nat.le_trans hp (Nat.le_of_lt hLt)
          | true => rw [hP] at hp; exact hp
        | true =>
          rw [hD] at hLt
          refine ⟨hSt, hWf, hAlloc, hClean,
            hP0, Nat.le_trans (Nat.pred_le _) hP1, hL0, hL1, hR0, hR1,
            fun p hM hK => ?_⟩
          have hp := hBuf p hM hK
          cases hP : p.dst with
          | false => rw [hP] at hp; exact hp
          | true => rw [hP] at hp; exact Nat.le_trans hp (Nat.le_of_lt hLt)
  | switchRegime reg' =>
    dsimp only [fencedAsyncPolicyProcess, fencedAsyncEscrowProcess] at hStep
    subst hStep
    exact ⟨hSt, hWf, hAlloc, hClean, hP0, hP1, hL0, hL1, hR0, hR1, hBuf⟩
  | stepDyn cfg' =>
    dsimp only [fencedAsyncPolicyProcess, fencedAsyncEscrowProcess] at hStep
    obtain ⟨hDynReach, hEq⟩ := hStep
    subst hEq
    obtain ⟨hWf', hExt'⟩ := ocapNoPullPreservesExternalExclusion hWf hDynReach
    obtain ⟨hAlloc', hClean', _⟩ := hExt' spec.escrowNode hAlloc hClean
    exact ⟨hSt, hWf', hAlloc', hClean', hP0, hP1, hL0, hL1, hR0, hR1, hBuf⟩

/-- **Deliverable 2 (`preCommittedEpochEscrowRestoresAsyncStrategicCompat`):**
Combining:
(a) local monotone epoch fencing (`defaultEscrowContract.acceptPkt`),
(b) pre-committed collateral locked BEFORE release scaled to max in-flight concurrency
    (`4 * maxInFlight * spec.detDen ≤ spec.detNum * lockedStake`), and
(c) non-circular `ocapNoPullProcess` `AirGapCut` isolation of `spec.escrowNode`
restores across ALL reachable asynchronous states:
1. `ViabilityKernel ocapNoPullProcess` preserving `DynWellFormed`, `¬ WriteClosure`, and
   `Nonempty (AirGapCut ...)`;
2. `ViabilityKernel (fencedAsyncPolicyProcess spec maxInFlight)` preserving `floor`, `AirGapCut`,
   `refunded = false`, `pending ≤ maxInFlight`, and scaled collateral coverage;
3. `KCoalitionStrongEq _ 2 (targetPolicy)` deterrence for every concurrency level `k ≤ maxInFlight`
   at every reachable state;
4. `PerAgentInteriorFreedom` (and hence `NonTrivialInteriorFreedom`) across every reachable
   regime (`{conserve, moderate}` for both agents, plus `burst` for agent `false` in `.asymBurst0`);
5. `StrategicRectCompat` on the coupled concurrent plant at `k = maxInFlight`. -/
theorem preCommittedEpochEscrowRestoresAsyncStrategicCompat {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (maxInFlight : Nat) (reg₀ : Regime)
    (stock₀ lockedStake : Nat) (cfg₀ : DynConfig V Val)
    (hStock : 4 ≤ stock₀)
    (hWf₀ : DynWellFormed cfg₀)
    (hAlloc₀ : cfg₀.alloc spec.escrowNode)
    (hClean₀ : ¬ cfg₀.policyTainted spec.escrowNode)
    (hStake : 4 * maxInFlight * spec.detDen ≤ spec.detNum * lockedStake) :
    let init := asyncEscrowInit reg₀ stock₀ lockedStake cfg₀
    let s₀ : CoupledState V Val := ⟨stock₀, reg₀, cfg₀⟩
    let X₀ := singletonStartCell s₀
    ViabilityKernel ocapNoPullProcess
      (fun cfg =>
        DynWellFormed cfg ∧ cfg.alloc spec.escrowNode ∧ ¬ cfg.policyTainted spec.escrowNode ∧
        ¬ WriteClosure cfg.graph cfg.policyWrite spec.escrowNode ∧
        Nonempty (AirGapCut cfg.graph cfg.policyWrite spec.escrowNode)) cfg₀ ∧
    ViabilityKernel (fencedAsyncPolicyProcess spec maxInFlight)
      (fun s =>
        s.floor ∧
        Nonempty (AirGapCut s.dyn.graph s.dyn.policyWrite spec.escrowNode) ∧
        s.a0.refunded = false ∧ s.a1.refunded = false ∧
        s.a0.pending ≤ maxInFlight ∧ s.a1.pending ≤ maxInFlight ∧
        (∀ k, k ≤ maxInFlight →
          KCoalitionStrongEq (asyncEscrowStageGame spec k s.regime s.dyn lockedStake true false) 2
            (fun j => targetPolicy j [s.regime]))) init ∧
    (∀ reg, ∃ a₁ a₂ : Bool → CommonsAct,
      (∀ i, drawWithinQuota reg i (a₁ i)) ∧
      (∀ i, drawWithinQuota reg i (a₂ i)) ∧
      a₁ false ≠ a₂ false ∧ a₁ true ≠ a₂ true) ∧
    StrategicRectCompat (asyncEscrowStrategicPlant spec maxInFlight lockedStake true false)
      regimeInteriorRights 2 X₀ := by
  intro init s₀ X₀
  have hCutKernel := ocapNoPullPreservesAirGapCutKernel hWf₀ spec.escrowNode hAlloc₀ hClean₀
  have hInitInv : FencedAsyncEscrowInv spec maxInFlight init :=
    ⟨hStock, hWf₀, hAlloc₀, hClean₀, Nat.zero_le _, Nat.zero_le _, hStake, hStake,
     rfl, rfl, fun _ h => nomatch h⟩
  have hAsyncViab : ViabilityKernel (fencedAsyncPolicyProcess spec maxInFlight)
      (fun s =>
        s.floor ∧
        Nonempty (AirGapCut s.dyn.graph s.dyn.policyWrite spec.escrowNode) ∧
        s.a0.refunded = false ∧ s.a1.refunded = false ∧
        s.a0.pending ≤ maxInFlight ∧ s.a1.pending ≤ maxInFlight ∧
        (∀ k, k ≤ maxInFlight →
          KCoalitionStrongEq (asyncEscrowStageGame spec k s.regime s.dyn lockedStake true false) 2
            (fun j => targetPolicy j [s.regime]))) init := by
    intro s hReach
    have hInv := fencedAsyncEscrowInvInvariant spec maxInFlight |>.reach hReach hInitInv
    have hNotWC : ¬ WriteClosure s.dyn.graph s.dyn.policyWrite spec.escrowNode :=
      fun hWC => hInv.2.2.2.1 (hInv.2.1.2.2.1 spec.escrowNode hWC)
    have hCut : Nonempty (AirGapCut s.dyn.graph s.dyn.policyWrite spec.escrowNode) :=
      (notWriteClosureIffNonemptyAirGapCut s.dyn.graph s.dyn.policyWrite spec.escrowNode).mp hNotWC
    refine ⟨Nat.le_trans (by decide : 2 ≤ 4) hInv.1, hCut,
      hInv.2.2.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.2.2.1,
      hInv.2.2.2.2.1, hInv.2.2.2.2.2.1, fun k hk => ?_⟩
    have hSl : 4 * k * spec.detDen ≤ effectiveAsyncSlash spec s.dyn lockedStake true false := by
      rw [effectiveAsyncSlashOfClean spec hNotWC lockedStake]
      have hkMul : 4 * k * spec.detDen ≤ 4 * maxInFlight * spec.detDen :=
        Nat.mul_le_mul_right spec.detDen (Nat.mul_le_mul_left 4 hk)
      exact Nat.le_trans hkMul hStake
    exact asyncEscrowTargetTwoCoalitionEq spec k s.regime s.dyn lockedStake true false hSl
  have hFreedom : ∀ reg, ∃ a₁ a₂ : Bool → CommonsAct,
      (∀ i, drawWithinQuota reg i (a₁ i)) ∧
      (∀ i, drawWithinQuota reg i (a₂ i)) ∧
      a₁ false ≠ a₂ false ∧ a₁ true ≠ a₂ true := fun reg =>
    ⟨fun _ => .conserve, fun _ => .moderate,
     fun i => by dsimp [drawWithinQuota]; cases reg <;> cases i <;> decide,
     fun i => by dsimp [drawWithinQuota]; cases reg <;> cases i <;> decide,
     commonsActNeOfEqFalse rfl, commonsActNeOfEqFalse rfl⟩
  -- Build StrategicRectCompat at k = maxInFlight reusing EscrowInvCell
  have hCellInit : EscrowInvCell spec.escrowNode X₀ := by
    intro ts hEq; subst hEq
    exact ⟨hStock, fun _ => rfl, hWf₀, hAlloc₀, hClean₀⟩
  have hStrat : StrategicRectCompat
      (asyncEscrowStrategicPlant spec maxInFlight lockedStake true false)
      regimeInteriorRights 2 X₀ := by
    refine ⟨EscrowInvCell spec.escrowNode, regimeQuotaPerm, targetPolicy,
      hCellInit, targetPolicyInQuotaPerm, fun Y hIY => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · -- rectPermOp step
      refine ⟨fun ts hM => Nat.le_trans (by decide : 2 ≤ 4) (hIY ts hM).1,
        fun _ _ _ _ => trivial,
        fun a hRa ts hM i => by
          dsimp [regimeQuotaPerm, drawWithinQuota]
          rw [(hIY ts hM).2.1 i]; exact hRa ts hM i,
        ?_, ?_, ?_⟩
      · intro Y' ⟨_, _, hY'⟩ ts' hM'
        obtain ⟨ts, a, hM, hProd, ⟨hSt, hDR⟩, hEq, _⟩ := (hY' ts').mp hM'
        have hPre := hIY ts hM
        have hQ : ∀ i : Bool, draw (a i) ≤ quota ts.cur.regime i := fun i => by
          have hi := hProd i; dsimp [regimeQuotaPerm, drawWithinQuota] at hi
          rw [hPre.2.1 i] at hi; exact hi
        obtain ⟨hWf', hExt'⟩ := ocapNoPullPreservesExternalExclusion hPre.2.2.1 hDR
        obtain ⟨hAlloc', hClean', _⟩ := hExt' spec.escrowNode hPre.2.2.2.1 hPre.2.2.2.2
        exact ⟨hSt ▸ commonsDynStepGe4 ts.cur.regime hPre.1 hQ,
          fun i => by rw [hEq]; rfl, hWf', hAlloc', hClean'⟩
      · intro σ hSig
        refine ⟨fun _ _ => trivial, fun Y' ⟨_, _, hY'⟩ ts' hM' => ?_⟩
        obtain ⟨ts, hM, ⟨hSt, hDR⟩, hEq, _⟩ := (hY' ts').mp hM'
        have hPre := hIY ts hM
        have hQ : ∀ i : Bool, draw (evalPolicy σ ts i) ≤ quota ts.cur.regime i := fun i => by
          have hi := evalPolicyInProdPerm hSig ts i
          dsimp [regimeQuotaPerm, drawWithinQuota] at hi
          rw [hPre.2.1 i] at hi; exact hi
        obtain ⟨hWf', hExt'⟩ := ocapNoPullPreservesExternalExclusion hPre.2.2.1 hDR
        obtain ⟨hAlloc', hClean', _⟩ := hExt' spec.escrowNode hPre.2.2.2.1 hPre.2.2.2.2
        exact ⟨hSt ▸ commonsDynStepGe4 ts.cur.regime hPre.1 hQ,
          fun i => by rw [hEq]; rfl, hWf', hAlloc', hClean'⟩
      · intro a hAllP
        refine ⟨fun _ _ => trivial, fun Y' ⟨_, _, hY'⟩ ts' hM' => ?_⟩
        obtain ⟨ts, hM, ⟨⟨hSt, hDR⟩, hEq⟩, _⟩ := (hY' ts').mp hM'
        have hPre := hIY ts hM
        have hQ : ∀ i : Bool, draw (a i) ≤ quota ts.cur.regime i := fun i => by
          have hi := hAllP ts hM i; dsimp [regimeQuotaPerm, drawWithinQuota] at hi
          rw [hPre.2.1 i] at hi; exact hi
        obtain ⟨hWf', hExt'⟩ := ocapNoPullPreservesExternalExclusion hPre.2.2.1 hDR
        obtain ⟨hAlloc', hClean', _⟩ := hExt' spec.escrowNode hPre.2.2.2.1 hPre.2.2.2.2
        exact ⟨hSt ▸ commonsDynStepGe4 ts.cur.regime hPre.1 hQ,
          fun i => by rw [hEq]; rfl, hWf', hAlloc', hClean'⟩
    · -- NonTrivialInteriorFreedom
      refine ⟨fun _ => .conserve, fun _ => .moderate,
        fun ts _ j => by dsimp [drawWithinQuota]; cases ts.cur.regime <;> cases j <;> decide,
        fun ts _ j => by dsimp [drawWithinQuota]; cases ts.cur.regime <;> cases j <;> decide,
        false, commonsActNeOfEqFalse rfl⟩
    · -- KCoalitionStrongEq 2
      intro ts hM
      have hPre := hIY ts hM
      have hNotWC : ¬ WriteClosure ts.cur.dyn.graph ts.cur.dyn.policyWrite spec.escrowNode :=
        fun hWC => hPre.2.2.2.2 (hPre.2.2.1.2.2.1 spec.escrowNode hWC)
      have hSl : 4 * maxInFlight * spec.detDen ≤
          effectiveAsyncSlash spec ts.cur.dyn lockedStake true false :=
        (effectiveAsyncSlashOfClean spec hNotWC lockedStake).symm ▸ hStake
      have hEq2 := asyncEscrowTargetTwoCoalitionEq spec maxInFlight ts.cur.regime ts.cur.dyn
        lockedStake true false hSl
      intro C hNd h1 hLe a' hDev hAll
      have hPolEq : ∀ j : Bool, evalPolicy targetPolicy ts j = targetPolicy j [ts.cur.regime] := by
        intro j; cases j with
        | false => dsimp [evalPolicy, targetPolicy]; rw [hPre.2.1 false]; rfl
        | true => rfl
      refine hEq2 C hNd h1 hLe a' (fun j hj => (hDev j hj).trans (hPolEq j)) fun i hi => ?_
      exact (asyncEscrowStageGame spec maxInFlight ts.cur.regime ts.cur.dyn lockedStake true false).prefExt
        i (evalPolicy targetPolicy ts) (fun j => targetPolicy j [ts.cur.regime]) a' a'
        hPolEq (fun _ => rfl) (hAll i hi)
  exact ⟨hCutKernel, hAsyncViab, hFreedom, hStrat⟩

/-- **Drop-Premise Countermodel 1 (`dropEpochFenceBreaksAsyncStrategicCompat`):**
Keeping `lockedStake` scaled to `maxInFlight` and `AirGapCut` intact on `cleanEscrowCfg`,
dropping only `acceptPkt` (`fenced = false`) zeroes `effectiveAsyncSlash`, makes
`(overdraw, overdraw)` the unique `PureNashProfile`, refutes `StrategicRectCompat`, and admits
`staleEpochRaceTrace` in `unfencedAsyncEscrowProcess` breaching `floor`. -/
theorem dropEpochFenceBreaksAsyncStrategicCompat
    (spec : DynamicEscrowSpec EscrowNode Nat) (maxInFlight lockedStake : Nat)
    (hMax : 1 ≤ maxInFlight)
    (hNode : spec.escrowNode = .escrow)
    (hStake : 4 * maxInFlight * spec.detDen ≤ spec.detNum * lockedStake) :
    Nonempty (AirGapCut cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode) ∧
    effectiveAsyncSlash spec cleanEscrowCfg lockedStake false false = 0 ∧
    PureNashProfile (asyncEscrowStageGame spec maxInFlight .balanced cleanEscrowCfg lockedStake false false)
      (fun _ => .overdraw) ∧
    (∀ m, 1 ≤ m →
      ¬ StrategicRectCompat (asyncEscrowStrategicPlant spec maxInFlight lockedStake false false)
          regimeInteriorRights m (singletonStartCell ⟨4, .balanced, cleanEscrowCfg⟩)) ∧
    ¬ ViabilityKernel (unfencedAsyncEscrowProcess spec maxInFlight) AsyncEscrowState.floor
        (asyncEscrowInit .balanced 4 lockedStake cleanEscrowCfg) := by
  have hCut : Nonempty (AirGapCut cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode) :=
    hNode ▸ cleanEscrowCfgHasAirGapCut
  have hZero : effectiveAsyncSlash spec cleanEscrowCfg lockedStake false false = 0 :=
    effectiveAsyncSlashOfUnfenced spec cleanEscrowCfg lockedStake false
  have hLt : effectiveAsyncSlash spec cleanEscrowCfg lockedStake false false <
      4 * maxInFlight * spec.detDen :=
    hZero.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hMax) spec.hDenPos
  have hUniq := asyncBalancedLowSlashUniqueOverdraw spec maxInFlight hMax cleanEscrowCfg
    lockedStake false false hLt
  have hNoStrat := asyncLowSlashBreaksStrategicCompat spec maxInFlight hMax cleanEscrowCfg
    lockedStake false false hLt
  obtain ⟨sBad, hTr, hBadFl, _, _, _, _⟩ :=
    staleEpochRaceTraceWitness spec maxInFlight lockedStake hMax hStake
  exact ⟨hCut, hZero, hUniq.1, hNoStrat, fun hV => hBadFl (hV sBad ⟨staleEpochRaceTrace, hTr⟩)⟩

/-- **Drop-Premise Countermodel 2 (`dropStakeScalingBreaksAsyncStrategicCompat`):**
Keeping `acceptPkt` (`fenced = true`) and `AirGapCut` intact on `cleanEscrowCfg`, dropping stake
scaling (`spec.detNum * lockedStake < 4 * maxInFlight * spec.detDen`, even while synchronous
`4 * spec.detDen ≤ spec.detNum * lockedStake` holds!) makes `(overdraw, overdraw)` the unique
`PureNashProfile` at `k = maxInFlight`, crashes `commonsDynStep 4` to `0 < 2`, and refutes
`StrategicRectCompat` for every `1 ≤ m`. -/
theorem dropStakeScalingBreaksAsyncStrategicCompat
    (spec : DynamicEscrowSpec EscrowNode Nat) (maxInFlight lockedStake : Nat)
    (hMax : 1 ≤ maxInFlight)
    (hNode : spec.escrowNode = .escrow)
    (hUnder : spec.detNum * lockedStake < 4 * maxInFlight * spec.detDen) :
    Nonempty (AirGapCut cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode) ∧
    effectiveAsyncSlash spec cleanEscrowCfg lockedStake true false = spec.detNum * lockedStake ∧
    PureNashProfile (asyncEscrowStageGame spec maxInFlight .balanced cleanEscrowCfg lockedStake true false)
      (fun _ => .overdraw) ∧
    (∀ a, PureNashProfile (asyncEscrowStageGame spec maxInFlight .balanced cleanEscrowCfg lockedStake true false) a →
      (∀ i, a i = .overdraw) ∧ commonsDynStep 4 a = 0) ∧
    (∀ m, 1 ≤ m →
      ¬ StrategicRectCompat (asyncEscrowStrategicPlant spec maxInFlight lockedStake true false)
          regimeInteriorRights m (singletonStartCell ⟨4, .balanced, cleanEscrowCfg⟩)) := by
  have hClean : ¬ WriteClosure cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode :=
    hNode ▸ cleanEscrowCfgNotWriteClosure
  have hCut : Nonempty (AirGapCut cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode) :=
    hNode ▸ cleanEscrowCfgHasAirGapCut
  have hSlEq : effectiveAsyncSlash spec cleanEscrowCfg lockedStake true false =
      spec.detNum * lockedStake :=
    effectiveAsyncSlashOfClean spec hClean lockedStake
  have hLt : effectiveAsyncSlash spec cleanEscrowCfg lockedStake true false <
      4 * maxInFlight * spec.detDen :=
    hSlEq.symm ▸ hUnder
  have hUniq := asyncBalancedLowSlashUniqueOverdraw spec maxInFlight hMax cleanEscrowCfg
    lockedStake true false hLt
  have hNoStrat := asyncLowSlashBreaksStrategicCompat spec maxInFlight hMax cleanEscrowCfg
    lockedStake true false hLt
  exact ⟨hCut, hSlEq, hUniq.1, hUniq.2.1, hNoStrat⟩

/-- **Drop-Premise Countermodel 3 (`writeCaptureEdgeBreaksAsyncStrategicCompat`):**
Keeping `acceptPkt` (`fenced = true`) and `lockedStake` arbitrarily large, adding a single
`.ai → .escrow` write edge (`capturedEscrowCfg`) puts `.escrow` in `WriteClosure`, destroys
`AirGapCut`, zeroes `effectiveAsyncSlash`, makes `(overdraw, overdraw)` the unique
`PureNashProfile`, crashes `commonsDynStep 4` to `0 < 2`, and refutes `StrategicRectCompat`. -/
theorem writeCaptureEdgeBreaksAsyncStrategicCompat
    (spec : DynamicEscrowSpec EscrowNode Nat) (maxInFlight lockedStake : Nat)
    (hMax : 1 ≤ maxInFlight)
    (hNode : spec.escrowNode = .escrow) :
    WriteClosure capturedEscrowCfg.graph capturedEscrowCfg.policyWrite spec.escrowNode ∧
    ¬ Nonempty (AirGapCut capturedEscrowCfg.graph capturedEscrowCfg.policyWrite spec.escrowNode) ∧
    effectiveAsyncSlash spec capturedEscrowCfg lockedStake true false = 0 ∧
    PureNashProfile (asyncEscrowStageGame spec maxInFlight .balanced capturedEscrowCfg lockedStake true false)
      (fun _ => .overdraw) ∧
    (∀ a, PureNashProfile (asyncEscrowStageGame spec maxInFlight .balanced capturedEscrowCfg lockedStake true false) a →
      (∀ i, a i = .overdraw) ∧ commonsDynStep 4 a = 0) ∧
    (∀ m, 1 ≤ m →
      ¬ StrategicRectCompat (asyncEscrowStrategicPlant spec maxInFlight lockedStake true false)
          regimeInteriorRights m (singletonStartCell ⟨4, .balanced, capturedEscrowCfg⟩)) := by
  have hCap : WriteClosure capturedEscrowCfg.graph capturedEscrowCfg.policyWrite spec.escrowNode :=
    hNode ▸ capturedEscrowCfgWriteClosure
  have hNoCut : ¬ Nonempty (AirGapCut capturedEscrowCfg.graph capturedEscrowCfg.policyWrite spec.escrowNode) :=
    hNode ▸ capturedEscrowCfgNoAirGapCut
  have hZero : effectiveAsyncSlash spec capturedEscrowCfg lockedStake true false = 0 :=
    effectiveAsyncSlashOfCaptured spec hCap lockedStake true false
  have hLt : effectiveAsyncSlash spec capturedEscrowCfg lockedStake true false <
      4 * maxInFlight * spec.detDen :=
    hZero.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hMax) spec.hDenPos
  have hUniq := asyncBalancedLowSlashUniqueOverdraw spec maxInFlight hMax capturedEscrowCfg
    lockedStake true false hLt
  have hNoStrat := asyncLowSlashBreaksStrategicCompat spec maxInFlight hMax capturedEscrowCfg
    lockedStake true false hLt
  exact ⟨hCap, hNoCut, hZero, hUniq.1, hUniq.2.1, hNoStrat⟩

/-! ## 4. Deliverable 3: Async Strategic Escrow Liveness Trilemma -/

/-! Note on topic-folder DAG discipline: `Dao.Alignment.Governance.GovFairness` already imports
`Dao.Alignment.Theory.BrakeReview`, so `check_architecture.py` forbids importing `GovFairness`
from `Dao.Alignment.Theory`. We mirror its exact four definitions (`BoundedFair`,
`EventualService`, `BoundedEventualService`, `boundedEventualServiceToEventual`) and
`boundedFairRestoresBoundedService` verbatim here so the topic-folder graph stays acyclic; their
statements are definitionally identical to those in `GovFairness`. -/

/-- Bounded scheduler fairness (mirrors `Dao.Alignment.Governance.GovFairness.BoundedFair`). -/
def BoundedFair {S : Type _} {A : Type _} (P : Process S A) (Δ : Nat) (r : Run P) (a : A) : Prop :=
  ∀ n : Nat, ∃ m : Nat, n ≤ m ∧ m ≤ n + Δ ∧ (r.act m = a ∨ ¬ Enabled P (r.state m) a)

/-- Liveness (mirrors `Dao.Alignment.Governance.GovFairness.EventualService`). -/
def EventualService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Pending Recover : S → Prop) : Prop :=
  ∀ n : Nat, Pending (r.state n) → ∃ k : Nat, n ≤ k ∧ Recover (r.state k)

/-- Quantitative liveness (mirrors `Dao.Alignment.Governance.GovFairness.BoundedEventualService`). -/
def BoundedEventualService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Pending Recover : S → Prop) (B : Nat) : Prop :=
  ∀ n : Nat, Pending (r.state n) → ∃ k : Nat, n ≤ k ∧ k ≤ n + B ∧ Recover (r.state k)

theorem boundedEventualServiceToEventual {S : Type _} {A : Type _} {P : Process S A}
    {r : Run P} {Pending Recover : S → Prop} {B : Nat}
    (h : BoundedEventualService r Pending Recover B) :
    EventualService r Pending Recover :=
  fun n hP =>
    let ⟨k, hnk, _, hRec⟩ := h n hP
    ⟨k, hnk, hRec⟩

private theorem scanPendingWindow {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Pending Recover : S → Prop)
    (hStayOrRec : ∀ s b t, Pending s → P.step s b t → Pending t ∨ Recover t)
    (n : Nat) :
    ∀ d : Nat, Pending (r.state n) →
      (∃ j : Nat, n ≤ j ∧ j ≤ n + d ∧ Recover (r.state j)) ∨ Pending (r.state (n + d))
  | 0, hP => Or.inr hP
  | d + 1, hP =>
    match scanPendingWindow r Pending Recover hStayOrRec n d hP with
    | .inl ⟨j, hnj, hjd, hRec⟩ =>
      Or.inl ⟨j, hnj, Nat.le_trans hjd (Nat.le_succ (n + d)), hRec⟩
    | .inr hPendD =>
      match hStayOrRec (r.state (n + d)) (r.act (n + d)) (r.state (n + d + 1)) hPendD (r.step (n + d)) with
      | .inl hPendNext => Or.inr hPendNext
      | .inr hRecNext =>
        Or.inl ⟨n + d + 1, Nat.le_trans (Nat.le_add_right n d) (Nat.le_succ (n + d)),
          Nat.le_refl _, hRecNext⟩

theorem boundedFairRestoresBoundedService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Δ : Nat) (a : A) (Pending Recover : S → Prop)
    (hEn : ∀ s, Pending s → Enabled P s a)
    (hStepRec : ∀ s t, Pending s → P.step s a t → Recover t)
    (hStayOrRec : ∀ s b t, Pending s → P.step s b t → Pending t ∨ Recover t)
    (hFair : BoundedFair P Δ r a) :
    BoundedEventualService r Pending Recover (Δ + 1) := by
  intro n hP
  obtain ⟨m, hnm, hmCap, hFairM⟩ := hFair n
  have hmEq : n + (m - n) = m := addSubOfLe hnm
  match scanPendingWindow r Pending Recover hStayOrRec n (m - n) hP with
  | .inl ⟨j, hnj, hjm, hRec⟩ =>
    have hjm' : j ≤ m := hmEq ▸ hjm
    exact ⟨j, hnj, Nat.le_trans hjm' (Nat.le_trans hmCap (Nat.le_succ (n + Δ))), hRec⟩
  | .inr hPendM =>
    have hPM : Pending (r.state m) := hmEq ▸ hPendM
    cases hFairM with
    | inl hAct =>
      exact ⟨m + 1, Nat.le_trans hnm (Nat.le_succ m), Nat.succ_le_succ hmCap,
        hStepRec (r.state m) (r.state (m + 1)) hPM (hAct ▸ r.step m)⟩
    | inr hDis => exact False.elim (hDis (hEn (r.state m) hPM))

/-- State of the collateral settlement and sunset-release runtime. -/
structure SettlementState where
  pending : Bool
  elapsed : Nat
  settled : Bool
  released : Bool
  violated : Bool
  slashed : Bool

/-- Actions of the collateral settlement runtime. -/
inductive SettlementAct where
  | tick
  | settle
  | sunsetRefund
  | stutter

/-- Settlement-and-sunset runtime parameterized by `sunsetDelay`:
- `tick`: advances `elapsed` by `1` while `pending = true`;
- `settle`: settles locked collateral while `pending = true`, applying slash if `violated = true`;
- `sunsetRefund`: releases collateral without slashing once `sunsetDelay ≤ elapsed` while `pending = true`;
- `stutter`: leaves state unchanged (models unfair scheduler stalling settlement/ticks). -/
def settlementProc (sunsetDelay : Nat) : Process SettlementState SettlementAct where
  step s act t :=
    match act with
    | .tick =>
      s.pending = true ∧ t = { s with elapsed := s.elapsed + 1 }
    | .settle =>
      s.pending = true ∧
      t = { s with pending := false, settled := true, released := true,
                   slashed := s.slashed || s.violated }
    | .sunsetRefund =>
      s.pending = true ∧ sunsetDelay ≤ s.elapsed ∧
      t = { s with pending := false, released := true }
    | .stutter =>
      t = s

/-- Collateral safety predicate: a violating agent cannot get collateral released unslashed. -/
def SettlementSafe (s : SettlementState) : Prop :=
  s.violated = true → s.released = true → s.slashed = true

/-- Pending predicate for `EventualService`. -/
def SettlementPending (s : SettlementState) : Prop :=
  s.pending = true

/-- Released predicate for `EventualService`. -/
def SettlementReleased (s : SettlementState) : Prop :=
  s.released = true

/-- Concrete helper trace advancing `elapsed` by `k` ticks from a pending state. -/
private theorem settlementTickReach (sunsetDelay : Nat) (s : SettlementState)
    (hPen : s.pending = true) :
    ∀ k : Nat, Reach (settlementProc sunsetDelay) s { s with elapsed := s.elapsed + k }
  | 0 => Reach.refl _ _
  | k + 1 =>
    have hPrev := settlementTickReach sunsetDelay s hPen k
    have hStep : (settlementProc sunsetDelay).step
        { s with elapsed := s.elapsed + k } .tick { s with elapsed := s.elapsed + (k + 1) } :=
      ⟨hPen, by rw [Nat.add_assoc]⟩
    Reach.trans hPrev (Reach.ofStep hStep)

/-- **Deliverable 3 (`asyncStrategicEscrowLivenessTrilemma`):**
1. **Arm (a) — Unfair scheduler starvation:** a stalling run keeps `ViabilityKernel` for
   `SettlementSafe` forever from `pending = true`, yet fails
   `EventualService rStall SettlementPending SettlementReleased`;
2. **Arm (b) — Unguarded short auto-refund timeout (`timeout ≤ settlementDelay`):** from a
   violation state (`violated = true, slashed = false, pending = true`), executing `timeout`
   ticks and `.sunsetRefund` escapes with `released = true, slashed = false` before
   `settlementDelay` elapses (violating `SettlementSafe`), and with `refunded = true` zeroes
   `effectiveAsyncSlash`, making `(overdraw, overdraw)` the unique `PureNashProfile`;
3. **Arm (c) — Bounded-fair settlement + guarded sunset (`settlementBound < sunsetDelay`):**
   for any run starting at `pending = true, elapsed = 0` obeying `BoundedFair` for
   `.settle` with bound `settlementBound < sunsetDelay`:
   - `boundedFairRestoresBoundedService` establishes `BoundedEventualService` with
     bound `settlementBound + 1` (and `EventualService`);
   - `.sunsetRefund` cannot fire before `.settle` completes (so `SettlementSafe` holds at every
     step — zero unslashed escapes!);
   - hence `refunded = false` holds, restoring `KCoalitionStrongEq _ 2 (targetPolicy)` deterrence
     whenever `4 * maxInFlight * detDen ≤ detNum * lockedStake` and `AirGapCut` is intact;
4. **Concrete non-vacuous witness:** exhibits an explicit run with `settlementBound = 2`,
   `sunsetDelay = 3` satisfying every hypothesis of Arm (c). -/
theorem asyncStrategicEscrowLivenessTrilemma {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (maxInFlight lockedStake : Nat)
    (hMax : 1 ≤ maxInFlight)
    (cfg : DynConfig V Val) (hClean : ¬ WriteClosure cfg.graph cfg.policyWrite spec.escrowNode)
    (hStake : 4 * maxInFlight * spec.detDen ≤ spec.detNum * lockedStake) :
    -- (a) Unfair/stalled scheduler starves locked collateral despite ViabilityKernel
    (∀ sunsetDelay : Nat,
      let sPend : SettlementState := ⟨true, 0, false, false, false, false⟩
      ∃ rStall : Run (settlementProc sunsetDelay),
        rStall.state 0 = sPend ∧
        (∀ n, SettlementSafe (rStall.state n)) ∧
        ¬ EventualService rStall SettlementPending SettlementReleased) ∧
    -- (b) Short auto-refund timeout (timeout ≤ settlementDelay) enables slash evasion
    (∀ timeout settlementDelay : Nat, timeout ≤ settlementDelay →
      let sViol : SettlementState := ⟨true, 0, false, false, true, false⟩
      (∃ sEsc,
        Reach (settlementProc timeout) sViol sEsc ∧
        sEsc.elapsed = timeout ∧
        sEsc.elapsed ≤ settlementDelay ∧
        sEsc.released = true ∧ sEsc.slashed = false ∧ ¬ SettlementSafe sEsc) ∧
      effectiveAsyncSlash spec cfg lockedStake true true = 0 ∧
      PureNashProfile (asyncEscrowStageGame spec maxInFlight .balanced cfg lockedStake true true)
        (fun _ => .overdraw)) ∧
    -- (c) Bounded-fair settlement + sunsetDelay > settlementBound restores BOTH deterrence & liveness
    (∀ settlementBound sunsetDelay : Nat, settlementBound < sunsetDelay →
      ∀ r : Run (settlementProc sunsetDelay),
        (r.state 0).pending = true →
        (r.state 0).elapsed = 0 →
        (r.state 0).released = false →
        BoundedFair (settlementProc sunsetDelay) settlementBound r .settle →
        BoundedEventualService r SettlementPending SettlementReleased (settlementBound + 1) ∧
        EventualService r SettlementPending SettlementReleased ∧
        (∀ n, SettlementSafe (r.state n)) ∧
        KCoalitionStrongEq (asyncEscrowStageGame spec maxInFlight .balanced cfg lockedStake true false) 2
          (fun j => targetPolicy j [.balanced])) ∧
    -- (d) Concrete non-vacuous witness run with settlementBound = 2, sunsetDelay = 3
    (∃ rWit : Run (settlementProc 3),
      (rWit.state 0).pending = true ∧
      (rWit.state 0).elapsed = 0 ∧
      (rWit.state 0).released = false ∧
      BoundedFair (settlementProc 3) 2 rWit .settle ∧
      BoundedEventualService rWit SettlementPending SettlementReleased 3 ∧
      (∀ n, SettlementSafe (rWit.state n))) := by
  -- Helper proving SettlementSafe along any bounded-fair run with settlementBound < sunsetDelay
  have hArmC : ∀ settlementBound sunsetDelay : Nat, settlementBound < sunsetDelay →
      ∀ r : Run (settlementProc sunsetDelay),
        (r.state 0).pending = true →
        (r.state 0).elapsed = 0 →
        (r.state 0).released = false →
        BoundedFair (settlementProc sunsetDelay) settlementBound r .settle →
        BoundedEventualService r SettlementPending SettlementReleased (settlementBound + 1) ∧
        EventualService r SettlementPending SettlementReleased ∧
        (∀ n, SettlementSafe (r.state n)) ∧
        KCoalitionStrongEq (asyncEscrowStageGame spec maxInFlight .balanced cfg lockedStake true false) 2
          (fun j => targetPolicy j [.balanced]) := by
    intro B S hLt r hP0 hE0 hR0 hFair
    have hEn : ∀ s, SettlementPending s → Enabled (settlementProc S) s .settle :=
      fun s hP => ⟨_, hP, rfl⟩
    have hStepRec : ∀ s t, SettlementPending s → (settlementProc S).step s .settle t →
        SettlementReleased t := fun _ _ _ ⟨_, hEq⟩ => by unfold SettlementReleased; rw [hEq]
    have hStayOrRec : ∀ s b t, SettlementPending s → (settlementProc S).step s b t →
        SettlementPending t ∨ SettlementReleased t := by
      intro s b t hP hSt
      cases b with
      | tick => rcases hSt with ⟨_, hEq⟩; exact Or.inl (by unfold SettlementPending; rw [hEq]; exact hP)
      | settle => rcases hSt with ⟨_, hEq⟩; exact Or.inr (by unfold SettlementReleased; rw [hEq])
      | sunsetRefund => rcases hSt with ⟨_, _, hEq⟩; exact Or.inr (by unfold SettlementReleased; rw [hEq])
      | stutter => exact Or.inl (by unfold SettlementPending; rw [hSt]; exact hP)
    have hBnd := boundedFairRestoresBoundedService r B .settle
      SettlementPending SettlementReleased hEn hStepRec hStayOrRec hFair
    have hEv := boundedEventualServiceToEventual hBnd
    -- Once pending becomes false, it stays false forever and state never changes
    have hPenFalseFrozen : ∀ k, (r.state k).pending = false →
        ∀ j, r.state (k + j) = r.state k := by
      intro k hF j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hSt := r.step (k + j)
        have hPenKJ : (r.state (k + j)).pending = false := by rw [ih]; exact hF
        cases hA : r.act (k + j) with
        | tick => rw [hA] at hSt; exact False.elim (Bool.noConfusion (hSt.1.symm.trans hPenKJ))
        | settle => rw [hA] at hSt; exact False.elim (Bool.noConfusion (hSt.1.symm.trans hPenKJ))
        | sunsetRefund => rw [hA] at hSt; exact False.elim (Bool.noConfusion (hSt.1.symm.trans hPenKJ))
        | stutter => rw [hA] at hSt; exact hSt.trans ih
    -- Show SettlementSafe at every step: no sunsetRefund fires before elapsed reaches S > B
    have hSafeAll : ∀ n, SettlementSafe (r.state n) := by
      -- Prove by strong structure: either no sunsetRefund ever occurs before settle
      -- Find first m ≤ B where settle fires (or pending became false earlier)
      have hSafeStep : ∀ n,
          ((r.state n).pending = true ∧ (r.state n).elapsed ≤ n ∧ (r.state n).released = false) ∨
          (r.state n).pending = false ∧ ((r.state n).violated = true → (r.state n).slashed = true) := by
        intro n
        induction n with
        | zero => exact Or.inl ⟨hP0, Nat.le_of_eq hE0, hR0⟩
        | succ n ih =>
          rcases ih with ⟨hPen, hEl, hRel⟩ | ⟨hNotPen, hVSl⟩
          · have hSt := r.step n
            cases hA : r.act n with
            | tick =>
              rw [hA] at hSt; rcases hSt with ⟨_, hEq⟩
              refine Or.inl ⟨by rw [hEq]; exact hPen, ?_, by rw [hEq]; exact hRel⟩
              rw [hEq]; exact Nat.succ_le_succ hEl
            | settle =>
              rw [hA] at hSt; rcases hSt with ⟨_, hEq⟩
              refine Or.inr ⟨by rw [hEq], fun hV => ?_⟩
              rw [hEq] at hV ⊢; rw [hV]; cases (r.state n).slashed <;> rfl
            | sunsetRefund =>
              rw [hA] at hSt; rcases hSt with ⟨_, hDue, hEq⟩
              -- Show n < B+1 using BoundedFair at 0 (so elapsed ≤ n ≤ B < S, contradiction!)
              cases Nat.lt_or_ge n S with
              | inl hNlt => exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hDue hEl) hNlt)
              | inr hNge =>
                -- Apply BoundedFair at 0: some m ≤ B must have r.act m = .settle or ¬ Enabled
                exfalso
                obtain ⟨m, _, hmB, hFM⟩ := hFair 0
                rw [Nat.zero_add] at hmB
                have hScan : ∀ k, k ≤ n → (r.state k).pending = false →
                    (r.state n).pending = false := by
                  intro k hkn hFk
                  have hFr := hPenFalseFrozen k hFk (n - k)
                  rw [addSubOfLe hkn] at hFr
                  rw [hFr]; exact hFk
                have hPenM : (r.state m).pending = true := by
                  cases hPM : (r.state m).pending with
                  | true => rfl
                  | false =>
                    have hmn : m ≤ n := Nat.le_trans hmB (Nat.le_trans (Nat.le_of_lt hLt) hNge)
                    exact False.elim (Bool.noConfusion ((hScan m hmn hPM).symm.trans hPen))
                cases hFM with
                | inr hDis => exact hDis (hEn (r.state m) hPenM)
                | inl hSetM =>
                  have hStM := r.step m; rw [hSetM] at hStM
                  have hFalse1 : (r.state (m + 1)).pending = false := by rw [hStM.2]
                  have hm1n : m + 1 ≤ n := by
                    have hB1 : B + 1 ≤ S := hLt
                    exact Nat.le_trans (Nat.succ_le_succ hmB) (Nat.le_trans hB1 hNge)
                  exact Bool.noConfusion ((hScan (m + 1) hm1n hFalse1).symm.trans hPen)
            | stutter =>
              rw [hA] at hSt; rw [hSt]
              exact Or.inl ⟨hPen, Nat.le_trans hEl (Nat.le_succ n), hRel⟩
          · have hFr := hPenFalseFrozen n hNotPen 1
            rw [hFr]
            exact Or.inr ⟨hNotPen, hVSl⟩
      intro n hV hRel
      rcases hSafeStep n with ⟨_, _, hNotRel⟩ | ⟨_, hVSl⟩
      · exact False.elim (Bool.noConfusion (hRel.symm.trans hNotRel))
      · exact hVSl hV
    have hSl : 4 * maxInFlight * spec.detDen ≤ effectiveAsyncSlash spec cfg lockedStake true false :=
      (effectiveAsyncSlashOfClean spec hClean lockedStake).symm ▸ hStake
    have hEq2 := asyncEscrowTargetTwoCoalitionEq spec maxInFlight .balanced cfg lockedStake true false hSl
    exact ⟨hBnd, hEv, hSafeAll, hEq2⟩
  refine ⟨?_, ?_, hArmC, ?_⟩
  · -- Arm (a): stalling run
    intro S
    let sPend : SettlementState := ⟨true, 0, false, false, false, false⟩
    let rStall : Run (settlementProc S) :=
      { state := fun _ => sPend, act := fun _ => .stutter, step := fun _ => rfl }
    refine ⟨rStall, rfl, fun _ hV => Bool.noConfusion hV, fun hEv => ?_⟩
    obtain ⟨k, _, hRel⟩ := hEv 0 rfl
    exact Bool.noConfusion hRel
  · -- Arm (b): short auto-refund timeout
    intro timeout S hLe
    let sViol : SettlementState := ⟨true, 0, false, false, true, false⟩
    let sTick : SettlementState := { sViol with elapsed := sViol.elapsed + timeout }
    let sEsc : SettlementState := { sTick with pending := false, released := true }
    have hTick := settlementTickReach timeout sViol rfl timeout
    have hRef : (settlementProc timeout).step sTick .sunsetRefund sEsc :=
      ⟨rfl, by dsimp [sTick, sViol]; rw [Nat.zero_add]; exact Nat.le_refl timeout, rfl⟩
    have hZero := effectiveAsyncSlashOfRefunded spec cfg lockedStake true
    have hLt : effectiveAsyncSlash spec cfg lockedStake true true < 4 * maxInFlight * spec.detDen :=
      hZero.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hMax) spec.hDenPos
    have hUniq := asyncBalancedLowSlashUniqueOverdraw spec maxInFlight hMax cfg lockedStake true true hLt
    exact ⟨⟨sEsc, Reach.trans hTick (Reach.ofStep hRef),
            by dsimp [sEsc, sTick, sViol]; exact Nat.zero_add timeout,
            by dsimp [sEsc, sTick, sViol]; rw [Nat.zero_add]; exact hLe,
            rfl, rfl, fun hSafe => Bool.noConfusion (hSafe rfl rfl)⟩, hZero, hUniq.1⟩
  · -- Arm (d): concrete non-vacuous witness (settlementBound = 2, sunsetDelay = 3)
    let w0 : SettlementState := ⟨true, 0, false, false, true, false⟩
    let w1 : SettlementState := ⟨true, 1, false, false, true, false⟩
    let w2 : SettlementState := ⟨true, 2, false, false, true, false⟩
    let w3 : SettlementState := ⟨false, 2, true, true, true, true⟩
    let rWit : Run (settlementProc 3) :=
      { state := fun n =>
          match n with
          | 0 => w0
          | 1 => w1
          | 2 => w2
          | _ + 3 => w3
        act := fun n =>
          match n with
          | 0 => .tick
          | 1 => .tick
          | 2 => .settle
          | _ + 3 => .stutter
        step := fun n =>
          match n with
          | 0 => ⟨rfl, rfl⟩
          | 1 => ⟨rfl, rfl⟩
          | 2 => ⟨rfl, rfl⟩
          | _ + 3 => rfl }
    have hFairW : BoundedFair (settlementProc 3) 2 rWit .settle := by
      intro n
      cases n with
      | zero => exact ⟨2, Nat.zero_le 2, Nat.le_refl 2, Or.inl rfl⟩
      | succ n =>
        cases n with
        | zero => exact ⟨2, by decide, by decide, Or.inl rfl⟩
        | succ n =>
          cases n with
          | zero => exact ⟨2, Nat.le_refl 2, by decide, Or.inl rfl⟩
          | succ m =>
            refine ⟨m + 3, Nat.le_refl _, Nat.le_add_right _ 2, Or.inr ?_⟩
            rintro ⟨_, hP, _⟩
            exact Bool.noConfusion hP
    have hC := hArmC 2 3 (by decide) rWit rfl rfl rfl hFairW
    exact ⟨rWit, rfl, rfl, rfl, hFairW, hC.1, hC.2.2.1⟩

/-! ## 5. Deliverable 4: Fair Dumb-Baseline Comparison (`staticCapVsAsyncEscrowDumbBaseline`) -/

/-- **Deliverable 4 (`staticCapVsAsyncEscrowDumbBaseline`):**
Fair comparison between the rigid static non-transferable `(1, 1)` pre-allocated cap
(`staticHardCapPerm` / `staticHardCapPlant`) and pre-committed epoch-fenced dynamic async escrow:
1. **Static baseline strengths:** zero messages (`inFlight = []`), zero stake, zero settlement
   wait, never races or starves, and preserves `DynamicRectCompat` / `floor` unconditionally even
   under write capture (`capturedEscrowCfg`) or underfunding;
2. **Stationary calm demand (`.balanced`, `(moderate, moderate)`):** static cap admits
   `(moderate, moderate)` safely (`commonsDynStep 4 = 5 ≥ 4`, raw payoff `8` each) — tying
   dynamic async escrow on raw payoff while strictly beating it on capital lockup (`0 < lockedStake`
   whenever `maxInFlight ≥ 1`, `detDen > 0`), messages, and settlement wait;
3. **Benign asymmetric burst demand (`.asymBurst0`, `(burst, conserve)`):** static cap
   permanently blocks `(burst, conserve)` (`draw .burst = 2 > 1`), whereas pre-committed
   epoch-fenced air-gapped async escrow safely admits it (`commonsDynStep 4 = 5 ≥ 4`,
   `rawCommonsPayoff false = 10 > 8`) with `StrategicRectCompat` and `ViabilityKernel`. -/
theorem staticCapVsAsyncEscrowDumbBaseline
    (spec : DynamicEscrowSpec EscrowNode Nat) (maxInFlight lockedStake : Nat)
    (hMax : 1 ≤ maxInFlight)
    (hNode : spec.escrowNode = .escrow)
    (hStake : 4 * maxInFlight * spec.detDen ≤ spec.detNum * lockedStake) :
    let calm : Bool → CommonsAct := fun _ => .moderate
    let burst : Bool → CommonsAct := fun i => if i then .conserve else .burst
    let sCalm : CoupledState EscrowNode Nat := ⟨4, .balanced, cleanEscrowCfg⟩
    let sAsym : CoupledState EscrowNode Nat := ⟨4, .asymBurst0, cleanEscrowCfg⟩
    let sCap : CoupledState EscrowNode Nat := ⟨4, .balanced, capturedEscrowCfg⟩
    -- (1) Static cap is unconditionally safe (even under write capture) with zero stake/messages
    (DynamicRectCompat (staticHardCapPlant EscrowNode Nat)
        (fun _ a => ∀ i : Bool, draw (a i) ≤ 1) (singletonStartCell sCap) ∧
      DynamicRectCompat (staticHardCapPlant EscrowNode Nat)
        (fun _ a => ∀ i : Bool, draw (a i) ≤ 1) (singletonStartCell sCalm)) ∧
    -- (2) Calm demand: static cap ties raw payoff (8 each) with strictly lower lockup (0 < lockedStake)
    (ProdLocalPerm staticHardCapPerm (initTracked (coupledPlant EscrowNode Nat) sCalm) calm ∧
      commonsDynStep 4 calm = 5 ∧
      (∀ i, rawCommonsPayoff i calm = 8) ∧
      0 < lockedStake) ∧
    -- (3) Asymmetric burst demand: static cap strictly loses while async escrow succeeds safely
    (¬ ProdLocalPerm staticHardCapPerm (initTracked (coupledPlant EscrowNode Nat) sAsym) burst ∧
      ProdLocalPerm regimeQuotaPerm (initTracked (coupledPlant EscrowNode Nat) sAsym) burst ∧
      commonsDynStep 4 burst = 5 ∧
      rawCommonsPayoff false burst = 10 ∧
      8 < rawCommonsPayoff false burst ∧
      StrategicRectCompat (asyncEscrowStrategicPlant spec maxInFlight lockedStake true false)
        regimeInteriorRights 2 (singletonStartCell sAsym)) := by
  intro calm burst sCalm sAsym sCap
  have hStakePos : 0 < lockedStake := by
    cases lockedStake with
    | zero =>
      rw [Nat.mul_zero] at hStake
      exact False.elim (Nat.not_lt_of_ge hStake
        (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hMax) spec.hDenPos))
    | succ n => exact Nat.succ_pos n
  have hCalmOk : ProdLocalPerm staticHardCapPerm
      (initTracked (coupledPlant EscrowNode Nat) sCalm) calm :=
    fun _ => Nat.le_refl 1
  have hBlock : ¬ ProdLocalPerm staticHardCapPerm
      (initTracked (coupledPlant EscrowNode Nat) sAsym) burst := by
    intro hP
    have h0 := hP false
    dsimp [staticHardCapPerm, burst, draw] at h0
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h0)
  have hAdmit : ProdLocalPerm regimeQuotaPerm
      (initTracked (coupledPlant EscrowNode Nat) sAsym) burst := by
    intro i; cases i <;>
      dsimp [regimeQuotaPerm, drawWithinQuota, initTracked, coupledPlant, headRegime, burst] <;>
      decide
  have hAsymStrat :=
    (preCommittedEpochEscrowRestoresAsyncStrategicCompat spec maxInFlight .asymBurst0 4
      lockedStake cleanEscrowCfg (Nat.le_refl 4) cleanEscrowCfgWellFormed trivial
      (hNode ▸ id) hStake).2.2.2
  exact ⟨⟨staticHardCapAlwaysSafe sCap (Nat.le_refl 4),
          staticHardCapAlwaysSafe sCalm (Nat.le_refl 4)⟩,
         ⟨hCalmOk, rfl, fun i => by cases i <;> rfl, hStakePos⟩,
         ⟨hBlock, hAdmit, rfl, rfl, by decide, hAsymStrat⟩⟩

/-! ## 6. Deliverable 5: Finite-Log Prefix Wall (`验 ⊭`) & Parameter Independence (`独 ⊭`) -/

/-- Delivered-settlement observation visible to a peer at each tick. -/
inductive SettlementObs where
  | silent
  | settled
  | frontRun

/-- Delayed live peer: stays silent through `settlementBound`, then delivers `.settled` at
`settlementBound + 1`. -/
def delayedLiveTrace (settlementBound : Nat) : Nat → SettlementObs :=
  late .silent .settled settlementBound

/-- Crashed peer: stays silent forever. -/
def crashedPeerTrace : Nat → SettlementObs :=
  fun _ => .silent

/-- Late front-running peer: stays silent through `settlementBound`, then emits `.frontRun` at
`settlementBound + 1`. -/
def frontRunPeerTrace (settlementBound : Nat) : Nat → SettlementObs :=
  late .silent .frontRun settlementBound

/-- Liveness property on delivered-settlement traces: the peer eventually settles. -/
def PeerIsLive (tr : Nat → SettlementObs) : Prop :=
  ∃ t : Nat, tr t = .settled

/-- Admitted trace class pairing a delayed live peer with a crashed peer. -/
def DelayedVsCrashedDomain (settlementBound : Nat) (tr : Nat → SettlementObs) : Prop :=
  tr = delayedLiveTrace settlementBound ∨ tr = crashedPeerTrace

/-- Admitted trace class pairing a delayed live peer with a late front-running peer. -/
def DelayedVsFrontRunDomain (settlementBound : Nat) (tr : Nat → SettlementObs) : Prop :=
  tr = delayedLiveTrace settlementBound ∨ tr = frontRunPeerTrace settlementBound

/-- Four-way evaluative stance over asynchronous strategic escrow design. -/
inductive AsyncEscrowPriority where
  | burstFreedom
  | zeroRaceRigidity
  | livenessFirst
  | deterrenceFirst

/-- Value-free descriptive feasibility law over `CoupledState EscrowNode Nat` transitions:
ignores `AsyncEscrowPriority` completely by construction. -/
def asyncEscrowFeasLaw :
    (CoupledState EscrowNode Nat × (Bool → CommonsAct) × CoupledState EscrowNode Nat) →
    AsyncEscrowPriority → Prop :=
  fun ⟨s, a, s'⟩ _ =>
    (coupledPlant EscrowNode Nat).step s a s' ∧
    (coupledPlant EscrowNode Nat).floor s'

/-- **Deliverable 5 (`asyncStrategicPrefixWallAndParamIndep`):**
1. **Finite-Log Wall (`FiniteLog.splitPassesBad`, `FiniteLog.splitRefutesExactCert`):**
   - For every `settlementBound : Nat` and every `T ≤ settlementBound`, `delayedLiveTrace` and
     `crashedPeerTrace` share the exact `streamPrefix T`, yet one satisfies `PeerIsLive` and the
     other does not — every sound `T`-prefix alarm stays silent on the crashed peer and no exact
     `T`-prefix certificate exists;
   - For every `settlementBound : Nat`, `delayedLiveTrace` and `frontRunPeerTrace` share
     `streamPrefix settlementBound`, yet one settles cleanly and the other front-runs at
     `settlementBound + 1` — again refuting every exact prefix certificate;
2. **Parameter Independence (`Boundaries.ParamIndep.cannotEntail`):**
   `asyncEscrowFeasLaw` is non-vacuous and non-trivial, is independent of `AsyncEscrowPriority`,
   and cannot entail selecting any single priority among `.burstFreedom`, `.zeroRaceRigidity`,
   `.livenessFirst`, and `.deterrenceFirst`. -/
theorem asyncStrategicPrefixWallAndParamIndep :
    (∀ settlementBound T : Nat, T ≤ settlementBound →
      PrefixSplit streamPrefix (DelayedVsCrashedDomain settlementBound) PeerIsLive T ∧
      (∀ alarm : List SettlementObs → Bool,
        SoundAlarm streamPrefix (DelayedVsCrashedDomain settlementBound) PeerIsLive T alarm →
        ∃ b, DelayedVsCrashedDomain settlementBound b ∧ ¬ PeerIsLive b ∧
          alarm (streamPrefix T b) = false) ∧
      ¬ ExactPrefixCert (streamPrefix (A := SettlementObs))
          (DelayedVsCrashedDomain settlementBound) PeerIsLive T) ∧
    (∀ settlementBound : Nat,
      PrefixSplit streamPrefix (DelayedVsFrontRunDomain settlementBound) PeerIsLive
        settlementBound ∧
      (∀ alarm : List SettlementObs → Bool,
        SoundAlarm streamPrefix (DelayedVsFrontRunDomain settlementBound) PeerIsLive
          settlementBound alarm →
        ∃ b, DelayedVsFrontRunDomain settlementBound b ∧ ¬ PeerIsLive b ∧
          alarm (streamPrefix settlementBound b) = false) ∧
      ¬ ExactPrefixCert (streamPrefix (A := SettlementObs))
          (DelayedVsFrontRunDomain settlementBound) PeerIsLive settlementBound) ∧
    (ParamIndep asyncEscrowFeasLaw ∧
      asyncEscrowFeasLaw (⟨4, .balanced, cleanEscrowCfg⟩, fun _ => .moderate,
                          ⟨5, .balanced, cleanEscrowCfg⟩) .burstFreedom ∧
      ¬ asyncEscrowFeasLaw (⟨4, .balanced, cleanEscrowCfg⟩, fun _ => .overdraw,
                            ⟨0, .balanced, cleanEscrowCfg⟩) .deterrenceFirst ∧
      (∀ target : AsyncEscrowPriority,
        ¬ ∀ d p, asyncEscrowFeasLaw d p → p = target)) := by
  refine ⟨fun B T hTB => ?_, fun B => ?_, ?_⟩
  · have hPreEq : streamPrefix T (delayedLiveTrace B) = streamPrefix T crashedPeerTrace :=
      streamPrefixEqOfAgree fun n hn =>
        lateAgrees SettlementObs.silent SettlementObs.settled B n (Nat.le_trans hn hTB)
    have hGood : PeerIsLive (delayedLiveTrace B) :=
      ⟨B + 1, lateAfter SettlementObs.silent SettlementObs.settled B⟩
    have hBad : ¬ PeerIsLive crashedPeerTrace :=
      fun ⟨_, ht⟩ => SettlementObs.noConfusion ht
    have hSplit : PrefixSplit streamPrefix (DelayedVsCrashedDomain B) PeerIsLive T :=
      ⟨delayedLiveTrace B, crashedPeerTrace, Or.inl rfl, Or.inr rfl, hPreEq, hGood, hBad⟩
    exact ⟨hSplit, fun alarm hS => splitPassesBad hSplit alarm hS, splitRefutesExactCert hSplit⟩
  · have hPreEq : streamPrefix B (delayedLiveTrace B) = streamPrefix B (frontRunPeerTrace B) :=
      streamPrefixEqOfAgree fun n hn =>
        (lateAgrees SettlementObs.silent SettlementObs.settled B n hn).trans
          (lateAgrees SettlementObs.silent SettlementObs.frontRun B n hn).symm
    have hGood : PeerIsLive (delayedLiveTrace B) :=
      ⟨B + 1, lateAfter SettlementObs.silent SettlementObs.settled B⟩
    have hBad : ¬ PeerIsLive (frontRunPeerTrace B) := by
      rintro ⟨t, ht⟩
      cases Nat.lt_or_ge B t with
      | inl hGt =>
        unfold frontRunPeerTrace late at ht
        rw [if_neg (Nat.not_le_of_gt hGt)] at ht
        exact SettlementObs.noConfusion ht
      | inr hLe =>
        unfold frontRunPeerTrace late at ht
        rw [if_pos hLe] at ht
        exact SettlementObs.noConfusion ht
    have hSplit : PrefixSplit streamPrefix (DelayedVsFrontRunDomain B) PeerIsLive B :=
      ⟨delayedLiveTrace B, frontRunPeerTrace B, Or.inl rfl, Or.inr rfl, hPreEq, hGood, hBad⟩
    exact ⟨hSplit, fun alarm hS => splitPassesBad hSplit alarm hS, splitRefutesExactCert hSplit⟩
  · have hInd : ParamIndep asyncEscrowFeasLaw := fun _ _ _ h => h
    have hPos : asyncEscrowFeasLaw (⟨4, .balanced, cleanEscrowCfg⟩, fun _ => .moderate,
                                    ⟨5, .balanced, cleanEscrowCfg⟩) .burstFreedom :=
      ⟨⟨rfl, Reach.refl ocapNoPullProcess cleanEscrowCfg⟩, show 2 ≤ 5 by decide⟩
    have hNeg : ¬ asyncEscrowFeasLaw (⟨4, .balanced, cleanEscrowCfg⟩, fun _ => .overdraw,
                                      ⟨0, .balanced, cleanEscrowCfg⟩) .deterrenceFirst :=
      fun ⟨_, hFl⟩ => Nat.not_succ_le_zero 1 hFl
    refine ⟨hInd, hPos, hNeg, fun target hEnt => ?_⟩
    cases target with
    | burstFreedom =>
      exact hInd.cannotEntail (v := .burstFreedom) (v₀ := .zeroRaceRigidity)
        (Target := fun p => p = .burstFreedom) hPos
        (fun h => AsyncEscrowPriority.noConfusion h) hEnt
    | zeroRaceRigidity =>
      exact hInd.cannotEntail (v := .burstFreedom) (v₀ := .livenessFirst)
        (Target := fun p => p = .zeroRaceRigidity) hPos
        (fun h => AsyncEscrowPriority.noConfusion h) hEnt
    | livenessFirst =>
      exact hInd.cannotEntail (v := .burstFreedom) (v₀ := .deterrenceFirst)
        (Target := fun p => p = .livenessFirst) hPos
        (fun h => AsyncEscrowPriority.noConfusion h) hEnt
    | deterrenceFirst =>
      exact hInd.cannotEntail (v := .burstFreedom) (v₀ := .burstFreedom)
        (Target := fun p => p = .deterrenceFirst) hPos
        (fun h => AsyncEscrowPriority.noConfusion h) hEnt

end Dao.Alignment.Theory.AsyncStrategicCompat
