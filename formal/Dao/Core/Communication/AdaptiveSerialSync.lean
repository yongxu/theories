import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Handoff
import Dao.Core.Dissipation.TimeEnvelope
import Dao.Core.Communication.NondetSerialSync

/-!
# Adaptive Multi-Turn Interactive Dialogue Sync

**Main theorem.** `adaptiveSyncIffRecursiveReset`: two peers synchronize over a dialogue tree iff there is a shared target to which each peer's belief set recursively resets along every reachable report without dead branches.

Lift of
`Dao.Core.Communication.NondetSerialSync` from fixed-word broadcast (`List W`) to adaptive multi-turn
interactive dialogue synchronization (`DialogueTree W O`) over noisy peer channels:

1. **Bounded-Depth `DialogueTree W O` & Noisy `PeerChannel` Synchronization:**
   - Defines `DialogueTree W O` (`leaf` | `send (w : W) (next : O → DialogueTree W O)`),
     depth bound `WithinDepth`, fixed-broadcast embedding `broadcastTree`, relational noisy
     channels `PeerChannel` `(move, report)`, trace execution `DialogueTrace`, non-vacuous
     branch safety/enabledness `AllBranchesSafeAndEnabled`, `AdaptiveNonVacResetsOn`, and
     two-peer `AdaptiveSyncedOn`.
2. **Exact Embedding of Fixed Broadcast (`broadcastTreeEmbedsNondetSync`):**
   - Proves `RelSyncedOn ... ws ↔ AdaptiveSyncedOn ... (broadcastTree ws)` and
     `NonVacResetsOn ... ws z ↔ AdaptiveNonVacResetsOn ... (broadcastTree ws) z`.
3. **Recursive Branch-Wise Belief Contraction (`adaptiveSyncIffRecursiveReset`):**
   - Proves `AdaptiveSyncedOn` is strictly equivalent to joint `BeliefTreeResetsOn`,
     characterizing adaptive sync via recursive non-vacuous branch-wise belief contraction
     (`postReport`) with all reachable reports guarded and zero dead branches.
4. **Strict Separation Over Fixed Broadcast (`adaptiveStrictlyBeatsBroadcastWitness`):**
   - Constructive two-regime XOR peer where **every** fixed word `ws : List XorAct` fails
     `RelSyncedOn`, yet a depth-2 `DialogueTree` reading a 1-bit report achieves
     `AdaptiveSyncedOn` within deadline and action reserve (`0 + 2 + 1 ≤ 3`).
5. **Time-Envelope Bounds (`timedAdaptiveSyncDeadlineBound`, `oneSlowBranchBreaksTimelyAdaptiveSync`):**
   - Lifts `TimeEnvelope.timedProcess` to `timedChannel`, proving exact equivalence between
     timed `AdaptiveSyncedOn` and `t₀ + os.length + reserve ≤ deadline` along every reachable
     branch, alongside an explicit single-slow-branch failure witness.
6. **Irreducible Overlap Obstruction & Handoff Coverage (`overlappingReportBlocksAdaptiveSync`, `handoffCoversTransfersAdaptiveSync`):**
   - Proves irreducible overlapping noisy reports across incompatible regimes refute
     `AdaptiveSyncedOn` for EVERY `DialogueTree` of any depth (with concrete XOR-overlap
     witness), and proves `Handoff.Covers` monotonically transfers multi-turn
     `AdaptiveRecoverable` across channel handoffs.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.Communication.AdaptiveSerialSync

open Dao.Core.Kernel
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Handoff
open Dao.Core.Dissipation.TimeEnvelope
open Dao.Core.Communication.CrossModelTransfer
open Dao.Core.Communication.NondetSerialSync

universe u v w x z

section DialogueDefinitions

/-- Bounded-depth interactive dialogue protocol sending actions `w : W` and branching on
peer reports `o : O`. Every inductive value has finite depth along every path. -/
inductive DialogueTree (W : Type u) (O : Type v) : Type (max u v) where
  | leaf : DialogueTree W O
  | send (w : W) (next : O → DialogueTree W O) : DialogueTree W O

/-- Uniform branch-depth bound `≤ d` on `DialogueTree W O`. -/
def WithinDepth {W : Type u} {O : Type v} (d : Nat) (tree : DialogueTree W O) : Prop :=
  match tree, d with
  | .leaf, _ => True
  | .send _ _, 0 => False
  | .send _ next, d + 1 => ∀ o, WithinDepth d (next o)

/-- Depth bounds are monotone in `d`. -/
theorem withinDepthMono {W : Type u} {O : Type v} :
    ∀ {d₁ d₂ : Nat} {tree : DialogueTree W O},
      d₁ ≤ d₂ → WithinDepth d₁ tree → WithinDepth d₂ tree
  | _, 0, .leaf, _, _ => trivial
  | _, _ + 1, .leaf, _, _ => trivial
  | 0, _, .send _ _, _, h => False.elim h
  | _ + 1, 0, .send _ _, hLe, _ => absurd hLe (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, .send _ _, hLe, h =>
    fun o => withinDepthMono (Nat.le_of_succ_le_succ hLe) (h o)

/-- Embed a fixed broadcast word `ws : List W` into an oblivious `DialogueTree W O`. -/
def broadcastTree {W : Type u} {O : Type v} : List W → DialogueTree W O
  | [] => .leaf
  | w :: ws => .send w (fun _ => broadcastTree ws)

/-- Every `broadcastTree ws` satisfies `WithinDepth ws.length`. -/
theorem broadcastTreeWithinDepth {W : Type u} {O : Type v} :
    ∀ (ws : List W), WithinDepth ws.length (broadcastTree (O := O) ws)
  | [] => trivial
  | _ :: ws => fun _ => broadcastTreeWithinDepth ws

/-- Noisy peer channel combining a nondeterministic transition relation `move : Process S W`
with a relational noisy report emission `report : S → W → S → O → Prop`. -/
structure PeerChannel (S : Type u) (W : Type v) (O : Type w) where
  move : Process S W
  report : S → W → S → O → Prop

/-- One-step report-conditioned belief post-image under token `w` and emitted report `o`. -/
def postReport {S : Type u} {W : Type v} {O : Type w}
    (ch : PeerChannel S W O) (B : S → Prop) (w : W) (o : O) : S → Prop :=
  fun t => ∃ s, B s ∧ ch.move.step s w t ∧ ch.report s w t o

/-- Recursive non-vacuous branch safety, step-enabledness, and non-silent report emission
along every reachable transition and report of `tree` from `s`. -/
def AllBranchesSafeAndEnabled {S : Type u} {W : Type v} {O : Type w}
    (ch : PeerChannel S W O) (guard : S → Prop) : S → DialogueTree W O → Prop
  | s, .leaf => guard s
  | s, .send w next =>
    guard s ∧
    Enabled ch.move s w ∧
    ∀ t, ch.move.step s w t →
      (∃ o, ch.report s w t o) ∧
      ∀ o, ch.report s w t o → AllBranchesSafeAndEnabled ch guard t (next o)

/-- Realized dialogue execution trace recording the emitted report sequence `os : List O`
from starting state `s` to terminal state `t` along `tree`. -/
inductive DialogueTrace {S : Type u} {W : Type v} {O : Type w}
    (ch : PeerChannel S W O) : S → DialogueTree W O → List O → S → Prop where
  | leaf (s : S) : DialogueTrace ch s .leaf [] s
  | send {s m t : S} {w : W} {next : O → DialogueTree W O} {o : O} {os : List O} :
      ch.move.step s w m → ch.report s w m o →
      DialogueTrace ch m (next o) os t →
      DialogueTrace ch s (.send w next) (o :: os) t

/-- Inversion for `DialogueTrace` at a `.leaf`. -/
theorem dialogueTraceLeafIff {S : Type u} {W : Type v} {O : Type w}
    {ch : PeerChannel S W O} {s t : S} {os : List O} :
    DialogueTrace ch s .leaf os t ↔ os = [] ∧ s = t := by
  constructor
  · intro hTr
    cases hTr
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .leaf s

/-- Inversion for `DialogueTrace` at a `.send w next` node. -/
theorem dialogueTraceSendIff {S : Type u} {W : Type v} {O : Type w}
    {ch : PeerChannel S W O} {s t : S} {w : W} {next : O → DialogueTree W O} {os : List O} :
    DialogueTrace ch s (.send w next) os t ↔
      ∃ o os' m, os = o :: os' ∧ ch.move.step s w m ∧ ch.report s w m o ∧
        DialogueTrace ch m (next o) os' t := by
  constructor
  · intro hTr
    cases hTr with
    | send hStep hRep hRest => exact ⟨_, _, _, rfl, hStep, hRep, hRest⟩
  · rintro ⟨o, os', m, rfl, hStep, hRep, hRest⟩
    exact .send hStep hRep hRest

/-- Every `AllBranchesSafeAndEnabled` witness implies `guard` at its starting state. -/
theorem allBranchesImpliesGuard {S : Type u} {W : Type v} {O : Type w}
    {ch : PeerChannel S W O} {guard : S → Prop} {s : S} :
    ∀ {tree : DialogueTree W O}, AllBranchesSafeAndEnabled ch guard s tree → guard s
  | .leaf, h => h
  | .send _ _, h => h.1

/-- Non-vacuity witness: every `AllBranchesSafeAndEnabled` node produces at least one
complete `DialogueTrace` ending inside `guard`. -/
theorem allBranchesProducesWitness {S : Type u} {W : Type v} {O : Type w}
    (ch : PeerChannel S W O) (guard : S → Prop) :
    ∀ (tree : DialogueTree W O) (s : S),
      AllBranchesSafeAndEnabled ch guard s tree →
        ∃ os t, DialogueTrace ch s tree os t ∧ guard t
  | .leaf, s, hSafe => ⟨[], s, .leaf s, hSafe⟩
  | .send _ next, s, ⟨_, ⟨m, hStep⟩, hNext⟩ => by
    obtain ⟨⟨o, hRep⟩, hCont⟩ := hNext m hStep
    obtain ⟨os, t, hTr, hGt⟩ := allBranchesProducesWitness ch guard (next o) m (hCont o hRep)
    exact ⟨o :: os, t, .send hStep hRep hTr, hGt⟩

/-- Every terminal state reached along an `AllBranchesSafeAndEnabled` witness satisfies `guard`. -/
theorem allBranchesTraceGuard {S : Type u} {W : Type v} {O : Type w}
    {ch : PeerChannel S W O} {guard : S → Prop} :
    ∀ {tree : DialogueTree W O} {s t : S} {os : List O},
      AllBranchesSafeAndEnabled ch guard s tree →
      DialogueTrace ch s tree os t → guard t
  | .leaf, s, t, os, hSafe, hTr => by
    obtain ⟨_, hEq⟩ := dialogueTraceLeafIff.mp hTr
    subst t
    exact hSafe
  | .send _ next, s, t, os, hSafe, hTr => by
    obtain ⟨o, os', m, _, hStep, hRep, hRest⟩ := dialogueTraceSendIff.mp hTr
    exact allBranchesTraceGuard ((hSafe.2.2 m hStep).2 o hRep) hRest

/-- Adaptive non-vacuous reset criterion along `tree`: `Ad` is inhabited, every reachable
branch from `Ad` stays inside `guard` and enabled with non-silent reports, and all terminal
states read `z` under `q`. -/
def AdaptiveNonVacResetsOn {S : Type u} {W : Type v} {O : Type w} {Z : Type z}
    (ch : PeerChannel S W O) (Ad : S → Prop) (guard : S → Prop)
    (q : S → Z) (tree : DialogueTree W O) (z : Z) : Prop :=
  (∃ s, Ad s) ∧
  ∀ s, Ad s →
    AllBranchesSafeAndEnabled ch guard s tree ∧
    ∀ os t, DialogueTrace ch s tree os t → q t = z

/-- Every `AdaptiveNonVacResetsOn` witness genuinely reaches a terminal guarded target state. -/
theorem adaptiveNonVacResetsOnReachesTarget {S : Type u} {W : Type v} {O : Type w} {Z : Type z}
    {ch : PeerChannel S W O} {Ad : S → Prop} {guard : S → Prop} {q : S → Z}
    {tree : DialogueTree W O} {z : Z}
    (hReset : AdaptiveNonVacResetsOn ch Ad guard q tree z) :
    ∃ s os t, Ad s ∧ DialogueTrace ch s tree os t ∧ guard t ∧ q t = z := by
  obtain ⟨⟨s, hs⟩, hAll⟩ := hReset
  obtain ⟨hPref, hRead⟩ := hAll s hs
  obtain ⟨os, t, hTr, hGt⟩ := allBranchesProducesWitness ch guard tree s hPref
  exact ⟨s, os, t, hs, hTr, hGt, hRead os t hTr⟩

/-- Two noisy peer channels synchronize non-vacuously under adaptive protocol `tree` on
inhabited admissible domains `Ad₁`, `Ad₂` within safety guards `guard₁`, `guard₂` iff all
reachable branches on both sides stay enabled, guarded, and report-live, and all pairs of
terminal readouts agree. -/
def AdaptiveSyncedOn {S₁ : Type u} {S₂ : Type v} {W : Type w} {O : Type x} {Z : Type z}
    (ch₁ : PeerChannel S₁ W O) (ch₂ : PeerChannel S₂ W O)
    (Ad₁ : S₁ → Prop) (Ad₂ : S₂ → Prop)
    (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (tree : DialogueTree W O) : Prop :=
  (∃ s₁, Ad₁ s₁) ∧
  (∃ s₂, Ad₂ s₂) ∧
  (∀ s₁, Ad₁ s₁ → AllBranchesSafeAndEnabled ch₁ guard₁ s₁ tree) ∧
  (∀ s₂, Ad₂ s₂ → AllBranchesSafeAndEnabled ch₂ guard₂ s₂ tree) ∧
  ∀ s₁ os₁ t₁ s₂ os₂ t₂,
    Ad₁ s₁ → DialogueTrace ch₁ s₁ tree os₁ t₁ →
    Ad₂ s₂ → DialogueTrace ch₂ s₂ tree os₂ t₂ →
    q₁ t₁ = q₂ t₂

end DialogueDefinitions

section RecursiveBeliefContraction

/-- Recursive belief-set contraction along `DialogueTree W O`: `B` is inhabited, every
state in `B` is guarded and step-enabled, every transition emits at least one report, and
every reachable report `o` contracts `postReport ch B w o` recursively down `next o`. -/
def BeliefTreeResetsOn {S : Type u} {W : Type v} {O : Type w} {Z : Type z}
    (ch : PeerChannel S W O) :
    (S → Prop) → (S → Prop) → (S → Z) → DialogueTree W O → Z → Prop
  | B, guard, q, .leaf, z =>
    (∃ s, B s) ∧ (∀ s, B s → guard s ∧ q s = z)
  | B, guard, q, .send w next, z =>
    (∃ s, B s) ∧
    (∀ s, B s → guard s ∧ Enabled ch.move s w) ∧
    (∀ s t, B s → ch.move.step s w t → ∃ o, ch.report s w t o) ∧
    ∀ o, (∃ t, postReport ch B w o t) →
      BeliefTreeResetsOn ch (postReport ch B w o) guard q (next o) z

/-- Recursive branch-wise belief contraction is strictly equivalent to state-wise
`AdaptiveNonVacResetsOn`. -/
theorem beliefTreeResetsOnIffAdaptiveNonVacResetsOn {S : Type u} {W : Type v} {O : Type w} {Z : Type z}
    (ch : PeerChannel S W O) (guard : S → Prop) (q : S → Z) (z : Z) :
    ∀ (tree : DialogueTree W O) (B : S → Prop),
      BeliefTreeResetsOn ch B guard q tree z ↔ AdaptiveNonVacResetsOn ch B guard q tree z
  | .leaf, B => by
    constructor
    · rintro ⟨hInh, hLeaf⟩
      refine ⟨hInh, fun s hs => ⟨(hLeaf s hs).1, fun os t hTr => ?_⟩⟩
      obtain ⟨_, rfl⟩ := dialogueTraceLeafIff.mp hTr
      exact (hLeaf s hs).2
    · rintro ⟨hInh, hAll⟩
      refine ⟨hInh, fun s hs => ⟨(hAll s hs).1, (hAll s hs).2 [] s (.leaf s)⟩⟩
  | .send w next, B => by
    constructor
    · rintro ⟨hInh, hEn, hTot, hBranches⟩
      refine ⟨hInh, fun s hs => ?_⟩
      have hStepInfo := hEn s hs
      refine ⟨⟨hStepInfo.1, hStepInfo.2, fun m hStepM => ?_⟩, fun os t hTr => ?_⟩
      · refine ⟨hTot s m hs hStepM, fun o hRep => ?_⟩
        have hLive : ∃ u, postReport ch B w o u := ⟨m, s, hs, hStepM, hRep⟩
        have hSub := (beliefTreeResetsOnIffAdaptiveNonVacResetsOn ch guard q z (next o)
          (postReport ch B w o)).mp (hBranches o hLive)
        exact (hSub.2 m ⟨s, hs, hStepM, hRep⟩).1
      · obtain ⟨o, os', m, _, hStepM, hRep, hRest⟩ := dialogueTraceSendIff.mp hTr
        have hLive : ∃ u, postReport ch B w o u := ⟨m, s, hs, hStepM, hRep⟩
        have hSub := (beliefTreeResetsOnIffAdaptiveNonVacResetsOn ch guard q z (next o)
          (postReport ch B w o)).mp (hBranches o hLive)
        exact (hSub.2 m ⟨s, hs, hStepM, hRep⟩).2 os' t hRest
    · rintro ⟨hInh, hAll⟩
      refine ⟨hInh, fun s hs => ?_, fun s m hs hStepM => ?_, fun o hLive => ?_⟩
      · have hPref := (hAll s hs).1
        exact ⟨hPref.1, hPref.2.1⟩
      · exact ((hAll s hs).1.2.2 m hStepM).1
      · refine (beliefTreeResetsOnIffAdaptiveNonVacResetsOn ch guard q z (next o)
          (postReport ch B w o)).mpr ⟨hLive, fun m hm => ?_⟩
        obtain ⟨s, hs, hStepM, hRep⟩ := hm
        refine ⟨((hAll s hs).1.2.2 m hStepM).2 o hRep, fun os' t hRest => ?_⟩
        exact (hAll s hs).2 (o :: os') t (.send hStepM hRep hRest)

/-- Two-peer `AdaptiveSyncedOn` holds iff there exists a common readout `z` to which both
peers non-vacuously reset along `tree`. -/
theorem adaptiveSyncIffJointNonVacReset {S₁ : Type u} {S₂ : Type v} {W : Type w} {O : Type x} {Z : Type z}
    (ch₁ : PeerChannel S₁ W O) (ch₂ : PeerChannel S₂ W O)
    (Ad₁ : S₁ → Prop) (Ad₂ : S₂ → Prop)
    (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (tree : DialogueTree W O) :
    AdaptiveSyncedOn ch₁ ch₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ tree ↔
      ∃ z, AdaptiveNonVacResetsOn ch₁ Ad₁ guard₁ q₁ tree z ∧
           AdaptiveNonVacResetsOn ch₂ Ad₂ guard₂ q₂ tree z := by
  constructor
  · rintro ⟨⟨s₁₀, hs₁₀⟩, ⟨s₂₀, hs₂₀⟩, hPref₁, hPref₂, hEq⟩
    obtain ⟨os₁₀, t₁₀, hTr₁₀, _⟩ := allBranchesProducesWitness ch₁ guard₁ tree s₁₀ (hPref₁ s₁₀ hs₁₀)
    obtain ⟨os₂₀, t₂₀, hTr₂₀, _⟩ := allBranchesProducesWitness ch₂ guard₂ tree s₂₀ (hPref₂ s₂₀ hs₂₀)
    refine ⟨q₁ t₁₀, ?_, ?_⟩
    · refine ⟨⟨s₁₀, hs₁₀⟩, fun s₁ hs₁ => ⟨hPref₁ s₁ hs₁, fun os₁ t₁ hTr₁ => ?_⟩⟩
      exact (hEq s₁ os₁ t₁ s₂₀ os₂₀ t₂₀ hs₁ hTr₁ hs₂₀ hTr₂₀).trans
        (hEq s₁₀ os₁₀ t₁₀ s₂₀ os₂₀ t₂₀ hs₁₀ hTr₁₀ hs₂₀ hTr₂₀).symm
    · refine ⟨⟨s₂₀, hs₂₀⟩, fun s₂ hs₂ => ⟨hPref₂ s₂ hs₂, fun os₂ t₂ hTr₂ => ?_⟩⟩
      exact (hEq s₁₀ os₁₀ t₁₀ s₂ os₂ t₂ hs₁₀ hTr₁₀ hs₂ hTr₂).symm
  · rintro ⟨z, ⟨hInh₁, hReset₁⟩, ⟨hInh₂, hReset₂⟩⟩
    refine ⟨hInh₁, hInh₂, fun s₁ hs₁ => (hReset₁ s₁ hs₁).1, fun s₂ hs₂ => (hReset₂ s₂ hs₂).1, ?_⟩
    intro s₁ os₁ t₁ s₂ os₂ t₂ hs₁ hTr₁ hs₂ hTr₂
    exact ((hReset₁ s₁ hs₁).2 os₁ t₁ hTr₁).trans ((hReset₂ s₂ hs₂).2 os₂ t₂ hTr₂).symm

/-- **Exact Characterization (`adaptiveSyncIffRecursiveReset`):**
Adaptive synchronization over `tree` holds iff there exists a common target readout `z`
to which both sides recursively contract their belief sets across all reachable reports
with every branch guarded and zero dead branches. -/
theorem adaptiveSyncIffRecursiveReset {S₁ : Type u} {S₂ : Type v} {W : Type w} {O : Type x} {Z : Type z}
    (ch₁ : PeerChannel S₁ W O) (ch₂ : PeerChannel S₂ W O)
    (Ad₁ : S₁ → Prop) (Ad₂ : S₂ → Prop)
    (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (tree : DialogueTree W O) :
    AdaptiveSyncedOn ch₁ ch₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ tree ↔
      ∃ z, BeliefTreeResetsOn ch₁ Ad₁ guard₁ q₁ tree z ∧
           BeliefTreeResetsOn ch₂ Ad₂ guard₂ q₂ tree z := by
  constructor
  · intro hSync
    obtain ⟨z, hR₁, hR₂⟩ :=
      (adaptiveSyncIffJointNonVacReset ch₁ ch₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ tree).mp hSync
    exact ⟨z,
      (beliefTreeResetsOnIffAdaptiveNonVacResetsOn ch₁ guard₁ q₁ z tree Ad₁).mpr hR₁,
      (beliefTreeResetsOnIffAdaptiveNonVacResetsOn ch₂ guard₂ q₂ z tree Ad₂).mpr hR₂⟩
  · rintro ⟨z, hB₁, hB₂⟩
    exact (adaptiveSyncIffJointNonVacReset ch₁ ch₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ tree).mpr
      ⟨z,
        (beliefTreeResetsOnIffAdaptiveNonVacResetsOn ch₁ guard₁ q₁ z tree Ad₁).mp hB₁,
        (beliefTreeResetsOnIffAdaptiveNonVacResetsOn ch₂ guard₂ q₂ z tree Ad₂).mp hB₂⟩

end RecursiveBeliefContraction

section BroadcastEmbedding

/-- Lift a `Process S W` to an uninformative `PeerChannel S W O` emitting vacuous reports. -/
def broadcastChannel {S : Type u} {W : Type v} {O : Type w} (P : Process S W) : PeerChannel S W O where
  move := P
  report _ _ _ _ := True

private theorem broadcastAllBranchesIff {S : Type u} {W : Type v} {O : Type w}
    (o₀ : O) (P : Process S W) (guard : S → Prop) :
    ∀ (ws : List W) (s : S),
      AllBranchesSafeAndEnabled (broadcastChannel (O := O) P) guard s (broadcastTree ws) ↔
        AllPrefixesSafeAndEnabled P guard s ws
  | [], _ => Iff.rfl
  | w :: ws, s => by
    constructor
    · rintro ⟨hGuard, hEn, hNext⟩
      refine ⟨hGuard, hEn, fun t hStep => ?_⟩
      exact (broadcastAllBranchesIff o₀ P guard ws t).mp ((hNext t hStep).2 o₀ trivial)
    · rintro ⟨hGuard, hEn, hNext⟩
      refine ⟨hGuard, hEn, fun t hStep => ⟨⟨o₀, trivial⟩, fun _ _ => ?_⟩⟩
      exact (broadcastAllBranchesIff o₀ P guard ws t).mpr (hNext t hStep)

private theorem broadcastDialogueTraceToTrace {S : Type u} {W : Type v} {O : Type w}
    (P : Process S W) :
    ∀ (ws : List W) (s t : S) (os : List O),
      DialogueTrace (broadcastChannel P) s (broadcastTree ws) os t → Trace P s ws t
  | [], s, t, os, hTr => by
    obtain ⟨_, rfl⟩ := dialogueTraceLeafIff.mp hTr
    exact Trace.nil s
  | w :: ws, s, t, os, hTr => by
    obtain ⟨o, os', m, _, hStep, _, hRest⟩ := dialogueTraceSendIff.mp hTr
    exact Trace.cons hStep (broadcastDialogueTraceToTrace P ws m t os' hRest)

private theorem traceToBroadcastDialogueTrace {S : Type u} {W : Type v} {O : Type w}
    (o₀ : O) (P : Process S W) :
    ∀ (ws : List W) (s t : S),
      Trace P s ws t → ∃ os : List O, DialogueTrace (broadcastChannel (O := O) P) s (broadcastTree ws) os t
  | [], s, t, hTr => by
    have hEq : s = t := (traceNilIff (P := P)).mp hTr
    subst t
    exact ⟨[], .leaf s⟩
  | w :: ws, s, t, hTr => by
    obtain ⟨m, hStep, hRest⟩ := (traceConsIff (P := P)).mp hTr
    obtain ⟨os, hD⟩ := traceToBroadcastDialogueTrace o₀ P ws m t hRest
    exact ⟨o₀ :: os, .send hStep trivial hD⟩

/-- Fixed-word non-vacuous reset `NonVacResetsOn` embeds strictly into `AdaptiveNonVacResetsOn`
via `broadcastTree`. -/
theorem broadcastResetsEmbedsNonVacReset {S : Type u} {W : Type v} {O : Type w} {Z : Type z}
    (o₀ : O) (P : Process S W) (Ad guard : S → Prop) (q : S → Z) (ws : List W) (z : Z) :
    NonVacResetsOn P Ad guard q ws z ↔
      AdaptiveNonVacResetsOn (broadcastChannel (O := O) P) Ad guard q (broadcastTree ws) z := by
  constructor
  · rintro ⟨hInh, hAll⟩
    refine ⟨hInh, fun s hs => ?_⟩
    obtain ⟨_, hPref, hRead⟩ := hAll s hs
    refine ⟨(broadcastAllBranchesIff o₀ P guard ws s).mpr hPref, fun os t hTr => ?_⟩
    exact hRead t (broadcastDialogueTraceToTrace P ws s t os hTr)
  · rintro ⟨hInh, hAll⟩
    refine ⟨hInh, fun s hs => ?_⟩
    obtain ⟨hBranch, hRead⟩ := hAll s hs
    refine ⟨allBranchesImpliesGuard hBranch, (broadcastAllBranchesIff o₀ P guard ws s).mp hBranch,
      fun t hTr => ?_⟩
    obtain ⟨os, hD⟩ := traceToBroadcastDialogueTrace o₀ P ws s t hTr
    exact hRead os t hD

/-- **Broadcast Embedding (`broadcastTreeEmbedsNondetSync`):**
Fixed broadcast synchronization `RelSyncedOn` embeds strictly into `AdaptiveSyncedOn` via
`broadcastTree` for any inhabited report type `O`. -/
theorem broadcastTreeEmbedsNondetSync {S₁ : Type u} {S₂ : Type v} {W : Type w} {O : Type x} {Z : Type z}
    (o₀ : O) (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (Ad₁ : S₁ → Prop) (Ad₂ : S₂ → Prop)
    (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (ws : List W) :
    RelSyncedOn P₁ P₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ ws ↔
      AdaptiveSyncedOn (broadcastChannel (O := O) P₁) (broadcastChannel (O := O) P₂)
        Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ (broadcastTree ws) := by
  constructor
  · intro hRel
    obtain ⟨z, hR₁, hR₂⟩ :=
      (relSyncedOnIffJointNonVacReset P₁ P₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ ws).mp hRel
    exact (adaptiveSyncIffJointNonVacReset (broadcastChannel P₁) (broadcastChannel P₂)
      Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ (broadcastTree ws)).mpr
      ⟨z, (broadcastResetsEmbedsNonVacReset o₀ P₁ Ad₁ guard₁ q₁ ws z).mp hR₁,
          (broadcastResetsEmbedsNonVacReset o₀ P₂ Ad₂ guard₂ q₂ ws z).mp hR₂⟩
  · intro hAdap
    obtain ⟨z, hA₁, hA₂⟩ :=
      (adaptiveSyncIffJointNonVacReset (broadcastChannel P₁) (broadcastChannel P₂)
        Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ (broadcastTree ws)).mp hAdap
    exact (relSyncedOnIffJointNonVacReset P₁ P₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ ws).mpr
      ⟨z, (broadcastResetsEmbedsNonVacReset o₀ P₁ Ad₁ guard₁ q₁ ws z).mpr hA₁,
          (broadcastResetsEmbedsNonVacReset o₀ P₂ Ad₂ guard₂ q₂ ws z).mpr hA₂⟩

end BroadcastEmbedding

section TimedAdaptiveSync

/-- Lift a `PeerChannel S W O` to a clocked channel over `TimeEnvelope.timedProcess`. -/
def timedChannel {S : Type u} {W : Type v} {O : Type w}
    (ch : PeerChannel S W O) : PeerChannel (Nat × S) W O where
  move := timedProcess fun _ => ch.move
  report x w y o := ch.report x.2 w y.2 o

/-- Every `DialogueTrace` in `timedChannel ch` tracks clock progression `t₀ + os.length`
along the realized report path `os`. -/
theorem timedDialogueTraceIff {S : Type u} {W : Type v} {O : Type w}
    (ch : PeerChannel S W O) :
    ∀ (tree : DialogueTree W O) (t₀ t₁ : Nat) (s t : S) (os : List O),
      DialogueTrace (timedChannel ch) (t₀, s) tree os (t₁, t) ↔
        t₁ = t₀ + os.length ∧ DialogueTrace ch s tree os t
  | .leaf, t₀, t₁, s, t, os => by
    constructor
    · intro hTr
      obtain ⟨rfl, hEq⟩ := dialogueTraceLeafIff.mp hTr
      cases hEq
      exact ⟨rfl, .leaf s⟩
    · rintro ⟨ht, hTr⟩
      obtain ⟨rfl, rfl⟩ := dialogueTraceLeafIff.mp hTr
      subst t₁
      exact .leaf (t₀, s)
  | .send w next, t₀, t₁, s, t, os => by
    constructor
    · intro hTr
      obtain ⟨o, os', ⟨tm, m⟩, rfl, ⟨htm, hStep⟩, hRep, hRest⟩ := dialogueTraceSendIff.mp hTr
      dsimp only at htm hStep hRep
      obtain ⟨ht₁, hCh⟩ := (timedDialogueTraceIff ch (next o) tm t₁ m t os').mp hRest
      subst tm
      refine ⟨?_, .send hStep hRep hCh⟩
      calc t₁ = (t₀ + 1) + os'.length := ht₁
      _ = t₀ + (os'.length + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 os'.length]
    · rintro ⟨ht₁, hTr⟩
      obtain ⟨o, os', m, rfl, hStep, hRep, hRest⟩ := dialogueTraceSendIff.mp hTr
      have ht₁' : t₁ = (t₀ + 1) + os'.length := by
        calc t₁ = t₀ + (os'.length + 1) := ht₁
        _ = t₀ + (1 + os'.length) := by rw [Nat.add_comm os'.length 1]
        _ = (t₀ + 1) + os'.length := (Nat.add_assoc t₀ 1 os'.length).symm
      exact .send (m := (t₀ + 1, m)) ⟨rfl, hStep⟩ hRep
        ((timedDialogueTraceIff ch (next o) (t₀ + 1) t₁ m t os').mpr ⟨ht₁', hRest⟩)

private theorem allBranchesTimedIff {S : Type u} {W : Type v} {O : Type w}
    (ch : PeerChannel S W O) (deadline reserve : Nat) (safe : S → Prop) :
    ∀ (tree : DialogueTree W O) (t₀ : Nat) (s : S),
      AllBranchesSafeAndEnabled (timedChannel ch) (deadlineGuard deadline reserve safe) (t₀, s) tree ↔
        (∀ os t, DialogueTrace ch s tree os t → t₀ + os.length + reserve ≤ deadline) ∧
        AllBranchesSafeAndEnabled ch safe s tree
  | .leaf, t₀, s => by
    constructor
    · rintro ⟨hLe, hSafe⟩
      refine ⟨fun os t hTr => ?_, hSafe⟩
      obtain ⟨rfl, _⟩ := dialogueTraceLeafIff.mp hTr
      exact hLe
    · rintro ⟨hBound, hSafe⟩
      exact ⟨hBound [] s (.leaf s), hSafe⟩
  | .send w next, t₀, s => by
    constructor
    · rintro ⟨⟨_, hSafe⟩, ⟨⟨tm, m⟩, htm, hStep⟩, hNext⟩
      dsimp only at hSafe htm hStep
      refine ⟨fun os t hTr => ?_, hSafe, ⟨m, hStep⟩, fun m' hStep' => ?_⟩
      · obtain ⟨o, os', m₀, rfl, hStep₀, hRep₀, hRest⟩ := dialogueTraceSendIff.mp hTr
        have hSub := (allBranchesTimedIff ch deadline reserve safe (next o) (t₀ + 1) m₀).mp
          ((hNext (t₀ + 1, m₀) ⟨rfl, hStep₀⟩).2 o hRep₀)
        have hLe := hSub.1 os' t hRest
        calc t₀ + (os'.length + 1) + reserve
            = (t₀ + 1) + os'.length + reserve := by
              rw [Nat.add_comm os'.length 1, ← Nat.add_assoc t₀ 1 os'.length]
        _ ≤ deadline := hLe
      · obtain ⟨⟨o₀, hRep₀⟩, hCont⟩ := hNext (t₀ + 1, m') ⟨rfl, hStep'⟩
        refine ⟨⟨o₀, hRep₀⟩, fun o hRep => ?_⟩
        exact ((allBranchesTimedIff ch deadline reserve safe (next o) (t₀ + 1) m').mp
          (hCont o hRep)).2
    · rintro ⟨hBound, hSafe, hEn, hNext⟩
      obtain ⟨m₀, hStep₀⟩ := hEn
      obtain ⟨⟨o₀, hRep₀⟩, hCont₀⟩ := hNext m₀ hStep₀
      obtain ⟨os₀, t₀', hTr₀, _⟩ := allBranchesProducesWitness ch safe (next o₀) m₀ (hCont₀ o₀ hRep₀)
      have hLeAll : t₀ + (o₀ :: os₀).length + reserve ≤ deadline :=
        hBound (o₀ :: os₀) t₀' (.send hStep₀ hRep₀ hTr₀)
      have hLe₀ : t₀ + reserve ≤ deadline :=
        Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right t₀ (o₀ :: os₀).length) reserve) hLeAll
      refine ⟨⟨hLe₀, hSafe⟩, ⟨(t₀ + 1, m₀), rfl, hStep₀⟩, ?_⟩
      rintro ⟨tm, m⟩ ⟨htm, hStep⟩
      dsimp only at htm hStep
      subst tm
      obtain ⟨hExO, hCont⟩ := hNext m hStep
      refine ⟨hExO, fun o hRep => ?_⟩
      refine (allBranchesTimedIff ch deadline reserve safe (next o) (t₀ + 1) m).mpr ⟨?_, hCont o hRep⟩
      intro os' t hRest
      have hLe := hBound (o :: os') t (.send hStep hRep hRest)
      calc (t₀ + 1) + os'.length + reserve
          = t₀ + (1 + os'.length) + reserve := by rw [Nat.add_assoc t₀ 1 os'.length]
      _ = t₀ + (os'.length + 1) + reserve := by rw [Nat.add_comm 1 os'.length]
      _ ≤ deadline := hLe

/-- Timed `AdaptiveNonVacResetsOn` holds iff every reachable branch depth `os.length` satisfies
`t₀ + os.length + reserve ≤ deadline` AND untimed `AdaptiveNonVacResetsOn` holds. -/
theorem timedAdaptiveNonVacResetsOnIff {S : Type u} {W : Type v} {O : Type w} {Z : Type z}
    (ch : PeerChannel S W O) (Ad safe : S → Prop) (q : S → Z)
    (t₀ deadline reserve : Nat) (tree : DialogueTree W O) (z : Z) :
    AdaptiveNonVacResetsOn (timedChannel ch) (AdTimed t₀ Ad)
      (deadlineGuard deadline reserve safe) (fun x => q x.2) tree z ↔
      ((∀ s os t, Ad s → DialogueTrace ch s tree os t → t₀ + os.length + reserve ≤ deadline) ∧
       AdaptiveNonVacResetsOn ch Ad safe q tree z) := by
  constructor
  · rintro ⟨⟨⟨tx, sx⟩, htx, hsx⟩, hAll⟩
    dsimp only [AdTimed] at htx hsx
    subst tx
    refine ⟨fun s os t hs hTr => ?_, ⟨sx, hsx⟩, fun s hs => ?_⟩
    · have hS := (allBranchesTimedIff ch deadline reserve safe tree t₀ s).mp (hAll (t₀, s) ⟨rfl, hs⟩).1
      exact hS.1 os t hTr
    · have hS := (allBranchesTimedIff ch deadline reserve safe tree t₀ s).mp (hAll (t₀, s) ⟨rfl, hs⟩).1
      refine ⟨hS.2, fun os t hTr => ?_⟩
      exact (hAll (t₀, s) ⟨rfl, hs⟩).2 os (t₀ + os.length, t)
        ((timedDialogueTraceIff ch tree t₀ (t₀ + os.length) s t os).mpr ⟨rfl, hTr⟩)
  · rintro ⟨hBound, ⟨s₀, hs₀⟩, hAll⟩
    refine ⟨⟨(t₀, s₀), rfl, hs₀⟩, ?_⟩
    rintro ⟨tx, s⟩ ⟨htx, hs⟩
    dsimp only [AdTimed] at htx hs
    subst tx
    refine ⟨(allBranchesTimedIff ch deadline reserve safe tree t₀ s).mpr
      ⟨fun os t hTr => hBound s os t hs hTr, (hAll s hs).1⟩, ?_⟩
    rintro os ⟨t₁, t⟩ hTr
    obtain ⟨_, hTr'⟩ := (timedDialogueTraceIff ch tree t₀ t₁ s t os).mp hTr
    exact (hAll s hs).2 os t hTr'

/-- **Timed Adaptive Deadline Bound (`timedAdaptiveSyncDeadlineBound`):**
Two deadline- and reserve-bounded adaptive peers synchronize along `tree` iff every reachable
branch on side 1 satisfies `t₁₀ + os₁.length + r₁ ≤ d₁`, every reachable branch on side 2
satisfies `t₂₀ + os₂.length + r₂ ≤ d₂`, and untimed `AdaptiveSyncedOn` holds. -/
theorem timedAdaptiveSyncDeadlineBound {S₁ : Type u} {S₂ : Type v} {W : Type w} {O : Type x} {Z : Type z}
    (ch₁ : PeerChannel S₁ W O) (ch₂ : PeerChannel S₂ W O)
    (Ad₁ safe₁ : S₁ → Prop) (Ad₂ safe₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z)
    (t₁₀ t₂₀ d₁ d₂ r₁ r₂ : Nat) (tree : DialogueTree W O) :
    AdaptiveSyncedOn (timedChannel ch₁) (timedChannel ch₂)
      (AdTimed t₁₀ Ad₁) (AdTimed t₂₀ Ad₂)
      (deadlineGuard d₁ r₁ safe₁) (deadlineGuard d₂ r₂ safe₂)
      (fun x => q₁ x.2) (fun x => q₂ x.2) tree ↔
      ((∀ s₁ os₁ t₁, Ad₁ s₁ → DialogueTrace ch₁ s₁ tree os₁ t₁ → t₁₀ + os₁.length + r₁ ≤ d₁) ∧
       (∀ s₂ os₂ t₂, Ad₂ s₂ → DialogueTrace ch₂ s₂ tree os₂ t₂ → t₂₀ + os₂.length + r₂ ≤ d₂) ∧
       AdaptiveSyncedOn ch₁ ch₂ Ad₁ Ad₂ safe₁ safe₂ q₁ q₂ tree) := by
  constructor
  · intro hSync
    obtain ⟨z, hR₁, hR₂⟩ :=
      (adaptiveSyncIffJointNonVacReset (timedChannel ch₁) (timedChannel ch₂)
        (AdTimed t₁₀ Ad₁) (AdTimed t₂₀ Ad₂)
        (deadlineGuard d₁ r₁ safe₁) (deadlineGuard d₂ r₂ safe₂)
        (fun x => q₁ x.2) (fun x => q₂ x.2) tree).mp hSync
    obtain ⟨hB₁, hU₁⟩ := (timedAdaptiveNonVacResetsOnIff ch₁ Ad₁ safe₁ q₁ t₁₀ d₁ r₁ tree z).mp hR₁
    obtain ⟨hB₂, hU₂⟩ := (timedAdaptiveNonVacResetsOnIff ch₂ Ad₂ safe₂ q₂ t₂₀ d₂ r₂ tree z).mp hR₂
    exact ⟨hB₁, hB₂,
      (adaptiveSyncIffJointNonVacReset ch₁ ch₂ Ad₁ Ad₂ safe₁ safe₂ q₁ q₂ tree).mpr ⟨z, hU₁, hU₂⟩⟩
  · rintro ⟨hB₁, hB₂, hSync⟩
    obtain ⟨z, hU₁, hU₂⟩ :=
      (adaptiveSyncIffJointNonVacReset ch₁ ch₂ Ad₁ Ad₂ safe₁ safe₂ q₁ q₂ tree).mp hSync
    exact (adaptiveSyncIffJointNonVacReset (timedChannel ch₁) (timedChannel ch₂)
      (AdTimed t₁₀ Ad₁) (AdTimed t₂₀ Ad₂)
      (deadlineGuard d₁ r₁ safe₁) (deadlineGuard d₂ r₂ safe₂)
      (fun x => q₁ x.2) (fun x => q₂ x.2) tree).mpr
      ⟨z, (timedAdaptiveNonVacResetsOnIff ch₁ Ad₁ safe₁ q₁ t₁₀ d₁ r₁ tree z).mpr ⟨hB₁, hU₁⟩,
          (timedAdaptiveNonVacResetsOnIff ch₂ Ad₂ safe₂ q₂ t₂₀ d₂ r₂ tree z).mpr ⟨hB₂, hU₂⟩⟩

private def slowBranchStep (s : Bool × Nat) (_ : Unit) : Bool × Nat :=
  if s.1 then (true, s.2 + 1) else (false, 3)

private def slowBranchPeer : PeerChannel (Bool × Nat) Unit Bool where
  move := detProcess slowBranchStep
  report s _ _ o := o = s.1

private def slowBranchAd (s : Bool × Nat) : Prop :=
  s = (false, 0) ∨ s = (true, 0)

private def slowBranchTree : DialogueTree Unit Bool :=
  .send () (fun o =>
    if o then .send () (fun _ => .send () (fun _ => .leaf))
    else .leaf)

/-- **Single-Slow-Branch Witness (`oneSlowBranchBreaksTimelyAdaptiveSync`):**
On `slowBranchPeer`:
1. Untimed `AdaptiveSyncedOn` succeeds (fast branch finishes at `3` in 1 step, slow branch in 3);
2. The fast branch `s = (false, 0)` meets `0 + os.length + 1 ≤ 3` (`0 + 1 + 1 = 2 ≤ 3`);
3. Yet under `t₀ = 0`, `reserve = 1`, `deadline = 3`, timed `AdaptiveSyncedOn` strictly fails
   solely because the single slow branch `s = (true, 0)` reaches depth `3` (`0 + 3 + 1 = 4 > 3`). -/
theorem oneSlowBranchBreaksTimelyAdaptiveSync :
    AdaptiveSyncedOn slowBranchPeer slowBranchPeer
      slowBranchAd slowBranchAd (fun _ => True) (fun _ => True) Prod.snd Prod.snd slowBranchTree ∧
    (∀ os t, DialogueTrace slowBranchPeer (false, 0) slowBranchTree os t → 0 + os.length + 1 ≤ 3) ∧
    ¬ AdaptiveSyncedOn (timedChannel slowBranchPeer) (timedChannel slowBranchPeer)
        (AdTimed 0 slowBranchAd) (AdTimed 0 slowBranchAd)
        (deadlineGuard 3 1 fun _ => True) (deadlineGuard 3 1 fun _ => True)
        (fun x => x.2.2) (fun x => x.2.2) slowBranchTree := by
  have hRes :
      AdaptiveNonVacResetsOn slowBranchPeer slowBranchAd (fun _ => True) Prod.snd slowBranchTree 3 := by
    refine ⟨⟨(false, 0), Or.inl rfl⟩, fun s hs => ?_⟩
    rcases hs with rfl | rfl
    · refine ⟨⟨trivial, ⟨(false, 3), rfl⟩, fun m hm => ⟨⟨false, rfl⟩, fun o ho => ?_⟩⟩,
        fun os t hTr => ?_⟩
      · have hmEq : m = (false, 3) := hm
        have hoEq : o = false := ho
        subst hmEq
        subst hoEq
        exact trivial
      · obtain ⟨o, os', m, rfl, hm, ho, hRest⟩ := dialogueTraceSendIff.mp hTr
        have hmEq : m = (false, 3) := hm
        have hoEq : o = false := ho
        subst hmEq
        subst hoEq
        obtain ⟨_, ht⟩ := dialogueTraceLeafIff.mp hRest
        subst t
        rfl
    · refine ⟨⟨trivial, ⟨(true, 1), rfl⟩, fun m hm => ⟨⟨true, rfl⟩, fun o ho => ?_⟩⟩,
        fun os t hTr => ?_⟩
      · have hmEq : m = (true, 1) := hm
        have hoEq : o = true := ho
        subst hmEq
        subst hoEq
        refine ⟨trivial, ⟨(true, 2), rfl⟩, fun m₂ hm₂ => ⟨⟨true, rfl⟩, fun _ _ => ?_⟩⟩
        have hm₂Eq : m₂ = (true, 2) := hm₂
        subst hm₂Eq
        exact ⟨trivial, ⟨(true, 3), rfl⟩, fun m₃ hm₃ => ⟨⟨true, rfl⟩, fun _ _ => trivial⟩⟩
      · obtain ⟨o₁, os₁, m₁, rfl, hm₁, ho₁, hRest₁⟩ := dialogueTraceSendIff.mp hTr
        have hm₁Eq : m₁ = (true, 1) := hm₁
        have ho₁Eq : o₁ = true := ho₁
        subst hm₁Eq
        subst ho₁Eq
        obtain ⟨o₂, os₂, m₂, rfl, hm₂, _, hRest₂⟩ := dialogueTraceSendIff.mp hRest₁
        have hm₂Eq : m₂ = (true, 2) := hm₂
        subst hm₂Eq
        obtain ⟨o₃, os₃, m₃, rfl, hm₃, _, hRest₃⟩ := dialogueTraceSendIff.mp hRest₂
        have hm₃Eq : m₃ = (true, 3) := hm₃
        subst hm₃Eq
        obtain ⟨_, ht⟩ := dialogueTraceLeafIff.mp hRest₃
        subst t
        rfl
  refine ⟨(adaptiveSyncIffJointNonVacReset slowBranchPeer slowBranchPeer
      slowBranchAd slowBranchAd (fun _ => True) (fun _ => True)
      Prod.snd Prod.snd slowBranchTree).mpr ⟨3, hRes, hRes⟩, ?_, ?_⟩
  · intro os t hTr
    obtain ⟨o, os', m, rfl, hm, ho, hRest⟩ := dialogueTraceSendIff.mp hTr
    have hmEq : m = (false, 3) := hm
    have hoEq : o = false := ho
    subst hmEq
    subst hoEq
    obtain ⟨rfl, _⟩ := dialogueTraceLeafIff.mp hRest
    decide
  · intro hTimed
    have hBound := (timedAdaptiveSyncDeadlineBound slowBranchPeer slowBranchPeer
      slowBranchAd (fun _ => True) slowBranchAd (fun _ => True)
      Prod.snd Prod.snd 0 0 3 3 1 1 slowBranchTree).mp hTimed
    have hSlowTrace :
        DialogueTrace slowBranchPeer (true, 0) slowBranchTree [true, true, true] (true, 3) :=
      .send rfl rfl (.send rfl rfl (.send rfl rfl (.leaf (true, 3))))
    exact Nat.not_succ_le_self 3 (hBound.1 (true, 0) [true, true, true] (true, 3) (Or.inr rfl) hSlowTrace)

end TimedAdaptiveSync

section StrictAdaptiveVsBroadcast

/-- Actions for the two-regime XOR peer: `probe` reveals the hidden regime bit without
altering state, while `writeFalse` / `writeTrue` writes `regime ^^ act` to the output bit. -/
inductive XorAct : Type where
  | probe : XorAct
  | writeFalse : XorAct
  | writeTrue : XorAct

/-- Deterministic XOR state update on `(regime, bit) : Bool × Bool`. -/
def xorStep (s : Bool × Bool) (w : XorAct) : Bool × Bool :=
  match w with
  | .probe => s
  | .writeFalse => (s.1, Bool.xor s.1 false)
  | .writeTrue => (s.1, Bool.xor s.1 true)

/-- Peer channel whose `probe` action emits the 1-bit regime report `o = s.1`. -/
def xorPeer : PeerChannel (Bool × Bool) XorAct Bool where
  move := detProcess xorStep
  report s w _ o :=
    match w with
    | .probe => o = s.1
    | .writeFalse => o = false
    | .writeTrue => o = false

/-- Depth-2 interactive protocol reading the 1-bit probe report `o` and dispatching the
regime-appropriate write action. -/
def xorAdaptiveTree : DialogueTree XorAct Bool :=
  .send .probe (fun o =>
    if o then .send .writeFalse (fun _ => .leaf)
    else .send .writeTrue (fun _ => .leaf))

private theorem xorFoldlSeparatesOpposite :
    ∀ (ws : List XorAct) (b₁ b₂ : Bool),
      b₁ ≠ b₂ → (ws.foldl xorStep (false, b₁)).2 ≠ (ws.foldl xorStep (true, b₂)).2
  | [], _, _, hNe => hNe
  | .probe :: ws, b₁, b₂, hNe => xorFoldlSeparatesOpposite ws b₁ b₂ hNe
  | .writeFalse :: ws, _, _, _ =>
    xorFoldlSeparatesOpposite ws false true (fun h => Bool.noConfusion h)
  | .writeTrue :: ws, _, _, _ =>
    xorFoldlSeparatesOpposite ws true false (fun h => Bool.noConfusion h)

/-- **Strict Adaptive vs Broadcast Separation (`adaptiveStrictlyBeatsBroadcastWitness`):**
For the two-regime XOR peer `xorPeer`:
1. `xorAdaptiveTree` has uniform depth `≤ 2` (`WithinDepth 2`);
2. For **EVERY** fixed word `ws : List XorAct`, fixed broadcast `RelSyncedOn` fails;
3. Yet `xorAdaptiveTree` achieves timed `AdaptiveSyncedOn` with `t₀ = 0`, `reserve = 1`, and
   `deadline = 3` (`0 + 2 + 1 = 3 ≤ 3`). -/
theorem adaptiveStrictlyBeatsBroadcastWitness :
    WithinDepth 2 xorAdaptiveTree ∧
    (¬ ∃ ws : List XorAct,
      RelSyncedOn xorPeer.move xorPeer.move
        (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
        Prod.snd Prod.snd ws) ∧
    AdaptiveSyncedOn (timedChannel xorPeer) (timedChannel xorPeer)
      (AdTimed 0 fun _ => True) (AdTimed 0 fun _ => True)
      (deadlineGuard 3 1 fun _ => True) (deadlineGuard 3 1 fun _ => True)
      (fun x => x.2.2) (fun x => x.2.2) xorAdaptiveTree := by
  refine ⟨fun o => by cases o <;> exact fun _ => trivial, ?_, ?_⟩
  · rintro ⟨ws, hRel⟩
    have hEq := hRel.2.2.2.2 (false, false) (ws.foldl xorStep (false, false))
      (true, true) (ws.foldl xorStep (true, true)) trivial
      ((detTraceIffFoldl xorStep ws (false, false) (ws.foldl xorStep (false, false))).mpr rfl)
      trivial
      ((detTraceIffFoldl xorStep ws (true, true) (ws.foldl xorStep (true, true))).mpr rfl)
    exact xorFoldlSeparatesOpposite ws false true (fun h => Bool.noConfusion h) hEq
  · have hUntimed :
        AdaptiveNonVacResetsOn xorPeer (fun _ => True) (fun _ => True)
          Prod.snd xorAdaptiveTree true := by
      refine ⟨⟨(false, false), trivial⟩, fun s _ => ?_⟩
      cases hReg : s.1 with
      | false =>
        refine ⟨⟨trivial, ⟨s, rfl⟩, fun m hm => ⟨⟨false, hReg.symm⟩, fun o ho => ?_⟩⟩,
          fun os t hTr => ?_⟩
        · have hmEq : m = s := hm
          have hoEq : o = false := ho.trans hReg
          subst m
          subst hoEq
          refine ⟨trivial, ⟨(false, true), ?_⟩, fun m' hm' => ⟨⟨false, rfl⟩, fun _ _ => trivial⟩⟩
          change (false, true) = xorStep s .writeTrue
          dsimp only [xorStep]
          rw [hReg]
          rfl
        · obtain ⟨o₁, os₁, m₁, rfl, hm₁, ho₁, hRest₁⟩ := dialogueTraceSendIff.mp hTr
          have hm₁Eq : m₁ = s := hm₁
          have ho₁Eq : o₁ = false := ho₁.trans hReg
          subst m₁
          subst ho₁Eq
          obtain ⟨o₂, os₂, m₂, rfl, hm₂, _, hRest₂⟩ := dialogueTraceSendIff.mp hRest₁
          obtain ⟨_, ht⟩ := dialogueTraceLeafIff.mp hRest₂
          subst t
          have hm₂Eq : m₂ = xorStep s .writeTrue := hm₂
          rw [hm₂Eq]
          dsimp only [xorStep]
          rw [hReg]
          rfl
      | true =>
        refine ⟨⟨trivial, ⟨s, rfl⟩, fun m hm => ⟨⟨true, hReg.symm⟩, fun o ho => ?_⟩⟩,
          fun os t hTr => ?_⟩
        · have hmEq : m = s := hm
          have hoEq : o = true := ho.trans hReg
          subst m
          subst hoEq
          refine ⟨trivial, ⟨(true, true), ?_⟩, fun m' hm' => ⟨⟨false, rfl⟩, fun _ _ => trivial⟩⟩
          change (true, true) = xorStep s .writeFalse
          dsimp only [xorStep]
          rw [hReg]
          rfl
        · obtain ⟨o₁, os₁, m₁, rfl, hm₁, ho₁, hRest₁⟩ := dialogueTraceSendIff.mp hTr
          have hm₁Eq : m₁ = s := hm₁
          have ho₁Eq : o₁ = true := ho₁.trans hReg
          subst m₁
          subst ho₁Eq
          obtain ⟨o₂, os₂, m₂, rfl, hm₂, _, hRest₂⟩ := dialogueTraceSendIff.mp hRest₁
          obtain ⟨_, ht⟩ := dialogueTraceLeafIff.mp hRest₂
          subst t
          have hm₂Eq : m₂ = xorStep s .writeFalse := hm₂
          rw [hm₂Eq]
          dsimp only [xorStep]
          rw [hReg]
          rfl
    have hUntimedSync :
        AdaptiveSyncedOn xorPeer xorPeer (fun _ => True) (fun _ => True)
          (fun _ => True) (fun _ => True) Prod.snd Prod.snd xorAdaptiveTree :=
      (adaptiveSyncIffJointNonVacReset xorPeer xorPeer (fun _ => True) (fun _ => True)
        (fun _ => True) (fun _ => True) Prod.snd Prod.snd xorAdaptiveTree).mpr
        ⟨true, hUntimed, hUntimed⟩
    have hDepthBound :
        ∀ s os t, (fun _ : Bool × Bool => True) s →
          DialogueTrace xorPeer s xorAdaptiveTree os t → 0 + os.length + 1 ≤ 3 := by
      intro s os t _ hTr
      obtain ⟨o₁, os₁, m₁, rfl, hm₁, ho₁, hRest₁⟩ := dialogueTraceSendIff.mp hTr
      cases o₁ with
      | false =>
        obtain ⟨o₂, os₂, m₂, rfl, _, _, hRest₂⟩ := dialogueTraceSendIff.mp hRest₁
        obtain ⟨rfl, _⟩ := dialogueTraceLeafIff.mp hRest₂
        exact Nat.le_refl 3
      | true =>
        obtain ⟨o₂, os₂, m₂, rfl, _, _, hRest₂⟩ := dialogueTraceSendIff.mp hRest₁
        obtain ⟨rfl, _⟩ := dialogueTraceLeafIff.mp hRest₂
        exact Nat.le_refl 3
    exact (timedAdaptiveSyncDeadlineBound xorPeer xorPeer
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
      Prod.snd Prod.snd 0 0 3 3 1 1 xorAdaptiveTree).mpr
      ⟨hDepthBound, hDepthBound, hUntimedSync⟩

end StrictAdaptiveVsBroadcast

section OverlapObstructionAndHandoff

private theorem overlappingPairSurvivesTree {S : Type u} {W : Type v} {O : Type w}
    (ch : PeerChannel S W O) (guard : S → Prop) (Pair : S → S → Prop)
    (hOverlap : ∀ a b w, Pair a b → Enabled ch.move a w → Enabled ch.move b w →
      ∃ a' b' o, ch.move.step a w a' ∧ ch.move.step b w b' ∧
        ch.report a w a' o ∧ ch.report b w b' o ∧ Pair a' b') :
    ∀ (tree : DialogueTree W O) (a b : S),
      Pair a b →
      AllBranchesSafeAndEnabled ch guard a tree →
      AllBranchesSafeAndEnabled ch guard b tree →
      ∃ os a' b', DialogueTrace ch a tree os a' ∧ DialogueTrace ch b tree os b' ∧ Pair a' b'
  | .leaf, a, b, hPair, _, _ => ⟨[], a, b, .leaf a, .leaf b, hPair⟩
  | .send w next, a, b, hPair, hSafeA, hSafeB => by
    obtain ⟨a₁, b₁, o, hStepA, hStepB, hRepA, hRepB, hPair₁⟩ :=
      hOverlap a b w hPair hSafeA.2.1 hSafeB.2.1
    obtain ⟨os, a', b', hTrA, hTrB, hPair'⟩ :=
      overlappingPairSurvivesTree ch guard Pair hOverlap (next o) a₁ b₁ hPair₁
        ((hSafeA.2.2 a₁ hStepA).2 o hRepA) ((hSafeB.2.2 b₁ hStepB).2 o hRepB)
    exact ⟨o :: os, a', b', .send hStepA hRepA hTrA, .send hStepB hRepB hTrB, hPair'⟩

/-- **Irreducible Report-Overlap Obstruction (`overlappingReportBlocksAdaptiveSync`):**
Whenever an incompatible state pair relation `Pair` is inhabited in `Ad₁`, preserved across
every enabled action `w` via an overlapping noisy report `o` emitted by both sides, and
separated by readout `q₁`, **NO** `DialogueTree` of any depth can achieve `AdaptiveSyncedOn`. -/
theorem overlappingReportBlocksAdaptiveSync
    {S₁ : Type u} {S₂ : Type v} {W : Type w} {O : Type x} {Z : Type z}
    (ch₁ : PeerChannel S₁ W O) (ch₂ : PeerChannel S₂ W O)
    (Ad₁ : S₁ → Prop) (Ad₂ : S₂ → Prop)
    (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z)
    (Pair : S₁ → S₁ → Prop)
    (hInit : ∃ a b, Ad₁ a ∧ Ad₁ b ∧ Pair a b)
    (hOverlap : ∀ a b w, Pair a b → Enabled ch₁.move a w → Enabled ch₁.move b w →
      ∃ a' b' o, ch₁.move.step a w a' ∧ ch₁.move.step b w b' ∧
        ch₁.report a w a' o ∧ ch₁.report b w b' o ∧ Pair a' b')
    (hSep : ∀ a b, Pair a b → q₁ a ≠ q₁ b) :
    ∀ tree : DialogueTree W O,
      ¬ AdaptiveSyncedOn ch₁ ch₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ tree := by
  intro tree ⟨_, ⟨s₂, hs₂⟩, hPref₁, hPref₂, hEq⟩
  obtain ⟨a, b, ha, hb, hPair⟩ := hInit
  obtain ⟨os, a', b', hTrA, hTrB, hPair'⟩ :=
    overlappingPairSurvivesTree ch₁ guard₁ Pair hOverlap tree a b hPair (hPref₁ a ha) (hPref₁ b hb)
  obtain ⟨os₂, t₂, hTr₂, _⟩ := allBranchesProducesWitness ch₂ guard₂ tree s₂ (hPref₂ s₂ hs₂)
  have hqa : q₁ a' = q₂ t₂ := hEq a os a' s₂ os₂ t₂ ha hTrA hs₂ hTr₂
  have hqb : q₁ b' = q₂ t₂ := hEq b os b' s₂ os₂ t₂ hb hTrB hs₂ hTr₂
  exact hSep a' b' hPair' (hqa.trans hqb.symm)

private def overlapXorPeer : PeerChannel (Bool × Bool) XorAct Nat where
  move := detProcess xorStep
  report s w _ o :=
    match w with
    | .probe => (s.1 = false ∧ (o = 0 ∨ o = 1)) ∨ (s.1 = true ∧ (o = 1 ∨ o = 2))
    | .writeFalse => o = 0
    | .writeTrue => o = 0

/-- **Concrete Noisy Overlap Witness (`overlapXorPeerBlocksAllTreesWitness`):**
Adding a single overlapping probe report (`o = 1` emitted by both regime `false` `{0, 1}` and
regime `true` `{1, 2}`) to `xorPeer` destroys `AdaptiveSyncedOn` for **EVERY**
`DialogueTree XorAct Nat` of any depth. -/
theorem overlapXorPeerBlocksAllTreesWitness :
    ∀ tree : DialogueTree XorAct Nat,
      ¬ AdaptiveSyncedOn overlapXorPeer overlapXorPeer
        (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
        Prod.snd Prod.snd tree := by
  refine overlappingReportBlocksAdaptiveSync overlapXorPeer overlapXorPeer
    (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
    Prod.snd Prod.snd (fun a b => a.1 = false ∧ b.1 = true ∧ a.2 ≠ b.2)
    ⟨(false, false), (true, true), trivial, trivial, rfl, rfl, fun h => Bool.noConfusion h⟩
    ?_ (fun _ _ h => h.2.2)
  rintro a b w ⟨haReg, hbReg, hNe⟩ _ _
  cases w with
  | probe =>
    exact ⟨a, b, 1, rfl, rfl, Or.inl ⟨haReg, Or.inr rfl⟩, Or.inr ⟨hbReg, Or.inl rfl⟩,
      haReg, hbReg, hNe⟩
  | writeFalse =>
    refine ⟨xorStep a .writeFalse, xorStep b .writeFalse, 0, rfl, rfl, rfl, rfl,
      haReg, hbReg, ?_⟩
    change Bool.xor a.1 false ≠ Bool.xor b.1 false
    rw [haReg, hbReg]
    exact fun h => Bool.noConfusion h
  | writeTrue =>
    refine ⟨xorStep a .writeTrue, xorStep b .writeTrue, 0, rfl, rfl, rfl, rfl,
      haReg, hbReg, ?_⟩
    change Bool.xor a.1 true ≠ Bool.xor b.1 true
    rw [haReg, hbReg]
    exact fun h => Bool.noConfusion h

/-- View a `Handoff.Channel S D A O` as a `PeerChannel S (D × A) O` whose tokens are `(d, a)`
request-action pairs. -/
def handoffPairChannel {S D A O : Type u} (ch : Handoff.Channel S D A O) :
    PeerChannel S (D × A) O where
  move := ⟨fun s da t => (ch.move da.1).step s da.2 t⟩
  report s da t o := ch.report da.1 s da.2 t = o

/-- Constructive `Init`-only multi-turn adaptive post-recoverability from belief set `B`:
there exists an adaptive interaction reaching `ok` inside `guard` along every reachable
report branch without dead transitions. -/
inductive AdaptiveRecoverable {S : Type u} {W : Type v} {O : Type w}
    (ch : PeerChannel S W O) (guard ok : S → Prop) : (S → Prop) → Prop where
  | done (B : S → Prop) :
      (∃ s, B s) → (∀ s, B s → guard s ∧ ok s) →
      AdaptiveRecoverable ch guard ok B
  | step (B : S → Prop) (w : W) :
      (∃ s, B s) →
      (∀ s, B s → guard s ∧ Enabled ch.move s w) →
      (∀ s t, B s → ch.move.step s w t → ∃ o, ch.report s w t o) →
      (∀ o, (∃ t, postReport ch B w o t) →
        AdaptiveRecoverable ch guard ok (postReport ch B w o)) →
      AdaptiveRecoverable ch guard ok B

/-- Monotonicity under belief-set contraction: shrinking an inhabited belief set preserves
`AdaptiveRecoverable`. -/
theorem adaptiveRecoverableMono {S : Type u} {W : Type v} {O : Type w}
    {ch : PeerChannel S W O} {guard ok : S → Prop}
    {B₁ : S → Prop} (hRec : AdaptiveRecoverable ch guard ok B₁) :
    ∀ {B₂ : S → Prop}, (∃ s, B₂ s) → (∀ s, B₂ s → B₁ s) →
      AdaptiveRecoverable ch guard ok B₂ := by
  induction hRec with
  | done _ _ hDone =>
    intro B₂ hInh₂ hSub
    exact .done B₂ hInh₂ fun s hs => hDone s (hSub s hs)
  | step B₁ w _ hEn hTot hNext ih =>
    intro B₂ hInh₂ hSub
    refine .step B₂ w hInh₂
      (fun s hs => hEn s (hSub s hs))
      (fun s t hs hStep => hTot s t (hSub s hs) hStep)
      (fun o ⟨t₀, s₀, hs₀, hStep₀, hRep₀⟩ => ?_)
    have hLive₁ : ∃ t, postReport ch B₁ w o t := ⟨t₀, s₀, hSub s₀ hs₀, hStep₀, hRep₀⟩
    exact ih o hLive₁ ⟨t₀, s₀, hs₀, hStep₀, hRep₀⟩ fun t ⟨s, hs, hStep, hRep⟩ =>
      ⟨s, hSub s hs, hStep, hRep⟩

/-- Every `BeliefTreeResetsOn` witness yields `AdaptiveRecoverable` for target `q s = z`. -/
theorem beliefTreeResetsOnImpliesRecoverable {S : Type u} {W : Type v} {O : Type w} {Z : Type z}
    {ch : PeerChannel S W O} {guard : S → Prop} {q : S → Z} {z : Z} :
    ∀ {tree : DialogueTree W O} {B : S → Prop},
      BeliefTreeResetsOn ch B guard q tree z →
      AdaptiveRecoverable ch guard (fun s => q s = z) B
  | .leaf, B, hBelief => .done B hBelief.1 hBelief.2
  | .send w _, B, ⟨hInh, hEn, hTot, hBranches⟩ =>
    .step B w hInh hEn hTot fun o hLive =>
      beliefTreeResetsOnImpliesRecoverable (hBranches o hLive)

/-- Every `AdaptiveNonVacResetsOn` tree witness yields `AdaptiveRecoverable` for target `q s = z`. -/
theorem adaptiveNonVacResetsOnImpliesRecoverable {S : Type u} {W : Type v} {O : Type w} {Z : Type z}
    {ch : PeerChannel S W O} {guard : S → Prop} {q : S → Z} {z : Z}
    {tree : DialogueTree W O} {B : S → Prop}
    (hReset : AdaptiveNonVacResetsOn ch B guard q tree z) :
    AdaptiveRecoverable ch guard (fun s => q s = z) B :=
  beliefTreeResetsOnImpliesRecoverable
    ((beliefTreeResetsOnIffAdaptiveNonVacResetsOn ch guard q z tree B).mpr hReset)

private theorem handoffCoversTransfersRecGen {S D A B_act O M : Type u}
    (L : Handoff.Channel S D A O) (R : Handoff.Channel S D B_act M)
    (start : Range S) (guard ok : S → Prop)
    (hCover : ∀ X : Range S, Reach (histories L) start X → Covers L R X)
    {B : S → Prop} (hRecL : AdaptiveRecoverable (handoffPairChannel L) guard ok B) :
    ∀ (X : Range S), Reach (histories L) start X → (∀ s, X.mem s → B s) →
      ∀ (Y : Range S), (∀ s, Y.mem s → X.mem s) →
        AdaptiveRecoverable (handoffPairChannel R) guard ok Y.mem := by
  induction hRecL with
  | done _ _ hDone =>
    intro X _ hSubX Y hSubY
    exact .done Y.mem Y.witness fun s hs => hDone s (hSubX s (hSubY s hs))
  | step B da _ hEn hTot hNext ih =>
    intro X hReach hSubX Y hSubY
    rcases da with ⟨d, a⟩
    have hComL : Common L X d a := fun s hs => (hEn s (hSubX s hs)).2
    obtain ⟨b, hComR, hFit⟩ := hCover X hReach d a hComL
    refine .step Y.mem (d, b) Y.witness
      (fun s hs => ⟨(hEn s (hSubX s (hSubY s hs))).1, hComR s (hSubY s hs)⟩)
      (fun s t _ hStep => ⟨R.report d s b t, rfl⟩)
      (fun m ⟨t₀, s₀, hs₀, hStep₀, hRep₀⟩ => ?_)
    have hAfterR₀ : after R X d b m t₀ := ⟨s₀, hSubY s₀ hs₀, hStep₀, hRep₀⟩
    obtain ⟨o, hImp⟩ := hFit m ⟨t₀, hAfterR₀⟩
    have hAfterL₀ : after L X d a o t₀ := hImp t₀ hAfterR₀
    let X' : Range S := ⟨after L X d a o, ⟨t₀, hAfterL₀⟩⟩
    have hStepHist : ((observed L).move d).step X a X' :=
      ⟨hComL, o, X'.witness, rfl⟩
    have hReach' : Reach (histories L) start X' :=
      hReach.trans (Reach.ofStep (a := (d, a)) hStepHist)
    have hSubX' : ∀ t, X'.mem t → postReport (handoffPairChannel L) B (d, a) o t := by
      rintro t ⟨s, hs, hSt, hRp⟩
      exact ⟨s, hSubX s hs, hSt, hRp⟩
    have hLiveL : ∃ t, postReport (handoffPairChannel L) B (d, a) o t :=
      ⟨t₀, hSubX' t₀ hAfterL₀⟩
    let Y' : Range S := ⟨postReport (handoffPairChannel R) Y.mem (d, b) m,
      ⟨t₀, s₀, hs₀, hStep₀, hRep₀⟩⟩
    have hSubY' : ∀ t, Y'.mem t → X'.mem t := by
      rintro t ⟨s, hs, hSt, hRp⟩
      exact hImp t ⟨s, hSubY s hs, hSt, hRp⟩
    exact ih o hLiveL X' hReach' hSubX' Y' hSubY'

/-- **Handoff Coverage Transfers Adaptive Sync (`handoffCoversTransfersAdaptiveSync`):**
Whenever `Handoff.Covers L R` holds across every reachable source history range from `start`,
multi-turn `AdaptiveRecoverable` transfers monotonically from channel `L` to channel `R`. -/
theorem handoffCoversTransfersAdaptiveSync {S D A B_act O M : Type u}
    (L : Handoff.Channel S D A O) (R : Handoff.Channel S D B_act M)
    (start : Range S) (guard ok : S → Prop)
    (hCover : ∀ X : Range S, Reach (histories L) start X → Covers L R X)
    (hRec : AdaptiveRecoverable (handoffPairChannel L) guard ok start.mem) :
    AdaptiveRecoverable (handoffPairChannel R) guard ok start.mem :=
  handoffCoversTransfersRecGen L R start guard ok hCover hRec start
    (Reach.refl (histories L) start) (fun _ h => h) start (fun _ h => h)

/-- Corollary: any `AdaptiveSyncedOn` protocol between `(handoffPairChannel L, ch₂)` transfers
under `Handoff.Covers L R` into joint target recoverability `(AdaptiveRecoverable R, AdaptiveRecoverable ch₂)`
for a shared target readout `z`. -/
theorem adaptiveSyncHandoffTransfer {S D A B_act O M S₂ Z : Type u}
    (L : Handoff.Channel S D A O) (R : Handoff.Channel S D B_act M)
    (ch₂ : PeerChannel S₂ (D × A) O)
    (start : Range S) (Ad₂ : S₂ → Prop)
    (guard₁ : S → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S → Z) (q₂ : S₂ → Z)
    (tree : DialogueTree (D × A) O)
    (hCover : ∀ X : Range S, Reach (histories L) start X → Covers L R X)
    (hSync : AdaptiveSyncedOn (handoffPairChannel L) ch₂ start.mem Ad₂ guard₁ guard₂ q₁ q₂ tree) :
    ∃ z, AdaptiveRecoverable (handoffPairChannel R) guard₁ (fun s => q₁ s = z) start.mem ∧
         AdaptiveRecoverable ch₂ guard₂ (fun s => q₂ s = z) Ad₂ := by
  obtain ⟨z, hL, hR⟩ :=
    (adaptiveSyncIffJointNonVacReset (handoffPairChannel L) ch₂
      start.mem Ad₂ guard₁ guard₂ q₁ q₂ tree).mp hSync
  exact ⟨z,
    handoffCoversTransfersAdaptiveSync L R start guard₁ (fun s => q₁ s = z) hCover
      (adaptiveNonVacResetsOnImpliesRecoverable hL),
    adaptiveNonVacResetsOnImpliesRecoverable hR⟩

end OverlapObstructionAndHandoff

end Dao.Core.Communication.AdaptiveSerialSync
