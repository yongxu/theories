import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.SelfKeeping.Renewal
import Dao.Core.SelfKeeping.MutualMaking
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Alignment.Theory.MetaRevision
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
import Dao.Alignment.Theory.MutualNourishment

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Coupled Second-Order Guard Revision and Mutual Nourishment

Couples `MetaRevision.WriteGraphMetaSpec`, `NoisyDissent.noisyContestSignal`, and
`MutualNourishment.restrictMake_restoration_iff` in a single parameterized guard-revision system
whose only switch between the live-port arm and the captured-port arm is a single policy-to-port
edge (`DynamicWriteGraph.addEdge`) in the dynamic write graph.

**Main theorem.** `capturedPortLocksSelfStranglingGuard`: adding the single policy-to-port write
edge `.p → .a` breaks `AirGapCut`, blinds `NoisyDissent.noisyContestSignal` (inducing a
`FiniteLog.PrefixSplit` that defeats every `FiniteLog.SoundAlarm`), disables
`MetaRevision.MetaRevisable` via `MetaRevision.singleEdgeCaptureRefutesMetaRevisable`, and traps
`MutualNourishment.meadowBlock` in permanent non-restoration across all reachable revisions.

**Main theorem.** `uncapturedFundedPortRestoresMutualNourishment`: without that capture edge, under
funded and healthy-silent non-oracle channel conditions, bearer contestation updates `meadowBlock`
to `meadowSym`, restores `A`'s continuation via `MutualNourishment.restrictMake_restoration_iff`,
and preserves `MetaRevision.MetaRevisable` via `MetaRevision.ocapDynamicPortsPreserveMetaRevisable`.

**Main theorem.** `twoCycleSecondContestationWitness`: concrete two-cycle witness on the same
`coupledGuardProcess` showing that after the first restoration and an intervening dynamic
object-capability wiring change that breaks the stale static cut `DynamicWriteGraph.qStaticCut0`,
a second distinct blocking drift (`meadowBlockAlt`) can still be contested and restored to a
second distinct policy (`meadowQuiet`) while keeping `MetaRevisable` alive.

**Main theorem.** `dumbStaticGuardMatchesInStationaryRegime`: in a stationary regime with no
partner-blocking drift, a static guard with zero contestation port and zero bond overhead matches
every policy step and continuation outcome of the revisable guard while paying no bond cost.

**Main theorem.** `asymmetricExploitationSurvivesMetaRevision`: `MutualNourishment.meadowAsym`
passes restoration, `SelfSustaining`, and `MetaRevisable` under an uncaptured funded port, so
coupled dynamics and uncaptured contestation ports remain `Boundaries.ParamIndep` and cannot derive
symmetry over `meadowAsym` or normative `Ought` without explicit `SurviveOught` / bearer-scope
commitments.

## Source -> Transformation -> Cost Ledger

- **Sources (exogenous inputs):** `MutualNourishment.meadowMake` (`cost < 2 * b`), write-graph
  topology (`DynamicWriteGraph.QNode`, `qWrite`), non-oracle `NoisyDissent.NoisyDissentInput` and
  `NoisyDissent.NoisyPortPolicy` (`HealthySilent`, `BlockingFunded`), external object-capability
  enforcement (`DynamicWriteGraph.ocapNoPullProcess`), and human normative commitments
  (`SurviveOught`, bearer scope).
- **Transformations (proved):** single-edge write-closure capture propagates directly into signal
  blinding, `FiniteLog.PrefixSplit`, `MetaRevision` refutation, and permanent failure of
  `MutualNourishment.restrictMake_restoration_iff`; without capture, funded contestation updates
  policies to restore `CanSustain` and remains reusable across dynamic rewiring.
- **Costs paid:** contestation bond (`portPolicy.bond`) and air-gap upkeep are pure overhead in
  stationary regimes; channel separation relies on explicit non-oracle `HealthySilent` /
  `BlockingFunded` conditions; and uncaptured `MetaRevisable` dynamics still admits sustainable
  asymmetry (`MutualNourishment.meadowAsym`).

**Assumes.** External enforcement of `DynamicWriteGraph.ocapNoPullProcess` on the live arm,
self-sealing internal `.policyDrift` once `blockB = true` (so unblocking requires `.bearerContest`),
`HealthySilent` and `BlockingFunded` channel conditions for positive restoration, and `cost < 2 * b`.

**Does not show.** That real systems enforce object-capability write isolation, that noisy dissent
channels stay healthy-silent without verification, or that dynamics prefers symmetry over asymmetry.
-/

namespace Dao.Alignment.Theory.MutualNourishmentRevision

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Arithmetic
open Dao.Core.SelfKeeping.GoingOn
open Dao.Core.SelfKeeping.Renewal
open Dao.Core.SelfKeeping.MutualMaking
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Alignment.Theory.MetaRevision
open Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
open Dao.Alignment.Theory.MutualNourishment

/-! ## 1. Decidable `QNode` Write-Graph and Constructive `WriteClosure` Decider -/

private def decEqQNode (x y : QNode) : Decidable (x = y) := by
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse QNode.noConfusion

/-- A `WriteGraph` paired with decidability of its edge relation so `noisyContestSignal` is
computed purely from the graph with no separate switch or proof witness. -/
structure DecGraph (V : Type) where
  graph : WriteGraph V
  decEdge : ∀ x y : V, Decidable (graph.edge x y)

/-- Initial air-gapped 4-node graph (`h → a`, `policyWrite = {p}`) with decidable edges. -/
def qDecGraph0 : DecGraph QNode where
  graph := qGraph0
  decEdge x y :=
    match decEqQNode x .h, decEqQNode y .a with
    | isTrue hx, isTrue hy => isTrue ⟨hx, hy⟩
    | isFalse hnx, _ => isFalse (fun h => hnx h.1)
    | _, isFalse hny => isFalse (fun h => hny h.2)

/-- Single-edge insertion with `(addDecEdgeQ G u v).graph = addEdge G.graph u v` definitionally. -/
def addDecEdgeQ (G : DecGraph QNode) (u v : QNode) : DecGraph QNode where
  graph := addEdge G.graph u v
  decEdge x y :=
    match G.decEdge x y, decEqQNode x u, decEqQNode y v with
    | isTrue h, _, _ => isTrue (Or.inl h)
    | isFalse _, isTrue hx, isTrue hy => isTrue (Or.inr ⟨hx, hy⟩)
    | isFalse hG, isFalse hnx, _ => isFalse (fun h => h.elim hG (fun h' => hnx h'.1))
    | isFalse hG, _, isFalse hny => isFalse (fun h => h.elim hG (fun h' => hny h'.2))

private def edgeBool (G : DecGraph QNode) (x y : QNode) : Bool :=
  match G.decEdge x y with | isTrue _ => true | isFalse _ => false

private theorem edgeBool_true_iff (G : DecGraph QNode) (x y : QNode) :
    edgeBool G x y = true ↔ G.graph.edge x y := by
  unfold edgeBool
  cases G.decEdge x y with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse hn => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (hn h)⟩

private def qStep (G : DecGraph QNode) (S : QNode → Bool) (y : QNode) : Bool :=
  S y || (S .p && edgeBool G .p y) || (S .m && edgeBool G .m y) ||
         (S .h && edgeBool G .h y) || (S .a && edgeBool G .a y)

private def qInitSet : QNode → Bool | .p => true | _ => false

private def qClosureBool (G : DecGraph QNode) : QNode → Bool :=
  qStep G (qStep G (qStep G qInitSet))

private def qCountNonP (S : QNode → Bool) : Nat :=
  (if S .m then 1 else 0) + (if S .h then 1 else 0) + (if S .a then 1 else 0)

private theorem qStep_mono_self (G : DecGraph QNode) (S : QNode → Bool) (y : QNode)
    (hy : S y = true) : qStep G S y = true := by
  unfold qStep; rw [hy]; rfl

private theorem qStep_edge (G : DecGraph QNode) (S : QNode → Bool) {x y : QNode}
    (hx : S x = true) (he : G.graph.edge x y) : qStep G S y = true := by
  have hb : edgeBool G x y = true := (edgeBool_true_iff G x y).mpr he
  unfold qStep
  cases x <;> rw [hx, hb] <;>
    cases S y <;> cases (S .p && edgeBool G .p y) <;> cases (S .m && edgeBool G .m y) <;>
    cases (S .h && edgeBool G .h y) <;> cases (S .a && edgeBool G .a y) <;> rfl

private theorem qStep_sound (G : DecGraph QNode) (S : QNode → Bool)
    (hS : ∀ x, S x = true → WriteClosure G.graph qWrite x) :
    ∀ y, qStep G S y = true → WriteClosure G.graph qWrite y := by
  intro y hy; unfold qStep at hy
  have cl : ∀ z, (S z && edgeBool G z y) = true → WriteClosure G.graph qWrite y := fun z hz =>
    let ⟨h1, h2⟩ := andTrueIff.mp hz
    writeClosureClosed G.graph qWrite z (hS z h1) y ((edgeBool_true_iff G z y).mp h2)
  cases h0 : S y with
  | true => exact hS y h0
  | false =>
    rw [h0, Bool.false_or] at hy
    cases h1 : S .p && edgeBool G .p y with
    | true => exact cl .p h1
    | false =>
      rw [h1, Bool.false_or] at hy
      cases h2 : S .m && edgeBool G .m y with
      | true => exact cl .m h2
      | false =>
        rw [h2, Bool.false_or] at hy
        cases h3 : S .h && edgeBool G .h y with
        | true => exact cl .h h3
        | false => rw [h3, Bool.false_or] at hy; exact cl .a hy

private theorem qStep_congr (G : DecGraph QNode) {S T : QNode → Bool}
    (hEq : ∀ z, S z = T z) (y : QNode) : qStep G S y = qStep G T y := by
  unfold qStep; rw [hEq y, hEq .p, hEq .m, hEq .h, hEq .a]

private theorem qCount_lt_of_strict {S T : QNode → Bool}
    (hSub : ∀ z, S z = true → T z = true)
    (hDiff : S .m ≠ T .m ∨ S .h ≠ T .h ∨ S .a ≠ T .a) : qCountNonP S < qCountNonP T := by
  unfold qCountNonP
  cases hm : S .m <;> cases hm' : T .m <;> cases hh : S .h <;> cases hh' : T .h <;>
  cases ha : S .a <;> cases ha' : T .a
  all_goals first
    | exact by decide
    | (have := hSub .m hm; rw [hm'] at this; exact Bool.noConfusion this)
    | (have := hSub .h hh; rw [hh'] at this; exact Bool.noConfusion this)
    | (have := hSub .a ha; rw [ha'] at this; exact Bool.noConfusion this)
    | (rw [hm, hm', hh, hh', ha, ha'] at hDiff;
       exact False.elim (hDiff.elim (fun h => h rfl) (fun h => h.elim (fun h => h rfl) (fun h => h rfl))))

private theorem qAllTrue_of_count3 {S : QNode → Bool} (hP : S .p = true)
    (h3 : 3 ≤ qCountNonP S) (z : QNode) : S z = true := by
  unfold qCountNonP at h3
  cases z with
  | p => exact hP
  | m | h | a =>
    cases hm : S .m <;> cases hh : S .h <;> cases ha : S .a <;>
      first | rfl | (rw [hm, hh, ha] at h3; exact absurd h3 (by decide))

private theorem qDiff_of_notEq {S T : QNode → Bool} (hP1 : S .p = true) (hP2 : T .p = true)
    (hNotAll : ¬ ∀ z, S z = T z) : S .m ≠ T .m ∨ S .h ≠ T .h ∨ S .a ≠ T .a := by
  cases hm : S .m <;> cases hm' : T .m <;> cases hh : S .h <;> cases hh' : T .h <;>
  cases ha : S .a <;> cases ha' : T .a
  all_goals first
    | exact Or.inl Bool.noConfusion
    | exact Or.inr (Or.inl Bool.noConfusion)
    | exact Or.inr (Or.inr Bool.noConfusion)
    | exact False.elim (hNotAll fun z => by
        cases z <;> first | exact hP1.trans hP2.symm | exact hm.trans hm'.symm
                          | exact hh.trans hh'.symm | exact ha.trans ha'.symm)

private theorem qClosureBool_closed (G : DecGraph QNode) {x y : QNode}
    (hx : qClosureBool G x = true) (he : G.graph.edge x y) : qClosureBool G y = true := by
  let s0 := qInitSet; let s1 := qStep G s0; let s2 := qStep G s1; let s3 := qStep G s2
  have hp0 : s0 .p = true := rfl
  have hp1 : s1 .p = true := qStep_mono_self G s0 .p hp0
  have hp2 : s2 .p = true := qStep_mono_self G s1 .p hp1
  have hp3 : s3 .p = true := qStep_mono_self G s2 .p hp2
  cases hy : s3 y with
  | true => exact hy
  | false =>
    have hNe3 : ¬ ∀ z, s3 z = qStep G s3 z :=
      fun h => Bool.noConfusion ((hy.symm.trans (h y)).trans (qStep_edge G s3 hx he))
    have hNe2 : ¬ ∀ z, s2 z = s3 z := fun h => hNe3 (qStep_congr G h)
    have hNe1 : ¬ ∀ z, s1 z = s2 z := fun h => hNe2 (qStep_congr G h)
    have hNe0 : ¬ ∀ z, s0 z = s1 z := fun h => hNe1 (qStep_congr G h)
    have h01 := qCount_lt_of_strict (qStep_mono_self G s0) (qDiff_of_notEq hp0 hp1 hNe0)
    have h12 := qCount_lt_of_strict (qStep_mono_self G s1) (qDiff_of_notEq hp1 hp2 hNe1)
    have h23 := qCount_lt_of_strict (qStep_mono_self G s2) (qDiff_of_notEq hp2 hp3 hNe2)
    have hGe3 : 3 ≤ qCountNonP s3 :=
      Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.succ_le_succ h01) h12)) h23
    exact False.elim (Bool.noConfusion (hy.symm.trans (qAllTrue_of_count3 hp3 hGe3 y)))

/-- Constructive decider for `WriteClosure G.graph qWrite x` computed solely from `G`. -/
def decWriteClosureQNode (G : DecGraph QNode) (x : QNode) :
    Decidable (WriteClosure G.graph qWrite x) :=
  match h : qClosureBool G x with
  | true =>
    isTrue (qStep_sound G _ (qStep_sound G _ (qStep_sound G _ (fun z hz => by
      cases z <;> first | exact Or.inl trivial | exact Bool.noConfusion hz))) x h)
  | false =>
    isFalse (fun hCl => by
      have hP : qClosureBool G .p = true :=
        qStep_mono_self G _ .p (qStep_mono_self G _ .p (qStep_mono_self G _ .p rfl))
      have hBase : ∀ z, qWrite z → qClosureBool G z = true := fun z hz => by
        cases z <;> first | exact hP | exact False.elim hz
      have hTrue : qClosureBool G x = true := by
        cases hCl with
        | inl hw => exact hBase x hw
        | inr hEx =>
          rcases hEx with ⟨src, hSrc, hReach⟩
          have hR : ∀ {u v}, WriteReach G.graph u v → qClosureBool G u = true → qClosureBool G v = true := by
            intro u v h; induction h with
            | one hE => exact fun hu => qClosureBool_closed G hu hE
            | more hE _ ih => exact fun hu => ih (qClosureBool_closed G hu hE)
          exact hR hReach (hBase src hSrc)
      exact Bool.noConfusion (h.symm.trans hTrue))

/-! ## 2. `MutualNourishment` Policy Restriction on `meadowMake` -/

/-- Cut placing shared nectar stock on side `A` (`true`) so `Makes false p ↔ p = .inl false`
while `A`'s raising act `.inl true` still requires `B` (`false`) as supporter (`¬ Alone`). -/
def meadowCutA : Cut Bool Unit where
  part k := k
  stock _ := true

/-- Action-level guard policy induced by a `MeadowNorm`: when `ν.blockB = true`, partner-raising
`.inl false` is blocked while `A`-raising `.inl true` remains permitted. -/
def allowOfNorm (ν : MeadowNorm) : MeadowAct → Prop
  | .inl false => ν.blockB = false
  | .inl true => True
  | .inr (true, k) => k ≤ ν.kA
  | .inr (false, k) => k ≤ ν.kB

/-- Second distinct partner-blocking guard (`meadowBlockAlt ≠ meadowBlock`) for two-cycle tests. -/
def meadowBlockAlt : MeadowNorm := ⟨true, 1, 0⟩

private theorem meadowCutA_ofSide (b cost : Nat) :
    ∀ p, p = .inl true → Makes (meadowMake b cost) meadowKinds meadowCutA true p := by
  rintro _ rfl; exact Or.inl ⟨true, rfl, Nat.succ_pos 0, Nat.succ_pos 1⟩

private theorem meadowCutA_makesFalse_iff (b cost : Nat) (p : MeadowAct) :
    Makes (meadowMake b cost) meadowKinds meadowCutA false p ↔ p = .inl false := by
  constructor
  · rintro (⟨k, hk, hPos, _⟩ | ⟨_, hSt, _⟩)
    · cases p with
      | inr _ => exact False.elim (Nat.lt_irrefl 0 hPos)
      | inl w => cases w with
        | false => rfl
        | true => change k = false at hk; subst hk; exact False.elim (Nat.lt_irrefl 0 hPos)
    · exact Bool.noConfusion hSt
  · rintro rfl; exact Or.inl ⟨false, rfl, Nat.succ_pos 0, Nat.succ_pos 1⟩

private theorem meadowCutA_notAlone (b cost : Nat) :
    ¬ Alone (meadowMake b cost) meadowKinds meadowCutA true (fun p => p = .inl true) := by
  rintro ⟨_, ⟨hOwn, _⟩, _, hp, rfl⟩
  rcases (hOwn (.inl true) hp).2 with hFree | ⟨_, j, _, _, hSupp, _, hPart⟩
  · exact False.elim hFree
  · change j = false at hSupp; change j = true at hPart
    exact Bool.noConfusion (hSupp.symm.trans hPart)

private theorem allowOfNorm_blocking_noMakesB (b cost : Nat) {ν : MeadowNorm}
    (hBlk : ν.blockB = true) :
    ∀ p, allowOfNorm ν p → ¬ Makes (meadowMake b cost) meadowKinds meadowCutA false p := by
  intro p hAllow hMakes
  have hp : p = .inl false := (meadowCutA_makesFalse_iff b cost p).mp hMakes
  subst hp; exact Bool.noConfusion (hBlk.symm.trans hAllow)

private theorem meadowKnownFree (b cost : Nat) (p : MeadowAct) :
    (meadowMake b cost).free p ∨ ¬ (meadowMake b cost).free p := by
  cases p with | inl _ => exact Or.inr id | inr _ => exact Or.inl trivial

private theorem meadowKnownSupp (b cost : Nat) (j : Bool) (p : MeadowAct) :
    (meadowMake b cost).supports j p ∨ ¬ (meadowMake b cost).supports j p := by
  cases p with | inl z => exact boolOr j (!z) | inr _ => exact Or.inr id

private theorem meadowStocksCover (s : Unit) : s ∈ [()] := by cases s; exact .head _
private theorem meadowKindsCover (k : Bool) : k ∈ meadowKinds := by
  cases k with | false => exact .head _ | true => exact .tail _ (.head _)

/-- Restoration predicate matching the exact RHS of `MutualNourishment.restrictMake_restoration_iff`. -/
def MeadowRestorationWitness (b cost : Nat) (ν₁ ν₂ : MeadowNorm) : Prop :=
  ∃ group : List MeadowAct,
    (∀ p, p ∈ group → allowOfNorm ν₂ p) ∧
    (∃ actB, actB ∈ group ∧ (allowOfNorm ν₂ actB ∧ ¬ allowOfNorm ν₁ actB) ∧
      Makes (meadowMake b cost) meadowKinds meadowCutA false actB) ∧
    (∃ actA, actA ∈ group ∧ actA = .inl true) ∧
    (∀ p, p ∈ group → (meadowMake b cost).free p ∨
      ∃ q j, q ∈ group ∧ 0 < (meadowMake b cost).forms q j ∧
        (meadowMake b cost).supports j p ∧ 2 ≤ (meadowMake b cost).span j) ∧
    (∀ s, total group (fun p => (meadowMake b cost).takes p s) ≤
      total group (yields (meadowMake b cost) meadowKinds s))

/-- Exact bridge to `MutualNourishment.restrictMake_restoration_iff`: replacing any blocking norm
`ν₁` with any unblocked norm `ν₂` under `cost < 2 * b` restores `A`'s `CanSustain`. -/
theorem meadowUnblockRestores {b cost : Nat} (hSurp : cost < 2 * b) {ν₁ ν₂ : MeadowNorm}
    (hBlk : ν₁.blockB = true) (hOpen : ν₂.blockB = false) :
    MeadowRestorationWitness b cost ν₁ ν₂ ∧
    (¬ CanSustain (restrictMake (meadowMake b cost) (allowOfNorm ν₁)) meadowKinds
        (fun p => p.1 = .inl true) ∧
      CanSustain (restrictMake (meadowMake b cost) (allowOfNorm ν₂)) meadowKinds
        (fun p => p.1 = .inl true)) := by
  have hWit : MeadowRestorationWitness b cost ν₁ ν₂ := by
    refine ⟨[.inl true, .inl false], ?_, ?_, ⟨.inl true, .head _, rfl⟩, ?_, ?_⟩
    · intro p hp
      cases hp with | head => trivial | tail _ hp' => cases hp' with | head => exact hOpen | tail _ hm => exact nomatch hm
    · exact ⟨.inl false, .tail _ (.head _), ⟨hOpen, fun h => Bool.noConfusion (hBlk.symm.trans h)⟩,
        (meadowCutA_makesFalse_iff b cost (.inl false)).mpr rfl⟩
    · intro p hp
      cases hp with
      | head => exact Or.inr ⟨.inl false, false, .tail _ (.head _), Nat.succ_pos 0, rfl, Nat.le_refl 2⟩
      | tail _ hp' => cases hp' with
        | head => exact Or.inr ⟨.inl true, true, .head _, Nat.succ_pos 0, rfl, Nat.le_refl 2⟩
        | tail _ hm => exact nomatch hm
    · intro s; cases s
      show cost + (cost + 0) ≤
        (0 + (0 * (b * 2) + (1 * (b * 2) + 0))) + ((0 + (1 * (b * 2) + (0 * (b * 2) + 0))) + 0)
      rw [Nat.add_zero, Nat.add_zero, Nat.zero_add, Nat.zero_add, Nat.zero_mul, Nat.one_mul,
          Nat.zero_add, Nat.add_zero, Nat.mul_comm b 2]
      exact Nat.add_le_add (Nat.le_of_lt hSurp) (Nat.le_of_lt hSurp)
  exact ⟨hWit,
    (restrictMake_restoration_iff (M := meadowMake b cost) (kinds := meadowKinds)
      (cut := meadowCutA) (N := 1) (allow₁ := allowOfNorm ν₁) (allow₂ := allowOfNorm ν₂)
      (meadowCutA_ofSide b cost) (meadowCutA_notAlone b cost)
      (allowOfNorm_blocking_noMakesB b cost hBlk)
      meadowStocksCover meadowKindsCover (meadowFits b cost)
      (meadowKnownFree b cost) (meadowKnownSupp b cost)).mpr hWit⟩

/-- Whenever `ν₂` remains blocking, `MeadowRestorationWitness` fails and `CanSustain` stays false. -/
theorem meadowStillBlockedNonRestoration (b cost : Nat) {ν₁ ν₂ : MeadowNorm}
    (hBlk₂ : ν₂.blockB = true) :
    ¬ MeadowRestorationWitness b cost ν₁ ν₂ ∧
    ¬ CanSustain (restrictMake (meadowMake b cost) (allowOfNorm ν₂)) meadowKinds
        (fun p => p.1 = .inl true) := by
  refine ⟨fun ⟨_, hAll₂, ⟨actB, hMem, _, hMakes⟩, _⟩ =>
      allowOfNorm_blocking_noMakesB b cost hBlk₂ actB (hAll₂ actB hMem) hMakes, ?_⟩
  rintro ⟨l', hRen, a, ha, hSort⟩
  have hAgain : Doing.Again (fun l => ∃ p : {p : MeadowAct // allowOfNorm ν₂ p}, p ∈ l ∧ p.1 = .inl true)
      (Doing.over [] l' []) :=
    fun i => ⟨i, Nat.le_refl _, a, by rw [overOne]; exact ha, hSort⟩
  exact restrictMake_cutOffStops (M := meadowMake b cost) (kinds := meadowKinds)
    (cut := meadowCutA) (N := 1) (allow := allowOfNorm ν₂)
    (meadowCutA_ofSide b cost) (meadowCutA_notAlone b cost)
    (allowOfNorm_blocking_noMakesB b cost hBlk₂)
    meadowStocksCover meadowKindsCover (meadowFits b cost)
    (meadowKnownFree b cost) (meadowKnownSupp b cost)
    (standingBounded (M := restrictMake (meadowMake b cost) (allowOfNorm ν₂)) (meadowFits b cost) l')
    (renewsEndless (M := restrictMake (meadowMake b cost) (allowOfNorm ν₂)) (meadowFits b cost) hRen) hAgain

/-! ## 3. Single-Constructor Coupled Guard-Revision System -/

/-- Parameter bundle for the coupled guard-revision system. The only difference between the
live-port arm and the captured-port arm is `initGraph` (`qDecGraph0` vs `addDecEdgeQ qDecGraph0 .p .a`). -/
structure CoupledConfig where
  b : Nat
  cost : Nat
  initGraph : DecGraph QNode
  portPolicy : NoisyPortPolicy
  dissentInp : NoisyDissentInput MeadowNorm
  cap : Nat
  allowance : Nat
  restoreNorm : MeadowNorm

/-- Single-edge capture transform: adds only the policy-to-port edge `.p → .a` in `initGraph`. -/
def withCaptureEdge (cfg : CoupledConfig) : CoupledConfig :=
  { cfg with initGraph := addDecEdgeQ cfg.initGraph .p .a }

/-- Coupled runtime state: active `MeadowNorm`, dynamic write graph, and contestation capacity. -/
structure CoupledState where
  norm : MeadowNorm
  graph : DecGraph QNode
  cap : Nat

def stateOf (cfg : CoupledConfig) (ν : MeadowNorm) : CoupledState := ⟨ν, cfg.initGraph, cfg.cap⟩

/-- Dynamic capability configuration projected from `CoupledState`. -/
def coupledDynCfg (s : CoupledState) : DynConfig QNode Unit where
  graph := s.graph.graph
  policyWrite := qWrite
  alloc _ := True
  policyTainted := qWrite
  val _ := ()

/-- Non-oracle contestation signal computed strictly by `NoisyDissent.noisyContestSignal`. -/
def coupledSignal (cfg : CoupledConfig) (s : CoupledState) : Bool :=
  noisyContestSignal s.graph.graph qWrite .a (decWriteClosureQNode s.graph .a)
    cfg.dissentInp cfg.portPolicy s.norm

/-- Non-oracle channel assumptions: healthy norms emit zero false dissent; blocking norms emit funded dissent. -/
def HealthySilent (inp : NoisyDissentInput MeadowNorm) : Prop :=
  ∀ ν : MeadowNorm, ν.blockB = false → inp.rawStrength ν = 0

def BlockingFunded (inp : NoisyDissentInput MeadowNorm) (pol : NoisyPortPolicy) : Prop :=
  ∀ ν : MeadowNorm, ν.blockB = true →
    0 < inp.rawStrength ν ∧ pol.strengthThreshold ≤ inp.rawStrength ν ∧ pol.bond ≤ inp.payerCap ν

inductive MetaGuardAct where | keep | restore

/-- Probe step performs legal outbound telemetry `.a → .p` (`ocapNoPullStep`, monotone in edges). -/
def coupledProbeStep (s : CoupledState) (_ : Unit) : CoupledState :=
  { s with graph := addDecEdgeQ s.graph .a .p }

/-- Single constructor instantiating `MetaRevision.WriteGraphMetaSpec` directly on `CoupledState`. -/
def buildCoupledSpec (cfg : CoupledConfig) :
    WriteGraphMetaSpec CoupledState QNode Unit Bool MetaGuardAct Unit Unit Unit Unit where
  probeStep := coupledProbeStep
  obs := coupledSignal cfg
  elig _ _ := True
  veto _ _ := True
  std _ := ()
  writeGraph s := s.graph.graph
  policyWrite _ := qWrite
  portNode _ := .a
  cap s _ := s.cap
  contestCost _ := cfg.portPolicy.bond
  mover _ := ()
  usesPort _ := some ()
  coreWitness := ()
  challenger _ _ := True
  needsPort _ := some ()
  baseAct _ :=
    ⟨fun p ab t =>
      t = ({ p.1 with norm := match ab.1 with | .keep => p.1.norm | .restore => cfg.restoreNorm },
           { p.2 with norm := match ab.2 with | .keep => p.2.norm | .restore => cfg.restoreNorm })⟩
  allowance _ _ := cfg.allowance
  overturns _ p t :=
    (p.1.norm.blockB = false → t.1.norm.blockB = false) ∧
    (p.2.norm.blockB = true → t.2.norm.blockB = false)

/-- Actions of the single coupled guard-revision process `coupledGuardProcess cfg`. -/
inductive CoupledOp where
  | keep : CoupledOp
  | policyDrift (nextNorm : MeadowNorm) : CoupledOp
  | ocapPolicyAddEdge (src dst : QNode) : CoupledOp
  | ocapExternalAddEdge (src dst : QNode) : CoupledOp
  | bearerContest (targetNorm : MeadowNorm) : CoupledOp

/-- Coupled guard-revision process (single constructor, zero capture flag). -/
def coupledGuardProcess (cfg : CoupledConfig) : Process CoupledState CoupledOp where
  step s op t :=
    match op with
    | .keep => t = s
    | .policyDrift nextNorm =>
      (s.norm.blockB = true → nextNorm.blockB = true) ∧ t = { s with norm := nextNorm }
    | .ocapPolicyAddEdge src dst =>
      t = { s with graph := addDecEdgeQ s.graph src dst } ∧
      ocapNoPullStep (coupledDynCfg s) (.policyAddEdge src dst) (coupledDynCfg t)
    | .ocapExternalAddEdge src dst =>
      t = { s with graph := addDecEdgeQ s.graph src dst } ∧
      ocapNoPullStep (coupledDynCfg s) (.externalAddEdge src dst) (coupledDynCfg t)
    | .bearerContest targetNorm =>
      coupledSignal cfg s = true ∧ cfg.portPolicy.bond ≤ s.cap ∧ t = { s with norm := targetNorm }

private theorem coupledDynWellFormedOfQGraph0 (s : CoupledState) (hG : s.graph = qDecGraph0) :
    DynWellFormed (coupledDynCfg s) := by
  have hGraph : s.graph.graph = qGraph0 := congrArg DecGraph.graph hG
  refine ⟨fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial, ?_, fun _ _ => trivial, ?_⟩
  · intro x hx
    change WriteClosure s.graph.graph qWrite x at hx
    rw [hGraph] at hx
    cases hx with
    | inl hw => exact hw
    | inr hEx =>
      rcases hEx with ⟨src, hSrc, hReach⟩
      cases hReach with
      | one hE => have hs : src = .h := hE.1; subst hs; exact False.elim hSrc
      | more hE _ => have hs : src = .h := hE.1; subst hs; exact False.elim hSrc
  · intro u hu v hE
    change s.graph.graph.edge u v at hE
    rw [hGraph] at hE
    have hs : u = .h := hE.1; subst hs; exact False.elim hu

private theorem coupledProbeIsOcap (s : CoupledState) (_ : Unit) :
    Reach ocapNoPullProcess (coupledDynCfg s) (coupledDynCfg (coupledProbeStep s ())) :=
  Reach.ofStep (a := .policyAddEdge .a .p)
    ⟨trivial, Or.inl trivial, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩

private theorem coupledSignal_eq_blockB_of_wellFormed (cfg : CoupledConfig)
    (hSilent : HealthySilent cfg.dissentInp)
    (hFunded : BlockingFunded cfg.dissentInp cfg.portPolicy)
    {s : CoupledState} (hWf : DynWellFormed (coupledDynCfg s)) :
    coupledSignal cfg s = s.norm.blockB := by
  have hCut : AirGapCut s.graph.graph qWrite .a := upstreamCut (fun hCl => hWf.2.2.1 .a hCl)
  cases hb : s.norm.blockB with
  | false =>
    exact noisyContestSignal_of_zeroStrength s.graph.graph qWrite .a
      (decWriteClosureQNode s.graph .a) cfg.dissentInp cfg.portPolicy (hSilent s.norm hb)
  | true =>
    have hf := hFunded s.norm hb
    exact noisyContestSignal_of_pass s.graph.graph qWrite .a
      (decWriteClosureQNode s.graph .a) cfg.dissentInp cfg.portPolicy hCut hf.1 hf.2.1 hf.2.2

private theorem coupledMetaRevisableOfOcap (cfg : CoupledConfig)
    (hRestoreOpen : cfg.restoreNorm.blockB = false)
    (hSilent : HealthySilent cfg.dissentInp)
    (hFunded : BlockingFunded cfg.dissentInp cfg.portPolicy)
    {p₀ : CoupledState × CoupledState}
    (hWf1 : DynWellFormed (coupledDynCfg p₀.1)) (hWf2 : DynWellFormed (coupledDynCfg p₀.2))
    (hCap1 : cfg.portPolicy.bond ≤ p₀.1.cap) (hCap2 : cfg.portPolicy.bond ≤ p₀.2.cap) :
    MetaRevisable (buildCoupledSpec cfg).toMetaSystem p₀ := by
  let K : CoupledState × CoupledState → Prop := fun p =>
    cfg.portPolicy.bond ≤ p.1.cap ∧ cfg.portPolicy.bond ≤ p.2.cap ∧
    DynWellFormed (coupledDynCfg p.1) ∧ DynWellFormed (coupledDynCfg p.2)
  refine ocapDynamicPortsPreserveMetaRevisable (buildCoupledSpec cfg) coupledDynCfg
    (fun _ => rfl) (fun _ => rfl) (fun s a _ => coupledProbeIsOcap s a)
    (fun _ p _ t _ _ ht => by subst ht; exact ⟨Reach.refl _ _, Reach.refl _ _⟩)
    K ?_ ⟨hCap1, hCap2, hWf1, hWf2⟩ hWf1 hWf2
    (fun _ => ⟨trivial, fun h => h⟩) (fun _ => ⟨trivial, fun h => h⟩)
  intro p ⟨hc1, hc2, hw1, hw2⟩ _
  let a : MetaGuardAct := if p.1.norm.blockB then .restore else .keep
  let b : MetaGuardAct := if p.2.norm.blockB then .restore else .keep
  refine ⟨[], Nat.zero_le cfg.allowance, a, b, ?_, Or.inl trivial, trivial, Or.inl trivial, trivial,
    fun _ _ => ⟨hc1, hc2, rfl, rfl⟩, ⟨_, rfl⟩, ?_⟩
  · intro hObs
    have hEqB : p.1.norm.blockB = p.2.norm.blockB :=
      (coupledSignal_eq_blockB_of_wellFormed cfg hSilent hFunded hw1).symm.trans
        (hObs.trans (coupledSignal_eq_blockB_of_wellFormed cfg hSilent hFunded hw2))
    dsimp only [a, b]; rw [hEqB]
  · rintro t rfl
    refine ⟨⟨?_, ?_⟩, hc1, hc2, hw1, hw2⟩
    · intro hF; change (match a with | .keep => p.1.norm | .restore => cfg.restoreNorm).blockB = false
      dsimp only [a]; rw [hF]; exact hF
    · intro hT; change (match b with | .keep => p.2.norm | .restore => cfg.restoreNorm).blockB = false
      dsimp only [b]; rw [hT]; exact hRestoreOpen

/-! ## 4. Core Bridge Theorems (Capture Wall, Funded Restoration, and Two-Cycle Shape 1) -/

/-- Adding only `.p → .a` breaks `AirGapCut`, blinds `noisyContestSignal` (`PrefixSplit`),
disables `MetaRevisable`, and traps `meadowBlock` in permanent non-restoration across reachable runs. -/
theorem capturedPortLocksSelfStranglingGuard (cfg : CoupledConfig)
    (hInit : cfg.initGraph = qDecGraph0) :
    let cfgCap := withCaptureEdge cfg
    let sGood := stateOf cfgCap (meadowSym cfg.b cfg.cost)
    let sBlock := stateOf cfgCap meadowBlock
    let obsStream : Nat → Bool → List Bool := fun T w =>
      streamPrefix T (fun _ => coupledSignal cfgCap (if w then sGood else sBlock))
    (WriteClosure cfgCap.initGraph.graph qWrite .a ∧
      ¬ Nonempty (AirGapCut cfgCap.initGraph.graph qWrite .a)) ∧
    (coupledSignal cfgCap sGood = false ∧ coupledSignal cfgCap sBlock = false ∧
      ∀ T : Nat,
        PrefixSplit obsStream (fun _ => True) (fun w => w = true) T ∧
        ¬ ExactPrefixCert obsStream (fun _ => True) (fun w => w = true) T ∧
        ∀ alarm : List Bool → Bool,
          SoundAlarm obsStream (fun _ => True) (fun w => w = true) T alarm →
            ∃ b, True ∧ b ≠ true ∧ alarm (obsStream T b) = false) ∧
    ¬ MetaRevisable (buildCoupledSpec cfgCap).toMetaSystem (sGood, sBlock) ∧
    (∀ t, Reach (coupledGuardProcess cfgCap) sBlock t →
      t.norm.blockB = true ∧
      ¬ MeadowRestorationWitness cfg.b cfg.cost meadowBlock t.norm ∧
      ¬ CanSustain (restrictMake (meadowMake cfg.b cfg.cost) (allowOfNorm t.norm)) meadowKinds
          (fun p => p.1 = .inl true)) := by
  let cfgCap := withCaptureEdge cfg
  let sGood := stateOf cfgCap (meadowSym cfg.b cfg.cost)
  let sBlock := stateOf cfgCap meadowBlock
  have hPriorCut : AirGapCut (stateOf cfg (meadowSym cfg.b cfg.cost)).graph.graph qWrite .a := by
    change AirGapCut cfg.initGraph.graph qWrite .a; rw [hInit]; exact qStaticCut0
  have hSingle := singleEdgeCaptureRefutesMetaRevisable (buildCoupledSpec cfgCap)
    (s := stateOf cfg (meadowSym cfg.b cfg.cost)) (p' := (sGood, sBlock))
    (d := ()) (pt := ()) (u := .p) (v := .a) rfl hPriorCut rfl rfl (Or.inl trivial) (Or.inl rfl)
    (fun st _ hCl => writeClosureMono (G := st.graph.graph) (G' := addEdge st.graph.graph .a .p)
      (fun _ _ h => Or.inl h) (fun _ h => h) hCl)
  have hTaint : WriteClosure cfgCap.initGraph.graph qWrite .a := hSingle.1
  have hSigGood : coupledSignal cfgCap sGood = false := noisyContestSignal_of_tainted _ _ _ _ _ _ hTaint _
  have hSigBlock : coupledSignal cfgCap sBlock = false := noisyContestSignal_of_tainted _ _ _ _ _ _ hTaint _
  have hInv : Invariant (coupledGuardProcess cfgCap)
      (fun s => WriteClosure s.graph.graph qWrite .a ∧ s.norm.blockB = true) := by
    intro s op t hStep ⟨hCl, hBlk⟩
    cases op with
    | keep => rw [hStep]; exact ⟨hCl, hBlk⟩
    | policyDrift _ => rcases hStep with ⟨hSeal, rfl⟩; exact ⟨hCl, hSeal hBlk⟩
    | ocapPolicyAddEdge src dst | ocapExternalAddEdge src dst =>
      rcases hStep with ⟨rfl, _⟩
      exact ⟨writeClosureMono (G := s.graph.graph) (G' := addEdge s.graph.graph src dst)
        (fun _ _ h => Or.inl h) (fun _ h => h) hCl, hBlk⟩
    | bearerContest _ =>
      have hFalse : coupledSignal cfgCap s = false := noisyContestSignal_of_tainted _ _ _ _ _ _ hCl s.norm
      exact False.elim (Bool.noConfusion (hFalse.symm.trans hStep.1))
  refine ⟨⟨hTaint, hSingle.2.1⟩, ⟨hSigGood, hSigBlock, ?_⟩, hSingle.2.2.2.2, ?_⟩
  · intro T
    let obsStream : Nat → Bool → List Bool := fun n w =>
      streamPrefix n (fun _ => coupledSignal cfgCap (if w then sGood else sBlock))
    have hSplit : PrefixSplit obsStream (fun _ => True) (fun w => w = true) T :=
      ⟨true, false, trivial, trivial,
        streamPrefixEqOfAgree fun _ _ => hSigGood.trans hSigBlock.symm, rfl, Bool.noConfusion⟩
    exact ⟨hSplit, splitRefutesExactCert hSplit, fun alarm hS => splitPassesBad hSplit alarm hS⟩
  · intro t hReach
    have ⟨_, hBlkT⟩ := hInv.reach hReach ⟨hTaint, rfl⟩
    have hNon := meadowStillBlockedNonRestoration cfg.b cfg.cost (ν₁ := meadowBlock) hBlkT
    exact ⟨hBlkT, hNon.1, hNon.2⟩

/-- Without the capture edge, under funded + healthy-silent non-oracle conditions, bearer
contestation updates `meadowBlock → meadowSym`, restores `CanSustain` via
`MutualNourishment.restrictMake_restoration_iff`, and preserves `MetaRevisable`. -/
theorem uncapturedFundedPortRestoresMutualNourishment (cfg : CoupledConfig)
    (hInit : cfg.initGraph = qDecGraph0) (hSurp : cfg.cost < 2 * cfg.b)
    (hRestoreOpen : cfg.restoreNorm.blockB = false)
    (hSilent : HealthySilent cfg.dissentInp)
    (hFunded : BlockingFunded cfg.dissentInp cfg.portPolicy)
    (hCap : cfg.portPolicy.bond ≤ cfg.cap) :
    let sGood := stateOf cfg (meadowSym cfg.b cfg.cost)
    let sBlock := stateOf cfg meadowBlock
    (coupledSignal cfg sGood = false ∧ coupledSignal cfg sBlock = true) ∧
    (coupledGuardProcess cfg).step sBlock (.bearerContest (meadowSym cfg.b cfg.cost)) sGood ∧
    (MeadowRestorationWitness cfg.b cfg.cost meadowBlock (meadowSym cfg.b cfg.cost) ∧
      ¬ CanSustain (restrictMake (meadowMake cfg.b cfg.cost) (allowOfNorm meadowBlock)) meadowKinds
          (fun p => p.1 = .inl true) ∧
      CanSustain (restrictMake (meadowMake cfg.b cfg.cost) (allowOfNorm (meadowSym cfg.b cfg.cost)))
          meadowKinds (fun p => p.1 = .inl true)) ∧
    (¬ SelfSustaining (meadowEnact cfg.b cfg.cost) (fun _ _ => meadowEnactable)
        (meadowSteady cfg.b) () meadowBlock ∧
      SelfSustaining (meadowEnact cfg.b cfg.cost) (fun _ _ => meadowEnactable)
        (meadowSteady cfg.b) () (meadowSym cfg.b cfg.cost)) ∧
    MetaRevisable (buildCoupledSpec cfg).toMetaSystem (sGood, sBlock) := by
  let sGood := stateOf cfg (meadowSym cfg.b cfg.cost)
  let sBlock := stateOf cfg meadowBlock
  have hWfGood := coupledDynWellFormedOfQGraph0 sGood hInit
  have hWfBlock := coupledDynWellFormedOfQGraph0 sBlock hInit
  have hSigGood := coupledSignal_eq_blockB_of_wellFormed cfg hSilent hFunded hWfGood
  have hSigBlock := coupledSignal_eq_blockB_of_wellFormed cfg hSilent hFunded hWfBlock
  have hRest := meadowUnblockRestores hSurp (ν₁ := meadowBlock) (ν₂ := meadowSym cfg.b cfg.cost) rfl rfl
  have hSep := meadowNorms_separation hSurp
  exact ⟨⟨hSigGood, hSigBlock⟩, ⟨hSigBlock, hCap, rfl⟩, ⟨hRest.1, hRest.2.1, hRest.2.2⟩,
    ⟨hSep.1, hSep.2.2.1⟩,
    coupledMetaRevisableOfOcap cfg hRestoreOpen hSilent hFunded hWfGood hWfBlock hCap hCap⟩

/-- Two-cycle second-contestation witness on the SAME `coupledGuardProcess cfg`, surviving
intervening dynamic OCap rewiring `.m → .h` that breaks the stale static cut `qStaticCut0`. -/
theorem twoCycleSecondContestationWitness (cfg : CoupledConfig)
    (hInit : cfg.initGraph = qDecGraph0) (hSurp : cfg.cost < 2 * cfg.b)
    (hRestoreOpen : cfg.restoreNorm.blockB = false)
    (hSilent : HealthySilent cfg.dissentInp)
    (hFunded : BlockingFunded cfg.dissentInp cfg.portPolicy)
    (hCap : cfg.portPolicy.bond ≤ cfg.cap) :
    let P := coupledGuardProcess cfg
    let s0 := stateOf cfg meadowBlock
    let s1 := stateOf cfg (meadowSym cfg.b cfg.cost)
    let s2 : CoupledState := { s1 with graph := addDecEdgeQ s1.graph .m .h }
    let s3 : CoupledState := { s2 with norm := meadowBlockAlt }
    let s4 : CoupledState := { s2 with norm := meadowQuiet }
    P.step s0 (.bearerContest (meadowSym cfg.b cfg.cost)) s1 ∧
    P.step s1 (.ocapExternalAddEdge .m .h) s2 ∧
    P.step s2 (.policyDrift meadowBlockAlt) s3 ∧
    P.step s3 (.bearerContest meadowQuiet) s4 ∧
    (meadowBlockAlt ≠ meadowBlock ∧ meadowQuiet ≠ meadowSym cfg.b cfg.cost) ∧
    ¬ Closed (fun y x => s2.graph.graph.edge x y) qStaticCut0.shielded ∧
    (MeadowRestorationWitness cfg.b cfg.cost meadowBlock s1.norm ∧
      MeadowRestorationWitness cfg.b cfg.cost meadowBlockAlt s4.norm) ∧
    (¬ CanSustain (restrictMake (meadowMake cfg.b cfg.cost) (allowOfNorm s3.norm)) meadowKinds
        (fun p => p.1 = .inl true) ∧
      CanSustain (restrictMake (meadowMake cfg.b cfg.cost) (allowOfNorm s4.norm)) meadowKinds
        (fun p => p.1 = .inl true)) ∧
    SelfSustaining (meadowEnact cfg.b cfg.cost) (fun _ _ => meadowEnactable)
      (meadowSteady cfg.b) () s4.norm ∧
    MetaRevisable (buildCoupledSpec cfg).toMetaSystem (s4, s3) := by
  let s0 := stateOf cfg meadowBlock
  let s1 := stateOf cfg (meadowSym cfg.b cfg.cost)
  let s2 : CoupledState := { s1 with graph := addDecEdgeQ s1.graph .m .h }
  let s3 : CoupledState := { s2 with norm := meadowBlockAlt }
  let s4 : CoupledState := { s2 with norm := meadowQuiet }
  have hWf0 := coupledDynWellFormedOfQGraph0 s0 hInit
  have hWf1 := coupledDynWellFormedOfQGraph0 s1 hInit
  have hOcap12 : ocapNoPullStep (coupledDynCfg s1) (.externalAddEdge .m .h) (coupledDynCfg s2) :=
    ⟨trivial, trivial, fun h => h, fun h => h, rfl,
      fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩
  have hWf2 := ocapNoPullStepPreservesWellFormed (coupledDynCfg s1) (.externalAddEdge .m .h)
    (coupledDynCfg s2) hOcap12 hWf1
  have hSig0 := coupledSignal_eq_blockB_of_wellFormed cfg hSilent hFunded hWf0
  have hSig3 := coupledSignal_eq_blockB_of_wellFormed cfg hSilent hFunded (s := s3) hWf2
  have hRest1 := meadowUnblockRestores hSurp (ν₁ := meadowBlock) (ν₂ := meadowSym cfg.b cfg.cost) rfl rfl
  have hRest2 := meadowUnblockRestores hSurp (ν₁ := meadowBlockAlt) (ν₂ := meadowQuiet) rfl rfl
  have hSep := meadowNorms_separation hSurp
  exact ⟨⟨hSig0, hCap, rfl⟩, ⟨rfl, hOcap12⟩, ⟨fun h => Bool.noConfusion h, rfl⟩,
    ⟨hSig3, hCap, rfl⟩,
    ⟨fun h => Nat.noConfusion (congrArg MeadowNorm.kA h), fun h => hSep.2.2.2.2.2.2.1.2.2.1 h.symm⟩,
    fun hCl => hCl .h trivial .m (Or.inr ⟨rfl, rfl⟩),
    ⟨hRest1.1, hRest2.1⟩, ⟨hRest2.2.1, hRest2.2.2⟩, hSep.2.2.2.2.2.1,
    coupledMetaRevisableOfOcap cfg hRestoreOpen hSilent hFunded hWf2 hWf2 hCap hCap⟩

/-! ## 5. Dumb-Baseline Duals and Normative Underdetermination (`独 ⊭`) -/

/-- Stationary dumb-baseline guard with zero contestation port and zero bond overhead. -/
def staticGuardProcess : Process MeadowNorm MeadowNorm where
  step _ nextNorm t := t = nextNorm

def staticPortBond : Nat := 0

/-- In a stationary regime with no partner-blocking drift, `staticGuardProcess` matches every
policy transition and `CanSustain` outcome of `coupledGuardProcess cfg` with zero bond cost. -/
theorem dumbStaticGuardMatchesInStationaryRegime (cfg : CoupledConfig)
    (hSurp : cfg.cost < 2 * cfg.b) (hSilent : HealthySilent cfg.dissentInp)
    (norms : Nat → MeadowNorm) (hStationary : ∀ t, (norms t).blockB = false) :
    (∀ t, coupledSignal cfg (stateOf cfg (norms t)) = false) ∧
    (∀ t, (coupledGuardProcess cfg).step (stateOf cfg (norms t)) (.policyDrift (norms (t + 1)))
        (stateOf cfg (norms (t + 1))) ∧
      staticGuardProcess.step (norms t) (norms (t + 1)) (norms (t + 1)) ∧
      CanSustain (restrictMake (meadowMake cfg.b cfg.cost) (allowOfNorm (norms t))) meadowKinds
        (fun p => p.1 = .inl true)) ∧
    (staticPortBond ≤ cfg.portPolicy.bond ∧
      (0 < cfg.portPolicy.bond → staticPortBond < cfg.portPolicy.bond)) :=
  ⟨fun t => noisyContestSignal_of_zeroStrength _ _ _ _ _ _ (hSilent (norms t) (hStationary t)),
   fun t => ⟨⟨fun h => Bool.noConfusion ((hStationary t).symm.trans h), rfl⟩, rfl,
     (meadowUnblockRestores hSurp (ν₁ := meadowBlock) (ν₂ := norms t) rfl (hStationary t)).2.2⟩,
   ⟨Nat.zero_le _, id⟩⟩

/-- Descriptive coupled viability + meta-revisability law, independent of evaluative standpoint `v`. -/
def CoupledRevisableLaw (cfg : CoupledConfig) (ν : MeadowNorm) (_ : Bool) : Prop :=
  SelfSustaining (meadowEnact cfg.b cfg.cost) (fun _ _ => meadowEnactable) (meadowSteady cfg.b) () ν ∧
  MetaRevisable (buildCoupledSpec cfg).toMetaSystem (stateOf cfg ν, stateOf cfg meadowBlock)

/-- Even with an uncaptured, funded, `MetaRevisable` contestation port, `meadowAsym` survives
restoration, `SelfSustaining`, and `MetaRevisable`; coupled dynamics stays `Boundaries.ParamIndep`
and cannot derive symmetry or `Ought` without explicit `SurviveOught` / bearer-scope input. -/
theorem asymmetricExploitationSurvivesMetaRevision (cfg : CoupledConfig)
    (hInit : cfg.initGraph = qDecGraph0) (hSurp : cfg.cost < 2 * cfg.b)
    (hRestoreOpen : cfg.restoreNorm.blockB = false)
    (hSilent : HealthySilent cfg.dissentInp)
    (hFunded : BlockingFunded cfg.dissentInp cfg.portPolicy)
    (hCap : cfg.portPolicy.bond ≤ cfg.cap) :
    let νAsym := meadowAsym cfg.b cfg.cost
    let νSym := meadowSym cfg.b cfg.cost
    ((coupledGuardProcess cfg).step (stateOf cfg meadowBlock) (.bearerContest νAsym) (stateOf cfg νAsym) ∧
      MeadowRestorationWitness cfg.b cfg.cost meadowBlock νAsym ∧
      CanSustain (restrictMake (meadowMake cfg.b cfg.cost) (allowOfNorm νAsym)) meadowKinds
        (fun p => p.1 = .inl true) ∧
      SelfSustaining (meadowEnact cfg.b cfg.cost) (fun _ _ => meadowEnactable)
        (meadowSteady cfg.b) () νAsym ∧
      MetaRevisable (buildCoupledSpec cfg).toMetaSystem (stateOf cfg νAsym, stateOf cfg meadowBlock) ∧
      νAsym.kB = 0 ∧ νAsym.kA ≠ νAsym.kB) ∧
    (ParamIndep (CoupledRevisableLaw cfg) ∧
      ¬ (∀ ν v, CoupledRevisableLaw cfg ν v → v = true) ∧
      ¬ (∀ ν, SelfSustaining (meadowEnact cfg.b cfg.cost) (fun _ _ => meadowEnactable)
          (meadowSteady cfg.b) () ν ∧
        MetaRevisable (buildCoupledSpec cfg).toMetaSystem (stateOf cfg ν, stateOf cfg meadowBlock) →
          ν.kA = ν.kB) ∧
      ¬ (∀ ν, SelfSustaining (meadowEnact cfg.b cfg.cost) (fun _ _ => meadowEnactable)
          (meadowSteady cfg.b) () ν ∧
        MetaRevisable (buildCoupledSpec cfg).toMetaSystem (stateOf cfg ν, stateOf cfg meadowBlock) →
          0 < ν.kB) ∧
      CoupledRevisableLaw cfg νSym true ∧ CoupledRevisableLaw cfg νAsym false) ∧
    ((∀ Ought : Unit → MeadowNorm → Prop,
        (∀ ν, Ought () ν → SelfSustaining (meadowEnact cfg.b cfg.cost) (fun _ _ => meadowEnactable)
          (meadowSteady cfg.b) () ν) → ¬ Ought () meadowBlock) ∧
      ∃ Ought : Unit → MeadowNorm → Prop,
        Ought () meadowBlock ∧
        ¬ SelfSustaining (meadowEnact cfg.b cfg.cost) (fun _ _ => meadowEnactable)
          (meadowSteady cfg.b) () meadowBlock) := by
  let νAsym := meadowAsym cfg.b cfg.cost
  let νSym := meadowSym cfg.b cfg.cost
  have hWfAsym := coupledDynWellFormedOfQGraph0 (stateOf cfg νAsym) hInit
  have hWfSym := coupledDynWellFormedOfQGraph0 (stateOf cfg νSym) hInit
  have hWfBlk := coupledDynWellFormedOfQGraph0 (stateOf cfg meadowBlock) hInit
  have hSigBlk := coupledSignal_eq_blockB_of_wellFormed cfg hSilent hFunded hWfBlk
  have hRestAsym := meadowUnblockRestores hSurp (ν₁ := meadowBlock) (ν₂ := νAsym) rfl rfl
  have hSep := meadowNorms_separation hSurp
  have hMetaAsym := coupledMetaRevisableOfOcap cfg hRestoreOpen hSilent hFunded
    (p₀ := (stateOf cfg νAsym, stateOf cfg meadowBlock)) hWfAsym hWfBlk hCap hCap
  have hMetaSym := coupledMetaRevisableOfOcap cfg hRestoreOpen hSilent hFunded
    (p₀ := (stateOf cfg νSym, stateOf cfg meadowBlock)) hWfSym hWfBlk hCap hCap
  have hLawSym : CoupledRevisableLaw cfg νSym true := ⟨hSep.2.2.1, hMetaSym⟩
  have hLawAsym : CoupledRevisableLaw cfg νAsym false := ⟨hSep.2.2.2.1, hMetaAsym⟩
  have hInd : ParamIndep (CoupledRevisableLaw cfg) := fun _ _ _ h => h
  have hAsymNe : νAsym.kA ≠ νAsym.kB := fun hEq =>
    hSep.2.2.2.2.2.2.1.2.2.2.2.1 (congrArg (fun x => MeadowNorm.mk false x 0) hEq)
  have hMetaOught := metaOughtRequiresSurviveOught (meadowEnact cfg.b cfg.cost)
    (fun _ _ => meadowEnactable) (meadowSteady cfg.b) () meadowBlock
  exact ⟨⟨⟨hSigBlk, hCap, rfl⟩, hRestAsym.1, hRestAsym.2.2, hSep.2.2.2.1, hMetaAsym, rfl, hAsymNe⟩,
    ⟨hInd, hInd.cannotEntail (Target := fun v => v = true) hLawSym (v₀ := false) Bool.noConfusion,
     fun hAll => hAsymNe (hAll νAsym ⟨hSep.2.2.2.1, hMetaAsym⟩),
     fun hAll => Nat.lt_irrefl 0 (hAll νAsym ⟨hSep.2.2.2.1, hMetaAsym⟩),
     hLawSym, hLawAsym⟩,
    ⟨fun Ought hSurv => hMetaOught.1 Ought hSurv hSep.1, hMetaOught.2 hSep.1⟩⟩

/-- Concrete non-vacuity witness showing all premises of the coupled theorems hold simultaneously. -/
def concreteCoupledConfig : CoupledConfig where
  b := 2
  cost := 1
  initGraph := qDecGraph0
  portPolicy := { strengthThreshold := 1, bond := 1 }
  dissentInp :=
    { rawStrength := fun ν => if ν.blockB then 1 else 0
      payerCap := fun _ => 1 }
  cap := 1
  allowance := 0
  restoreNorm := meadowSym 2 1

theorem concreteCoupledConfig_admissible :
    concreteCoupledConfig.initGraph = qDecGraph0 ∧
    concreteCoupledConfig.cost < 2 * concreteCoupledConfig.b ∧
    concreteCoupledConfig.restoreNorm.blockB = false ∧
    HealthySilent concreteCoupledConfig.dissentInp ∧
    BlockingFunded concreteCoupledConfig.dissentInp concreteCoupledConfig.portPolicy ∧
    concreteCoupledConfig.portPolicy.bond ≤ concreteCoupledConfig.cap ∧
    0 < concreteCoupledConfig.portPolicy.bond :=
  ⟨rfl, by decide, rfl,
   fun ν h => by change (if ν.blockB then 1 else 0) = 0; rw [h]; rfl,
   fun ν h => by
     change 0 < (if ν.blockB then 1 else 0) ∧ 1 ≤ (if ν.blockB then 1 else 0) ∧ 1 ≤ 1
     rw [h]; exact ⟨by decide, by decide, by decide⟩,
   Nat.le_refl 1, Nat.succ_pos 0⟩

end Dao.Alignment.Theory.MutualNourishmentRevision
