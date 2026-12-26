import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Dissipation.TimeEnvelope
import Dao.Core.Kernel.Handoff
import Dao.Core.Communication.SerialStream
import Dao.Core.Communication.CrossModelTransfer

/-!
# Nondeterministic, Noisy, and Deadline-Bounded 1D Serial Sync

**Main theorem.** `relSyncedOnIffJointBeliefReset`: two nondeterministic peers synchronize over a word iff there is a shared target to which both belief sets reset without dead branches.

Lift of
1D serial synchronization (`Dao.Core.Communication.SerialStream`) to nondeterministic, locally noisy,
deadline-bounded domains and pre-decision probe exposure:

1. **Nondeterministic Bounded-Domain Sync (`RelSyncedOn` ↔ joint `NonVacResetsOn` / belief-set `BeliefResetsOn`):**
   - Replaces deterministic `foldl` + global `∀ s` reset with relational `Process` trajectories
     on an inhabited reachable subdomain `Ad`, guarded along every reachable branching prefix
     (`AllPrefixesSafeAndEnabled`), recovering `SerialStream.syncedIffJointReset` as an exact
     deterministic special case and refuting dead-branch vacuous sync (`nondetDeadBranchRefutesNonVacReset`)
     and global-failure/bounded-domain-success splits (`boundedDomainSyncsWhenGlobalFails`).
2. **Local Observation Noise (Exact Quotient Collapse vs Non-Transitive Tolerance Cover):**
   - Characterizes exact quotient synchronization under set-valued observation noise (`NoisyQuotientSyncedOn`),
     proves impossibility under irreducible point noise (`irreducibleNoiseRefutesExactSync`),
     and proves an exact cover equivalence for non-transitive compatibility tolerances
     (`noisyCompatSyncedIffCompatibleCover`) alongside a sharp `NatNear 1` witness.
3. **Deadline & Action-Reserve Bounded Synchronization (`TimeEnvelope.timedProcess`):**
   - Proves exact step-length + reserve arithmetic bounds (`t₀ + ws.length + reserve ≤ deadline`)
     for both single-agent `NonVacResetsOn` and two-agent `RelSyncedOn`.
4. **Pre-Decision Probe Exposure & Timely Conflict Resolution (`Handoff` + `Observation.Response`):**
   - Separates **exposure** (`ProbeCertifiesSplit ↔ Handoff.Common ∧ DisjointReportSupport`) from
     **timely resolution** (`PreCutProbeResolves ↔ Handoff.Common ∧ probeSafe ∧ Response.Shared`),
     proves noisy-conflict / deadline-breach obstructions (`preCutProbeConflictObstruction`),
     regime separation synthesis, and `Handoff.Covers` transfer (`handoffCoversTransfersPostRecoverable`).
5. **Three Sharp End-to-End Concrete Witnesses:**
   - Noisy pre-cut probe rescuing a surface-synced hidden conflict within deadline;
   - Overlapping observation noise destroying both split certification and resolution;
   - Crisp exposure arriving too late for remaining action reserve ("exposed yet unrecoverable").
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.Communication.NondetSerialSync

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Dissipation.TimeEnvelope
open Dao.Core.Kernel.Handoff
open Dao.Core.Communication.SerialStream
open Dao.Core.Communication.CrossModelTransfer

universe u v w z

section BoundedNondetSync

/-- Every safe-and-enabled prefix witness implies `guard` at its starting state. -/
theorem allPrefixesImpliesGuard {S : Type u} {W : Type v}
    {P : Process S W} {guard : S → Prop} {s : S} :
    ∀ {ws : List W}, AllPrefixesSafeAndEnabled P guard s ws → guard s
  | [], h => h
  | _ :: _, h => h.1

/-- Every terminal state reached along an `AllPrefixesSafeAndEnabled` witness satisfies `guard`. -/
theorem allPrefixesTraceGuard {S : Type u} {W : Type v}
    {P : Process S W} {guard : S → Prop} :
    ∀ {ws : List W} {s t : S},
      AllPrefixesSafeAndEnabled P guard s ws → Trace P s ws t → guard t
  | [], s, t, hSafe, hTr => by
    have hEq : s = t := (traceNilIff (P := P)).mp hTr
    subst t
    exact hSafe
  | _ :: ws, s, t, hSafe, hTr => by
    obtain ⟨m, hStep, hRest⟩ := (traceConsIff (P := P)).mp hTr
    exact allPrefixesTraceGuard (ws := ws) (hSafe.2.2 m hStep) hRest

/-- Two nondeterministic processes synchronize non-vacuously along word `ws` on bounded admissible
subdomains `Ad₁`, `Ad₂` within safety guards `guard₁`, `guard₂` iff all branching paths stay
enabled and inside the guards and all terminal readouts agree across both sides. -/
def RelSyncedOn {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (Ad₁ : S₁ → Prop) (Ad₂ : S₂ → Prop)
    (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (ws : List W) : Prop :=
  (∃ s₁, Ad₁ s₁) ∧
  (∃ s₂, Ad₂ s₂) ∧
  (∀ s₁, Ad₁ s₁ → AllPrefixesSafeAndEnabled P₁ guard₁ s₁ ws) ∧
  (∀ s₂, Ad₂ s₂ → AllPrefixesSafeAndEnabled P₂ guard₂ s₂ ws) ∧
  ∀ s₁ t₁ s₂ t₂, Ad₁ s₁ → Trace P₁ s₁ ws t₁ → Ad₂ s₂ → Trace P₂ s₂ ws t₂ → q₁ t₁ = q₂ t₂

/-- One-step post-image of a belief set `B : S → Prop` under token `w`. -/
def postStep {S : Type u} {W : Type v} (P : Process S W) (B : S → Prop) (w : W) : S → Prop :=
  fun t => ∃ s, B s ∧ P.step s w t

/-- Word-level post-image of a belief set `B : S → Prop` folded along `ws`. -/
def postWord {S : Type u} {W : Type v} (P : Process S W) (B : S → Prop) : List W → (S → Prop)
  | [] => B
  | w :: ws => postWord P (postStep P B w) ws

/-- Belief-set form of all-prefix safety and step-enabledness along `ws`. -/
def BeliefAllPrefixesSafeAndEnabled {S : Type u} {W : Type v}
    (P : Process S W) (guard : S → Prop) : (S → Prop) → List W → Prop
  | B, [] => ∀ s, B s → guard s
  | B, w :: ws =>
    (∀ s, B s → guard s ∧ Enabled P s w) ∧
    BeliefAllPrefixesSafeAndEnabled P guard (postStep P B w) ws

/-- Contractive reset formulated directly at belief-set level. -/
def BeliefResetsOn {S : Type u} {W : Type v} {Z : Type w}
    (P : Process S W) (B : S → Prop) (guard : S → Prop) (q : S → Z)
    (ws : List W) (z : Z) : Prop :=
  (∃ s, B s) ∧
  BeliefAllPrefixesSafeAndEnabled P guard B ws ∧
  ∀ t, postWord P B ws t → q t = z

/-- Lift a deterministic single-step function `step : S → W → S` to a relational `Process`. -/
def detProcess {S : Type u} {W : Type v} (step : S → W → S) : Process S W where
  step s w t := t = step s w

/-- **Theorem 1 (`relSyncedOnIffJointNonVacReset`):**
Bounded nondeterministic synchronization on `ws` holds iff there exists a common readout `z`
to which both sides non-vacuously reset along every reachable branching prefix of `ws`. -/
theorem relSyncedOnIffJointNonVacReset {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (Ad₁ : S₁ → Prop) (Ad₂ : S₂ → Prop)
    (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (ws : List W) :
    RelSyncedOn P₁ P₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ ws ↔
      ∃ z, NonVacResetsOn P₁ Ad₁ guard₁ q₁ ws z ∧ NonVacResetsOn P₂ Ad₂ guard₂ q₂ ws z := by
  constructor
  · rintro ⟨⟨s₁₀, hs₁₀⟩, ⟨s₂₀, hs₂₀⟩, hPref₁, hPref₂, hEq⟩
    obtain ⟨t₁₀, hTr₁₀, _⟩ := allPrefixesProducesWitness P₁ guard₁ ws s₁₀ (hPref₁ s₁₀ hs₁₀)
    obtain ⟨t₂₀, hTr₂₀, _⟩ := allPrefixesProducesWitness P₂ guard₂ ws s₂₀ (hPref₂ s₂₀ hs₂₀)
    refine ⟨q₁ t₁₀, ?_, ?_⟩
    · refine ⟨⟨s₁₀, hs₁₀⟩, fun s₁ hs₁ => ?_⟩
      have hPs := hPref₁ s₁ hs₁
      refine ⟨allPrefixesImpliesGuard hPs, hPs, fun t₁ hTr₁ => ?_⟩
      exact (hEq s₁ t₁ s₂₀ t₂₀ hs₁ hTr₁ hs₂₀ hTr₂₀).trans
        (hEq s₁₀ t₁₀ s₂₀ t₂₀ hs₁₀ hTr₁₀ hs₂₀ hTr₂₀).symm
    · refine ⟨⟨s₂₀, hs₂₀⟩, fun s₂ hs₂ => ?_⟩
      have hPs := hPref₂ s₂ hs₂
      refine ⟨allPrefixesImpliesGuard hPs, hPs, fun t₂ hTr₂ => ?_⟩
      exact (hEq s₁₀ t₁₀ s₂ t₂ hs₁₀ hTr₁₀ hs₂ hTr₂).symm
  · rintro ⟨z, ⟨hInh₁, hReset₁⟩, ⟨hInh₂, hReset₂⟩⟩
    refine ⟨hInh₁, hInh₂, ?_, ?_, ?_⟩
    · intro s₁ hs₁
      exact (hReset₁ s₁ hs₁).2.1
    · intro s₂ hs₂
      exact (hReset₂ s₂ hs₂).2.1
    · intro s₁ t₁ s₂ t₂ hs₁ hTr₁ hs₂ hTr₂
      exact ((hReset₁ s₁ hs₁).2.2 t₁ hTr₁).trans ((hReset₂ s₂ hs₂).2.2 t₂ hTr₂).symm

/-- **Theorem 2 (`postWordIffExistsTrace`):**
A state lies in the belief-set post-image `postWord P B ws` iff it is reachable along a `ws`-trace
from some state in `B`. -/
theorem postWordIffExistsTrace {S : Type u} {W : Type v}
    (P : Process S W) :
    ∀ (ws : List W) (B : S → Prop) (t : S),
      postWord P B ws t ↔ ∃ s, B s ∧ Trace P s ws t
  | [], B, t => by
    constructor
    · intro ht
      exact ⟨t, ht, Trace.nil t⟩
    · rintro ⟨s, hs, hTr⟩
      have hEq : s = t := (traceNilIff (P := P)).mp hTr
      subst t
      exact hs
  | w :: ws, B, t => by
    constructor
    · intro hPost
      obtain ⟨m, ⟨s, hs, hStep⟩, hRest⟩ := (postWordIffExistsTrace P ws (postStep P B w) t).mp hPost
      exact ⟨s, hs, Trace.cons hStep hRest⟩
    · rintro ⟨s, hs, hTr⟩
      obtain ⟨m, hStep, hRest⟩ := (traceConsIff (P := P)).mp hTr
      exact (postWordIffExistsTrace P ws (postStep P B w) t).mpr ⟨m, ⟨s, hs, hStep⟩, hRest⟩

/-- **Theorem 3 (`beliefAllPrefixesIffPointwise`):**
Belief-set prefix safety/enabledness along `ws` is equivalent to pointwise `AllPrefixesSafeAndEnabled`. -/
theorem beliefAllPrefixesIffPointwise {S : Type u} {W : Type v}
    (P : Process S W) (guard : S → Prop) :
    ∀ (ws : List W) (B : S → Prop),
      BeliefAllPrefixesSafeAndEnabled P guard B ws ↔
        ∀ s, B s → AllPrefixesSafeAndEnabled P guard s ws
  | [], _ => Iff.rfl
  | w :: ws, B => by
    constructor
    · rintro ⟨hHead, hTail⟩ s hs
      have hPt := hHead s hs
      have hNext := (beliefAllPrefixesIffPointwise P guard ws (postStep P B w)).mp hTail
      exact ⟨hPt.1, hPt.2, fun t hStep => hNext t ⟨s, hs, hStep⟩⟩
    · intro hAll
      refine ⟨fun s hs => ?_, ?_⟩
      · have hS := hAll s hs
        exact ⟨hS.1, hS.2.1⟩
      · refine (beliefAllPrefixesIffPointwise P guard ws (postStep P B w)).mpr ?_
        rintro t ⟨s, hs, hStep⟩
        exact (hAll s hs).2.2 t hStep

/-- **Theorem 4 (`beliefResetsOnIffNonVacResetsOn`):**
Belief-set reset `BeliefResetsOn` is strictly equivalent to state-wise `NonVacResetsOn`. -/
theorem beliefResetsOnIffNonVacResetsOn {S : Type u} {W : Type v} {Z : Type w}
    (P : Process S W) (B : S → Prop) (guard : S → Prop) (q : S → Z) (ws : List W) (z : Z) :
    BeliefResetsOn P B guard q ws z ↔ NonVacResetsOn P B guard q ws z := by
  constructor
  · rintro ⟨hInh, hBelPref, hRead⟩
    have hPref := (beliefAllPrefixesIffPointwise P guard ws B).mp hBelPref
    refine ⟨hInh, fun s hs => ?_⟩
    have hPs := hPref s hs
    exact ⟨allPrefixesImpliesGuard hPs, hPs, fun t hTr =>
      hRead t ((postWordIffExistsTrace P ws B t).mpr ⟨s, hs, hTr⟩)⟩
  · rintro ⟨hInh, hAll⟩
    refine ⟨hInh, ?_, ?_⟩
    · exact (beliefAllPrefixesIffPointwise P guard ws B).mpr fun s hs => (hAll s hs).2.1
    · intro t hPost
      obtain ⟨s, hs, hTr⟩ := (postWordIffExistsTrace P ws B t).mp hPost
      exact (hAll s hs).2.2 t hTr

/-- **Theorem 5 (`relSyncedOnIffJointBeliefReset`):**
Synchronization on belief sets `B₁`, `B₂` holds iff there exists a common target value `z` such that
both belief sets contract to `z` via `BeliefResetsOn`. -/
theorem relSyncedOnIffJointBeliefReset {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (B₁ : S₁ → Prop) (B₂ : S₂ → Prop)
    (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (ws : List W) :
    RelSyncedOn P₁ P₂ B₁ B₂ guard₁ guard₂ q₁ q₂ ws ↔
      ∃ z, BeliefResetsOn P₁ B₁ guard₁ q₁ ws z ∧ BeliefResetsOn P₂ B₂ guard₂ q₂ ws z := by
  constructor
  · intro hSync
    obtain ⟨z, hR₁, hR₂⟩ := (relSyncedOnIffJointNonVacReset P₁ P₂ B₁ B₂ guard₁ guard₂ q₁ q₂ ws).mp hSync
    exact ⟨z, (beliefResetsOnIffNonVacResetsOn P₁ B₁ guard₁ q₁ ws z).mpr hR₁,
      (beliefResetsOnIffNonVacResetsOn P₂ B₂ guard₂ q₂ ws z).mpr hR₂⟩
  · rintro ⟨z, hB₁, hB₂⟩
    exact (relSyncedOnIffJointNonVacReset P₁ P₂ B₁ B₂ guard₁ guard₂ q₁ q₂ ws).mpr
      ⟨z, (beliefResetsOnIffNonVacResetsOn P₁ B₁ guard₁ q₁ ws z).mp hB₁,
        (beliefResetsOnIffNonVacResetsOn P₂ B₂ guard₂ q₂ ws z).mp hB₂⟩

/-- **Theorem 6 (`detTraceIffFoldl`):**
Execution traces of `detProcess step` correspond identically to `List.foldl step`. -/
theorem detTraceIffFoldl {S : Type u} {W : Type v} (step : S → W → S) :
    ∀ (ws : List W) (s t : S), Trace (detProcess step) s ws t ↔ t = ws.foldl step s
  | [], s, t => by
    constructor
    · intro hTr
      exact ((traceNilIff (P := detProcess step)).mp hTr).symm
    · intro hEq
      subst t
      exact Trace.nil s
  | w :: ws, s, t => by
    constructor
    · intro hTr
      obtain ⟨m, hStep, hRest⟩ := (traceConsIff (P := detProcess step)).mp hTr
      have hm : m = step s w := hStep
      have ht := (detTraceIffFoldl step ws m t).mp hRest
      subst m
      exact ht
    · intro hEq
      exact Trace.cons rfl ((detTraceIffFoldl step ws (step s w) t).mpr hEq)

private theorem detAllPrefixesTrue {S : Type u} {W : Type v} (step : S → W → S) :
    ∀ (ws : List W) (s : S), AllPrefixesSafeAndEnabled (detProcess step) (fun _ => True) s ws
  | [], _ => trivial
  | w :: ws, s => ⟨trivial, ⟨step s w, rfl⟩, fun _ _ => detAllPrefixesTrue step ws _⟩

/-- **Theorem 7 (`detNonVacResetsOnIffResetsOn`):**
On deterministic `detProcess step` with universal domain and trivial guard, `NonVacResetsOn`
collapses identically to `SerialStream.ResetsOn`. -/
theorem detNonVacResetsOnIffResetsOn {S : Type u} {W : Type v} {Z : Type w}
    (s₀ : S) (step : S → W → S) (q : S → Z) (ws : List W) (z : Z) :
    NonVacResetsOn (detProcess step) (fun _ => True) (fun _ => True) q ws z ↔
      ResetsOn step q ws z := by
  constructor
  · rintro ⟨_, hAll⟩ s
    have hTr : Trace (detProcess step) s ws (ws.foldl step s) :=
      (detTraceIffFoldl step ws s (ws.foldl step s)).mpr rfl
    exact (hAll s trivial).2.2 (ws.foldl step s) hTr
  · intro hRes
    refine ⟨⟨s₀, trivial⟩, fun s _ => ⟨trivial, detAllPrefixesTrue step ws s, fun t hTr => ?_⟩⟩
    have hEq := (detTraceIffFoldl step ws s t).mp hTr
    subst t
    exact hRes s

/-- **Theorem 8 (`detRelSyncedOnIffSynced`):**
On deterministic processes with universal domain and trivial guards, `RelSyncedOn` collapses
identically to `SerialStream.Synced`, making `SerialStream.syncedIffJointReset` an exact special case. -/
theorem detRelSyncedOnIffSynced {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    (s₁₀ : S₁) (s₂₀ : S₂) (step₁ : S₁ → W → S₁) (step₂ : S₂ → W → S₂)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (ws : List W) :
    RelSyncedOn (detProcess step₁) (detProcess step₂)
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) q₁ q₂ ws ↔
      Synced step₁ step₂ q₁ q₂ ws := by
  constructor
  · intro hRel s₁ s₂
    exact hRel.2.2.2.2 s₁ (ws.foldl step₁ s₁) s₂ (ws.foldl step₂ s₂) trivial
      ((detTraceIffFoldl step₁ ws s₁ (ws.foldl step₁ s₁)).mpr rfl) trivial
      ((detTraceIffFoldl step₂ ws s₂ (ws.foldl step₂ s₂)).mpr rfl)
  · intro hSync
    refine ⟨⟨s₁₀, trivial⟩, ⟨s₂₀, trivial⟩, fun s₁ _ => detAllPrefixesTrue step₁ ws s₁,
      fun s₂ _ => detAllPrefixesTrue step₂ ws s₂, fun s₁ t₁ s₂ t₂ _ hTr₁ _ hTr₂ => ?_⟩
    have h1 := (detTraceIffFoldl step₁ ws s₁ t₁).mp hTr₁
    have h2 := (detTraceIffFoldl step₂ ws s₂ t₂).mp hTr₂
    subst t₁
    subst t₂
    exact hSync s₁ s₂

private theorem adSurjTrace {S : Type u} {W : Type v}
    (P : Process S W) (Ad : S → Prop)
    (hSurj : ∀ w t, Ad t → ∃ s, Ad s ∧ P.step s w t) :
    ∀ (ws : List W) (t : S), Ad t → ∃ s, Ad s ∧ Trace P s ws t
  | [], t, ht => ⟨t, ht, Trace.nil t⟩
  | w :: ws, t, ht => by
    obtain ⟨m, hm, hRest⟩ := adSurjTrace P Ad hSurj ws t ht
    obtain ⟨s, hs, hStep⟩ := hSurj w m hm
    exact ⟨s, hs, Trace.cons hStep hRest⟩

/-- **Theorem 9 (`adSurjectiveProcessNeverRelSyncs`):**
Any nondeterministic process that is surjective onto a readout-separating subset of `Ad₁`
can never synchronize under any finite word `ws`. -/
theorem adSurjectiveProcessNeverRelSyncs {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (Ad₁ : S₁ → Prop) (Ad₂ : S₂ → Prop)
    (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z)
    (hSurj : ∀ w t, Ad₁ t → ∃ s, Ad₁ s ∧ P₁.step s w t)
    (hSep : ∃ a b, Ad₁ a ∧ Ad₁ b ∧ q₁ a ≠ q₁ b) :
    ∀ ws, ¬ RelSyncedOn P₁ P₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ ws := by
  intro ws hSync
  obtain ⟨z, ⟨_, hReset⟩, _⟩ :=
    (relSyncedOnIffJointNonVacReset P₁ P₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ ws).mp hSync
  obtain ⟨a, b, ha, hb, hab⟩ := hSep
  obtain ⟨sa, hsa, hTra⟩ := adSurjTrace P₁ Ad₁ hSurj ws a ha
  obtain ⟨sb, hsb, hTrb⟩ := adSurjTrace P₁ Ad₁ hSurj ws b hb
  have hqa : q₁ a = z := (hReset sa hsa).2.2 a hTra
  have hqb : q₁ b = z := (hReset sb hsb).2.2 b hTrb
  exact hab (hqa.trans hqb.symm)

/-- Concrete nondeterministic 4-state process where token `false` (`a`) branches to `1` (live)
and `2` (dead), while token `true` (`b`) only steps from `1` to `3`. -/
def deadBranchProc : Process Nat Bool where
  step s w t := (s = 0 ∧ w = false ∧ t = 1) ∨ (s = 0 ∧ w = false ∧ t = 2) ∨ (s = 1 ∧ w = true ∧ t = 3)

private def isThree (n : Nat) : Bool :=
  match n with
  | 3 => true
  | _ => false

/-- **Theorem 10 (`nondetDeadBranchRefutesNonVacReset`):**
Sharp witness resolving the V3 `21#L124` defect: `deadBranchProc` has a successful `[false, true]`
trace ending at `3` and every complete `[false, true]` trace reads `true`, yet `NonVacResetsOn`
strictly rejects it because the intermediate reachable state `2` is dead under `true`. -/
theorem nondetDeadBranchRefutesNonVacReset :
    (∃ t, Trace deadBranchProc 0 [false, true] t ∧ isThree t = true) ∧
    (∀ t, Trace deadBranchProc 0 [false, true] t → isThree t = true) ∧
    ¬ NonVacResetsOn deadBranchProc (fun s => s = 0) (fun _ => True) isThree [false, true] true := by
  refine ⟨⟨3, Trace.cons (Or.inl ⟨rfl, rfl, rfl⟩) (Trace.cons (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (Trace.nil 3)), rfl⟩,
    ?_, ?_⟩
  · intro t hTr
    obtain ⟨m, hStep₁, hRest⟩ := (traceConsIff (P := deadBranchProc)).mp hTr
    obtain ⟨u, hStep₂, hNil⟩ := (traceConsIff (P := deadBranchProc)).mp hRest
    have hu : u = t := (traceNilIff (P := deadBranchProc)).mp hNil
    subst u
    rcases hStep₁ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨hZeroOne, _, _⟩
    · rcases hStep₂ with ⟨h10, _, _⟩ | ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
      · exact Nat.noConfusion h10
      · exact Nat.noConfusion h10
      · rfl
    · rcases hStep₂ with ⟨h20, _, _⟩ | ⟨h20, _, _⟩ | ⟨h21, _, _⟩
      · exact Nat.noConfusion h20
      · exact Nat.noConfusion h20
      · exact Nat.noConfusion (Nat.succ.inj h21)
    · exact Nat.noConfusion hZeroOne
  · rintro ⟨_, hAll⟩
    have hPref := (hAll 0 rfl).2.1
    obtain ⟨t, hDead⟩ := (hPref.2.2 2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).2.1
    rcases hDead with ⟨h20, _, _⟩ | ⟨h20, _, _⟩ | ⟨h21, _, _⟩
    · exact Nat.noConfusion h20
    · exact Nat.noConfusion h20
    · exact Nat.noConfusion (Nat.succ.inj h21)

/-- Deterministic transition collapsing `{0, 1}` to `0` while keeping every `n + 2` fixed. -/
def boundedSyncStep (s : Nat) (_ : Unit) : Nat :=
  match s with
  | 0 => 0
  | 1 => 0
  | n + 2 => n + 2

private theorem foldlBoundedZero : ∀ ws : List Unit, ws.foldl boundedSyncStep 0 = 0
  | [] => rfl
  | _ :: ws => foldlBoundedZero ws

private theorem foldlBoundedTwo : ∀ ws : List Unit, ws.foldl boundedSyncStep 2 = 2
  | [] => rfl
  | _ :: ws => foldlBoundedTwo ws

/-- **Theorem 11 (`boundedDomainSyncsWhenGlobalFails`):**
Global deterministic sync fails for EVERY word `ws : List Unit` (`¬ Synced`), yet restricting to the
reachable subdomain `Ad s := s = 0 ∨ s = 1` succeeds via `RelSyncedOn` in one step. -/
theorem boundedDomainSyncsWhenGlobalFails :
    (∀ ws : List Unit, ¬ Synced boundedSyncStep boundedSyncStep id id ws) ∧
    RelSyncedOn (detProcess boundedSyncStep) (detProcess boundedSyncStep)
      (fun s => s = 0 ∨ s = 1) (fun s => s = 0 ∨ s = 1)
      (fun _ => True) (fun _ => True) id id [()] := by
  refine ⟨fun ws hSync => ?_, ⟨0, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩,
    fun s _ => detAllPrefixesTrue boundedSyncStep [()] s,
    fun s _ => detAllPrefixesTrue boundedSyncStep [()] s,
    fun s₁ t₁ s₂ t₂ hs₁ hTr₁ hs₂ hTr₂ => ?_⟩
  · have hEq := hSync 0 2
    have h02 : (0 : Nat) = 2 := (foldlBoundedZero ws).symm.trans (hEq.trans (foldlBoundedTwo ws))
    exact Nat.noConfusion h02
  · have ht₁ := (detTraceIffFoldl boundedSyncStep [()] s₁ t₁).mp hTr₁
    have ht₂ := (detTraceIffFoldl boundedSyncStep [()] s₂ t₂).mp hTr₂
    subst t₁
    subst t₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rfl

end BoundedNondetSync

section ObservationNoiseSync

/-- Sensor relation `obs : S → O → Prop` emits at least one observation at every guarded state. -/
def ObsTotalOn {S : Type u} {O : Type v} (guard : S → Prop) (obs : S → O → Prop) : Prop :=
  ∀ s, guard s → ∃ o, obs s o

/-- Noisy non-vacuous quotient reset: all reachable `ws`-terminal states yield decoded observation `z`. -/
def NoisyResetsOn {S : Type u} {W : Type v} {O : Type w} {Z : Type z}
    (P : Process S W) (Ad : S → Prop) (guard : S → Prop) (obs : S → O → Prop)
    (dec : O → Z) (ws : List W) (z : Z) : Prop :=
  (∃ s, Ad s) ∧
  (∀ s, Ad s → AllPrefixesSafeAndEnabled P guard s ws) ∧
  ∀ s t o, Ad s → Trace P s ws t → obs t o → dec o = z

/-- Exact quotient sync under set-valued local observation noise `obs₁`, `obs₂`. -/
def NoisyQuotientSyncedOn {S₁ : Type u} {S₂ : Type v} {W O₁ O₂ Z : Type w}
    (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (Ad₁ : S₁ → Prop) (guard₁ : S₁ → Prop)
    (Ad₂ : S₂ → Prop) (guard₂ : S₂ → Prop)
    (obs₁ : S₁ → O₁ → Prop) (obs₂ : S₂ → O₂ → Prop)
    (dec₁ : O₁ → Z) (dec₂ : O₂ → Z) (ws : List W) : Prop :=
  (∃ s₁, Ad₁ s₁) ∧
  (∃ s₂, Ad₂ s₂) ∧
  (∀ s₁, Ad₁ s₁ → AllPrefixesSafeAndEnabled P₁ guard₁ s₁ ws) ∧
  (∀ s₂, Ad₂ s₂ → AllPrefixesSafeAndEnabled P₂ guard₂ s₂ ws) ∧
  ∀ s₁ t₁ o₁ s₂ t₂ o₂,
    Ad₁ s₁ → Trace P₁ s₁ ws t₁ → obs₁ t₁ o₁ →
    Ad₂ s₂ → Trace P₂ s₂ ws t₂ → obs₂ t₂ o₂ →
    dec₁ o₁ = dec₂ o₂

/-- **Theorem 12 (`noisyQuotientSyncedIffJointReset`):**
Under total noisy sensors, exact noisy quotient synchronization holds iff both sides collapse to
a common deterministic decoded readout `z` across all noise realizations. -/
theorem noisyQuotientSyncedIffJointReset {S₁ : Type u} {S₂ : Type v} {W O₁ O₂ Z : Type w}
    (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (Ad₁ : S₁ → Prop) (guard₁ : S₁ → Prop)
    (Ad₂ : S₂ → Prop) (guard₂ : S₂ → Prop)
    (obs₁ : S₁ → O₁ → Prop) (obs₂ : S₂ → O₂ → Prop)
    (hTot₁ : ObsTotalOn guard₁ obs₁) (hTot₂ : ObsTotalOn guard₂ obs₂)
    (dec₁ : O₁ → Z) (dec₂ : O₂ → Z) (ws : List W) :
    NoisyQuotientSyncedOn P₁ P₂ Ad₁ guard₁ Ad₂ guard₂ obs₁ obs₂ dec₁ dec₂ ws ↔
      ∃ z, NoisyResetsOn P₁ Ad₁ guard₁ obs₁ dec₁ ws z ∧
           NoisyResetsOn P₂ Ad₂ guard₂ obs₂ dec₂ ws z := by
  constructor
  · rintro ⟨⟨s₁₀, hs₁₀⟩, ⟨s₂₀, hs₂₀⟩, hPref₁, hPref₂, hEq⟩
    obtain ⟨t₁₀, hTr₁₀, hG₁₀⟩ := allPrefixesProducesWitness P₁ guard₁ ws s₁₀ (hPref₁ s₁₀ hs₁₀)
    obtain ⟨t₂₀, hTr₂₀, hG₂₀⟩ := allPrefixesProducesWitness P₂ guard₂ ws s₂₀ (hPref₂ s₂₀ hs₂₀)
    obtain ⟨o₁₀, ho₁₀⟩ := hTot₁ t₁₀ hG₁₀
    obtain ⟨o₂₀, ho₂₀⟩ := hTot₂ t₂₀ hG₂₀
    refine ⟨dec₁ o₁₀, ⟨⟨s₁₀, hs₁₀⟩, hPref₁, fun s₁ t₁ o₁ hs₁ hTr₁ ho₁ => ?_⟩,
      ⟨⟨s₂₀, hs₂₀⟩, hPref₂, fun s₂ t₂ o₂ hs₂ hTr₂ ho₂ => ?_⟩⟩
    · exact (hEq s₁ t₁ o₁ s₂₀ t₂₀ o₂₀ hs₁ hTr₁ ho₁ hs₂₀ hTr₂₀ ho₂₀).trans
        (hEq s₁₀ t₁₀ o₁₀ s₂₀ t₂₀ o₂₀ hs₁₀ hTr₁₀ ho₁₀ hs₂₀ hTr₂₀ ho₂₀).symm
    · exact (hEq s₁₀ t₁₀ o₁₀ s₂ t₂ o₂ hs₁₀ hTr₁₀ ho₁₀ hs₂ hTr₂ ho₂).symm
  · rintro ⟨z, ⟨hInh₁, hPref₁, hDec₁⟩, ⟨hInh₂, hPref₂, hDec₂⟩⟩
    refine ⟨hInh₁, hInh₂, hPref₁, hPref₂, fun s₁ t₁ o₁ s₂ t₂ o₂ hs₁ hTr₁ ho₁ hs₂ hTr₂ ho₂ => ?_⟩
    exact (hDec₁ s₁ t₁ o₁ hs₁ hTr₁ ho₁).trans (hDec₂ s₂ t₂ o₂ hs₂ hTr₂ ho₂).symm

/-- **Theorem 13 (`irreducibleNoiseRefutesExactSync`):**
If every guarded terminal state under `obs₁` can emit two distinct observations, no word `ws` can
ever achieve exact noisy identity sync. -/
theorem irreducibleNoiseRefutesExactSync {S₁ : Type u} {S₂ : Type v} {W O : Type w}
    (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (Ad₁ : S₁ → Prop) (guard₁ : S₁ → Prop)
    (Ad₂ : S₂ → Prop) (guard₂ : S₂ → Prop)
    (obs₁ : S₁ → O → Prop) (obs₂ : S₂ → O → Prop)
    (hSplit : ∀ t, guard₁ t → ∃ z₁ z₂, obs₁ t z₁ ∧ obs₁ t z₂ ∧ z₁ ≠ z₂)
    (hTot₂ : ObsTotalOn guard₂ obs₂) :
    ∀ ws, ¬ NoisyQuotientSyncedOn P₁ P₂ Ad₁ guard₁ Ad₂ guard₂ obs₁ obs₂ id id ws := by
  intro ws ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, hPref₁, hPref₂, hEq⟩
  obtain ⟨t₁, hTr₁, hG₁⟩ := allPrefixesProducesWitness P₁ guard₁ ws s₁ (hPref₁ s₁ hs₁)
  obtain ⟨t₂, hTr₂, hG₂⟩ := allPrefixesProducesWitness P₂ guard₂ ws s₂ (hPref₂ s₂ hs₂)
  obtain ⟨z₁, z₂, ho₁, ho₂, hNe⟩ := hSplit t₁ hG₁
  obtain ⟨o₂, ho₃⟩ := hTot₂ t₂ hG₂
  have e₁ : z₁ = o₂ := hEq s₁ t₁ z₁ s₂ t₂ o₂ hs₁ hTr₁ ho₁ hs₂ hTr₂ ho₃
  have e₂ : z₂ = o₂ := hEq s₁ t₁ z₂ s₂ t₂ o₂ hs₁ hTr₁ ho₂ hs₂ hTr₂ ho₃
  exact hNe (e₁.trans e₂.symm)

/-- Reachable post-word noisy observation image. -/
def NoisyObsImage {S : Type u} {W : Type v} {O : Type w}
    (P : Process S W) (Ad : S → Prop) (obs : S → O → Prop) (ws : List W) (o : O) : Prop :=
  ∃ s t, Ad s ∧ Trace P s ws t ∧ obs t o

/-- Synchronization up to a tolerance / compatibility relation `Compat : O₁ → O₂ → Prop`
(allowing non-transitive bounded noise where exact equality fails). -/
def NoisyCompatSyncedOn {S₁ : Type u} {S₂ : Type v} {W O₁ O₂ : Type w}
    (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (Ad₁ : S₁ → Prop) (guard₁ : S₁ → Prop)
    (Ad₂ : S₂ → Prop) (guard₂ : S₂ → Prop)
    (obs₁ : S₁ → O₁ → Prop) (obs₂ : S₂ → O₂ → Prop)
    (Compat : O₁ → O₂ → Prop) (ws : List W) : Prop :=
  (∃ s₁, Ad₁ s₁) ∧
  (∃ s₂, Ad₂ s₂) ∧
  (∀ s₁, Ad₁ s₁ → AllPrefixesSafeAndEnabled P₁ guard₁ s₁ ws) ∧
  (∀ s₂, Ad₂ s₂ → AllPrefixesSafeAndEnabled P₂ guard₂ s₂ ws) ∧
  ∀ s₁ t₁ o₁ s₂ t₂ o₂,
    Ad₁ s₁ → Trace P₁ s₁ ws t₁ → obs₁ t₁ o₁ →
    Ad₂ s₂ → Trace P₂ s₂ ws t₂ → obs₂ t₂ o₂ →
    Compat o₁ o₂

/-- **Theorem 14 (`noisyCompatSyncedIffCompatibleCover`):**
Tolerance-based noisy synchronization holds iff both sides are non-vacuously enabled/safe on `Ad_i`
and their post-word noisy observation images factor through a rectangular compatible pair `(U₁, U₂)`
satisfying `U₁ × U₂ ⊆ Compat`. -/
theorem noisyCompatSyncedIffCompatibleCover {S₁ : Type u} {S₂ : Type v} {W O₁ O₂ : Type w}
    (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (Ad₁ : S₁ → Prop) (guard₁ : S₁ → Prop)
    (Ad₂ : S₂ → Prop) (guard₂ : S₂ → Prop)
    (obs₁ : S₁ → O₁ → Prop) (obs₂ : S₂ → O₂ → Prop)
    (hTot₁ : ObsTotalOn guard₁ obs₁) (hTot₂ : ObsTotalOn guard₂ obs₂)
    (Compat : O₁ → O₂ → Prop) (ws : List W) :
    NoisyCompatSyncedOn P₁ P₂ Ad₁ guard₁ Ad₂ guard₂ obs₁ obs₂ Compat ws ↔
      (∃ s₁, Ad₁ s₁) ∧
      (∃ s₂, Ad₂ s₂) ∧
      (∀ s₁, Ad₁ s₁ → AllPrefixesSafeAndEnabled P₁ guard₁ s₁ ws) ∧
      (∀ s₂, Ad₂ s₂ → AllPrefixesSafeAndEnabled P₂ guard₂ s₂ ws) ∧
      ∃ (U₁ : O₁ → Prop) (U₂ : O₂ → Prop),
        (∃ o₁, U₁ o₁) ∧
        (∃ o₂, U₂ o₂) ∧
        (∀ o₁, NoisyObsImage P₁ Ad₁ obs₁ ws o₁ → U₁ o₁) ∧
        (∀ o₂, NoisyObsImage P₂ Ad₂ obs₂ ws o₂ → U₂ o₂) ∧
        ∀ o₁ o₂, U₁ o₁ → U₂ o₂ → Compat o₁ o₂ := by
  constructor
  · rintro ⟨⟨s₁₀, hs₁₀⟩, ⟨s₂₀, hs₂₀⟩, hPref₁, hPref₂, hComp⟩
    obtain ⟨t₁₀, hTr₁₀, hG₁₀⟩ := allPrefixesProducesWitness P₁ guard₁ ws s₁₀ (hPref₁ s₁₀ hs₁₀)
    obtain ⟨t₂₀, hTr₂₀, hG₂₀⟩ := allPrefixesProducesWitness P₂ guard₂ ws s₂₀ (hPref₂ s₂₀ hs₂₀)
    obtain ⟨o₁₀, ho₁₀⟩ := hTot₁ t₁₀ hG₁₀
    obtain ⟨o₂₀, ho₂₀⟩ := hTot₂ t₂₀ hG₂₀
    refine ⟨⟨s₁₀, hs₁₀⟩, ⟨s₂₀, hs₂₀⟩, hPref₁, hPref₂,
      NoisyObsImage P₁ Ad₁ obs₁ ws, NoisyObsImage P₂ Ad₂ obs₂ ws,
      ⟨o₁₀, s₁₀, t₁₀, hs₁₀, hTr₁₀, ho₁₀⟩, ⟨o₂₀, s₂₀, t₂₀, hs₂₀, hTr₂₀, ho₂₀⟩,
      fun _ h => h, fun _ h => h, ?_⟩
    rintro o₁ o₂ ⟨s₁, t₁, hs₁, hTr₁, ho₁⟩ ⟨s₂, t₂, hs₂, hTr₂, ho₂⟩
    exact hComp s₁ t₁ o₁ s₂ t₂ o₂ hs₁ hTr₁ ho₁ hs₂ hTr₂ ho₂
  · rintro ⟨hInh₁, hInh₂, hPref₁, hPref₂, U₁, U₂, _, _, hCov₁, hCov₂, hComp⟩
    refine ⟨hInh₁, hInh₂, hPref₁, hPref₂, fun s₁ t₁ o₁ s₂ t₂ o₂ hs₁ hTr₁ ho₁ hs₂ hTr₂ ho₂ => ?_⟩
    exact hComp o₁ o₂ (hCov₁ o₁ ⟨s₁, t₁, hs₁, hTr₁, ho₁⟩) (hCov₂ o₂ ⟨s₂, t₂, hs₂, hTr₂, ho₂⟩)

/-- Symmetric tolerance relation `|a - b| ≤ δ` on `Nat`. -/
def NatNear (δ a b : Nat) : Prop :=
  a ≤ b + δ ∧ b ≤ a + δ

private def unitNoisyProc : Process Unit Unit where
  step _ _ _ := True

private def unitNoisyObs (_ : Unit) (o : Nat) : Prop :=
  o = 0 ∨ o = 1

/-- **Theorem 15 (`toleranceSyncWithoutExactResetWitness`):**
Under jitter `o ∈ {0, 1}`, exact noisy quotient sync fails for EVERY word `ws`, whereas
`NatNear 1` tolerance sync succeeds while witnessing non-transitivity of `NatNear 1`. -/
theorem toleranceSyncWithoutExactResetWitness :
    (∀ ws : List Unit,
      ¬ NoisyQuotientSyncedOn unitNoisyProc unitNoisyProc
          (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
          unitNoisyObs unitNoisyObs id id ws) ∧
    NoisyCompatSyncedOn unitNoisyProc unitNoisyProc
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
      unitNoisyObs unitNoisyObs (NatNear 1) [()] ∧
    (NatNear 1 0 1 ∧ NatNear 1 1 2 ∧ ¬ NatNear 1 0 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact irreducibleNoiseRefutesExactSync unitNoisyProc unitNoisyProc
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
      unitNoisyObs unitNoisyObs
      (fun _ _ => ⟨0, 1, Or.inl rfl, Or.inr rfl, fun h => Nat.noConfusion h⟩)
      (fun _ _ => ⟨0, Or.inl rfl⟩)
  · refine ⟨⟨(), trivial⟩, ⟨(), trivial⟩,
      fun _ _ => ⟨trivial, ⟨(), trivial⟩, fun _ _ => trivial⟩,
      fun _ _ => ⟨trivial, ⟨(), trivial⟩, fun _ _ => trivial⟩,
      fun _ _ o₁ _ _ o₂ _ _ ho₁ _ _ ho₂ => ?_⟩
    rcases ho₁ with rfl | rfl <;> rcases ho₂ with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun ⟨_, h⟩ => Nat.not_succ_le_self 1 h⟩

end ObservationNoiseSync

section DeadlineBoundedSync

/-- Initial admissible set pinned at starting clock `t₀`. -/
def AdTimed {S : Type u} (t₀ : Nat) (Ad : S → Prop) : Nat × S → Prop :=
  fun x => x.1 = t₀ ∧ Ad x.2

/-- Safety + remaining action-reserve guard bounded by `deadline`. -/
def deadlineGuard {S : Type u} (deadline reserve : Nat) (safe : S → Prop) : Nat × S → Prop :=
  fun x => x.1 + reserve ≤ deadline ∧ safe x.2

/-- **Theorem 16 (`timedTraceIff`):**
Traces in `TimeEnvelope.timedProcess (fun _ => P)` track exact clock progression `t₀ + ws.length`. -/
theorem timedTraceIff {S : Type u} {W : Type v} (P : Process S W) :
    ∀ (ws : List W) (t₀ t₁ : Nat) (s s' : S),
      Trace (timedProcess fun _ => P) (t₀, s) ws (t₁, s') ↔
        t₁ = t₀ + ws.length ∧ Trace P s ws s'
  | [], t₀, t₁, s, s' => by
    constructor
    · intro hTr
      have hEq : (t₀, s) = (t₁, s') := (traceNilIff (P := timedProcess fun _ => P)).mp hTr
      cases hEq
      exact ⟨rfl, Trace.nil _⟩
    · rintro ⟨rfl, hTr⟩
      have hEq : s = s' := (traceNilIff (P := P)).mp hTr
      subst s'
      exact Trace.nil _
  | w :: ws, t₀, t₁, s, s' => by
    constructor
    · intro hTr
      obtain ⟨⟨tm, m⟩, ⟨htm, hStep⟩, hRest⟩ :=
        (traceConsIff (P := timedProcess fun _ => P)).mp hTr
      dsimp only at htm hStep
      obtain ⟨ht₁, hP⟩ := (timedTraceIff P ws tm t₁ m s').mp hRest
      subst tm
      refine ⟨?_, Trace.cons hStep hP⟩
      calc t₁ = (t₀ + 1) + ws.length := ht₁
      _ = t₀ + (ws.length + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 ws.length]
    · rintro ⟨ht₁, hTr⟩
      obtain ⟨m, hStep, hRest⟩ := (traceConsIff (P := P)).mp hTr
      have ht₁' : t₁ = (t₀ + 1) + ws.length := by
        calc t₁ = t₀ + (ws.length + 1) := ht₁
        _ = t₀ + (1 + ws.length) := by rw [Nat.add_comm ws.length 1]
        _ = (t₀ + 1) + ws.length := (Nat.add_assoc t₀ 1 ws.length).symm
      exact Trace.cons ⟨rfl, hStep⟩ ((timedTraceIff P ws (t₀ + 1) t₁ m s').mpr ⟨ht₁', hRest⟩)

private theorem allPrefixesTimedIff {S : Type u} {W : Type v}
    (P : Process S W) (deadline reserve : Nat) (safe : S → Prop) :
    ∀ (ws : List W) (t₀ : Nat) (s : S),
      AllPrefixesSafeAndEnabled (timedProcess fun _ => P) (deadlineGuard deadline reserve safe) (t₀, s) ws ↔
        t₀ + ws.length + reserve ≤ deadline ∧ AllPrefixesSafeAndEnabled P safe s ws
  | [], t₀, s => by
    constructor
    · intro ⟨hD, hS⟩
      exact ⟨hD, hS⟩
    · intro ⟨hD, hS⟩
      exact ⟨hD, hS⟩
  | w :: ws, t₀, s => by
    constructor
    · intro ⟨⟨_, hSafe⟩, ⟨⟨tm, m⟩, htm, hStep⟩, hNext⟩
      dsimp only at hSafe htm hStep
      have hTail := (allPrefixesTimedIff P deadline reserve safe ws (t₀ + 1) m).mp
        (hNext (t₀ + 1, m) ⟨rfl, hStep⟩)
      have hLe : t₀ + (w :: ws).length + reserve ≤ deadline := by
        calc t₀ + (ws.length + 1) + reserve
            = (t₀ + 1) + ws.length + reserve := by
              rw [Nat.add_comm ws.length 1, ← Nat.add_assoc t₀ 1 ws.length]
        _ ≤ deadline := hTail.1
      refine ⟨hLe, hSafe, ⟨m, hStep⟩, fun m' hStep' => ?_⟩
      exact ((allPrefixesTimedIff P deadline reserve safe ws (t₀ + 1) m').mp
        (hNext (t₀ + 1, m') ⟨rfl, hStep'⟩)).2
    · intro ⟨hLe, hSafe, hEn, hNext⟩
      have hLe₀ : t₀ + reserve ≤ deadline :=
        Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right t₀ (w :: ws).length) reserve) hLe
      refine ⟨⟨hLe₀, hSafe⟩, ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hEn
        exact ⟨(t₀ + 1, m), rfl, hm⟩
      · rintro ⟨tm, m⟩ ⟨htm, hStep⟩
        dsimp only at htm hStep
        subst tm
        have hLe' : (t₀ + 1) + ws.length + reserve ≤ deadline := by
          calc (t₀ + 1) + ws.length + reserve
              = t₀ + (1 + ws.length) + reserve := by rw [Nat.add_assoc t₀ 1 ws.length]
          _ = t₀ + (ws.length + 1) + reserve := by rw [Nat.add_comm 1 ws.length]
          _ ≤ deadline := hLe
        exact (allPrefixesTimedIff P deadline reserve safe ws (t₀ + 1) m).mpr
          ⟨hLe', hNext m hStep⟩

/-- **Theorem 17 (`timedNonVacResetsOnIff`):**
Timed non-vacuous reset under deadline and post-sync action reserve holds iff
`t₀ + ws.length + reserve ≤ deadline` AND untimed `NonVacResetsOn P Ad safe q ws z` holds. -/
theorem timedNonVacResetsOnIff {S : Type u} {W : Type v} {Z : Type w}
    (P : Process S W) (Ad safe : S → Prop) (q : S → Z)
    (t₀ deadline reserve : Nat) (ws : List W) (z : Z) :
    NonVacResetsOn (timedProcess fun _ => P) (AdTimed t₀ Ad)
      (deadlineGuard deadline reserve safe) (fun x => q x.2) ws z ↔
      (t₀ + ws.length + reserve ≤ deadline ∧ NonVacResetsOn P Ad safe q ws z) := by
  constructor
  · rintro ⟨⟨⟨tx, sx⟩, htx, hsx⟩, hAll⟩
    dsimp only [AdTimed] at htx hsx
    have hPref₀ : AllPrefixesSafeAndEnabled (timedProcess fun _ => P)
        (deadlineGuard deadline reserve safe) (t₀, sx) ws := by
      subst tx
      exact (hAll (t₀, sx) ⟨rfl, hsx⟩).2.1
    have hT := (allPrefixesTimedIff P deadline reserve safe ws t₀ sx).mp hPref₀
    refine ⟨hT.1, ⟨sx, hsx⟩, fun s hs => ?_⟩
    have hS := (allPrefixesTimedIff P deadline reserve safe ws t₀ s).mp
      (hAll (t₀, s) ⟨rfl, hs⟩).2.1
    refine ⟨allPrefixesImpliesGuard hS.2, hS.2, fun t hTr => ?_⟩
    exact (hAll (t₀, s) ⟨rfl, hs⟩).2.2 (t₀ + ws.length, t)
      ((timedTraceIff P ws t₀ (t₀ + ws.length) s t).mpr ⟨rfl, hTr⟩)
  · rintro ⟨hLe, ⟨s₀, hs₀⟩, hAll⟩
    refine ⟨⟨(t₀, s₀), rfl, hs₀⟩, ?_⟩
    rintro ⟨tx, s⟩ ⟨htx, hs⟩
    dsimp only [AdTimed] at htx hs
    subst tx
    have hS := (allPrefixesTimedIff P deadline reserve safe ws t₀ s).mpr ⟨hLe, (hAll s hs).2.1⟩
    refine ⟨allPrefixesImpliesGuard hS, hS, ?_⟩
    rintro ⟨t₁, t⟩ hTr
    obtain ⟨_, hP⟩ := (timedTraceIff P ws t₀ t₁ s t).mp hTr
    exact (hAll s hs).2.2 t hP

/-- **Theorem 18 (`timedRelSyncedOnIff`):**
Two deadline- and reserve-bounded agents synchronize iff both clocks + `ws.length` + reserves
stay within their respective deadlines AND their untimed `RelSyncedOn` holds. -/
theorem timedRelSyncedOnIff {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    (P₁ : Process S₁ W) (P₂ : Process S₂ W)
    (Ad₁ safe₁ : S₁ → Prop) (Ad₂ safe₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z)
    (t₁₀ t₂₀ d₁ d₂ r₁ r₂ : Nat) (ws : List W) :
    RelSyncedOn (timedProcess fun _ => P₁) (timedProcess fun _ => P₂)
      (AdTimed t₁₀ Ad₁) (AdTimed t₂₀ Ad₂)
      (deadlineGuard d₁ r₁ safe₁) (deadlineGuard d₂ r₂ safe₂)
      (fun x => q₁ x.2) (fun x => q₂ x.2) ws ↔
      (t₁₀ + ws.length + r₁ ≤ d₁ ∧
       t₂₀ + ws.length + r₂ ≤ d₂ ∧
       RelSyncedOn P₁ P₂ Ad₁ Ad₂ safe₁ safe₂ q₁ q₂ ws) := by
  constructor
  · intro hRel
    obtain ⟨z, hR₁, hR₂⟩ :=
      (relSyncedOnIffJointNonVacReset (timedProcess fun _ => P₁) (timedProcess fun _ => P₂)
        (AdTimed t₁₀ Ad₁) (AdTimed t₂₀ Ad₂)
        (deadlineGuard d₁ r₁ safe₁) (deadlineGuard d₂ r₂ safe₂)
        (fun x => q₁ x.2) (fun x => q₂ x.2) ws).mp hRel
    obtain ⟨hLe₁, hU₁⟩ := (timedNonVacResetsOnIff P₁ Ad₁ safe₁ q₁ t₁₀ d₁ r₁ ws z).mp hR₁
    obtain ⟨hLe₂, hU₂⟩ := (timedNonVacResetsOnIff P₂ Ad₂ safe₂ q₂ t₂₀ d₂ r₂ ws z).mp hR₂
    exact ⟨hLe₁, hLe₂, (relSyncedOnIffJointNonVacReset P₁ P₂ Ad₁ Ad₂ safe₁ safe₂ q₁ q₂ ws).mpr ⟨z, hU₁, hU₂⟩⟩
  · rintro ⟨hLe₁, hLe₂, hSync⟩
    obtain ⟨z, hU₁, hU₂⟩ := (relSyncedOnIffJointNonVacReset P₁ P₂ Ad₁ Ad₂ safe₁ safe₂ q₁ q₂ ws).mp hSync
    exact (relSyncedOnIffJointNonVacReset (timedProcess fun _ => P₁) (timedProcess fun _ => P₂)
      (AdTimed t₁₀ Ad₁) (AdTimed t₂₀ Ad₂)
      (deadlineGuard d₁ r₁ safe₁) (deadlineGuard d₂ r₂ safe₂)
      (fun x => q₁ x.2) (fun x => q₂ x.2) ws).mpr
      ⟨z, (timedNonVacResetsOnIff P₁ Ad₁ safe₁ q₁ t₁₀ d₁ r₁ ws z).mpr ⟨hLe₁, hU₁⟩,
        (timedNonVacResetsOnIff P₂ Ad₂ safe₂ q₂ t₂₀ d₂ r₂ ws z).mpr ⟨hLe₂, hU₂⟩⟩

private def constZeroProc : Process Unit Unit where
  step _ _ _ := True

/-- **Theorem 19 (`syncAfterDeadlineFailsTimelyGuard`):**
A word of length `2` resets the untimed process, yet with `t₀ = 0`, `reserve = 1`, `deadline = 2`
(`0 + 2 + 1 = 3 > 2`), timed synchronization fails strictly due to deadline/reserve violation. -/
theorem syncAfterDeadlineFailsTimelyGuard :
    NonVacResetsOn constZeroProc (fun _ => True) (fun _ => True) (fun _ => (0 : Nat)) [(), ()] 0 ∧
    ¬ NonVacResetsOn (timedProcess fun _ => constZeroProc)
        (AdTimed 0 (fun _ => True)) (deadlineGuard 2 1 (fun _ => True))
        (fun _ => (0 : Nat)) [(), ()] 0 := by
  refine ⟨⟨⟨(), trivial⟩, fun _ _ => ⟨trivial,
    ⟨trivial, ⟨(), trivial⟩, fun _ _ => ⟨trivial, ⟨(), trivial⟩, fun _ _ => trivial⟩⟩,
    fun _ _ => rfl⟩⟩, ?_⟩
  intro hTimed
  have hLe := ((timedNonVacResetsOnIff constZeroProc (fun _ => True) (fun _ => True)
    (fun _ => (0 : Nat)) 0 2 1 [(), ()] 0).mp hTimed).1
  exact Nat.not_succ_le_self 2 hLe

end DeadlineBoundedSync

section PreCutProbeExposure

/-- Observation `o` is reachable from states in `B ∩ C` under probe `(d, a)`. -/
def ReportFrom {S D A O : Type u}
    (ch : Channel S D A O) (B C : S → Prop) (d : D) (a : A) (o : O) : Prop :=
  ∃ s t, B s ∧ C s ∧ (ch.move d).step s a t ∧ ch.report d s a t = o

/-- Regimes `C₁` and `C₂` have disjoint noisy report supports under probe `(d, a)` on `B`. -/
def DisjointReportSupport {S D A O : Type u}
    (ch : Channel S D A O) (B C₁ C₂ : S → Prop) (d : D) (a : A) : Prop :=
  ∀ o, ¬ (ReportFrom ch B C₁ d a o ∧ ReportFrom ch B C₂ d a o)

/-- Probe `(d, a)` is commonly feasible across `B` and yields an outcome certificate `cert`
separating regime `C₁` from regime `C₂`. -/
def ProbeCertifiesSplit {S D A O : Type u}
    (ch : Channel S D A O) (B : Range S) (C₁ C₂ : S → Prop) (d : D) (a : A) : Prop :=
  Common ch B d a ∧
  ∃ cert : O → Prop,
    (∀ s t, B.mem s → C₁ s → (ch.move d).step s a t → cert (ch.report d s a t)) ∧
    (∀ s t, B.mem s → C₂ s → (ch.move d).step s a t → ¬ cert (ch.report d s a t))

/-- Constructive boolean classifier variant of `ProbeCertifiesSplit`. -/
def ProbeSeparatesBool {S D A O : Type u}
    (ch : Channel S D A O) (B : Range S) (C₁ C₂ : S → Prop) (d : D) (a : A) : Prop :=
  Common ch B d a ∧
  ∃ cls : O → Bool,
    (∀ s t, B.mem s → C₁ s → (ch.move d).step s a t → cls (ch.report d s a t) = true) ∧
    (∀ s t, B.mem s → C₂ s → (ch.move d).step s a t → cls (ch.report d s a t) = false)

/-- Transition pairs `(pre, post)` reachable from `B` via probe `(d, a)`. -/
def ReachProbeExec {S D A O : Type u}
    (ch : Channel S D A O) (B : Range S) (d : D) (a : A) : S × S → Prop :=
  fun p => B.mem p.1 ∧ (ch.move d).step p.1 a p.2

/-- Timely conflict-resolving pre-cut probe: `(d, a)` is commonly enabled on `B`, every
probe transition satisfies `probeSafe s t`, and there exists a post-probe decision selector
`π : O → A_dec` guaranteeing `okPost t (π o)` for all states `t ∈ after ch B d a o`. -/
def PreCutProbeResolves {S D A O : Type u} {A_dec : Type v}
    (ch : Channel S D A O) (B : Range S) (d : D) (a : A)
    (probeSafe : S → S → Prop) (okPost : S → A_dec → Prop) : Prop :=
  Common ch B d a ∧
  (∀ s t, B.mem s → (ch.move d).step s a t → probeSafe s t) ∧
  ∃ π : O → A_dec, ∀ o t, after ch B d a o t → okPost t (π o)

/-- Pointwise post-probe recoverability without a bundled global selector. -/
def PointwisePostRecoverable {S D A O : Type u} {A_dec : Type v}
    (ch : Channel S D A O) (B : Range S) (d : D) (a : A)
    (okPost : S → A_dec → Prop) : Prop :=
  Common ch B d a ∧
  ∀ o, (∃ t, after ch B d a o t) → ∃ act, ∀ t, after ch B d a o t → okPost t act

/-- **Theorem 20 (`probeCertifiesSplitIffDisjointSupport`):**
Probe `(d, a)` certifies a split between regimes `C₁` and `C₂` on `B` iff `(d, a)` is commonly
enabled on `B` and `C₁`, `C₂` produce disjoint noisy report supports. -/
theorem probeCertifiesSplitIffDisjointSupport {S D A O : Type u}
    (ch : Channel S D A O) (B : Range S) (C₁ C₂ : S → Prop) (d : D) (a : A) :
    ProbeCertifiesSplit ch B C₁ C₂ d a ↔
      Common ch B d a ∧ DisjointReportSupport ch B.mem C₁ C₂ d a := by
  constructor
  · rintro ⟨hCom, cert, h1, h2⟩
    refine ⟨hCom, ?_⟩
    rintro o ⟨⟨s₁, t₁, hb₁, hc₁, hs₁, hr₁⟩, ⟨s₂, t₂, hb₂, hc₂, hs₂, hr₂⟩⟩
    have hcCert : cert o := hr₁ ▸ h1 s₁ t₁ hb₁ hc₁ hs₁
    have hNotCert : ¬ cert o := hr₂ ▸ h2 s₂ t₂ hb₂ hc₂ hs₂
    exact hNotCert hcCert
  · rintro ⟨hCom, hDisj⟩
    refine ⟨hCom, ReportFrom ch B.mem C₁ d a, ?_, ?_⟩
    · intro s t hb hc hStep
      exact ⟨s, t, hb, hc, hStep, rfl⟩
    · intro s t hb hc hStep hRep1
      exact hDisj (ch.report d s a t) ⟨hRep1, ⟨s, t, hb, hc, hStep, rfl⟩⟩

/-- **Theorem 21 (`probeSeparatesBoolOfDecidableDisjoint`):**
Whenever membership in the `C₁` report image is constructively decidable, common feasibility
and disjoint noisy supports constructively synthesize a boolean separator `cls : O → Bool`. -/
theorem probeSeparatesBoolOfDecidableDisjoint {S D A O : Type u}
    (ch : Channel S D A O) (B : Range S) (C₁ C₂ : S → Prop) (d : D) (a : A)
    (dec₁ : ∀ o, Decidable (ReportFrom ch B.mem C₁ d a o))
    (hCom : Common ch B d a) (hDisj : DisjointReportSupport ch B.mem C₁ C₂ d a) :
    ProbeSeparatesBool ch B C₁ C₂ d a := by
  refine ⟨hCom, fun o => match dec₁ o with | isTrue _ => true | isFalse _ => false, ?_, ?_⟩
  · intro s t hb hc hStep
    have hRep : ReportFrom ch B.mem C₁ d a (ch.report d s a t) := ⟨s, t, hb, hc, hStep, rfl⟩
    dsimp only
    cases hDec : dec₁ (ch.report d s a t) with
    | isTrue _ => rfl
    | isFalse hNo => exact False.elim (hNo hRep)
  · intro s t hb hc hStep
    have hNotRep : ¬ ReportFrom ch B.mem C₁ d a (ch.report d s a t) := fun hRep1 =>
      hDisj (ch.report d s a t) ⟨hRep1, ⟨s, t, hb, hc, hStep, rfl⟩⟩
    dsimp only
    cases hDec : dec₁ (ch.report d s a t) with
    | isTrue hYes => exact False.elim (hNotRep hYes)
    | isFalse _ => rfl

/-- Boolean separation implies both proposition-level certification and disjoint supports. -/
theorem probeSeparatesBoolImpliesDisjoint {S D A O : Type u}
    {ch : Channel S D A O} {B : Range S} {C₁ C₂ : S → Prop} {d : D} {a : A}
    (hSep : ProbeSeparatesBool ch B C₁ C₂ d a) :
    ProbeCertifiesSplit ch B C₁ C₂ d a ∧ DisjointReportSupport ch B.mem C₁ C₂ d a := by
  obtain ⟨hCom, cls, h1, h2⟩ := hSep
  have hCert : ProbeCertifiesSplit ch B C₁ C₂ d a :=
    ⟨hCom, fun o => cls o = true, h1, fun s t hb hc hs hTrue =>
      Bool.noConfusion ((h2 s t hb hc hs).symm.trans hTrue)⟩
  exact ⟨hCert, ((probeCertifiesSplitIffDisjointSupport ch B C₁ C₂ d a).mp hCert).2⟩

/-- **Theorem 22 (`preCutProbeResolvesIffShared`):**
A pre-cut probe resolves post-probe ambiguity iff it is commonly enabled, step-safe across `B`,
and satisfies `Observation.Response.Shared` over all reachable probe transitions `ReachProbeExec`. -/
theorem preCutProbeResolvesIffShared {S D A O : Type u} {A_dec : Type v}
    (ch : Channel S D A O) (B : Range S) (d : D) (a : A)
    (probeSafe : S → S → Prop) (okPost : S → A_dec → Prop) :
    PreCutProbeResolves ch B d a probeSafe okPost ↔
      Common ch B d a ∧
      (∀ s t, B.mem s → (ch.move d).step s a t → probeSafe s t) ∧
      Response.Shared (ReachProbeExec ch B d a) (fun p => ch.report d p.1 a p.2)
        (fun p b => okPost p.2 b) := by
  constructor
  · rintro ⟨hCom, hSafe, π, hPost⟩
    refine ⟨hCom, hSafe, π, fun ⟨s, t⟩ ⟨hb, hStep⟩ => ?_⟩
    exact hPost (ch.report d s a t) t ⟨s, hb, hStep, rfl⟩
  · rintro ⟨hCom, hSafe, π, hShared⟩
    refine ⟨hCom, hSafe, π, fun o t ⟨s, hb, hStep, hr⟩ => ?_⟩
    have hOk := hShared (s, t) ⟨hb, hStep⟩
    exact hr ▸ hOk

/-- **Theorem 23 (`preCutProbeConflictObstruction`):**
If two reachable probe executions (or a single post-probe state with incompatible actions,
taking `(s₁, t₁) = (s₂, t₂)`) emit the same report `o` yet admit no common post-probe action,
no pre-cut probe selector can resolve the conflict. -/
theorem preCutProbeConflictObstruction {S D A O : Type u} {A_dec : Type v}
    {ch : Channel S D A O} {B : Range S} {d : D} {a : A}
    {probeSafe : S → S → Prop} {okPost : S → A_dec → Prop}
    {s₁ t₁ s₂ t₂ : S}
    (hb₁ : B.mem s₁) (hs₁ : (ch.move d).step s₁ a t₁)
    (hb₂ : B.mem s₂) (hs₂ : (ch.move d).step s₂ a t₂)
    (hSameRep : ch.report d s₁ a t₁ = ch.report d s₂ a t₂)
    (hApart : ∀ b, okPost t₁ b → okPost t₂ b → False) :
    ¬ PreCutProbeResolves ch B d a probeSafe okPost := by
  intro hRes
  obtain ⟨_, _, hShared⟩ := (preCutProbeResolvesIffShared ch B d a probeSafe okPost).mp hRes
  exact Response.conflict (s := (s₁, t₁)) (t := (s₂, t₂))
    ⟨hb₁, hs₁⟩ ⟨hb₂, hs₂⟩ hSameRep hApart hShared

/-- **Theorem 24 (`preCutProbeResolvesOfDisjointRegimes`):**
If `B` splits into regimes `C₁ ∨ C₂`, boolean probe separation exists, every transition is
`probeSafe`, and regimes `C₁`, `C₂` each admit a timely post-probe action `b₁`, `b₂`, then
`PreCutProbeResolves` holds constructively. -/
theorem preCutProbeResolvesOfDisjointRegimes {S D A O : Type u} {A_dec : Type v}
    {ch : Channel S D A O} {B : Range S} {C₁ C₂ : S → Prop} {d : D} {a : A}
    {probeSafe : S → S → Prop} {okPost : S → A_dec → Prop}
    (hCov : ∀ s, B.mem s → C₁ s ∨ C₂ s)
    (hSafe : ∀ s t, B.mem s → (ch.move d).step s a t → probeSafe s t)
    (hSep : ProbeSeparatesBool ch B C₁ C₂ d a)
    {b₁ b₂ : A_dec}
    (hPost₁ : ∀ s t, B.mem s → C₁ s → (ch.move d).step s a t → okPost t b₁)
    (hPost₂ : ∀ s t, B.mem s → C₂ s → (ch.move d).step s a t → okPost t b₂) :
    PreCutProbeResolves ch B d a probeSafe okPost := by
  obtain ⟨hCom, cls, hCls₁, hCls₂⟩ := hSep
  refine ⟨hCom, hSafe, fun o => if cls o then b₁ else b₂, ?_⟩
  rintro o t ⟨s, hb, hStep, rfl⟩
  rcases hCov s hb with hc₁ | hc₂
  · have hEq : cls (ch.report d s a t) = true := hCls₁ s t hb hc₁ hStep
    dsimp only
    rw [hEq]
    exact hPost₁ s t hb hc₁ hStep
  · have hEq : cls (ch.report d s a t) = false := hCls₂ s t hb hc₂ hStep
    dsimp only
    rw [hEq]
    exact hPost₂ s t hb hc₂ hStep

/-- **Theorem 25 (`handoffCoversTransfersPostRecoverable`):**
Refinement/handoff coverage (`Handoff.Covers L R B`) transfers pointwise post-probe timely
recoverability from channel `L` to target channel `R`. -/
theorem handoffCoversTransfersPostRecoverable {S D A B_act O M : Type u} {A_dec : Type v}
    {L : Channel S D A O} {R : Channel S D B_act M} {X : Range S} {d : D} {a : A}
    {okPost : S → A_dec → Prop}
    (hCover : Covers L R X)
    (hRec : PointwisePostRecoverable L X d a okPost) :
    ∃ b, PointwisePostRecoverable R X d b okPost := by
  obtain ⟨hComL, hAfterL⟩ := hRec
  obtain ⟨b, hComR, hFit⟩ := hCover d a hComL
  refine ⟨b, hComR, fun m ⟨t₀, ht₀⟩ => ?_⟩
  obtain ⟨o, hImp⟩ := hFit m ⟨t₀, ht₀⟩
  obtain ⟨act, hAct⟩ := hAfterL o ⟨t₀, hImp t₀ ht₀⟩
  exact ⟨act, fun t ht => hAct t (hImp t ht)⟩

end PreCutProbeExposure

section EndToEndWitnesses

/-- Unified 3-coordinate payload `(publicFlag, latentBit, noisyJitter)` carried alongside clock
in `Nat × SyncBody`. -/
abbrev SyncBody := Bool × Bool × Nat

/-- Nondeterministic slogan step forcing `pub := true`, preserving `latent`, and clearing jitter. -/
private def sloganBodyProc : Process SyncBody Unit where
  step s _ t := t.1 = true ∧ t.2.1 = s.2.1 ∧ t.2.2 = 0

/-- Exact post-slogan belief set computed by `postWord` from initial clock `0` and zero jitter. -/
private def postSloganBelief : Range (Nat × SyncBody) :=
  ⟨postWord (timedProcess fun _ => sloganBodyProc) (AdTimed 0 fun b => b.2.2 = 0) [()],
    ⟨(1, true, false, 0), ⟨(0, false, false, 0), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩⟩⟩

/-- Truly nondeterministic noisy probe channel on `Nat × SyncBody`: `latent = false` emits noisy
report `o ∈ {0, 1}`, while `latent = true` emits noisy report `o ∈ {2, 3}`. -/
private def noisySplitChannel : Channel (Nat × SyncBody) Unit Unit Nat where
  move _ :=
    ⟨fun s _ t =>
      t.1 = s.1 + 1 ∧ t.2.1 = s.2.1 ∧
      ((s.2.2.1 = false ∧ t.2.2.1 = false ∧ (t.2.2.2 = 0 ∨ t.2.2.2 = 1)) ∨
       (s.2.2.1 = true  ∧ t.2.2.1 = true  ∧ (t.2.2.2 = 2 ∨ t.2.2.2 = 3)))⟩
  report _ _ _ t := t.2.2.2

/-- Overly noisy variant where `latent = false` emits `o ∈ {0, 1, 2}` overlapping with `{2, 3}`. -/
private def noisyOverlapChannel : Channel (Nat × SyncBody) Unit Unit Nat where
  move _ :=
    ⟨fun s _ t =>
      t.1 = s.1 + 1 ∧ t.2.1 = s.2.1 ∧
      ((s.2.2.1 = false ∧ t.2.2.1 = false ∧ (t.2.2.2 = 0 ∨ t.2.2.2 = 1 ∨ t.2.2.2 = 2)) ∨
       (s.2.2.1 = true  ∧ t.2.2.1 = true  ∧ (t.2.2.2 = 2 ∨ t.2.2.2 = 3)))⟩
  report _ _ _ t := t.2.2.2

private def timelyDecisionOK (deadline reserve : Nat) (t : Nat × SyncBody) (act : Bool) : Prop :=
  t.1 + reserve ≤ deadline ∧ act = t.2.2.1

private def latePostSloganRange : Range (Nat × SyncBody) :=
  ⟨fun s => s.1 = 2 ∧ s.2.1 = true ∧ s.2.2.2 = 0, ⟨(2, true, false, 0), rfl, rfl, rfl⟩⟩

/-- **Theorem 26 (`noisySurfaceSyncWithHiddenConflictAndTimelyProbeWitness`):**
End-to-end positive witness on a single unified state space `Nat × SyncBody`:
1. Nondeterministic timed surface sync succeeds (`0 + 1 + 2 ≤ 4`) on public flag `x.2.1`;
2. The resulting post-slogan belief set `postSloganBelief` still hits `Response.conflict` on hidden `x.2.2.1`;
3. A genuinely noisy pre-cut probe (`o ∈ {0, 1}` vs `o ∈ {2, 3}`) on that exact `postSloganBelief`
   cleanly separates hidden regimes (`DisjointReportSupport` & `ProbeSeparatesBool`) and resolves
   the post-probe decision within remaining deadline (`1 + 1 + 1 ≤ 4`). -/
theorem noisySurfaceSyncWithHiddenConflictAndTimelyProbeWitness :
    RelSyncedOn (timedProcess fun _ => sloganBodyProc) (timedProcess fun _ => sloganBodyProc)
      (AdTimed 0 fun b => b.2.2 = 0) (AdTimed 0 fun b => b.2.2 = 0)
      (deadlineGuard 4 2 fun _ => True) (deadlineGuard 4 2 fun _ => True)
      (fun x => x.2.1) (fun x => x.2.1) [()] ∧
    (¬ Response.Shared postSloganBelief.mem (fun x => x.2.1) (fun x a => a = x.2.2.1)) ∧
    DisjointReportSupport noisySplitChannel postSloganBelief.mem
      (fun x => x.2.2.1 = false) (fun x => x.2.2.1 = true) () () ∧
    ProbeSeparatesBool noisySplitChannel postSloganBelief
      (fun x => x.2.2.1 = false) (fun x => x.2.2.1 = true) () () ∧
    PreCutProbeResolves noisySplitChannel postSloganBelief () ()
      (fun s t => t.1 = s.1 + 1) (timelyDecisionOK 4 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (timedRelSyncedOnIff sloganBodyProc sloganBodyProc
      (fun b => b.2.2 = 0) (fun _ => True) (fun b => b.2.2 = 0) (fun _ => True)
      (fun b => b.1) (fun b => b.1) 0 0 4 4 2 2 [()]).mpr ⟨by decide, by decide, ?_⟩
    refine ⟨⟨(false, false, 0), rfl⟩, ⟨(false, false, 0), rfl⟩,
      fun b _ => ⟨trivial, ⟨(true, b.2.1, 0), rfl, rfl, rfl⟩, fun _ _ => trivial⟩,
      fun b _ => ⟨trivial, ⟨(true, b.2.1, 0), rfl, rfl, rfl⟩, fun _ _ => trivial⟩,
      fun s₁ t₁ s₂ t₂ _ hTr₁ _ hTr₂ => ?_⟩
    obtain ⟨m₁, ⟨hm₁Pub, _, _⟩, hNil₁⟩ := (traceConsIff (P := sloganBodyProc)).mp hTr₁
    obtain ⟨m₂, ⟨hm₂Pub, _, _⟩, hNil₂⟩ := (traceConsIff (P := sloganBodyProc)).mp hTr₂
    have e₁ := (traceNilIff (P := sloganBodyProc)).mp hNil₁
    have e₂ := (traceNilIff (P := sloganBodyProc)).mp hNil₂
    subst e₁
    subst e₂
    exact hm₁Pub.trans hm₂Pub.symm
  · exact Response.conflict (s := (1, true, false, 0)) (t := (1, true, true, 0))
      ⟨(0, false, false, 0), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
      ⟨(0, false, true, 0), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
      rfl (fun _ h1 h2 => Bool.noConfusion (h1.symm.trans h2))
  · rintro o ⟨⟨s₁, t₁, hb₁, hc₁, ⟨_, _, hCase₁⟩, ho₁⟩, ⟨s₂, t₂, hb₂, hc₂, ⟨_, _, hCase₂⟩, ho₂⟩⟩
    change t₁.2.2.2 = o at ho₁
    change t₂.2.2.2 = o at ho₂
    rcases hCase₁ with ⟨_, _, h01⟩ | ⟨hFalse, _⟩
    · rcases hCase₂ with ⟨hTrue, _⟩ | ⟨_, _, h23⟩
      · exact Bool.noConfusion (hc₂.symm.trans hTrue)
      · rcases h01 with h0 | h1 <;> rcases h23 with h2 | h3
        · exact Nat.noConfusion (h0.symm.trans (ho₁.trans (ho₂.symm.trans h2)))
        · exact Nat.noConfusion (h0.symm.trans (ho₁.trans (ho₂.symm.trans h3)))
        · exact Nat.noConfusion (Nat.succ.inj (h1.symm.trans (ho₁.trans (ho₂.symm.trans h2))))
        · exact Nat.noConfusion (Nat.succ.inj (h1.symm.trans (ho₁.trans (ho₂.symm.trans h3))))
    · exact Bool.noConfusion (hc₁.symm.trans hFalse)
  · refine ⟨fun s _ => ?_, fun o => decide (o ≤ 1), ?_, ?_⟩
    · cases hb : s.2.2.1 with
      | false => exact ⟨(s.1 + 1, s.2.1, false, 0), rfl, rfl, Or.inl ⟨hb, rfl, Or.inl rfl⟩⟩
      | true => exact ⟨(s.1 + 1, s.2.1, true, 2), rfl, rfl, Or.inr ⟨hb, rfl, Or.inl rfl⟩⟩
    · intro s t _ hc ⟨_, _, hCase⟩
      rcases hCase with ⟨_, _, h01⟩ | ⟨hFalse, _⟩
      · change decide (t.2.2.2 ≤ 1) = true
        rcases h01 with h0 | h1
        · rw [h0]; rfl
        · rw [h1]; rfl
      · exact False.elim (Bool.noConfusion (hc.symm.trans hFalse))
    · intro s t _ hc ⟨_, _, hCase⟩
      rcases hCase with ⟨hTrue, _⟩ | ⟨_, _, h23⟩
      · exact False.elim (Bool.noConfusion (hc.symm.trans hTrue))
      · change decide (t.2.2.2 ≤ 1) = false
        rcases h23 with h2 | h3
        · rw [h2]; rfl
        · rw [h3]; rfl
  · refine ⟨fun s _ => ?_, fun _ _ _ ⟨hClk, _⟩ => hClk, fun o => !(decide (o ≤ 1)), ?_⟩
    · cases hb : s.2.2.1 with
      | false => exact ⟨(s.1 + 1, s.2.1, false, 0), rfl, rfl, Or.inl ⟨hb, rfl, Or.inl rfl⟩⟩
      | true => exact ⟨(s.1 + 1, s.2.1, true, 2), rfl, rfl, Or.inr ⟨hb, rfl, Or.inl rfl⟩⟩
    · rintro o t ⟨s, ⟨s₀, ⟨hs₀Clk, _⟩, hsClk, _, _, _⟩, ⟨hClk, _, hCase⟩, hRep⟩
      change t.2.2.2 = o at hRep
      subst o
      have hClkEq : t.1 = 2 := by
        rw [hClk, hsClk, hs₀Clk]
      rcases hCase with ⟨_, htFalse, h01⟩ | ⟨_, htTrue, h23⟩
      · refine ⟨?_, ?_⟩
        · change t.1 + 1 ≤ 4; rw [hClkEq]; decide
        · dsimp only
          rcases h01 with h0 | h1
          · rw [h0, htFalse]; rfl
          · rw [h1, htFalse]; rfl
      · refine ⟨?_, ?_⟩
        · change t.1 + 1 ≤ 4; rw [hClkEq]; decide
        · dsimp only
          rcases h23 with h2 | h3
          · rw [h2, htTrue]; rfl
          · rw [h3, htTrue]; rfl

/-- **Theorem 27 (`noisyOverlapRefutesProbeExposureAndResolutionWitness`):**
Increasing observation noise on `postSloganBelief` so `latent = false` emits `o ∈ {0, 1, 2}` while
`latent = true` emits `o ∈ {2, 3}` produces an overlap at `o = 2`, destroying BOTH split
certification AND pre-cut conflict resolution. -/
theorem noisyOverlapRefutesProbeExposureAndResolutionWitness :
    ¬ DisjointReportSupport noisyOverlapChannel postSloganBelief.mem
        (fun x => x.2.2.1 = false) (fun x => x.2.2.1 = true) () () ∧
    ¬ ProbeCertifiesSplit noisyOverlapChannel postSloganBelief
        (fun x => x.2.2.1 = false) (fun x => x.2.2.1 = true) () () ∧
    ¬ PreCutProbeResolves noisyOverlapChannel postSloganBelief () ()
        (fun s t => t.1 = s.1 + 1) (timelyDecisionOK 4 1) := by
  have hNotDisj :
      ¬ DisjointReportSupport noisyOverlapChannel postSloganBelief.mem
        (fun x => x.2.2.1 = false) (fun x => x.2.2.1 = true) () () := by
    intro hDisj
    exact hDisj 2
      ⟨⟨(1, true, false, 0), (2, true, false, 2),
          ⟨(0, false, false, 0), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl,
          ⟨rfl, rfl, Or.inl ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩⟩, rfl⟩,
       ⟨(1, true, true, 0), (2, true, true, 2),
          ⟨(0, false, true, 0), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl,
          ⟨rfl, rfl, Or.inr ⟨rfl, rfl, Or.inl rfl⟩⟩, rfl⟩⟩
  refine ⟨hNotDisj, ?_, ?_⟩
  · intro hCert
    exact hNotDisj ((probeCertifiesSplitIffDisjointSupport noisyOverlapChannel
      postSloganBelief (fun x => x.2.2.1 = false) (fun x => x.2.2.1 = true) () ()).mp hCert).2
  · exact preCutProbeConflictObstruction
      (ch := noisyOverlapChannel) (B := postSloganBelief) (d := ()) (a := ())
      (probeSafe := fun s t => t.1 = s.1 + 1) (okPost := timelyDecisionOK 4 1)
      (s₁ := (1, true, false, 0)) (t₁ := (2, true, false, 2))
      (s₂ := (1, true, true, 0)) (t₂ := (2, true, true, 2))
      ⟨(0, false, false, 0), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, Or.inl ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩⟩
      ⟨(0, false, true, 0), ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, Or.inr ⟨rfl, rfl, Or.inl rfl⟩⟩
      rfl (fun b h1 h2 => Bool.noConfusion (h1.2.symm.trans h2.2))

/-- **Theorem 28 (`exposedButLateOrExhaustedProbeRefutesResolutionWitness`):**
Even with crisp noiseless separation (`ProbeCertifiesSplit`), probing at `clock = 2` with `deadline = 3`
and `reserve = 1` leaves post-probe states at `clock = 3` with `3 + 1 > 3`, strictly refuting
`PreCutProbeResolves` ("露而不救 / 先损后绝境"). -/
theorem exposedButLateOrExhaustedProbeRefutesResolutionWitness :
    DisjointReportSupport noisySplitChannel latePostSloganRange.mem
      (fun x => x.2.2.1 = false) (fun x => x.2.2.1 = true) () () ∧
    ProbeCertifiesSplit noisySplitChannel latePostSloganRange
      (fun x => x.2.2.1 = false) (fun x => x.2.2.1 = true) () () ∧
    ¬ PreCutProbeResolves noisySplitChannel latePostSloganRange () ()
      (fun s t => t.1 = s.1 + 1) (timelyDecisionOK 3 1) := by
  have hSep : ProbeSeparatesBool noisySplitChannel latePostSloganRange
      (fun x => x.2.2.1 = false) (fun x => x.2.2.1 = true) () () := by
    refine ⟨fun s _ => ?_, fun o => decide (o ≤ 1), ?_, ?_⟩
    · cases hb : s.2.2.1 with
      | false => exact ⟨(s.1 + 1, s.2.1, false, 0), rfl, rfl, Or.inl ⟨hb, rfl, Or.inl rfl⟩⟩
      | true => exact ⟨(s.1 + 1, s.2.1, true, 2), rfl, rfl, Or.inr ⟨hb, rfl, Or.inl rfl⟩⟩
    · intro s t _ hc ⟨_, _, hCase⟩
      rcases hCase with ⟨_, _, h01⟩ | ⟨hFalse, _⟩
      · change decide (t.2.2.2 ≤ 1) = true
        rcases h01 with h0 | h1
        · rw [h0]; rfl
        · rw [h1]; rfl
      · exact False.elim (Bool.noConfusion (hc.symm.trans hFalse))
    · intro s t _ hc ⟨_, _, hCase⟩
      rcases hCase with ⟨hTrue, _⟩ | ⟨_, _, h23⟩
      · exact False.elim (Bool.noConfusion (hc.symm.trans hTrue))
      · change decide (t.2.2.2 ≤ 1) = false
        rcases h23 with h2 | h3
        · rw [h2]; rfl
        · rw [h3]; rfl
  have hDisj := probeSeparatesBoolImpliesDisjoint hSep
  refine ⟨hDisj.2, hDisj.1, ?_⟩
  exact preCutProbeConflictObstruction
    (ch := noisySplitChannel) (B := latePostSloganRange) (d := ()) (a := ())
    (probeSafe := fun s t => t.1 = s.1 + 1) (okPost := timelyDecisionOK 3 1)
    (s₁ := (2, true, false, 0)) (t₁ := (3, true, false, 0))
    (s₂ := (2, true, false, 0)) (t₂ := (3, true, false, 0))
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
    rfl (fun _ h1 _ => Nat.not_succ_le_self 3 h1.1)

end EndToEndWitnesses

end Dao.Core.Communication.NondetSerialSync
