import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Communication.SignalOrigin
import Dao.Core.Communication.SharedSigns
import Dao.Core.Communication.Differences

set_option autoImplicit false
set_option genInjectivity false

/-!
# Micro Differentiation → Public Reviewable Signs (`MicroToPublicSignBridge`)

Bridges Frontier Gap 3: when does an internal micro-level distinction promote into a
**publicly reviewable, representation-invariant sign** readable by an independent verifier
with zero access to private micro state `priv` and zero pre-aligned listener dictionary?

**Main theorem.** `microToPublicSignIff`: over an export pipeline `(emit, deliver)`, a
target distinction `D : S → Prop`, corrupted/locked carrier predicate `Corrupted : C → Prop`,
independent public verifier `check : C → Bool`, counterfactual audit probe `probe : C → Bool`,
and canonical fiber section `retract : C → S`, `PublicReviewableSign` holds for some `check`
if and only if:
1. `FaithfulExport emit D` (`¬ FiberSplit emit D`),
2. `NonErasingDeliver emit deliver D` (no distinct emitted messages differing on `D` collapse),
3. `CounterfactualAudit pipe Corrupted probe` (`probe` separates corrupted/locked carriers
   from faithful delivered carriers using only `C`).

Three constructive necessity counter-witnesses (`dropFaithfulExportBreaksReviewability`,
`dropNonErasingDeliverBreaksReviewability`, `dropCounterfactualAuditBreaksReviewability`)
show dropping any single condition breaks public reviewability while the other two hold.

**Source → Transformation → Cost ledger (`AGENTS.md` `#generation`).**
- **Source:** pre-existing micro state space `S` carrying internal distinction `D : S → Prop`,
  public export map `emit : S → M`, downstream carrier `deliver : M → C`, and counterfactual
  perturbation/audit probe `probe : C → Bool` (zero pre-aligned dictionary or hidden oracle).
- **Transformation:** relational composition `carrier := deliver ∘ emit`, public verification
  `check : C → Bool` reading solely `C`, and counterfactual separation of `Corrupted` carriers.
- **Cost:** maintaining a non-collapsing export (`emit`), non-erasing downstream delivery
  (`deliver`), and external counterfactual probe capacity (`probe`) — paid in channel bandwidth,
  protection against downstream overwrite, and falsification/audit budget.

**Dumb-baseline dual check.**
`dumbDirectObservableMatchesPromotedSign`: whenever `D` is already readable off an existing
public observable `obs₀`, promoting an internal micro-feature adds zero discriminative power
over reading `obs₀` directly. `strictExpansionOverBaseObservableWitness` exhibits the strict
case where `obs₀` has a `FiberSplit` on `D` that `micro` resolves.

**Ties.**
- Internal probe readability vs. public/behavioral return:
  `internalDistinctionBlindToPublicChannel`, `internalDistinctionBlindToCoarserExport`,
  `unwrittenMicroStaysBlind` (via `SignalOrigin.neverWritten`), `airGappedPublicChannelStaysBlind`
  (via `Differences.cutKeeps`).
- `Exp 3B` / `CS1` (downstream overwrite & capacity-widening collapse):
  `downstreamOverwriteErasesMicroDistinction`.
- `SharedSigns.Gloss.takenUpLocks` & `uptakeLoses`:
  `unanchoredBroadcastLocksOutOrigin`, `cohortLockDetectedByPublicProbe`.
- `AnchorFreeCalibration` (cross-channel calibration without hidden oracle / `验 ⊭`):
  `publicSplitRefutesSoundAlarm` (via `FiniteLog.splitPassesBad` / `splitRefutesExactCert`).
- `独 ⊭`: `signPublicationNotEntailed` & `signPublicationContextNotEntailed`
  (via `Boundaries.ParamIndep.cannotEntail` / `cannotEntailDep` / `admitsRival`).

**Assumes.** Deterministic export/delivery maps `(emit, deliver)`, decidable emission equality
and distinction `D` (for exact `Bool` verification in `microToPublicSignIff`; `Prop` form
`microToPublicSignPropIff` drops `retract`), and a given `Corrupted : C → Prop` class.

**Does not show.** How real neural networks spontaneously construct non-erasing export
channels `(emit, deliver)` or counterfactual audit probes without supervised loss,
external selection, or architectural protection; nor which promotable distinctions ought to
be publicized or whose privacy/cost takes priority (`独 ⊭`).
-/

namespace Dao.Alignment.Theory.MicroToPublicSignBridge

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Communication.SignalOrigin
open Dao.Core.Communication.SharedSigns
open Dao.Core.Communication.Differences

universe u v w x y

/-! ## Core Pipeline & Reviewability Definitions -/

/-- Two-stage export pipeline from micro state `S` through public emission `M`
to post-export downstream carrier `C` (which may compress, rewrite, or overwrite). -/
structure ExportPipeline (S : Type u) (M : Type v) (C : Type w) where
  emit : S → M
  deliver : M → C

/-- Full public carrier readout obtained after export and downstream delivery. -/
def ExportPipeline.carrier {S : Type u} {M : Type v} {C : Type w}
    (pipe : ExportPipeline S M C) (s : S) : C :=
  pipe.deliver (pipe.emit s)

/-- Condition (1): micro-to-public export does not collapse two states that split `D`. -/
def FaithfulExport {S : Type u} {M : Type v} (emit : S → M) (D : S → Prop) : Prop :=
  ¬ FiberSplit emit D

/-- Condition (2): downstream delivery does not collapse distinct emitted messages that split `D`.
Harmless compression of messages that agree on `D` remains allowed. -/
def NonErasingDeliver {S : Type u} {M : Type v} {C : Type w}
    (emit : S → M) (deliver : M → C) (D : S → Prop) : Prop :=
  ∀ s₁ s₂, emit s₁ ≠ emit s₂ → deliver (emit s₁) = deliver (emit s₂) → (D s₁ ↔ D s₂)

/-- Condition (3): external counterfactual auditability over public carrier `C` only
(zero access to private micro state `priv`). The probe stays silent (`false`) on every
faithful delivered carrier and fires (`true`) on every corrupted or cohort-locked carrier. -/
def CounterfactualAudit {S : Type u} {M : Type v} {C : Type w}
    (pipe : ExportPipeline S M C) (Corrupted : C → Prop) (probe : C → Bool) : Prop :=
  (∀ s, probe (pipe.carrier s) = false) ∧ (∀ c, Corrupted c → probe c = true)

/-- Exact `Bool` verifier reading ONLY the public carrier `C` (zero access to private state). -/
def ExactPublicVerifier {S : Type u} {M : Type v} {C : Type w}
    (D : S → Prop) (pipe : ExportPipeline S M C) (check : C → Bool) : Prop :=
  ∀ s, check (pipe.carrier s) = true ↔ D s

/-- Representation-invariance of a public verifier with respect to target distinction `D`:
any two states with equivalent `D` produce the same verifier verdict, regardless of private state. -/
def RepInvariantVerifier {S : Type u} {M : Type v} {C : Type w}
    (D : S → Prop) (pipe : ExportPipeline S M C) (check : C → Bool) : Prop :=
  ∀ s₁ s₂, (D s₁ ↔ D s₂) → check (pipe.carrier s₁) = check (pipe.carrier s₂)

/-- Publicly reviewable, representation-invariant sign promoted from micro state `S`.
Both `check` and `probe` are typed `C → Bool` and structurally cannot read private state `priv`. -/
structure PublicReviewableSign {S : Type u} {M : Type v} {C : Type w}
    (D : S → Prop) (pipe : ExportPipeline S M C) (Corrupted : C → Prop)
    (check : C → Bool) (probe : C → Bool) : Prop where
  exact : ExactPublicVerifier D pipe check
  repInvariant : RepInvariantVerifier D pipe check
  audited : CounterfactualAudit pipe Corrupted probe

/-- Helper: two `Bool` values agreeing on `= true` are equal (no `propext`). -/
private theorem boolEqOfTrueIff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion (h.mpr rfl)
  · exact Bool.noConfusion (h.mp rfl)
  · rfl

/-- Any exact public verifier is automatically representation-invariant under `D`. -/
theorem repInvariantOfExact {S : Type u} {M : Type v} {C : Type w}
    {D : S → Prop} {pipe : ExportPipeline S M C} {check : C → Bool}
    (hExact : ExactPublicVerifier D pipe check) :
    RepInvariantVerifier D pipe check :=
  fun s₁ s₂ hD => boolEqOfTrueIff ((hExact s₁).trans (hD.trans (hExact s₂).symm))

/-- Zero-private-access consequence: two states with identical public carrier yield identical
verifier verdicts even when their private micro components differ arbitrarily. -/
theorem verifierBlindToPrivate {S : Type u} {M : Type v} {C : Type w} {Priv : Type x}
    (priv : S → Priv) (pipe : ExportPipeline S M C) (check : C → Bool)
    {s₁ s₂ : S} (hCar : pipe.carrier s₁ = pipe.carrier s₂) (_hPrivDiff : priv s₁ ≠ priv s₂) :
    check (pipe.carrier s₁) = check (pipe.carrier s₂) :=
  congrArg check hCar

/-- Counterfactual auditability strictly separates faithful delivered carriers from corrupted
or cohort-locked carriers. -/
theorem auditSeparatesCorrupted {S : Type u} {M : Type v} {C : Type w}
    {pipe : ExportPipeline S M C} {Corrupted : C → Prop} {probe : C → Bool}
    (hAudit : CounterfactualAudit pipe Corrupted probe)
    {s : S} {c : C} (hBad : Corrupted c) :
    pipe.carrier s ≠ c :=
  fun hEq => Bool.noConfusion (((hAudit.1 s).symm.trans (congrArg probe hEq)).trans (hAudit.2 c hBad))

/-- Constructive `Bool` reflection of a decidable predicate (zero axioms). -/
def decBool {α : Type u} (P : α → Prop) (decP : ∀ a, Decidable (P a)) (a : α) : Bool :=
  match decP a with
  | isTrue _ => true
  | isFalse _ => false

private theorem decBoolTrueIff {α : Type u} (P : α → Prop) (decP : ∀ a, Decidable (P a)) (a : α) :
    decBool P decP a = true ↔ P a := by
  unfold decBool
  cases decP a with
  | isTrue hp => exact ⟨fun _ => hp, fun _ => rfl⟩
  | isFalse hnp => exact ⟨fun h => Bool.noConfusion h, fun hp => absurd hp hnp⟩

/-! ## Part 1 — Three Structural Obstructions -/

/-- **Obstruction 1 (probe-vs-channel wall): internal distinction blind to public channel.**
Even when an internal micro representation `micro` separates `s₁` and `s₂` splitting `D`,
if the public export `emit` collapses them (`emit s₁ = emit s₂`), then `emit` has a `FiberSplit`
on `D`, no `emit`-factored `Prop` certificate is both complete and sound, no public decoder
reads `D` off `emit`, and no `Bool` verifier `check : M → Bool` decides `D`. -/
theorem internalDistinctionBlindToPublicChannel {S : Type u} {R : Type v} {M : Type w}
    {micro : S → R} {emit : S → M} {D : S → Prop} {s₁ s₂ : S}
    (_hMicro : micro s₁ ≠ micro s₂)
    (hEmit : emit s₁ = emit s₂)
    (hYes : D s₁) (hNo : ¬ D s₂) :
    FiberSplit emit D ∧
    (¬ Exists fun d : M → Prop => ∀ s, D s ↔ d (emit s)) ∧
    (∀ cert : S → Prop, Closed (fun x y => emit x = emit y) cert →
      ¬ ((∀ s, D s → cert s) ∧ (∀ s, cert s → D s))) ∧
    (¬ Exists fun check : M → Bool => ∀ s, check (emit s) = true ↔ D s) :=
  have hSplit : FiberSplit emit D := ⟨s₁, s₂, hEmit, hYes, hNo⟩
  ⟨hSplit,
   fiberSplitRefutesReadsOff hSplit,
   fiberSplitRefutesClosedCert hSplit,
   fun ⟨check, hChk⟩ => fiberSplitRefutesReadsOff hSplit ⟨fun m => check m = true, fun s => (hChk s).symm⟩⟩

/-- Coarsening corollary (`Observation.fiberSplitMapCoarsen`): if an intermediate probe `q₁`
already splits `D`, every coarser public export `q₂` factoring `q₁` inherits the blind spot. -/
theorem internalDistinctionBlindToCoarserExport {S : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {q₁ : S → Q₁} {q₂ : S → Q₂} {D : S → Prop}
    (hFactor : ∀ s t, q₁ s = q₁ t → q₂ s = q₂ t)
    (hSplit : FiberSplit q₁ D) :
    FiberSplit q₂ D ∧ (¬ Exists fun d : Q₂ → Prop => ∀ s, D s ↔ d (q₂ s)) :=
  have hSplit₂ : FiberSplit q₂ D := fiberSplitMapCoarsen hFactor hSplit
  ⟨hSplit₂, fiberSplitRefutesReadsOff hSplit₂⟩

/-- `SignalOrigin.neverWritten` tie-in: a micro difference between situations `s` and `t` that
never writes into the observable body leaves every body-history rule performing identically. -/
theorem unwrittenMicroStaysBlind {B : Type u} {A : Type v}
    {live goal : B → Prop} {s t : B → A → B}
    (hUnwritten : ∀ b a, s b a = t b a)
    (n : Nat) (r : List B → A) (b : B) (h : Keeps live goal s n r b) :
    Keeps live goal t n r b :=
  neverWritten hUnwritten n r b h

/-- `Differences.cutKeeps` tie-in: if an `AirGapCut` shields the public channel node `pub`
from internal write nodes `W`, interventions on `W` leave the public readout identical at
every step `n`. -/
theorem airGappedPublicChannelStaysBlind {I : Type u} {V : I → Type v} {S : Type w} {A : Type x}
    {P : Process S A} {see : ∀ i, S → V i} {src : I → List I}
    {G : WriteGraph I} {W : I → Prop} {pub : I}
    (cut : AirGapCut G W pub)
    (drawn : ∀ k j, j ∈ src k → j = k ∨ G.edge j k)
    (law : ∀ k, cut.shielded k → ∀ {s t a b s' t'}, P.step s a s' → P.step t b t' →
      Alike see (fun j => j ∈ src k) s t → see k s' = see k t')
    {a b : Nat → A} {x y : Nat → S} {n : Nat}
    (hx : Runs P a x n) (hy : Runs P b y n)
    (hInit : Alike see cut.shielded (x 0) (y 0)) :
    see pub (x n) = see pub (y n) :=
  cutKeeps cut drawn law hx hy hInit pub cut.anchorIn

/-- **Obstruction 2 (`Exp 3B` / `CS1` wall): downstream overwrite erases micro distinction.**
Even when the export `emit` faithfully separates `s₁` and `s₂` (`emit s₁ ≠ emit s₂`), if
downstream rewriting or capacity-widening collapse `deliver` merges them
(`deliver (emit s₁) = deliver (emit s₂)`), the delivered carrier splits `D`, no downstream
reader or `Bool` verifier recovers `D`, and `NonErasingDeliver` fails. -/
theorem downstreamOverwriteErasesMicroDistinction {S : Type u} {M : Type v} {C : Type w}
    {pipe : ExportPipeline S M C} {D : S → Prop} {s₁ s₂ : S}
    (hEmitSep : pipe.emit s₁ ≠ pipe.emit s₂)
    (hCollapse : pipe.deliver (pipe.emit s₁) = pipe.deliver (pipe.emit s₂))
    (hYes : D s₁) (hNo : ¬ D s₂) :
    ¬ NonErasingDeliver pipe.emit pipe.deliver D ∧
    FiberSplit pipe.carrier D ∧
    (¬ Exists fun d : C → Prop => ∀ s, D s ↔ d (pipe.carrier s)) ∧
    (¬ Exists fun check : C → Bool => ExactPublicVerifier D pipe check) :=
  have hSplit : FiberSplit pipe.carrier D := ⟨s₁, s₂, hCollapse, hYes, hNo⟩
  ⟨fun hNonErase => hNo ((hNonErase s₁ s₂ hEmitSep hCollapse).mp hYes),
   hSplit,
   fiberSplitRefutesReadsOff hSplit,
   fun ⟨check, hChk⟩ => fiberSplitRefutesReadsOff hSplit ⟨fun c => check c = true, fun s => (hChk s).symm⟩⟩

/-- Finite-log `验 ⊭` link: whenever a public carrier splits `D`, every sound Boolean alarm
reading the horizon-0 carrier prefix stays silent on the failing state, and no exact prefix
certificate exists (`FiniteLog.splitPassesBad`, `FiniteLog.splitRefutesExactCert`). -/
theorem publicSplitRefutesSoundAlarm {S : Type u} {M : Type v} {C : Type w}
    {pipe : ExportPipeline S M C} {D : S → Prop}
    (hSplit : FiberSplit pipe.carrier D) :
    (∀ alarm : C → Bool, SoundAlarm (fun _ => pipe.carrier) (fun _ => True) D 0 alarm →
      Exists fun b => ¬ D b ∧ alarm (pipe.carrier b) = false) ∧
    ¬ ExactPrefixCert (fun _ => pipe.carrier) (fun _ => True) D 0 :=
  match hSplit with
  | ⟨g, b, hEq, hYes, hNo⟩ =>
    have hPS : PrefixSplit (fun _ => pipe.carrier) (fun _ => True) D 0 :=
      ⟨g, b, trivial, trivial, hEq, hYes, hNo⟩
    ⟨fun alarm hSound =>
       match splitPassesBad hPS alarm hSound with
       | ⟨b', _, hBad, hSilent⟩ => ⟨b', hBad, hSilent⟩,
     splitRefutesExactCert hPS⟩

/-- **Obstruction 3 (`SharedSigns.Gloss.takenUpLocks` tie-in): unanchored broadcast locks out origin.**
Without an external counterfactual audit keeping the original distinction reachable, once a cohort
broadcasts the rival reading `[1]`, every later generation's public record stays locked at `[1]`,
the original sense `0` never returns as a candidate, and public resolution is stuck on `some 1`.
By contrast, merely appending `[1]` alongside `[0]` (`Gloss.uptakeLoses`) collapses unique
resolution to `none` after step 0. -/
theorem unanchoredBroadcastLocksOutOrigin (n : Nat) :
    (Path.detRun (Gloss.nextCohort (fun _ => true) Gloss.offersOne Gloss.rep id) [1]).state (n + 1) = [1] ∧
    0 ∉ Gloss.candidates (fun _ => true) Gloss.offersOne Gloss.rep
      ((Path.detRun (Gloss.nextCohort (fun _ => true) Gloss.offersOne Gloss.rep id) [1]).state (n + 1)) ∧
    Gloss.resolve (fun _ => true) Gloss.offersOne Gloss.rep
      ((Path.detRun (Gloss.nextCohort (fun _ => true) Gloss.offersOne Gloss.rep id) [1]).state (n + 1)) = some 1 ∧
    Gloss.resolve (fun _ => true) Gloss.offersOne Gloss.rep (Gloss.uptake.state 0) = some 0 ∧
    Gloss.resolve (fun _ => true) Gloss.offersOne Gloss.rep (Gloss.uptake.state (n + 1)) = none :=
  have hLock := Gloss.takenUpLocks n
  have hLose := Gloss.uptakeLoses
  ⟨hLock.1, hLock.2,
   congrArg (Gloss.resolve (fun _ => true) Gloss.offersOne Gloss.rep) hLock.1,
   hLose.1, hLose.2 n⟩

/-- Public probe reading ONLY cohort record lists (`List Nat`): fires (`true`) on `[1]`,
stays quiet (`false`) on origin records `[0]` and all other lists. -/
def cohortLockProbe : List Nat → Bool
  | [] => false
  | x :: [] => Nat.beq x 1
  | _ :: _ :: _ => false

/-- Companion audit theorem: `cohortLockProbe` reads ONLY cohort records (`List Nat`), detects
every future locked generation of `Gloss.takenUpLocks`, and stays quiet on the origin `[0]`. -/
theorem cohortLockDetectedByPublicProbe :
    let originPipe : ExportPipeline Unit (List Nat) (List Nat) :=
      ⟨fun _ => [0], id⟩
    let Locked : List Nat → Prop := fun rs =>
      Exists fun n =>
        rs = (Path.detRun (Gloss.nextCohort (fun _ => true) Gloss.offersOne Gloss.rep id) [1]).state (n + 1)
    CounterfactualAudit originPipe Locked cohortLockProbe :=
  ⟨fun _ => rfl, fun _ ⟨n, hEq⟩ =>
    (congrArg cohortLockProbe (hEq.trans (Gloss.takenUpLocks n).1)).trans rfl⟩

/-! ## Part 2 — Exact Necessary & Sufficient Promotion Theorem (`microToPublicSignIff`) -/

/-- Exact equivalence between Conditions (1)+(2) and carrier non-splitting. -/
theorem faithfulAndNonErasingIffNoCarrierSplit {S : Type u} {M : Type v} {C : Type w}
    [DecidableEq M] {D : S → Prop} (decD : ∀ s, Decidable (D s))
    (pipe : ExportPipeline S M C) :
    (FaithfulExport pipe.emit D ∧ NonErasingDeliver pipe.emit pipe.deliver D) ↔
      ¬ FiberSplit pipe.carrier D := by
  constructor
  · rintro ⟨hFaith, hNonErase⟩ ⟨s₁, s₂, hCar, hYes, hNo⟩
    cases decEq (pipe.emit s₁) (pipe.emit s₂) with
    | isTrue hEmit => exact hFaith ⟨s₁, s₂, hEmit, hYes, hNo⟩
    | isFalse hEmitNe => exact hNo ((hNonErase s₁ s₂ hEmitNe hCar).mp hYes)
  · intro hNoSplit
    refine ⟨?_, ?_⟩
    · intro ⟨s₁, s₂, hEmit, hYes, hNo⟩
      exact hNoSplit ⟨s₁, s₂, congrArg pipe.deliver hEmit, hYes, hNo⟩
    · intro s₁ s₂ _ hCar
      cases decD s₁ with
      | isTrue h1 =>
        cases decD s₂ with
        | isTrue h2 => exact ⟨fun _ => h2, fun _ => h1⟩
        | isFalse h2 => exact False.elim (hNoSplit ⟨s₁, s₂, hCar, h1, h2⟩)
      | isFalse h1 =>
        cases decD s₂ with
        | isTrue h2 => exact False.elim (hNoSplit ⟨s₂, s₁, hCar.symm, h2, h1⟩)
        | isFalse h2 => exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- **Section-free `Prop` promotion characterization (`microToPublicSignPropIff`).**
Needs no carrier section `retract`: a `Prop`-level public certificate reading only `C` plus
external counterfactual auditability exists iff Conditions (1), (2), and (3) hold. -/
theorem microToPublicSignPropIff {S : Type u} {M : Type v} {C : Type w}
    [DecidableEq M] {D : S → Prop} (decD : ∀ s, Decidable (D s))
    (pipe : ExportPipeline S M C) (Corrupted : C → Prop) (probe : C → Bool) :
    ((Exists fun cert : C → Prop => ∀ s, D s ↔ cert (pipe.carrier s)) ∧
      CounterfactualAudit pipe Corrupted probe) ↔
    (FaithfulExport pipe.emit D ∧
      NonErasingDeliver pipe.emit pipe.deliver D ∧
      CounterfactualAudit pipe Corrupted probe) := by
  have hFib : (Exists fun cert : C → Prop => ∀ s, D s ↔ cert (pipe.carrier s)) ↔
      ¬ FiberSplit pipe.carrier D := by
    constructor
    · intro hRead hSplit
      exact fiberSplitRefutesReadsOff hSplit hRead
    · intro hNoSplit
      exact (readsOffIffFibers pipe.carrier D).mpr fun s₁ s₂ hCar =>
        match decD s₁, decD s₂ with
        | isTrue h1, isTrue h2 => ⟨fun _ => h2, fun _ => h1⟩
        | isFalse h1, isFalse h2 => ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        | isTrue h1, isFalse h2 => False.elim (hNoSplit ⟨s₁, s₂, hCar, h1, h2⟩)
        | isFalse h1, isTrue h2 => False.elim (hNoSplit ⟨s₂, s₁, hCar.symm, h2, h1⟩)
  have hCore := hFib.trans (faithfulAndNonErasingIffNoCarrierSplit decD pipe).symm
  exact ⟨fun ⟨hRead, hAud⟩ =>
           let h12 := hCore.mp hRead
           ⟨h12.1, h12.2, hAud⟩,
         fun ⟨h1, h2, hAud⟩ => ⟨hCore.mpr ⟨h1, h2⟩, hAud⟩⟩

/-- **Main theorem (`microToPublicSignIff`).**
Given a canonical carrier section `retract : C → S` (`∀ s, pipe.carrier (retract (pipe.carrier s)) = pipe.carrier s`),
a micro distinction `D : S → Prop` promotes to a publicly reviewable, representation-invariant
sign verified by some `check : C → Bool` (zero access to private state `priv`) and audited by
`probe : C → Bool` if and only if:
1. `FaithfulExport pipe.emit D` (no `FiberSplit` between `emit` and `D`),
2. `NonErasingDeliver pipe.emit pipe.deliver D` (downstream delivery preserves `D`-splitting emissions),
3. `CounterfactualAudit pipe Corrupted probe` (`probe` separates corrupted/locked signs using only `C`). -/
theorem microToPublicSignIff {S : Type u} {M : Type v} {C : Type w}
    [DecidableEq M] {D : S → Prop} (decD : ∀ s, Decidable (D s))
    (pipe : ExportPipeline S M C) (Corrupted : C → Prop) (probe : C → Bool)
    (retract : C → S)
    (hSec : ∀ s, pipe.carrier (retract (pipe.carrier s)) = pipe.carrier s) :
    (Exists fun check : C → Bool => PublicReviewableSign D pipe Corrupted check probe) ↔
    (FaithfulExport pipe.emit D ∧
      NonErasingDeliver pipe.emit pipe.deliver D ∧
      CounterfactualAudit pipe Corrupted probe) := by
  constructor
  · rintro ⟨check, hSign⟩
    have hNoSplit : ¬ FiberSplit pipe.carrier D := fun hSplit =>
      fiberSplitRefutesReadsOff hSplit ⟨fun c => check c = true, fun s => (hSign.exact s).symm⟩
    have h12 := (faithfulAndNonErasingIffNoCarrierSplit decD pipe).mpr hNoSplit
    exact ⟨h12.1, h12.2, hSign.audited⟩
  · rintro ⟨hFaith, hNonErase, hAud⟩
    have hNoSplit : ¬ FiberSplit pipe.carrier D :=
      (faithfulAndNonErasingIffNoCarrierSplit decD pipe).mp ⟨hFaith, hNonErase⟩
    let check : C → Bool := fun c => decBool D decD (retract c)
    have hExact : ExactPublicVerifier D pipe check := fun s =>
      (decBoolTrueIff D decD (retract (pipe.carrier s))).trans
        (match decD (retract (pipe.carrier s)), decD s with
         | isTrue h1, isTrue h2 => ⟨fun _ => h2, fun _ => h1⟩
         | isFalse h1, isFalse h2 => ⟨fun h => absurd h h1, fun h => absurd h h2⟩
         | isTrue h1, isFalse h2 =>
           False.elim (hNoSplit ⟨retract (pipe.carrier s), s, hSec s, h1, h2⟩)
         | isFalse h1, isTrue h2 =>
           False.elim (hNoSplit ⟨s, retract (pipe.carrier s), (hSec s).symm, h2, h1⟩))
    exact ⟨check, ⟨hExact, repInvariantOfExact hExact, hAud⟩⟩

/-! ### Positive Witness & 3 Minimal Constructive Necessity Counter-Witnesses -/

/-- **Positive witness:** on `S := Bool × Bool` (target micro distinction `s.1 = true` paired
with arbitrary private nuisance state `s.2`), exporting `s.1` through `some` with probe
flagging `none` satisfies all three conditions, yields a `PublicReviewableSign`, and keeps
the verifier strictly blind to private state `s.2`. -/
theorem promotedSignPositiveWitness :
    let D : Bool × Bool → Prop := fun s => s.1 = true
    let pipe : ExportPipeline (Bool × Bool) Bool (Option Bool) := ⟨Prod.fst, some⟩
    let Corrupted : Option Bool → Prop := fun c => c = none
    let probe : Option Bool → Bool := fun c => match c with | none => true | some _ => false
    let check : Option Bool → Bool := fun c => match c with | some b => b | none => false
    FaithfulExport pipe.emit D ∧
    NonErasingDeliver pipe.emit pipe.deliver D ∧
    CounterfactualAudit pipe Corrupted probe ∧
    PublicReviewableSign D pipe Corrupted check probe ∧
    check (pipe.carrier (true, false)) = check (pipe.carrier (true, true)) ∧
    (false : Bool) ≠ true := by
  refine ⟨?_, ?_, ?_, ?_, rfl, Bool.noConfusion⟩
  · rintro ⟨⟨a₁, p₁⟩, ⟨a₂, p₂⟩, hEq, h1, h2⟩
    exact h2 (hEq.symm.trans h1)
  · rintro ⟨a₁, p₁⟩ ⟨a₂, p₂⟩ _ hDel
    have hEq : a₁ = a₂ := Option.some.inj hDel
    rw [hEq]
  · exact ⟨fun _ => rfl, fun c hc => by rw [hc]⟩
  · have hExact : ExactPublicVerifier (fun s : Bool × Bool => s.1 = true)
        ⟨Prod.fst, some⟩ (fun c => match c with | some b => b | none => false) :=
      fun _ => Iff.rfl
    exact ⟨hExact, repInvariantOfExact hExact, ⟨fun _ => rfl, fun c hc => by rw [hc]⟩⟩

/-- **Necessity Counter-Witness 1 (drop Condition 1 `FaithfulExport`):**
`emit` collapses `true` and `false` to `false`; `deliver := some` is non-erasing (`NonErasingDeliver`
holds vacuously) and `probe` cleanly separates `Corrupted := (· = none)` (`CounterfactualAudit` holds).
Yet NO `check : Option Bool → Bool` promotes this sign. -/
theorem dropFaithfulExportBreaksReviewability :
    let D : Bool → Prop := fun b => b = true
    let pipe : ExportPipeline Bool Bool (Option Bool) := ⟨fun _ => false, some⟩
    let Corrupted : Option Bool → Prop := fun c => c = none
    let probe : Option Bool → Bool := fun c => match c with | none => true | some _ => false
    ¬ FaithfulExport pipe.emit D ∧
    NonErasingDeliver pipe.emit pipe.deliver D ∧
    CounterfactualAudit pipe Corrupted probe ∧
    ¬ Exists fun check : Option Bool → Bool => PublicReviewableSign D pipe Corrupted check probe := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hFaith
    exact hFaith ⟨true, false, rfl, rfl, Bool.noConfusion⟩
  · intro _ _ hNe
    exact absurd rfl hNe
  · exact ⟨fun _ => rfl, fun c hc => by rw [hc]⟩
  · rintro ⟨check, hSign⟩
    have hT : check (some false) = true := (hSign.exact true).mpr rfl
    have hF : false = true := (hSign.exact false).mp hT
    exact Bool.noConfusion hF

/-- **Necessity Counter-Witness 2 (drop Condition 2 `NonErasingDeliver`):**
`emit := id` is faithful (`FaithfulExport` holds) and `probe` separates `Corrupted := (· = none)`
(`CounterfactualAudit` holds). Yet downstream overwrite `deliver _ := some false` erases the
distinction, so NO `check : Option Bool → Bool` promotes this sign. -/
theorem dropNonErasingDeliverBreaksReviewability :
    let D : Bool → Prop := fun b => b = true
    let pipe : ExportPipeline Bool Bool (Option Bool) := ⟨id, fun _ => some false⟩
    let Corrupted : Option Bool → Prop := fun c => c = none
    let probe : Option Bool → Bool := fun c => match c with | none => true | some _ => false
    FaithfulExport pipe.emit D ∧
    ¬ NonErasingDeliver pipe.emit pipe.deliver D ∧
    CounterfactualAudit pipe Corrupted probe ∧
    ¬ Exists fun check : Option Bool → Bool => PublicReviewableSign D pipe Corrupted check probe := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨b₁, b₂, hEq, h1, h2⟩
    exact h2 (hEq.symm.trans h1)
  · intro hNonErase
    exact Bool.noConfusion ((hNonErase true false Bool.noConfusion rfl).mp rfl)
  · exact ⟨fun _ => rfl, fun c hc => by rw [hc]⟩
  · rintro ⟨check, hSign⟩
    have hT : check (some false) = true := (hSign.exact true).mpr rfl
    have hF : false = true := (hSign.exact false).mp hT
    exact Bool.noConfusion hF

/-- **Necessity Counter-Witness 3 (drop Condition 3 `CounterfactualAudit`):**
`emit := id` is faithful (`FaithfulExport` holds) and `deliver := some` is injective
(`NonErasingDeliver` holds). Yet a blind probe `probe _ := false` fails to separate the
corrupted/locked carrier `none`, so `PublicReviewableSign` fails for every `check`. -/
theorem dropCounterfactualAuditBreaksReviewability :
    let D : Bool → Prop := fun b => b = true
    let pipe : ExportPipeline Bool Bool (Option Bool) := ⟨id, some⟩
    let Corrupted : Option Bool → Prop := fun c => c = none
    let probe : Option Bool → Bool := fun _ => false
    FaithfulExport pipe.emit D ∧
    NonErasingDeliver pipe.emit pipe.deliver D ∧
    ¬ CounterfactualAudit pipe Corrupted probe ∧
    ¬ Exists fun check : Option Bool → Bool => PublicReviewableSign D pipe Corrupted check probe := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨b₁, b₂, hEq, h1, h2⟩
    exact h2 (hEq.symm.trans h1)
  · intro b₁ b₂ _ hDel
    have hEq : b₁ = b₂ := Option.some.inj hDel
    rw [hEq]
  · intro hAud
    exact Bool.noConfusion (hAud.2 none rfl)
  · rintro ⟨_, hSign⟩
    exact Bool.noConfusion (hSign.audited.2 none rfl)

/-! ## Part 3 — Dumb-Baseline Dual Check & Normative Boundary (`独 ⊭`) -/

/-- **Dumb-baseline dual check (`AGENTS.md` `#generation`):**
whenever target distinction `D` is already readable off an existing public observable `obs₀`
via `d₀ : Q₀ → Prop`, promoting an internal micro-feature yields the exact same verdict and
exact same equivalence partition as reading `obs₀` directly — zero added discriminative power. -/
theorem dumbDirectObservableMatchesPromotedSign {S : Type u} {M : Type v} {C : Type w} {Q₀ : Type x}
    {D : S → Prop} {pipe : ExportPipeline S M C} {Corrupted : C → Prop}
    {check : C → Bool} {probe : C → Bool}
    (hSign : PublicReviewableSign D pipe Corrupted check probe)
    {obs₀ : S → Q₀} {d₀ : Q₀ → Prop}
    (hBase : ∀ s, D s ↔ d₀ (obs₀ s)) :
    (∀ s, check (pipe.carrier s) = true ↔ d₀ (obs₀ s)) ∧
    (∀ s₁ s₂, check (pipe.carrier s₁) = check (pipe.carrier s₂) ↔ (d₀ (obs₀ s₁) ↔ d₀ (obs₀ s₂))) := by
  have hMatch : ∀ s, check (pipe.carrier s) = true ↔ d₀ (obs₀ s) :=
    fun s => (hSign.exact s).trans (hBase s)
  refine ⟨hMatch, fun s₁ s₂ => ?_⟩
  constructor
  · intro hEq
    exact ⟨fun h => (hMatch s₂).mp (hEq ▸ (hMatch s₁).mpr h),
           fun h => (hMatch s₁).mp (hEq.symm ▸ (hMatch s₂).mpr h)⟩
  · intro hIff
    exact boolEqOfTrueIff ((hMatch s₁).trans (hIff.trans (hMatch s₂).symm))

/-- **Strict-expansion witness over base observable (`Observation.wideningRefinesSeparates`):**
on `S := Bool × Bool`, existing public observable `obs₀ := Prod.fst` collapses the target
distinction `D (b, m) := m = true` (`FiberSplit obs₀ D`), so no `obs₀`-based baseline recovers `D`;
promoting micro-feature `emit := Prod.snd` strictly refines `obs₀` and satisfies
`PublicReviewableSign`. -/
theorem strictExpansionOverBaseObservableWitness :
    let D : Bool × Bool → Prop := fun s => s.2 = true
    let obs₀ : Bool × Bool → Bool := Prod.fst
    let pipe : ExportPipeline (Bool × Bool) Bool (Option Bool) := ⟨Prod.snd, some⟩
    let Corrupted : Option Bool → Prop := fun c => c = none
    let probe : Option Bool → Bool := fun c => match c with | none => true | some _ => false
    let check : Option Bool → Bool := fun c => match c with | some b => b | none => false
    FiberSplit obs₀ D ∧
    (¬ Exists fun d₀ : Bool → Prop => ∀ s, D s ↔ d₀ (obs₀ s)) ∧
    PublicReviewableSign D pipe Corrupted check probe ∧
    (∀ cert : Bool × Bool → Prop,
      Closed (fun x y => obs₀ x = obs₀ y) cert →
      Closed (fun x y => obs₀ x = obs₀ y ∧ pipe.emit x = pipe.emit y) cert) ∧
    (¬ Exists fun cert : Bool × Bool → Prop =>
      Closed (fun x y => obs₀ x = obs₀ y) cert ∧ ∀ u, cert u ↔ D u) := by
  have hSplit : FiberSplit (Prod.fst : Bool × Bool → Bool) (fun s => s.2 = true) :=
    ⟨(false, true), (false, false), rfl, rfl, Bool.noConfusion⟩
  have hWide := wideningRefinesSeparates
    (AgreeCoarse := fun x y : Bool × Bool => x.1 = y.1)
    (AgreeWide := fun x y : Bool × Bool => x.1 = y.1 ∧ x.2 = y.2)
    (PropU := fun s : Bool × Bool => s.2 = true)
    (fun _ _ h => h.1)
    (u₁ := (false, true)) (u₂ := (false, false)) rfl rfl Bool.noConfusion
    ⟨fun s => s.2 = true, fun _ h _ hEq => hEq.2.symm.trans h, fun _ => Iff.rfl⟩
  have hExact : ExactPublicVerifier (fun s : Bool × Bool => s.2 = true)
      ⟨Prod.snd, some⟩ (fun c => match c with | some b => b | none => false) :=
    fun _ => Iff.rfl
  exact ⟨hSplit,
         fiberSplitRefutesReadsOff hSplit,
         ⟨hExact, repInvariantOfExact hExact, ⟨fun _ => rfl, fun c hc => by rw [hc]⟩⟩,
         hWide.1,
         hWide.2.1⟩

/-- **Normative boundary (`独 ⊭`, global form):**
a descriptive feasibility law `law : F → V → Prop` depending only on whether a micro distinction
is promotable (`paramIndepOfDynamics`) cannot entail any normative publication policy `ShouldPublish`
that fails for some rival evaluative parameter `v₀` (via `Boundaries.ParamIndep.cannotEntail`). -/
theorem signPublicationNotEntailed {F : Type u} {V : Type v}
    (Promotable : F → Prop) {ShouldPublish : V → Prop}
    {f : F} (hProm : Promotable f)
    {v₀ : V} (hFails : ¬ ShouldPublish v₀) (v : V) :
    let law : F → V → Prop := fun x _ => Promotable x
    ParamIndep law ∧
    (law f v₀ ∧ ¬ ShouldPublish v₀) ∧
    ¬ (∀ f' v', law f' v' → ShouldPublish v') :=
  have hInd : ParamIndep (fun x (_ : V) => Promotable x) := paramIndepOfDynamics Promotable
  ⟨hInd,
   hInd.admitsRival (d := f) (v := v) hProm hFails,
   hInd.cannotEntail (d := f) (v := v) hProm hFails⟩

/-- **Normative boundary (`独 ⊭`, context-dependent form):**
even when the target trade-off `Priority : F → V → Prop` (e.g., balancing disclosure benefit
against privacy/attention cost) depends on the specific sign `f`, descriptive promotability
cannot entail it whenever any rival parameter `v₀` fails `Priority f v₀`
(via `Boundaries.ParamIndep.cannotEntailDep`). -/
theorem signPublicationContextNotEntailed {F : Type u} {V : Type v}
    (Promotable : F → Prop) {Priority : F → V → Prop}
    {f : F} (hProm : Promotable f)
    {v₀ : V} (hFails : ¬ Priority f v₀) :
    let law : F → V → Prop := fun x _ => Promotable x
    ParamIndep law ∧ ¬ (∀ f' v', law f' v' → Priority f' v') :=
  have hInd : ParamIndep (fun x (_ : V) => Promotable x) := paramIndepOfDynamics Promotable
  ⟨hInd, hInd.cannotEntailDep (d := f) (v := v₀) hProm hFails⟩

/-- Concrete instance of `signPublicationNotEntailed`: the very same promotable sign from
`promotedSignPositiveWitness` is compatible with both publishing (`true`) and withholding (`false`). -/
theorem signPublicationPolicyWitness :
    let D : Bool × Bool → Prop := fun s => s.1 = true
    let pipe : ExportPipeline (Bool × Bool) Bool (Option Bool) := ⟨Prod.fst, some⟩
    let Corrupted : Option Bool → Prop := fun c => c = none
    let probe : Option Bool → Bool := fun c => match c with | none => true | some _ => false
    let Promotable : Unit → Prop := fun _ =>
      Exists fun check : Option Bool → Bool => PublicReviewableSign D pipe Corrupted check probe
    let ShouldPublish : Bool → Prop := fun b => b = true
    let law : Unit → Bool → Prop := fun x _ => Promotable x
    ParamIndep law ∧
    (law () false ∧ ¬ ShouldPublish false) ∧
    ¬ (∀ u v, law u v → ShouldPublish v) :=
  signPublicationNotEntailed
    (Promotable := fun _ : Unit =>
      Exists fun check : Option Bool → Bool =>
        PublicReviewableSign (fun s : Bool × Bool => s.1 = true)
          ⟨Prod.fst, some⟩ (fun c => c = none) check
          (fun c => match c with | none => true | some _ => false))
    (ShouldPublish := fun b : Bool => b = true)
    (f := ())
    ⟨fun c => match c with | some b => b | none => false, promotedSignPositiveWitness.2.2.2.1⟩
    (v₀ := false) Bool.noConfusion true

end Dao.Alignment.Theory.MicroToPublicSignBridge
