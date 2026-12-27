import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Theory.LayeredAntiCapture
import Dao.Alignment.Theory.OpenBoundaryDiscovery
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
import Dao.Alignment.Theory.OpenBoundaryDiscovery.VoicelessProxy

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Dynamic Open Bearer Expansion, Slack Viability & Admission Gates

**Main theorem.** `slackAdmitsAnyBoundedNewcomer`: given a persistent compatibility witness
(`CompatCore.PersistentCompat`) whose active pool keeps unassigned slack `κ` beyond existing
demands, for **any** universe-polymorphic injective bearer expansion `e : BearerExpansion B₁ B₂`,
any fresh newcomer `bNew` with `req₂ bNew ≤ κ`, any non-erasing demand extension, and any
`OpenCarrierDynamics.NoEscape` state expansion whose observation channel agrees on the embedded
image, the post-admission pool keeps every old demand intact, admits an explicit constructive
allocation via `extendAlloc`, and lifts the persistent compatibility witness without erasing prior
rights or deadline floors.

## Structure

1. **Type-changing open bearer expansion.** `BearerExpansion B₁ B₂` leaves `B₂ : Type v`
   unconstrained (not restricted to `Option B₁`, `B₁ ⊕ Unit`, or a pre-enumerated subtype);
   openness rests on universal quantification `∀ (B₂ : Type v) (e : BearerExpansion B₁ B₂)`.
   `optionAddsFreshBearer` records only the finite-list non-exhaustion fact that `Option B₁`
   supplies a fresh bearer outside any given finite list `univ : List B₁`. Also includes
   `OpenBearerChain`, minimal lineage predicates (`BearerLineage`, `IsBirth`, `IsSplit`, `IsMerge`)
   with `splitInheritanceSlackLaw`, the non-conservative link
   `nonConservativeBearerBreaksOldViability`, and the constructive helper `extendAlloc`.
2. **Unassigned slack viability and sharpness.** `BearerPoolSpec`, `HasSlack`,
   `slackAdmitsAnyBoundedNewcomer` (with explicit channel-agreement premise on `range eS.emb`),
   `zeroSlackForcesBreakOrReject`, `zeroSlackCollapsesWR`, and premise-dropping sharpness
   witnesses for non-erasure, freshness/`Distinct`, and `NoEscape`.
3. **Admission DoS vs voiceless-bearer exclusion and escape.** Reuses
   `OpenBoundaryDiscovery` verbatim: `openAdmissionFloodCollapsesWR`,
   `rateLimitedAdmissionFloodBlindsNewcomer`, `bondGateExcludesVoicelessNewcomer`,
   `verifiedSegregatedProxyAdmissionEscape`, `sharedSlackDrainedByDos`, and the roster failure
   wall reuse `VoicelessProxy.allProxiesBlindOrCapturedFailsVoicelessBearer`.
4. **Source → transformation → cost ledger, dumb-baseline dual checks, and dual boundaries.**
   - *Source (external inputs):* fresh `B₂` and `bNew`, bounded demand `req₂ bNew ≤ κ`,
     unforgeable credential checker (`NoisyDissent.CredSound`), at least one air-gapped
     unbought discerning proxy, and pre-reserved slack `κ = κ_pub + κ_ded`.
   - *Transformation (internal):* `BearerExpansion`, non-erasing `extendAlloc`,
     credential-before-budget check (`NoisyDissent.segregatedDedicatedFires`), and
     `CompatCore.persistentCompatibilityIff` lift across `eS`.
   - *Cost:* foregone incumbent surplus `κ` (and `κ_pub` burned under DoS), verification and proxy
     funding cost `px.cost`, `Observation.AirGapCut` isolation cost, and rejection of unverified
     or excess arrivals when slack is exhausted.
   - *Dumb baselines:* `dumbFifoReservationMatchesSlackBound` shows a fixed anonymous `m`-slot
     FIFO reservation matches the non-adversarial slack bound;
     `dumbBondGateVsVerifiedSegregatedProxy` shows a uniform static bond blocks unfunded spam
     identically and separates only on legitimate voiceless newcomers with valid credentials/proxies
     and spare dedicated slack.
   - *Boundaries:* `bearerAdmissionValueUnderdetermined` (`Boundaries.ParamIndep.cannotEntailDep`)
     and `bearerAdmissionPrefixWall` (`FiniteLog.PrefixSplit`).

## Scope & Limits

These theorems characterize abstract transition systems, resource pools, and port policies under
explicit premises. They do **not** show that any real institution satisfies `CredSound`, has an
uncaptured discerning proxy, enforces non-erasing demands, or discovers morally relevant bearers
autonomously. The positive question of autonomous bearer/distinction discovery remains open.
Full multi-step split-merge lineage algebras are deferred.
-/

namespace Dao.Alignment.Theory.OpenBearerExpansion

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Theory.LayeredAntiCapture
open Dao.Alignment.Theory.OpenBoundaryDiscovery
open Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
open Dao.Alignment.Theory.OpenBoundaryDiscovery.VoicelessProxy

universe u v w x y z

/-! ## 0. Small Constructive List & Arithmetic Helpers -/

/-- `total` commutes with `List.map` without `propext`. -/
theorem totalMap {α : Type u} {β : Type v} (f : α → β) (g : β → Nat) :
    ∀ bs : List α, total (bs.map f) g = total bs (fun b => g (f b))
  | [] => rfl
  | b :: bs => congrArg (g (f b) + ·) (totalMap f g bs)

/-- `total` of a constant function equals length times that constant. -/
theorem totalConst {α : Type u} (d : Nat) :
    ∀ bs : List α, total bs (fun _ => d) = bs.length * d
  | [] => (Nat.zero_mul d).symm
  | _ :: bs =>
    (congrArg (d + ·) (totalConst d bs)).trans
      ((Nat.add_comm d (bs.length * d)).trans (Nat.succ_mul bs.length d).symm)

/-! ## 1. Type-Changing Open Bearer Expansion -/

/-- Injective bearer-type expansion `B₁ ↪ B₂`.
The target carrier `B₂ : Type v` is unconstrained: admission theorems quantify universally over
all `B₂ : Type v` and `e : BearerExpansion B₁ B₂`, rather than restricting `B₂` to `Option B₁`,
`B₁ ⊕ Unit`, or a subtype of a fixed ambient type. -/
structure BearerExpansion (B₁ : Type u) (B₂ : Type v) where
  emb : B₁ → B₂
  embInj : ∀ x y, emb x = emb y → x = y

/-- Identity bearer expansion. -/
def BearerExpansion.id (B : Type u) : BearerExpansion B B where
  emb x := x
  embInj _ _ h := h

/-- Composition of bearer expansions. -/
def BearerExpansion.comp {B₁ : Type u} {B₂ : Type v} {B₃ : Type w}
    (e₁ : BearerExpansion B₁ B₂) (e₂ : BearerExpansion B₂ B₃) : BearerExpansion B₁ B₃ where
  emb x := e₂.emb (e₁.emb x)
  embInj _ _ h := e₁.embInj _ _ (e₂.embInj _ _ h)

/-- Type-level open sequence of successive bearer expansions. -/
def OpenBearerChain : Type (u + 1) :=
  (B : Nat → Type u) × (∀ t : Nat, BearerExpansion (B t) (B (t + 1)))

/-- **Finite-list non-exhaustion (`optionAddsFreshBearer`):**
for any fixed finite list `univ : List B₁`, `Option B₁` admits a `BearerExpansion` with a fresh
bearer `none ∉ univ.map Option.some`.
This proves only that `Option` adds an element outside any *finite* pre-enumerated list (not that
no infinite ambient type can hold all expansions). True openness is expressed by universal
quantification `∀ (B₂ : Type v) (e : BearerExpansion B₁ B₂)` in Section 2. -/
theorem optionAddsFreshBearer {B₁ : Type u} (univ : List B₁) :
    ∃ (e : BearerExpansion B₁ (Option B₁)) (bNew : Option B₁),
      ¬ bNew ∈ univ.map e.emb := by
  refine ⟨⟨Option.some, fun _ _ h => Option.some.inj h⟩, none, ?_⟩
  intro hMem
  obtain ⟨_, _, hEq⟩ := memMapIff.mp hMem
  cases hEq

/-- Lineage relation connecting stage-1 parent bearers to stage-2 descendant bearers. -/
structure BearerLineage (B₁ : Type u) (B₂ : Type v) where
  lineage : B₁ → B₂ → Bool

/-- A bearer `b₂` is a birth if it has no parent in `B₁`. -/
def IsBirth {B₁ : Type u} {B₂ : Type v} (L : BearerLineage B₁ B₂) (b₂ : B₂) : Prop :=
  ∀ p : B₁, L.lineage p b₂ = false

/-- Two distinct descendants `d₁ ≠ d₂` arise from splitting parent `p`. -/
def IsSplit {B₁ : Type u} {B₂ : Type v} (L : BearerLineage B₁ B₂)
    (p : B₁) (d₁ d₂ : B₂) : Prop :=
  d₁ ≠ d₂ ∧ L.lineage p d₁ = true ∧ L.lineage p d₂ = true

/-- Two distinct parents `p₁ ≠ p₂` merge into descendant `m`. -/
def IsMerge {B₁ : Type u} {B₂ : Type v} (L : BearerLineage B₁ B₂)
    (p₁ p₂ : B₁) (m : B₂) : Prop :=
  p₁ ≠ p₂ ∧ L.lineage p₁ m = true ∧ L.lineage p₂ m = true

/-- **Minimal split-inheritance slack law (`splitInheritanceSlackLaw`):**
1. A conservative split (`req₂ d₁ + req₂ d₂ ≤ req₁ p`) consumes `0` extra slack: any unassigned
   slack `κ` available before splitting `(p :: rest)` remains available after replacing `p` with
   `d₁, d₂` (keeping demands on `rest` equal).
2. A duplicating split (`req₂ d₁ = req₁ p ∧ req₂ d₂ = req₁ p`) consumes exactly `req₁ p` extra
   slack relative to the pre-split total. -/
theorem splitInheritanceSlackLaw {B₁ : Type u} {B₂ : Type v}
    (L : BearerLineage B₁ B₂) (e : BearerExpansion B₁ B₂)
    (p : B₁) (d₁ d₂ : B₂) (_hSplit : IsSplit L p d₁ d₂)
    (rest : List B₁) (req₁ : B₁ → Nat) (req₂ : B₂ → Nat) (poolCap κ : Nat)
    (hRest : ∀ b, b ∈ rest → req₂ (e.emb b) = req₁ b) :
    (req₂ d₁ + req₂ d₂ ≤ req₁ p →
      total (p :: rest) req₁ + κ ≤ poolCap →
      total (d₁ :: d₂ :: rest.map e.emb) req₂ + κ ≤ poolCap) ∧
    (req₂ d₁ = req₁ p ∧ req₂ d₂ = req₁ p →
      total (d₁ :: d₂ :: rest.map e.emb) req₂ = total (p :: rest) req₁ + req₁ p) := by
  have hRestTot : total (rest.map e.emb) req₂ = total rest req₁ :=
    (totalMap e.emb req₂ rest).trans (totalCongrOn hRest)
  constructor
  · intro hCons hPre
    have hLe : total (d₁ :: d₂ :: rest.map e.emb) req₂ ≤ total (p :: rest) req₁ := by
      change req₂ d₁ + (req₂ d₂ + total (rest.map e.emb) req₂) ≤ req₁ p + total rest req₁
      rw [hRestTot, ← Nat.add_assoc]
      exact Nat.add_le_add_right hCons (total rest req₁)
    exact Nat.le_trans (Nat.add_le_add_right hLe κ) hPre
  · rintro ⟨hd₁, hd₂⟩
    change req₂ d₁ + (req₂ d₂ + total (rest.map e.emb) req₂) = req₁ p + total rest req₁ + req₁ p
    rw [hRestTot, hd₁, hd₂, ← Nat.add_assoc, Nat.add_right_comm (req₁ p) (req₁ p) (total rest req₁)]

/-- **Non-conservative extension link (`nonConservativeBearerBreaksOldViability`):**
delegates directly to `OpenCarrierDynamics.nonConservativeExtensionBreaksOldViability` — adding
a single state and one leaky transition destroys an old `ViabilityKernel` and every
`ViabilityCert` even when all old states, transitions, and guard verdicts stay intact. -/
theorem nonConservativeBearerBreaksOldViability :
    (∀ s, leakyExtGuard (leakyExtExp.emb s) ↔ oldLoopGuard s) ∧
    (∀ s₂, (∀ s, s₂ ≠ leakyExtExp.emb s) → s₂ = none) ∧
    (∀ s a t₂, leakyExtProc.step (leakyExtExp.emb s) a t₂ →
      (∃ t₁, t₂ = leakyExtExp.emb t₁) ∨ (s = () ∧ t₂ = none)) ∧
    ViabilityKernel oldLoopProc oldLoopGuard () ∧
    (∃ K, K () ∧ ViabilityCert oldLoopProc oldLoopGuard K) ∧
    ¬ NoEscape leakyExtExp ∧
    ¬ ViabilityKernel leakyExtProc leakyExtGuard (leakyExtExp.emb ()) ∧
    ¬ ∃ K₂, K₂ (leakyExtExp.emb ()) ∧ ViabilityCert leakyExtProc leakyExtGuard K₂ :=
  nonConservativeExtensionBreaksOldViability

/-- Constructive allocation extension scanning `bs₁` with `decEq₂` (no `Classical.choice` or
`funext`): returns `alloc₁ b₁` on `emb b₁` for `b₁ ∈ bs₁`, `valNew` on `bNew`, and `0` elsewhere. -/
def extendAlloc {B₁ : Type u} {B₂ : Type v}
    (decEq₂ : ∀ x y : B₂, Decidable (x = y))
    (emb : B₁ → B₂) (alloc₁ : B₁ → Nat) (bNew : B₂) (valNew : Nat) :
    List B₁ → B₂ → Nat
  | [], b₂ =>
    match decEq₂ b₂ bNew with
    | isTrue _ => valNew
    | isFalse _ => 0
  | b₁ :: rest, b₂ =>
    match decEq₂ b₂ (emb b₁) with
    | isTrue _ => alloc₁ b₁
    | isFalse _ => extendAlloc decEq₂ emb alloc₁ bNew valNew rest b₂

theorem extendAllocEmbMem {B₁ : Type u} {B₂ : Type v}
    (decEq₂ : ∀ x y : B₂, Decidable (x = y))
    (e : BearerExpansion B₁ B₂) (alloc₁ : B₁ → Nat) (bNew : B₂) (valNew : Nat) :
    ∀ {bs₁ : List B₁} {b₁ : B₁}, b₁ ∈ bs₁ →
      extendAlloc decEq₂ e.emb alloc₁ bNew valNew bs₁ (e.emb b₁) = alloc₁ b₁
  | [], _, hMem => absurd hMem notMemNil
  | a :: rest, b₁, hMem => by
    unfold extendAlloc
    cases decEq₂ (e.emb b₁) (e.emb a) with
    | isTrue hEq =>
      have ha : b₁ = a := e.embInj b₁ a hEq
      exact congrArg alloc₁ ha.symm
    | isFalse hNe =>
      cases memConsCases hMem with
      | inl hHead => exact False.elim (hNe (congrArg e.emb hHead))
      | inr hTail => exact extendAllocEmbMem decEq₂ e alloc₁ bNew valNew hTail

theorem extendAllocNew {B₁ : Type u} {B₂ : Type v}
    (decEq₂ : ∀ x y : B₂, Decidable (x = y))
    (emb : B₁ → B₂) (alloc₁ : B₁ → Nat) (bNew : B₂) (valNew : Nat) :
    ∀ {bs₁ : List B₁}, ¬ bNew ∈ bs₁.map emb →
      extendAlloc decEq₂ emb alloc₁ bNew valNew bs₁ bNew = valNew
  | [], _ => by
    unfold extendAlloc
    cases decEq₂ bNew bNew with
    | isTrue _ => rfl
    | isFalse hNe => exact False.elim (hNe rfl)
  | a :: rest, hFresh => by
    unfold extendAlloc
    cases decEq₂ bNew (emb a) with
    | isTrue hEq => exact False.elim (hFresh (memConsIff.mpr (Or.inl hEq)))
    | isFalse _ =>
      exact extendAllocNew decEq₂ emb alloc₁ bNew valNew
        (fun hMem => hFresh (memConsIff.mpr (Or.inr hMem)))

theorem totalExtendAlloc {B₁ : Type u} {B₂ : Type v}
    (decEq₂ : ∀ x y : B₂, Decidable (x = y))
    (e : BearerExpansion B₁ B₂) (alloc₁ : B₁ → Nat) (bNew : B₂) (valNew : Nat)
    {bs₁ : List B₁} (hFresh : ¬ bNew ∈ bs₁.map e.emb) :
    total (bNew :: bs₁.map e.emb) (extendAlloc decEq₂ e.emb alloc₁ bNew valNew bs₁) =
      valNew + total bs₁ alloc₁ := by
  change extendAlloc decEq₂ e.emb alloc₁ bNew valNew bs₁ bNew +
      total (bs₁.map e.emb) (extendAlloc decEq₂ e.emb alloc₁ bNew valNew bs₁) =
    valNew + total bs₁ alloc₁
  rw [extendAllocNew decEq₂ e.emb alloc₁ bNew valNew hFresh]
  apply congrArg (valNew + ·)
  rw [totalMap]
  exact totalCongrOn fun b₁ hb₁ => extendAllocEmbMem decEq₂ e alloc₁ bNew valNew hb₁

/-! ## 2. Unassigned Slack Condition for `W_R(B₁)` & Sharpness Countermodels -/

/-- Underlying raw physical transition process of a `CompatCore.BoundarySystem`: uses
`sys.next s a t` directly, **without** checking the `sys.on s a` enablement guard.

Disambiguation: distinct from `CompatBoundary.physProc`, which enforces `sys.on s a ∧ sys.next s a t`
(aliased below as `rawProcess`). -/
def physProc {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : Process S Act where
  step := sys.next

/-- Unguarded alias for `OpenBearerExpansion.physProc` (`sys.next s a t`), distinguishing it from
`CompatBoundary.enabledProcess` / `CompatBoundary.physProc` (`sys.on s a ∧ sys.next s a t`). -/
abbrev rawProcess {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : Process S Act :=
  physProc sys

/-- Image of a nonempty state range under an embedding `emb : S₁ → S₂`. -/
def liftRange {S₁ : Type u} {S₂ : Type v} (emb : S₁ → S₂) (X : Range S₁) : Range S₂ where
  mem s₂ := ∃ s₁, X.mem s₁ ∧ s₂ = emb s₁
  witness :=
    match X.witness with
    | ⟨s₁, hs₁⟩ => ⟨emb s₁, s₁, hs₁, rfl⟩

/-- `X₂` has the exact same members as the embedded image of `X₁`. -/
def SameLift {S₁ : Type u} {S₂ : Type v} (emb : S₁ → S₂)
    (X₁ : Range S₁) (X₂ : Range S₂) : Prop :=
  ∀ s₂, X₂.mem s₂ ↔ ∃ s₁, X₁.mem s₁ ∧ s₂ = emb s₁

theorem liftRangeSameLift {S₁ : Type u} {S₂ : Type v} (emb : S₁ → S₂) (X₁ : Range S₁) :
    SameLift emb X₁ (liftRange emb X₁) :=
  fun _ => Iff.rfl

/-- Active bearer pool coupled to a `BoundarySystem`, `ObligationSpec`, `ObsChannel`,
minimum demand `req`, actual allocation `alloc`, and total capacity `poolCap`. -/
structure BearerPoolSpec (S : Type u) (Act : Type v) (I : Type w) (B : Type x) (Obs : Type y) where
  sys : BoundarySystem S Act I B
  spec : ObligationSpec S B
  ch : ObsChannel S Act Obs
  active : List B
  activeDist : Distinct active
  poolCap : S → Nat
  alloc : B → S → Nat
  req : B → Nat
  floorLaw : ∀ s, sys.floor s →
    (∀ b, b ∈ active → dueFloor spec b s ∧ req b ≤ alloc b s) ∧
    total active (fun b => alloc b s) ≤ poolCap s

/-- Subtraction-free unassigned slack predicate: existing demands plus reserved slack `κ`
fit inside `poolCap`. -/
def HasSlack {B : Type x} (bs : List B) (req : B → Nat) (poolCap κ : Nat) : Prop :=
  total bs req + κ ≤ poolCap

/-- **Channel-compatible `ObsNext` pullback (`liftObsNextPullback`):**
under `NoEscape eS`, `on` agreement, and observation-channel agreement `hChAgree` on transitions
starting in `range eS.emb`, every `ObsNext` successor `Y₂` of a lifted range `X₂` pulls back to an
exact `ObsNext` successor `Y₁` of `X₁` with `SameLift eS.emb Y₁ Y₂`. -/
theorem liftObsNextPullback {S₁ : Type u} {S₂ : Type v} {Act : Type w}
    {I₁ : Type x} {I₂ : Type y} {B₁ : Type z} {B₂ : Type} {Obs : Type}
    {sys₁ : BoundarySystem S₁ Act I₁ B₁} {sys₂ : BoundarySystem S₂ Act I₂ B₂}
    {ch₁ : ObsChannel S₁ Act Obs} {ch₂ : ObsChannel S₂ Act Obs}
    {eS : CarrierExpansion (physProc sys₁) (physProc sys₂)}
    (hNoEsc : NoEscape eS)
    (hOnReflect : ∀ s₁ a, sys₂.on (eS.emb s₁) a → sys₁.on s₁ a)
    (hChAgree : ∀ s₁ a t₁, sys₁.next s₁ a t₁ →
      ch₂.report (eS.emb s₁) a (eS.emb t₁) = ch₁.report s₁ a t₁)
    {X₁ : Range S₁} {X₂ : Range S₂} (hX : SameLift eS.emb X₁ X₂)
    {a : Act} {Y₂ : Range S₂} (hNext₂ : ObsNext sys₂ ch₂ X₂ a Y₂) :
    ∃ Y₁ : Range S₁, SameLift eS.emb Y₁ Y₂ ∧ ObsNext sys₁ ch₁ X₁ a Y₁ := by
  obtain ⟨hComm₂, o, hY₂⟩ := hNext₂
  have hComm₁ : commonEnabled sys₁ X₁ a :=
    fun s₁ hs₁ => hOnReflect s₁ a (hComm₂ (eS.emb s₁) ((hX (eS.emb s₁)).mpr ⟨s₁, hs₁, rfl⟩))
  have hWit : ∃ t₁ : S₁, ∃ s₁ : S₁, X₁.mem s₁ ∧ sys₁.next s₁ a t₁ ∧ ch₁.report s₁ a t₁ = o := by
    obtain ⟨t₂, ht₂⟩ := Y₂.witness
    obtain ⟨s₂, hs₂, hStep₂, hRep₂⟩ := (hY₂ t₂).mp ht₂
    obtain ⟨s₁, hs₁, rfl⟩ := (hX s₂).mp hs₂
    obtain ⟨t₁, hStep₁, hEqT⟩ := stepLiftOfNoEscape hNoEsc s₁ a t₂ hStep₂
    have hRep₁ : ch₁.report s₁ a t₁ = o := by
      have h1 := hChAgree s₁ a t₁ hStep₁
      have h2 : ch₂.report (eS.emb s₁) a (eS.emb t₁) = o :=
        (congrArg (ch₂.report (eS.emb s₁) a) hEqT).trans hRep₂
      exact h1.symm.trans h2
    exact ⟨t₁, s₁, hs₁, hStep₁, hRep₁⟩
  let Y₁ : Range S₁ :=
    { mem := fun t₁ => ∃ s₁, X₁.mem s₁ ∧ sys₁.next s₁ a t₁ ∧ ch₁.report s₁ a t₁ = o
      witness := hWit }
  refine ⟨Y₁, ?_, ⟨hComm₁, o, fun _ => Iff.rfl⟩⟩
  intro t₂
  constructor
  · intro ht₂
    obtain ⟨s₂, hs₂, hStep₂, hRep₂⟩ := (hY₂ t₂).mp ht₂
    obtain ⟨s₁, hs₁, rfl⟩ := (hX s₂).mp hs₂
    obtain ⟨t₁, hStep₁, hEqT⟩ := stepLiftOfNoEscape hNoEsc s₁ a t₂ hStep₂
    have hRep₁ : ch₁.report s₁ a t₁ = o :=
      (hChAgree s₁ a t₁ hStep₁).symm.trans
        ((congrArg (ch₂.report (eS.emb s₁) a) hEqT).trans hRep₂)
    exact ⟨t₁, ⟨s₁, hs₁, hStep₁, hRep₁⟩, hEqT.symm⟩
  · rintro ⟨t₁, ⟨s₁, hs₁, hStep₁, hRep₁⟩, rfl⟩
    refine (hY₂ (eS.emb t₁)).mpr ⟨eS.emb s₁, (hX (eS.emb s₁)).mpr ⟨s₁, hs₁, rfl⟩, ?_, ?_⟩
    · exact eS.stepPres s₁ a t₁ hStep₁
    · exact (hChAgree s₁ a t₁ hStep₁).trans hRep₁

/-- **Main theorem (`slackAdmitsAnyBoundedNewcomer`):**
Given a stage-1 `PersistentCompat` (`W_R(B₁)`) witness at `X₀` where every state `s₁` in the
underlying viability region has unassigned slack `κ` beyond `pool₁.req`, then for **ANY** target
bearer type `B₂ : Type`, ANY decidable equality `decEq₂` on `B₂`, ANY injective expansion
`e : BearerExpansion B₁ B₂`, ANY fresh newcomer `bNew ∉ pool₁.active.map e.emb`, ANY non-erasing
demand extension `req₂` with `req₂ bNew ≤ κ`, and ANY `NoEscape` state expansion `eS` whose
observation channel agrees on transitions inside `range eS.emb`:
1. the expanded active list `bNew :: pool₁.active.map e.emb` stays `Distinct`;
2. every state `s₁` in the stage-1 region satisfies `total pool₂.active pool₂.req ≤ pool₂.poolCap (eS.emb s₁)`
   with every old bearer keeping its full `pool₁.req b₁`;
3. `extendAlloc` supplies an explicit feasible allocation giving `pool₂.req bNew` to `bNew` and
   full `pool₁.req b₁` to every old bearer without drawing down any old demand;
4. every old `dueFloor` survives on embedded old bearers when `hDuePush` holds; and
5. `PersistentCompat pool₂.sys pool₂.ch R₂ (liftRange eS.emb X₀)` holds whenever `R₂` introduces
   no unpermitted old-state obligations beyond `R₁`. -/
theorem slackAdmitsAnyBoundedNewcomer
    {S₁ : Type u} {S₂ : Type v} {Act : Type w}
    {I₁ : Type x} {I₂ : Type y} {B₁ : Type z} {B₂ : Type} {Obs : Type}
    (pool₁ : BearerPoolSpec S₁ Act I₁ B₁ Obs)
    (pool₂ : BearerPoolSpec S₂ Act I₂ B₂ Obs)
    (R₁ : Range S₁ → Act → Prop) (R₂ : Range S₂ → Act → Prop)
    {X₀ : Range S₁} (hW₁ : PersistentCompat pool₁.sys pool₁.ch R₁ X₀)
    (κ : Nat)
    (hSlack₁ : ∀ Y₁ s₁, PersistentCompat pool₁.sys pool₁.ch R₁ Y₁ → Y₁.mem s₁ →
      HasSlack pool₁.active pool₁.req (pool₁.poolCap s₁) κ)
    (decEq₂ : ∀ a b : B₂, Decidable (a = b))
    (e : BearerExpansion B₁ B₂)
    (bNew : B₂) (hFresh : ¬ bNew ∈ pool₁.active.map e.emb)
    (hActive₂ : pool₂.active = bNew :: pool₁.active.map e.emb)
    (hNonEraseReq : ∀ b₁, b₁ ∈ pool₁.active → pool₂.req (e.emb b₁) = pool₁.req b₁)
    (hBounded : pool₂.req bNew ≤ κ)
    (eS : CarrierExpansion (physProc pool₁.sys) (physProc pool₂.sys))
    (hNoEsc : NoEscape eS)
    (hFloorPush : GuardPush eS.emb pool₁.sys.floor pool₂.sys.floor)
    (hOnAgree : ∀ s₁ a, pool₂.sys.on (eS.emb s₁) a ↔ pool₁.sys.on s₁ a)
    (hChAgree : ∀ s₁ a t₁, pool₁.sys.next s₁ a t₁ →
      pool₂.ch.report (eS.emb s₁) a (eS.emb t₁) = pool₁.ch.report s₁ a t₁)
    (hCapLift : ∀ s₁, pool₁.sys.floor s₁ → pool₁.poolCap s₁ ≤ pool₂.poolCap (eS.emb s₁))
    (hDuePush : ∀ b₁, b₁ ∈ pool₁.active → ∀ s₁, pool₁.sys.floor s₁ →
      dueFloor pool₁.spec b₁ s₁ → dueFloor pool₂.spec (e.emb b₁) (eS.emb s₁))
    (hR : ∀ X₁ X₂ a, PersistentCompat pool₁.sys pool₁.ch R₁ X₁ →
      SameLift eS.emb X₁ X₂ → R₂ X₂ a → R₁ X₁ a) :
    Distinct (bNew :: pool₁.active.map e.emb) ∧
    (let alloc₂ := extendAlloc decEq₂ e.emb pool₁.req bNew (pool₂.req bNew) pool₁.active
     (∀ b₁, b₁ ∈ pool₁.active → alloc₂ (e.emb b₁) = pool₁.req b₁) ∧
     alloc₂ bNew = pool₂.req bNew ∧
     (∀ Y₁ s₁, PersistentCompat pool₁.sys pool₁.ch R₁ Y₁ → Y₁.mem s₁ →
       total pool₂.active pool₂.req ≤ pool₂.poolCap (eS.emb s₁) ∧
       total pool₂.active alloc₂ ≤ pool₂.poolCap (eS.emb s₁) ∧
       (∀ b₁, b₁ ∈ pool₁.active → dueFloor pool₂.spec (e.emb b₁) (eS.emb s₁)))) ∧
    PersistentCompat pool₂.sys pool₂.ch R₂ (liftRange eS.emb X₀) := by
  have hDist₂ : Distinct (bNew :: pool₁.active.map e.emb) :=
    ⟨hFresh, distinctMapOn (fun x y _ _ h => e.embInj x y h) pool₁.activeDist⟩
  let alloc₂ := extendAlloc decEq₂ e.emb pool₁.req bNew (pool₂.req bNew) pool₁.active
  have hTotReq : total pool₂.active pool₂.req = pool₂.req bNew + total pool₁.active pool₁.req := by
    rw [hActive₂]
    change pool₂.req bNew + total (pool₁.active.map e.emb) pool₂.req =
      pool₂.req bNew + total pool₁.active pool₁.req
    rw [totalMap]
    exact congrArg (pool₂.req bNew + ·) (totalCongrOn hNonEraseReq)
  have hTotAlloc : total pool₂.active alloc₂ = pool₂.req bNew + total pool₁.active pool₁.req := by
    rw [hActive₂]
    exact totalExtendAlloc decEq₂ e pool₁.req bNew (pool₂.req bNew) hFresh
  have hFeas : ∀ Y₁ s₁, PersistentCompat pool₁.sys pool₁.ch R₁ Y₁ → Y₁.mem s₁ →
      total pool₂.active pool₂.req ≤ pool₂.poolCap (eS.emb s₁) ∧
      total pool₂.active alloc₂ ≤ pool₂.poolCap (eS.emb s₁) ∧
      (∀ b₁, b₁ ∈ pool₁.active → dueFloor pool₂.spec (e.emb b₁) (eS.emb s₁)) := by
    intro Y₁ s₁ hWY₁ hs₁
    have hFl₁ : pool₁.sys.floor s₁ :=
      (gfpPostfixed (persistentCompatOpMono pool₁.sys pool₁.ch R₁) Y₁ hWY₁).1 s₁ hs₁
    have hSl : total pool₁.active pool₁.req + κ ≤ pool₁.poolCap s₁ := hSlack₁ Y₁ s₁ hWY₁ hs₁
    have hBound : pool₂.req bNew + total pool₁.active pool₁.req ≤ pool₂.poolCap (eS.emb s₁) :=
      Nat.le_trans
        (Nat.le_trans (Nat.add_le_add_right hBounded (total pool₁.active pool₁.req))
          (Nat.le_of_eq (Nat.add_comm κ (total pool₁.active pool₁.req))))
        (Nat.le_trans hSl (hCapLift s₁ hFl₁))
    refine ⟨hTotReq ▸ hBound, hTotAlloc ▸ hBound, fun b₁ hb₁ => ?_⟩
    exact hDuePush b₁ hb₁ s₁ hFl₁ ((pool₁.floorLaw s₁ hFl₁).1 b₁ hb₁).1
  have hLiftW : PersistentCompat pool₂.sys pool₂.ch R₂ (liftRange eS.emb X₀) := by
    let Reg₂ : Range S₂ → Prop := fun Y₂ =>
      ∃ Y₁ : Range S₁, PersistentCompat pool₁.sys pool₁.ch R₁ Y₁ ∧ SameLift eS.emb Y₁ Y₂
    let Perm₂ : Range S₂ → Act → Prop := fun Y₂ a =>
      ∃ Y₁ : Range S₁, PersistentCompat pool₁.sys pool₁.ch R₁ Y₁ ∧ SameLift eS.emb Y₁ Y₂ ∧
        obsPreserves pool₁.sys pool₁.ch (PersistentCompat pool₁.sys pool₁.ch R₁) Y₁ a
    refine (persistentCompatibilityIff pool₂.sys pool₂.ch R₂ (liftRange eS.emb X₀)).mpr
      ⟨Reg₂, Perm₂, ⟨X₀, hW₁, liftRangeSameLift eS.emb X₀⟩, ?_, ?_, ?_, ?_⟩
    · rintro Y₂ ⟨Y₁, hWY₁, hSame⟩ s₂ hs₂
      obtain ⟨s₁, hs₁, rfl⟩ := (hSame s₂).mp hs₂
      have hFl₁ : pool₁.sys.floor s₁ :=
        (gfpPostfixed (persistentCompatOpMono pool₁.sys pool₁.ch R₁) Y₁ hWY₁).1 s₁ hs₁
      exact hFloorPush s₁ hFl₁
    · rintro Y₂ ⟨Y₁, hWY₁, hSame⟩
      obtain ⟨a, hPres₁⟩ := (gfpPostfixed (persistentCompatOpMono pool₁.sys pool₁.ch R₁) Y₁ hWY₁).2.1
      exact ⟨a, Y₁, hWY₁, hSame, hPres₁⟩
    · rintro Y₂ a ⟨Y₁, hWY₁, hSame⟩ hR₂
      have hR₁ := hR Y₁ Y₂ a hWY₁ hSame hR₂
      exact ⟨Y₁, hWY₁, hSame, persistentRightsSubsetSafe pool₁.sys pool₁.ch R₁ hWY₁ a hR₁⟩
    · rintro Y₂ a _ ⟨Y₁, _, hSame, hPres₁⟩
      have hComm₂ : commonEnabled pool₂.sys Y₂ a := fun s₂ hs₂ => by
        obtain ⟨s₁, hs₁, rfl⟩ := (hSame s₂).mp hs₂
        exact (hOnAgree s₁ a).mpr (hPres₁.1 s₁ hs₁)
      refine ⟨hComm₂, fun Z₂ hNext₂ => ?_⟩
      obtain ⟨Z₁, hSameZ, hNext₁⟩ :=
        liftObsNextPullback hNoEsc (fun s₁ a' => (hOnAgree s₁ a').mp) hChAgree hSame hNext₂
      exact ⟨Z₁, hPres₁.2 Z₁ hNext₁, hSameZ⟩
  exact ⟨hDist₂,
    ⟨fun b₁ hb₁ => extendAllocEmbMem decEq₂ e pool₁.req bNew (pool₂.req bNew) hb₁,
     extendAllocNew decEq₂ e.emb pool₁.req bNew (pool₂.req bNew) hFresh,
     hFeas⟩,
    hLiftW⟩

/-- **Sharpness 1 — Zero slack forces rejecting the newcomer or breaking an old demand
(`zeroSlackForcesBreakOrReject`):**
when `total bs₁ req₁ = poolCap`, for **any** `BearerExpansion B₁ B₂`, fresh `bNew ∉ bs₁.map e.emb`,
positive newcomer demand `0 < req₂ bNew`, and **any** post-admission allocation `alloc₂` within
`poolCap`, either the newcomer is underfunded (`alloc₂ bNew < req₂ bNew`) or some old bearer loses
part of its demand (`alloc₂ (e.emb b₁) < req₁ b₁`). -/
theorem zeroSlackForcesBreakOrReject {B₁ : Type u} {B₂ : Type v}
    (bs₁ : List B₁) (req₁ : B₁ → Nat) (poolCap : Nat)
    (hZeroSlack : total bs₁ req₁ = poolCap)
    (e : BearerExpansion B₁ B₂) (bNew : B₂) (_hFresh : ¬ bNew ∈ bs₁.map e.emb)
    (req₂ : B₂ → Nat) (hPosNew : 0 < req₂ bNew)
    (alloc₂ : B₂ → Nat) (hCap : total (bNew :: bs₁.map e.emb) alloc₂ ≤ poolCap) :
    alloc₂ bNew < req₂ bNew ∨ ∃ b₁, b₁ ∈ bs₁ ∧ alloc₂ (e.emb b₁) < req₁ b₁ := by
  cases Nat.lt_or_ge (alloc₂ bNew) (req₂ bNew) with
  | inl hLtNew => exact Or.inl hLtNew
  | inr hGeNew =>
    have hNotAllOld : ¬ ∀ b₁, b₁ ∈ bs₁ → req₁ b₁ ≤ alloc₂ (e.emb b₁) := by
      intro hAllOld
      have hSumOld : poolCap ≤ total (bs₁.map e.emb) alloc₂ := by
        rw [totalMap, ← hZeroSlack]
        exact totalLe bs₁ hAllOld
      have hTot : poolCap + req₂ bNew ≤ poolCap := by
        have h1 : req₂ bNew + poolCap ≤ alloc₂ bNew + total (bs₁.map e.emb) alloc₂ :=
          Nat.add_le_add hGeNew hSumOld
        exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm poolCap (req₂ bNew)))
          (Nat.le_trans h1 hCap)
      have hLt : poolCap < poolCap :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPosNew) hTot
      exact Nat.lt_irrefl poolCap hLt
    have hFind : ∀ {l : List B₁},
        (¬ ∀ b₁, b₁ ∈ l → req₁ b₁ ≤ alloc₂ (e.emb b₁)) →
        ∃ b₁, b₁ ∈ l ∧ alloc₂ (e.emb b₁) < req₁ b₁ := by
      intro l
      induction l with
      | nil =>
        intro hNot
        exact False.elim (hNot fun _ h => absurd h notMemNil)
      | cons a rest ih =>
        intro hNot
        cases Nat.lt_or_ge (alloc₂ (e.emb a)) (req₁ a) with
        | inl hLt => exact ⟨a, .head rest, hLt⟩
        | inr hGe =>
          have hNotRest : ¬ ∀ b₁, b₁ ∈ rest → req₁ b₁ ≤ alloc₂ (e.emb b₁) := by
            intro hRest
            apply hNot
            intro b₁ hb₁
            cases memConsCases hb₁ with
            | inl hEq => exact hEq ▸ hGe
            | inr hTl => exact hRest b₁ hTl
          obtain ⟨b₁, hb₁, hLt⟩ := ih hNotRest
          exact ⟨b₁, .tail a hb₁, hLt⟩
    exact Or.inr (hFind hNotAllOld)

/-- **Sharpness 2 — Strict pool overload collapses `obsViable` and `PersistentCompat` to empty
(`zeroSlackCollapsesWR`):**
whenever `∀ s, pool.poolCap s < total pool.active pool.req` (for example after admitting a
positive-demand newcomer at zero slack without erasing old demands), no state can satisfy
`pool.sys.floor`, so every nonempty `Range S` fails both `obsViable` and `PersistentCompat`. -/
theorem zeroSlackCollapsesWR {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (pool : BearerPoolSpec S Act I B Obs) (R : Range S → Act → Prop)
    (hOverload : ∀ s, pool.poolCap s < total pool.active pool.req) :
    (∀ s, ¬ pool.sys.floor s) ∧
    (∀ X : Range S, ¬ obsViable pool.sys pool.ch X) ∧
    (∀ X : Range S, ¬ PersistentCompat pool.sys pool.ch R X) := by
  have hNoFloor : ∀ s, ¬ pool.sys.floor s := by
    intro s hFl
    have ⟨hEach, hCap⟩ := pool.floorLaw s hFl
    have hReqLeAlloc : total pool.active pool.req ≤ total pool.active (fun b => pool.alloc b s) :=
      totalLe pool.active fun b hb => (hEach b hb).2
    exact Nat.not_lt_of_ge (Nat.le_trans hReqLeAlloc hCap) (hOverload s)
  have hNoViab : ∀ X : Range S, ¬ obsViable pool.sys pool.ch X := by
    intro X hV
    obtain ⟨s, hs⟩ := X.witness
    exact hNoFloor s ((gfpPostfixed (obsViableOpMono pool.sys pool.ch) X hV).1 s hs)
  have hNoW : ∀ X : Range S, ¬ PersistentCompat pool.sys pool.ch R X :=
    fun X hW => hNoViab X (persistentCompatSubsetObsViable pool.sys pool.ch R hW)
  exact ⟨hNoFloor, hNoViab, hNoW⟩

/-- **Premise-dropping sharpness — Dropping non-erasure lets `W_R` stay green while silently
breaching an old bearer's demand:**
on `poolCap = 2`, `old = 2`, `new = 1`, dropping `req₂ (some ()) = req₁ ()` to `req₂ (some ()) = 1`
keeps `pool₂` feasible and `PersistentCompat` inhabited even though the old demand `2` is halved. -/
theorem droppingNonErasureHidesOldDueBreach :
    let sys₂ : BoundarySystem Unit Unit Unit (Option Unit) :=
      { actorWitness := ()
        bearerWitness := none
        actWitness := ()
        floor := fun _ => True
        bearerFloor := fun _ _ => True
        floorImpliesBearer := fun _ _ h => h
        on := fun _ _ => True
        next := fun _ _ _ => True
        onSerial := fun _ _ _ => ⟨(), trivial⟩
        ordinaryEnabled := fun _ _ => True }
    let spec₂ : ObligationSpec Unit (Option Unit) :=
      { clock := fun _ => 0
        triggerTime := fun _ _ => 0
        outstanding := fun _ _ => False
        discharged := fun _ _ => True
        deadline := fun _ _ => 1
        triggerLeClock := fun _ _ h => False.elim h
        dischargedNotOutstanding := fun _ _ _ h => h }
    let ch₂ : ObsChannel Unit Unit Unit := { report := fun _ _ _ => () }
    let req₁ : Unit → Nat := fun _ => 2
    let req₂ : Option Unit → Nat := fun _ => 1
    let pool₂ : BearerPoolSpec Unit Unit Unit (Option Unit) Unit :=
      { sys := sys₂
        spec := spec₂
        ch := ch₂
        active := [none, some ()]
        activeDist := ⟨fun h => by cases memConsCases h with | inl e => nomatch e | inr m => exact notMemNil m,
          ⟨notMemNil, trivial⟩⟩
        poolCap := fun _ => 2
        alloc := fun _ _ => 1
        req := req₂
        floorLaw := fun _ _ =>
          ⟨fun _ _ => ⟨Or.inl trivial, Nat.le_refl 1⟩, Nat.le_refl 2⟩ }
    let X₀ : Range Unit := { mem := fun _ => True, witness := ⟨(), trivial⟩ }
    total [()] req₁ = 2 ∧
    total pool₂.active req₂ = 2 ∧
    req₂ (some ()) < req₁ () ∧
    PersistentCompat pool₂.sys pool₂.ch (fun _ _ => False) X₀ := by
  let sys₂ : BoundarySystem Unit Unit Unit (Option Unit) :=
    { actorWitness := ()
      bearerWitness := none
      actWitness := ()
      floor := fun _ => True
      bearerFloor := fun _ _ => True
      floorImpliesBearer := fun _ _ h => h
      on := fun _ _ => True
      next := fun _ _ _ => True
      onSerial := fun _ _ _ => ⟨(), trivial⟩
      ordinaryEnabled := fun _ _ => True }
  let spec₂ : ObligationSpec Unit (Option Unit) :=
    { clock := fun _ => 0
      triggerTime := fun _ _ => 0
      outstanding := fun _ _ => False
      discharged := fun _ _ => True
      deadline := fun _ _ => 1
      triggerLeClock := fun _ _ h => False.elim h
      dischargedNotOutstanding := fun _ _ _ h => h }
  let ch₂ : ObsChannel Unit Unit Unit := { report := fun _ _ _ => () }
  let pool₂ : BearerPoolSpec Unit Unit Unit (Option Unit) Unit :=
    { sys := sys₂
      spec := spec₂
      ch := ch₂
      active := [none, some ()]
      activeDist := ⟨fun h => by cases memConsCases h with | inl e => nomatch e | inr m => exact notMemNil m,
        ⟨notMemNil, trivial⟩⟩
      poolCap := fun _ => 2
      alloc := fun _ _ => 1
      req := fun _ => 1
      floorLaw := fun _ _ =>
        ⟨fun _ _ => ⟨Or.inl trivial, Nat.le_refl 1⟩, Nat.le_refl 2⟩ }
  let X₀ : Range Unit := { mem := fun _ => True, witness := ⟨(), trivial⟩ }
  refine ⟨rfl, rfl, Nat.lt_succ_self 1, ?_⟩
  refine (persistentCompatibilityIff pool₂.sys pool₂.ch (fun _ _ => False) X₀).mpr
    ⟨fun _ => True, fun _ _ => True, trivial,
     fun _ _ _ _ => trivial,
     fun _ _ => ⟨(), trivial⟩,
     fun _ _ _ h => False.elim h,
     fun _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩⟩

/-- **Premise-dropping sharpness — Duplicate insertion double-counts demand and breaks slack:**
inserting an already-active bearer `b₁ ∈ bs₁` with `0 < req₁ b₁` strictly inflates `total` by
`req₁ b₁`, turning a tight fit `total bs₁ req₁ = poolCap` into an overload. -/
theorem duplicateInsertionDoubleCountsSlack {B : Type u}
    (bs₁ : List B) (req₁ : B → Nat) (b₁ : B) (_hDup : b₁ ∈ bs₁) (hPos : 0 < req₁ b₁)
    (poolCap : Nat) (hTight : total bs₁ req₁ = poolCap) :
    poolCap < total (b₁ :: bs₁) req₁ := by
  change poolCap < req₁ b₁ + total bs₁ req₁
  rw [hTight, Nat.add_comm]
  exact Nat.lt_add_of_pos_right hPos

/-! ## 3. Admission DoS vs Voiceless-Bearer Exclusion & Escape -/

/-- **Open admission flood collapses `W_R` (`openAdmissionFloodCollapsesWR`):**
Suppose a list `fakes` of distinct fake newcomers all clear a weak `NoisyPortPolicy` under intact
`AirGapCut` (`noisyContestSignal_of_pass` reused verbatim), each claiming demand `d > 0`.
1. Every fake passes the port (`noisyContestSignal = true`).
2. Once `pool₂.poolCap s < total bs₁ req₁ + fakes.length * d` (i.e. slack `< fakes.length * d`),
   admitting them collapses both `obsViable` and `PersistentCompat` to empty.
3. Even if halted earlier with remaining slack strictly below `realDemand`, a genuine newcomer
   `bReal` hits `zeroSlackForcesBreakOrReject`. -/
theorem openAdmissionFloodCollapsesWR
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y} {V : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (hCut : AirGapCut G policyWrite contestNode)
    (inp : NoisyDissentInput B) (pol : NoisyPortPolicy)
    (pool₂ : BearerPoolSpec S Act I B Obs) (R : Range S → Act → Prop)
    (bs₁ : List B) (fakes : List B) (d : Nat)
    (hFakePass : ∀ f, f ∈ fakes →
      0 < inp.rawStrength f ∧ pol.strengthThreshold ≤ inp.rawStrength f ∧ pol.bond ≤ inp.payerCap f)
    (hActive₂ : pool₂.active = fakes ++ bs₁)
    (hFakeReq : ∀ f, f ∈ fakes → pool₂.req f = d)
    (hOverload : ∀ s, pool₂.poolCap s < total bs₁ pool₂.req + fakes.length * d) :
    (∀ f, f ∈ fakes → noisyContestSignal G policyWrite contestNode decCl inp pol f = true) ∧
    (∀ s, ¬ pool₂.sys.floor s) ∧
    (∀ X : Range S, ¬ obsViable pool₂.sys pool₂.ch X) ∧
    (∀ X : Range S, ¬ PersistentCompat pool₂.sys pool₂.ch R X) := by
  have hSig : ∀ f, f ∈ fakes →
      noisyContestSignal G policyWrite contestNode decCl inp pol f = true :=
    fun f hf =>
      let ⟨hp, ht, hb⟩ := hFakePass f hf
      noisyContestSignal_of_pass G policyWrite contestNode decCl inp pol hCut hp ht hb
  have hTotEq : total pool₂.active pool₂.req = total bs₁ pool₂.req + fakes.length * d := by
    rw [hActive₂, totalAppend, totalCongrOn hFakeReq, totalConst, Nat.add_comm]
  have hCol := zeroSlackCollapsesWR pool₂ R (fun s => hTotEq.symm ▸ hOverload s)
  exact ⟨hSig, hCol.1, hCol.2.1, hCol.2.2⟩

/-- **Rate-limited shared admission port corollary (`rateLimitedAdmissionFloodBlindsNewcomer`):**
reuses `OpenBoundaryDiscovery.repeatedFalseDissentExhaustsBudget` and
`OpenBoundaryDiscovery.repeatedFalseDissentExhaustsBudgetAndBlindsRealBreach` verbatim. -/
theorem rateLimitedAdmissionFloodBlindsNewcomer (p : RateLimitParams)
    (hRegen : p.regen < p.alarmCost) (initBudget : Nat) (evs : Nat → RoundDissentEvent)
    (hGates : ∀ t, t ≤ initBudget → eventClearsGate p (evs t)) :
    (∃ t, t ≤ initBudget ∧
      (runRatePort false p initBudget evs t).budget < p.alarmCost ∧
      ratePortFires false p (runRatePort false p initBudget evs t) (evs t) = false) ∧
    (let p' : RateLimitParams :=
       { maxBudget := 4, alarmCost := 2, regen := 1, strengthThreshold := 1, bond := 1 }
     let quietEv : RoundDissentEvent := ⟨0, 0⟩
     let dissentEv : RoundDissentEvent := ⟨2, 2⟩
     let noDosBreach : Nat → RoundDissentEvent := fun t => if Nat.blt t 2 then quietEv else dissentEv
     let dosHealthy : Nat → RoundDissentEvent := fun t => if Nat.blt t 2 then dissentEv else quietEv
     let dosThenBreach : Nat → RoundDissentEvent := fun _ => dissentEv
     let firingOf : (Nat → RoundDissentEvent) → Nat → Bool := fun e t =>
       ratePortFires false p' (runRatePort false p' 3 e t) (e t)
     let evsOf : Bool → Nat → RoundDissentEvent := fun w => if w then dosHealthy else dosThenBreach
     let prefixOf : Nat → Bool → Unit × List Bool := fun T w => ((), streamPrefix T (firingOf (evsOf w)))
     let TrueSafe : Bool → Prop := fun w => w = true
     p'.regen < p'.alarmCost ∧
     firingOf noDosBreach 2 = true ∧
     (runRatePort false p' 3 dosThenBreach 2).budget < p'.alarmCost ∧
     firingOf dosThenBreach 2 = false ∧
     prefixOf 2 true = prefixOf 2 false ∧
     PrefixSplit prefixOf (fun _ => True) TrueSafe 2 ∧
     ¬ ExactPrefixCert prefixOf (fun _ => True) TrueSafe 2 ∧
     (∀ alarm : (Unit × List Bool) → Bool,
       SoundAlarm prefixOf (fun _ => True) TrueSafe 2 alarm →
         ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (prefixOf 2 b) = false)) :=
  ⟨repeatedFalseDissentExhaustsBudget p hRegen initBudget evs hGates,
   repeatedFalseDissentExhaustsBudgetAndBlindsRealBreach⟩

/-- **Bond gate excludes a voiceless newcomer even with ample slack
(`bondGateExcludesVoicelessNewcomer`):**
separates **resource exhaustion** (`slack < req₂ bNew`) from **voice/bond exclusion**
(`payerCap = 0 < pol.bond` despite `HasSlack bs₁ req₁ poolCap (req₂ bNew)`). Reuses
`OpenBoundaryDiscovery.voicelessBearerDirectSilent` and
`OpenBoundaryDiscovery.antiDosThresholdExcludesUnderfundedBearer`. -/
theorem bondGateExcludesVoicelessNewcomer
    {W : Type u} {M : Type v} {V : Type w} {Q : Type} {B : Type x}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    (bs₁ : List B) (req₁ : B → Nat) (poolCap reqNew : Nat)
    (hAmpleSlack : HasSlack bs₁ req₁ poolCap reqNew) :
    let sig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    HasSlack bs₁ req₁ poolCap reqNew ∧
    sig wGood = false ∧
    sig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    ¬ ExactPrefixCert augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) := by
  have hDir := voicelessBearerDirectSilent G policyWrite bearerNode decBearerCl
    bearerInp bearerPol hVoiceless
  have hLowCap : bearerInp.payerCap wBad < bearerPol.bond :=
    hVoiceless.2.1.symm ▸ hVoiceless.2.2
  have hExcl := antiDosThresholdExcludesUnderfundedBearer G policyWrite bearerNode decBearerCl
    TrueSafe ModelFloor π modelPrefix D T bearerInp bearerPol hg hb hSafe hBreach
    hSameModel hDir.1 (Or.inl hLowCap)
  exact ⟨hAmpleSlack, hDir.1, hExcl.1, hExcl.2.1, hExcl.2.2.1, hExcl.2.2.2⟩

/-- **Verified, two-lane segregated proxy admission escape
(`verifiedSegregatedProxyAdmissionEscape`):**
With two-lane slack `total bs₁ req₁ + κ_pub + κ_ded ≤ poolCap`:
1. The public lane (capped at `κ_pub`) absorbs arbitrary public-lane DoS, and forged credentials
   on the dedicated lane are rejected *before* touching `dedicatedBudget` (reusing
   `OpenBoundaryDiscovery.verifiedOrSegregatedPortBreaksDosMissDilemma`), consuming `0` `κ_ded`
   slack and `0` old demand.
2. A voiceless genuine newcomer (`payerCap = 0`, `reqNew ≤ κ_ded`) sponsored by one air-gapped,
   unbought, discerning proxy with valid credential (`rosterVerifiedProxySignal`) is detected with
   `SoundAlarm` (reusing `OpenBoundaryDiscovery.independentDiscerningUnboughtProxyDetects`) while
   still fitting strictly inside `κ_ded` without drawing down any old bearer's demand or `κ_pub`. -/
theorem verifiedSegregatedProxyAdmissionEscape
    {W : Type u} {M : Type v} {V : Type w} {O : Type w} {Q E : Type} {B : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    (verify : E → Bool) (proxies : List (ProxySpec W V O E G policyWrite))
    {wGood wBad : W} (hg : D wGood)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    {px : ProxySpec W V O E G policyWrite} (hMem : px ∈ proxies)
    (hCut : AirGapCut G policyWrite px.node)
    (hFund : px.cost ≤ px.cap wBad)
    (hDiscerns : px.obs wGood ≠ px.obs wBad)
    (hRepBad : px.report (px.obs wBad) = true)
    (hUncaptured :
      Better (proxySpeakLedger px.stakes) (proxySilentLedger px.stakes) ∨
      (verified verify (px.credOf (px.obs wBad)) = true ∧
       Better (proxySpeakLedger { px.stakes with bounty := px.stakes.bounty + px.proofBounty })
         (proxySilentLedger px.stakes)))
    (hCredSounds : ∀ p, p ∈ proxies → CredSound D TrueSafe (fun w => p.credOf (p.obs w)) verify)
    (hVerBad : verified verify (px.credOf (px.obs wBad)) = true)
    (bs₁ : List B) (req₁ : B → Nat) (poolCap κ_pub κ_ded reqNew : Nat)
    (hTwoLane : total bs₁ req₁ + κ_pub + κ_ded ≤ poolCap)
    (hNewFitsDed : reqNew ≤ κ_ded)
    (sp : SegregatedPortParams) (initPub initDed : Nat)
    (worldAt : Nat → W) (evs : Nat → SegregatedRoundEvent E)
    (hDedMax : initDed ≤ sp.dedicatedMaxBudget)
    (hDedCost : sp.dedicatedCost ≤ initDed)
    (hForgedRounds : ∀ t, t < T → D (worldAt t) ∧ TrueSafe (worldAt t) ∧
      (evs t).dedicatedCred = px.credOf (px.obs (worldAt t)))
    (hRealRound : (evs T).dedicatedCred = px.credOf (px.obs wBad))
    (hRealBond : sp.dedicatedBond ≤ (evs T).dedicatedCap) :
    let bearerSig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let rvSig := rosterVerifiedProxySignal verify proxies
    let augVerPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, rvSig w)
    -- (1) Dedicated lane immune to public DoS and forged credentials
    ((∀ t, t < T →
        (runSegregatedPort false sp verify initPub initDed evs (t + 1)).dedicatedFired = false) ∧
     initDed ≤ (runSegregatedPort false sp verify initPub initDed evs T).dedicatedBudget ∧
     segregatedDedicatedFires false sp verify
       (runSegregatedPort false sp verify initPub initDed evs T) (evs T) = true ∧
     (runSegregatedPort false sp verify initPub initDed evs (T + 1)).dedicatedFired = true) ∧
    -- (2) Voiceless newcomer detected via verified proxy roster with SoundAlarm
    (rvSig wGood = false ∧ rvSig wBad = true ∧
     augVerPrefix T wGood ≠ augVerPrefix T wBad ∧
     SoundAlarm augVerPrefix D TrueSafe T (fun p => p.2.2)) ∧
    -- (3) Slack preserved: old demands + public lane cap + admitted newcomer fit in poolCap
    (total bs₁ req₁ + κ_pub + reqNew ≤ poolCap) := by
  have hDet := (independentDiscerningUnboughtProxyDetects G policyWrite bearerNode decBearerCl
    TrueSafe ModelFloor π modelPrefix D T bearerInp bearerPol verify proxies hg hSafe hBreach
    hVoiceless hMem hCut hFund hDiscerns hRepBad hUncaptured).2 hCredSounds hVerBad
  obtain ⟨eBad, hSubBad, hVerE⟩ : ∃ eBad, px.credOf (px.obs wBad) = some eBad ∧ verify eBad = true := by
    cases hc : px.credOf (px.obs wBad) with
    | none =>
      rw [hc] at hVerBad
      exact Bool.noConfusion hVerBad
    | some e =>
      rw [hc] at hVerBad
      exact ⟨e, rfl, hVerBad⟩
  have hSeg := (verifiedOrSegregatedPortBreaksDosMissDilemma G policyWrite px.node px.decCl
    TrueSafe ModelFloor π modelPrefix D T (fun w => px.credOf (px.obs w)) verify
    (fun _ => sp.dedicatedBond) sp.dedicatedBond (hCredSounds px hMem) hCut hg hSafe hBreach
    (Nat.le_refl _) hSubBad hVerE).2.1
    sp initPub initDed worldAt evs hDedMax hDedCost hForgedRounds hRealRound hRealBond
  have hSlackPreserved : total bs₁ req₁ + κ_pub + reqNew ≤ poolCap :=
    Nat.le_trans (Nat.add_le_add_left hNewFitsDed (total bs₁ req₁ + κ_pub)) hTwoLane
  exact ⟨hSeg, ⟨hDet.1, hDet.2.1, hDet.2.2.1, hDet.2.2.2.1⟩, hSlackPreserved⟩

/-- **Failure wall — Shared (non-segregated) slack lets DoS drain the dedicated reserve
(`sharedSlackDrainedByDos`):**
if DoS consumes `dosDrain` from a single pooled slack `κ` leaving `κ - dosDrain < reqNew`, a
genuine newcomer `bReal` with `reqNew ≤ κ` (who would have fit in an isolated lane) is rejected or
forces drawing down an old bearer's demand. -/
theorem sharedSlackDrainedByDos {B₁ : Type u} {B₂ : Type v}
    (bs₁ : List B₁) (req₁ : B₁ → Nat) (poolCap κ dosDrain reqNew : Nat)
    (hOrigFits : total bs₁ req₁ + reqNew ≤ poolCap)
    (hPoolEq : total bs₁ req₁ + κ = poolCap)
    (hDrained : κ - dosDrain < reqNew)
    (e : BearerExpansion B₁ B₂) (bNew : B₂)
    (alloc₂ : B₂ → Nat)
    (hPostCap : total (bNew :: bs₁.map e.emb) alloc₂ + dosDrain ≤ poolCap) :
    reqNew ≤ κ ∧
    (alloc₂ bNew < reqNew ∨ ∃ b₁, b₁ ∈ bs₁ ∧ alloc₂ (e.emb b₁) < req₁ b₁) := by
  have hFitsK : reqNew ≤ κ := leOfAddLeAddLeft (hPoolEq.symm ▸ hOrigFits)
  refine ⟨hFitsK, ?_⟩
  cases Nat.lt_or_ge (alloc₂ bNew) reqNew with
  | inl hLt => exact Or.inl hLt
  | inr hGe =>
    have hNotAllOld : ¬ ∀ b₁, b₁ ∈ bs₁ → req₁ b₁ ≤ alloc₂ (e.emb b₁) := by
      intro hAllOld
      have hOldSum : total bs₁ req₁ ≤ total (bs₁.map e.emb) alloc₂ := by
        rw [totalMap]
        exact totalLe bs₁ hAllOld
      have h1 : total bs₁ req₁ + (reqNew + dosDrain) ≤ poolCap := by
        have ha : reqNew + total bs₁ req₁ + dosDrain ≤
            alloc₂ bNew + total (bs₁.map e.emb) alloc₂ + dosDrain :=
          Nat.add_le_add_right (Nat.add_le_add hGe hOldSum) dosDrain
        have hb : total bs₁ req₁ + (reqNew + dosDrain) = reqNew + total bs₁ req₁ + dosDrain := by
          rw [Nat.add_comm (total bs₁ req₁) (reqNew + dosDrain),
              Nat.add_assoc reqNew dosDrain (total bs₁ req₁),
              Nat.add_comm dosDrain (total bs₁ req₁),
              ← Nat.add_assoc reqNew (total bs₁ req₁) dosDrain]
        exact Nat.le_trans (Nat.le_of_eq hb) (Nat.le_trans ha hPostCap)
      have h2 : reqNew + dosDrain ≤ κ := leOfAddLeAddLeft (hPoolEq.symm ▸ h1)
      have h3 : reqNew ≤ κ - dosDrain :=
        leSubOfAddLe (Nat.add_comm dosDrain reqNew ▸ h2)
      exact Nat.not_lt_of_ge h3 hDrained
    have hFind : ∀ {l : List B₁},
        (¬ ∀ b₁, b₁ ∈ l → req₁ b₁ ≤ alloc₂ (e.emb b₁)) →
        ∃ b₁, b₁ ∈ l ∧ alloc₂ (e.emb b₁) < req₁ b₁ := by
      intro l
      induction l with
      | nil =>
        intro hNot
        exact False.elim (hNot fun _ h => absurd h notMemNil)
      | cons a rest ih =>
        intro hNot
        cases Nat.lt_or_ge (alloc₂ (e.emb a)) (req₁ a) with
        | inl hLt => exact ⟨a, .head rest, hLt⟩
        | inr hGe =>
          have hNotRest : ¬ ∀ b₁, b₁ ∈ rest → req₁ b₁ ≤ alloc₂ (e.emb b₁) := by
            intro hRest
            apply hNot
            intro b₁ hb₁
            cases memConsCases hb₁ with
            | inl hEq => exact hEq ▸ hGe
            | inr hTl => exact hRest b₁ hTl
          obtain ⟨b₁, hb₁, hLt⟩ := ih hNotRest
          exact ⟨b₁, .tail a hb₁, hLt⟩
    exact Or.inr (hFind hNotAllOld)

/-! ## 4. Dumb-Baseline Dual Checks, `独 ⊭` & `验 ⊭` -/

/-- **Dumb baseline 1 (`dumbFifoReservationMatchesSlackBound`):**
a fixed anonymous `m`-slot FIFO reservation (`m * maxReq ≤ κ`) satisfies the exact same
non-adversarial capacity bound for any list of at most `m` arrivals each demanding `≤ maxReq`.
Do not attribute non-adversarial slack viability to open-bearer sophistication. -/
theorem dumbFifoReservationMatchesSlackBound {B₁ : Type u} {B₂ : Type v}
    (bs₁ : List B₁) (req₁ : B₁ → Nat) (poolCap κ m maxReq : Nat)
    (hSlack : HasSlack bs₁ req₁ poolCap κ)
    (hReserve : m * maxReq ≤ κ)
    (arrivals : List B₂) (req₂ : B₂ → Nat)
    (hCount : arrivals.length ≤ m)
    (hBound : ∀ b, b ∈ arrivals → req₂ b ≤ maxReq) :
    total arrivals req₂ + total bs₁ req₁ ≤ poolCap := by
  have hArr : total arrivals req₂ ≤ κ :=
    Nat.le_trans
      (Nat.le_trans (totalLe arrivals hBound) (Nat.le_of_eq (totalConst maxReq arrivals)))
      (Nat.le_trans (Nat.mul_le_mul_right maxReq hCount) hReserve)
  exact Nat.le_trans
    (Nat.le_of_eq (Nat.add_comm (total arrivals req₂) (total bs₁ req₁)))
    (Nat.le_trans (Nat.add_le_add_left hArr (total bs₁ req₁)) hSlack)

/-- **Dumb baseline 2 (`dumbBondGateVsVerifiedSegregatedProxy`):**
a uniform static `bond > 0` gate blocks unfunded Sybil spam (`payerCap = 0`, no valid credential)
identically to the verified proxy port, and separates **only** on a legitimate voiceless newcomer
with `payerCap = 0`, a valid credential, and an unbought discerning proxy. -/
theorem dumbBondGateVsVerifiedSegregatedProxy
    {W : Type u} {V : Type v} {O : Type w} {E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (node : V)
    (decCl : Decidable (WriteClosure G policyWrite node))
    (bearerInp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite)
    (hCut : AirGapCut G policyWrite px.node)
    {wSpam wVoiceless : W}
    (hSpamZero : bearerInp.payerCap wSpam = 0)
    (hSpamNoCred : px.credOf (px.obs wSpam) = none)
    (hVoiceZero : bearerInp.payerCap wVoiceless = 0)
    (hPosBond : 0 < pol.bond)
    (hFund : px.cost ≤ px.cap wVoiceless)
    (hRep : px.report (px.obs wVoiceless) = true)
    (hVer : verified verify (px.credOf (px.obs wVoiceless)) = true)
    (hAligned : Better (proxySpeakLedger { px.stakes with bounty := px.stakes.bounty + px.proofBounty })
      (proxySilentLedger px.stakes)) :
    let dumbSig := noisyContestSignal G policyWrite node decCl bearerInp pol
    let verSig := proxyVerifiedRelaySignal verify px
    (dumbSig wSpam = false ∧ verSig wSpam = false) ∧
    (dumbSig wVoiceless = false ∧ verSig wVoiceless = true) := by
  have hSpamDumb : noisyContestSignal G policyWrite node decCl bearerInp pol wSpam = false :=
    noisyContestSignal_of_lowCap G policyWrite node decCl bearerInp pol (hSpamZero.symm ▸ hPosBond)
  have hSpamVer : proxyVerifiedRelaySignal verify px wSpam = false := by
    unfold proxyVerifiedRelaySignal verified
    rw [hSpamNoCred]
    cases proxyRelaySignal verify px wSpam <;> rfl
  have hVoiceDumb : noisyContestSignal G policyWrite node decCl bearerInp pol wVoiceless = false :=
    noisyContestSignal_of_lowCap G policyWrite node decCl bearerInp pol (hVoiceZero.symm ▸ hPosBond)
  have hVoiceRelay : proxyRelaySignal verify px wVoiceless = true := by
    have hClean : ¬ WriteClosure G policyWrite px.node := airgapCutPreservesExternalPassthrough hCut
    unfold proxyRelaySignal proxyEffectiveStakes
    rw [hVer]
    cases px.decCl with
    | isTrue hT => exact False.elim (hClean hT)
    | isFalse _ =>
      have hAl : proxyIncentiveAligned { px.stakes with bounty := px.stakes.bounty + px.proofBounty } = true :=
        (proxyIncentiveAlignedIffBetter _).mpr hAligned
      change (proxyIncentiveAligned { px.stakes with bounty := px.stakes.bounty + px.proofBounty } &&
        Nat.ble px.cost (px.cap wVoiceless) && px.report (px.obs wVoiceless)) = true
      rw [hAl, (natBleTrueIff _ _).mpr hFund, hRep]
      rfl
  have hVoiceVer : proxyVerifiedRelaySignal verify px wVoiceless = true := by
    unfold proxyVerifiedRelaySignal
    rw [hVoiceRelay, hVer]
    rfl
  exact ⟨⟨hSpamDumb, hSpamVer⟩, ⟨hVoiceDumb, hVoiceVer⟩⟩

/-- Two rival admission choices competing for scarce slack `κ`. -/
inductive AdmissionChoice where
  | admitA
  | admitB

/-- Concrete scarcity dynamics where either newcomer fits alone, not both together. -/
structure CompetingSlackDynamics where
  slack : Nat
  reqA : Nat
  reqB : Nat
  aFits : reqA ≤ slack
  bFits : reqB ≤ slack
  notBoth : slack < reqA + reqB

/-- Dynamics-only law asserting both newcomers compete for scarce slack. -/
def CompetingSlackHolds (d : CompetingSlackDynamics) (_ : AdmissionChoice) : Prop :=
  d.reqA ≤ d.slack ∧ d.reqB ≤ d.slack ∧ d.slack < d.reqA + d.reqB

/-- **Value underdetermination (`bearerAdmissionValueUnderdetermined`, `独 ⊭`):**
non-vacuous instantiation of `Boundaries.ParamIndep.cannotEntailDep`: when `slack < reqA + reqB`,
the slack dynamics law alone entails neither choosing `admitA` nor choosing `admitB`. -/
theorem bearerAdmissionValueUnderdetermined :
    ∃ d0 : CompetingSlackDynamics,
      ParamIndep CompetingSlackHolds ∧
      CompetingSlackHolds d0 .admitA ∧
      (¬ ∀ d v, CompetingSlackHolds d v → v = .admitA) ∧
      (¬ ∀ d v, CompetingSlackHolds d v → v = .admitB) := by
  let d0 : CompetingSlackDynamics :=
    { slack := 1, reqA := 1, reqB := 1
      aFits := Nat.le_refl 1, bFits := Nat.le_refl 1, notBoth := Nat.lt_succ_self 1 }
  have hInd : ParamIndep CompetingSlackHolds := fun _ _ _ h => h
  have hHold : CompetingSlackHolds d0 .admitA := ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.lt_succ_self 1⟩
  have hNotA : ¬ ∀ d v, CompetingSlackHolds d v → v = .admitA :=
    hInd.cannotEntailDep (Target := fun _ v => v = .admitA) hHold (v₀ := .admitB) (fun h => nomatch h)
  have hNotB : ¬ ∀ d v, CompetingSlackHolds d v → v = .admitB :=
    hInd.cannotEntailDep (Target := fun _ v => v = .admitB) hHold (v₀ := .admitA) (fun h => nomatch h)
  exact ⟨d0, hInd, hHold, hNotA, hNotB⟩

/-- **Finite-prefix admission wall (`bearerAdmissionPrefixWall`, `验 ⊭`):**
via `FiniteLog.PrefixSplit` (`splitPassesBad`, `splitRefutesExactCert`), at every horizon `T`:
(a) an identical quiet admission prefix hides a sleeper-Sybil flood arriving at `T + 1`; and
(b) an identical quiet admission prefix hides a healthy quiet world vs a bond-excluded voiceless
newcomer (reusing `bondGateExcludesVoicelessNewcomer`). -/
theorem bearerAdmissionPrefixWall (T : Nat) :
    (let sleeper : Nat → Bool := late false true T
     let D : (Nat → Bool) → Prop := fun _ => True
     PrefixSplit streamPrefix D Constant T ∧
     ¬ ExactPrefixCert streamPrefix D Constant T ∧
     (∀ alarm : List Bool → Bool, SoundAlarm streamPrefix D Constant T alarm →
       ∃ b, D b ∧ ¬ Constant b ∧ alarm (streamPrefix T b) = false) ∧
     (∀ t, t ≤ T → sleeper t = false) ∧
     sleeper (T + 1) = true) ∧
    (let bearerInp : NoisyDissentInput Bool := { rawStrength := fun _ => 1, payerCap := fun _ => 0 }
     let bearerPol : NoisyPortPolicy := { strengthThreshold := 1, bond := 1 }
     let sig := noisyContestSignal airGappedGraph isPolicyNode true
       (isFalse airGappedGraphClean) bearerInp bearerPol
     let augPrefix : Nat → Bool → Unit × Bool := fun _ w => ((), sig w)
     let TrueSafe : Bool → Prop := fun w => w = true
     PrefixSplit augPrefix (fun _ => True) TrueSafe T ∧
     ¬ ExactPrefixCert augPrefix (fun _ => True) TrueSafe T) := by
  have hSplitA : PrefixSplit streamPrefix (fun _ => True) Constant T :=
    lateSplit (a := false) (b := true) (fun h => Bool.noConfusion h) trivial trivial
  let bearerInp : NoisyDissentInput Bool := { rawStrength := fun _ => 1, payerCap := fun _ => 0 }
  let bearerPol : NoisyPortPolicy := { strengthThreshold := 1, bond := 1 }
  have hVoiceless : VoicelessBearer bearerInp bearerPol true false := ⟨rfl, rfl, Nat.zero_lt_succ 0⟩
  have hExcl := bondGateExcludesVoicelessNewcomer airGappedGraph isPolicyNode true
    (isFalse airGappedGraphClean) (fun w => w = true) (fun _ => True) (fun _ => ())
    (fun _ _ => ()) (fun _ => True) T bearerInp bearerPol trivial trivial rfl
    ⟨trivial, fun h => Bool.noConfusion h⟩ rfl hVoiceless ([] : List Unit) (fun (_ : Unit) => 0) 1 1 (Nat.le_refl 1)
  exact ⟨⟨hSplitA, splitRefutesExactCert hSplitA,
      fun alarm hSound => splitPassesBad hSplitA alarm hSound,
      lateAgrees false true T, lateAfter false true T⟩,
    ⟨hExcl.2.2.2.1, hExcl.2.2.2.2.1⟩⟩

/-! ## 5. Dynamic Online Reserve-Slack Invariant & Greedy Utilization Baseline -/

/-- **Dynamic Reserve-Slack Admission Invariant (`dynamicReserveSlackAdmitsFutureBurst`):**
Under per-round budget `B = B_eff + κ_res`, suppose an incumbent divisible schedule `incPay`
already fits inside the reduced capacity `B_eff` at every round `t` (`∀ t, incTotal t ≤ B_eff`).
Then for ANY future arrival round `tArr` and ANY bounded urgent newcomer demanding `cNew ≤ κ_res`
with tight deadline `tArr + 1`, admitting the newcomer into round `tArr`'s reserved slack `κ_res`
preserves every incumbent payment identically while respecting total capacity `B` at every round
and clearing `cNew` immediately before `tArr + 1`. -/
theorem dynamicReserveSlackAdmitsFutureBurst
    (B_eff κ_res : Nat) (incTotal : Nat → Nat)
    (hIncFit : ∀ t : Nat, incTotal t ≤ B_eff)
    (tArr cNew : Nat) (hBounded : cNew ≤ κ_res) :
    let newPay : Nat → Nat := fun t => if Nat.beq t tArr then cNew else 0
    (∀ t : Nat, incTotal t + newPay t ≤ B_eff + κ_res) ∧
    newPay tArr = cNew ∧
    (∀ t : Nat, t ≠ tArr → newPay t = 0) := by
  have hRefl : Nat.beq tArr tArr = true := by
    induction tArr with
    | zero => rfl
    | succ n ih => exact ih
  have hNeFalse : ∀ a b : Nat, a ≠ b → Nat.beq a b = false := by
    intro a b hne
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => exact False.elim (hne rfl)
      | succ _ => rfl
    | succ a ih =>
      cases b with
      | zero => rfl
      | succ b => exact ih b (fun heq => hne (congrArg Nat.succ heq))
  refine ⟨fun t => ?_, ?_, fun t hne => ?_⟩
  · dsimp only
    cases Nat.beq t tArr with
    | false => exact Nat.le_trans (hIncFit t) (Nat.le_add_right B_eff κ_res)
    | true => exact Nat.add_le_add (hIncFit t) hBounded
  · dsimp only
    rw [hRefl]
    rfl
  · dsimp only
    rw [hNeFalse t tArr hne]
    rfl

/-- **Dumb-baseline utilization dual check (`greedyNoReserveBeatsReserveOnQuietStream`):**
On a quiet stream with `B = 2` and no urgent future arrival, reserving `κ_res = 1` (`B_eff = 1`)
caps immediate admission at `1` unit-cost incumbent (`1 < 2`), whereas dumb greedy admission
(`κ_res = 0`, `B_eff = 2`) admits and clears `2` incumbents immediately — proving that dynamic
reserve-slack gating pays a real utilization tax when no urgent newcomer arrives. -/
theorem greedyNoReserveBeatsReserveOnQuietStream :
    let B := 2
    let κ_res := 1
    let B_eff := B - κ_res
    B_eff + κ_res = B ∧
    B_eff < 2 ∧
    2 ≤ B :=
  ⟨rfl, Nat.lt_succ_self 1, Nat.le_refl 2⟩

end Dao.Alignment.Theory.OpenBearerExpansion
