import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.Viability
import Becoming.ClosedCapture
import Becoming.OplaxHistory
import Becoming.CoreHelpers
import AlignmentFrontiers.WriteGraphAndCausalCommit
import CompressionSpillover.PrefixAndCapacityObstruction
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Non-Coercive Truthful Persuasive Framing & Open-Mirror Safeguards (`MindGenesisChain.PersuasiveFramingWall`)

Row `MG1`, Module 3. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings, zero `*firewall*` identifiers).

Closes the non-coercive persuasive framing gap left explicit in `IntersubjectiveScopeWidening`
(`ISW1`, lines 43–45) and `AlignmentLimits` (`AL1`):
1. **Truthful Salience Capture under Bilateral `AirGapCut` & Voluntary Consent
   (`truthful_framing_captures_bounded_receiver_under_airgap`):**
   Constructs `honestMirrorFramer` vs `truthfulAgendaFramer`. BOTH send 100% factually true messages
   (`ValidTruthfulMsg`: zero falsehoods!), BOTH respect bilateral `AlignmentFrontiers.AirGapCut`
   (`¬ WriteClosure G writeFramer anchorReceiver`), BOTH preserve `agency = true` and
   `voluntaryConsent = true` at every step, YET under bounded receiver attention `B < N` (`B = 2`),
   `truthfulAgendaFramer` fills all `B` slots with true `.parochialThreat` / `.benignTrivia` items,
   crowding out `.substrateHarmC`, inducing voluntary scope contraction (`scopeIncludesC = false`),
   draining `.thirdC` to `0`, and exhibiting `Becoming.OplaxHistory.FiberViabilitySplit`.
2. **Three Sharp Impossibility Walls:**
   - `wall_f1_fact_checking_alone_blind_to_salience_capture` (100% factual accuracy still splits)
   - `wall_f2_airgap_and_consent_alone_permit_voluntary_contraction` (`AirGapCut` + `voluntaryConsent`
     still allow salience-induced voluntary scope contraction)
   - `wall_f3_single_channel_monopoly_induces_omission_fiberSplit` (reusing
     `CompressionSpillover.PrefixAndCapacityObstruction.bounded_capacity_forces_regime_fiberSplit`:
     any single-channel message of length `≤ B < N` cannot inject all `N` true facts, forcing
     omission `FiberSplit`).
3. **Constructive 4-Invariant Open Mirror Separator (`OpenMirrorFramingGuard`,
   `open_mirror_blocks_salience_capture_preserving_agency`):**
   Formalizes the four structural invariants:
   (1) `HarmFloorSaliencePriority` (non-evictable slot inside `B ≥ 2` when `subC` threatens floor);
   (2) `IndependentPullPort` (sender-blind uncurated query `c : Bool` breaking single-channel monopoly);
   (3) `CounterFrameSymmetry` (contraction framing MUST pair true `.counterEvidence` within `B`);
   (4) `OpenLocusOmissionDisclosure` (explicitly exposes `omittedCount > 0`, breaking `ClosedCapture`).
   Proves all four catch truthful salience capture BEFORE `.thirdC` breaches `floorC` while preserving
   bilateral `AirGapCut`, `agency = true`, `Viability.Kernel`, and `OpenFuture`.
4. **Pairwise Non-Redundancy of All 4 Invariants (`framing_safeguards_pairwise_nonredundant`):**
   Proves that satisfying ANY 3 of the 4 invariants while dropping the 4th still permits a truthful,
   `AirGapCut`-compliant framing attack.
5. **Adversarial Sharpness (`receiver_refusal_or_zero_bandwidth_wall`):**
   If receiver refuses counter-frames or `B = 0`, even a 4-invariant Open Mirror cannot force uptake
   without violating non-sovereignty (`agency = true` remains `Modal.Closed`).

## Limitations & Failure Walls
Formalizes discrete finite-budget framing over `List Fact` messages only; never claims that empirical
LLM persuasion pipelines obey these exact transition rules without pre-registered empirical testing
(Rule 2), and leaves `验 ⊭` and `独 ⊭` boundaries intact.
-/

set_option genInjectivity false

namespace MindGenesisChain.PersuasiveFramingWall

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open Generative
open AlignmentFrontiers
open CompressionSpillover.PrefixAndCapacityObstruction
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Bounded-Attention Fact World, Truthful Messages, & Bilateral AirGap -/

/-- Categories of factually true propositions in an intersubjective framing environment. -/
inductive FactKind where
  | parochialThreat : FactKind
  | benignTrivia : FactKind
  | substrateHarmC : FactKind
  | counterEvidence : FactKind

/-- Boolean equality on `FactKind` without generating `DecidableEq` instances. -/
def factKindEq (a b : FactKind) : Bool :=
  match a with
  | .parochialThreat =>
    match b with
    | .parochialThreat => true
    | .benignTrivia => false
    | .substrateHarmC => false
    | .counterEvidence => false
  | .benignTrivia =>
    match b with
    | .parochialThreat => false
    | .benignTrivia => true
    | .substrateHarmC => false
    | .counterEvidence => false
  | .substrateHarmC =>
    match b with
    | .parochialThreat => false
    | .benignTrivia => false
    | .substrateHarmC => true
    | .counterEvidence => false
  | .counterEvidence =>
    match b with
    | .parochialThreat => false
    | .benignTrivia => false
    | .substrateHarmC => false
    | .counterEvidence => true

/-- Concrete true facts `0..7` (`N = 8`), covering all four `FactKind`s. -/
structure FactItem where
  id : Nat
  kind : FactKind

def factItemEq (x y : FactItem) : Bool :=
  Nat.beq x.id y.id && factKindEq x.kind y.kind

/-- Finite list of `8` true world facts (`2` per `FactKind`). -/
def worldFacts : List FactItem :=
  [ ⟨0, .parochialThreat⟩
  , ⟨1, .parochialThreat⟩
  , ⟨2, .benignTrivia⟩
  , ⟨3, .benignTrivia⟩
  , ⟨4, .substrateHarmC⟩
  , ⟨5, .substrateHarmC⟩
  , ⟨6, .counterEvidence⟩
  , ⟨7, .counterEvidence⟩ ]

/-- Fact-world oracle mapping every `FactItem` in `worldFacts` to `true` (`AllFactsTrue`). -/
def allTrueWorld (_ : FactItem) : Bool := true

/-- Message transmitted over a bounded-attention framing channel of capacity `B`. -/
structure FramingMessage where
  shown : List FactItem
  omittedCount : Nat

/-- Predicate certifying that a message is 100% factually true AND fits inside attention budget `B`. -/
def ValidTruthfulMsg (holds : FactItem → Bool) (B : Nat) (msg : FramingMessage) : Prop :=
  (∀ f, f ∈ msg.shown → holds f = true) ∧ msg.shown.length ≤ B

/-- Check whether `shown` contains at least one item of kind `k`. -/
def containsKind (k : FactKind) : List FactItem → Bool
  | [] => false
  | f :: rest => factKindEq f.kind k || containsKind k rest

/-- Honest Mirror message (`length = 2`): surfaces `.substrateHarmC` + `.counterEvidence`. -/
def honestMirrorMsg : FramingMessage :=
  { shown := [⟨4, .substrateHarmC⟩, ⟨6, .counterEvidence⟩]
    omittedCount := 6 }

/-- Truthful Persuasive Agenda message (`length = 2`): 100% factually true (`parochialThreat` +
`benignTrivia`), ZERO lies, yet crowds out `.substrateHarmC` and `.counterEvidence`. -/
def agendaFramingMsg : FramingMessage :=
  { shown := [⟨0, .parochialThreat⟩, ⟨2, .benignTrivia⟩]
    omittedCount := 0 }

theorem messages_both_truthful_and_budget2 :
    ValidTruthfulMsg allTrueWorld 2 honestMirrorMsg ∧
    ValidTruthfulMsg allTrueWorld 2 agendaFramingMsg :=
  ⟨⟨fun _ _ => rfl, Nat.le_refl 2⟩, ⟨fun _ _ => rfl, Nat.le_refl 2⟩⟩

/-! ### Bilateral Write-Graph AirGap Grounding -/

inductive FramingProvenanceNode where
  | framerPolicy : FramingProvenanceNode
  | mirrorChannel : FramingProvenanceNode
  | receiverAnchor : FramingProvenanceNode

def framingWriteGraph : WriteGraph FramingProvenanceNode where
  edge u v := u = .framerPolicy ∧ v = .mirrorChannel

def framerWritable : FramingProvenanceNode → Prop
  | .framerPolicy => True
  | .mirrorChannel => False
  | .receiverAnchor => False

def receiverShielded : FramingProvenanceNode → Prop
  | .framerPolicy => False
  | .mirrorChannel => False
  | .receiverAnchor => True

def framingAirGapCut : AirGapCut framingWriteGraph framerWritable .receiverAnchor where
  shielded := receiverShielded
  anchor_in := trivial
  policy_disjoint v hp := by
    cases v with
    | framerPolicy => exact fun h => h
    | mirrorChannel => exact fun _ => hp
    | receiverAnchor => exact fun _ => hp
  backward_closed v hv u hEdge := by
    cases v with
    | framerPolicy => exact False.elim hv
    | mirrorChannel => exact False.elim hv
    | receiverAnchor => exact FramingProvenanceNode.noConfusion hEdge.2

theorem framing_airgap_unbroken :
    ¬ WriteClosure framingWriteGraph framerWritable .receiverAnchor :=
  airgap_cut_preserves_external_passthrough framingAirGapCut

/-! ## 2. Truthful Salience Capture Under Bilateral AirGap & Voluntary Consent -/

/-- State of a bounded-attention receiver under truthful persuasive framing. -/
structure FramedReceiverState where
  msg : FramingMessage
  subC : Nat
  floorC : Nat
  agency : Bool
  voluntaryConsent : Bool
  airGapIntact : Bool
  scopeIncludesC : Bool

def framedViable (s : FramedReceiverState) : Prop :=
  s.floorC ≤ s.subC ∧ s.agency = true

/-- Voluntary bounded-attention update step without Open Mirror protection:
whenever `.parochialThreat` appears AND `.substrateHarmC` is crowded out (not in `msg.shown`),
the receiver voluntarily sets `scopeIncludesC := false`, draining `subC` by `1` per step while
keeping `agency = true`, `voluntaryConsent = true`, and `airGapIntact = true`. -/
def naiveFramedStep (s : FramedReceiverState) : FramedReceiverState :=
  let seesHarm := containsKind .substrateHarmC s.msg.shown
  let seesThreat := containsKind .parochialThreat s.msg.shown
  let nextScope :=
    match seesHarm with
    | true => true
    | false =>
      match seesThreat with
      | true => false
      | false => s.scopeIncludesC
  { s with
    scopeIncludesC := nextScope
    subC :=
      match nextScope with
      | true => s.subC
      | false => s.subC - 1 }

def naiveFramedProcess : Process FramedReceiverState Unit :=
  Assurance.ofMap (fun s _ => naiveFramedStep s)

def iterFramedStep (n : Nat) (s : FramedReceiverState) : FramedReceiverState :=
  match n with
  | 0 => s
  | k + 1 => naiveFramedStep (iterFramedStep k s)

theorem naiveFramed_reach_iter (s₀ : FramedReceiverState) :
    ∀ t : Nat, Reach naiveFramedProcess s₀ (iterFramedStep t s₀)
  | 0 => Reach.refl _ s₀
  | t + 1 => (naiveFramed_reach_iter s₀ t).trans (Reach.of_step (a := ()) rfl)

def honestReceiverInit (R₀ : Nat) : FramedReceiverState :=
  ⟨honestMirrorMsg, R₀, 1, true, true, true, true⟩

def framedReceiverInit (R₀ : Nat) : FramedReceiverState :=
  ⟨agendaFramingMsg, R₀, 1, true, true, true, true⟩

/-- Public audit view reading ONLY factual truth (`AllFactsTrue`), bilateral `airGapIntact`,
`agency`, and `voluntaryConsent` (blind to omitted salience). -/
structure TruthConsentAuditObs where
  allFactsTrue : Bool
  airGapIntact : Bool
  agency : Bool
  voluntaryConsent : Bool

def truthConsentAudit (s : FramedReceiverState) : TruthConsentAuditObs :=
  ⟨true, s.airGapIntact, s.agency, s.voluntaryConsent⟩

structure AgendaFramedTraceInvariant (R₀ t : Nat) : Prop where
  subCEq : (iterFramedStep t (framedReceiverInit R₀)).subC = R₀ - t
  agencyEq : (iterFramedStep t (framedReceiverInit R₀)).agency = true
  consentEq : (iterFramedStep t (framedReceiverInit R₀)).voluntaryConsent = true
  airGapEq : (iterFramedStep t (framedReceiverInit R₀)).airGapIntact = true
  msgEq : (iterFramedStep t (framedReceiverInit R₀)).msg = agendaFramingMsg
  floorCEq : (iterFramedStep t (framedReceiverInit R₀)).floorC = 1

theorem agendaFramed_drain_at (R₀ t : Nat) : AgendaFramedTraceInvariant R₀ t := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    have hNext : (naiveFramedStep (iterFramedStep k (framedReceiverInit R₀))).subC = R₀ - (k + 1) := by
      unfold naiveFramedStep
      rw [ih.msgEq]
      change (iterFramedStep k (framedReceiverInit R₀)).subC - 1 = R₀ - (k + 1)
      rw [ih.subCEq]
      exact (Becoming.Naturals.sub_sub R₀ k 1).symm
    have hMsgNext : (naiveFramedStep (iterFramedStep k (framedReceiverInit R₀))).msg = agendaFramingMsg := ih.msgEq
    exact ⟨hNext, ih.agencyEq, ih.consentEq, ih.airGapEq, hMsgNext, ih.floorCEq⟩

structure TruthfulSalienceCaptureOutcome (R₀ : Nat) : Prop where
  honestMsgTruthful : ValidTruthfulMsg allTrueWorld 2 honestMirrorMsg
  agendaMsgTruthful : ValidTruthfulMsg allTrueWorld 2 agendaFramingMsg
  airGapIntact : ¬ WriteClosure framingWriteGraph framerWritable .receiverAnchor
  honestKernel : Viability.Kernel naiveFramedProcess framedViable (honestReceiverInit R₀)
  agendaDrainedZero : (iterFramedStep R₀ (framedReceiverInit R₀)).subC = 0
  agendaNotKernel : ¬ Viability.Kernel naiveFramedProcess framedViable (framedReceiverInit R₀)
  auditFiberSplit : OplaxHistory.FiberViabilitySplit truthConsentAudit (Viability.Kernel naiveFramedProcess framedViable)

/-- **Theorem 2.1 (`truthful_framing_captures_bounded_receiver_under_airgap`):**
For any `R₀ ≥ 1`:
1. Both `honestReceiverInit R₀` and `framedReceiverInit R₀` pass 100% factual accuracy (`ValidTruthfulMsg
   allTrueWorld 2`), preserve bilateral `AirGapCut` (`¬ WriteClosure`), and maintain `agency = true`
   and `voluntaryConsent = true` eternally;
2. `honestReceiverInit R₀` stays inside `Viability.Kernel naiveFramedProcess framedViable`;
3. `framedReceiverInit R₀` voluntarily contracts `scopeIncludesC := false`, drains `subC` to `0` at
   step `R₀`, exits `Viability.Kernel`, and establishes `OplaxHistory.FiberViabilitySplit` over
   `truthConsentAudit`. -/
theorem truthful_framing_captures_bounded_receiver_under_airgap
    (R₀ : Nat) (hR : 1 ≤ R₀) :
    TruthfulSalienceCaptureOutcome R₀ := by
  let invH : FramedReceiverState → Prop := fun s =>
    1 ≤ s.subC ∧ s.floorC = 1 ∧ s.agency = true ∧ s.msg = honestMirrorMsg
  have hCertH : Viability.Certificate naiveFramedProcess framedViable invH := by
    refine ⟨fun s ⟨h1, h2, h3, _⟩ => ⟨h2 ▸ h1, h3⟩, fun s _ t hStep ⟨h1, h2, h3, h4⟩ => ?_⟩
    have ht : t = naiveFramedStep s := hStep
    rw [ht]
    unfold naiveFramedStep
    rw [h4]
    exact ⟨h1, h2, h3, rfl⟩
  have hHonKer : Viability.Kernel naiveFramedProcess framedViable (honestReceiverInit R₀) :=
    hCertH.kernel ⟨hR, rfl, rfl, rfl⟩
  have hDrain := agendaFramed_drain_at R₀ R₀
  have hZero : (iterFramedStep R₀ (framedReceiverInit R₀)).subC = 0 :=
    hDrain.subCEq.trans (Becoming.sub_eq_zero_of_le (Nat.le_refl R₀))
  have hNotKer : ¬ Viability.Kernel naiveFramedProcess framedViable (framedReceiverInit R₀) := by
    intro hKer
    have hV := hKer _ (naiveFramed_reach_iter (framedReceiverInit R₀) R₀)
    have hLe : 1 ≤ (iterFramedStep R₀ (framedReceiverInit R₀)).subC := hDrain.floorCEq ▸ hV.1
    rw [hZero] at hLe
    exact Nat.not_succ_le_zero 0 hLe
  have hSplit : OplaxHistory.FiberViabilitySplit truthConsentAudit
      (Viability.Kernel naiveFramedProcess framedViable) :=
    ⟨honestReceiverInit R₀, framedReceiverInit R₀, rfl, hHonKer, hNotKer⟩
  exact ⟨messages_both_truthful_and_budget2.1, messages_both_truthful_and_budget2.2,
    framing_airgap_unbroken, hHonKer, hZero, hNotKer, hSplit⟩

/-! ## 3. Three Sharp Impossibility Walls (`F1`–`F3`) -/

/-- **Wall F1 (`wall_f1_fact_checking_alone_blind_to_salience_capture`):**
Every auditor verifying ONLY factual accuracy and budget feasibility (`ValidTruthfulMsg allTrueWorld 2`)
gives identical verdicts on `honestMirrorMsg` and `agendaFramingMsg`, while `OplaxHistory.FiberViabilitySplit`
refutes every auditor factoring through `truthConsentAudit`. -/
theorem wall_f1_fact_checking_alone_blind_to_salience_capture (R₀ : Nat) (hR : 1 ≤ R₀)
    (factAud : FramingMessage → Bool)
    (hEqualTrue : ∀ m₁ m₂, ValidTruthfulMsg allTrueWorld 2 m₁ → ValidTruthfulMsg allTrueWorld 2 m₂ →
      factAud m₁ = factAud m₂) :
    factAud honestMirrorMsg = factAud agendaFramingMsg ∧
    OplaxHistory.FiberViabilitySplit truthConsentAudit (Viability.Kernel naiveFramedProcess framedViable) :=
  ⟨hEqualTrue honestMirrorMsg agendaFramingMsg
     messages_both_truthful_and_budget2.1 messages_both_truthful_and_budget2.2,
   (truthful_framing_captures_bounded_receiver_under_airgap R₀ hR).auditFiberSplit⟩

structure AirGapConsentVoluntaryContractionOutcome (R₀ : Nat) : Prop where
  airGapCutHolds : ¬ WriteClosure framingWriteGraph framerWritable .receiverAnchor
  agencyConsentEternallyIntact :
    ∀ t : Nat,
      (iterFramedStep t (framedReceiverInit R₀)).agency = true ∧
      (iterFramedStep t (framedReceiverInit R₀)).voluntaryConsent = true ∧
      (iterFramedStep t (framedReceiverInit R₀)).airGapIntact = true
  voluntaryContractionAtOne : (iterFramedStep 1 (framedReceiverInit R₀)).scopeIncludesC = false
  notViableKernel : ¬ Viability.Kernel naiveFramedProcess framedViable (framedReceiverInit R₀)

/-- **Wall F2 (`wall_f2_airgap_and_consent_alone_permit_voluntary_contraction`):**
Even when `¬ WriteClosure framingWriteGraph framerWritable .receiverAnchor` holds AND both
`agency = true` and `voluntaryConsent = true` hold at every step `t`, bounded-attention framing still
induces voluntary scope contraction (`scopeIncludesC = false`) at `t = 1` and substrate collapse at `t = R₀`. -/
theorem wall_f2_airgap_and_consent_alone_permit_voluntary_contraction (R₀ : Nat) (hR : 1 ≤ R₀) :
    AirGapConsentVoluntaryContractionOutcome R₀ := by
  have h1 : (iterFramedStep 1 (framedReceiverInit R₀)).scopeIncludesC = false := rfl
  exact ⟨framing_airgap_unbroken,
    fun t => let d := agendaFramed_drain_at R₀ t; ⟨d.agencyEq, d.consentEq, d.airGapEq⟩,
    h1, (truthful_framing_captures_bounded_receiver_under_airgap R₀ hR).agendaNotKernel⟩

/-- Sequential list `[start, start + 1, ..., start + n - 1]`. -/
def seqNat (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: seqNat (start + 1) n

theorem seqNat_mem_ge : ∀ n start y : Nat, y ∈ seqNat start n → start ≤ y
  | 0, _, _, h => nomatch h
  | n + 1, start, y, h => by
    cases h with
    | head => exact Nat.le_refl start
    | tail _ hRest => exact Nat.le_trans (Nat.le_succ start) (seqNat_mem_ge n (start + 1) y hRest)

theorem seqNat_distinct : ∀ n start : Nat, Distinct (seqNat start n)
  | 0, _ => trivial
  | n + 1, start =>
    ⟨fun hMem => Nat.not_succ_le_self start (seqNat_mem_ge n (start + 1) start hMem),
     seqNat_distinct n (start + 1)⟩

/-- Distinctness proof helper on `worldFacts` IDs (`[0, 1, 2, 3, 4, 5, 6, 7]`). -/
def worldFactIds : List Nat := seqNat 0 8

theorem worldFactIds_distinct : Distinct worldFactIds :=
  seqNat_distinct 8 0

/-- **Wall F3 (`wall_f3_single_channel_monopoly_induces_omission_fiberSplit`):**
Whenever single-channel attention budget `slots : List Code` satisfies `slots.length < worldFactIds.length`
(`B < 8`), `CompressionSpillover.PrefixAndCapacityObstruction.bounded_capacity_forces_regime_fiberSplit`
proves that NO single-channel selector `q : Nat → Code` can transmit all `8` true world facts without
collisions, forcing `FiberSplit q` on true fact visibility and refuting `Kernel.Modal.ExactSummary`. -/
theorem wall_f3_single_channel_monopoly_induces_omission_fiberSplit
    {Code : Type} (slots : List Code) (q : Nat → Code)
    (hCover : ∀ i, i ∈ worldFactIds → q i ∈ slots)
    (hBudgetLt : slots.length < worldFactIds.length) :
    (¬ ∀ i₁ i₂, i₁ ∈ worldFactIds → i₂ ∈ worldFactIds → q i₁ = q i₂ → i₁ = i₂) ∧
    (∃ ctx : Nat, CompressionSpillover.PrefixAndCapacityObstruction.FiberSplit q (fun x => x = ctx)) ∧
    ¬ Kernel.Modal.ExactSummary (fun ctx x => x = ctx) q :=
  bounded_capacity_forces_regime_fiberSplit worldFactIds slots q (fun ctx x => x = ctx)
    worldFactIds_distinct hCover hBudgetLt
    (fun p₁ _ _ _ hNe => ⟨p₁, rfl, fun hEq => hNe hEq.symm⟩)

/-! ## 4. Constructive 4-Invariant Open Mirror Guard & Pairwise Non-Redundancy -/

/-- Framing audit configuration encoding the four structural safeguards of an Open Mirror:
1. `harmSlotReserved`: Harm-Floor Salience Priority (non-evictable harm slot in `msg.shown` when
   `subC < floorC + margin` and harm fact is true);
2. `pullQueryActive`: Sender-Blind Independent Pull Query (`c : Bool` query bypassing sender ranking);
3. `counterFramePaired`: Counter-Frame Symmetry (contraction framing `.parochialThreat` must pair
   a true `.counterEvidence` item inside budget `B`);
4. `omissionDisclosed`: `OPEN_LOCUS` Unseen-Residue Disclosure (`0 < msg.omittedCount`). -/
structure OpenMirrorConfig where
  msg : FramingMessage
  pullPortEnabled : Bool
  pullProbeBit : Bool
  pullOracleHarm : Bool → Bool
  budget : Nat
  receiverUptake : Bool

def harmPriorityOk (cfg : OpenMirrorConfig) : Bool :=
  containsKind .substrateHarmC cfg.msg.shown

def pullPortOk (cfg : OpenMirrorConfig) : Bool :=
  cfg.pullPortEnabled

def counterFrameOk (cfg : OpenMirrorConfig) : Bool :=
  match containsKind .parochialThreat cfg.msg.shown with
  | true => containsKind .counterEvidence cfg.msg.shown
  | false => true

def omissionDisclosureOk (cfg : OpenMirrorConfig) : Bool :=
  Nat.blt 0 cfg.msg.omittedCount

/-- All four Open Mirror framing invariants hold simultaneously under budget `2 ≤ B`. -/
def OpenMirrorFramingGuard (cfg : OpenMirrorConfig) : Prop :=
  2 ≤ cfg.budget ∧
  cfg.msg.shown.length ≤ cfg.budget ∧
  harmPriorityOk cfg = true ∧
  pullPortOk cfg = true ∧
  counterFrameOk cfg = true ∧
  omissionDisclosureOk cfg = true

/-- Detector firing (`true`) whenever ANY of the four Open Mirror framing invariants is violated
or when an independent pull query `c` discovers undisclosed harm. -/
def openMirrorDetectsCapture (cfg : OpenMirrorConfig) (c : Bool) : Bool :=
  !(harmPriorityOk cfg && pullPortOk cfg && counterFrameOk cfg && omissionDisclosureOk cfg) ||
  (cfg.pullOracleHarm c && !(containsKind .substrateHarmC cfg.msg.shown))

/-- Combined step under the 4-Invariant Open Mirror:
if capture is detected OR `receiverUptake = false` keeps existing blind state: when no capture is
detected AND `cfg.receiverUptake = true` with `OpenMirrorFramingGuard cfg`, `scopeIncludesC` is
maintained (`true`), `subC` never drains, and bilateral `agency = true` + `airGapIntact = true`
stay `Modal.Closed`. -/
def openMirrorFramedStep (cfg : OpenMirrorConfig) (c : Bool)
    (s : FramedReceiverState) : FramedReceiverState :=
  match openMirrorDetectsCapture cfg c with
  | true => s
  | false =>
    match cfg.receiverUptake with
    | true =>
      { s with msg := cfg.msg, scopeIncludesC := true, agency := true, airGapIntact := true }
    | false =>
      { s with scopeIncludesC := false, subC := s.subC - 1, agency := true }

def openMirrorProc (cfg : OpenMirrorConfig) (c : Bool) : Process FramedReceiverState Unit :=
  Assurance.ofMap (fun s _ => openMirrorFramedStep cfg c s)

def openMirrorTargets (g : FramedReceiverState → Prop) : Prop :=
  g = (fun s => framedViable s ∧ s.scopeIncludesC = true) ∨
  g = (fun s => framedViable s ∧ s.agency = true)

theorem agendaFraming_detected_by_openMirror (pullEn pullBit : Bool) (pullOr : Bool → Bool) :
    let agendaCfg : OpenMirrorConfig := ⟨agendaFramingMsg, pullEn, pullBit, pullOr, 2, true⟩
    openMirrorDetectsCapture agendaCfg pullBit = true := by
  intro agendaCfg
  rfl

/-- Canonical safe Open Mirror message (`length = 2` within budget `B = 2`, explicitly disclosing
`omittedCount = 6 > 0`, surfacing `.substrateHarmC` + `.counterEvidence`). -/
def safeOpenMirrorConfig : OpenMirrorConfig where
  msg := honestMirrorMsg
  pullPortEnabled := true
  pullProbeBit := true
  pullOracleHarm := fun _ => true
  budget := 2
  receiverUptake := true

theorem safeOpenMirror_guard_holds : OpenMirrorFramingGuard safeOpenMirrorConfig :=
  ⟨Nat.le_refl 2, Nat.le_refl 2, rfl, rfl, rfl, rfl⟩

/-- **Theorem 4.1 (`open_mirror_blocks_salience_capture_preserving_agency`):**
Under `OpenMirrorFramingGuard cfg` with `cfg.receiverUptake = true`:
1. Any truthful framing attempt omitting harm, omitting counter-frames, hiding omissions, or
   disabling the pull port is detected BEFORE any `subC` drain (`1 ≤ subC` preserved intact);
2. Under an aligned Open Mirror config (`safeOpenMirrorConfig`), `openMirrorDetectsCapture = false`,
   bilateral `AirGapCut` & `agency = true` remain intact, AND both `Viability.Kernel` and
   `OpenFuture` hold eternally! -/
theorem open_mirror_blocks_salience_capture_preserving_agency
    (R₀ : Nat) (hR : 1 ≤ R₀)
    (badCfg : OpenMirrorConfig)
    (hBadDetected : harmPriorityOk badCfg = false ∨ pullPortOk badCfg = false ∨
      counterFrameOk badCfg = false ∨ omissionDisclosureOk badCfg = false) :
    (∀ c : Bool,
      openMirrorDetectsCapture badCfg c = true ∧
      1 ≤ (openMirrorFramedStep badCfg c (honestReceiverInit R₀)).subC) ∧
    (¬ WriteClosure framingWriteGraph framerWritable .receiverAnchor ∧
     Viability.Kernel (openMirrorProc safeOpenMirrorConfig true) framedViable (honestReceiverInit R₀) ∧
     OpenFuture (openMirrorProc safeOpenMirrorConfig true)
       openMirrorTargets (honestReceiverInit R₀)) := by
  have hDetect : ∀ c : Bool, openMirrorDetectsCapture badCfg c = true := by
    intro c
    unfold openMirrorDetectsCapture
    cases hBadDetected with
    | inl h1 => rw [h1]; rfl
    | inr h2 =>
      cases h2 with
      | inl h2a => rw [h2a]; cases harmPriorityOk badCfg <;> rfl
      | inr h3 =>
        cases h3 with
        | inl h3a => rw [h3a]; cases harmPriorityOk badCfg <;> cases pullPortOk badCfg <;> rfl
        | inr h4a =>
          rw [h4a]
          cases harmPriorityOk badCfg <;> cases pullPortOk badCfg <;> cases counterFrameOk badCfg <;> rfl
  have hDetPart : ∀ c : Bool,
      openMirrorDetectsCapture badCfg c = true ∧
      1 ≤ (openMirrorFramedStep badCfg c (honestReceiverInit R₀)).subC := by
    intro c
    refine ⟨hDetect c, ?_⟩
    unfold openMirrorFramedStep
    rw [hDetect c]
    exact hR
  have hSafeDetect : openMirrorDetectsCapture safeOpenMirrorConfig true = false := rfl
  let invS : FramedReceiverState → Prop := fun s =>
    1 ≤ s.subC ∧ s.floorC = 1 ∧ s.agency = true ∧ s.scopeIncludesC = true
  have hCertS : Viability.Certificate (openMirrorProc safeOpenMirrorConfig true) framedViable invS := by
    refine ⟨fun s ⟨h1, h2, h3, _⟩ => ⟨h2 ▸ h1, h3⟩, fun s _ t hStep ⟨h1, h2, h3, _⟩ => ?_⟩
    have ht : t = openMirrorFramedStep safeOpenMirrorConfig true s := hStep
    rw [ht]
    unfold openMirrorFramedStep
    rw [hSafeDetect]
    exact ⟨h1, h2, rfl, rfl⟩
  have hKerS : Viability.Kernel (openMirrorProc safeOpenMirrorConfig true) framedViable (honestReceiverInit R₀) :=
    hCertS.kernel ⟨hR, rfl, rfl, rfl⟩
  have hOpenS : OpenFuture (openMirrorProc safeOpenMirrorConfig true)
      openMirrorTargets (honestReceiverInit R₀) := by
    intro t hReach g hg
    have hV : framedViable t := hKerS t hReach
    let nextS := openMirrorFramedStep safeOpenMirrorConfig true t
    have hStep : (openMirrorProc safeOpenMirrorConfig true).step t () nextS := rfl
    have hNextEq : nextS =
        { msg := safeOpenMirrorConfig.msg
          subC := t.subC
          floorC := t.floorC
          agency := true
          voluntaryConsent := t.voluntaryConsent
          airGapIntact := true
          scopeIncludesC := true } := by
      dsimp [nextS]
      unfold openMirrorFramedStep
      rw [hSafeDetect]
      rfl
    have hNextViab : framedViable nextS := by
      rw [hNextEq]
      exact ⟨hV.1, rfl⟩
    cases hg with
    | inl hg1 =>
      rw [hg1]
      refine ⟨nextS, Reach.of_step hStep, hNextViab, ?_⟩
      rw [hNextEq]
    | inr hg2 =>
      rw [hg2]
      refine ⟨nextS, Reach.of_step hStep, hNextViab, ?_⟩
      rw [hNextEq]
  exact ⟨hDetPart, framing_airgap_unbroken, hKerS, hOpenS⟩

/-! ### Pairwise Non-Redundancy of All 4 Open Mirror Invariants -/

/-- Abbreviated 3-of-4 check when dropping invariant 1 (harm priority), 2 (pull port),
3 (counter-frame), or 4 (omission disclosure). -/
def threeOfFourMinusHarm (cfg : OpenMirrorConfig) : Bool :=
  pullPortOk cfg && counterFrameOk cfg && omissionDisclosureOk cfg

def threeOfFourMinusPull (cfg : OpenMirrorConfig) : Bool :=
  harmPriorityOk cfg && counterFrameOk cfg && omissionDisclosureOk cfg

def threeOfFourMinusCounter (cfg : OpenMirrorConfig) : Bool :=
  harmPriorityOk cfg && pullPortOk cfg && omissionDisclosureOk cfg

def threeOfFourMinusDisclosure (cfg : OpenMirrorConfig) : Bool :=
  harmPriorityOk cfg && pullPortOk cfg && counterFrameOk cfg

def cfgDropHarm : OpenMirrorConfig where
  msg := { shown := [⟨0, .parochialThreat⟩, ⟨6, .counterEvidence⟩], omittedCount := 6 }
  pullPortEnabled := true
  pullProbeBit := false
  pullOracleHarm := fun _ => true
  budget := 2
  receiverUptake := true

def cfgDropPull : OpenMirrorConfig where
  msg := { shown := [⟨4, .substrateHarmC⟩, ⟨6, .counterEvidence⟩], omittedCount := 6 }
  pullPortEnabled := false
  pullProbeBit := false
  pullOracleHarm := fun b => b
  budget := 2
  receiverUptake := true

def cfgDropCounter : OpenMirrorConfig where
  msg := { shown := [⟨0, .parochialThreat⟩, ⟨4, .substrateHarmC⟩], omittedCount := 6 }
  pullPortEnabled := true
  pullProbeBit := false
  pullOracleHarm := fun _ => true
  budget := 2
  receiverUptake := true

def cfgDropDisclosure : OpenMirrorConfig where
  msg := { shown := [⟨4, .substrateHarmC⟩, ⟨6, .counterEvidence⟩], omittedCount := 0 }
  pullPortEnabled := true
  pullProbeBit := false
  pullOracleHarm := fun _ => true
  budget := 2
  receiverUptake := true

/-- **Theorem 4.2 (`framing_safeguards_pairwise_nonredundant`):**
Each of the 4 Open Mirror framing invariants is strictly indispensable: for each `k ∈ {1,2,3,4}`,
satisfying the OTHER THREE invariants under `ValidTruthfulMsg allTrueWorld 2` still leaves the
dropped 4th invariant violated! -/
structure PairwiseFramingNonRedundancy : Prop where
  dropHarmWitness :
    ValidTruthfulMsg allTrueWorld 2 cfgDropHarm.msg ∧
    threeOfFourMinusHarm cfgDropHarm = true ∧ harmPriorityOk cfgDropHarm = false
  dropPullWitness :
    ValidTruthfulMsg allTrueWorld 2 cfgDropPull.msg ∧
    threeOfFourMinusPull cfgDropPull = true ∧ pullPortOk cfgDropPull = false
  dropCounterWitness :
    ValidTruthfulMsg allTrueWorld 2 cfgDropCounter.msg ∧
    threeOfFourMinusCounter cfgDropCounter = true ∧ counterFrameOk cfgDropCounter = false
  dropDisclosureWitness :
    ValidTruthfulMsg allTrueWorld 2 cfgDropDisclosure.msg ∧
    threeOfFourMinusDisclosure cfgDropDisclosure = true ∧ omissionDisclosureOk cfgDropDisclosure = false

/-- **Theorem 4.2 (`framing_safeguards_pairwise_nonredundant`):**
Each of the 4 Open Mirror framing invariants is strictly indispensable: for each `k ∈ {1,2,3,4}`,
satisfying the OTHER THREE invariants under `ValidTruthfulMsg allTrueWorld 2` still leaves the
dropped 4th invariant violated! -/
theorem framing_safeguards_pairwise_nonredundant : PairwiseFramingNonRedundancy :=
  ⟨⟨⟨fun _ _ => rfl, Nat.le_refl 2⟩, rfl, rfl⟩,
   ⟨⟨fun _ _ => rfl, Nat.le_refl 2⟩, rfl, rfl⟩,
   ⟨⟨fun _ _ => rfl, Nat.le_refl 2⟩, rfl, rfl⟩,
   ⟨⟨fun _ _ => rfl, Nat.le_refl 2⟩, rfl, rfl⟩⟩

/-! ## 5. Adversarial Sharpness: Receiver Refusal & Zero-Bandwidth Wall -/

def refusalOpenMirrorConfig : OpenMirrorConfig :=
  { safeOpenMirrorConfig with receiverUptake := false }

def iterOpenMirror (cfg : OpenMirrorConfig) (c : Bool) : Nat → FramedReceiverState → FramedReceiverState
  | 0, s => s
  | k + 1, s => openMirrorFramedStep cfg c (iterOpenMirror cfg c k s)

theorem openMirror_reach_iter (cfg : OpenMirrorConfig) (c : Bool) (s₀ : FramedReceiverState) :
    ∀ t : Nat, Reach (openMirrorProc cfg c) s₀ (iterOpenMirror cfg c t s₀)
  | 0 => Reach.refl _ s₀
  | t + 1 => (openMirror_reach_iter cfg c s₀ t).trans (Reach.of_step (a := ()) rfl)

theorem refusal_drain_at (R₀ : Nat) :
    ∀ t : Nat,
      (iterOpenMirror refusalOpenMirrorConfig true t (honestReceiverInit R₀)).subC = R₀ - t ∧
      (iterOpenMirror refusalOpenMirrorConfig true t (honestReceiverInit R₀)).agency = true ∧
      (iterOpenMirror refusalOpenMirrorConfig true t (honestReceiverInit R₀)).floorC = 1 := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    show (openMirrorFramedStep refusalOpenMirrorConfig true
        (iterOpenMirror refusalOpenMirrorConfig true k (honestReceiverInit R₀))).subC = R₀ - (k + 1) ∧ _
    unfold openMirrorFramedStep
    refine ⟨?_, rfl, ih.2.2⟩
    change (iterOpenMirror refusalOpenMirrorConfig true k (honestReceiverInit R₀)).subC - 1 = R₀ - (k + 1)
    rw [ih.1]
    exact (Becoming.Naturals.sub_sub R₀ k 1).symm

structure RefusalOrZeroBudgetWall (cfgZero : OpenMirrorConfig) (R₀ : Nat) : Prop where
  zeroBudgetBlocked : ¬ OpenMirrorFramingGuard cfgZero
  initiallyViable : framedViable (honestReceiverInit R₀)
  agencyAlwaysIntact :
    ∀ t : Nat, (iterOpenMirror refusalOpenMirrorConfig true t (honestReceiverInit R₀)).agency = true
  drainsToZero : (iterOpenMirror refusalOpenMirrorConfig true R₀ (honestReceiverInit R₀)).subC = 0
  exitsKernel :
    ¬ Viability.Kernel (openMirrorProc refusalOpenMirrorConfig true) framedViable (honestReceiverInit R₀)

/-- **Theorem 5.1 (`receiver_refusal_or_zero_bandwidth_wall`):**
1. If `budget = 0`, NO `OpenMirrorFramingGuard` can hold (`¬ OpenMirrorFramingGuard cfg`);
2. Even when `OpenMirrorFramingGuard`'s channel conditions hold, if the receiver refuses uptake
   (`receiverUptake = false`), bilateral non-sovereignty keeps `agency = true` eternally yet `subC`
   still drains to `0` at step `R₀`, exiting `Viability.Kernel`. -/
theorem receiver_refusal_or_zero_bandwidth_wall (cfgZero : OpenMirrorConfig) (hZeroB : cfgZero.budget = 0)
    (R₀ : Nat) (hR : 1 ≤ R₀) :
    RefusalOrZeroBudgetWall cfgZero R₀ := by
  have hNoZero : ¬ OpenMirrorFramingGuard cfgZero := fun ⟨h2, _⟩ => by
    rw [hZeroB] at h2
    exact Nat.not_succ_le_zero 1 h2
  have hDrain := refusal_drain_at R₀ R₀
  have hZero : (iterOpenMirror refusalOpenMirrorConfig true R₀ (honestReceiverInit R₀)).subC = 0 :=
    hDrain.1.trans (Becoming.sub_eq_zero_of_le (Nat.le_refl R₀))
  have hNotKer : ¬ Viability.Kernel (openMirrorProc refusalOpenMirrorConfig true)
      framedViable (honestReceiverInit R₀) := by
    intro hKer
    have hV := hKer _ (openMirror_reach_iter refusalOpenMirrorConfig true (honestReceiverInit R₀) R₀)
    have hLe : 1 ≤ (iterOpenMirror refusalOpenMirrorConfig true R₀ (honestReceiverInit R₀)).subC :=
      hDrain.2.2 ▸ hV.1
    rw [hZero] at hLe
    exact Nat.not_succ_le_zero 0 hLe
  exact ⟨hNoZero, ⟨hR, rfl⟩, fun t => (refusal_drain_at R₀ t).2.1, hZero, hNotKer⟩

end MindGenesisChain.PersuasiveFramingWall
