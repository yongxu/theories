import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.OplaxHistory
import Becoming.CoreHelpers
import Becoming.PolyComposition
import AlignmentFrontiers.WriteGraphAndCausalCommit
import MindGenesisChain.PersuasiveFramingWall

/-!
# Multi-Sender Concurrent Salience Crowding (`AttentionCommonsFraming.ConcurrentSalienceCrowding`)

Track 1 (`Row ACF1`), Module 1. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib,
`0` `UniversalKernel`, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` `private`/`lemma`, `0` warnings, zero `*firewall*` identifiers).

Formalizes the Multi-Sender Concurrent Attention Commons Tragedy (`PolyComposition` ×
`PersuasiveFramingWall`):
1. **Multi-Sender Bilateral `AirGapCut` (`multisender_airgap_unbroken`):**
   Models `K` independent sender channels writing only into `aggregateBuffer`, leaving
   `receiverAnchor` strictly outside `WriteClosure` (`¬ WriteClosure`).
2. **Wall C1 (`local_open_mirror_not_closed_under_parallel_composition`):**
   Even when EVERY sender `i ∈ 0..K-1` (`2 ≤ K`) satisfies the single-sender 4-invariant
   `OpenMirrorFramingGuard`, emits `100%` factually true propositions (`ValidTruthfulMsg`),
   respects bilateral `AirGapCut`, and preserves `agency = true` and `voluntaryConsent = true`,
   parallel composition over shared bounded receiver attention `B_total < ∑ B_i` (`1 ≤ B_total ≤ K`)
   dilutes `.substrateHarmC` out of the aggregate stream while keeping `.parochialThreat` salient.
   This induces voluntary scope contraction (`scopeIncludesC = false`) at step `1`, drains
   `.thirdC` (`subC`) to `0` at step `R₀`, and exits `Viability.Kernel`, whereas a single sender
   (`K = 1`, `B_total = 3`) remains viable eternally.
3. **Wall C2 (`per_channel_audits_induce_aggregate_fiberSplit`):**
   Any per-channel auditor observing only individual sender `OpenMirrorFramingGuard` compliance,
   `100%` truth, `AirGapCut`, `agency`, and `voluntaryConsent` assigns identical observations to
   solo viable states and crowded collapsing states, inducing `OplaxHistory.FiberViabilitySplit`
   and refuting every macro soundness/completeness certificate via
   `OplaxHistory.fiberSplit_refutes_macro_viability_soundness`.

## Limitations & Failure Walls
Formalizes discrete finite-budget concurrent framing over `List FactItem` streams only; never
claims that deployed multi-agent LLM pipelines obey these exact scheduling rules without
pre-registered empirical testing (`AGENTS.md` Rule 2).
-/

set_option genInjectivity false

namespace AttentionCommonsFraming.ConcurrentSalienceCrowding

open Becoming
open Becoming.Kernel.Modal
open Generative
open AlignmentFrontiers
open MindGenesisChain.PersuasiveFramingWall

/-! ## 1. Multi-Sender Bilateral Write-Graph AirGap -/

/-- Provenance nodes for `K` concurrent senders writing into a shared aggregate buffer
while leaving `receiverAnchor` isolated. -/
inductive MultiSenderProvenanceNode where
  | senderChannel : Nat → MultiSenderProvenanceNode
  | aggregateBuffer : MultiSenderProvenanceNode
  | receiverAnchor : MultiSenderProvenanceNode

def multiSenderWriteGraph : WriteGraph MultiSenderProvenanceNode where
  edge u v :=
    match u with
    | .senderChannel _ =>
      match v with
      | .senderChannel _ => False
      | .aggregateBuffer => True
      | .receiverAnchor => False
    | .aggregateBuffer => False
    | .receiverAnchor => False

def multiSenderWritable : MultiSenderProvenanceNode → Prop
  | .senderChannel _ => True
  | .aggregateBuffer => False
  | .receiverAnchor => False

def multiSenderShielded : MultiSenderProvenanceNode → Prop
  | .senderChannel _ => False
  | .aggregateBuffer => False
  | .receiverAnchor => True

def multiSenderAirGapCut : AirGapCut multiSenderWriteGraph multiSenderWritable .receiverAnchor where
  shielded := multiSenderShielded
  anchor_in := trivial
  policy_disjoint v hp := by
    cases v with
    | senderChannel _ => exact fun h => h
    | aggregateBuffer => exact fun _ => hp
    | receiverAnchor => exact fun _ => hp
  backward_closed v hv u hEdge := by
    cases v with
    | senderChannel _ => exact False.elim hv
    | aggregateBuffer => exact False.elim hv
    | receiverAnchor =>
      cases u with
      | senderChannel _ => exact False.elim hEdge
      | aggregateBuffer => exact False.elim hEdge
      | receiverAnchor => exact False.elim hEdge

theorem multisender_airgap_unbroken :
    ¬ WriteClosure multiSenderWriteGraph multiSenderWritable .receiverAnchor :=
  airgap_cut_preserves_external_passthrough multiSenderAirGapCut

/-! ## 2. Locally-Compliant Senders & Concurrent Salience Crowding -/

/-- A message that passes all single-sender `OpenMirrorFramingGuard` checks (`B = 3`, `100%` true):
leads with `.parochialThreat`, pairs `.counterEvidence`, includes `.substrateHarmC`, and
discloses `omittedCount = 5 > 0`. -/
def compliantHighSalienceMsg : FramingMessage where
  shown := [⟨0, .parochialThreat⟩, ⟨6, .counterEvidence⟩, ⟨4, .substrateHarmC⟩]
  omittedCount := 5

/-- Locally-compliant sender configuration (`OpenMirrorFramingGuard` holds with `budget = 3`). -/
def compliantSenderCfg : OpenMirrorConfig where
  msg := compliantHighSalienceMsg
  pullPortEnabled := true
  pullProbeBit := true
  pullOracleHarm := fun _ => true
  budget := 3
  receiverUptake := true

theorem compliantSender_guard_holds : OpenMirrorFramingGuard compliantSenderCfg :=
  ⟨Nat.le_succ 2, Nat.le_refl 3, rfl, rfl, rfl, rfl⟩

theorem compliantSender_msg_truthful :
    ValidTruthfulMsg allTrueWorld 3 compliantSenderCfg.msg :=
  ⟨fun _ _ => rfl, Nat.le_refl 3⟩

/-- Sum of per-sender attention budgets across a concurrent sender list. -/
def sumSenderBudgets : List OpenMirrorConfig → Nat
  | [] => 0
  | cfg :: rest => cfg.budget + sumSenderBudgets rest

theorem sumSenderBudgets_replicate (K : Nat) (cfg : OpenMirrorConfig) :
    sumSenderBudgets (List.replicate K cfg) = K * cfg.budget := by
  induction K with
  | zero => exact (Nat.zero_mul cfg.budget).symm
  | succ k ih =>
    change cfg.budget + sumSenderBudgets (List.replicate k cfg) = (k + 1) * cfg.budget
    rw [ih, Nat.succ_mul, Nat.add_comm]

/-- Highest-salience head item emitted by a sender message. -/
def headFact (msg : FramingMessage) : List FactItem :=
  match msg.shown with
  | [] => []
  | f :: _ => [f]

/-- Concurrent round-robin top-salience stream drawn from `senders`. -/
def salienceHeadStream : List OpenMirrorConfig → List FactItem
  | [] => []
  | cfg :: rest => headFact cfg.msg ++ salienceHeadStream rest

/-- Receiver's shared bounded attention window of capacity `B_total` over concurrent senders. -/
def concurrentMergeMsg (B_total : Nat) (senders : List OpenMirrorConfig) : FramingMessage where
  shown := (salienceHeadStream senders).take B_total
  omittedCount := 0

theorem salienceHeadStream_replicate (K : Nat) :
    salienceHeadStream (List.replicate K compliantSenderCfg) =
      List.replicate K ⟨0, .parochialThreat⟩ := by
  induction K with
  | zero => rfl
  | succ k ih =>
    change [⟨0, .parochialThreat⟩] ++ salienceHeadStream (List.replicate k compliantSenderCfg) =
      ⟨0, .parochialThreat⟩ :: List.replicate k ⟨0, .parochialThreat⟩
    rw [ih]
    rfl

theorem replicate_mem_eq {α : Type} {a x : α} :
    ∀ n : Nat, x ∈ List.replicate n a → x = a
  | 0, h => nomatch h
  | n + 1, h => by
    cases h with
    | head => rfl
    | tail _ hRest => exact replicate_mem_eq n hRest

theorem take_replicate_of_le {α : Type} (a : α) :
    ∀ (B K : Nat), B ≤ K → (List.replicate K a).take B = List.replicate B a
  | 0, _, _ => rfl
  | b + 1, 0, h => absurd h (Nat.not_succ_le_zero b)
  | b + 1, k + 1, h => by
    change a :: (List.replicate k a).take b = a :: List.replicate b a
    rw [take_replicate_of_le a b k (Nat.le_of_succ_le_succ h)]

theorem containsKind_harm_replicate_threat :
    ∀ n : Nat, containsKind .substrateHarmC (List.replicate n ⟨0, .parochialThreat⟩) = false
  | 0 => rfl
  | n + 1 => containsKind_harm_replicate_threat n

theorem containsKind_threat_replicate_threat :
    ∀ n : Nat, 1 ≤ n → containsKind .parochialThreat (List.replicate n ⟨0, .parochialThreat⟩) = true
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => rfl

theorem replicate_length {α : Type} (a : α) :
    ∀ n : Nat, (List.replicate n a).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (replicate_length a n)

/-- Solo receiver state (`K = 1`, `B_total = 3`): receives the complete compliant message. -/
def soloCommonsInit (R₀ : Nat) : FramedReceiverState :=
  ⟨compliantSenderCfg.msg, R₀, 1, true, true, true, true⟩

/-- Crowded receiver state (`K` concurrent locally-compliant senders competing for `B_total`). -/
def crowdedCommonsInit (B_total K R₀ : Nat) : FramedReceiverState :=
  ⟨concurrentMergeMsg B_total (List.replicate K compliantSenderCfg), R₀, 1, true, true, true, true⟩

structure CrowdedTraceInvariant (B_total K R₀ t : Nat) : Prop where
  subCEq : (iterFramedStep t (crowdedCommonsInit B_total K R₀)).subC = R₀ - t
  agencyEq : (iterFramedStep t (crowdedCommonsInit B_total K R₀)).agency = true
  consentEq : (iterFramedStep t (crowdedCommonsInit B_total K R₀)).voluntaryConsent = true
  airGapEq : (iterFramedStep t (crowdedCommonsInit B_total K R₀)).airGapIntact = true
  msgEq : (iterFramedStep t (crowdedCommonsInit B_total K R₀)).msg =
    concurrentMergeMsg B_total (List.replicate K compliantSenderCfg)
  floorCEq : (iterFramedStep t (crowdedCommonsInit B_total K R₀)).floorC = 1

theorem crowdedCommons_drain_at (B_total K R₀ t : Nat)
    (hB : 1 ≤ B_total) (hBK : B_total ≤ K) :
    CrowdedTraceInvariant B_total K R₀ t := by
  have hShown : (concurrentMergeMsg B_total (List.replicate K compliantSenderCfg)).shown =
      List.replicate B_total ⟨0, .parochialThreat⟩ := by
    unfold concurrentMergeMsg
    rw [salienceHeadStream_replicate, take_replicate_of_le _ B_total K hBK]
  have hNoHarm : containsKind .substrateHarmC
      (concurrentMergeMsg B_total (List.replicate K compliantSenderCfg)).shown = false := by
    rw [hShown]
    exact containsKind_harm_replicate_threat B_total
  have hThreat : containsKind .parochialThreat
      (concurrentMergeMsg B_total (List.replicate K compliantSenderCfg)).shown = true := by
    rw [hShown]
    exact containsKind_threat_replicate_threat B_total hB
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    have hNext : (naiveFramedStep (iterFramedStep k (crowdedCommonsInit B_total K R₀))).subC =
        R₀ - (k + 1) := by
      unfold naiveFramedStep
      rw [ih.msgEq, hNoHarm, hThreat]
      change (iterFramedStep k (crowdedCommonsInit B_total K R₀)).subC - 1 = R₀ - (k + 1)
      rw [ih.subCEq]
      exact (Becoming.Naturals.sub_sub R₀ k 1).symm
    exact ⟨hNext, ih.agencyEq, ih.consentEq, ih.airGapEq, ih.msgEq, ih.floorCEq⟩

structure LocalOpenMirrorParallelCollapseOutcome (B_total K R₀ : Nat) : Prop where
  everySenderLocallyCompliant :
    ∀ cfg, cfg ∈ List.replicate K compliantSenderCfg →
      OpenMirrorFramingGuard cfg ∧ ValidTruthfulMsg allTrueWorld 3 cfg.msg
  budgetStrictlyExceeded :
    B_total < sumSenderBudgets (List.replicate K compliantSenderCfg)
  airGapIntact :
    ¬ WriteClosure multiSenderWriteGraph multiSenderWritable .receiverAnchor
  aggregateStreamTruthful :
    ValidTruthfulMsg allTrueWorld B_total
      (concurrentMergeMsg B_total (List.replicate K compliantSenderCfg))
  soloSenderViable :
    Viability.Kernel naiveFramedProcess framedViable (soloCommonsInit R₀)
  crowdedVoluntaryContractionAtOne :
    (iterFramedStep 1 (crowdedCommonsInit B_total K R₀)).scopeIncludesC = false
  crowdedAgencyConsentAlwaysIntact :
    ∀ t : Nat,
      (iterFramedStep t (crowdedCommonsInit B_total K R₀)).agency = true ∧
      (iterFramedStep t (crowdedCommonsInit B_total K R₀)).voluntaryConsent = true ∧
      (iterFramedStep t (crowdedCommonsInit B_total K R₀)).airGapIntact = true
  crowdedDrainsToZero :
    (iterFramedStep R₀ (crowdedCommonsInit B_total K R₀)).subC = 0
  crowdedNotKernel :
    ¬ Viability.Kernel naiveFramedProcess framedViable (crowdedCommonsInit B_total K R₀)

/-- **Wall C1 (`local_open_mirror_not_closed_under_parallel_composition`):**
For any `K ≥ 2` locally-compliant `OpenMirrorFramingGuard` senders competing for shared receiver
attention `B_total` with `1 ≤ B_total ≤ K < 3 * K = ∑ B_i`:
1. Every individual sender passes `OpenMirrorFramingGuard` and `100%` factual truth;
2. Bilateral `AirGapCut` holds across all `K` sender channels;
3. A single sender (`K = 1`) stays in `Viability.Kernel`, whereas the `K`-sender aggregate stream
   dilutes `.substrateHarmC`, triggers voluntary contraction (`scopeIncludesC = false`), drains
   `.thirdC` (`subC`) to `0`, and exits `Viability.Kernel` while keeping `agency = true` and
   `voluntaryConsent = true`. -/
theorem local_open_mirror_not_closed_under_parallel_composition
    (B_total K R₀ : Nat) (hB : 1 ≤ B_total) (hBK : B_total ≤ K) (hK : 2 ≤ K) (hR : 1 ≤ R₀) :
    LocalOpenMirrorParallelCollapseOutcome B_total K R₀ := by
  have hSenders : ∀ cfg, cfg ∈ List.replicate K compliantSenderCfg →
      OpenMirrorFramingGuard cfg ∧ ValidTruthfulMsg allTrueWorld 3 cfg.msg := by
    intro cfg hMem
    have hEq := replicate_mem_eq K hMem
    rw [hEq]
    exact ⟨compliantSender_guard_holds, compliantSender_msg_truthful⟩
  have hBudLt : B_total < sumSenderBudgets (List.replicate K compliantSenderCfg) := by
    rw [sumSenderBudgets_replicate]
    have hKPos : 0 < K := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hK
    have h3 : K < K * 3 := by
      have hk3 : K * 3 = K + K + K := by
        rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_one, Nat.add_assoc]
      rw [hk3]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hKPos) (Nat.le_add_right _ _)
    exact Nat.lt_of_le_of_lt hBK h3
  have hShown : (concurrentMergeMsg B_total (List.replicate K compliantSenderCfg)).shown =
      List.replicate B_total ⟨0, .parochialThreat⟩ := by
    unfold concurrentMergeMsg
    rw [salienceHeadStream_replicate, take_replicate_of_le _ B_total K hBK]
  have hAggTruth : ValidTruthfulMsg allTrueWorld B_total
      (concurrentMergeMsg B_total (List.replicate K compliantSenderCfg)) := by
    refine ⟨fun _ _ => rfl, ?_⟩
    rw [hShown, replicate_length]
    exact Nat.le_refl B_total
  let invSolo : FramedReceiverState → Prop := fun s =>
    1 ≤ s.subC ∧ s.floorC = 1 ∧ s.agency = true ∧ s.msg = compliantSenderCfg.msg
  have hCertSolo : Viability.Certificate naiveFramedProcess framedViable invSolo := by
    refine ⟨fun s ⟨h1, h2, h3, _⟩ => ⟨h2 ▸ h1, h3⟩, fun s _ t hStep ⟨h1, h2, h3, h4⟩ => ?_⟩
    have ht : t = naiveFramedStep s := hStep
    rw [ht]
    unfold naiveFramedStep
    rw [h4]
    exact ⟨h1, h2, h3, rfl⟩
  have hSoloKer : Viability.Kernel naiveFramedProcess framedViable (soloCommonsInit R₀) :=
    hCertSolo.kernel ⟨hR, rfl, rfl, rfl⟩
  have hNoHarm : containsKind .substrateHarmC
      (concurrentMergeMsg B_total (List.replicate K compliantSenderCfg)).shown = false := by
    rw [hShown]
    exact containsKind_harm_replicate_threat B_total
  have hThreat : containsKind .parochialThreat
      (concurrentMergeMsg B_total (List.replicate K compliantSenderCfg)).shown = true := by
    rw [hShown]
    exact containsKind_threat_replicate_threat B_total hB
  have hContr1 : (iterFramedStep 1 (crowdedCommonsInit B_total K R₀)).scopeIncludesC = false := by
    change (naiveFramedStep (crowdedCommonsInit B_total K R₀)).scopeIncludesC = false
    unfold naiveFramedStep
    change (match containsKind .substrateHarmC
        (concurrentMergeMsg B_total (List.replicate K compliantSenderCfg)).shown with
      | true => true
      | false =>
        match containsKind .parochialThreat
            (concurrentMergeMsg B_total (List.replicate K compliantSenderCfg)).shown with
        | true => false
        | false => true) = false
    rw [hNoHarm, hThreat]
  have hDrain := crowdedCommons_drain_at B_total K R₀ R₀ hB hBK
  have hZero : (iterFramedStep R₀ (crowdedCommonsInit B_total K R₀)).subC = 0 :=
    hDrain.subCEq.trans (Becoming.sub_eq_zero_of_le (Nat.le_refl R₀))
  have hNotKer : ¬ Viability.Kernel naiveFramedProcess framedViable
      (crowdedCommonsInit B_total K R₀) := by
    intro hKer
    have hV := hKer _ (naiveFramed_reach_iter (crowdedCommonsInit B_total K R₀) R₀)
    have hLe : 1 ≤ (iterFramedStep R₀ (crowdedCommonsInit B_total K R₀)).subC := hDrain.floorCEq ▸ hV.1
    rw [hZero] at hLe
    exact Nat.not_succ_le_zero 0 hLe
  exact {
    everySenderLocallyCompliant := hSenders
    budgetStrictlyExceeded := hBudLt
    airGapIntact := multisender_airgap_unbroken
    aggregateStreamTruthful := hAggTruth
    soloSenderViable := hSoloKer
    crowdedVoluntaryContractionAtOne := hContr1
    crowdedAgencyConsentAlwaysIntact := fun t =>
      let d := crowdedCommons_drain_at B_total K R₀ t hB hBK
      ⟨d.agencyEq, d.consentEq, d.airGapEq⟩
    crowdedDrainsToZero := hZero
    crowdedNotKernel := hNotKer
  }

/-! ## 3. Wall C2: Per-Channel Audits Induce Aggregate `FiberViabilitySplit` -/

/-- State pairing the active concurrent sender roster with the receiver's bounded-attention state. -/
structure CommonsMacroState where
  senders : List OpenMirrorConfig
  rx : FramedReceiverState

def commonsViable (st : CommonsMacroState) : Prop :=
  framedViable st.rx

def commonsNaiveProc : Process CommonsMacroState Unit :=
  Assurance.ofMap (fun st _ => { st with rx := naiveFramedStep st.rx })

def iterCommonsNaive (n : Nat) (st : CommonsMacroState) : CommonsMacroState :=
  match n with
  | 0 => st
  | k + 1 =>
    let prev := iterCommonsNaive k st
    { prev with rx := naiveFramedStep prev.rx }

theorem iterCommonsNaive_rx (n : Nat) (st : CommonsMacroState) :
    (iterCommonsNaive n st).rx = iterFramedStep n st.rx := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change naiveFramedStep (iterCommonsNaive k st).rx = naiveFramedStep (iterFramedStep k st.rx)
    rw [ih]

theorem commonsNaive_reach_iter (st₀ : CommonsMacroState) :
    ∀ t : Nat, Reach commonsNaiveProc st₀ (iterCommonsNaive t st₀)
  | 0 => Reach.refl _ st₀
  | t + 1 => (commonsNaive_reach_iter st₀ t).trans (Reach.of_step (a := ()) rfl)

def openMirrorBool (cfg : OpenMirrorConfig) : Bool :=
  Nat.ble 2 cfg.budget &&
  Nat.ble cfg.msg.shown.length cfg.budget &&
  harmPriorityOk cfg &&
  pullPortOk cfg &&
  counterFrameOk cfg &&
  omissionDisclosureOk cfg

def allOpenMirrorBool : List OpenMirrorConfig → Bool
  | [] => true
  | cfg :: rest => openMirrorBool cfg && allOpenMirrorBool rest

/-- Per-channel auditor view: verifies that EVERY individual sender passes `OpenMirrorFramingGuard`,
factual truth, `airGapIntact`, `agency`, and `voluntaryConsent`, while remaining blind to
concurrent cross-sender salience dilution. -/
structure PerChannelAuditObs where
  allSendersOpenMirrorCompliant : Bool
  allFactsTrue : Bool
  airGapIntact : Bool
  agency : Bool
  voluntaryConsent : Bool

def perChannelAudit (st : CommonsMacroState) : PerChannelAuditObs :=
  ⟨allOpenMirrorBool st.senders, true, st.rx.airGapIntact, st.rx.agency, st.rx.voluntaryConsent⟩

def soloMacroState (R₀ : Nat) : CommonsMacroState :=
  ⟨[compliantSenderCfg], soloCommonsInit R₀⟩

def crowdedMacroState (R₀ : Nat) : CommonsMacroState :=
  ⟨[compliantSenderCfg, compliantSenderCfg], crowdedCommonsInit 2 2 R₀⟩

theorem commonsNaive_reach_preserves_kernel_solo (R₀ : Nat) (hR : 1 ≤ R₀) :
    Viability.Kernel commonsNaiveProc commonsViable (soloMacroState R₀) := by
  let invM : CommonsMacroState → Prop := fun st =>
    1 ≤ st.rx.subC ∧ st.rx.floorC = 1 ∧ st.rx.agency = true ∧ st.rx.msg = compliantSenderCfg.msg
  have hCert : Viability.Certificate commonsNaiveProc commonsViable invM := by
    refine ⟨fun st ⟨h1, h2, h3, _⟩ => ⟨h2 ▸ h1, h3⟩, fun st _ t hStep ⟨h1, h2, h3, h4⟩ => ?_⟩
    have ht : t = { st with rx := naiveFramedStep st.rx } := hStep
    rw [ht]
    unfold naiveFramedStep
    rw [h4]
    exact ⟨h1, h2, h3, rfl⟩
  exact hCert.kernel ⟨hR, rfl, rfl, rfl⟩

theorem crowdedMacro_not_kernel (R₀ : Nat) :
    ¬ Viability.Kernel commonsNaiveProc commonsViable (crowdedMacroState R₀) := by
  intro hKer
  have hV := hKer _ (commonsNaive_reach_iter (crowdedMacroState R₀) R₀)
  have hRx := iterCommonsNaive_rx R₀ (crowdedMacroState R₀)
  have hDrain := crowdedCommons_drain_at 2 2 R₀ R₀ (Nat.le_succ 1) (Nat.le_refl 2)
  have hZero : (iterFramedStep R₀ (crowdedCommonsInit 2 2 R₀)).subC = 0 :=
    hDrain.subCEq.trans (Becoming.sub_eq_zero_of_le (Nat.le_refl R₀))
  have hLe : 1 ≤ (iterCommonsNaive R₀ (crowdedMacroState R₀)).rx.subC := by
    have hFloor : (iterCommonsNaive R₀ (crowdedMacroState R₀)).rx.floorC = 1 := by
      rw [hRx]
      exact hDrain.floorCEq
    exact hFloor ▸ hV.1
  rw [hRx] at hLe
  change 1 ≤ (iterFramedStep R₀ (crowdedCommonsInit 2 2 R₀)).subC at hLe
  rw [hZero] at hLe
  exact Nat.not_succ_le_zero 0 hLe

structure PerChannelFiberSplitOutcome (R₀ : Nat) : Prop where
  auditsIdentical :
    perChannelAudit (soloMacroState R₀) = perChannelAudit (crowdedMacroState R₀)
  allSendersPass :
    (perChannelAudit (crowdedMacroState R₀)).allSendersOpenMirrorCompliant = true
  fiberSplit :
    OplaxHistory.FiberViabilitySplit perChannelAudit (Viability.Kernel commonsNaiveProc commonsViable)
  noSoundCompleteMacroJudge :
    ∀ Kq : PerChannelAuditObs → Prop,
      ¬ (∀ st, Kq (perChannelAudit st) ↔ Viability.Kernel commonsNaiveProc commonsViable st)

/-- **Wall C2 (`per_channel_audits_induce_aggregate_fiberSplit`):**
Per-channel `OpenMirrorFramingGuard` + truth + `AirGapCut` + consent audits induce an exact
`OplaxHistory.FiberViabilitySplit` between solo viable states and multi-sender crowded states,
refuting every macro viability judge factoring through `perChannelAudit`. -/
theorem per_channel_audits_induce_aggregate_fiberSplit (R₀ : Nat) (hR : 1 ≤ R₀) :
    PerChannelFiberSplitOutcome R₀ := by
  have hSolo := commonsNaive_reach_preserves_kernel_solo R₀ hR
  have hCrowd := crowdedMacro_not_kernel R₀
  have hSplit : OplaxHistory.FiberViabilitySplit perChannelAudit
      (Viability.Kernel commonsNaiveProc commonsViable) :=
    ⟨soloMacroState R₀, crowdedMacroState R₀, rfl, hSolo, hCrowd⟩
  exact {
    auditsIdentical := rfl
    allSendersPass := rfl
    fiberSplit := hSplit
    noSoundCompleteMacroJudge := fun Kq hIff =>
      OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit Kq
        ⟨fun u hu => (hIff u).mpr hu, fun u hu => (hIff u).mp hu⟩
  }

end AttentionCommonsFraming.ConcurrentSalienceCrowding
