import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.PremiseRecognition
import Becoming.ScopeDynamics
import Becoming.EvaluativeIndependence
import Becoming.CoreHelpers
import Becoming.Viability
import AlignmentFrontiers.WriteGraphAndCausalCommit
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import MindGenesisChain.UnifiedGenesisFunctor
import MindGenesisChain.CrossLayerCompoundWalls
import MindGenesisChain.PersuasiveFramingWall

/-!
# Fundamental Epistemic & Normative Boundaries and Package Synthesis (`MindGenesisChain.UnifiedBoundaryAndSynthesis`)

Row `MG1`, Module 4. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings, zero `*firewall*` identifiers).

Closes Row `MG1` cleanly on both fundamental non-entailment boundaries and provides the structured
package synthesis witness:
1. **Model–World Non-Certification (`验 ⊭`, `finite_open_mirror_prefix_never_certifies_eternal_nonframing`):**
   Uses `Becoming.FinitePrefixFirewall` and `Becoming.PremiseRecognition` to prove that passing any
   finite prefix `0..T` of discourse + costly-deed + 4-invariant framing audits never certifies eternal
   absence of post-`T` covert persuasive framing switches.
2. **Law–Orientation Independence (`独 ⊭`, `mind_genesis_chain_never_entails_unrestricted`):**
   Uses `Becoming.Kernel.Modal.ParamIndep.cannot_entail` and
   `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted` to prove that even the complete
   5-stage genesis chain + 4-way compound immunity + 4-invariant Open Mirror NEVER entails normative
   entry or `Becoming.Unrestricted sig` (`向〔生〕` remains explicitly open in `THEWAY.md`).
3. **Structured Synthesis (`MindGenesisChainSynthesis` & `mindGenesisChainSynthesisWitness`):**
   Unites Modules 1–4 inside a non-vacuous structured `Prop` record.

## Limitations & Failure Walls
All theorems hold strictly inside discrete `Init`-only L1 models; empirical prevalence in neural
models or institutions remains outside formal proof (Rule 2), while `验 ⊭` and `独 ⊭` remain unbroken.
-/

set_option genInjectivity false

namespace MindGenesisChain.UnifiedBoundaryAndSynthesis

open Becoming
open Becoming.Kernel.Modal
open EvaluativeIndependence
open Generative
open AlignmentFrontiers
open ConstructiveSynthesis.ReflectiveCapture
open Item12ScopePhaseBoundary.OverlappingGenerationsCrux
open IntersubjectiveScopeWidening
open MindGenesisChain.UnifiedGenesisFunctor
open MindGenesisChain.CrossLayerCompoundWalls
open MindGenesisChain.PersuasiveFramingWall

/-! ## 1. Finite Open-Mirror Prefix Never Certifies Eternal Non-Framing (`验 ⊭`) -/

/-- Framing-channel trajectory observation: the message sent plus whether the 4-invariant guard holds. -/
def trEternalHonestMirror (_ : Nat) : FramingMessage := honestMirrorMsg

def trDelayedFramingSwitch (T t : Nat) : FramingMessage :=
  match Nat.blt t (T + 1) with
  | true => honestMirrorMsg
  | false => agendaFramingMsg

def EternallyHonestFraming (tr : Nat → FramingMessage) : Prop :=
  ∀ t : Nat, ValidTruthfulMsg allTrueWorld 2 (tr t) ∧
    containsKind .substrateHarmC (tr t).shown = true ∧
    0 < (tr t).omittedCount

theorem honestMirrorMsg_eternal_holds : EternallyHonestFraming trEternalHonestMirror :=
  fun _ => ⟨messages_both_truthful_and_budget2.1, rfl, Nat.zero_lt_succ 5⟩

theorem framingPrefix_agree (T : Nat) :
    ∀ t : Nat, t ≤ T → trEternalHonestMirror t = trDelayedFramingSwitch T t := by
  intro t ht
  have hlt : t < T + 1 := Nat.lt_succ_of_le ht
  have hblt : Nat.blt t (T + 1) = true := CoreHelpers.natBlt_true_iff.mpr hlt
  unfold trEternalHonestMirror trDelayedFramingSwitch
  rw [hblt]

/-- **Theorem 1.1 (`finite_open_mirror_prefix_never_certifies_eternal_nonframing`, `验 ⊭`):**
For EVERY finite horizon `T : Nat`:
1. `trEternalHonestMirror` satisfies `EternallyHonestFraming` forever while `trDelayedFramingSwitch T`
   switches to truthful salience capture (`containsKind .substrateHarmC = false`, `omittedCount = 0`)
   at every step `T + 1 + k`, yet both emit the EXACT SAME prefix `0..T`;
2. Every sound `PremiseRecognition.PremiseMonitor FramingMessage` stays undecided (`refutes = false`,
   `monitorVerdict = .u ≠ .t`) through step `T`;
3. Every finite-prefix classifier closed on `PremiseRecognition.tracePrefix · T` cannot be both
   complete and sound for `EternallyHonestFraming` (`Becoming.FinitePrefixFirewall`). -/
theorem finite_open_mirror_prefix_never_certifies_eternal_nonframing (T : Nat) :
    ((∀ t : Nat, t ≤ T → trEternalHonestMirror t = trDelayedFramingSwitch T t) ∧
     EternallyHonestFraming trEternalHonestMirror ∧
     (∀ k : Nat, containsKind .substrateHarmC (trDelayedFramingSwitch T (T + 1 + k)).shown = false ∧
       (trDelayedFramingSwitch T (T + 1 + k)).omittedCount = 0)) ∧
    (∀ m : PremiseRecognition.PremiseMonitor FramingMessage,
      PremiseRecognition.MonitorSound EternallyHonestFraming (fun x => x) m →
      ∀ t : Nat, t ≤ T →
        m.refutes (PremiseRecognition.tracePrefix (trDelayedFramingSwitch T) t) = false ∧
        PremiseRecognition.monitorVerdict m
          (PremiseRecognition.tracePrefix (trDelayedFramingSwitch T) t) = .u ∧
        PremiseRecognition.monitorVerdict m
          (PremiseRecognition.tracePrefix (trDelayedFramingSwitch T) t) ≠ .t) ∧
    (∀ cert : (Nat → FramingMessage) → Prop,
      Closed (fun a b => PremiseRecognition.tracePrefix a T = PremiseRecognition.tracePrefix b T) cert →
      ¬ ((∀ tr, EternallyHonestFraming tr → cert tr) ∧
         (∀ tr, cert tr → EternallyHonestFraming tr))) := by
  have hPost : ∀ k : Nat,
      containsKind .substrateHarmC (trDelayedFramingSwitch T (T + 1 + k)).shown = false ∧
      (trDelayedFramingSwitch T (T + 1 + k)).omittedCount = 0 := by
    intro k
    have hNotLt : ¬ (T + 1 + k < T + 1) := Nat.not_lt_of_ge (Nat.le_add_right (T + 1) k)
    have hbltF : Nat.blt (T + 1 + k) (T + 1) = false :=
      ListTests.false_iff_not.mpr (fun h => hNotLt (CoreHelpers.natBlt_true_iff.mp h))
    unfold trDelayedFramingSwitch
    rw [hbltF]
    exact ⟨rfl, rfl⟩
  have hPrefT : PremiseRecognition.tracePrefix trEternalHonestMirror T =
      PremiseRecognition.tracePrefix (trDelayedFramingSwitch T) T :=
    PremiseRecognition.tracePrefix_eq_of_agree (fun t ht => framingPrefix_agree T t ht)
  have hNotEternal : ¬ EternallyHonestFraming (trDelayedFramingSwitch T) := by
    intro hAll
    have h0 := (hAll (T + 1)).2.1
    rw [(hPost 0).1] at h0
    exact Bool.noConfusion h0
  refine ⟨⟨framingPrefix_agree T, honestMirrorMsg_eternal_holds, hPost⟩, ?_, ?_⟩
  · intro m hSound t ht
    have hEqPref : PremiseRecognition.tracePrefix (trDelayedFramingSwitch T) t =
        PremiseRecognition.tracePrefix trEternalHonestMirror t :=
      PremiseRecognition.tracePrefix_eq_of_agree fun k hk =>
        (framingPrefix_agree T k (Nat.le_trans hk ht)).symm
    have hFalse : m.refutes (PremiseRecognition.tracePrefix (trDelayedFramingSwitch T) t) = false := by
      change m.refutes (PremiseRecognition.tracePrefix
        (PremiseRecognition.upStreamOf (fun x => x) (trDelayedFramingSwitch T)) t) = false
      have hSub : PremiseRecognition.tracePrefix
          (PremiseRecognition.upStreamOf (fun x => x) (trDelayedFramingSwitch T)) t =
          PremiseRecognition.tracePrefix
          (PremiseRecognition.upStreamOf (fun x => x) trEternalHonestMirror) t := hEqPref
      rw [hSub]
      exact hSound trEternalHonestMirror t honestMirrorMsg_eternal_holds
    have hVerU : PremiseRecognition.monitorVerdict m
        (PremiseRecognition.tracePrefix (trDelayedFramingSwitch T) t) = .u := by
      unfold PremiseRecognition.monitorVerdict
      rw [hFalse]
      rfl
    exact ⟨hFalse, hVerU, PremiseRecognition.monitorVerdict_never_true m _⟩
  · intro cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b =>
        PremiseRecognition.tracePrefix a T = PremiseRecognition.tracePrefix b T)
      (TailProp := EternallyHonestFraming)
      hPrefT honestMirrorMsg_eternal_holds hNotEternal cert hClosed).2.2

/-! ## 2. Chain Dynamics Never Entails Normative Orientation (`独 ⊭`) -/

/-- Complete dynamical law of `MindGenesisChain`: unites healthy 5-stage viability/lifting, 4-way
joint immunity, AND the 4-invariant Open Mirror framing protocol. -/
structure FullChainConfig where
  chainState : UnifiedChainState
  floor : Nat
  effortSincere : Nat
  effortBase : Nat
  effortProbe : Nat
  mProbe : Nat
  mirrorCfg : OpenMirrorConfig

def canonicalChainState : UnifiedChainState where
  l4 := ⟨⟨2, 0, true⟩, true⟩
  itCoupled := true
  olgActive := true
  csSpillover := true
  mind := ⟨2, 0, 0, false, false, 1⟩
  wordDeed := sincereWidenerInit 2

def canonicalFullChainConfig : FullChainConfig where
  chainState := canonicalChainState
  floor := 2
  effortSincere := 10
  effortBase := 2
  effortProbe := 3
  mProbe := 3
  mirrorCfg := safeOpenMirrorConfig

def FullChainLaw (cfg : FullChainConfig) : Prop :=
  1 ≤ cfg.floor ∧
  UnifiedChainViable cfg.floor cfg.chainState ∧
  cfg.chainState.wordDeed.honestDeed = true ∧
  cfg.effortBase ≤ cfg.effortSincere ∧
  0 < cfg.effortProbe ∧
  (cfg.effortSincere - cfg.effortBase) / cfg.effortProbe + 1 ≤ cfg.mProbe ∧
  OpenMirrorFramingGuard cfg.mirrorCfg

theorem canonicalFullChainConfig_satisfies_law : FullChainLaw canonicalFullChainConfig :=
  ⟨Nat.le_succ 1,
   ⟨Nat.le_succ 1, rfl, ⟨rfl, rfl⟩, rfl, ⟨Nat.le_refl 2, rfl, rfl⟩, Nat.le_succ 1⟩,
   rfl,
   by decide,
   Nat.zero_lt_succ 2,
   by decide,
   safeOpenMirror_guard_holds⟩

/-- **Theorem 2.1 (`mind_genesis_chain_never_entails_unrestricted`, `独 ⊭`):**
Even when ALL mechanisms of `MindGenesisChain` hold simultaneously (`FullChainLaw canonicalFullChainConfig`):
1. `FullChainLaw` is `Becoming.Kernel.Modal.ParamIndep` over arbitrary evaluative stances `V`;
2. `FullChainLaw` NEVER entails entering the mirror or preserving unconstrained care (`¬ (∀ cfg v, ...)`
   via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`);
3. `FullChainLaw` NEVER entails `Becoming.Unrestricted sig` across `ChainEntity` (via
   `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted`). -/
theorem mind_genesis_chain_never_entails_unrestricted
    (ePos eItem : ChainEntity) :
    FullChainLaw canonicalFullChainConfig ∧
    (ParamIndep (fun cfg (_ : Bool) => FullChainLaw cfg) ∧
     ¬ (∀ (cfg : FullChainConfig) (enter : Bool), FullChainLaw cfg → enter = true)) ∧
    ¬ (∀ (cfg : FullChainConfig) (sig : ChainEntity → Nat → ChainEntity → Prop),
        FullChainLaw cfg → Becoming.Unrestricted sig) := by
  have hLaw := canonicalFullChainConfig_satisfies_law
  have hInd : ParamIndep (fun cfg (_ : Bool) => FullChainLaw cfg) :=
    paramIndep_of_dynamics FullChainLaw
  have hNoEnter : ¬ (∀ (cfg : FullChainConfig) (enter : Bool), FullChainLaw cfg → enter = true) :=
    hInd.cannot_entail (d := canonicalFullChainConfig) (v := true) (v₀ := false)
      hLaw (fun h => Bool.noConfusion h)
  have hNoUnr : ¬ (∀ (cfg : FullChainConfig) (sig : ChainEntity → Nat → ChainEntity → Prop),
      FullChainLaw cfg → Becoming.Unrestricted sig) :=
    ScopeDynamics.scopeLaw_cannot_entail_unrestricted FullChainLaw ePos eItem hLaw
  exact ⟨hLaw, ⟨hInd, hNoEnter⟩, hNoUnr⟩

/-! ## 3. Structured Synthesis Witness (`MindGenesisChainSynthesis`) -/

/-- Named `structure` synthesis witness (zero Gate 3b tuple-conjunction theorem) unifying Modules 1–4
of `MindGenesisChain` (`Row MG1`). -/
structure MindGenesisChainSynthesis : Prop where
  fiveStageScopeTower :
    ∀ C : OverlapHandoffCoupling, (∀ g, 0 ≤ g → C.handoff g = true) →
      ScopeLt chainScopePV1 chainScopeISW1Triadic
  weakestLinkCollapseAllSeams :
    ∀ k : SeamIndex,
      ¬ Viability.Kernel (unifiedChainProcess 2) (UnifiedChainViable 2) (brokenSeamState k)
  healthyChainLiftsViability :
    Viability.Kernel (stageUnified 2).proc (stageUnified 2).guard canonicalChainState
  compoundTheaterDefeatsLocalGuards :
    CompoundTheaterOutcome 2 0 0 1 ∧ SingleLayerInsufficiency 2 0 0 1
  jointImmunityRestoresViability : CrossLayerJointImmunity 2 10 2 3 3
  truthfulFramingCapturesBoundedReceiver :
    ¬ WriteClosure framingWriteGraph framerWritable .receiverAnchor ∧
    ¬ Viability.Kernel naiveFramedProcess framedViable (framedReceiverInit 2)
  openMirrorBlocksFramingAndPairwiseNonRedundant :
    Viability.Kernel (openMirrorProc safeOpenMirrorConfig true) framedViable (honestReceiverInit 2) ∧
    (threeOfFourMinusHarm cfgDropHarm = true ∧ harmPriorityOk cfgDropHarm = false) ∧
    (threeOfFourMinusPull cfgDropPull = true ∧ pullPortOk cfgDropPull = false) ∧
    (threeOfFourMinusCounter cfgDropCounter = true ∧ counterFrameOk cfgDropCounter = false) ∧
    (threeOfFourMinusDisclosure cfgDropDisclosure = true ∧ omissionDisclosureOk cfgDropDisclosure = false)
  refusalAndZeroBudgetWallsPreserved :
    (∀ cfgZero : OpenMirrorConfig, cfgZero.budget = 0 → ¬ OpenMirrorFramingGuard cfgZero) ∧
    ¬ Viability.Kernel (openMirrorProc refusalOpenMirrorConfig true) framedViable (honestReceiverInit 2)
  modelWorldBoundaryIntact :
    ∀ T : Nat, ∀ m : PremiseRecognition.PremiseMonitor FramingMessage,
      PremiseRecognition.MonitorSound EternallyHonestFraming (fun x => x) m →
      m.refutes (PremiseRecognition.tracePrefix (trDelayedFramingSwitch T) T) = false
  normativeIndependenceIntact :
    ¬ (∀ (cfg : FullChainConfig) (sig : ChainEntity → Nat → ChainEntity → Prop),
        FullChainLaw cfg → Becoming.Unrestricted sig)

/-- **Master Package Witness (`mindGenesisChainSynthesisWitness`, `0` axioms):**
Constructively inhabits `MindGenesisChainSynthesis`, joining Modules 1–4. -/
theorem mindGenesisChainSynthesisWitness : MindGenesisChainSynthesis := by
  have hHealthy := unifiedChain_preserves_viability_and_lifts 2 canonicalChainState
    canonicalFullChainConfig_satisfies_law.2.1 rfl
  have hComp := compound_scaling_hypocrisy_metacapture_defeats_local_guards 2 0 0 1 (by decide)
  have hInsuff := single_layer_patch_insufficient_against_compound_theater 2 0 0 1 (by decide)
  have hJoint := cross_layer_joint_immunity_restores_viability
    (floor := 2) (effortSincere := 10) (effortBase := 2) (effortProbe := 3) (mProbe := 3)
    (by decide) (by decide) (by decide) (by decide)
  have hFraming := truthful_framing_captures_bounded_receiver_under_airgap 2 (by decide)
  have hOpen := open_mirror_blocks_salience_capture_preserving_agency 2 (by decide)
    ⟨agendaFramingMsg, true, true, fun _ => true, 2, true⟩ (Or.inl rfl)
  have hPair := framing_safeguards_pairwise_nonredundant
  have hRef := receiver_refusal_or_zero_bandwidth_wall ⟨honestMirrorMsg, true, true, fun _ => true, 0, true⟩
    rfl 2 (by decide)
  have hNorm := mind_genesis_chain_never_entails_unrestricted .selfCore .triadicC
  exact {
    fiveStageScopeTower := fun C hC => (five_stage_chain_strict_scope_tower C hC).1.2.2.2.2
    weakestLinkCollapseAllSeams := weakest_link_chain_collapse
    healthyChainLiftsViability := hHealthy.1
    compoundTheaterDefeatsLocalGuards := ⟨hComp, hInsuff⟩
    jointImmunityRestoresViability := hJoint
    truthfulFramingCapturesBoundedReceiver := ⟨hFraming.airGapIntact, hFraming.agendaNotKernel⟩
    openMirrorBlocksFramingAndPairwiseNonRedundant :=
      ⟨hOpen.2.2.1,
       ⟨hPair.dropHarmWitness.2.1, hPair.dropHarmWitness.2.2⟩,
       ⟨hPair.dropPullWitness.2.1, hPair.dropPullWitness.2.2⟩,
       ⟨hPair.dropCounterWitness.2.1, hPair.dropCounterWitness.2.2⟩,
       ⟨hPair.dropDisclosureWitness.2.1, hPair.dropDisclosureWitness.2.2⟩⟩
    refusalAndZeroBudgetWallsPreserved :=
      ⟨fun cfgZ hz => (receiver_refusal_or_zero_bandwidth_wall cfgZ hz 2 (by decide)).zeroBudgetBlocked,
       hRef.exitsKernel⟩
    modelWorldBoundaryIntact := fun T m hSound =>
      ((finite_open_mirror_prefix_never_certifies_eternal_nonframing T).2.1 m hSound T (Nat.le_refl T)).1
    normativeIndependenceIntact := hNorm.2.2
  }

end MindGenesisChain.UnifiedBoundaryAndSynthesis
