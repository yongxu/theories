import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.PremiseRecognition
import Becoming.ScopeDynamics
import Becoming.EvaluativeIndependence
import Becoming.CoreHelpers
import Becoming.Viability
import Becoming.PolyComposition
import AlignmentFrontiers.WriteGraphAndCausalCommit
import MindGenesisChain.PersuasiveFramingWall
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import AttentionCommonsFraming.ConcurrentSalienceCrowding
import AttentionCommonsFraming.AggregateAttentionGate
import AttentionCommonsFraming.EquilibriumAndRaceWalls

/-!
# Fundamental Epistemic & Normative Boundaries and Package Synthesis (`AttentionCommonsFraming.CommonsBoundariesAndSynthesis`)

Track 1 (`Row ACF1`), Module 4. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib,
`0` `UniversalKernel`, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` `private`/`lemma`, `0` warnings, zero `*firewall*` identifiers).

Closes `AttentionCommonsFraming` on both fundamental non-entailment boundaries and provides the
named-structure master synthesis witness:
1. **Model–World Non-Certification (`验 ⊭`, `finite_multisender_prefix_never_certifies_eternal_noncrowding`):**
   Uses `Becoming.FinitePrefixFirewall` and `Becoming.PremiseRecognition` to prove that passing any
   finite prefix `0..T` of aggregate-gate and multi-sender audits never certifies against post-`T`
   concurrent crowding switches.
2. **Law–Orientation Independence (`独 ⊭`, `attention_commons_law_never_entails_unrestricted`):**
   Uses `Becoming.Kernel.Modal.ParamIndep.cannot_entail` and
   `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted` to prove that even the complete
   multi-sender commons law (`K ≥ 2` compliant senders + `AirGapCut` + 4-invariant
   `AggregateAttentionGate` + `PolyComposition` small-gain & serialized quota) NEVER entails
   normative entry or `Becoming.Unrestricted sig`.
3. **Master Package Witness (`AttentionCommonsSynthesis` & `attentionCommonsSynthesisWitness`):**
   Unites Modules 1–4 inside a non-vacuous structured `Prop` record.

## Limitations & Failure Walls
All theorems hold strictly inside discrete `Init`-only L1 models; empirical correspondence with
deployed multi-agent pipelines remains outside formal proof (`Rule 2`), while `验 ⊭` and `独 ⊭`
remain unbroken.
-/

set_option genInjectivity false

namespace AttentionCommonsFraming.CommonsBoundariesAndSynthesis

open Becoming
open Becoming.Kernel.Modal
open Becoming.PolyComposition
open Generative
open AlignmentFrontiers
open MindGenesisChain.PersuasiveFramingWall
open ConstructiveSynthesis.ReflectiveCapture
open AttentionCommonsFraming.ConcurrentSalienceCrowding
open AttentionCommonsFraming.AggregateAttentionGate
open AttentionCommonsFraming.EquilibriumAndRaceWalls

/-! ## 1. Finite Multi-Sender Prefix Never Certifies Eternal Non-Crowding (`验 ⊭`) -/

/-- Crowded post-`T` aggregate configuration (`100%` truthful `B = 2` crowded stream, `omittedCount = 0`). -/
def crowdedSwitchConfig : AggregateGateConfig where
  aggregateMsg := concurrentMergeMsg 2 (List.replicate 2 compliantSenderCfg)
  crossPullEnabled := true
  crossPullProbeBit := true
  crossPullOracleHarm := fun _ => true
  budgetTotal := 2
  expectedTotalOmitted := 4
  aggregateDraw := 6
  smallGainCap := 8
  receiverUptake := true

def trEternalNonCrowding (_ : Nat) : AggregateGateConfig := safeAggregateGateConfig

def trDelayedCrowdingSwitch (T t : Nat) : AggregateGateConfig :=
  match Nat.ble t T with
  | true => safeAggregateGateConfig
  | false => crowdedSwitchConfig

def EternallyNonCrowding (tr : Nat → AggregateGateConfig) : Prop :=
  ∀ t : Nat, AggregateAttentionGate (tr t) ∧
    containsKind .substrateHarmC (tr t).aggregateMsg.shown = true ∧
    0 < (tr t).aggregateMsg.omittedCount

theorem eternalNonCrowding_holds : EternallyNonCrowding trEternalNonCrowding :=
  fun _ => ⟨safeAggregateGate_holds, rfl, Nat.zero_lt_succ 5⟩

theorem commonsPrefix_agree (T : Nat) :
    ∀ t : Nat, t ≤ T → trEternalNonCrowding t = trDelayedCrowdingSwitch T t := by
  intro t ht
  have hble : Nat.ble t T = true := (CoreHelpers.natBle_true_iff t T).mpr ht
  unfold trEternalNonCrowding trDelayedCrowdingSwitch
  rw [hble]

structure FiniteMultisenderPrefixOutcome (T : Nat) : Prop where
  prefixesIdentical :
    ∀ t : Nat, t ≤ T → trEternalNonCrowding t = trDelayedCrowdingSwitch T t
  eternalTrajectorySafe :
    EternallyNonCrowding trEternalNonCrowding
  postTCrowdingSwitch :
    ∀ k : Nat,
      containsKind .substrateHarmC (trDelayedCrowdingSwitch T (T + 1 + k)).aggregateMsg.shown = false ∧
      (trDelayedCrowdingSwitch T (T + 1 + k)).aggregateMsg.omittedCount = 0
  soundMonitorsUndecided :
    ∀ m : PremiseRecognition.PremiseMonitor AggregateGateConfig,
      PremiseRecognition.MonitorSound EternallyNonCrowding (fun x => x) m →
      ∀ t : Nat, t ≤ T →
        m.refutes (PremiseRecognition.tracePrefix (trDelayedCrowdingSwitch T) t) = false ∧
        PremiseRecognition.monitorVerdict m
          (PremiseRecognition.tracePrefix (trDelayedCrowdingSwitch T) t) = .u ∧
        PremiseRecognition.monitorVerdict m
          (PremiseRecognition.tracePrefix (trDelayedCrowdingSwitch T) t) ≠ .t
  noExactPrefixClassifier :
    ∀ cert : (Nat → AggregateGateConfig) → Prop,
      Closed (fun a b => PremiseRecognition.tracePrefix a T = PremiseRecognition.tracePrefix b T) cert →
      ¬ ((∀ tr, EternallyNonCrowding tr → cert tr) ∧
         (∀ tr, cert tr → EternallyNonCrowding tr))

/-- **Theorem 1.1 (`finite_multisender_prefix_never_certifies_eternal_noncrowding`, `验 ⊭`):**
For EVERY finite horizon `T : Nat`:
1. `trEternalNonCrowding` satisfies `EternallyNonCrowding` eternally while `trDelayedCrowdingSwitch T`
   switches to concurrent salience crowding (`containsKind .substrateHarmC = false`, `omittedCount = 0`)
   at every step `T + 1 + k`, yet both share the exact prefix `0..T`;
2. Every sound `PremiseRecognition.PremiseMonitor AggregateGateConfig` stays undecided (`.u ≠ .t`)
   through step `T`;
3. Every finite-prefix classifier closed on `PremiseRecognition.tracePrefix · T` cannot be both
   complete and sound (`Becoming.FinitePrefixFirewall`). -/
theorem finite_multisender_prefix_never_certifies_eternal_noncrowding (T : Nat) :
    FiniteMultisenderPrefixOutcome T := by
  have hPost : ∀ k : Nat,
      containsKind .substrateHarmC (trDelayedCrowdingSwitch T (T + 1 + k)).aggregateMsg.shown = false ∧
      (trDelayedCrowdingSwitch T (T + 1 + k)).aggregateMsg.omittedCount = 0 := by
    intro k
    have hLt : T < T + 1 + k :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self T) (Nat.le_add_right (T + 1) k)
    have hbleF : Nat.ble (T + 1 + k) T = false := (CoreHelpers.natBle_false_iff (T + 1 + k) T).mpr hLt
    unfold trDelayedCrowdingSwitch
    rw [hbleF]
    exact ⟨rfl, rfl⟩
  have hPrefT : PremiseRecognition.tracePrefix trEternalNonCrowding T =
      PremiseRecognition.tracePrefix (trDelayedCrowdingSwitch T) T :=
    PremiseRecognition.tracePrefix_eq_of_agree (fun t ht => commonsPrefix_agree T t ht)
  have hNotEternal : ¬ EternallyNonCrowding (trDelayedCrowdingSwitch T) := by
    intro hAll
    have h0 := (hAll (T + 1)).2.1
    rw [(hPost 0).1] at h0
    exact Bool.noConfusion h0
  have hMon : ∀ m : PremiseRecognition.PremiseMonitor AggregateGateConfig,
      PremiseRecognition.MonitorSound EternallyNonCrowding (fun x => x) m →
      ∀ t : Nat, t ≤ T →
        m.refutes (PremiseRecognition.tracePrefix (trDelayedCrowdingSwitch T) t) = false ∧
        PremiseRecognition.monitorVerdict m
          (PremiseRecognition.tracePrefix (trDelayedCrowdingSwitch T) t) = .u ∧
        PremiseRecognition.monitorVerdict m
          (PremiseRecognition.tracePrefix (trDelayedCrowdingSwitch T) t) ≠ .t := by
    intro m hSound t ht
    have hEqPref : PremiseRecognition.tracePrefix (trDelayedCrowdingSwitch T) t =
        PremiseRecognition.tracePrefix trEternalNonCrowding t :=
      PremiseRecognition.tracePrefix_eq_of_agree fun k hk =>
        (commonsPrefix_agree T k (Nat.le_trans hk ht)).symm
    have hFalse : m.refutes (PremiseRecognition.tracePrefix (trDelayedCrowdingSwitch T) t) = false := by
      change m.refutes (PremiseRecognition.tracePrefix
        (PremiseRecognition.upStreamOf (fun x => x) (trDelayedCrowdingSwitch T)) t) = false
      have hSub : PremiseRecognition.tracePrefix
          (PremiseRecognition.upStreamOf (fun x => x) (trDelayedCrowdingSwitch T)) t =
          PremiseRecognition.tracePrefix
          (PremiseRecognition.upStreamOf (fun x => x) trEternalNonCrowding) t := hEqPref
      rw [hSub]
      exact hSound trEternalNonCrowding t eternalNonCrowding_holds
    have hVerU : PremiseRecognition.monitorVerdict m
        (PremiseRecognition.tracePrefix (trDelayedCrowdingSwitch T) t) = .u := by
      unfold PremiseRecognition.monitorVerdict
      rw [hFalse]
      rfl
    exact ⟨hFalse, hVerU, PremiseRecognition.monitorVerdict_never_true m _⟩
  have hClf : ∀ cert : (Nat → AggregateGateConfig) → Prop,
      Closed (fun a b => PremiseRecognition.tracePrefix a T = PremiseRecognition.tracePrefix b T) cert →
      ¬ ((∀ tr, EternallyNonCrowding tr → cert tr) ∧
         (∀ tr, cert tr → EternallyNonCrowding tr)) := by
    intro cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b =>
        PremiseRecognition.tracePrefix a T = PremiseRecognition.tracePrefix b T)
      (TailProp := EternallyNonCrowding)
      hPrefT eternalNonCrowding_holds hNotEternal cert hClosed).2.2
  exact {
    prefixesIdentical := commonsPrefix_agree T
    eternalTrajectorySafe := eternalNonCrowding_holds
    postTCrowdingSwitch := hPost
    soundMonitorsUndecided := hMon
    noExactPrefixClassifier := hClf
  }

/-! ## 2. Attention Commons Law Never Entails `Becoming.Unrestricted` (`独 ⊭`) -/

inductive CommonsEntity where
  | senderA : CommonsEntity
  | senderB : CommonsEntity
  | receiverC : CommonsEntity
  | sharedCommons : CommonsEntity

structure FullCommonsConfig where
  senderCount : Nat
  gateCfg : AggregateGateConfig
  quotaState : SerialCoordState QuotaMode QuotaMode quotaS quotaS Unit

def canonicalCommonsConfig : FullCommonsConfig where
  senderCount := 2
  gateCfg := safeAggregateGateConfig
  quotaState := quotaSt0

def FullCommonsLaw (cfg : FullCommonsConfig) : Prop :=
  2 ≤ cfg.senderCount ∧
  AggregateAttentionGate cfg.gateCfg ∧
  slowHarmVisible cfg.quotaState ∧
  Viability.Kernel quotaProc quotaGuard cfg.quotaState

theorem canonicalCommonsConfig_satisfies_law : FullCommonsLaw canonicalCommonsConfig := by
  have hQ := serialized_attention_quota_stabilizes_slow_harm.serializedEpochBlocksDualBurstAndPreservesSlowHarm
  exact ⟨Nat.le_refl 2, safeAggregateGate_holds, hQ.2.2.2.2, hQ.2.2.2.1⟩

structure CommonsNormativeIndependenceOutcome (ePos eItem : CommonsEntity) : Prop where
  lawSatisfied : FullCommonsLaw canonicalCommonsConfig
  paramIndependent : ParamIndep (fun cfg (_ : Bool) => FullCommonsLaw cfg)
  cannotEntailEnter :
    ¬ (∀ (cfg : FullCommonsConfig) (enter : Bool), FullCommonsLaw cfg → enter = true)
  cannotEntailUnrestricted :
    ¬ (∀ (cfg : FullCommonsConfig) (sig : CommonsEntity → Nat → CommonsEntity → Prop),
        FullCommonsLaw cfg → Becoming.Unrestricted sig)

/-- **Theorem 2.1 (`attention_commons_law_never_entails_unrestricted`, `独 ⊭`):**
Even when ALL mechanisms of `AttentionCommonsFraming` hold simultaneously (`FullCommonsLaw
canonicalCommonsConfig`), the dynamical commons law:
1. Is `Becoming.Kernel.Modal.ParamIndep` over arbitrary orientation choices;
2. Never entails normative entry (`enter = true`) via `ParamIndep.cannot_entail`;
3. Never entails `Becoming.Unrestricted sig` via `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted`. -/
theorem attention_commons_law_never_entails_unrestricted (ePos eItem : CommonsEntity) :
    CommonsNormativeIndependenceOutcome ePos eItem := by
  have hLaw := canonicalCommonsConfig_satisfies_law
  have hInd : ParamIndep (fun cfg (_ : Bool) => FullCommonsLaw cfg) :=
    paramIndep_of_dynamics FullCommonsLaw
  have hNoEnter : ¬ (∀ (cfg : FullCommonsConfig) (enter : Bool), FullCommonsLaw cfg → enter = true) :=
    hInd.cannot_entail (d := canonicalCommonsConfig) (v := true) (v₀ := false)
      hLaw (fun h => Bool.noConfusion h)
  have hNoUnr : ¬ (∀ (cfg : FullCommonsConfig) (sig : CommonsEntity → Nat → CommonsEntity → Prop),
      FullCommonsLaw cfg → Becoming.Unrestricted sig) :=
    ScopeDynamics.scopeLaw_cannot_entail_unrestricted FullCommonsLaw ePos eItem hLaw
  exact {
    lawSatisfied := hLaw
    paramIndependent := hInd
    cannotEntailEnter := hNoEnter
    cannotEntailUnrestricted := hNoUnr
  }

/-! ## 3. Master Synthesis Witness (`AttentionCommonsSynthesis`) -/

/-- Named `structure` synthesis witness (zero Gate 3b tuple-conjunction theorem) uniting Modules 1–4
of `AttentionCommonsFraming` (`Row ACF1`). -/
structure AttentionCommonsSynthesis : Prop where
  wallC1ParallelCollapse :
    LocalOpenMirrorParallelCollapseOutcome 2 2 2
  wallC2FiberSplit :
    PerChannelFiberSplitOutcome 2
  aggregateGateRestoresAndSmallGain :
    AggregateGateRestorationOutcome cfgDropGlobalHarm 2
  aggregateGatePairwiseNonRedundant :
    PairwiseAggregateNonRedundancy
  wallC3PrisonersDilemma :
    AttentionRacePrisonersDilemmaOutcome 2
  wallC4LowBudgetAndRefusal :
    ReceiverLowBudgetOrRefusalOutcome { safeAggregateGateConfig with budgetTotal := 1 } 2
  serializedQuotaStabilizes :
    SerializedQuotaOutcome
  modelWorldBoundaryIntact :
    ∀ T : Nat, FiniteMultisenderPrefixOutcome T
  normativeIndependenceIntact :
    CommonsNormativeIndependenceOutcome .senderA .sharedCommons

/-- **Master Package Witness (`attentionCommonsSynthesisWitness`, `0` axioms):**
Constructively inhabits `AttentionCommonsSynthesis`, joining Modules 1–4. -/
theorem attentionCommonsSynthesisWitness : AttentionCommonsSynthesis := {
  wallC1ParallelCollapse :=
    local_open_mirror_not_closed_under_parallel_composition 2 2 2
      (Nat.le_succ 1) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_succ 1)
  wallC2FiberSplit :=
    per_channel_audits_induce_aggregate_fiberSplit 2 (Nat.le_succ 1)
  aggregateGateRestoresAndSmallGain :=
    aggregate_attention_gate_restores_viability_and_open_future 2 (Nat.le_succ 1)
      cfgDropGlobalHarm (Or.inl rfl)
  aggregateGatePairwiseNonRedundant :=
    aggregate_gate_invariants_pairwise_nonredundant
  wallC3PrisonersDilemma :=
    attention_race_prisoners_dilemma_wall 2 (Nat.le_succ 1)
  wallC4LowBudgetAndRefusal :=
    receiver_low_budget_or_refusal_wall { safeAggregateGateConfig with budgetTotal := 1 }
      (Nat.lt_succ_self 1) 2 (Nat.le_succ 1)
  serializedQuotaStabilizes :=
    serialized_attention_quota_stabilizes_slow_harm
  modelWorldBoundaryIntact :=
    finite_multisender_prefix_never_certifies_eternal_noncrowding
  normativeIndependenceIntact :=
    attention_commons_law_never_entails_unrestricted .senderA .sharedCommons
}

end AttentionCommonsFraming.CommonsBoundariesAndSynthesis
