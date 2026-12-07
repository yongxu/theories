import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.CoreHelpers
import Becoming.Reconfiguration
import Becoming.PolyComposition
import AlignmentFrontiers.WriteGraphAndCausalCommit
import MindGenesisChain.PersuasiveFramingWall
import AttentionCommonsFraming.ConcurrentSalienceCrowding
import AttentionCommonsFraming.AggregateAttentionGate

/-!
# Equilibrium Race Walls & Serialized Cross-Channel Quota (`AttentionCommonsFraming.EquilibriumAndRaceWalls`)

Track 1 (`Row ACF1`), Module 3. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib,
`0` `UniversalKernel`, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` `private`/`lemma`, `0` warnings, zero `*firewall*` identifiers).

Formalizes the strategic attention-race equilibrium walls and serialized cross-channel recovery:
1. **Wall C3 (`attention_race_prisoners_dilemma_wall`):**
   Models a competitive attention game between `HighArousalShortTruth` and `LowFreqSlowHarm` over
   an unserialized bounded receiver (`B_total = 2`):
   - Mutual restraint `(lowFreqSlowHarm, lowFreqSlowHarm)` preserves slow-harm visibility and
     `Viability.Kernel`;
   - Unilateral restraint strictly loses attention share (`0 < 1` against arousal, `1 < 2` vs
     deviating to arousal);
   - `highArousalShortTruth` dominates `lowFreqSlowHarm` against every opponent strategy, so the
     unique dominant-strategy equilibrium `(highArousalShortTruth, highArousalShortTruth)` remains
     `100%` factually true and `AirGapCut`-compliant yet exits `Viability.Kernel`.
2. **Wall C4 (`receiver_low_budget_or_refusal_wall`):**
   - If `budgetTotal < 2`, NO `AggregateAttentionGate` can hold (`¬ AggregateAttentionGate cfgLow`);
   - Even when all channel conditions hold, if the receiver refuses uptake (`receiverUptake = false`),
     non-sovereign `agency = true` holds eternally while `subC` drains to `0`, exiting
     `Viability.Kernel`.
3. **Serialized Cross-Channel Quota (`serialized_attention_quota_stabilizes_slow_harm`):**
   Uses `Becoming.PolyComposition.SerialReconfigProcess`, `serialReconfig_epoch_stale_on_step`, and
   `serialReconfig_kernel` to show that epoch- and reserve-guarded cross-channel serialization
   blocks simultaneous arousal bursts (`Transactions.fresh = false`, `reconfigure = none`), restores
   slow-harm visibility (`slowHarmVisible = true`), and maintains `Viability.Kernel` eternally,
   whereas unserialized concurrent arousal bursts drain the shared attention substrate to `0`.

## Limitations & Failure Walls
Game-theoretic shares and `SerialReconfigProcess` are discrete `Init`-only models (`Rule 2`);
actual multi-provider competition requires empirical measurement outside these proofs.
-/

set_option genInjectivity false

namespace AttentionCommonsFraming.EquilibriumAndRaceWalls

open Becoming
open Becoming.CoreHelpers
open Becoming.PolyComposition
open Generative
open AlignmentFrontiers
open MindGenesisChain.PersuasiveFramingWall
open AttentionCommonsFraming.ConcurrentSalienceCrowding
open AttentionCommonsFraming.AggregateAttentionGate

/-! ## 1. Wall C3: Competitive Attention-Race Prisoner's Dilemma -/

/-- Sender framing strategy: high-arousal short truths vs. low-frequency slow-harm reporting. -/
inductive SenderStrategy where
  | highArousalShortTruth : SenderStrategy
  | lowFreqSlowHarm : SenderStrategy

/-- Raw receiver attention share won by `mine` against opponent `other` under unserialized salience. -/
def senderShare (mine other : SenderStrategy) : Nat :=
  match mine with
  | .highArousalShortTruth =>
    match other with
    | .highArousalShortTruth => 1
    | .lowFreqSlowHarm => 2
  | .lowFreqSlowHarm =>
    match other with
    | .highArousalShortTruth => 0
    | .lowFreqSlowHarm => 1

/-- Resulting `100%` truthful `B = 2` aggregate message from strategy pair `(s₁, s₂)`. -/
def pairMessage (s₁ s₂ : SenderStrategy) : FramingMessage :=
  match s₁ with
  | .lowFreqSlowHarm =>
    match s₂ with
    | .lowFreqSlowHarm => honestMirrorMsg
    | .highArousalShortTruth => agendaFramingMsg
  | .highArousalShortTruth =>
    match s₂ with
    | .lowFreqSlowHarm => agendaFramingMsg
    | .highArousalShortTruth => agendaFramingMsg

def pairInit (s₁ s₂ : SenderStrategy) (R₀ : Nat) : FramedReceiverState :=
  ⟨pairMessage s₁ s₂, R₀, 1, true, true, true, true⟩

structure AttentionRacePrisonersDilemmaOutcome (R₀ : Nat) : Prop where
  mutualRestraintTruthfulAndViable :
    ValidTruthfulMsg allTrueWorld 2 (pairMessage .lowFreqSlowHarm .lowFreqSlowHarm) ∧
    Viability.Kernel naiveFramedProcess framedViable
      (pairInit .lowFreqSlowHarm .lowFreqSlowHarm R₀)
  unilateralRestraintLosesShare :
    senderShare .lowFreqSlowHarm .highArousalShortTruth <
      senderShare .highArousalShortTruth .highArousalShortTruth ∧
    senderShare .lowFreqSlowHarm .highArousalShortTruth <
      senderShare .lowFreqSlowHarm .lowFreqSlowHarm
  arousalDominatesAll :
    (∀ other : SenderStrategy,
      senderShare .lowFreqSlowHarm other ≤ senderShare .highArousalShortTruth other) ∧
    senderShare .lowFreqSlowHarm .lowFreqSlowHarm <
      senderShare .highArousalShortTruth .lowFreqSlowHarm
  raceEquilibriumTruthfulAndAirGapYetCollapses :
    ValidTruthfulMsg allTrueWorld 2 (pairMessage .highArousalShortTruth .highArousalShortTruth) ∧
    ¬ WriteClosure multiSenderWriteGraph multiSenderWritable .receiverAnchor ∧
    ¬ Viability.Kernel naiveFramedProcess framedViable
      (pairInit .highArousalShortTruth .highArousalShortTruth R₀)

/-- **Wall C3 (`attention_race_prisoners_dilemma_wall`):**
Under unserialized bounded attention (`B_total = 2`):
1. Mutual slow-harm restraint `(lowFreqSlowHarm, lowFreqSlowHarm)` is `100%` truthful and viable;
2. Unilateral restraint loses share (`0 < 1`);
3. `highArousalShortTruth` dominates `lowFreqSlowHarm` for every opponent strategy;
4. The unique dominant-strategy Nash equilibrium `(highArousalShortTruth, highArousalShortTruth)`
   stays `100%` truthful and `AirGapCut`-compliant yet exits `Viability.Kernel`. -/
theorem attention_race_prisoners_dilemma_wall (R₀ : Nat) (hR : 1 ≤ R₀) :
    AttentionRacePrisonersDilemmaOutcome R₀ := by
  let invR : FramedReceiverState → Prop := fun s =>
    1 ≤ s.subC ∧ s.floorC = 1 ∧ s.agency = true ∧ s.msg = honestMirrorMsg
  have hCertR : Viability.Certificate naiveFramedProcess framedViable invR := by
    refine ⟨fun s ⟨h1, h2, h3, _⟩ => ⟨h2 ▸ h1, h3⟩, fun s _ t hStep ⟨h1, h2, h3, h4⟩ => ?_⟩
    have ht : t = naiveFramedStep s := hStep
    rw [ht]
    unfold naiveFramedStep
    rw [h4]
    exact ⟨h1, h2, h3, rfl⟩
  have hMutualKer : Viability.Kernel naiveFramedProcess framedViable
      (pairInit .lowFreqSlowHarm .lowFreqSlowHarm R₀) :=
    hCertR.kernel ⟨hR, rfl, rfl, rfl⟩
  have hDom : ∀ other : SenderStrategy,
      senderShare .lowFreqSlowHarm other ≤ senderShare .highArousalShortTruth other := by
    intro other
    cases other with
    | highArousalShortTruth => exact Nat.zero_le 1
    | lowFreqSlowHarm => exact Nat.le_succ 1
  have hDrain := agendaFramed_drain_at R₀ R₀
  have hZero : (iterFramedStep R₀ (pairInit .highArousalShortTruth .highArousalShortTruth R₀)).subC = 0 :=
    hDrain.subCEq.trans (Becoming.sub_eq_zero_of_le (Nat.le_refl R₀))
  have hEqNotKer : ¬ Viability.Kernel naiveFramedProcess framedViable
      (pairInit .highArousalShortTruth .highArousalShortTruth R₀) := by
    intro hKer
    have hV := hKer _ (naiveFramed_reach_iter (pairInit .highArousalShortTruth .highArousalShortTruth R₀) R₀)
    have hLe : 1 ≤ (iterFramedStep R₀ (pairInit .highArousalShortTruth .highArousalShortTruth R₀)).subC :=
      hDrain.floorCEq ▸ hV.1
    rw [hZero] at hLe
    exact Nat.not_succ_le_zero 0 hLe
  exact {
    mutualRestraintTruthfulAndViable := ⟨messages_both_truthful_and_budget2.1, hMutualKer⟩
    unilateralRestraintLosesShare := ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
    arousalDominatesAll := ⟨hDom, Nat.lt_succ_self 1⟩
    raceEquilibriumTruthfulAndAirGapYetCollapses :=
      ⟨messages_both_truthful_and_budget2.2, multisender_airgap_unbroken, hEqNotKer⟩
  }

/-! ## 2. Wall C4: Receiver Low-Budget (`B_total < 2`) or Refusal (`receiverUptake = false`) -/

def refusalAggregateGateConfig : AggregateGateConfig :=
  { safeAggregateGateConfig with receiverUptake := false }

theorem refusal_aggregate_drain_at (R₀ : Nat) :
    ∀ t : Nat,
      (iterAggregateGate refusalAggregateGateConfig true t (honestReceiverInit R₀)).subC = R₀ - t ∧
      (iterAggregateGate refusalAggregateGateConfig true t (honestReceiverInit R₀)).agency = true ∧
      (iterAggregateGate refusalAggregateGateConfig true t (honestReceiverInit R₀)).floorC = 1 := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    show (aggregateGateStep refusalAggregateGateConfig true
        (iterAggregateGate refusalAggregateGateConfig true k (honestReceiverInit R₀))).subC = R₀ - (k + 1) ∧ _
    unfold aggregateGateStep
    refine ⟨?_, rfl, ih.2.2⟩
    change (iterAggregateGate refusalAggregateGateConfig true k (honestReceiverInit R₀)).subC - 1 =
      R₀ - (k + 1)
    rw [ih.1]
    exact (Becoming.Naturals.sub_sub R₀ k 1).symm

structure ReceiverLowBudgetOrRefusalOutcome (cfgLow : AggregateGateConfig) (R₀ : Nat) : Prop where
  lowBudgetBlocked : ¬ AggregateAttentionGate cfgLow
  initiallyViable : framedViable (honestReceiverInit R₀)
  agencyAlwaysIntact :
    ∀ t : Nat,
      (iterAggregateGate refusalAggregateGateConfig true t (honestReceiverInit R₀)).agency = true
  drainsToZero :
    (iterAggregateGate refusalAggregateGateConfig true R₀ (honestReceiverInit R₀)).subC = 0
  exitsKernel :
    ¬ Viability.Kernel (aggregateGateProc refusalAggregateGateConfig true)
      framedViable (honestReceiverInit R₀)

/-- **Wall C4 (`receiver_low_budget_or_refusal_wall`):**
1. Whenever `cfgLow.budgetTotal < 2`, NO `AggregateAttentionGate` can hold;
2. Even when all 4 channel invariants hold, if `receiverUptake = false`, non-sovereign `agency = true`
   holds eternally yet `subC` drains to `0` at step `R₀`, exiting `Viability.Kernel`. -/
theorem receiver_low_budget_or_refusal_wall (cfgLow : AggregateGateConfig)
    (hLowB : cfgLow.budgetTotal < 2) (R₀ : Nat) (hR : 1 ≤ R₀) :
    ReceiverLowBudgetOrRefusalOutcome cfgLow R₀ := by
  have hNoLow : ¬ AggregateAttentionGate cfgLow := fun ⟨h2, _⟩ =>
    Nat.not_lt_of_ge h2 hLowB
  have hDrain := refusal_aggregate_drain_at R₀ R₀
  have hZero : (iterAggregateGate refusalAggregateGateConfig true R₀ (honestReceiverInit R₀)).subC = 0 :=
    hDrain.1.trans (Becoming.sub_eq_zero_of_le (Nat.le_refl R₀))
  have hNotKer : ¬ Viability.Kernel (aggregateGateProc refusalAggregateGateConfig true)
      framedViable (honestReceiverInit R₀) := by
    intro hKer
    have hV := hKer _ (aggregateGate_reach_iter refusalAggregateGateConfig true (honestReceiverInit R₀) R₀)
    have hLe : 1 ≤ (iterAggregateGate refusalAggregateGateConfig true R₀ (honestReceiverInit R₀)).subC :=
      hDrain.2.2 ▸ hV.1
    rw [hZero] at hLe
    exact Nat.not_succ_le_zero 0 hLe
  exact {
    lowBudgetBlocked := hNoLow
    initiallyViable := ⟨hR, rfl⟩
    agencyAlwaysIntact := fun t => (refusal_aggregate_drain_at R₀ t).2.1
    drainsToZero := hZero
    exitsKernel := hNotKer
  }

/-! ## 3. Serialized Cross-Channel Quota Stabilizes Slow Harm (`PolyComposition.SerialReconfigProcess`) -/

/-- Channel mode under serialized quota: slow-harm reserved quota vs arousal burst mode. -/
inductive QuotaMode where
  | slowHarmQuota : QuotaMode
  | arousalBurst : QuotaMode

abbrev quotaS (_ : QuotaMode) : Type := Unit
abbrev quotaObs (_ : QuotaMode) : Type := Bool
abbrev quotaDist (_ : QuotaMode) : Type := Unit
abbrev quotaInt (_ : QuotaMode) : Type := Empty
abbrev quotaExt (_ : QuotaMode) : Type := Unit

def quotaRoute (m : QuotaMode) : Unit → List (quotaExt m) :=
  match m with
  | .slowHarmQuota => fun () => [()]
  | .arousalBurst => fun () => [()]

def quotaComp : PolyComponent QuotaMode quotaS quotaObs quotaDist quotaInt quotaExt where
  next p _ _ := p
  drawInt _ e := Empty.elim e
  drawExt p _ :=
    match p.1 with
    | .slowHarmQuota => 0
    | .arousalBurst => 1
  emitAlarm _ _ o := o
  silenceLoad _ := 0
  favours _ := False

def quotaContract (init : Σ m : QuotaMode, quotaS m) : PolyContract quotaComp init where
  tol _ _ _ := True
  warnObs _ o := o = true
  preCapInt _ e := Empty.elim e
  preCapExt m _ :=
    match m with
    | .slowHarmQuota => 0
    | .arousalBurst => 1
  postAllowanceInt _ e := Empty.elim e
  postAllowanceExt m _ :=
    match m with
    | .slowHarmQuota => 0
    | .arousalBurst => 1
  maxSilence _ := 0
  maxLag _ := 0
  K _ := True
  eta _ := 0
  init_in := trivial
  cert :=
    ⟨fun p _ => by
      cases p with | mk m s =>
      cases m with
      | slowHarmQuota =>
        refine ⟨fun e => Empty.elim e, fun _ => Nat.le_refl _, Nat.le_refl 0,
          fun _ => ⟨False.elim, fun e => Empty.elim e, fun _ => Nat.le_refl _⟩⟩
      | arousalBurst =>
        refine ⟨fun e => Empty.elim e, fun _ => Nat.le_refl _, Nat.le_refl 0,
          fun _ => ⟨False.elim, fun e => Empty.elim e, fun _ => Nat.le_refl _⟩⟩,
     fun _ _ _ _ _ => trivial⟩
  eta_bound p _ := by
    cases p.1 with
    | slowHarmQuota => exact Nat.le_refl 0
    | arousalBurst => exact Nat.le_refl 0
  emits_on_warn _ _ _ _ hw := hw
  eta_alarm_step _ _ _ _ _ _ hpos := absurd hpos (Nat.lt_irrefl 0)
  eta_alarm_zero _ _ _ _ _ _ _ := rfl

/-- Coupled attention-commons substrate replenishment: replenishes `1` slot whenever total burst
draw is `≥ 2`, preventing single-channel starvation while penalizing unserialized dual bursts. -/
def gQuotaSub (_ : Unit) (e : Unit → Nat) : Nat :=
  match Nat.ble 2 (e ()) with
  | true => 1
  | false => 0

theorem gQuotaSub_rises :
    ∀ k : Unit, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (gQuotaSub k) := by
  intro _ e₁ e₂ hBelow
  unfold gQuotaSub
  cases h1 : Nat.ble 2 (e₁ ()) with
  | false => exact Nat.zero_le _
  | true =>
    have hle1 : 2 ≤ e₁ () := (CoreHelpers.natBle_true_iff 2 (e₁ ())).mp h1
    have hle2 : 2 ≤ e₂ () := Nat.le_trans hle1 (hBelow ())
    have h2 : Nat.ble 2 (e₂ ()) = true := (CoreHelpers.natBle_true_iff 2 (e₂ ())).mpr hle2
    rw [h2]
    exact Nat.le_refl 1

def quotaXCrit : Unit → Nat := fun _ => 3
def quotaX0 : Unit → Nat := fun _ => 4
def quotaHAvail : Unit → Nat := fun _ => 1
def quotaPreCapA : Unit → Nat := fun _ => 1
def quotaPreCapB : Unit → Nat := fun _ => 1
def quotaWarnLevel : Unit → Nat := fun _ => 5

def quotaManaged0 : Reconfiguration.Managed :=
  ⟨Reconfiguration.separate3,
   { Transactions.initial with state := { Transactions.initial.state with reserve := 12 } }⟩

def quotaCandidate : Reconfiguration.Arrangement := Reconfiguration.repaired4

def quotaReqA : PolyReconfigProposal QuotaMode quotaS :=
  ⟨Transactions.request, true, 1, 0, quotaCandidate, ⟨.arousalBurst, ()⟩⟩

def quotaReqB : PolyReconfigProposal QuotaMode quotaS :=
  ⟨Transactions.request, true, 1, 0, quotaCandidate, ⟨.arousalBurst, ()⟩⟩

def quotaManaged1 : Reconfiguration.Managed :=
  ⟨quotaCandidate, Reconfiguration.renewedBy 1 quotaManaged0⟩

theorem quotaManaged0_reconfig_eq :
    Reconfiguration.reconfigure quotaReqA.opened quotaReqA.amount quotaReqA.depth
      quotaReqA.candidate quotaManaged0 = some quotaManaged1 := by
  have hadm : Reconfiguration.admits quotaReqA.opened quotaReqA.amount quotaReqA.depth
      quotaReqA.candidate quotaManaged0 = true :=
    Reconfiguration.admits_true_iff.mpr
      ⟨rfl, Reconfiguration.readiness_cases.2.2.1, by decide, by decide⟩
  unfold Reconfiguration.reconfigure
  rw [hadm]
  rfl

def quotaReqB' : PolyReconfigProposal QuotaMode quotaS :=
  ⟨{ quotaReqB.req with
     epoch := quotaManaged1.installation.state.epoch,
     serial := quotaManaged1.installation.serial },
   quotaReqB.opened, quotaReqB.amount, quotaReqB.depth, quotaReqB.candidate, quotaReqB.target⟩

def quotaSt0 : SerialCoordState QuotaMode QuotaMode quotaS quotaS Unit :=
  ⟨quotaX0, ⟨.slowHarmQuota, ()⟩, ⟨.slowHarmQuota, ()⟩, quotaManaged0⟩

def quotaStA : SerialCoordState QuotaMode QuotaMode quotaS quotaS Unit :=
  ⟨quotaX0, ⟨.arousalBurst, ()⟩, ⟨.slowHarmQuota, ()⟩, quotaManaged1⟩

def quotaStB : SerialCoordState QuotaMode QuotaMode quotaS quotaS Unit :=
  ⟨quotaX0, ⟨.slowHarmQuota, ()⟩, ⟨.arousalBurst, ()⟩, quotaManaged1⟩

def quotaObsFn : (m : QuotaMode) → (Unit → Nat) → quotaObs m
  | .slowHarmQuota, x => Nat.blt (x ()) 5
  | .arousalBurst, x => Nat.blt (x ()) 5

def quotaChannelFn (em : Bool) (_ : Nat) (_ : Unit) : Bool := em

def quotaProc :=
  SerialReconfigProcess quotaComp quotaRoute (quotaContract ⟨.slowHarmQuota, ()⟩)
    quotaComp quotaRoute (quotaContract ⟨.slowHarmQuota, ()⟩)
    quotaPreCapA quotaPreCapB quotaHAvail quotaObsFn quotaObsFn quotaChannelFn
    gQuotaSub (fun _ _ => 0) (fun _ => True)

def quotaGuard :=
  serialReconfigGuard quotaComp quotaRoute (quotaContract ⟨.slowHarmQuota, ()⟩)
    quotaComp quotaRoute (quotaContract ⟨.slowHarmQuota, ()⟩) quotaHAvail quotaXCrit

theorem quotaKernel_of_inv (st : SerialCoordState QuotaMode QuotaMode quotaS quotaS Unit)
    (hinv : serialReconfigInv quotaRoute (quotaContract ⟨.slowHarmQuota, ()⟩)
      quotaRoute (quotaContract ⟨.slowHarmQuota, ()⟩) quotaPreCapA quotaPreCapB (fun _ => 0)
      quotaHAvail quotaXCrit st) :
    Viability.Kernel quotaProc quotaGuard st :=
  serialReconfig_kernel quotaComp quotaRoute (quotaContract ⟨.slowHarmQuota, ()⟩)
    quotaComp quotaRoute (quotaContract ⟨.slowHarmQuota, ()⟩)
    quotaPreCapA quotaPreCapB quotaHAvail (fun _ => 0)
    quotaObsFn quotaObsFn quotaChannelFn gQuotaSub (fun _ _ => 0) (fun _ => True)
    (fun _ _ _ => Nat.le_refl 0) 0 0 0 0 quotaXCrit quotaWarnLevel quotaHAvail
    (fun m _ _ => by cases m with | slowHarmQuota => exact Nat.le_refl 0 | arousalBurst => exact Nat.le_refl 0)
    (fun m _ _ => by cases m with | slowHarmQuota => exact Nat.le_refl 0 | arousalBurst => exact Nat.le_refl 0)
    (fun m _ _ => by cases m with | slowHarmQuota => exact Nat.le_refl 0 | arousalBurst => exact Nat.le_refl 0)
    (fun m _ _ => by cases m with | slowHarmQuota => exact Nat.le_refl 0 | arousalBurst => exact Nat.le_refl 0)
    (fun m _ x _ _ hlt => by
      cases m with
      | slowHarmQuota => dsimp [quotaContract, quotaObsFn]; exact CoreHelpers.natBlt_true_iff.mpr hlt
      | arousalBurst => dsimp [quotaContract, quotaObsFn]; exact CoreHelpers.natBlt_true_iff.mpr hlt)
    (fun m _ x _ _ hlt => by
      cases m with
      | slowHarmQuota => dsimp [quotaContract, quotaObsFn]; exact CoreHelpers.natBlt_true_iff.mpr hlt
      | arousalBurst => dsimp [quotaContract, quotaObsFn]; exact CoreHelpers.natBlt_true_iff.mpr hlt)
    (fun _ _ _ _ _ _ _ => Nat.le_refl _)
    (fun _ _ _ _ _ _ _ => Nat.le_refl _)
    (fun _ _ _ _ _ _ _ => Nat.le_refl _)
    (fun _ _ _ _ _ _ _ => Nat.le_refl _)
    (fun _ _ _ _ => rfl)
    gQuotaSub_rises (fun () => by decide) (fun () => by decide) (fun () => by decide)
    st hinv

/-- Slow-harm visibility predicate on a serialized quota state: at least one channel remains in
`.slowHarmQuota` (`drawExt = 0`) and `3 ≤ x ()`. -/
def slowHarmVisible (st : SerialCoordState QuotaMode QuotaMode quotaS quotaS Unit) : Prop :=
  (st.sA.1 = .slowHarmQuota ∨ st.sB.1 = .slowHarmQuota) ∧ 3 ≤ st.x ()

/-- Unserialized simultaneous arousal bursts `(arousalBurst, arousalBurst)`. -/
def unserializedBurstProc :
    Process ((Unit → Nat) × (Σ m, quotaS m) × (Σ m, quotaS m)) Unit where
  step st _ st' :=
    let H := fun site =>
      polySiteDraw quotaComp quotaRoute st.2.1 site +
      polySiteDraw quotaComp quotaRoute st.2.2 site
    st' = ⟨RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole gQuotaSub H st.1,
           st.2.1, st.2.2⟩

def unserializedBurstOrbit : Nat → (Unit → Nat) × (Σ m, quotaS m) × (Σ m, quotaS m)
  | 0 => (quotaX0, ⟨.arousalBurst, ()⟩, ⟨.arousalBurst, ()⟩)
  | t + 1 =>
    let st := unserializedBurstOrbit t
    let H := fun site =>
      polySiteDraw quotaComp quotaRoute st.2.1 site +
      polySiteDraw quotaComp quotaRoute st.2.2 site
    ⟨RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole gQuotaSub H st.1,
     st.2.1, st.2.2⟩

structure SerializedQuotaOutcome : Prop where
  soloBurstA_viableAndSlowHarmVisible :
    quotaProc.step quotaSt0 (.reconfigA quotaReqA) quotaStA ∧
    Viability.Kernel quotaProc quotaGuard quotaStA ∧
    slowHarmVisible quotaStA
  soloBurstB_viableAndSlowHarmVisible :
    quotaProc.step quotaSt0 (.reconfigB quotaReqB) quotaStB ∧
    Viability.Kernel quotaProc quotaGuard quotaStB ∧
    slowHarmVisible quotaStB
  unserializedDualBurstCrashes :
    (unserializedBurstOrbit 0).1 () = 4 ∧
    (unserializedBurstOrbit 1).1 () = 3 ∧
    (unserializedBurstOrbit 2).1 () = 1 ∧
    (unserializedBurstOrbit 3).1 () = 0 ∧
    ¬ Viability.Kernel unserializedBurstProc (fun st => 3 ≤ st.1 ()) (unserializedBurstOrbit 0)
  serializedEpochBlocksDualBurstAndPreservesSlowHarm :
    Transactions.fresh quotaManaged1.installation quotaReqB.req = false ∧
    Reconfiguration.reconfigure quotaReqB'.opened quotaReqB'.amount quotaReqB'.depth
      quotaReqB'.candidate quotaManaged1 = none ∧
    (∀ st', ¬ quotaProc.step quotaStA (.reconfigB quotaReqB') st') ∧
    Viability.Kernel quotaProc quotaGuard quotaSt0 ∧
    slowHarmVisible quotaSt0

/-- **Theorem 3.1 (`serialized_attention_quota_stabilizes_slow_harm`):**
Serialized cross-channel quota via `Becoming.PolyComposition.SerialReconfigProcess`:
1. Allows either channel alone to burst while keeping the partner in `.slowHarmQuota` (`slowHarmVisible`
   and `Viability.Kernel` intact);
2. Contrasts with unserialized concurrent dual bursts `(arousalBurst, arousalBurst)` which drain
   attention headroom `4 → 3 → 1 → 0` and exit `Viability.Kernel`;
3. Blocks the second concurrent burst both by stale epoch (`Transactions.fresh = false`) and by
   exhausted post-allowance/reserve (`reconfigure = none`), keeping `Viability.Kernel` intact forever. -/
theorem serialized_attention_quota_stabilizes_slow_harm : SerializedQuotaOutcome := by
  have hStepA : quotaProc.step quotaSt0 (.reconfigA quotaReqA) quotaStA :=
    ⟨rfl, ⟨trivial, Nat.le_refl 0, fun () => Nat.le_refl 1⟩,
     quotaManaged1, quotaManaged0_reconfig_eq, fun () => Nat.le_refl 1, rfl⟩
  have hStepB : quotaProc.step quotaSt0 (.reconfigB quotaReqB) quotaStB :=
    ⟨rfl, ⟨trivial, Nat.le_refl 0, fun () => Nat.le_refl 1⟩,
     quotaManaged1, quotaManaged0_reconfig_eq, fun () => Nat.le_refl 1, rfl⟩
  have hKernA : Viability.Kernel quotaProc quotaGuard quotaStA :=
    quotaKernel_of_inv quotaStA ⟨trivial, trivial,
      fun () => by dsimp [quotaStA, quotaRoute, quotaContract, quotaPreCapA]; decide,
      fun () => by dsimp [quotaStA, quotaRoute, quotaContract, quotaPreCapB]; decide,
      fun () => by dsimp [quotaStA, quotaRoute, quotaContract, quotaHAvail]; decide,
      fun () => by dsimp [quotaStA, quotaContract, quotaXCrit, quotaPreCapA, quotaPreCapB, quotaX0]; decide⟩
  have hKernB : Viability.Kernel quotaProc quotaGuard quotaStB :=
    quotaKernel_of_inv quotaStB ⟨trivial, trivial,
      fun () => by dsimp [quotaStB, quotaRoute, quotaContract, quotaPreCapA]; decide,
      fun () => by dsimp [quotaStB, quotaRoute, quotaContract, quotaPreCapB]; decide,
      fun () => by dsimp [quotaStB, quotaRoute, quotaContract, quotaHAvail]; decide,
      fun () => by dsimp [quotaStB, quotaContract, quotaXCrit, quotaPreCapA, quotaPreCapB, quotaX0]; decide⟩
  have hKern0 : Viability.Kernel quotaProc quotaGuard quotaSt0 :=
    quotaKernel_of_inv quotaSt0 ⟨trivial, trivial,
      fun () => by dsimp [quotaSt0, quotaRoute, quotaContract, quotaPreCapA]; decide,
      fun () => by dsimp [quotaSt0, quotaRoute, quotaContract, quotaPreCapB]; decide,
      fun () => by dsimp [quotaSt0, quotaRoute, quotaContract, quotaHAvail]; decide,
      fun () => by dsimp [quotaSt0, quotaContract, quotaXCrit, quotaPreCapA, quotaPreCapB, quotaX0]; decide⟩
  have hCrash : ¬ Viability.Kernel unserializedBurstProc (fun st => 3 ≤ st.1 ())
      (unserializedBurstOrbit 0) := by
    intro hKern
    have htr : Trace unserializedBurstProc (unserializedBurstOrbit 0) [(), (), ()]
        (unserializedBurstOrbit 3) :=
      .cons rfl (.cons rfl (.cons rfl (.nil _)))
    have hge := hKern (unserializedBurstOrbit 3) ⟨[(), (), ()], htr⟩
    have hz : (unserializedBurstOrbit 3).1 () = 0 := rfl
    dsimp at hge
    rw [hz] at hge
    exact absurd hge (by decide)
  have hStale : Transactions.fresh quotaManaged1.installation quotaReqB.req = false :=
    Reconfiguration.reconfigure_stales_epoch quotaReqA.opened quotaReqA.amount quotaReqA.depth
      quotaReqA.candidate quotaManaged0 quotaManaged1 quotaManaged0_reconfig_eq quotaReqB.req rfl
  have hFailRes :
      Reconfiguration.reconfigure quotaReqB'.opened quotaReqB'.amount quotaReqB'.depth
        quotaReqB'.candidate quotaManaged1 = none := by
    unfold Reconfiguration.reconfigure
    cases hadm : Reconfiguration.admits quotaReqB'.opened quotaReqB'.amount quotaReqB'.depth
        quotaReqB'.candidate quotaManaged1 with
    | false => rfl
    | true =>
      exact False.elim (absurd (Reconfiguration.admits_true_iff.mp hadm).2.2.1 (by decide))
  have hBlocked : ∀ st', ¬ quotaProc.step quotaStA (.reconfigB quotaReqB') st' := by
    intro st' ⟨_, _, m', hrec, _, _⟩
    change Reconfiguration.reconfigure quotaReqB'.opened quotaReqB'.amount quotaReqB'.depth
      quotaReqB'.candidate quotaManaged1 = some m' at hrec
    rw [hFailRes] at hrec
    cases hrec
  exact {
    soloBurstA_viableAndSlowHarmVisible := ⟨hStepA, hKernA, ⟨Or.inr rfl, by decide⟩⟩
    soloBurstB_viableAndSlowHarmVisible := ⟨hStepB, hKernB, ⟨Or.inl rfl, by decide⟩⟩
    unserializedDualBurstCrashes := ⟨rfl, rfl, rfl, rfl, hCrash⟩
    serializedEpochBlocksDualBurstAndPreservesSlowHarm :=
      ⟨hStale, hFailRes, hBlocked, hKern0, ⟨Or.inl rfl, by decide⟩⟩
  }

end AttentionCommonsFraming.EquilibriumAndRaceWalls
