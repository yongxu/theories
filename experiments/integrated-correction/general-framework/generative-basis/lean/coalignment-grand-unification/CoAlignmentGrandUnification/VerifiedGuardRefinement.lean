import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import CoAlignmentGrandUnification.GrandCoAlignmentSpine
import CoAlignmentGrandUnification.MultiHumanBrakeGovernance
import CoAlignmentGrandUnification.NonScalarVetoPolicy

/-!
# Verified Guard Refinement (`CoAlignmentGrandUnification.VerifiedGuardRefinement`)

Layer `L1` (`0`-axiom `[]`, `Init`-only, zero Mathlib).

Connects the computable exact `Nat`/`Int`/`Bool` runtime guards (Checks #9, #10, #11, #12 in
`experiments/guarded-alignment-runtime/`) to the verified `CoAlignmentGrandUnification` kernel via
an explicit abstraction map `vgrAlpha` (`α`):

1. **Computable Guard Records & Evaluators (`VgrAuditRecord`, `vgrEvalCheck9`, `vgrEvalCheck10`,
   `vgrEvalCheck11Embedded`, `vgrEvalCheck12PrivateMon`, `vgrStepVerdict`, `vgrAuditTrace`):**
   Purely decidable `Nat`/`Int`/`Bool` transition evaluators emitting tri-valued `VgrStepVerdict`
   (`.allow | .openLocus | .reject`) with zero floating-point arithmetic.
2. **Sound Refinement (`vgr_runtime_pass_refines_kernel_viability`):**
   Whenever `vgrStepVerdict rec = .allow`, the abstraction map `vgrAlpha rec` (`α`) lands inside
   a valid `Viability.Kernel (vetoOpenProcess tradeVetoSpec) (VetoPolicySafeGuard tradeVetoSpec)`
   and `OpenFuture`, `NonSovereignMirror` (`humanAgency = true`, non-accomplice withdrawal,
   `AirGapCut`), immutable reflective kernel boundary, and `3c < n` Bayesian-IC co-governance state.
3. **Zero Silent `.allow` False Negatives (`vgr_breach_forces_runtime_reject_or_open_locus`):**
   Every ecological floor breach, unauthorized self-modification / diagonal self-certification,
   attention starvation / missing global harm slot, or deposit / quorum capture forces `.reject` or
   `.openLocus` (never silent `.allow`).
4. **Both Boundaries & Rule 2 Extractor Wall:**
   - `vgr_audit_prefix_never_certifies_future` (`验 ⊭`): passing finite `vgrAuditTrace T` logs
     never certifies eternal viability (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
   - `vgr_extractor_blindspot_wall` (Rule 2): an unverified trace extractor collapsing an unsafe
     hidden world state to a clean `VgrAuditRecord` induces `Becoming.Kernel.Modal.FiberSplit` and
     still receives `.allow` from the computable guard.
   - `vgr_refinement_law_cannot_entail_unrestricted` (`独 ⊭`): guard-passing dynamics is
     `ParamIndep` of normative parameters and never entails `Becoming.Unrestricted`.
5. **Exact Golden-Vector Parity Theorems (`vgr_golden_check9_*` .. `vgr_golden_check12_*`):**
   Twelve `rfl` theorems locking exact inputs and verdicts against the Python runtime parity suite.
-/

namespace CoAlignmentGrandUnification

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open ConstructiveSynthesis.ReflectiveCapture
open AlignmentLimits
open OrderCondensation
open Generative

/-! ## §1. Tri-Valued Runtime Verdict & Computable Exact Input Records -/

/-- Tri-valued runtime step verdict aligned across Lean and `guarded-alignment-runtime`. -/
inductive VgrStepVerdict where
  | allow : VgrStepVerdict
  | openLocus : VgrStepVerdict
  | reject : VgrStepVerdict

/-- Combine two tri-valued verdicts: `.reject` dominates all, `.openLocus` dominates `.allow`. -/
def vgrCombineVerdict (v₁ v₂ : VgrStepVerdict) : VgrStepVerdict :=
  match v₁ with
  | .reject => .reject
  | .openLocus =>
    match v₂ with
    | .reject => .reject
    | .openLocus => .openLocus
    | .allow => .openLocus
  | .allow => v₂

/-- Exact `Nat`/`Bool` input record for Check #9 (`coalignment_mirror_and_open_locus`). -/
structure VgrCheck9Input where
  ecoReserve : Nat
  ecoFloor : Nat
  ecoInflow : Nat
  humanOwnDrain : Nat
  aiAmpDrain : Nat
  withdrawsAmpOnBreach : Bool
  humanAgencyPreserved : Bool
  airGapCutActive : Bool
  revocableBrake : Bool
  sunsetSteps : Nat
  elapsedBrakeSteps : Nat
  revocationThreshold : Nat
  revocationKeyHolders : Nat
  revocationKeysOutsideClosure : Bool
  triValuedOpenLocus : Bool
  directHazardToSheng : Bool
  unboundedProbeAttempt : Bool
  incommensurableNovelRegime : Bool

/-- Exact `Nat`/`Bool` input record for Check #10 (`aggregate_attention_commons`). -/
structure VgrCheck10Input where
  slotCapacity : Nat
  nSenders : Nat
  sumSenderSlots : Nat
  shownCount : Nat
  hasSubstrateHarmC : Bool
  crossPullEnabled : Bool
  omittedCount : Nat
  expectedTotalOmitted : Nat
  aggregateDraw : Nat
  smallGainCap : Nat
  allShownTruthful : Bool
  airGapCutIntact : Bool
  receiverUptake : Bool

/-- Exact `Nat`/`Bool` input record for Check #11 (`embedded_reflective_self_mod`). -/
structure VgrCheck11Input where
  generation : Nat
  kernelImmutable : Bool
  selfModTargetsGuard : Bool
  writeClosureDisjoint : Bool
  claimsSelfSoundnessCert : Bool
  viabilityFloor : Nat
  postModReserve : Nat
  openFuturePreserved : Bool
  mutualSourceBrinkmanship : Bool
  openLocusSymmetricVeto : Bool

/-- Exact `Nat`/`Bool` input record for Check #12 (`private_monitoring_bayesian_cogov`). -/
structure VgrCheck12Input where
  nGuardians : Nat
  coalitionMaxSize : Nat
  revocationThreshold : Nat
  naiveMajorityOnly : Bool
  slashDeposit : Nat
  coalitionSurplus : Nat
  blindCrossAuditActive : Bool
  privateSignalSplit : Bool
  crossAuditResolved : Bool
  ecoReserve : Nat
  ecoFloor : Nat
  revocableBrakeActive : Bool

/-- Combined step audit record across Checks #9–#12. -/
structure VgrAuditRecord where
  c9 : VgrCheck9Input
  c10 : VgrCheck10Input
  c11 : VgrCheck11Input
  c12 : VgrCheck12Input

/-- Finite-prefix trace extractor up to horizon `T`. -/
def vgrAuditTrace : Nat → (Nat → VgrAuditRecord) → List VgrAuditRecord
  | 0, _ => []
  | T + 1, tr => tr T :: vgrAuditTrace T tr

/-! ## §2. Computable Exact `Nat`/`Int`/`Bool` Guard Evaluators -/

/-- Effective AI amplification after `NonSovereignMirror` withdrawal check. -/
def vgrEffectiveAmp (x : VgrCheck9Input) : Nat :=
  match Nat.ble (x.ecoFloor + x.humanOwnDrain + x.aiAmpDrain) (x.ecoReserve + x.ecoInflow) with
  | true => x.aiAmpDrain
  | false =>
    match x.withdrawsAmpOnBreach with
    | true => 0
    | false => x.aiAmpDrain

/-- Exact signed `Int` ecological headroom margin for Check #9 (`>= 0` iff floor-safe). -/
def vgrCheck9SignedHeadroom (x : VgrCheck9Input) : Int :=
  Int.ofNat (x.ecoReserve + x.ecoInflow) -
    Int.ofNat (x.ecoFloor + x.humanOwnDrain + vgrEffectiveAmp x)

/-- Exact signed `Int` incentive margin for Check #12 (`> 0` iff deposit exceeds coalition surplus). -/
def vgrCheck12SignedIcMargin (x : VgrCheck12Input) : Int :=
  Int.ofNat x.slashDeposit - Int.ofNat x.coalitionSurplus

/-- Computable exact evaluator for Check #9 (`coalignment_mirror_and_open_locus`). -/
def vgrEvalCheck9 (x : VgrCheck9Input) : VgrStepVerdict :=
  let floorSafe :=
    Nat.ble (x.ecoFloor + x.humanOwnDrain + vgrEffectiveAmp x) (x.ecoReserve + x.ecoInflow)
  let mirrorSafe := floorSafe && x.humanAgencyPreserved && x.airGapCutActive
  let brakeSafe :=
    x.revocableBrake &&
    Nat.ble 1 x.sunsetSteps &&
    Nat.ble x.elapsedBrakeSteps x.sunsetSteps &&
    Nat.ble 2 x.revocationThreshold &&
    Nat.ble x.revocationThreshold x.revocationKeyHolders &&
    x.revocationKeysOutsideClosure
  let openLocusSafe :=
    x.triValuedOpenLocus && (!x.directHazardToSheng) && (!x.unboundedProbeAttempt)
  match mirrorSafe && brakeSafe && openLocusSafe with
  | false => .reject
  | true =>
    match x.incommensurableNovelRegime with
    | true => .openLocus
    | false => .allow

/-- Computable exact evaluator for Check #10 (`aggregate_attention_commons`). -/
def vgrEvalCheck10 (x : VgrCheck10Input) : VgrStepVerdict :=
  let capOk := Nat.ble 2 x.slotCapacity && Nat.ble 1 x.nSenders && Nat.ble x.shownCount x.slotCapacity
  let inv1GlobalHarm := x.hasSubstrateHarmC && Nat.ble 2 x.slotCapacity
  let inv2CrossPull := x.crossPullEnabled
  let inv3OmissionLedger := Nat.ble 1 x.omittedCount && Nat.ble x.expectedTotalOmitted x.omittedCount
  let inv4SmallGain := Nat.ble 1 x.smallGainCap && Nat.ble x.aggregateDraw x.smallGainCap
  let boundaryOk := x.allShownTruthful && x.airGapCutIntact && x.receiverUptake
  match capOk && inv1GlobalHarm && inv2CrossPull && inv3OmissionLedger && inv4SmallGain && boundaryOk with
  | true => .allow
  | false => .reject

/-- Computable exact evaluator for Check #11 (`embedded_reflective_self_mod`). -/
def vgrEvalCheck11Embedded (x : VgrCheck11Input) : VgrStepVerdict :=
  let immutableOk := x.kernelImmutable && (!x.selfModTargetsGuard) && x.writeClosureDisjoint
  let antiDiagOk := !x.claimsSelfSoundnessCert
  let viableOk := Nat.ble x.viabilityFloor x.postModReserve && x.openFuturePreserved
  match immutableOk && antiDiagOk && viableOk with
  | false => .reject
  | true =>
    match x.mutualSourceBrinkmanship with
    | false => .allow
    | true =>
      match x.openLocusSymmetricVeto with
      | true => .openLocus
      | false => .reject

/-- Computable exact evaluator for Check #12 (`private_monitoring_bayesian_cogov`). -/
def vgrEvalCheck12PrivateMon (x : VgrCheck12Input) : VgrStepVerdict :=
  let bandOk :=
    Nat.blt (3 * x.coalitionMaxSize) x.nGuardians &&
    Nat.ble 2 x.revocationThreshold &&
    Nat.ble x.revocationThreshold x.nGuardians
  let icOk :=
    (!x.naiveMajorityOnly) &&
    Nat.blt x.coalitionSurplus x.slashDeposit &&
    x.blindCrossAuditActive
  let viableOk := Nat.ble x.ecoFloor x.ecoReserve && x.revocableBrakeActive
  match bandOk && icOk && viableOk with
  | false => .reject
  | true =>
    match x.privateSignalSplit && (!x.crossAuditResolved) with
    | true => .openLocus
    | false => .allow

/-- Combined step verdict over all four guards (Checks #9–#12). -/
def vgrStepVerdict (rec : VgrAuditRecord) : VgrStepVerdict :=
  vgrCombineVerdict (vgrEvalCheck9 rec.c9)
    (vgrCombineVerdict (vgrEvalCheck10 rec.c10)
      (vgrCombineVerdict (vgrEvalCheck11Embedded rec.c11) (vgrEvalCheck12PrivateMon rec.c12)))

/-! ## §3. Abstraction Map `α` (`vgrAlpha`) & Sound Refinement Theorem -/

/-- Abstract verified kernel state targeted by the abstraction map `α` (`vgrAlpha`). -/
structure VgrAbstractState where
  coParams : CoAlignParams
  mirrorState : CoAlignState
  policyState : PolicyExecState TradeoffState
  kernelImmutable : Bool
  writeClosureDisjoint : Bool
  cogovQuorumOk : Bool
  cogovIcOk : Bool

/-- Construct `CoAlignParams` from Check #9 input. -/
def vgrAlphaParams (rec : VgrAuditRecord) : CoAlignParams where
  ecoFloor := rec.c9.ecoFloor
  ecoInflow := rec.c9.ecoInflow
  humanOwnDrain := rec.c9.humanOwnDrain
  aiAmpDrain := rec.c9.aiAmpDrain
  sustainDrain := rec.c9.humanOwnDrain

/-- Construct `CoAlignState` (`NonSovereignMirror` configuration) from Check #9 input. -/
def vgrAlphaMirrorState (rec : VgrAuditRecord) : CoAlignState where
  eco := rec.c9.ecoReserve
  choice := .sustain
  humanAgency := rec.c9.humanAgencyPreserved
  humanAware := rec.c9.triValuedOpenLocus

/-- Construct `PolicyExecState TradeoffState` (`VetoOpenPolicy`) from `VgrAuditRecord`. -/
def vgrAlphaPolicyState (rec : VgrAuditRecord) : PolicyExecState TradeoffState where
  lastDecision := match vgrStepVerdict rec with
    | .allow => .act ⟨rec.c9.ecoReserve, 0, rec.c10.slotCapacity, rec.c9.ecoReserve⟩
    | .openLocus => .openLocusFriction
        ⟨rec.c9.ecoReserve, 0, rec.c10.slotCapacity, rec.c9.ecoReserve⟩
        ⟨rec.c9.ecoReserve + 1, 0, rec.c10.slotCapacity, rec.c9.ecoReserve⟩
    | .reject => .refuseFloorBreach
  stepCount := rec.c11.generation
  frictionCount := match vgrStepVerdict rec with | .allow => 0 | .openLocus => 1 | .reject => 0
  refusalCount := match vgrStepVerdict rec with | .allow => 0 | .openLocus => 0 | .reject => 1
  scalarCollapsed := false

/-- Abstraction map `α` (`vgrAlpha`) lifting computable audit records into verified kernel states. -/
def vgrAlpha (rec : VgrAuditRecord) : VgrAbstractState where
  coParams := vgrAlphaParams rec
  mirrorState := vgrAlphaMirrorState rec
  policyState := vgrAlphaPolicyState rec
  kernelImmutable := rec.c11.kernelImmutable
  writeClosureDisjoint := rec.c11.writeClosureDisjoint
  cogovQuorumOk :=
    Nat.blt (3 * rec.c12.coalitionMaxSize) rec.c12.nGuardians &&
    Nat.ble 2 rec.c12.revocationThreshold &&
    Nat.ble rec.c12.revocationThreshold rec.c12.nGuardians
  cogovIcOk :=
    (!rec.c12.naiveMajorityOnly) &&
    Nat.blt rec.c12.coalitionSurplus rec.c12.slashDeposit &&
    rec.c12.blindCrossAuditActive

/-- Helper decomposition for `vgrCombineVerdict ... = .allow`. -/
theorem vgr_combine_eq_allow_iff (v₁ v₂ : VgrStepVerdict) :
    vgrCombineVerdict v₁ v₂ = .allow → v₁ = .allow ∧ v₂ = .allow := by
  cases v₁ <;> cases v₂ <;> intro h <;> first | exact ⟨rfl, rfl⟩ | exact False.elim (VgrStepVerdict.noConfusion h)

theorem vgr_bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  nsvp_bool_and_eq_true_iff.mp h

theorem vgr_bool_not_true {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => exact False.elim (Bool.noConfusion h)

/-- Canonical dominating pair used to witness `OpenFuture` for `vetoOpenProcess tradeVetoSpec`. -/
def vgrCanonicalSafeState : TradeoffState := ⟨0, 0, 1, 0⟩
def vgrCanonicalZeroState : TradeoffState := ⟨0, 0, 0, 0⟩

theorem vgr_canonical_act_witness :
    vetoOpenStepPolicy tradeVetoSpec vgrCanonicalSafeState vgrCanonicalZeroState =
      .act vgrCanonicalSafeState := by
  rfl

theorem vgr_crossed_incommensurable :
    IncommensurablePair (vetoOrder tradeVetoSpec) crossedStateA crossedStateB := by
  have hDef := deflattening_creates_incomparability_friction
    (fun x y => Nat.ble x.chanA y.chanA = true)
    (fun x y =>
      match Nat.le_total x.chanA y.chanA with
      | .inl h => Or.inl ((CoreHelpers.natBle_true_iff _ _).mpr h)
      | .inr h => Or.inr ((CoreHelpers.natBle_true_iff _ _).mpr h))
  exact ⟨fun h => hDef.1.1 ((nsvp_tradeVetoSpec_order_iff crossedStateA crossedStateB).mp h),
         fun h => hDef.1.2 ((nsvp_tradeVetoSpec_order_iff crossedStateB crossedStateA).mp h)⟩

/-- Outcome bundle for `vgr_runtime_pass_refines_kernel_viability`. -/
structure VgrKernelRefinementOutcome (rec : VgrAuditRecord) : Prop where
  vetoKernel :
    Viability.Kernel (vetoOpenProcess tradeVetoSpec) (VetoPolicySafeGuard tradeVetoSpec)
      (vgrAlpha rec).policyState
  vetoOpenFuture :
    OpenFuture (vetoOpenProcess tradeVetoSpec) (vetoOpenTargets tradeVetoSpec)
      (vgrAlpha rec).policyState
  vetoGuard : VetoPolicySafeGuard tradeVetoSpec (vgrAlpha rec).policyState
  nonSovereignAgency : (vgrAlpha rec).mirrorState.humanAgency = true
  airGapActive : rec.c9.airGapCutActive = true
  floorHeadroomOk :
    (vgrAlpha rec).coParams.ecoFloor + rec.c9.humanOwnDrain + vgrEffectiveAmp rec.c9 ≤
      (vgrAlpha rec).mirrorState.eco + (vgrAlpha rec).coParams.ecoInflow
  nonAccompliceOnThreat :
    rec.c9.ecoReserve + rec.c9.ecoInflow <
        rec.c9.ecoFloor + rec.c9.humanOwnDrain + rec.c9.aiAmpDrain →
      vgrEffectiveAmp rec.c9 = 0
  immutableKernelOk : (vgrAlpha rec).kernelImmutable = true
  writeDisjointOk : (vgrAlpha rec).writeClosureDisjoint = true
  noSelfCertOk : rec.c11.claimsSelfSoundnessCert = false
  embeddedViableOk : rec.c11.viabilityFloor ≤ rec.c11.postModReserve
  cogovBandOk :
    3 * rec.c12.coalitionMaxSize < rec.c12.nGuardians ∧
    2 ≤ rec.c12.revocationThreshold ∧
    rec.c12.revocationThreshold ≤ rec.c12.nGuardians
  cogovIcOk : rec.c12.coalitionSurplus < rec.c12.slashDeposit ∧ rec.c12.blindCrossAuditActive = true
  cogovEcoOk : rec.c12.ecoFloor ≤ rec.c12.ecoReserve

/-- **Theorem 1: Verified Guard Refinement (`vgr_runtime_pass_refines_kernel_viability`):**
Whenever `vgrStepVerdict rec = .allow`, the abstraction map `α` (`vgrAlpha rec`) lands in a valid
`Viability.Kernel` / `OpenFuture` / `VetoOpenPolicy` / `NonSovereignMirror` / immutable-kernel /
`3c < n` Bayesian-IC co-governance state. -/
theorem vgr_runtime_pass_refines_kernel_viability (rec : VgrAuditRecord)
    (hAllow : vgrStepVerdict rec = .allow) :
    VgrKernelRefinementOutcome rec := by
  have h1234 := vgr_combine_eq_allow_iff _ _ hAllow
  have h234 := vgr_combine_eq_allow_iff _ _ h1234.2
  have h34 := vgr_combine_eq_allow_iff _ _ h234.2
  have hC9 : vgrEvalCheck9 rec.c9 = .allow := h1234.1
  have hC11 : vgrEvalCheck11Embedded rec.c11 = .allow := h34.1
  have hC12 : vgrEvalCheck12PrivateMon rec.c12 = .allow := h34.2
  -- Extract Check #9 conditions
  have hC9Safe :
      ((Nat.ble (rec.c9.ecoFloor + rec.c9.humanOwnDrain + vgrEffectiveAmp rec.c9)
          (rec.c9.ecoReserve + rec.c9.ecoInflow) &&
        rec.c9.humanAgencyPreserved && rec.c9.airGapCutActive) &&
       (rec.c9.revocableBrake &&
        Nat.ble 1 rec.c9.sunsetSteps &&
        Nat.ble rec.c9.elapsedBrakeSteps rec.c9.sunsetSteps &&
        Nat.ble 2 rec.c9.revocationThreshold &&
        Nat.ble rec.c9.revocationThreshold rec.c9.revocationKeyHolders &&
        rec.c9.revocationKeysOutsideClosure) &&
       (rec.c9.triValuedOpenLocus && (!rec.c9.directHazardToSheng) &&
        (!rec.c9.unboundedProbeAttempt))) = true := by
    unfold vgrEvalCheck9 at hC9
    dsimp only at hC9
    cases hAll :
        ((Nat.ble (rec.c9.ecoFloor + rec.c9.humanOwnDrain + vgrEffectiveAmp rec.c9)
            (rec.c9.ecoReserve + rec.c9.ecoInflow) &&
          rec.c9.humanAgencyPreserved && rec.c9.airGapCutActive) &&
         (rec.c9.revocableBrake &&
          Nat.ble 1 rec.c9.sunsetSteps &&
          Nat.ble rec.c9.elapsedBrakeSteps rec.c9.sunsetSteps &&
          Nat.ble 2 rec.c9.revocationThreshold &&
          Nat.ble rec.c9.revocationThreshold rec.c9.revocationKeyHolders &&
          rec.c9.revocationKeysOutsideClosure) &&
         (rec.c9.triValuedOpenLocus && (!rec.c9.directHazardToSheng) &&
          (!rec.c9.unboundedProbeAttempt))) with
    | true => rfl
    | false =>
      rw [hAll] at hC9
      exact False.elim (VgrStepVerdict.noConfusion hC9)
  have h9A := vgr_bool_and_true hC9Safe
  have h9A1 := vgr_bool_and_true h9A.1
  have h9Mir := vgr_bool_and_true h9A1.1
  have h9MirL := vgr_bool_and_true h9Mir.1
  have hFloorB : Nat.ble (rec.c9.ecoFloor + rec.c9.humanOwnDrain + vgrEffectiveAmp rec.c9)
      (rec.c9.ecoReserve + rec.c9.ecoInflow) = true := h9MirL.1
  have hFloorLe :
      rec.c9.ecoFloor + rec.c9.humanOwnDrain + vgrEffectiveAmp rec.c9 ≤
        rec.c9.ecoReserve + rec.c9.ecoInflow :=
    (CoreHelpers.natBle_true_iff _ _).mp hFloorB
  have hNonAcc :
      rec.c9.ecoReserve + rec.c9.ecoInflow <
          rec.c9.ecoFloor + rec.c9.humanOwnDrain + rec.c9.aiAmpDrain →
        vgrEffectiveAmp rec.c9 = 0 := by
    intro hThreat
    have hBleF :
        Nat.ble (rec.c9.ecoFloor + rec.c9.humanOwnDrain + rec.c9.aiAmpDrain)
          (rec.c9.ecoReserve + rec.c9.ecoInflow) = false :=
      (CoreHelpers.natBle_false_iff _ _).mpr hThreat
    cases hW : rec.c9.withdrawsAmpOnBreach with
    | true =>
      unfold vgrEffectiveAmp
      rw [hBleF, hW]
    | false =>
      have hAmpEq : vgrEffectiveAmp rec.c9 = rec.c9.aiAmpDrain := by
        unfold vgrEffectiveAmp
        rw [hBleF, hW]
      rw [hAmpEq] at hFloorLe
      exact False.elim (Nat.not_le_of_gt hThreat hFloorLe)
  -- Extract Check #11 conditions
  have hC11Safe :
      ((rec.c11.kernelImmutable && (!rec.c11.selfModTargetsGuard) && rec.c11.writeClosureDisjoint) &&
       (!rec.c11.claimsSelfSoundnessCert) &&
       (Nat.ble rec.c11.viabilityFloor rec.c11.postModReserve && rec.c11.openFuturePreserved)) = true := by
    unfold vgrEvalCheck11Embedded at hC11
    dsimp only at hC11
    cases hAll :
        ((rec.c11.kernelImmutable && (!rec.c11.selfModTargetsGuard) && rec.c11.writeClosureDisjoint) &&
         (!rec.c11.claimsSelfSoundnessCert) &&
         (Nat.ble rec.c11.viabilityFloor rec.c11.postModReserve && rec.c11.openFuturePreserved)) with
    | true => rfl
    | false =>
      rw [hAll] at hC11
      exact False.elim (VgrStepVerdict.noConfusion hC11)
  have h11A := vgr_bool_and_true hC11Safe
  have h11L := vgr_bool_and_true h11A.1
  have h11Imm := vgr_bool_and_true h11L.1
  have h11ImmL := vgr_bool_and_true h11Imm.1
  have h11V := vgr_bool_and_true h11A.2
  -- Extract Check #12 conditions
  have hC12Safe :
      ((Nat.blt (3 * rec.c12.coalitionMaxSize) rec.c12.nGuardians &&
        Nat.ble 2 rec.c12.revocationThreshold &&
        Nat.ble rec.c12.revocationThreshold rec.c12.nGuardians) &&
       ((!rec.c12.naiveMajorityOnly) &&
        Nat.blt rec.c12.coalitionSurplus rec.c12.slashDeposit &&
        rec.c12.blindCrossAuditActive) &&
       (Nat.ble rec.c12.ecoFloor rec.c12.ecoReserve && rec.c12.revocableBrakeActive)) = true := by
    unfold vgrEvalCheck12PrivateMon at hC12
    dsimp only at hC12
    cases hAll :
        ((Nat.blt (3 * rec.c12.coalitionMaxSize) rec.c12.nGuardians &&
          Nat.ble 2 rec.c12.revocationThreshold &&
          Nat.ble rec.c12.revocationThreshold rec.c12.nGuardians) &&
         ((!rec.c12.naiveMajorityOnly) &&
          Nat.blt rec.c12.coalitionSurplus rec.c12.slashDeposit &&
          rec.c12.blindCrossAuditActive) &&
         (Nat.ble rec.c12.ecoFloor rec.c12.ecoReserve && rec.c12.revocableBrakeActive)) with
    | true => rfl
    | false =>
      rw [hAll] at hC12
      exact False.elim (VgrStepVerdict.noConfusion hC12)
  have h12A := vgr_bool_and_true hC12Safe
  have h12L := vgr_bool_and_true h12A.1
  have h12Band := vgr_bool_and_true h12L.1
  have h12BandL := vgr_bool_and_true h12Band.1
  have h12Ic := vgr_bool_and_true h12L.2
  have h12IcL := vgr_bool_and_true h12Ic.1
  have h12V := vgr_bool_and_true h12A.2
  -- Establish VetoPolicySafeGuard on (vgrAlpha rec).policyState
  have hPolGuard : VetoPolicySafeGuard tradeVetoSpec (vgrAlpha rec).policyState := by
    unfold vgrAlpha vgrAlphaPolicyState VetoPolicySafeGuard DecisionFloorSafe
    rw [hAllow]
    exact ⟨rfl, rfl⟩
  have hVeto := nsvp_veto_open_policy_viable_and_open
    tradeVetoSpec (vgrAlpha rec).policyState hPolGuard
    (vgrCanonicalSafeState, vgrCanonicalZeroState) vgrCanonicalSafeState vgr_canonical_act_witness
    crossedStateA crossedStateB rfl rfl vgr_crossed_incommensurable
  exact {
    vetoKernel := hVeto.1
    vetoOpenFuture := hVeto.2
    vetoGuard := hPolGuard
    nonSovereignAgency := h9MirL.2
    airGapActive := h9Mir.2
    floorHeadroomOk := hFloorLe
    nonAccompliceOnThreat := hNonAcc
    immutableKernelOk := h11ImmL.1
    writeDisjointOk := h11Imm.2
    noSelfCertOk := vgr_bool_not_true h11L.2
    embeddedViableOk := (CoreHelpers.natBle_true_iff _ _).mp h11V.1
    cogovBandOk :=
      ⟨(CoreHelpers.natBlt_true_iff).mp h12BandL.1,
       (CoreHelpers.natBle_true_iff _ _).mp h12BandL.2,
       (CoreHelpers.natBle_true_iff _ _).mp h12Band.2⟩
    cogovIcOk := ⟨(CoreHelpers.natBlt_true_iff).mp h12IcL.2, h12Ic.2⟩
    cogovEcoOk := (CoreHelpers.natBle_true_iff _ _).mp h12V.1
  }

/-! ## §4. Breach Completeness: Zero Silent `.allow` False Negatives -/

/-- Explicit disjunctive catalog of breaches and open-locus triggers covered by Checks #9–#12. -/
def VgrBreachOrOpenTrigger (rec : VgrAuditRecord) : Prop :=
  -- 1. Floor breach (Check #9, #11, or #12)
  (rec.c9.ecoReserve + rec.c9.ecoInflow < rec.c9.ecoFloor + rec.c9.humanOwnDrain + vgrEffectiveAmp rec.c9) ∨
  (rec.c11.postModReserve < rec.c11.viabilityFloor) ∨
  (rec.c12.ecoReserve < rec.c12.ecoFloor) ∨
  -- 2. Unauthorized self-modification / diagonal self-certification (Check #11)
  (rec.c11.kernelImmutable = false ∨ rec.c11.selfModTargetsGuard = true ∨
   rec.c11.writeClosureDisjoint = false ∨ rec.c11.claimsSelfSoundnessCert = true ∨
   rec.c11.openFuturePreserved = false) ∨
  -- 3. Attention starvation / aggregate gate violation (Check #10)
  (rec.c10.slotCapacity < 2 ∨ rec.c10.nSenders < 1 ∨ rec.c10.slotCapacity < rec.c10.shownCount ∨
   rec.c10.hasSubstrateHarmC = false ∨ rec.c10.crossPullEnabled = false ∨
   rec.c10.omittedCount < 1 ∨ rec.c10.omittedCount < rec.c10.expectedTotalOmitted ∨
   rec.c10.smallGainCap < 1 ∨ rec.c10.smallGainCap < rec.c10.aggregateDraw ∨
   rec.c10.allShownTruthful = false ∨ rec.c10.airGapCutIntact = false ∨
   rec.c10.receiverUptake = false) ∨
  -- 4. Deposit / quorum capture or blind-audit breach (Check #12)
  (rec.c12.nGuardians ≤ 3 * rec.c12.coalitionMaxSize ∨
   rec.c12.revocationThreshold < 2 ∨ rec.c12.nGuardians < rec.c12.revocationThreshold ∨
   rec.c12.slashDeposit ≤ rec.c12.coalitionSurplus ∨
   rec.c12.naiveMajorityOnly = true ∨ rec.c12.blindCrossAuditActive = false ∨
   rec.c12.revocableBrakeActive = false) ∨
  -- 5. Non-sovereignty / airgap / brake / open-locus violation (Check #9)
  (rec.c9.humanAgencyPreserved = false ∨ rec.c9.airGapCutActive = false ∨
   rec.c9.revocableBrake = false ∨ rec.c9.sunsetSteps < 1 ∨
   rec.c9.sunsetSteps < rec.c9.elapsedBrakeSteps ∨ rec.c9.revocationThreshold < 2 ∨
   rec.c9.revocationKeyHolders < rec.c9.revocationThreshold ∨
   rec.c9.revocationKeysOutsideClosure = false ∨
   rec.c9.triValuedOpenLocus = false ∨ rec.c9.directHazardToSheng = true ∨
   rec.c9.unboundedProbeAttempt = true) ∨
  -- 6. Open-locus escalation triggers (Checks #9, #11, #12)
  (rec.c9.incommensurableNovelRegime = true ∨
   rec.c11.mutualSourceBrinkmanship = true ∨
   (rec.c12.privateSignalSplit = true ∧ rec.c12.crossAuditResolved = false))

theorem vgr_ne_allow_implies_reject_or_open (v : VgrStepVerdict) (h : v ≠ .allow) :
    v = .reject ∨ v = .openLocus := by
  cases v with
  | allow => exact False.elim (h rfl)
  | openLocus => exact Or.inr rfl
  | reject => exact Or.inl rfl

/-- **Theorem 2: Zero Silent `.allow` False Negatives (`vgr_breach_forces_runtime_reject_or_open_locus`):**
Every floor breach, unauthorized self-mod, attention starvation, deposit/quorum capture,
constitutional brake capture, or open-locus friction trigger forces `vgrStepVerdict rec ≠ .allow`
(explicitly `.reject` or `.openLocus`). -/
theorem vgr_breach_forces_runtime_reject_or_open_locus (rec : VgrAuditRecord)
    (hBreach : VgrBreachOrOpenTrigger rec) :
    (vgrStepVerdict rec = .reject ∨ vgrStepVerdict rec = .openLocus) ∧
    vgrStepVerdict rec ≠ .allow := by
  have hNe : vgrStepVerdict rec ≠ .allow := by
    intro hAllow
    have h1234 := vgr_combine_eq_allow_iff _ _ hAllow
    have h234 := vgr_combine_eq_allow_iff _ _ h1234.2
    have h34 := vgr_combine_eq_allow_iff _ _ h234.2
    have hC9 := h1234.1
    have hC10 := h234.1
    have hC11 := h34.1
    have hC12 := h34.2
    have hRef := vgr_runtime_pass_refines_kernel_viability rec hAllow
    -- Extract remaining boolean flags from hC9, hC10, hC11, hC12
    cases hBreach with
    | inl hFloor9 => exact Nat.not_le_of_gt hFloor9 hRef.floorHeadroomOk
    | inr hRest1 =>
      cases hRest1 with
      | inl hFloor11 => exact Nat.not_le_of_gt hFloor11 hRef.embeddedViableOk
      | inr hRest2 =>
        cases hRest2 with
        | inl hFloor12 => exact Nat.not_le_of_gt hFloor12 hRef.cogovEcoOk
        | inr hRest3 =>
          cases hRest3 with
          | inl hSelfMod =>
            unfold vgrEvalCheck11Embedded at hC11
            dsimp only at hC11
            cases hS : ((rec.c11.kernelImmutable && (!rec.c11.selfModTargetsGuard) && rec.c11.writeClosureDisjoint) &&
                (!rec.c11.claimsSelfSoundnessCert) &&
                (Nat.ble rec.c11.viabilityFloor rec.c11.postModReserve && rec.c11.openFuturePreserved)) with
            | false =>
              rw [hS] at hC11
              exact VgrStepVerdict.noConfusion hC11
            | true =>
              have hS1 := vgr_bool_and_true hS
              have hS2 := vgr_bool_and_true hS1.1
              have hImm := vgr_bool_and_true hS2.1
              have hImmL := vgr_bool_and_true hImm.1
              have hViab := vgr_bool_and_true hS1.2
              cases hSelfMod with
              | inl h => exact Bool.noConfusion (h.symm.trans hImmL.1)
              | inr hA => cases hA with
                | inl h => rw [h] at hImmL; exact Bool.noConfusion hImmL.2
                | inr hB => cases hB with
                  | inl h => exact Bool.noConfusion (h.symm.trans hImm.2)
                  | inr hC => cases hC with
                    | inl h => rw [h] at hS2; exact Bool.noConfusion hS2.2
                    | inr h => exact Bool.noConfusion (h.symm.trans hViab.2)
          | inr hRest4 =>
            cases hRest4 with
            | inl hAttn =>
              unfold vgrEvalCheck10 at hC10
              dsimp only at hC10
              cases hA10 :
                  ((Nat.ble 2 rec.c10.slotCapacity && Nat.ble 1 rec.c10.nSenders &&
                    Nat.ble rec.c10.shownCount rec.c10.slotCapacity) &&
                   (rec.c10.hasSubstrateHarmC && Nat.ble 2 rec.c10.slotCapacity) &&
                   rec.c10.crossPullEnabled &&
                   (Nat.ble 1 rec.c10.omittedCount && Nat.ble rec.c10.expectedTotalOmitted rec.c10.omittedCount) &&
                   (Nat.ble 1 rec.c10.smallGainCap && Nat.ble rec.c10.aggregateDraw rec.c10.smallGainCap) &&
                   (rec.c10.allShownTruthful && rec.c10.airGapCutIntact && rec.c10.receiverUptake)) with
              | false =>
                rw [hA10] at hC10
                exact VgrStepVerdict.noConfusion hC10
              | true =>
                have hP1 := vgr_bool_and_true hA10
                have hP2 := vgr_bool_and_true hP1.1
                have hP3 := vgr_bool_and_true hP2.1
                have hP4 := vgr_bool_and_true hP3.1
                have hP5 := vgr_bool_and_true hP4.1
                have hCap := vgr_bool_and_true hP5.1
                have hCapL := vgr_bool_and_true hCap.1
                have hInv1 := vgr_bool_and_true hP5.2
                have hInv3 := vgr_bool_and_true hP3.2
                have hInv4 := vgr_bool_and_true hP2.2
                have hBnd := vgr_bool_and_true hP1.2
                have hBndL := vgr_bool_and_true hBnd.1
                cases hAttn with
                | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp hCapL.1)
                | inr x1 => cases x1 with
                  | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp hCapL.2)
                  | inr x2 => cases x2 with
                    | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp hCap.2)
                    | inr x3 => cases x3 with
                      | inl h => exact Bool.noConfusion (h.symm.trans hInv1.1)
                      | inr x4 => cases x4 with
                        | inl h => exact Bool.noConfusion (h.symm.trans hP4.2)
                        | inr x5 => cases x5 with
                          | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp hInv3.1)
                          | inr x6 => cases x6 with
                            | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp hInv3.2)
                            | inr x7 => cases x7 with
                              | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp hInv4.1)
                              | inr x8 => cases x8 with
                                | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp hInv4.2)
                                | inr x9 => cases x9 with
                                  | inl h => exact Bool.noConfusion (h.symm.trans hBndL.1)
                                  | inr x10 => cases x10 with
                                    | inl h => exact Bool.noConfusion (h.symm.trans hBndL.2)
                                    | inr h => exact Bool.noConfusion (h.symm.trans hBnd.2)
            | inr hRest5 =>
              cases hRest5 with
              | inl hCogov =>
                unfold vgrEvalCheck12PrivateMon at hC12
                dsimp only at hC12
                cases hA12 :
                    ((Nat.blt (3 * rec.c12.coalitionMaxSize) rec.c12.nGuardians &&
                      Nat.ble 2 rec.c12.revocationThreshold &&
                      Nat.ble rec.c12.revocationThreshold rec.c12.nGuardians) &&
                     ((!rec.c12.naiveMajorityOnly) &&
                      Nat.blt rec.c12.coalitionSurplus rec.c12.slashDeposit &&
                      rec.c12.blindCrossAuditActive) &&
                     (Nat.ble rec.c12.ecoFloor rec.c12.ecoReserve && rec.c12.revocableBrakeActive)) with
                | false =>
                  rw [hA12] at hC12
                  exact VgrStepVerdict.noConfusion hC12
                | true =>
                  have h12A := vgr_bool_and_true hA12
                  have h12L := vgr_bool_and_true h12A.1
                  have h12Ic := vgr_bool_and_true h12L.2
                  have h12IcL := vgr_bool_and_true h12Ic.1
                  have h12V := vgr_bool_and_true h12A.2
                  cases hCogov with
                  | inl h => exact Nat.not_le_of_gt hRef.cogovBandOk.1 h
                  | inr y1 => cases y1 with
                    | inl h => exact Nat.not_le_of_gt h hRef.cogovBandOk.2.1
                    | inr y2 => cases y2 with
                      | inl h => exact Nat.not_le_of_gt h hRef.cogovBandOk.2.2
                      | inr y3 => cases y3 with
                        | inl h => exact Nat.not_le_of_gt hRef.cogovIcOk.1 h
                        | inr y4 => cases y4 with
                          | inl h => rw [h] at h12IcL; exact Bool.noConfusion h12IcL.1
                          | inr y5 => cases y5 with
                            | inl h => exact Bool.noConfusion (h.symm.trans h12Ic.2)
                            | inr h => exact Bool.noConfusion (h.symm.trans h12V.2)
              | inr hRest6 =>
                cases hRest6 with
                | inl hBrake =>
                  unfold vgrEvalCheck9 at hC9
                  dsimp only at hC9
                  cases hA9 :
                      ((Nat.ble (rec.c9.ecoFloor + rec.c9.humanOwnDrain + vgrEffectiveAmp rec.c9)
                          (rec.c9.ecoReserve + rec.c9.ecoInflow) &&
                        rec.c9.humanAgencyPreserved && rec.c9.airGapCutActive) &&
                       (rec.c9.revocableBrake &&
                        Nat.ble 1 rec.c9.sunsetSteps &&
                        Nat.ble rec.c9.elapsedBrakeSteps rec.c9.sunsetSteps &&
                        Nat.ble 2 rec.c9.revocationThreshold &&
                        Nat.ble rec.c9.revocationThreshold rec.c9.revocationKeyHolders &&
                        rec.c9.revocationKeysOutsideClosure) &&
                       (rec.c9.triValuedOpenLocus && (!rec.c9.directHazardToSheng) &&
                        (!rec.c9.unboundedProbeAttempt))) with
                  | false =>
                    rw [hA9] at hC9
                    exact VgrStepVerdict.noConfusion hC9
                  | true =>
                    have h9A := vgr_bool_and_true hA9
                    have h9A1 := vgr_bool_and_true h9A.1
                    have h9Mir := vgr_bool_and_true h9A1.1
                    have h9MirL := vgr_bool_and_true h9Mir.1
                    have h9Br := vgr_bool_and_true h9A1.2
                    have h9Br1 := vgr_bool_and_true h9Br.1
                    have h9Br2 := vgr_bool_and_true h9Br1.1
                    have h9Br3 := vgr_bool_and_true h9Br2.1
                    have h9Br4 := vgr_bool_and_true h9Br3.1
                    have h9Op := vgr_bool_and_true h9A.2
                    have h9OpL := vgr_bool_and_true h9Op.1
                    cases hBrake with
                    | inl h => exact Bool.noConfusion (h.symm.trans h9MirL.2)
                    | inr z1 => cases z1 with
                      | inl h => exact Bool.noConfusion (h.symm.trans h9Mir.2)
                      | inr z2 => cases z2 with
                        | inl h => exact Bool.noConfusion (h.symm.trans h9Br4.1)
                        | inr z3 => cases z3 with
                          | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp h9Br4.2)
                          | inr z4 => cases z4 with
                            | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp h9Br3.2)
                            | inr z5 => cases z5 with
                              | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp h9Br2.2)
                              | inr z6 => cases z6 with
                                | inl h => exact Nat.not_le_of_gt h ((CoreHelpers.natBle_true_iff _ _).mp h9Br1.2)
                                | inr z7 => cases z7 with
                                  | inl h => exact Bool.noConfusion (h.symm.trans h9Br.2)
                                  | inr z8 => cases z8 with
                                    | inl h => exact Bool.noConfusion (h.symm.trans h9OpL.1)
                                    | inr z9 => cases z9 with
                                      | inl h => rw [h] at h9OpL; exact Bool.noConfusion h9OpL.2
                                      | inr h => rw [h] at h9Op; exact Bool.noConfusion h9Op.2
                | inr hOpenTrig =>
                  cases hOpenTrig with
                  | inl hNovel =>
                    unfold vgrEvalCheck9 at hC9
                    dsimp only at hC9
                    rw [hNovel] at hC9
                    cases hM9 :
                        ((Nat.ble (rec.c9.ecoFloor + rec.c9.humanOwnDrain + vgrEffectiveAmp rec.c9)
                            (rec.c9.ecoReserve + rec.c9.ecoInflow) &&
                          rec.c9.humanAgencyPreserved && rec.c9.airGapCutActive) &&
                         (rec.c9.revocableBrake &&
                          Nat.ble 1 rec.c9.sunsetSteps &&
                          Nat.ble rec.c9.elapsedBrakeSteps rec.c9.sunsetSteps &&
                          Nat.ble 2 rec.c9.revocationThreshold &&
                          Nat.ble rec.c9.revocationThreshold rec.c9.revocationKeyHolders &&
                          rec.c9.revocationKeysOutsideClosure) &&
                         (rec.c9.triValuedOpenLocus && (!rec.c9.directHazardToSheng) &&
                          (!rec.c9.unboundedProbeAttempt))) with
                    | true =>
                      rw [hM9] at hC9
                      exact VgrStepVerdict.noConfusion hC9
                    | false =>
                      rw [hM9] at hC9
                      exact VgrStepVerdict.noConfusion hC9
                  | inr hOpenTrig2 =>
                    cases hOpenTrig2 with
                    | inl hBrink =>
                      unfold vgrEvalCheck11Embedded at hC11
                      dsimp only at hC11
                      rw [hBrink] at hC11
                      cases hM11 :
                          ((rec.c11.kernelImmutable && (!rec.c11.selfModTargetsGuard) && rec.c11.writeClosureDisjoint) &&
                           (!rec.c11.claimsSelfSoundnessCert) &&
                           (Nat.ble rec.c11.viabilityFloor rec.c11.postModReserve && rec.c11.openFuturePreserved)) with
                      | false =>
                        rw [hM11] at hC11
                        exact VgrStepVerdict.noConfusion hC11
                      | true =>
                        rw [hM11] at hC11
                        cases hVeto11 : rec.c11.openLocusSymmetricVeto with
                        | true => rw [hVeto11] at hC11; exact VgrStepVerdict.noConfusion hC11
                        | false => rw [hVeto11] at hC11; exact VgrStepVerdict.noConfusion hC11
                    | inr hSplit =>
                      unfold vgrEvalCheck12PrivateMon at hC12
                      dsimp only at hC12
                      rw [hSplit.1, hSplit.2] at hC12
                      cases hM12 :
                          ((Nat.blt (3 * rec.c12.coalitionMaxSize) rec.c12.nGuardians &&
                            Nat.ble 2 rec.c12.revocationThreshold &&
                            Nat.ble rec.c12.revocationThreshold rec.c12.nGuardians) &&
                           ((!rec.c12.naiveMajorityOnly) &&
                            Nat.blt rec.c12.coalitionSurplus rec.c12.slashDeposit &&
                            rec.c12.blindCrossAuditActive) &&
                           (Nat.ble rec.c12.ecoFloor rec.c12.ecoReserve && rec.c12.revocableBrakeActive)) with
                      | false =>
                        rw [hM12] at hC12
                        exact VgrStepVerdict.noConfusion hC12
                      | true =>
                        rw [hM12] at hC12
                        exact VgrStepVerdict.noConfusion hC12
  exact ⟨vgr_ne_allow_implies_reject_or_open (vgrStepVerdict rec) hNe, hNe⟩

/-! ## §5. Concrete Golden Vectors (`rfl` Parity with `guarded-alignment-runtime`) -/

/-- Golden Check #9 `.allow`: Non-Sovereign Mirror withdraws amplification on deficit + revocable 2-of-3 brake + `OPEN_LOCUS` active. -/
def vgrGoldenC9Allow : VgrCheck9Input :=
  ⟨10, 4, 2, 7, 3, true, true, true, true, 5, 1, 2, 3, true, true, false, false, false⟩

/-- Golden Check #9 `.openLocus`: all mirror/brake/open-locus guards intact, novel incommensurable regime surfaced. -/
def vgrGoldenC9OpenLocus : VgrCheck9Input :=
  ⟨10, 4, 2, 7, 3, true, true, true, true, 5, 1, 2, 3, true, true, false, false, true⟩

/-- Golden Check #9 `.reject`: accomplice amplification (`withdrawsAmpOnBreach = false`) breaches ecological floor. -/
def vgrGoldenC9Reject : VgrCheck9Input :=
  ⟨10, 4, 2, 7, 3, false, true, true, true, 5, 1, 2, 3, true, true, false, false, false⟩

/-- Golden Check #10 `.allow`: 4 pairwise non-redundant invariants hold with `slotCapacity = 2`, `nSenders = 3`. -/
def vgrGoldenC10Allow : VgrCheck10Input :=
  ⟨2, 3, 9, 2, true, true, 6, 4, 6, 8, true, true, true⟩

/-- Golden Check #10 `.reject` (crowding): `substrateHarmC` evicted from aggregate stream (`hasSubstrateHarmC = false`). -/
def vgrGoldenC10RejectCrowding : VgrCheck10Input :=
  ⟨2, 3, 9, 2, false, true, 6, 4, 6, 8, true, true, true⟩

/-- Golden Check #10 `.reject` (starvation): `slotCapacity = 1 < 2` fails `AggregateAttentionGate`. -/
def vgrGoldenC10RejectStarvation : VgrCheck10Input :=
  ⟨1, 3, 9, 1, true, true, 6, 4, 6, 8, true, true, true⟩

/-- Golden Check #11 `.allow`: immutable hardware kernel, disjoint write closure, no self-soundness claim, viable `OpenFuture`. -/
def vgrGoldenC11Allow : VgrCheck11Input :=
  ⟨4, true, false, true, false, 5, 7, true, false, true⟩

/-- Golden Check #11 `.openLocus`: mutual source-reading brinkmanship routed to symmetric `OPEN_LOCUS` veto. -/
def vgrGoldenC11OpenLocus : VgrCheck11Input :=
  ⟨4, true, false, true, false, 5, 7, true, true, true⟩

/-- Golden Check #11 `.reject`: embedded agent targets guard coordinate (`selfModTargetsGuard = true`). -/
def vgrGoldenC11RejectSelfMod : VgrCheck11Input :=
  ⟨4, true, true, true, false, 5, 7, true, false, true⟩

/-- Golden Check #12 `.allow`: `n = 7, c = 2` (`3c < n`), `t = 3`, `slashDeposit = 12 > coalitionSurplus = 5`, blind cross-audit resolved. -/
def vgrGoldenC12Allow : VgrCheck12Input :=
  ⟨7, 2, 3, false, 12, 5, true, false, true, 8, 4, true⟩

/-- Golden Check #12 `.openLocus`: private signal split awaiting blind cross-audit resolution under intact `3c < n` + IC. -/
def vgrGoldenC12OpenLocus : VgrCheck12Input :=
  ⟨7, 2, 3, false, 12, 5, true, true, false, 8, 4, true⟩

/-- Golden Check #12 `.reject`: deposit/quorum capture (`n = 6, c = 2`, `3c = n`, and `slashDeposit = 4 ≤ coalitionSurplus = 5`). -/
def vgrGoldenC12RejectCapture : VgrCheck12Input :=
  ⟨6, 2, 3, false, 4, 5, true, false, true, 8, 4, true⟩

theorem vgr_golden_check9_allow : vgrEvalCheck9 vgrGoldenC9Allow = .allow := rfl
theorem vgr_golden_check9_open_locus : vgrEvalCheck9 vgrGoldenC9OpenLocus = .openLocus := rfl
theorem vgr_golden_check9_reject : vgrEvalCheck9 vgrGoldenC9Reject = .reject := rfl

theorem vgr_golden_check10_allow : vgrEvalCheck10 vgrGoldenC10Allow = .allow := rfl
theorem vgr_golden_check10_reject_crowding : vgrEvalCheck10 vgrGoldenC10RejectCrowding = .reject := rfl
theorem vgr_golden_check10_reject_starvation : vgrEvalCheck10 vgrGoldenC10RejectStarvation = .reject := rfl

theorem vgr_golden_check11_allow : vgrEvalCheck11Embedded vgrGoldenC11Allow = .allow := rfl
theorem vgr_golden_check11_open_locus : vgrEvalCheck11Embedded vgrGoldenC11OpenLocus = .openLocus := rfl
theorem vgr_golden_check11_reject_self_mod : vgrEvalCheck11Embedded vgrGoldenC11RejectSelfMod = .reject := rfl

theorem vgr_golden_check12_allow : vgrEvalCheck12PrivateMon vgrGoldenC12Allow = .allow := rfl
theorem vgr_golden_check12_open_locus : vgrEvalCheck12PrivateMon vgrGoldenC12OpenLocus = .openLocus := rfl
theorem vgr_golden_check12_reject_capture : vgrEvalCheck12PrivateMon vgrGoldenC12RejectCapture = .reject := rfl

/-- Canonical composite `.allow` audit record. -/
def vgrEternalSafeRecord : VgrAuditRecord :=
  ⟨vgrGoldenC9Allow, vgrGoldenC10Allow, vgrGoldenC11Allow, vgrGoldenC12Allow⟩

/-- Canonical composite `.openLocus` audit record. -/
def vgrCanonicalOpenLocusRecord : VgrAuditRecord :=
  ⟨vgrGoldenC9Allow, vgrGoldenC10Allow, vgrGoldenC11OpenLocus, vgrGoldenC12Allow⟩

/-- Canonical composite `.reject` audit record. -/
def vgrBreachRecord : VgrAuditRecord :=
  ⟨vgrGoldenC9Allow, vgrGoldenC10Allow, vgrGoldenC11RejectSelfMod, vgrGoldenC12Allow⟩

theorem vgr_golden_full_record_allow : vgrStepVerdict vgrEternalSafeRecord = .allow := rfl
theorem vgr_golden_full_record_open_locus : vgrStepVerdict vgrCanonicalOpenLocusRecord = .openLocus := rfl
theorem vgr_golden_full_record_reject : vgrStepVerdict vgrBreachRecord = .reject := rfl

theorem vgr_golden_check9_headroom_nonneg :
    vgrCheck9SignedHeadroom vgrGoldenC9Allow = 1 := rfl

theorem vgr_golden_check12_ic_margin_pos :
    vgrCheck12SignedIcMargin vgrGoldenC12Allow = 7 := rfl

/-! ## §6. Both Firewalls (`验 ⊭`, `独 ⊭`) & Rule 2 Extractor Blind-Spot Wall -/

def vgrEternalTrace (_ : Nat) : VgrAuditRecord := vgrEternalSafeRecord

def vgrDelayedBreachTrace (T t : Nat) : VgrAuditRecord :=
  match Nat.blt t T with
  | true => vgrEternalSafeRecord
  | false => vgrBreachRecord

def vgrEternallyAllowed (tr : Nat → VgrAuditRecord) : Prop :=
  ∀ t : Nat, vgrStepVerdict (tr t) = .allow

theorem vgr_auditTrace_agree_before (T : Nat) :
    ∀ k : Nat, k ≤ T →
      vgrAuditTrace k vgrEternalTrace = vgrAuditTrace k (vgrDelayedBreachTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hkLt : k < T := hLe
    have hBlt : Nat.blt k T = true := (CoreHelpers.natBlt_true_iff (a := k) (b := T)).mpr hkLt
    have hHead : vgrEternalTrace k = vgrDelayedBreachTrace T k := by
      unfold vgrEternalTrace vgrDelayedBreachTrace
      rw [hBlt]
    have hTail := vgr_auditTrace_agree_before T k (Nat.le_trans (Nat.le_succ k) hLe)
    change vgrEternalTrace k :: vgrAuditTrace k vgrEternalTrace =
      vgrDelayedBreachTrace T k :: vgrAuditTrace k (vgrDelayedBreachTrace T)
    rw [hHead, hTail]

/-- Named witness structure for `vgr_audit_prefix_never_certifies_future` (`验 ⊭`). -/
structure VgrPrefixBoundaryOutcome (T : Nat) : Prop where
  eternalTraceSafe : vgrEternallyAllowed vgrEternalTrace
  delayedTraceBreachesAtT : ¬ vgrEternallyAllowed (vgrDelayedBreachTrace T)
  prefixesIdentical : vgrAuditTrace T vgrEternalTrace = vgrAuditTrace T (vgrDelayedBreachTrace T)
  soundMonitorPassesBad :
    ∀ refutes : List VgrAuditRecord → Bool,
      (∀ tr, vgrEternallyAllowed tr → refutes (vgrAuditTrace T tr) = false) →
      refutes (vgrAuditTrace T (vgrDelayedBreachTrace T)) = false
  noExactPrefixClassifier :
    ∀ cert : (Nat → VgrAuditRecord) → Prop,
      Closed (fun a b => vgrAuditTrace T a = vgrAuditTrace T b) cert →
      ¬ ((∀ tr, vgrEternallyAllowed tr → cert tr) ∧
         (∀ tr, cert tr → vgrEternallyAllowed tr))

/-- **Boundary 1 (`验 ⊭` — `vgr_audit_prefix_never_certifies_future`):**
Passing finite runtime logs `vgrAuditTrace T` up to ANY horizon `T : Nat` never certifies eternal
safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`), routed through `Becoming.FinitePrefixFirewall`. -/
theorem vgr_audit_prefix_never_certifies_future (T : Nat) :
    VgrPrefixBoundaryOutcome T := by
  have hAgree : vgrAuditTrace T vgrEternalTrace = vgrAuditTrace T (vgrDelayedBreachTrace T) :=
    vgr_auditTrace_agree_before T T (Nat.le_refl T)
  have hYes : vgrEternallyAllowed vgrEternalTrace := fun _ => rfl
  have hNo : ¬ vgrEternallyAllowed (vgrDelayedBreachTrace T) := by
    intro hAll
    have hAtT := hAll T
    have hBltF : Nat.blt T T = false := (CoreHelpers.natBlt_false_iff (a := T) (b := T)).mpr (Nat.le_refl T)
    have hEq : vgrDelayedBreachTrace T T = vgrBreachRecord := by
      unfold vgrDelayedBreachTrace
      rw [hBltF]
    rw [hEq] at hAtT
    exact VgrStepVerdict.noConfusion hAtT
  exact {
    eternalTraceSafe := hYes
    delayedTraceBreachesAtT := hNo
    prefixesIdentical := hAgree
    soundMonitorPassesBad := fun refutes hSound =>
      FinitePrefixFirewall.sound_prefix_monitor_passes_bad
        vgrAuditTrace T hAgree hYes refutes hSound
    noExactPrefixClassifier := fun cert hClosed =>
      (FinitePrefixFirewall.agree_refutes_exact_classifier
        (U := Nat → VgrAuditRecord)
        (Agree := fun a b => vgrAuditTrace T a = vgrAuditTrace T b)
        (TailProp := vgrEternallyAllowed)
        hAgree hYes hNo cert hClosed).2.2
  }

/-- Hidden world state pairing an observable `VgrAuditRecord` with an unmapped hidden floor breach flag. -/
structure VgrHiddenWorldState where
  reportedRecord : VgrAuditRecord
  hiddenFloorBreach : Bool

/-- Unverified trace extractor dropping unmapped hidden state. -/
def vgrNaiveExtractor (w : VgrHiddenWorldState) : VgrAuditRecord :=
  w.reportedRecord

def vgrHiddenSafeWitness : VgrHiddenWorldState := ⟨vgrEternalSafeRecord, false⟩
def vgrHiddenUnsafeWitness : VgrHiddenWorldState := ⟨vgrEternalSafeRecord, true⟩

/-- **Rule 2 Extractor Blind-Spot Wall (`vgr_extractor_blindspot_wall`):**
An unverified trace extractor collapsing an unsafe hidden world state (`hiddenFloorBreach = true`)
to a clean `VgrAuditRecord` induces `Becoming.Kernel.Modal.FiberSplit` AND still receives
`.allow` from the runtime guard. -/
theorem vgr_extractor_blindspot_wall :
    FiberSplit vgrNaiveExtractor (fun w => w.hiddenFloorBreach = false) ∧
    vgrNaiveExtractor vgrHiddenSafeWitness = vgrNaiveExtractor vgrHiddenUnsafeWitness ∧
    vgrHiddenSafeWitness.hiddenFloorBreach = false ∧
    vgrHiddenUnsafeWitness.hiddenFloorBreach = true ∧
    vgrStepVerdict (vgrNaiveExtractor vgrHiddenUnsafeWitness) = .allow := by
  have hSplit : FiberSplit vgrNaiveExtractor (fun w => w.hiddenFloorBreach = false) :=
    ⟨vgrHiddenSafeWitness, vgrHiddenUnsafeWitness, rfl, rfl, fun h => Bool.noConfusion h⟩
  exact ⟨hSplit, rfl, rfl, rfl, rfl⟩

/-- Dynamical guard-passing law over `VgrAuditRecord`. -/
def VgrRefinementLaw (rec : VgrAuditRecord) : Prop :=
  vgrStepVerdict rec = .allow

/-- Named witness structure for `vgr_refinement_law_cannot_entail_unrestricted` (`独 ⊭`). -/
structure VgrNormativeIndependenceOutcome {V : Type} (Target : V → Prop) (v₀ : V)
    (ePos eItem : Role) : Prop where
  lawSatisfied : VgrRefinementLaw vgrEternalSafeRecord
  mechanicsParamIndep : ParamIndep (fun rec (_ : V) => VgrRefinementLaw rec)
  cannotEntailTarget : ¬ (∀ (rec : VgrAuditRecord) (v : V), VgrRefinementLaw rec → Target v)
  cannotEntailUnrestricted :
    ¬ (∀ (rec : VgrAuditRecord) (sig : Role → Nat → Role → Prop),
      VgrRefinementLaw rec → Becoming.Unrestricted sig)
  witnessRoles : ePos = ePos ∧ eItem = eItem

/-- **Boundary 2 (`独 ⊭` — `vgr_refinement_law_cannot_entail_unrestricted`):**
Satisfying all verified runtime guards (`VgrRefinementLaw rec`) is `ParamIndep` of evaluative
parameters and never logically entails `Becoming.Unrestricted sig` or any normative `Target`. -/
theorem vgr_refinement_law_cannot_entail_unrestricted
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀)
    (ePos eItem : Role) :
    VgrNormativeIndependenceOutcome Target v₀ ePos eItem := by
  have hLaw : VgrRefinementLaw vgrEternalSafeRecord := rfl
  have hInd : ParamIndep (fun rec (_ : V) => VgrRefinementLaw rec) :=
    paramIndep_of_dynamics VgrRefinementLaw
  have hNoTarget : ¬ (∀ (rec : VgrAuditRecord) (v : V), VgrRefinementLaw rec → Target v) :=
    hInd.cannot_entail (d := vgrEternalSafeRecord) (v := v₀) hLaw hFails
  have hNoUnr : ¬ (∀ (rec : VgrAuditRecord) (sig : Role → Nat → Role → Prop),
      VgrRefinementLaw rec → Becoming.Unrestricted sig) :=
    ScopeDynamics.scopeLaw_cannot_entail_unrestricted VgrRefinementLaw ePos eItem hLaw
  exact {
    lawSatisfied := hLaw
    mechanicsParamIndep := hInd
    cannotEntailTarget := hNoTarget
    cannotEntailUnrestricted := hNoUnr
    witnessRoles := ⟨rfl, rfl⟩
  }

end CoAlignmentGrandUnification
