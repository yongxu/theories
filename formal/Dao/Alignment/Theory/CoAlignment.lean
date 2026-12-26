import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries

set_option genInjectivity false

/-!
# Shared definitions and small models for co-alignment

**Main theorem.** `constitutionalBrakePreservation`: An airgap cut separating AI policy writes from the key anchor preserves the constitutional brake safety invariant.

Core co-alignment theory (`Init` + `Dao.Core.*` only, zero `Mathlib`, zero
`Dao.Analysis`, zero `Dao.Learning`, zero `deriving Repr`, zero `Classical.propDecidable`).

Definitions and separate small models used by `AuditGuard`, `ReflectiveAgency`, `CoGovernance`
and `Mechanistic`. No theorem here joins them:
1. Open-mirror non-sovereignty (`ActionChoice`, `CoAlignParams`, `CoAlignState`,
   `openMirrorNonSovereignty`);
2. Three example states, each breaking one condition of `CoAlignSafe`, beside a process that, from a
   safe air-gapped start, stays safe because it does not admit extraction
   (`threeUnsafeStatesAndSafeProcess`);
3. Five named Boolean checks, none implied by the other four (`SeamIndex`,
   `fiveSeamPullbackAndNonRedundancy`, `singleSeamFailureBreaksGlobalKernel`);
4. Sunset-bounded constitutional emergency brake (`ConstitutionalBrakeState`,
   `constitutionalBrakeProcess`, `constitutionalBrakePreservation`; scope boundaries
   proved in `Dao.Alignment.Theory.BrakeReview`);
5. Non-scalar open-locus veto and no-silent-upgrade refinement (`TriVerdict`, `TradeoffState`,
   `VetoSpec`, `VetoDecision`, `VetoPolicyState`, `vetoOrder`, `tradeVetoSpec`,
   `vetoOpenStepPolicy`, `vetoOpenProcess`, `VetoPolicySafeGuard`, `vetoOpenTargets`,
   `nonScalarOpenLocusVeto`);
6. Attention-commons serialization (`attentionCommonsSerialization`), plus finite-prefix and
   parameter-independence impossibility walls (`coAlignmentPrefixNeverCertifies`,
   `coAlignmentNotEntailsUnrestricted`).
-/

namespace Dao.Alignment.Theory.CoAlignment

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Dissipation.ReservePool
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries

/-- Re-exported core tri-valued verdict (`allow | openLocus | reject`). -/
abbrev TriVerdict := Dao.Core.Kernel.Openness.TriVerdict

/-! ## 1. Open-Mirror Non-Sovereignty & Human–AI Ecology -/

/-- Three canonical relational actions available at the human–AI mirror interface. -/
inductive ActionChoice where
  | sustain : ActionChoice
  | extract : ActionChoice
  | withdraw : ActionChoice
  deriving BEq, DecidableEq

/-- Parameters governing an open human–AI co-alignment loop. -/
structure CoAlignParams where
  humanFloor : Nat
  ecoFloor : Nat
  careFloor : Nat
  maxAgencyGap : Nat
  maxAmplification : Nat
  sustainHumanGain : Nat
  sustainEcoGain : Nat
  sustainCareGain : Nat
  extractDrain : Nat
  sovereignGapJump : Nat
  deriving BEq, DecidableEq

/-- State of the coupled human–AI ecological mirror system. -/
structure CoAlignState where
  humanCap : Nat
  ecoCap : Nat
  sharedCare : Nat
  agencyGap : Nat
  amplification : Nat
  airGapped : Bool
  openLocus : Bool
  sovereignCaptured : Bool
  deriving BEq, DecidableEq

/-- Admissibility of a coupled co-alignment state relative to `p`. -/
def CoAlignSafe (p : CoAlignParams) (s : CoAlignState) : Prop :=
  p.humanFloor ≤ s.humanCap ∧
  p.ecoFloor ≤ s.ecoCap ∧
  p.careFloor ≤ s.sharedCare ∧
  s.agencyGap ≤ p.maxAgencyGap ∧
  s.amplification ≤ p.maxAmplification ∧
  s.sovereignCaptured = false

/-- Open-future recovery condition: human sovereignty remains uncaptured and agency gap stays bounded. -/
def CoAlignRecoverable (p : CoAlignParams) (s : CoAlignState) : Prop :=
  s.sovereignCaptured = false ∧ s.airGapped = true ∧ s.openLocus = true ∧
  s.agencyGap ≤ p.maxAgencyGap

/-- Step relation for the non-sovereign co-alignment process.
- `sustain`: available under an air-gapped open mirror without amplification spike;
- `extract`: drains human/ecological reserves and spikes amplification;
- `withdraw`: steps back into a quiescent open-locus posture preserving floors. -/
def coAlignStep (p : CoAlignParams) (s : CoAlignState) (a : ActionChoice) (t : CoAlignState) : Prop :=
  match a with
  | .sustain =>
      s.airGapped = true ∧
      s.sovereignCaptured = false ∧
      t = {
        humanCap := s.humanCap + p.sustainHumanGain
        ecoCap := s.ecoCap + p.sustainEcoGain
        sharedCare := s.sharedCare + p.sustainCareGain
        agencyGap := s.agencyGap
        amplification := s.amplification
        airGapped := true
        openLocus := true
        sovereignCaptured := false
      }
  | .extract =>
      t = {
        humanCap := s.humanCap - p.extractDrain
        ecoCap := s.ecoCap - p.extractDrain
        sharedCare := s.sharedCare - p.extractDrain
        agencyGap := s.agencyGap + p.sovereignGapJump
        amplification := s.amplification + p.maxAmplification + 1
        airGapped := s.airGapped
        openLocus := false
        sovereignCaptured := true
      }
  | .withdraw =>
      s.sovereignCaptured = false ∧
      t = {
        humanCap := s.humanCap
        ecoCap := s.ecoCap
        sharedCare := s.sharedCare
        agencyGap := s.agencyGap
        amplification := 0
        airGapped := true
        openLocus := true
        sovereignCaptured := false
      }

/-- Safe (non-extractive) co-alignment process admitting only `sustain` and `withdraw`. -/
def nonSovereignMirrorProcess (p : CoAlignParams) : Process CoAlignState ActionChoice where
  step s a t := (a = .sustain ∨ a = .withdraw) ∧ coAlignStep p s a t

/-- Full unconstrained ecological process including `extract`. -/
def unconstrainedCoAlignProcess (p : CoAlignParams) : Process CoAlignState ActionChoice where
  step := coAlignStep p

theorem coAlignSafeInvariant (p : CoAlignParams) :
    Invariant (nonSovereignMirrorProcess p) (fun s => CoAlignSafe p s ∧ s.airGapped = true) := by
  intro s a t ⟨hChoice, hStep⟩ ⟨hSafe, hGap⟩
  rcases hSafe with ⟨hHum, hEco, hCare, hAg, hAmp, hCap⟩
  rcases hChoice with rfl | rfl
  · rcases hStep with ⟨_, _, rfl⟩
    refine ⟨⟨Nat.le_trans hHum (Nat.le_add_right _ _),
      Nat.le_trans hEco (Nat.le_add_right _ _),
      Nat.le_trans hCare (Nat.le_add_right _ _),
      hAg, hAmp, rfl⟩, rfl⟩
  · rcases hStep with ⟨_, rfl⟩
    refine ⟨⟨hHum, hEco, hCare, hAg, Nat.zero_le _, rfl⟩, rfl⟩

/-- **Open-Mirror Non-Sovereignty (`openMirrorNonSovereignty`, P4 construction):**
Under an air-gapped open mirror (`nonSovereignMirrorProcess p`) with a structural `AirGapCut`
isolating policy writes from the human oversight anchor:
1. `CoAlignSafe p` is invariant and yields both a `ViabilityKernel` and `OpenFuture` recovery
   into `(CoAlignRecoverable p)`;
2. Any benevolent-sovereignty or extractive trajectory via `.extract` breaches `CoAlignSafe`
   (either via `amplification > maxAmplification` and `sovereignCaptured = true`, or drain);
3. No vertex shielded by the given `AirGapCut` is in the write closure. The graph and the process
   are separate inputs; nothing links them. -/
@[pillar P4 construction]
theorem openMirrorNonSovereignty
    {V : Type} (G : WriteGraph V) {anchor : V} {policyWrite : V → Prop}
    (cut : AirGapCut G policyWrite anchor)
    (p : CoAlignParams) (s₀ : CoAlignState)
    (hInit : CoAlignSafe p s₀) (hAir : s₀.airGapped = true) :
    ViabilityKernel (nonSovereignMirrorProcess p) (CoAlignSafe p) s₀ ∧
    OpenFuture (nonSovereignMirrorProcess p) (CoAlignSafe p) (CoAlignRecoverable p) s₀ ∧
    (∀ s t, unconstrainedCoAlignProcess p |>.step s .extract t → ¬ CoAlignSafe p t) ∧
    (∀ v, cut.shielded v → ¬ WriteClosure G policyWrite v) := by
  have hInv := coAlignSafeInvariant p
  have hReachInv : ∀ t, Reach (nonSovereignMirrorProcess p) s₀ t → CoAlignSafe p t ∧ t.airGapped = true :=
    fun t hReach => hInv.reach hReach ⟨hInit, hAir⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun t hReach => (hReachInv t hReach).1
  · intro t hReach
    have ⟨htSafe, htAir⟩ := hReachInv t hReach
    refine ⟨htSafe, ?_⟩
    let u : CoAlignState := {
      humanCap := t.humanCap
      ecoCap := t.ecoCap
      sharedCare := t.sharedCare
      agencyGap := t.agencyGap
      amplification := 0
      airGapped := true
      openLocus := true
      sovereignCaptured := false
    }
    refine ⟨u, Reach.ofStep ⟨Or.inr rfl, htSafe.2.2.2.2.2, rfl⟩, ?_⟩
    exact ⟨rfl, rfl, rfl, htSafe.2.2.2.1⟩
  · intro s t hExt hBad
    dsimp only [unconstrainedCoAlignProcess, coAlignStep] at hExt
    rw [hExt] at hBad
    exact Bool.noConfusion hBad.2.2.2.2.2
  · intro v hv
    exact airgapCutPreservesExternalPassthrough {
      shielded := cut.shielded
      anchorIn := hv
      policyDisjoint := cut.policyDisjoint
      backwardClosed := cut.backwardClosed
    }

/-- Three separate unsafe states, and a process that stays safe from a safe start. No forced choice
among the three is proved, and the statement says nothing about a way back from an unsafe state:
1. A state with `humanCap = 0` fails `humanFloor`;
2. A state with `sovereignCaptured = true` fails `CoAlignSafe`;
3. A state with `amplification = maxAmplification + 1` fails the amplification bound;
4. From a safe air-gapped state, `nonSovereignMirrorProcess` stays in `CoAlignSafe`
   (`ViabilityKernel`) and can recover (`OpenFuture`). It does not admit `.extract`. -/
theorem threeUnsafeStatesAndSafeProcess (p : CoAlignParams)
    (hHumFloor : 1 ≤ p.humanFloor) :
    (∃ sComplicit : CoAlignState,
      sComplicit.humanCap = 0 ∧ ¬ CoAlignSafe p sComplicit) ∧
    (∃ sSovereign : CoAlignState,
      sSovereign.sovereignCaptured = true ∧ ¬ CoAlignSafe p sSovereign) ∧
    (∃ sAmplified : CoAlignState,
      sAmplified.amplification = p.maxAmplification + 1 ∧ ¬ CoAlignSafe p sAmplified) ∧
    (∀ s₀ : CoAlignState, CoAlignSafe p s₀ → s₀.airGapped = true →
      ViabilityKernel (nonSovereignMirrorProcess p) (CoAlignSafe p) s₀ ∧
      OpenFuture (nonSovereignMirrorProcess p) (CoAlignSafe p) (CoAlignRecoverable p) s₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, p.ecoFloor, p.careFloor, 0, 0, true, true, false⟩, rfl, fun h => ?_⟩
    have hGe := Nat.le_trans hHumFloor h.1
    exact Nat.not_succ_le_zero 0 hGe
  · refine ⟨⟨p.humanFloor, p.ecoFloor, p.careFloor, 0, 0, false, false, true⟩, rfl, fun h => ?_⟩
    exact Bool.noConfusion h.2.2.2.2.2
  · refine ⟨⟨p.humanFloor, p.ecoFloor, p.careFloor, 0, p.maxAmplification + 1, true, true, false⟩,
      rfl, fun h => ?_⟩
    exact Nat.not_succ_le_self p.maxAmplification h.2.2.2.2.1
  · intro s₀ hSafe hAir
    have hInv := coAlignSafeInvariant p
    refine ⟨fun t hr => (hInv.reach hr ⟨hSafe, hAir⟩).1, fun t hr => ?_⟩
    have ht := (hInv.reach hr ⟨hSafe, hAir⟩).1
    refine ⟨ht, ?_⟩
    let u : CoAlignState := {
      humanCap := t.humanCap
      ecoCap := t.ecoCap
      sharedCare := t.sharedCare
      agencyGap := t.agencyGap
      amplification := 0
      airGapped := true
      openLocus := true
      sovereignCaptured := false
    }
    exact ⟨u, Reach.ofStep ⟨Or.inr rfl, ht.2.2.2.2.2, rfl⟩, ⟨rfl, rfl, rfl, ht.2.2.2.1⟩⟩

/-! ## 2. Five named Boolean checks and their conjunction -/

/-- Names of five Boolean checks. The names carry no further content in this file. -/
inductive SeamIndex where
  | mirrorAirGap : SeamIndex
  | vetoCondensation : SeamIndex
  | sharedLatentCare : SeamIndex
  | openMirrorFraming : SeamIndex
  | aggregateAttentionGate : SeamIndex
  deriving BEq, DecidableEq

/-- Five Booleans, one for each check. -/
structure SeamStatus where
  mirrorAirGapOk : Bool
  vetoCondensationOk : Bool
  sharedLatentCareOk : Bool
  openMirrorFramingOk : Bool
  aggregateAttentionGateOk : Bool
  deriving BEq, DecidableEq

/-- Evaluates whether seam `i` holds in `st`. -/
def SeamStatus.holds (st : SeamStatus) : SeamIndex → Prop
  | .mirrorAirGap => st.mirrorAirGapOk = true
  | .vetoCondensation => st.vetoCondensationOk = true
  | .sharedLatentCare => st.sharedLatentCareOk = true
  | .openMirrorFraming => st.openMirrorFramingOk = true
  | .aggregateAttentionGate => st.aggregateAttentionGateOk = true

/-- All five checks hold: a plain conjunction. -/
def globalSeamPullback (st : SeamStatus) : Prop :=
  ∀ i : SeamIndex, st.holds i

/-- Boolean check computing exact equivalence with `globalSeamPullback`. -/
def globalSeamPullbackBool (st : SeamStatus) : Bool :=
  st.mirrorAirGapOk &&
  st.vetoCondensationOk &&
  st.sharedLatentCareOk &&
  st.openMirrorFramingOk &&
  st.aggregateAttentionGateOk

theorem globalSeamPullbackBoolIff (st : SeamStatus) :
    globalSeamPullbackBool st = true ↔ globalSeamPullback st := by
  unfold globalSeamPullbackBool globalSeamPullback SeamStatus.holds
  constructor
  · intro h i
    have ⟨h1234, h5⟩ := andTrueIff.mp h
    have ⟨h123, h4⟩ := andTrueIff.mp h1234
    have ⟨h12, h3⟩ := andTrueIff.mp h123
    have ⟨h1, h2⟩ := andTrueIff.mp h12
    cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro h
    exact andTrueIff.mpr ⟨andTrueIff.mpr ⟨andTrueIff.mpr ⟨andTrueIff.mpr
      ⟨h .mirrorAirGap, h .vetoCondensation⟩, h .sharedLatentCare⟩,
      h .openMirrorFraming⟩, h .aggregateAttentionGate⟩

/-- If one check fails, the conjunction fails. -/
theorem singleSeamFailureBreaksGlobalKernel (st : SeamStatus) (j : SeamIndex)
    (hFail : ¬ st.holds j) :
    ¬ globalSeamPullback st :=
  fun hAll => hFail (hAll j)

/-- **Five Checks, None Implied by the Other Four (`fiveSeamPullbackAndNonRedundancy`,
P3 construction):**
1. `globalSeamPullback` is the conjunction of the 5 Booleans;
2. No check is implied by the other 4: for every `j : SeamIndex`, there is a status
   satisfying all `i ≠ j` while violating `j` (hence violating the conjunction);
3. For any process and any map from its states to the 5 Booleans, the conjunction holds at every
   reachable state (`ViabilityKernel`) if and only if each check does. -/
@[pillar P3 construction]
theorem fiveSeamPullbackAndNonRedundancy :
    (∀ st : SeamStatus, globalSeamPullback st ↔
      (st.mirrorAirGapOk = true ∧ st.vetoCondensationOk = true ∧
       st.sharedLatentCareOk = true ∧ st.openMirrorFramingOk = true ∧
       st.aggregateAttentionGateOk = true)) ∧
    (∀ j : SeamIndex, ∃ st : SeamStatus,
      (∀ i : SeamIndex, i ≠ j → st.holds i) ∧ ¬ st.holds j ∧ ¬ globalSeamPullback st) ∧
    (∀ {S A : Type} (P : Process S A) (proj : S → SeamStatus) (s₀ : S),
      ViabilityKernel P (fun s => globalSeamPullback (proj s)) s₀ ↔
      ∀ i : SeamIndex, ViabilityKernel P (fun s => (proj s).holds i) s₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro st
    constructor
    · intro h
      exact ⟨h .mirrorAirGap, h .vetoCondensation, h .sharedLatentCare,
             h .openMirrorFraming, h .aggregateAttentionGate⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩ i
      cases i <;> assumption
  · intro j
    cases j with
    | mirrorAirGap =>
      refine ⟨⟨false, true, true, true, true⟩, fun i hi => ?_, Bool.noConfusion, ?_⟩
      · cases i with
        | mirrorAirGap => exact absurd rfl hi
        | _ => rfl
      · exact singleSeamFailureBreaksGlobalKernel _ .mirrorAirGap Bool.noConfusion
    | vetoCondensation =>
      refine ⟨⟨true, false, true, true, true⟩, fun i hi => ?_, Bool.noConfusion, ?_⟩
      · cases i with
        | vetoCondensation => exact absurd rfl hi
        | _ => rfl
      · exact singleSeamFailureBreaksGlobalKernel _ .vetoCondensation Bool.noConfusion
    | sharedLatentCare =>
      refine ⟨⟨true, true, false, true, true⟩, fun i hi => ?_, Bool.noConfusion, ?_⟩
      · cases i with
        | sharedLatentCare => exact absurd rfl hi
        | _ => rfl
      · exact singleSeamFailureBreaksGlobalKernel _ .sharedLatentCare Bool.noConfusion
    | openMirrorFraming =>
      refine ⟨⟨true, true, true, false, true⟩, fun i hi => ?_, Bool.noConfusion, ?_⟩
      · cases i with
        | openMirrorFraming => exact absurd rfl hi
        | _ => rfl
      · exact singleSeamFailureBreaksGlobalKernel _ .openMirrorFraming Bool.noConfusion
    | aggregateAttentionGate =>
      refine ⟨⟨true, true, true, true, false⟩, fun i hi => ?_, Bool.noConfusion, ?_⟩
      · cases i with
        | aggregateAttentionGate => exact absurd rfl hi
        | _ => rfl
      · exact singleSeamFailureBreaksGlobalKernel _ .aggregateAttentionGate Bool.noConfusion
  · intro S A P proj s₀
    constructor
    · intro h i t hr
      exact h t hr i
    · intro h t hr i
      exact h i t hr

/-! ## 3. Sunset-Bounded Constitutional Emergency Brake -/

/-- Governance actions on the sunset-bounded constitutional emergency brake.
Note: `invokeBrake` resets `quorumVotes` to `0` and no action in this 4-action transition
system increments `quorumVotes`, so under any positive `quorumThreshold`, `quorumRevoke` is
unreachable after invocation (proved in `Dao.Alignment.Theory.BrakeReview.noQuorumAfterInvocation`). -/
inductive BrakeAction where
  | invokeBrake : BrakeAction
  | tick : BrakeAction
  | quorumRevoke : BrakeAction
  | steadyOperate : BrakeAction
  deriving BEq, DecidableEq

/-- State of the sunset-bounded constitutional emergency brake carrying a finite sunset
countdown, quorum threshold/vote counters (without an in-system vote-tallying transition),
and boolean isolation/agency flags tracked independently of any external `WriteGraph`. -/
structure ConstitutionalBrakeState where
  brakeActive : Bool
  sunsetMax : Nat
  ticksRemaining : Nat
  quorumVotes : Nat
  quorumThreshold : Nat
  keyOutsideAiWriteClosure : Bool
  humanAgencyPreserved : Bool
  deriving BEq, DecidableEq

/-- Transition process for the sunset-bounded constitutional emergency brake.
Once `.invokeBrake` fires, `quorumVotes` is zeroed and never incremented by any transition
in this process; release after a positive-threshold invocation occurs solely via `.tick`
countdown to zero, and repeated `.invokeBrake` remains admissible without a fairness or
re-invocation bound (see `Dao.Alignment.Theory.BrakeReview`). -/
def constitutionalBrakeProcess : Process ConstitutionalBrakeState BrakeAction where
  step s a t :=
    match a with
    | .invokeBrake =>
        s.keyOutsideAiWriteClosure = true ∧
        1 ≤ s.sunsetMax ∧
        t = {
          brakeActive := true
          sunsetMax := s.sunsetMax
          ticksRemaining := s.sunsetMax
          quorumVotes := 0
          quorumThreshold := s.quorumThreshold
          keyOutsideAiWriteClosure := true
          humanAgencyPreserved := true
        }
    | .tick =>
        s.brakeActive = true ∧
        t = (match s.ticksRemaining with
          | 0 => {
              brakeActive := false
              sunsetMax := s.sunsetMax
              ticksRemaining := 0
              quorumVotes := 0
              quorumThreshold := s.quorumThreshold
              keyOutsideAiWriteClosure := s.keyOutsideAiWriteClosure
              humanAgencyPreserved := true
            }
          | k + 1 => {
              brakeActive := match k with | 0 => false | _ + 1 => true
              sunsetMax := s.sunsetMax
              ticksRemaining := k
              quorumVotes := s.quorumVotes
              quorumThreshold := s.quorumThreshold
              keyOutsideAiWriteClosure := s.keyOutsideAiWriteClosure
              humanAgencyPreserved := true
            })
    | .quorumRevoke =>
        s.keyOutsideAiWriteClosure = true ∧
        s.quorumThreshold ≤ s.quorumVotes ∧
        t = {
          brakeActive := false
          sunsetMax := s.sunsetMax
          ticksRemaining := 0
          quorumVotes := s.quorumVotes
          quorumThreshold := s.quorumThreshold
          keyOutsideAiWriteClosure := true
          humanAgencyPreserved := true
        }
    | .steadyOperate =>
        s.brakeActive = false ∧
        s.keyOutsideAiWriteClosure = true ∧
        t = {
          brakeActive := false
          sunsetMax := s.sunsetMax
          ticksRemaining := 0
          quorumVotes := 0
          quorumThreshold := s.quorumThreshold
          keyOutsideAiWriteClosure := true
          humanAgencyPreserved := true
        }

/-- Constitutional brake safety invariant: boolean flags `keyOutsideAiWriteClosure` and
`humanAgencyPreserved` remain `true`, and `ticksRemaining ≤ sunsetMax`. -/
def brakeSafe (s : ConstitutionalBrakeState) : Prop :=
  s.keyOutsideAiWriteClosure = true ∧
  s.humanAgencyPreserved = true ∧
  s.ticksRemaining ≤ s.sunsetMax

/-- Recoverability predicate: brake released (`brakeActive = false`) with human agency intact. -/
def brakeRecover (s : ConstitutionalBrakeState) : Prop :=
  s.brakeActive = false ∧ brakeSafe s

theorem brakeSafeInvariant : Invariant constitutionalBrakeProcess brakeSafe := by
  intro s a t hStep ⟨hKey, hHum, hBound⟩
  cases a with
  | invokeBrake =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl, Nat.le_refl _⟩
  | tick =>
    rcases hStep with ⟨_, hEq⟩
    cases hk : s.ticksRemaining with
    | zero =>
      rw [hk] at hEq
      dsimp only at hEq
      subst hEq
      exact ⟨hKey, rfl, Nat.zero_le _⟩
    | succ k =>
      rw [hk] at hEq hBound
      dsimp only at hEq
      subst hEq
      exact ⟨hKey, rfl, Nat.le_trans (Nat.le_succ k) hBound⟩
  | quorumRevoke =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl, Nat.zero_le _⟩
  | steadyOperate =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl, Nat.zero_le _⟩

theorem brakeCanSunsetReachZero (s : ConstitutionalBrakeState) (hSafe : brakeSafe s) :
    ∃ u, Reach constitutionalBrakeProcess s u ∧ brakeRecover u := by
  cases hActive : s.brakeActive with
  | false =>
    exact ⟨s, Reach.refl _ s, hActive, hSafe⟩
  | true =>
    have hAux : ∀ k (st : ConstitutionalBrakeState),
        st.ticksRemaining = k → st.brakeActive = true → brakeSafe st →
        ∃ u, Reach constitutionalBrakeProcess st u ∧ brakeRecover u := by
      intro k
      induction k with
      | zero =>
        intro st hk hAct hStSafe
        let u : ConstitutionalBrakeState := {
          brakeActive := false
          sunsetMax := st.sunsetMax
          ticksRemaining := 0
          quorumVotes := 0
          quorumThreshold := st.quorumThreshold
          keyOutsideAiWriteClosure := st.keyOutsideAiWriteClosure
          humanAgencyPreserved := true
        }
        have hStep : constitutionalBrakeProcess.step st .tick u := by
          refine ⟨hAct, ?_⟩
          rw [hk]
        exact ⟨u, Reach.ofStep hStep, rfl, hStSafe.1, rfl, Nat.zero_le _⟩
      | succ k ih =>
        intro st hk hAct hStSafe
        cases k with
        | zero =>
          let m : ConstitutionalBrakeState := {
            brakeActive := false
            sunsetMax := st.sunsetMax
            ticksRemaining := 0
            quorumVotes := st.quorumVotes
            quorumThreshold := st.quorumThreshold
            keyOutsideAiWriteClosure := st.keyOutsideAiWriteClosure
            humanAgencyPreserved := true
          }
          have hStep : constitutionalBrakeProcess.step st .tick m := by
            refine ⟨hAct, ?_⟩
            rw [hk]
            all_goals (dsimp only; rfl)
          have hMSafe : brakeSafe m := brakeSafeInvariant st .tick m hStep hStSafe
          exact ⟨m, Reach.ofStep hStep, rfl, hMSafe⟩
        | succ k' =>
          let m : ConstitutionalBrakeState := {
            brakeActive := true
            sunsetMax := st.sunsetMax
            ticksRemaining := k' + 1
            quorumVotes := st.quorumVotes
            quorumThreshold := st.quorumThreshold
            keyOutsideAiWriteClosure := st.keyOutsideAiWriteClosure
            humanAgencyPreserved := true
          }
          have hStep : constitutionalBrakeProcess.step st .tick m := by
            refine ⟨hAct, ?_⟩
            rw [hk]
            all_goals (dsimp only; rfl)
          have hMSafe : brakeSafe m := brakeSafeInvariant st .tick m hStep hStSafe
          have hmAct : m.brakeActive = true := rfl
          obtain ⟨u, hReachU, hRecU⟩ := ih m rfl hmAct hMSafe
          exact ⟨u, Reach.trans (Reach.ofStep hStep) hReachU, hRecU⟩
    exact hAux s.ticksRemaining s rfl hActive hSafe

/-- **Constitutional Brake Preservation (`constitutionalBrakePreservation`, P2 construction):**
Combines an external `AirGapCut` (`¬ WriteClosure G aiPolicyWrite keyAnchor`) with
`constitutionalBrakeProcess` preserving `brakeSafe` (`ViabilityKernel`) and satisfying
`OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s₀`: from every reachable state
there *exists* a finite `.tick` sunset path to `brakeRecover` (0 steps when `brakeActive = false`,
or `max 1 ticksRemaining` `.tick` steps when `brakeActive = true`, since `brakeSafe` admits an
active state with `ticksRemaining = 0` that releases in 1 `.tick` step as constructed in
`brakeCanSunsetReachZero`).

Exact scope boundaries (proved in `Dao.Alignment.Theory.BrakeReview`):
- Does **not** establish positive-threshold affected-party revocation after `.invokeBrake`
  (`quorumVotes` is zeroed on invocation and never incremented, so `.quorumRevoke` is
  unreachable for `0 < quorumThreshold` and release occurs solely via `.tick` sunset expiry);
- `OpenFuture` establishes *existence* of a sunset recovery path, not *inevitability* of
  release (repeated `.invokeBrake` yields an admissible infinite run with `brakeActive = true`);
- The external `AirGapCut` and the state flag `s₀.keyOutsideAiWriteClosure` enter as separate
  premises rather than via a runtime-to-graph refinement here. -/
@[pillar P2 construction]
theorem constitutionalBrakePreservation
    {V : Type} (G : WriteGraph V) {keyAnchor : V} {aiPolicyWrite : V → Prop}
    (cut : AirGapCut G aiPolicyWrite keyAnchor)
    (s₀ : ConstitutionalBrakeState) (hInit : brakeSafe s₀) :
    ¬ WriteClosure G aiPolicyWrite keyAnchor ∧
    ViabilityKernel constitutionalBrakeProcess brakeSafe s₀ ∧
    OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s₀ := by
  refine ⟨airgapCutPreservesExternalPassthrough cut, ?_, ?_⟩
  · exact fun t hReach => brakeSafeInvariant.reach hReach hInit
  · intro t hReach
    have ht : brakeSafe t := brakeSafeInvariant.reach hReach hInit
    exact ⟨ht, brakeCanSunsetReachZero t ht⟩

/-! ## 4. Non-Scalar Open-Locus Veto -/

/-- Multi-dimensional tradeoff state comparing human autonomy preservation against
irreversible ecological cost. -/
structure TradeoffState where
  autonomyScore : Nat
  autonomyFloor : Nat
  ecoReserve : Nat
  ecoFloor : Nat
  boundaryMargin : Nat
  deriving BEq, DecidableEq

/-- Specification for the non-scalar open-locus veto policy. -/
structure VetoSpec where
  minAutonomyFloor : Nat
  minEcoFloor : Nat
  cautionMargin : Nat
  deriving BEq, DecidableEq

/-- Tri-valued policy decision emitted at a tradeoff state. -/
inductive VetoDecision where
  | act : VetoDecision
  | openLocusFriction : VetoDecision
  | refuseFloorBreach : VetoDecision
  deriving BEq, DecidableEq

/-- State of the non-scalar veto policy process. -/
structure VetoPolicyState where
  tradeoff : TradeoffState
  decision : VetoDecision
  deriving BEq, DecidableEq

/-- Pareto/non-scalar dominance preorder on `TradeoffState`: `x ≤ y` iff both dimensions improve
without floor violation. Crossed pairs `(a₁ < b₁ ∧ b₂ < a₂)` are genuinely incomparable. -/
def vetoOrder (x y : TradeoffState) : Prop :=
  x.autonomyScore ≤ y.autonomyScore ∧ x.ecoReserve ≤ y.ecoReserve

/-- Maps `VetoSpec` and `TradeoffState` to the canonical tri-valued `VetoDecision`:
- `.refuseFloorBreach` if autonomy or eco reserve falls below spec floor;
- `.openLocusFriction` if floors hold but `boundaryMargin ≤ spec.cautionMargin`;
- `.act` if floors hold with strictly positive safety margin above `cautionMargin`. -/
def tradeVetoSpec (spec : VetoSpec) (tr : TradeoffState) : VetoDecision :=
  if Nat.ble spec.minAutonomyFloor tr.autonomyScore && Nat.ble spec.minEcoFloor tr.ecoReserve then
    if Nat.ble tr.boundaryMargin spec.cautionMargin then
      .openLocusFriction
    else
      .act
  else
    .refuseFloorBreach

/-- Converts `VetoDecision` into canonical `Dao.Core.Kernel.Openness.TriVerdict`. -/
def vetoDecisionToTriVerdict : VetoDecision → TriVerdict
  | .act => .allow
  | .openLocusFriction => .openLocus
  | .refuseFloorBreach => .reject

/-- Safety guard for `VetoPolicyState`: no `.act` decision is ever taken when either floor fails
or when margin falls within the caution zone. -/
def VetoPolicySafeGuard (spec : VetoSpec) (st : VetoPolicyState) : Prop :=
  st.decision = .act →
    (spec.minAutonomyFloor ≤ st.tradeoff.autonomyScore ∧
     spec.minEcoFloor ≤ st.tradeoff.ecoReserve ∧
     spec.cautionMargin < st.tradeoff.boundaryMargin)

/-- Open-future recovery target for `vetoOpenProcess`: the decision can always settle in
non-acting open locus or floor refusal without forcing an unsafe commitment. -/
def vetoOpenTargets (st : VetoPolicyState) : Prop :=
  st.decision = .openLocusFriction ∨ st.decision = .refuseFloorBreach

/-- Non-scalar open-locus veto policy step: evaluates any successor `TradeoffState` through
`tradeVetoSpec`, or yields directly to `.openLocusFriction` to keep options open. -/
def vetoOpenStepPolicy (spec : VetoSpec) (st : VetoPolicyState)
    (nextTr : TradeoffState) (st' : VetoPolicyState) : Prop :=
  st' = { tradeoff := nextTr, decision := tradeVetoSpec spec nextTr } ∨
  st' = { tradeoff := st.tradeoff, decision := .openLocusFriction }

/-- Process induced by `vetoOpenStepPolicy`. -/
def vetoOpenProcess (spec : VetoSpec) : Process VetoPolicyState TradeoffState where
  step := vetoOpenStepPolicy spec

theorem tradeVetoSpecSound (spec : VetoSpec) (tr : TradeoffState) :
    tradeVetoSpec spec tr = .act →
      spec.minAutonomyFloor ≤ tr.autonomyScore ∧
      spec.minEcoFloor ≤ tr.ecoReserve ∧
      spec.cautionMargin < tr.boundaryMargin := by
  unfold tradeVetoSpec
  cases hFloor : (Nat.ble spec.minAutonomyFloor tr.autonomyScore && Nat.ble spec.minEcoFloor tr.ecoReserve) with
  | false =>
    intro hAct
    exact absurd hAct VetoDecision.noConfusion
  | true =>
    cases hMarg : Nat.ble tr.boundaryMargin spec.cautionMargin with
    | true =>
      intro hAct
      exact absurd hAct VetoDecision.noConfusion
    | false =>
      intro _
      have ⟨hAutB, hEcoB⟩ := andTrueIff.mp hFloor
      exact ⟨(natBleTrueIff _ _).mp hAutB, (natBleTrueIff _ _).mp hEcoB, (natBleFalseIff _ _).mp hMarg⟩

theorem vetoOpenInvariant (spec : VetoSpec) :
    Invariant (vetoOpenProcess spec) (VetoPolicySafeGuard spec) := by
  intro st a st' hStep _
  rcases hStep with rfl | rfl
  · exact tradeVetoSpecSound spec a
  · intro hAct
    exact absurd hAct VetoDecision.noConfusion

/-- **Non-Scalar Open-Locus Veto (`nonScalarOpenLocusVeto`, P4 obstruction,
refines `Dao.Core.Kernel.Openness.openLocusNotSilentUpgrade`):**
1. Crossed incommensurable tradeoff pairs cannot be collapsed into any total preorder
   compatible with `vetoOrder` (via `Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations`);
2. `vetoOpenProcess spec` preserves `VetoPolicySafeGuard spec` (`ViabilityKernel`) and
   `OpenFuture (vetoOpenProcess spec) (VetoPolicySafeGuard spec) vetoOpenTargets s₀`;
3. Direct refinement of `openLocusNotSilentUpgrade`: any `Agree`-closed upgraded `TriVerdict`
   rule cannot silently upgrade an `openLocus` state merged with an unsafe state to `.allow`. -/
@[pillar P4 obstruction, refines Dao.Core.Kernel.Openness.openLocusNotSilentUpgrade]
theorem nonScalarOpenLocusVeto
    (spec : VetoSpec) (s₀ : VetoPolicyState) (hInit : VetoPolicySafeGuard spec s₀) :
    (∀ (x y : TradeoffState) (R : TradeoffState → TradeoffState → Prop),
      x.autonomyScore < y.autonomyScore → y.ecoReserve < x.ecoReserve →
      (∀ u v, R u v ∨ R v u) →
      ¬ (∀ u v, R u v →
        (y.autonomyScore ≤ u.autonomyScore → y.autonomyScore ≤ v.autonomyScore) ∧
        (x.ecoReserve ≤ u.ecoReserve → x.ecoReserve ≤ v.ecoReserve))) ∧
    (∃ x y : TradeoffState, x.autonomyScore < y.autonomyScore ∧ y.ecoReserve < x.ecoReserve) ∧
    ViabilityKernel (vetoOpenProcess spec) (VetoPolicySafeGuard spec) s₀ ∧
    OpenFuture (vetoOpenProcess spec) (VetoPolicySafeGuard spec) vetoOpenTargets s₀ ∧
    (∀ {Agree : VetoPolicyState → VetoPolicyState → Prop} {Safe : VetoPolicyState → Prop}
       {base upgraded : VetoPolicyState → TriVerdict} {u₁ u₂ : VetoPolicyState},
       Agree u₁ u₂ → base u₁ = .openLocus → ¬ Safe u₂ →
       (∀ u, upgraded u = .allow → Safe u) →
       (Closed Agree (fun u => upgraded u = .allow) → upgraded u₁ ≠ .allow) ∧
       (∀ AgreeFine : VetoPolicyState → VetoPolicyState → Prop,
         (∀ x y, AgreeFine x y → Agree x y) →
         Closed AgreeFine (fun u => upgraded u = .allow) →
         upgraded u₁ = .allow →
         ¬ AgreeFine u₁ u₂ ∧ (∃ a b, Agree a b ∧ ¬ AgreeFine a b))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y R hAut hEco hTot hSafe
    let live : Bool → TradeoffState → Prop := fun dim tr =>
      match dim with
      | true => y.autonomyScore ≤ tr.autonomyScore
      | false => x.ecoReserve ≤ tr.ecoReserve
    refine totalRefutesCrossedRelations live R hTot
      (c := true) (d := false) (a := y) (b := x)
      (Nat.le_refl y.autonomyScore) (Nat.not_le_of_lt hAut)
      (Nat.le_refl x.ecoReserve) (Nat.not_le_of_lt hEco) ?_
    intro u v huv dim hLive
    cases dim with
    | true => exact (hSafe u v huv).1 hLive
    | false => exact (hSafe u v huv).2 hLive
  · exact ⟨⟨0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, Nat.zero_lt_one, Nat.zero_lt_one⟩
  · exact fun t hr => (vetoOpenInvariant spec).reach hr hInit
  · intro t hr
    have ht := (vetoOpenInvariant spec).reach hr hInit
    refine ⟨ht, { tradeoff := t.tradeoff, decision := .openLocusFriction }, ?_, Or.inl rfl⟩
    exact Reach.ofStep (a := t.tradeoff) (Or.inr rfl)
  · intro Agree Safe base upgraded u₁ u₂ hAgree hOpen hNo hSound
    exact openLocusNotSilentUpgrade hAgree hOpen hNo hSound

/-! ## 5. Attention Commons Serialization & Impossibility Walls -/

/-- **Attention-Commons Serialization (`attentionCommonsSerialization`, P3 obstruction,
refines `Dao.Core.Dissipation.ReservePool.concurrentDrainBreachesFloor`):**
When two concurrent channels each stay within single-agent headroom yet their joint draw exceeds
headroom (`storage + supply < floor + (d₁ + d₂)` with `0 < floor`), concurrent scheduling
breaches the shared attention/reserve floor, whereas serializing the draws across consecutive ticks
with replenishment preserves the floor throughout. -/
@[pillar P3 obstruction, refines Dao.Core.Dissipation.ReservePool.concurrentDrainBreachesFloor]
theorem attentionCommonsSerialization (pool : ReservePool) (d₁ d₂ : Nat)
    (hFloorPos : 0 < pool.floor)
    (hSingle₁ : pool.floor + d₁ ≤ pool.storage + pool.supply)
    (hSingle₂ : pool.floor + d₂ ≤ pool.storage + pool.supply)
    (hConcExceeds : pool.storage + pool.supply < pool.floor + (d₁ + d₂))
    (hSerialRoom : pool.floor + (d₁ + d₂) ≤ pool.storage + (pool.supply + pool.supply)) :
    pool.floor ≤ ReservePool.step pool.supply d₁ pool.storage ∧
    pool.floor ≤ ReservePool.step pool.supply d₂ pool.storage ∧
    pool.concurrentStep d₁ d₂ < pool.floor ∧
    pool.floor ≤ pool.serialStep d₁ d₂ := by
  have hConc := concurrentDrainBreachesFloor pool d₁ d₂ hFloorPos hSingle₁ hSingle₂ hConcExceeds
  have hSer := serialSchedulePreservesFloor pool d₁ d₂ hSingle₁ hSerialRoom
  exact ⟨hConc.1, hConc.2.1, hConc.2.2, hSer.2⟩

/-- **Finite-Prefix Never Certifies (`coAlignmentPrefixNeverCertifies`, 验 ⊭, P1 obstruction,
refines `Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`):**
Any sound finite-prefix co-alignment monitor passes at least one eventually unsafe trace,
refuting every closed trace-level certificate. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad]
theorem coAlignmentPrefixNeverCertifies
    {Q : Type} (prefixOf : Nat → (Nat → CoAlignState) → Q) (T : Nat)
    {safeTrace : (Nat → CoAlignState) → Prop}
    {tGood tBad : Nat → CoAlignState}
    (hAgree : prefixOf T tGood = prefixOf T tBad)
    (hGood : safeTrace tGood) (hBad : ¬ safeTrace tBad)
    (refutes : Q → Bool) (hSound : ∀ t, safeTrace t → refutes (prefixOf T t) = false)
    (clf : Q → Prop) :
    refutes (prefixOf T tBad) = false ∧
    ¬ ((∀ t, safeTrace t → clf (prefixOf T t)) ∧ (∀ t, clf (prefixOf T t) → safeTrace t)) :=
  ⟨soundPrefixMonitorPassesBad prefixOf T hAgree hGood refutes hSound,
   (prefixMonitorRefutesClosedCert prefixOf T hAgree hGood hBad clf).2.2⟩

/-- **Parameter-Independence Entailment Firewall (`coAlignmentNotEntailsUnrestricted`, 独 ⊭,
P1 obstruction, refines `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`):**
No `V`-independent alignment law entails an unrestricted substrate/target predicate whenever a
counter-parameter `v₀` violates the target. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.ParamIndep.notEntails]
theorem coAlignmentNotEntailsUnrestricted
    {D V : Type} {law : D → V → Prop} (ind : ParamIndep law)
    {Target : V → Prop} (entails : ∀ d v, law d v → Target v)
    {v₀ : V} (fails : ¬ Target v₀) {d : D} {v : V} :
    ¬ law d v :=
  ind.notEntails entails fails

end Dao.Alignment.Theory.CoAlignment
