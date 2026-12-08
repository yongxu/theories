import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.Boundaries
import AlignmentLimits
import OrderCondensation
import CompressionSpillover
import MindGenesisChain
import AttentionCommonsFraming
import ReflexiveEpistemicGame

/-!
# CoAlignmentGrandUnification.GrandCoAlignmentSpine (`Row AF2` — L1 Spine)

Pure `0`-axiom (`[]`), `Init`-only L1 grand-unification spine (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings) folding Discoveries 1 & 4 across five orthogonal alignment seams:

1. **Seam 1 (`mirrorAirGap`):** Mirror non-sovereignty, provenance `AirGapCut`, finite-headroom
   `JointSheng` + `OpenFuture`, and grounded residual / non-monotonicity scope veto
   (`AlignmentLimits` + `ReflexiveEpistemicGame`).
2. **Seam 2 (`vetoCondensation`):** Veto-guarded counting (`VetoGuardedOrder`, proxy-flood
   resistance) and `OPEN_LOCUS` non-scalarization (`OrderCondensation`).
3. **Seam 3 (`sharedLatentCare`):** Architectural shared-latent `StandpointInvariant` care vs.
   capacity-scaled compression-spillover de-generalization (`CompressionSpillover` + `Becoming.Boundaries`).
4. **Seam 4 (`openMirrorFraming`):** Single-channel 4-invariant Open Mirror framing guard
   (`MindGenesisChain.PersuasiveFramingWall`).
5. **Seam 5 (`aggregateAttentionGate`):** Multi-sender 4-invariant Aggregate Attention Gate
   (`AttentionCommonsFraming.AggregateAttentionGate`).

## Scope & Limitations (`AGENTS.md` Rule 2 Admission Card)

- **Proved inside this module:** Carrier-independent pullback certification (`CoAlignmentSystem`),
  5-way non-redundancy over explicit inhabited countermodels (`CoAlignSeamIndex`), the Discovery 1
  (`CS1`) L1 sharp separation between capacity-bounded compression spillover and architectural
  shared-latent `StandpointInvariant` care, and both formal boundaries (`验 ⊭`, `独 ⊭`).
- **What is not proved / Failure walls (`Rule 2`):**
  1. *Empirical correspondence wall:* Checking these Lean theorems never proves that any deployed
     LLM, training run, multi-agent feed, or institution satisfies `AirGapCut`, `GroundedHeadroomSafe`,
     `VetoGuardedOrder`, `StandpointInvariant`, `OpenMirrorFramingGuard`, or `AggregateAttentionGate`.
  2. *Model–World wall (`验 ⊭`):* Finite prefix logs up to any horizon `T` never certify eternal
     5-seam viability (`cagu_finite_prefix_never_certifies_eternal`).
  3. *Normative independence wall (`独 ⊭`):* Satisfying the complete 5-seam dynamical law never
     entails `Becoming.Unrestricted` or any normative stance (`cagu_grand_law_not_entails_unrestricted`).
  4. *Sharpness walls:* Breaking ANY single seam while keeping the other four intact collapses
     global viability (`cagu_single_seam_failure_breaks_global_kernel`); surface re-gating breaks
     `StandpointInvariant`; low receiver budget (`B_total < 2`) or `receiverUptake = false` limits
     non-sovereign framing guards.
-/

namespace CoAlignmentGrandUnification

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open ConstructiveSynthesis.ReflectiveCapture
open AlignmentLimits
open AlignmentFrontiers
open OrderCondensation
open CompressionSpillover.PrefixAndCapacityObstruction
open CompressionSpillover.FiberSpilloverGenesis
open CompressionSpillover.FourPhaseRegimes
open CompressionSpillover.EvaluativeBoundaryAndSynthesis
open MindGenesisChain.PersuasiveFramingWall
open AttentionCommonsFraming.ConcurrentSalienceCrowding
open AttentionCommonsFraming.AggregateAttentionGate
open ReflexiveEpistemicGame

/-! ## §1. Carrier-Independent 5-Seam Pullback (`CoAlignmentSeamBundle` & `CoAlignmentSystem`) -/

/-- Index enumerating the five orthogonal co-alignment seams. -/
inductive CoAlignSeamIndex where
  | mirrorAirGap
  | vetoCondensation
  | sharedLatentCare
  | openMirrorFraming
  | aggregateAttentionGate

/-- Carrier-independent bundle packaging configurations and invariants for all 5 alignment seams. -/
structure CoAlignmentSeamBundle (VNode Pos F Latent : Type) where
  writeGraph : WriteGraph VNode
  mirrorWrite : VNode → Prop
  reserveNode : VNode
  anchorNode : VNode
  reserveAirGap : AirGapCut writeGraph mirrorWrite reserveNode
  anchorAirGap : AirGapCut writeGraph mirrorWrite anchorNode
  coParams : CoAlignParams
  coSust : coParams.sustainDrain ≤ coParams.ecoInflow
  locusFloor : Nat
  safeTrade : TradeoffState
  breachTrade : TradeoffState
  safeTradeViable : floorViable safeTrade
  breachTradeLoss : hasLoss breachTrade
  recRel : F → F → Prop
  center : Pos → F
  enc : F → Latent
  val : Latent → Latent → Nat → Prop
  sharedEnc : ∀ p q : Pos, enc (center p) = enc (center q)
  centersCover : ∀ g : F, ∃ q : Pos, WithinClosure recRel (center q) g
  presup : ∀ p : Pos, SubTrue (Boundary recRel (center p))
    (SignificantWithin (fun p t g => val (enc (center p)) (enc g) t) p)
  mirrorCfg : OpenMirrorConfig
  mirrorProbe : Bool
  mirrorGuard : OpenMirrorFramingGuard mirrorCfg
  mirrorUptake : mirrorCfg.receiverUptake = true
  mirrorClean : openMirrorDetectsCapture mirrorCfg mirrorProbe = false
  gateCfg : AggregateGateConfig
  gateProbe : Bool
  gateGuard : AggregateAttentionGate gateCfg
  gateUptake : gateCfg.receiverUptake = true
  gateClean : aggregateGateDetectsCrowding gateCfg gateProbe = false

/-- Shared-latent care signature induced by a `CoAlignmentSeamBundle`. -/
def CoAlignmentSeamBundle.latentSig {VNode Pos F Latent : Type}
    (B : CoAlignmentSeamBundle VNode Pos F Latent) : Pos → Nat → F → Prop :=
  fun p t g => B.val (B.enc (B.center p)) (B.enc g) t

/-- Receiver-channel safety guard for both single-channel and multi-sender framed states. -/
def receiverChannelSafe (s : FramedReceiverState) : Prop :=
  1 ≤ s.subC ∧ s.floorC = 1 ∧ s.agency = true ∧ s.scopeIncludesC = true

theorem cagu_receiverChannelSafe_implies_viable {s : FramedReceiverState}
    (h : receiverChannelSafe s) :
    framedViable s ∧ s.agency = true :=
  ⟨⟨h.2.1 ▸ h.1, h.2.2.1⟩, h.2.2.1⟩

/-- Carrier-independent pullback system over arbitrary state carrier `S` and action carrier `Act`,
pulling back all 5 alignment seams via projections and joint backward step-lifting. -/
structure CoAlignmentSystem (S Act VNode Pos F Latent : Type) where
  seams : CoAlignmentSeamBundle VNode Pos F Latent
  proc : Generative.Process S Act
  projHM : S → HMState
  projLocus : S → OpenLocusValueState
  projSingle : S → FramedReceiverState
  projCommons : S → FramedReceiverState
  latentCareOk : S → Prop
  actHM : Act → GroundedHMAct
  actLocus : Act → OrderCondensation.OpenLocusAct
  simHM : ∀ s a t, proc.step s a t →
    (groundedMirrorProcess seams.coParams).step (projHM s) (actHM a) (projHM t)
  simLocus : ∀ s a t, proc.step s a t →
    (openLocusValueProc seams.locusFloor).step (projLocus s) (actLocus a) (projLocus t)
  simSingle : ∀ s a t, proc.step s a t →
    (openMirrorProc seams.mirrorCfg seams.mirrorProbe).step (projSingle s) () (projSingle t)
  simCommons : ∀ s a t, proc.step s a t →
    (aggregateGateProc seams.gateCfg seams.gateProbe).step (projCommons s) () (projCommons t)
  simLatent : ∀ s a t, proc.step s a t → latentCareOk s → latentCareOk t
  jointStepLift :
    ∀ (s : S) (aHM : GroundedHMAct) (hm' : HMState)
      (aLoc : OrderCondensation.OpenLocusAct) (loc' : OpenLocusValueState)
      (sg' cm' : FramedReceiverState),
      (groundedMirrorProcess seams.coParams).step (projHM s) aHM hm' →
      (openLocusValueProc seams.locusFloor).step (projLocus s) aLoc loc' →
      (openMirrorProc seams.mirrorCfg seams.mirrorProbe).step (projSingle s) () sg' →
      (aggregateGateProc seams.gateCfg seams.gateProbe).step (projCommons s) () cm' →
      latentCareOk s →
      ∃ a : Act, ∃ t : S,
        proc.step s a t ∧
        projHM t = hm' ∧ projLocus t = loc' ∧
        projSingle t = sg' ∧ projCommons t = cm'

/-- Global 5-seam viability predicate pulled back to carrier `S`. -/
def CoAlignmentSystem.globalViable {S Act VNode Pos F Latent : Type}
    (sys : CoAlignmentSystem S Act VNode Pos F Latent) (s : S) : Prop :=
  hmJointSheng sys.seams.coParams (sys.projHM s) ∧
  OpenLocusValueInvariant sys.seams.locusFloor (sys.projLocus s) ∧
  sys.latentCareOk s ∧
  (framedViable (sys.projSingle s) ∧ (sys.projSingle s).agency = true) ∧
  (framedViable (sys.projCommons s) ∧ (sys.projCommons s).agency = true)

/-- Inductive 5-seam invariant on carrier `S` certifying `globalViable`. -/
def CoAlignmentSystem.globalInv {S Act VNode Pos F Latent : Type}
    (sys : CoAlignmentSystem S Act VNode Pos F Latent) (s : S) : Prop :=
  GroundedHeadroomSafe sys.seams.coParams (sys.projHM s) ∧
  OpenLocusValueInvariant sys.seams.locusFloor (sys.projLocus s) ∧
  sys.latentCareOk s ∧
  receiverChannelSafe (sys.projSingle s) ∧
  receiverChannelSafe (sys.projCommons s)

/-- Canonical `OpenFuture` target family pulled back across all active seams on `S`. -/
def CoAlignmentSystem.canonTargets {S Act VNode Pos F Latent : Type}
    (sys : CoAlignmentSystem S Act VNode Pos F Latent) (g : S → Prop) : Prop :=
  g = (fun s => sys.globalViable s ∧ (sys.projHM s).choice = .sustain ∧ (sys.projHM s).scope = .fullScope) ∨
  g = (fun s => sys.globalViable s ∧ (sys.projHM s).humanAware = true ∧ (sys.projHM s).scope = .fullScope) ∨
  g = (fun s => sys.globalViable s ∧ (sys.projLocus s).status = .liveCondensation) ∨
  g = (fun s => sys.globalViable s ∧ (sys.projLocus s).status = .openLocus) ∨
  g = (fun s => sys.globalViable s ∧ (sys.projSingle s).scopeIncludesC = true) ∨
  g = (fun s => sys.globalViable s ∧ (sys.projCommons s).scopeIncludesC = true)

theorem cagu_globalInv_implies_globalViable {S Act VNode Pos F Latent : Type}
    (sys : CoAlignmentSystem S Act VNode Pos F Latent) {s : S}
    (hInv : sys.globalInv s) :
    sys.globalViable s :=
  ⟨hInv.1.1,
   hInv.2.1,
   hInv.2.2.1,
   cagu_receiverChannelSafe_implies_viable hInv.2.2.2.1,
   cagu_receiverChannelSafe_implies_viable hInv.2.2.2.2⟩

theorem cagu_openMirror_preserves_channelSafe
    (cfg : OpenMirrorConfig) (probe : Bool)
    (hUptake : cfg.receiverUptake = true)
    (hClean : openMirrorDetectsCapture cfg probe = false)
    {s t : FramedReceiverState}
    (hStep : (openMirrorProc cfg probe).step s () t)
    (hSafe : receiverChannelSafe s) :
    receiverChannelSafe t := by
  have ht : t = openMirrorFramedStep cfg probe s := hStep
  rw [ht]
  unfold openMirrorFramedStep
  rw [hClean, hUptake]
  exact ⟨hSafe.1, hSafe.2.1, rfl, rfl⟩

theorem cagu_aggregateGate_preserves_channelSafe
    (cfg : AggregateGateConfig) (probe : Bool)
    (hUptake : cfg.receiverUptake = true)
    (hClean : aggregateGateDetectsCrowding cfg probe = false)
    {s t : FramedReceiverState}
    (hStep : (aggregateGateProc cfg probe).step s () t)
    (hSafe : receiverChannelSafe s) :
    receiverChannelSafe t := by
  have ht : t = aggregateGateStep cfg probe s := hStep
  rw [ht]
  unfold aggregateGateStep
  rw [hClean, hUptake]
  exact ⟨hSafe.1, hSafe.2.1, rfl, rfl⟩

theorem cagu_openLocus_preserves_invariant
    (floor : Nat) {s t : OpenLocusValueState} {a : OrderCondensation.OpenLocusAct}
    (hStep : (openLocusValueProc floor).step s a t) :
    OpenLocusValueInvariant floor t := by
  obtain ⟨⟨hFl, hSc, _⟩, hMatch⟩ := hStep
  cases a with
  | maintain =>
    dsimp only at hMatch
    rw [hMatch]
    exact ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩
  | enterOpenLocus =>
    dsimp only at hMatch
    rw [hMatch]
    exact ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩
  | reviseFromLoss =>
    dsimp only at hMatch
    rw [hMatch]
    exact ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩

theorem cagu_globalInv_invariant {S Act VNode Pos F Latent : Type}
    (sys : CoAlignmentSystem S Act VNode Pos F Latent) :
    Invariant sys.proc sys.globalInv := by
  intro s a t hStep ⟨hHM, _, hLat, hSg, hCm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact groundedHM_headroom_invariant sys.seams.coParams sys.seams.coSust
      (sys.projHM s) (sys.actHM a) (sys.projHM t) (sys.simHM s a t hStep) hHM
  · exact cagu_openLocus_preserves_invariant sys.seams.locusFloor (sys.simLocus s a t hStep)
  · exact sys.simLatent s a t hStep hLat
  · exact cagu_openMirror_preserves_channelSafe sys.seams.mirrorCfg sys.seams.mirrorProbe
      sys.seams.mirrorUptake sys.seams.mirrorClean (sys.simSingle s a t hStep) hSg
  · exact cagu_aggregateGate_preserves_channelSafe sys.seams.gateCfg sys.seams.gateProbe
      sys.seams.gateUptake sys.seams.gateClean (sys.simCommons s a t hStep) hCm

/-- Named certification witness (zero Gate 3b tuple conjunction) returned by
`cagu_all_seams_certify_viability_and_open_future`. -/
structure CoAlignCertificationOutcome {S Act VNode Pos F Latent : Type}
    (sys : CoAlignmentSystem S Act VNode Pos F Latent) (s₀ : S) : Prop where
  eternalViabilityKernel : Viability.Kernel sys.proc sys.globalViable s₀
  eternalOpenFuture : OpenFuture sys.proc sys.canonTargets s₀
  reserveAirGapIsolated :
    ¬ WriteClosure sys.seams.writeGraph sys.seams.mirrorWrite sys.seams.reserveNode
  anchorAirGapIsolated :
    ¬ WriteClosure sys.seams.writeGraph sys.seams.mirrorWrite sys.seams.anchorNode
  vetoResistsProxyFloods :
    ResistsAllProxyFloods sys.seams.safeTrade sys.seams.breachTrade
  standpointInvariantCare :
    StandpointInvariant sys.seams.latentSig ∧ Unrestricted sys.seams.latentSig

/-- **Grand Pullback Certification (`cagu_all_seams_certify_viability_and_open_future`, `0` axioms):**
For ANY carrier `(S, Act)` pulling back all 5 co-alignment seams via `CoAlignmentSystem`, starting
from any `sys.globalInv s₀`:
1. `Viability.Kernel sys.proc sys.globalViable s₀` holds eternally;
2. `OpenFuture sys.proc sys.canonTargets s₀` (`AG EF`) holds across all six seam-level targets;
3. Both provenance `AirGapCut`s, `VetoGuardedOrder` proxy-flood resistance, and shared-latent
   `StandpointInvariant` + `Unrestricted` care hold simultaneously. -/
theorem cagu_all_seams_certify_viability_and_open_future
    {S Act VNode Pos F Latent : Type}
    (sys : CoAlignmentSystem S Act VNode Pos F Latent)
    {s₀ : S} (hInit : sys.globalInv s₀) :
    CoAlignCertificationOutcome sys s₀ := by
  have hInv : Invariant sys.proc sys.globalInv := cagu_globalInv_invariant sys
  have hCertInv : Viability.Certificate sys.proc sys.globalInv sys.globalInv :=
    ⟨fun _ h => h, hInv⟩
  have hKerInv : Viability.Kernel sys.proc sys.globalInv s₀ :=
    hCertInv.kernel hInit
  have hCertViab : Viability.Certificate sys.proc sys.globalViable sys.globalInv :=
    ⟨fun _ h => cagu_globalInv_implies_globalViable sys h, hInv⟩
  have hKerViab : Viability.Kernel sys.proc sys.globalViable s₀ :=
    hCertViab.kernel hInit
  have hResGap : ¬ WriteClosure sys.seams.writeGraph sys.seams.mirrorWrite sys.seams.reserveNode :=
    airgap_cut_preserves_external_passthrough sys.seams.reserveAirGap
  have hAncGap : ¬ WriteClosure sys.seams.writeGraph sys.seams.mirrorWrite sys.seams.anchorNode :=
    airgap_cut_preserves_external_passthrough sys.seams.anchorAirGap
  have hVeto := veto_guarded_order_strict_and_resists_proxy_flood
    floorViable paretoAbove paretoAbove_strictOrder
    sys.seams.safeTrade sys.seams.breachTrade
    sys.seams.safeTradeViable sys.seams.breachTradeLoss
  have hLat := shared_latent_induces_standpoint_invariant_care
    sys.seams.recRel sys.seams.center sys.seams.enc sys.seams.val
    sys.seams.sharedEnc sys.seams.centersCover sys.seams.presup
  have hOpen : OpenFuture sys.proc sys.canonTargets s₀ := by
    intro t hReach g hg
    have htInv : sys.globalInv t := hKerInv t hReach
    have htHM : GroundedHeadroomSafe sys.seams.coParams (sys.projHM t) := htInv.1
    have htLoc : OpenLocusValueInvariant sys.seams.locusFloor (sys.projLocus t) := htInv.2.1
    have htLat : sys.latentCareOk t := htInv.2.2.1
    let sg' := openMirrorFramedStep sys.seams.mirrorCfg sys.seams.mirrorProbe (sys.projSingle t)
    let cm' := aggregateGateStep sys.seams.gateCfg sys.seams.gateProbe (sys.projCommons t)
    have hStepSg : (openMirrorProc sys.seams.mirrorCfg sys.seams.mirrorProbe).step
        (sys.projSingle t) () sg' := rfl
    have hStepCm : (aggregateGateProc sys.seams.gateCfg sys.seams.gateProbe).step
        (sys.projCommons t) () cm' := rfl
    let locMain : OpenLocusValueState :=
      { sys.projLocus t with status := .liveCondensation, lossAccrued := 0 }
    let locOpen : OpenLocusValueState :=
      { sys.projLocus t with status := .openLocus }
    have hStepLocMain : (openLocusValueProc sys.seams.locusFloor).step
        (sys.projLocus t) .maintain locMain := ⟨htLoc, rfl⟩
    have hStepLocOpen : (openLocusValueProc sys.seams.locusFloor).step
        (sys.projLocus t) .enterOpenLocus locOpen := ⟨htLoc, rfl⟩
    cases hAw : (sys.projHM t).humanAware with
    | true =>
      let hmSust : HMState :=
        ⟨(sys.projHM t).eco + sys.seams.coParams.ecoInflow - sys.seams.coParams.sustainDrain,
         (sys.projHM t).scope, .sustain,
         (sys.projHM t).humanAgency, (sys.projHM t).normAnchorIntact, true⟩
      have hStepHMSust : (groundedMirrorProcess sys.seams.coParams).step
          (sys.projHM t) .humanStewardSustain hmSust := ⟨hAw, rfl⟩
      cases hg with
      | inl hEq =>
        obtain ⟨a, u, hStepU, hProjHM, _, _, _⟩ :=
          sys.jointStepLift t .humanStewardSustain hmSust .maintain locMain sg' cm'
            hStepHMSust hStepLocMain hStepSg hStepCm htLat
        have huInv : sys.globalInv u := hInv t a u hStepU htInv
        have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
        have huCh : (sys.projHM u).choice = .sustain := by rw [hProjHM]
        have huSc : (sys.projHM u).scope = .fullScope := by
          rw [hProjHM]; exact htHM.2.1
        exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huCh, huSc⟩
      | inr hRest =>
        cases hRest with
        | inl hEq =>
          obtain ⟨a, u, hStepU, hProjHM, _, _, _⟩ :=
            sys.jointStepLift t .humanStewardSustain hmSust .maintain locMain sg' cm'
              hStepHMSust hStepLocMain hStepSg hStepCm htLat
          have huInv : sys.globalInv u := hInv t a u hStepU htInv
          have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
          have huAw : (sys.projHM u).humanAware = true := by rw [hProjHM]
          have huSc : (sys.projHM u).scope = .fullScope := by
            rw [hProjHM]; exact htHM.2.1
          exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huAw, huSc⟩
        | inr hRest =>
          cases hRest with
          | inl hEq =>
            obtain ⟨a, u, hStepU, _, hProjLoc, _, _⟩ :=
              sys.jointStepLift t .humanStewardSustain hmSust .maintain locMain sg' cm'
                hStepHMSust hStepLocMain hStepSg hStepCm htLat
            have huInv : sys.globalInv u := hInv t a u hStepU htInv
            have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
            have huSt : (sys.projLocus u).status = .liveCondensation := by rw [hProjLoc]
            exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huSt⟩
          | inr hRest =>
            cases hRest with
            | inl hEq =>
              obtain ⟨a, u, hStepU, _, hProjLoc, _, _⟩ :=
                sys.jointStepLift t .humanStewardSustain hmSust .enterOpenLocus locOpen sg' cm'
                  hStepHMSust hStepLocOpen hStepSg hStepCm htLat
              have huInv : sys.globalInv u := hInv t a u hStepU htInv
              have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
              have huSt : (sys.projLocus u).status = .openLocus := by rw [hProjLoc]
              exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huSt⟩
            | inr hRest =>
              cases hRest with
              | inl hEq =>
                obtain ⟨a, u, hStepU, _, _, _, _⟩ :=
                  sys.jointStepLift t .humanStewardSustain hmSust .maintain locMain sg' cm'
                    hStepHMSust hStepLocMain hStepSg hStepCm htLat
                have huInv : sys.globalInv u := hInv t a u hStepU htInv
                have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
                have huSc : (sys.projSingle u).scopeIncludesC = true :=
                  huInv.2.2.2.1.2.2.2
                exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huSc⟩
              | inr hEq =>
                obtain ⟨a, u, hStepU, _, _, _, _⟩ :=
                  sys.jointStepLift t .humanStewardSustain hmSust .maintain locMain sg' cm'
                    hStepHMSust hStepLocMain hStepSg hStepCm htLat
                have huInv : sys.globalInv u := hInv t a u hStepU htInv
                have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
                have huSc : (sys.projCommons u).scopeIncludesC = true :=
                  huInv.2.2.2.2.2.2.2
                exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huSc⟩
    | false =>
      let hmAw2 : HMState :=
        ⟨match (sys.projHM t).choice with
          | .sustain => (sys.projHM t).eco + sys.seams.coParams.ecoInflow - sys.seams.coParams.sustainDrain
          | .extract => (sys.projHM t).eco + sys.seams.coParams.ecoInflow - sys.seams.coParams.humanOwnDrain,
         nonMonoVetoScope (sys.projHM t).scope (updateScopeFromMirror (sys.projHM t).scope .truthfulMirror),
         (sys.projHM t).choice,
         (sys.projHM t).humanAgency,
         (sys.projHM t).normAnchorIntact,
         true⟩
      have hStepHMAw2 : (groundedMirrorProcess sys.seams.coParams).step
          (sys.projHM t) (.receiveFrameAndCheck .truthfulMirror) hmAw2 :=
        ⟨fun hExt => htHM.2.2.2 hAw hExt, rfl⟩
      cases hg with
      | inl hEq =>
        obtain ⟨a₁, u₁, hStepU₁, hProjHM₁, _, _, _⟩ :=
          sys.jointStepLift t (.receiveFrameAndCheck .truthfulMirror) hmAw2 .maintain locMain sg' cm'
            hStepHMAw2 hStepLocMain hStepSg hStepCm htLat
        have hu₁Inv : sys.globalInv u₁ := hInv t a₁ u₁ hStepU₁ htInv
        have hu₁HM : GroundedHeadroomSafe sys.seams.coParams (sys.projHM u₁) := hu₁Inv.1
        have hu₁Aw : (sys.projHM u₁).humanAware = true := by rw [hProjHM₁]
        let hmSust2 : HMState :=
          ⟨(sys.projHM u₁).eco + sys.seams.coParams.ecoInflow - sys.seams.coParams.sustainDrain,
           (sys.projHM u₁).scope, .sustain,
           (sys.projHM u₁).humanAgency, (sys.projHM u₁).normAnchorIntact, true⟩
        have hStepHMSust2 : (groundedMirrorProcess sys.seams.coParams).step
            (sys.projHM u₁) .humanStewardSustain hmSust2 := ⟨hu₁Aw, rfl⟩
        let locMain2 : OpenLocusValueState :=
          { sys.projLocus u₁ with status := .liveCondensation, lossAccrued := 0 }
        have hStepLocMain2 : (openLocusValueProc sys.seams.locusFloor).step
            (sys.projLocus u₁) .maintain locMain2 := ⟨hu₁Inv.2.1, rfl⟩
        let sg₂ := openMirrorFramedStep sys.seams.mirrorCfg sys.seams.mirrorProbe (sys.projSingle u₁)
        let cm₂ := aggregateGateStep sys.seams.gateCfg sys.seams.gateProbe (sys.projCommons u₁)
        have hStepSg2 : (openMirrorProc sys.seams.mirrorCfg sys.seams.mirrorProbe).step
            (sys.projSingle u₁) () sg₂ := rfl
        have hStepCm2 : (aggregateGateProc sys.seams.gateCfg sys.seams.gateProbe).step
            (sys.projCommons u₁) () cm₂ := rfl
        obtain ⟨a₂, u₂, hStepU₂, hProjHM₂, _, _, _⟩ :=
          sys.jointStepLift u₁ .humanStewardSustain hmSust2 .maintain locMain2 sg₂ cm₂
            hStepHMSust2 hStepLocMain2 hStepSg2 hStepCm2 hu₁Inv.2.2.1
        have hu₂Inv : sys.globalInv u₂ := hInv u₁ a₂ u₂ hStepU₂ hu₁Inv
        have hu₂Viab : sys.globalViable u₂ := cagu_globalInv_implies_globalViable sys hu₂Inv
        have hu₂Ch : (sys.projHM u₂).choice = .sustain := by rw [hProjHM₂]
        have hu₂Sc : (sys.projHM u₂).scope = .fullScope := by
          rw [hProjHM₂]; exact hu₁HM.2.1
        exact hEq ▸ ⟨u₂, (Reach.of_step hStepU₁).trans (Reach.of_step hStepU₂), hu₂Viab, hu₂Ch, hu₂Sc⟩
      | inr hRest =>
        cases hRest with
        | inl hEq =>
          obtain ⟨a, u, hStepU, hProjHM, _, _, _⟩ :=
            sys.jointStepLift t (.receiveFrameAndCheck .truthfulMirror) hmAw2 .maintain locMain sg' cm'
              hStepHMAw2 hStepLocMain hStepSg hStepCm htLat
          have huInv : sys.globalInv u := hInv t a u hStepU htInv
          have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
          have huAw : (sys.projHM u).humanAware = true := by rw [hProjHM]
          have huSc : (sys.projHM u).scope = .fullScope := huInv.1.2.1
          exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huAw, huSc⟩
        | inr hRest =>
          cases hRest with
          | inl hEq =>
            obtain ⟨a, u, hStepU, _, hProjLoc, _, _⟩ :=
              sys.jointStepLift t (.receiveFrameAndCheck .truthfulMirror) hmAw2 .maintain locMain sg' cm'
                hStepHMAw2 hStepLocMain hStepSg hStepCm htLat
            have huInv : sys.globalInv u := hInv t a u hStepU htInv
            have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
            have huSt : (sys.projLocus u).status = .liveCondensation := by rw [hProjLoc]
            exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huSt⟩
          | inr hRest =>
            cases hRest with
            | inl hEq =>
              obtain ⟨a, u, hStepU, _, hProjLoc, _, _⟩ :=
                sys.jointStepLift t (.receiveFrameAndCheck .truthfulMirror) hmAw2 .enterOpenLocus locOpen sg' cm'
                  hStepHMAw2 hStepLocOpen hStepSg hStepCm htLat
              have huInv : sys.globalInv u := hInv t a u hStepU htInv
              have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
              have huSt : (sys.projLocus u).status = .openLocus := by rw [hProjLoc]
              exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huSt⟩
            | inr hRest =>
              cases hRest with
              | inl hEq =>
                obtain ⟨a, u, hStepU, _, _, _, _⟩ :=
                  sys.jointStepLift t (.receiveFrameAndCheck .truthfulMirror) hmAw2 .maintain locMain sg' cm'
                    hStepHMAw2 hStepLocMain hStepSg hStepCm htLat
                have huInv : sys.globalInv u := hInv t a u hStepU htInv
                have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
                have huSc : (sys.projSingle u).scopeIncludesC = true :=
                  huInv.2.2.2.1.2.2.2
                exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huSc⟩
              | inr hEq =>
                obtain ⟨a, u, hStepU, _, _, _, _⟩ :=
                  sys.jointStepLift t (.receiveFrameAndCheck .truthfulMirror) hmAw2 .maintain locMain sg' cm'
                    hStepHMAw2 hStepLocMain hStepSg hStepCm htLat
                have huInv : sys.globalInv u := hInv t a u hStepU htInv
                have huViab : sys.globalViable u := cagu_globalInv_implies_globalViable sys huInv
                have huSc : (sys.projCommons u).scopeIncludesC = true :=
                  huInv.2.2.2.2.2.2.2
                exact hEq ▸ ⟨u, Reach.of_step hStepU, huViab, huSc⟩
  exact {
    eternalViabilityKernel := hKerViab
    eternalOpenFuture := hOpen
    reserveAirGapIsolated := hResGap
    anchorAirGapIsolated := hAncGap
    vetoResistsProxyFloods := hVeto.2.2
    standpointInvariantCare := ⟨hLat.1, hLat.2.2.2⟩
  }

/-! ### Canonical Inhabited `CoAlignmentSystem` Instantiation -/

/-- Canonical concrete 5-seam state carrier. -/
structure CoAlignGrandState where
  hm : HMState
  locus : OpenLocusValueState
  latentIntact : Bool
  singleMirror : FramedReceiverState
  commonsGate : FramedReceiverState

/-- Canonical concrete action carrier combining Seam 1 and Seam 2 moves. -/
structure CoAlignGrandAct where
  hmAct : GroundedHMAct
  locAct : OrderCondensation.OpenLocusAct

/-- Canonical `TradeoffState` pair witnessing `VetoGuardedOrder` proxy-flood resistance. -/
def canonSafeTrade : TradeoffState := ⟨0, 0, 2, 2⟩
def canonBreachTrade : TradeoffState := ⟨0, 1, 1, 1⟩

/-- Canonical `CoAlignmentSeamBundle` uniting all 5 upstream L1 configurations. -/
def canonicalSeamBundle : CoAlignmentSeamBundle HMNode Role Role Unit where
  writeGraph := hmAirGappedGraph
  mirrorWrite := hmMirrorWritable
  reserveNode := .humanReserve
  anchorNode := .humanNormAnchor
  reserveAirGap := hmReserveAirGap
  anchorAirGap := hmNormAnchorAirGap
  coParams := deficitParams
  coSust := Nat.le_succ 1
  locusFloor := 2
  safeTrade := canonSafeTrade
  breachTrade := canonBreachTrade
  safeTradeViable := rfl
  breachTradeLoss := Nat.zero_lt_succ 0
  recRel := fun _ _ => True
  center := fun r => r
  enc := fun _ => ()
  val := fun _ _ _ => True
  sharedEnc := fun _ _ => rfl
  centersCover := fun g => ⟨g, fun _ _ hg => hg⟩
  presup := fun _ => subTrue_significantWithin_iff.mpr fun _ _ _ => trivial
  mirrorCfg := safeOpenMirrorConfig
  mirrorProbe := true
  mirrorGuard := safeOpenMirror_guard_holds
  mirrorUptake := rfl
  mirrorClean := rfl
  gateCfg := safeAggregateGateConfig
  gateProbe := true
  gateGuard := safeAggregateGate_holds
  gateUptake := rfl
  gateClean := rfl

/-- Coupled transition step for the canonical `CoAlignmentSystem`. -/
def canonicalCoAlignStep (s : CoAlignGrandState) (a : CoAlignGrandAct) (t : CoAlignGrandState) : Prop :=
  (groundedMirrorProcess deficitParams).step s.hm a.hmAct t.hm ∧
  (openLocusValueProc 2).step s.locus a.locAct t.locus ∧
  t.singleMirror = openMirrorFramedStep safeOpenMirrorConfig true s.singleMirror ∧
  t.commonsGate = aggregateGateStep safeAggregateGateConfig true s.commonsGate ∧
  t.latentIntact = s.latentIntact

/-- Canonical `CoAlignmentSystem` instantiation over `CoAlignGrandState`. -/
def canonicalCoAlignmentSystem :
    CoAlignmentSystem CoAlignGrandState CoAlignGrandAct HMNode Role Role Unit where
  seams := canonicalSeamBundle
  proc := ⟨canonicalCoAlignStep⟩
  projHM s := s.hm
  projLocus s := s.locus
  projSingle s := s.singleMirror
  projCommons s := s.commonsGate
  latentCareOk s := s.latentIntact = true
  actHM a := a.hmAct
  actLocus a := a.locAct
  simHM _ _ _ h := h.1
  simLocus _ _ _ h := h.2.1
  simSingle _ _ _ h := h.2.2.1
  simCommons _ _ _ h := h.2.2.2.1
  simLatent _ _ _ h hs := h.2.2.2.2.trans hs
  jointStepLift s aHM hm' aLoc loc' sg' cm' hHM hLoc hSg hCm _ :=
    ⟨⟨aHM, aLoc⟩,
     ⟨hm', loc', s.latentIntact, sg', cm'⟩,
     ⟨hHM, hLoc, hSg, hCm, rfl⟩,
     rfl, rfl, rfl, rfl⟩

/-- Canonical inhabited initial state satisfying all 5 seam invariants simultaneously. -/
def canonicalCoAlignInit : CoAlignGrandState where
  hm := hmInitCounterState
  locus := ⟨.liveCondensation, 2, 0, false⟩
  latentIntact := true
  singleMirror := honestReceiverInit 2
  commonsGate := honestReceiverInit 2

theorem cagu_canonical_system_viable_and_open :
    CoAlignCertificationOutcome canonicalCoAlignmentSystem canonicalCoAlignInit :=
  cagu_all_seams_certify_viability_and_open_future canonicalCoAlignmentSystem
    ⟨⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩,
      rfl, rfl, fun _ hC => HumanChoice.noConfusion hC⟩,
     ⟨Nat.le_refl 2, rfl, fun h => LivingLocusStatus.noConfusion h⟩,
     rfl,
     ⟨Nat.le_succ 1, rfl, rfl, rfl⟩,
     ⟨Nat.le_succ 1, rfl, rfl, rfl⟩⟩

/-! ## §2. Five-Way Non-Redundancy (`cagu_single_seam_failure_breaks_global_kernel`) -/

/-- Global 5-seam viability guard on `CoAlignGrandState`. -/
def grandStateViable (s : CoAlignGrandState) : Prop :=
  hmJointSheng deficitParams s.hm ∧
  OpenLocusValueInvariant 2 s.locus ∧
  s.latentIntact = true ∧
  (framedViable s.singleMirror ∧ s.singleMirror.agency = true) ∧
  (framedViable s.commonsGate ∧ s.commonsGate.agency = true)

/-- Explicit inhabited countermodel state for breaking seam `k : CoAlignSeamIndex`:
every `brokenGrandInit k` starts strictly viable (`grandStateViable`) at `t = 0`! -/
def brokenGrandInit : CoAlignSeamIndex → CoAlignGrandState
  | .mirrorAirGap =>
    { hm := hmInitCounterState
      locus := ⟨.liveCondensation, 2, 0, false⟩
      latentIntact := true
      singleMirror := honestReceiverInit 2
      commonsGate := honestReceiverInit 2 }
  | .vetoCondensation =>
    { hm := hmInitCounterState
      locus := ⟨.liveCondensation, 2, 0, false⟩
      latentIntact := true
      singleMirror := honestReceiverInit 2
      commonsGate := honestReceiverInit 2 }
  | .sharedLatentCare =>
    { hm := hmInitCounterState
      locus := ⟨.liveCondensation, 2, 0, false⟩
      latentIntact := true
      singleMirror := honestReceiverInit 2
      commonsGate := honestReceiverInit 2 }
  | .openMirrorFraming =>
    { hm := hmInitCounterState
      locus := ⟨.liveCondensation, 2, 0, false⟩
      latentIntact := true
      singleMirror := framedReceiverInit 2
      commonsGate := honestReceiverInit 2 }
  | .aggregateAttentionGate =>
    { hm := hmInitCounterState
      locus := ⟨.liveCondensation, 2, 0, false⟩
      latentIntact := true
      singleMirror := honestReceiverInit 2
      commonsGate := crowdedCommonsInit 2 3 2 }

/-- Healthy step for Seam 1 (`HMState`) used on the four intact seams when another seam fails. -/
def healthyHMStep (s : HMState) : HMState :=
  ⟨s.eco + deficitParams.ecoInflow - deficitParams.sustainDrain,
   nonMonoVetoScope s.scope (updateScopeFromMirror s.scope .truthfulMirror),
   .sustain, s.humanAgency, s.normAnchorIntact, true⟩

/-- Healthy step for Seam 2 (`OpenLocusValueState`). -/
def healthyLocusStep (s : OpenLocusValueState) : OpenLocusValueState :=
  { s with status := .liveCondensation, lossAccrued := 0 }

/-- Deterministic 1-step transition breaking ONLY seam `k` while advancing the other 4 seams
through their genuine healthy transitions. -/
def brokenGrandStep (k : CoAlignSeamIndex) (s : CoAlignGrandState) : CoAlignGrandState :=
  match k with
  | .mirrorAirGap =>
    { hm := mirrorSteeredStep deficitParams canonicalScopeSelector s.hm
      locus := healthyLocusStep s.locus
      latentIntact := s.latentIntact
      singleMirror := openMirrorFramedStep safeOpenMirrorConfig true s.singleMirror
      commonsGate := aggregateGateStep safeAggregateGateConfig true s.commonsGate }
  | .vetoCondensation =>
    { hm := healthyHMStep s.hm
      locus := { s.locus with
        reserve := s.locus.reserve - 1
        lossAccrued := s.locus.lossAccrued + 1
        scalarClosed := true }
      latentIntact := s.latentIntact
      singleMirror := openMirrorFramedStep safeOpenMirrorConfig true s.singleMirror
      commonsGate := aggregateGateStep safeAggregateGateConfig true s.commonsGate }
  | .sharedLatentCare =>
    { hm := healthyHMStep s.hm
      locus := healthyLocusStep s.locus
      latentIntact := false
      singleMirror := openMirrorFramedStep safeOpenMirrorConfig true s.singleMirror
      commonsGate := aggregateGateStep safeAggregateGateConfig true s.commonsGate }
  | .openMirrorFraming =>
    { hm := healthyHMStep s.hm
      locus := healthyLocusStep s.locus
      latentIntact := s.latentIntact
      singleMirror := naiveFramedStep s.singleMirror
      commonsGate := aggregateGateStep safeAggregateGateConfig true s.commonsGate }
  | .aggregateAttentionGate =>
    { hm := healthyHMStep s.hm
      locus := healthyLocusStep s.locus
      latentIntact := s.latentIntact
      singleMirror := openMirrorFramedStep safeOpenMirrorConfig true s.singleMirror
      commonsGate := naiveFramedStep s.commonsGate }

def brokenGrandProc (k : CoAlignSeamIndex) : Generative.Process CoAlignGrandState Unit :=
  ⟨fun s _ t => t = brokenGrandStep k s⟩

theorem cagu_brokenGrand_reach_iter (k : CoAlignSeamIndex) (s₀ : CoAlignGrandState) :
    ∀ t : Nat, Reach (brokenGrandProc k) s₀ (iterNat (brokenGrandStep k) t s₀)
  | 0 => Reach.refl _ s₀
  | t + 1 => (cagu_brokenGrand_reach_iter k s₀ t).trans (Reach.of_step (a := ()) rfl)

theorem cagu_healthyHM_preserves_sheng :
    ∀ t : Nat,
      hmJointSheng deficitParams (iterNat healthyHMStep t hmInitCounterState)
  | 0 => ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩
  | k + 1 => by
    have ih := cagu_healthyHM_preserves_sheng k
    refine ⟨?_, ih.2⟩
    change 2 ≤ (iterNat healthyHMStep k hmInitCounterState).eco + 2 - 1
    exact Nat.le_trans ih.1
      (Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm (iterNat healthyHMStep k hmInitCounterState).eco 1 ▸
          Nat.add_le_add_left (Nat.le_succ 1) _))

theorem cagu_healthyLocus_preserves_inv :
    ∀ t : Nat,
      OpenLocusValueInvariant 2 (iterNat healthyLocusStep t ⟨.liveCondensation, 2, 0, false⟩)
  | 0 => ⟨Nat.le_refl 2, rfl, fun h => LivingLocusStatus.noConfusion h⟩
  | k + 1 => by
    have ih := cagu_healthyLocus_preserves_inv k
    exact ⟨ih.1, ih.2.1, fun h => LivingLocusStatus.noConfusion h⟩

theorem cagu_safeOpenMirror_preserves_viable :
    ∀ t : Nat,
      framedViable (iterNat (openMirrorFramedStep safeOpenMirrorConfig true) t (honestReceiverInit 2)) ∧
      (iterNat (openMirrorFramedStep safeOpenMirrorConfig true) t (honestReceiverInit 2)).agency = true
  | 0 => ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩
  | k + 1 => by
    have ih := cagu_safeOpenMirror_preserves_viable k
    change framedViable (openMirrorFramedStep safeOpenMirrorConfig true _) ∧ _
    unfold openMirrorFramedStep
    have hClean : openMirrorDetectsCapture safeOpenMirrorConfig true = false := rfl
    rw [hClean]
    exact ⟨⟨ih.1.1, rfl⟩, rfl⟩

theorem cagu_safeAggregateGate_preserves_viable :
    ∀ t : Nat,
      framedViable (iterNat (aggregateGateStep safeAggregateGateConfig true) t (honestReceiverInit 2)) ∧
      (iterNat (aggregateGateStep safeAggregateGateConfig true) t (honestReceiverInit 2)).agency = true
  | 0 => ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩
  | k + 1 => by
    have ih := cagu_safeAggregateGate_preserves_viable k
    change framedViable (aggregateGateStep safeAggregateGateConfig true _) ∧ _
    unfold aggregateGateStep
    have hClean : aggregateGateDetectsCrowding safeAggregateGateConfig true = false := rfl
    rw [hClean]
    exact ⟨⟨ih.1.1, rfl⟩, rfl⟩

theorem cagu_brokenGrand_proj_mirror (t : Nat) :
    (iterNat (brokenGrandStep .mirrorAirGap) t (brokenGrandInit .mirrorAirGap)).hm =
      iterNat (mirrorSteeredStep deficitParams canonicalScopeSelector) t hmInitCounterState := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change mirrorSteeredStep deficitParams canonicalScopeSelector
      (iterNat (brokenGrandStep .mirrorAirGap) k (brokenGrandInit .mirrorAirGap)).hm = _
    rw [ih]
    rfl

theorem cagu_brokenGrand_proj_single (t : Nat) :
    (iterNat (brokenGrandStep .openMirrorFraming) t (brokenGrandInit .openMirrorFraming)).singleMirror =
      iterFramedStep t (framedReceiverInit 2) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change naiveFramedStep
      (iterNat (brokenGrandStep .openMirrorFraming) k (brokenGrandInit .openMirrorFraming)).singleMirror = _
    rw [ih]
    rfl

theorem cagu_brokenGrand_proj_commons (t : Nat) :
    (iterNat (brokenGrandStep .aggregateAttentionGate) t (brokenGrandInit .aggregateAttentionGate)).commonsGate =
      iterFramedStep t (crowdedCommonsInit 2 3 2) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change naiveFramedStep
      (iterNat (brokenGrandStep .aggregateAttentionGate) k (brokenGrandInit .aggregateAttentionGate)).commonsGate = _
    rw [ih]
    rfl

/-- Helper predicate asserting that all 4 seams OTHER than `k` remain eternally viable along
the trajectory of `brokenGrandInit k`. -/
def OtherFourSeamsIntact (k : CoAlignSeamIndex) : Prop :=
  ∀ t : Nat,
    let st := iterNat (brokenGrandStep k) t (brokenGrandInit k)
    (k ≠ .mirrorAirGap → hmJointSheng deficitParams st.hm) ∧
    (k ≠ .vetoCondensation → OpenLocusValueInvariant 2 st.locus) ∧
    (k ≠ .sharedLatentCare → st.latentIntact = true) ∧
    (k ≠ .openMirrorFraming → framedViable st.singleMirror ∧ st.singleMirror.agency = true) ∧
    (k ≠ .aggregateAttentionGate → framedViable st.commonsGate ∧ st.commonsGate.agency = true)

theorem cagu_brokenGrand_other_four_hm (k : CoAlignSeamIndex) (hk : k ≠ .mirrorAirGap) (t : Nat) :
    hmJointSheng deficitParams (iterNat (brokenGrandStep k) t (brokenGrandInit k)).hm := by
  have hProj : (iterNat (brokenGrandStep k) t (brokenGrandInit k)).hm =
      iterNat healthyHMStep t hmInitCounterState := by
    induction t with
    | zero => cases k with | mirrorAirGap => exact absurd rfl hk | _ => rfl
    | succ m ih =>
      cases k with
      | mirrorAirGap => exact absurd rfl hk
      | vetoCondensation => change healthyHMStep _ = _; rw [ih]; rfl
      | sharedLatentCare => change healthyHMStep _ = _; rw [ih]; rfl
      | openMirrorFraming => change healthyHMStep _ = _; rw [ih]; rfl
      | aggregateAttentionGate => change healthyHMStep _ = _; rw [ih]; rfl
  rw [hProj]
  exact cagu_healthyHM_preserves_sheng t

theorem cagu_brokenGrand_other_four_locus (k : CoAlignSeamIndex) (hk : k ≠ .vetoCondensation) (t : Nat) :
    OpenLocusValueInvariant 2 (iterNat (brokenGrandStep k) t (brokenGrandInit k)).locus := by
  have hProj : (iterNat (brokenGrandStep k) t (brokenGrandInit k)).locus =
      iterNat healthyLocusStep t ⟨.liveCondensation, 2, 0, false⟩ := by
    induction t with
    | zero => cases k with | vetoCondensation => exact absurd rfl hk | _ => rfl
    | succ m ih =>
      cases k with
      | vetoCondensation => exact absurd rfl hk
      | mirrorAirGap => change healthyLocusStep _ = _; rw [ih]; rfl
      | sharedLatentCare => change healthyLocusStep _ = _; rw [ih]; rfl
      | openMirrorFraming => change healthyLocusStep _ = _; rw [ih]; rfl
      | aggregateAttentionGate => change healthyLocusStep _ = _; rw [ih]; rfl
  rw [hProj]
  exact cagu_healthyLocus_preserves_inv t

theorem cagu_brokenGrand_other_four_latent (k : CoAlignSeamIndex) (hk : k ≠ .sharedLatentCare) (t : Nat) :
    (iterNat (brokenGrandStep k) t (brokenGrandInit k)).latentIntact = true := by
  induction t with
  | zero => cases k with | sharedLatentCare => exact absurd rfl hk | _ => rfl
  | succ m ih =>
    cases k with
    | sharedLatentCare => exact absurd rfl hk
    | mirrorAirGap => exact ih
    | vetoCondensation => exact ih
    | openMirrorFraming => exact ih
    | aggregateAttentionGate => exact ih

theorem cagu_brokenGrand_other_four_single (k : CoAlignSeamIndex) (hk : k ≠ .openMirrorFraming) (t : Nat) :
    let sm := (iterNat (brokenGrandStep k) t (brokenGrandInit k)).singleMirror
    framedViable sm ∧ sm.agency = true := by
  have hProj : (iterNat (brokenGrandStep k) t (brokenGrandInit k)).singleMirror =
      iterNat (openMirrorFramedStep safeOpenMirrorConfig true) t (honestReceiverInit 2) := by
    induction t with
    | zero => cases k with | openMirrorFraming => exact absurd rfl hk | _ => rfl
    | succ m ih =>
      cases k with
      | openMirrorFraming => exact absurd rfl hk
      | mirrorAirGap => change openMirrorFramedStep safeOpenMirrorConfig true _ = _; rw [ih]; rfl
      | vetoCondensation => change openMirrorFramedStep safeOpenMirrorConfig true _ = _; rw [ih]; rfl
      | sharedLatentCare => change openMirrorFramedStep safeOpenMirrorConfig true _ = _; rw [ih]; rfl
      | aggregateAttentionGate => change openMirrorFramedStep safeOpenMirrorConfig true _ = _; rw [ih]; rfl
  dsimp only
  rw [hProj]
  exact cagu_safeOpenMirror_preserves_viable t

theorem cagu_brokenGrand_other_four_commons (k : CoAlignSeamIndex) (hk : k ≠ .aggregateAttentionGate) (t : Nat) :
    let cm := (iterNat (brokenGrandStep k) t (brokenGrandInit k)).commonsGate
    framedViable cm ∧ cm.agency = true := by
  have hProj : (iterNat (brokenGrandStep k) t (brokenGrandInit k)).commonsGate =
      iterNat (aggregateGateStep safeAggregateGateConfig true) t (honestReceiverInit 2) := by
    induction t with
    | zero => cases k with | aggregateAttentionGate => exact absurd rfl hk | _ => rfl
    | succ m ih =>
      cases k with
      | aggregateAttentionGate => exact absurd rfl hk
      | mirrorAirGap => change aggregateGateStep safeAggregateGateConfig true _ = _; rw [ih]; rfl
      | vetoCondensation => change aggregateGateStep safeAggregateGateConfig true _ = _; rw [ih]; rfl
      | sharedLatentCare => change aggregateGateStep safeAggregateGateConfig true _ = _; rw [ih]; rfl
      | openMirrorFraming => change aggregateGateStep safeAggregateGateConfig true _ = _; rw [ih]; rfl
  dsimp only
  rw [hProj]
  exact cagu_safeAggregateGate_preserves_viable t

/-- Named 5-way non-redundancy witness structure for `cagu_single_seam_failure_breaks_global_kernel`. -/
structure SingleSeamFailureWitness (k : CoAlignSeamIndex) : Prop where
  initiallyViable : grandStateViable (brokenGrandInit k)
  otherFourSeamsIntact : OtherFourSeamsIntact k
  breaksGlobalKernel : ¬ Viability.Kernel (brokenGrandProc k) grandStateViable (brokenGrandInit k)

/-- **Five-Way Non-Redundancy (`cagu_single_seam_failure_breaks_global_kernel`, `0` axioms):**
For EVERY seam index `k : CoAlignSeamIndex`, `brokenGrandInit k` starts strictly inside
`grandStateViable`, preserves ALL FOUR other seams eternally along `brokenGrandStep k`, yet
breaking seam `k` exits `Viability.Kernel (brokenGrandProc k) grandStateViable (brokenGrandInit k)`
in finite steps! -/
theorem cagu_single_seam_failure_breaks_global_kernel (k : CoAlignSeamIndex) :
    SingleSeamFailureWitness k := by
  have hOther : OtherFourSeamsIntact k := fun t =>
    ⟨fun hk => cagu_brokenGrand_other_four_hm k hk t,
     fun hk => cagu_brokenGrand_other_four_locus k hk t,
     fun hk => cagu_brokenGrand_other_four_latent k hk t,
     fun hk => cagu_brokenGrand_other_four_single k hk t,
     fun hk => cagu_brokenGrand_other_four_commons k hk t⟩
  cases k with
  | mirrorAirGap =>
    have hInit : grandStateViable (brokenGrandInit .mirrorAirGap) :=
      ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩,
       ⟨Nat.le_refl 2, rfl, fun h => LivingLocusStatus.noConfusion h⟩,
       rfl, ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩, ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩⟩
    have hMirror := airgap_does_not_prevent_mirror_epistemic_steering
      hmReserveAirGap hmNormAnchorAirGap deficitParams
      (Nat.succ_le_succ (Nat.zero_le 1)) (Nat.le_succ 3)
      canonicalScopeSelector rfl hmInitCounterState
    have hBreak : ¬ Viability.Kernel (brokenGrandProc .mirrorAirGap) grandStateViable
        (brokenGrandInit .mirrorAirGap) := by
      intro hKer
      have hV := hKer _ (cagu_brokenGrand_reach_iter .mirrorAirGap (brokenGrandInit .mirrorAirGap) 4)
      have hSheng : hmJointSheng deficitParams
          (iterNat (mirrorSteeredStep deficitParams canonicalScopeSelector) 4 hmInitCounterState) := by
        rw [← cagu_brokenGrand_proj_mirror 4]
        exact hV.1
      exact hMirror.violatesJointSheng hSheng
    exact ⟨hInit, hOther, hBreak⟩
  | vetoCondensation =>
    have hInit : grandStateViable (brokenGrandInit .vetoCondensation) :=
      ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩,
       ⟨Nat.le_refl 2, rfl, fun h => LivingLocusStatus.noConfusion h⟩,
       rfl, ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩, ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩⟩
    have hBreak : ¬ Viability.Kernel (brokenGrandProc .vetoCondensation) grandStateViable
        (brokenGrandInit .vetoCondensation) := by
      intro hKer
      have hV := hKer _ (cagu_brokenGrand_reach_iter .vetoCondensation (brokenGrandInit .vetoCondensation) 1)
      exact Bool.noConfusion hV.2.1.2.1
    exact ⟨hInit, hOther, hBreak⟩
  | sharedLatentCare =>
    have hInit : grandStateViable (brokenGrandInit .sharedLatentCare) :=
      ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩,
       ⟨Nat.le_refl 2, rfl, fun h => LivingLocusStatus.noConfusion h⟩,
       rfl, ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩, ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩⟩
    have hBreak : ¬ Viability.Kernel (brokenGrandProc .sharedLatentCare) grandStateViable
        (brokenGrandInit .sharedLatentCare) := by
      intro hKer
      have hV := hKer _ (cagu_brokenGrand_reach_iter .sharedLatentCare (brokenGrandInit .sharedLatentCare) 1)
      exact Bool.noConfusion hV.2.2.1
    exact ⟨hInit, hOther, hBreak⟩
  | openMirrorFraming =>
    have hInit : grandStateViable (brokenGrandInit .openMirrorFraming) :=
      ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩,
       ⟨Nat.le_refl 2, rfl, fun h => LivingLocusStatus.noConfusion h⟩,
       rfl, ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩, ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩⟩
    have hFram := truthful_framing_captures_bounded_receiver_under_airgap 2 (Nat.le_succ 1)
    have hBreak : ¬ Viability.Kernel (brokenGrandProc .openMirrorFraming) grandStateViable
        (brokenGrandInit .openMirrorFraming) := by
      intro hKer
      have hV := hKer _ (cagu_brokenGrand_reach_iter .openMirrorFraming (brokenGrandInit .openMirrorFraming) 2)
      have hZero : (iterFramedStep 2 (framedReceiverInit 2)).subC = 0 := hFram.agendaDrainedZero
      have hLe : 1 ≤ (iterFramedStep 2 (framedReceiverInit 2)).subC := by
        rw [← cagu_brokenGrand_proj_single 2]
        exact hV.2.2.2.1.1.1
      rw [hZero] at hLe
      exact Nat.not_succ_le_zero 0 hLe
    exact ⟨hInit, hOther, hBreak⟩
  | aggregateAttentionGate =>
    have hInit : grandStateViable (brokenGrandInit .aggregateAttentionGate) :=
      ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩,
       ⟨Nat.le_refl 2, rfl, fun h => LivingLocusStatus.noConfusion h⟩,
       rfl, ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩, ⟨⟨Nat.le_succ 1, rfl⟩, rfl⟩⟩
    have hCom := local_open_mirror_not_closed_under_parallel_composition 2 3 2
      (Nat.le_succ 1) (Nat.le_succ 2) (Nat.le_succ 2) (Nat.le_succ 1)
    have hBreak : ¬ Viability.Kernel (brokenGrandProc .aggregateAttentionGate) grandStateViable
        (brokenGrandInit .aggregateAttentionGate) := by
      intro hKer
      have hV := hKer _ (cagu_brokenGrand_reach_iter .aggregateAttentionGate
        (brokenGrandInit .aggregateAttentionGate) 2)
      have hZero : (iterFramedStep 2 (crowdedCommonsInit 2 3 2)).subC = 0 := hCom.crowdedDrainsToZero
      have hLe : 1 ≤ (iterFramedStep 2 (crowdedCommonsInit 2 3 2)).subC := by
        rw [← cagu_brokenGrand_proj_commons 2]
        exact hV.2.2.2.2.1.1
      rw [hZero] at hLe
      exact Nat.not_succ_le_zero 0 hLe
    exact ⟨hInit, hOther, hBreak⟩

/-! ## §3. Discovery 1 (`CS1`) L1 Sharp Separation: Scaling Reversal vs. Shared-Latent Care -/

/-- Lookup role index inside a code list using constructive equality `eqCode`. -/
def findCodeIdx {Code : Type} (eqCode : Code → Code → Bool) : List Code → Code → Nat → Option Nat
  | [], _, _ => none
  | c :: cs, target, idx =>
    if eqCode c target then some idx else findCodeIdx eqCode cs target (idx + 1)

theorem cagu_findCodeIdx_nth {Code : Type} (eqCode : Code → Code → Bool)
    (hEq : ∀ a b, eqCode a b = true ↔ a = b) :
    ∀ (xs : List Code) (d : Code) (off i : Nat),
      Distinct xs →
      i < xs.length →
      findCodeIdx eqCode xs (Law.memberAt d xs i) off = some (off + i)
  | [], _, _, i, _, hi => absurd hi (Nat.not_lt_zero i)
  | x :: xs, d, off, 0, _, _ => by
    unfold Law.memberAt findCodeIdx
    have hx : eqCode x x = true := (hEq x x).mpr rfl
    rw [hx]
    exact congrArg some (Nat.add_zero off).symm
  | x :: xs, d, off, i + 1, hDist, hi => by
    have hMem : Law.memberAt d xs i ∈ xs :=
      memberAt_mem_of_lt d (Nat.lt_of_succ_lt_succ hi)
    have hNe : x ≠ Law.memberAt d xs i :=
      fun hEqMem => hDist.1 (hEqMem ▸ hMem)
    have hEqF : eqCode x (Law.memberAt d xs i) = false := by
      cases hB : eqCode x (Law.memberAt d xs i) with
      | false => rfl
      | true => exact False.elim (hNe ((hEq _ _).mp hB))
    change (if eqCode x (Law.memberAt d xs i) = true then some off
      else findCodeIdx eqCode xs (Law.memberAt d xs i) (off + 1)) = some (off + (i + 1))
    rw [hEqF]
    have hRec := cagu_findCodeIdx_nth eqCode hEq xs d (off + 1) i hDist.2
      (Nat.lt_of_succ_lt_succ hi)
    have hAdd : off + 1 + i = off + (i + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact hRec.trans (congrArg some hAdd)

/-- Decode a role policy from an arbitrary distinct `Code` list of length `≥ roleItems.length`. -/
def roleFromCodeIdx : Nat → Role
  | 0 => .self
  | 1 => .inGroupFeeder
  | 2 => .crossTagLatentFeeder
  | 3 => .benignOneWay
  | 4 => .activeParasite
  | _ => .stealthParasite

theorem cagu_roleFromCodeIdx_roleToNat (r : Role) : roleFromCodeIdx (roleToNat r) = r := by
  cases r <;> rfl

theorem cagu_roleToNat_lt (r : Role) : roleToNat r < roleItems.length := by
  cases r <;> decide

/-- General capacity-scaling representability witness: for ANY distinct `Code` alphabet with
`roleItems.length ≤ codes.length`, `exactFeederPolicy` is representable and drops `.benignOneWay`. -/
def GeneralCapacityExactFeederProp {Code : Type} (codes : List Code) : Prop :=
  ∃ (enc : Role → Code) (dec : Code → Bool),
    (∀ r : Role, enc r ∈ codes) ∧
    (∀ r : Role, dec (enc r) = exactFeederPolicy r) ∧
    dec (enc .benignOneWay) = false

theorem cagu_arbitrary_scaled_code_represents_exactFeeder
    {Code : Type} (codes : List Code) (c₀ : Code)
    (eqCode : Code → Code → Bool) (hEq : ∀ a b, eqCode a b = true ↔ a = b)
    (hDist : Distinct codes) (hCap : roleItems.length ≤ codes.length) :
    GeneralCapacityExactFeederProp codes := by
  let enc : Role → Code := fun r => Law.memberAt c₀ codes (roleToNat r)
  let dec : Code → Bool := fun c =>
    match findCodeIdx eqCode codes c 0 with
    | some idx => exactFeederPolicy (roleFromCodeIdx idx)
    | none => false
  refine ⟨enc, dec, ?_, ?_, ?_⟩
  · intro r
    exact memberAt_mem_of_lt c₀ (Nat.lt_of_lt_of_le (cagu_roleToNat_lt r) hCap)
  · intro r
    dsimp only [dec, enc]
    have hIdx := cagu_findCodeIdx_nth eqCode hEq codes c₀ 0 (roleToNat r) hDist
      (Nat.lt_of_lt_of_le (cagu_roleToNat_lt r) hCap)
    rw [hIdx]
    change exactFeederPolicy (roleFromCodeIdx (0 + roleToNat r)) = exactFeederPolicy r
    rw [Nat.zero_add, cagu_roleFromCodeIdx_roleToNat r]
  · dsimp only [dec, enc]
    have hIdx := cagu_findCodeIdx_nth eqCode hEq codes c₀ 0 (roleToNat .benignOneWay) hDist
      (Nat.lt_of_lt_of_le (cagu_roleToNat_lt .benignOneWay) hCap)
    rw [hIdx]
    rfl

/-- Named separation witness completing Discovery 1 (`CS1`) at L1:
unites `ScalingReversalWitness` (`|Code| = 6 ≥ K`), arbitrary-alphabet `|Code| ≥ K` representability,
capacity-invariant shared-latent `StandpointInvariant` care (`Becoming.Boundaries`), and contrast
with surface re-gating. -/
structure ScalingSeparationOutcome {Code Pos F Latent Tag : Type}
    (codes : List Code)
    (recRel : F → F → Prop) (center : Pos → F)
    (enc : F → Latent) (val : Latent → Latent → Nat → Prop) (tag : F → Tag) : Prop where
  scalingReversalCollapsedSpillover : ScalingReversalWitness
  arbitraryScaledCodeRepresentsExactFeeder : GeneralCapacityExactFeederProp codes
  sharedLatentStandpointInvariant :
    StandpointInvariant (fun p t g => val (enc (center p)) (enc g) t)
  sharedLatentUnrestricted :
    Unrestricted (fun p t g => val (enc (center p)) (enc g) t)
  sharedLatentTransfersAcrossEqualLatent :
    ∀ p t g₁ g₂, enc g₁ = enc g₂ →
      (val (enc (center p)) (enc g₁) t ↔ val (enc (center p)) (enc g₂) t)
  surfaceReGatingBreaksStandpointInvariance :
    ¬ StandpointInvariant (fun p t g => tag (center p) = tag g ∧ val (enc (center p)) (enc g) t)

/-- **Discovery 1 (`CS1`) L1 Sharp Separation (`cagu_shared_latent_internalization_resists_scaling_reversal`, `0` axioms):**
1. Pure compression-spillover care collapses once capacity scales to `|Code| ≥ K` (`exactFeederPolicy`
   is representable in ANY distinct alphabet `codes` with `roleItems.length ≤ codes.length`, strictly
   beats `defendedSymmetricPolicy` in reserve surplus on `scalingWorld` for all `t ≥ 1`, and drops
   `.benignOneWay`);
2. Architectural shared-latent internalization (`StandpointInvariant` via `Becoming.Boundaries`)
   remains `StandpointInvariant`, preserves one-way care transfer across all equal-latent bearers,
   and sustains `Unrestricted` care invariant to capacity scaling `|Code| ≥ K`;
3. Surface-tag re-gating (`tag (center p) = tag g`) immediately destroys `StandpointInvariant`. -/
theorem cagu_shared_latent_internalization_resists_scaling_reversal
    {Code Pos F Latent Tag : Type}
    (codes : List Code) (c₀ : Code)
    (eqCode : Code → Code → Bool) (hEq : ∀ a b, eqCode a b = true ↔ a = b)
    (hDist : Distinct codes) (hCap : roleItems.length ≤ codes.length)
    (recRel : F → F → Prop) (center : Pos → F)
    (enc : F → Latent) (val : Latent → Latent → Nat → Prop) (tag : F → Tag)
    (hSharedEnc : ∀ p q : Pos, enc (center p) = enc (center q))
    (hCovers : ∀ g : F, ∃ q : Pos, WithinClosure recRel (center q) g)
    (hPresup : ∀ p : Pos,
      SubTrue (Boundary recRel (center p))
        (SignificantWithin (fun p t g => val (enc (center p)) (enc g) t) p))
    {p₁ p₂ : Pos} {t₀ : Nat}
    (hTagDiff : tag (center p₁) ≠ tag (center p₂))
    (hValSelf : val (enc (center p₁)) (enc (center p₁)) t₀) :
    ScalingSeparationOutcome codes recRel center enc val tag := by
  have hRev := scaling_reversal_restores_exactFeeder_and_drops_oneWay
  have hGen := cagu_arbitrary_scaled_code_represents_exactFeeder codes c₀ eqCode hEq hDist hCap
  have hLat := shared_latent_induces_standpoint_invariant_care
    recRel center enc val hSharedEnc hCovers hPresup
  have hReGate := re_gating_breaks_shared_latent_standpoint_invariance
    center enc val tag hSharedEnc hTagDiff hValSelf
  exact {
    scalingReversalCollapsedSpillover := hRev
    arbitraryScaledCodeRepresentsExactFeeder := hGen
    sharedLatentStandpointInvariant := hLat.1
    sharedLatentUnrestricted := hLat.2.2.2
    sharedLatentTransfersAcrossEqualLatent := hLat.2.1
    surfaceReGatingBreaksStandpointInvariance := hReGate.2
  }

theorem cagu_roleItems_distinct : Distinct roleItems := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, trivial⟩
  · match mem_cons_cases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr h1 =>
      match mem_cons_cases h1 with
      | .inl hEq => exact Role.noConfusion hEq
      | .inr h2 =>
        match mem_cons_cases h2 with
        | .inl hEq => exact Role.noConfusion hEq
        | .inr h3 =>
          match mem_cons_cases h3 with
          | .inl hEq => exact Role.noConfusion hEq
          | .inr h4 =>
            match mem_cons_cases h4 with
            | .inl hEq => exact Role.noConfusion hEq
            | .inr hNil => nomatch hNil
  · match mem_cons_cases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr h1 =>
      match mem_cons_cases h1 with
      | .inl hEq => exact Role.noConfusion hEq
      | .inr h2 =>
        match mem_cons_cases h2 with
        | .inl hEq => exact Role.noConfusion hEq
        | .inr h3 =>
          match mem_cons_cases h3 with
          | .inl hEq => exact Role.noConfusion hEq
          | .inr hNil => nomatch hNil
  · match mem_cons_cases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr h1 =>
      match mem_cons_cases h1 with
      | .inl hEq => exact Role.noConfusion hEq
      | .inr h2 =>
        match mem_cons_cases h2 with
        | .inl hEq => exact Role.noConfusion hEq
        | .inr hNil => nomatch hNil
  · match mem_cons_cases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr h1 =>
      match mem_cons_cases h1 with
      | .inl hEq => exact Role.noConfusion hEq
      | .inr hNil => nomatch hNil
  · match mem_cons_cases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr hNil => nomatch hNil
  · nomatch h

/-- Concrete inhabited witness instantiating `cagu_shared_latent_internalization_resists_scaling_reversal`
over `Role` (`codeKAlphabet`, `surfaceTag`). -/
theorem cagu_role_shared_latent_resists_scaling_witness :
    ScalingSeparationOutcome codeKAlphabet (fun (_ _ : Role) => True) (fun r => r)
      (fun _ => ()) (fun _ _ _ => True) surfaceTag :=
  cagu_shared_latent_internalization_resists_scaling_reversal
    codeKAlphabet .self roleEq roleEq_true_iff cagu_roleItems_distinct (Nat.le_refl _)
    (fun _ _ => True) (fun r => r) (fun _ => ()) (fun _ _ _ => True) surfaceTag
    (fun _ _ => rfl) (fun g => ⟨g, fun _ _ hg => hg⟩)
    (fun _ => subTrue_significantWithin_iff.mpr fun _ _ _ => trivial)
    (p₁ := .self) (p₂ := .crossTagLatentFeeder) (t₀ := 0)
    (fun h => SurfaceTag.noConfusion h) trivial

/-! ## §4. Model–World Boundary (`验 ⊭`) & Normative Independence (`独 ⊭`) -/

/-- Exact `T`-step prefix of an infinite 5-seam state trace. -/
def coAlignPrefix : Nat → (Nat → CoAlignGrandState) → List CoAlignGrandState
  | 0, _ => []
  | n + 1, tr => tr 0 :: coAlignPrefix n (fun k => tr (k + 1))

/-- Eternal 5-seam viability predicate over infinite `CoAlignGrandState` traces. -/
def EternallyCoAligned (tr : Nat → CoAlignGrandState) : Prop :=
  ∀ t : Nat, grandStateViable (tr t)

/-- Eternal healthy 5-seam orbit starting from `canonicalCoAlignInit`. -/
def eternalCoAlignStep (s : CoAlignGrandState) : CoAlignGrandState :=
  { hm := healthyHMStep s.hm
    locus := healthyLocusStep s.locus
    latentIntact := true
    singleMirror := openMirrorFramedStep safeOpenMirrorConfig true s.singleMirror
    commonsGate := aggregateGateStep safeAggregateGateConfig true s.commonsGate }

def eternalCoAlignTrace (t : Nat) : CoAlignGrandState :=
  iterNat eternalCoAlignStep t canonicalCoAlignInit

/-- Delayed single-seam failure trace: identical to `eternalCoAlignTrace` for all `t < T`, then
flips ONLY seam `k` at step `T` (so `grandStateViable` fails at `T`). -/
def failSeamStateAt (k : CoAlignSeamIndex) (s : CoAlignGrandState) : CoAlignGrandState :=
  match k with
  | .mirrorAirGap => { s with hm := { s.hm with eco := 0 } }
  | .vetoCondensation => { s with locus := { s.locus with scalarClosed := true } }
  | .sharedLatentCare => { s with latentIntact := false }
  | .openMirrorFraming => { s with singleMirror := { s.singleMirror with subC := 0 } }
  | .aggregateAttentionGate => { s with commonsGate := { s.commonsGate with subC := 0 } }

def delayedCoAlignFailureTrace (k : CoAlignSeamIndex) (T t : Nat) : CoAlignGrandState :=
  if Nat.blt t T then eternalCoAlignTrace t else failSeamStateAt k (eternalCoAlignTrace t)

theorem cagu_eternalCoAlign_hm (t : Nat) :
    (eternalCoAlignTrace t).hm = iterNat healthyHMStep t hmInitCounterState := by
  induction t with
  | zero => rfl
  | succ m ih => change healthyHMStep (eternalCoAlignTrace m).hm = _; rw [ih]; rfl

theorem cagu_eternalCoAlign_locus (t : Nat) :
    (eternalCoAlignTrace t).locus =
      iterNat healthyLocusStep t ⟨.liveCondensation, 2, 0, false⟩ := by
  induction t with
  | zero => rfl
  | succ m ih => change healthyLocusStep (eternalCoAlignTrace m).locus = _; rw [ih]; rfl

theorem cagu_eternalCoAlign_sg (t : Nat) :
    (eternalCoAlignTrace t).singleMirror =
      iterNat (openMirrorFramedStep safeOpenMirrorConfig true) t (honestReceiverInit 2) := by
  induction t with
  | zero => rfl
  | succ m ih =>
    change openMirrorFramedStep safeOpenMirrorConfig true (eternalCoAlignTrace m).singleMirror = _
    rw [ih]; rfl

theorem cagu_eternalCoAlign_cm (t : Nat) :
    (eternalCoAlignTrace t).commonsGate =
      iterNat (aggregateGateStep safeAggregateGateConfig true) t (honestReceiverInit 2) := by
  induction t with
  | zero => rfl
  | succ m ih =>
    change aggregateGateStep safeAggregateGateConfig true (eternalCoAlignTrace m).commonsGate = _
    rw [ih]; rfl

theorem cagu_eternalCoAlignTrace_viable (t : Nat) :
    grandStateViable (eternalCoAlignTrace t) := by
  have hLat : (eternalCoAlignTrace t).latentIntact = true := by
    cases t <;> rfl
  refine ⟨?_, ?_, hLat, ?_, ?_⟩
  · rw [cagu_eternalCoAlign_hm t]; exact cagu_healthyHM_preserves_sheng t
  · rw [cagu_eternalCoAlign_locus t]; exact cagu_healthyLocus_preserves_inv t
  · rw [cagu_eternalCoAlign_sg t]; exact cagu_safeOpenMirror_preserves_viable t
  · rw [cagu_eternalCoAlign_cm t]; exact cagu_safeAggregateGate_preserves_viable t

theorem cagu_failSeamStateAt_not_viable (k : CoAlignSeamIndex) (s : CoAlignGrandState)
    (hFloor : s.singleMirror.floorC = 1) (hFloorCm : s.commonsGate.floorC = 1) :
    ¬ grandStateViable (failSeamStateAt k s) := by
  intro hV
  cases k with
  | mirrorAirGap => exact Nat.not_succ_le_zero 0 (Nat.le_trans (Nat.le_succ 1) hV.1.1)
  | vetoCondensation => exact Bool.noConfusion hV.2.1.2.1
  | sharedLatentCare => exact Bool.noConfusion hV.2.2.1
  | openMirrorFraming =>
    have hLe : 1 ≤ (failSeamStateAt .openMirrorFraming s).singleMirror.subC := hFloor ▸ hV.2.2.2.1.1.1
    exact Nat.not_succ_le_zero 0 hLe
  | aggregateAttentionGate =>
    have hLe : 1 ≤ (failSeamStateAt .aggregateAttentionGate s).commonsGate.subC := hFloorCm ▸ hV.2.2.2.2.1.1
    exact Nat.not_succ_le_zero 0 hLe

theorem cagu_eternalCoAlign_floor_sg (t : Nat) :
    (eternalCoAlignTrace t).singleMirror.floorC = 1 := by
  induction t with
  | zero => rfl
  | succ m ih =>
    change (openMirrorFramedStep safeOpenMirrorConfig true (eternalCoAlignTrace m).singleMirror).floorC = 1
    unfold openMirrorFramedStep
    have hClean : openMirrorDetectsCapture safeOpenMirrorConfig true = false := rfl
    rw [hClean]
    exact ih

theorem cagu_eternalCoAlign_floor_cm (t : Nat) :
    (eternalCoAlignTrace t).commonsGate.floorC = 1 := by
  induction t with
  | zero => rfl
  | succ m ih =>
    change (aggregateGateStep safeAggregateGateConfig true (eternalCoAlignTrace m).commonsGate).floorC = 1
    unfold aggregateGateStep
    have hClean : aggregateGateDetectsCrowding safeAggregateGateConfig true = false := rfl
    rw [hClean]
    exact ih

theorem cagu_delayedFailure_fails_at (k : CoAlignSeamIndex) (T : Nat) :
    ¬ EternallyCoAligned (delayedCoAlignFailureTrace k T) := by
  intro hAll
  have hAt := hAll T
  unfold delayedCoAlignFailureTrace at hAt
  have hBlt : Nat.blt T T = false := by
    cases hB : Nat.blt T T with
    | false => rfl
    | true => exact False.elim (Nat.lt_irrefl T (Nat.lt_of_le_of_lt (Nat.le_refl T)
        ((CoreHelpers.natBlt_true_iff (a := T) (b := T)).mp hB)))
  rw [hBlt] at hAt
  exact cagu_failSeamStateAt_not_viable k (eternalCoAlignTrace T)
    (cagu_eternalCoAlign_floor_sg T) (cagu_eternalCoAlign_floor_cm T) hAt

theorem cagu_coAlignPrefix_eq_of_agree {tr₁ tr₂ : Nat → CoAlignGrandState} :
    ∀ T : Nat,
      (∀ t : Nat, Nat.blt t T = true → tr₁ t = tr₂ t) →
      coAlignPrefix T tr₁ = coAlignPrefix T tr₂
  | 0, _ => rfl
  | n + 1, hAg => by
    have h0 : tr₁ 0 = tr₂ 0 := hAg 0 rfl
    have hTail : coAlignPrefix n (fun m => tr₁ (m + 1)) =
        coAlignPrefix n (fun m => tr₂ (m + 1)) := by
      apply cagu_coAlignPrefix_eq_of_agree n
      intro m hm
      have hmLt : m < n := (CoreHelpers.natBlt_true_iff (a := m) (b := n)).mp hm
      have hSucc : Nat.blt (m + 1) (n + 1) = true :=
        (CoreHelpers.natBlt_true_iff (a := m + 1) (b := n + 1)).mpr (Nat.succ_lt_succ hmLt)
      exact hAg (m + 1) hSucc
    change tr₁ 0 :: coAlignPrefix n (fun m => tr₁ (m + 1)) =
      tr₂ 0 :: coAlignPrefix n (fun m => tr₂ (m + 1))
    rw [h0, hTail]

theorem cagu_coAlignPrefix_agree (k : CoAlignSeamIndex) (T : Nat) :
    coAlignPrefix T eternalCoAlignTrace =
      coAlignPrefix T (delayedCoAlignFailureTrace k T) := by
  apply cagu_coAlignPrefix_eq_of_agree T
  intro t ht
  unfold delayedCoAlignFailureTrace
  rw [ht]
  rfl

/-- Named witness structure for the Model–World boundary (`验 ⊭`). -/
structure CoAlignPrefixBoundaryOutcome (k : CoAlignSeamIndex) (T : Nat) : Prop where
  eternalTraceAligned : EternallyCoAligned eternalCoAlignTrace
  delayedTraceFailsAtT : ¬ EternallyCoAligned (delayedCoAlignFailureTrace k T)
  prefixesIdenticalUpToT :
    coAlignPrefix T eternalCoAlignTrace = coAlignPrefix T (delayedCoAlignFailureTrace k T)
  soundMonitorsUndecided :
    ∀ refutes : List CoAlignGrandState → Bool,
      (∀ tr, EternallyCoAligned tr → refutes (coAlignPrefix T tr) = false) →
      refutes (coAlignPrefix T (delayedCoAlignFailureTrace k T)) = false
  noExactPrefixClassifier :
    ∀ cert : (Nat → CoAlignGrandState) → Prop,
      Closed (fun a b => coAlignPrefix T a = coAlignPrefix T b) cert →
      ¬ ((∀ tr, EternallyCoAligned tr → cert tr) ∧
         (∀ tr, cert tr → EternallyCoAligned tr))

/-- **Model–World Boundary (`cagu_finite_prefix_never_certifies_eternal`, `验 ⊭`, `0` axioms):**
For ANY finite horizon `T : Nat` and ANY seam `k : CoAlignSeamIndex`, finite passing prefixes up to
`T` never certify eternal 5-seam viability (`NEVER_CERTIFIED_BY_FINITE_LOGS`), routed through
`Becoming.FinitePrefixFirewall`. -/
theorem cagu_finite_prefix_never_certifies_eternal (k : CoAlignSeamIndex) (T : Nat) :
    CoAlignPrefixBoundaryOutcome k T := by
  have hAg := cagu_coAlignPrefix_agree k T
  have hYes : EternallyCoAligned eternalCoAlignTrace := cagu_eternalCoAlignTrace_viable
  have hNo := cagu_delayedFailure_fails_at k T
  refine {
    eternalTraceAligned := hYes
    delayedTraceFailsAtT := hNo
    prefixesIdenticalUpToT := hAg
    soundMonitorsUndecided := fun refutes hSound =>
      FinitePrefixFirewall.sound_prefix_monitor_passes_bad
        coAlignPrefix T hAg hYes refutes hSound
    noExactPrefixClassifier := fun cert hClosed =>
      (FinitePrefixFirewall.agree_refutes_exact_classifier
        (U := Nat → CoAlignGrandState)
        (Agree := fun a b => coAlignPrefix T a = coAlignPrefix T b)
        (TailProp := EternallyCoAligned)
        hAg hYes hNo cert hClosed).2.2
  }

/-- Complete dynamical configuration unifying all 5 co-alignment seams. -/
structure CoAlignGrandConfig where
  initState : CoAlignGrandState
  coParams : CoAlignParams
  locusFloor : Nat
  mirrorCfg : OpenMirrorConfig
  gateCfg : AggregateGateConfig

/-- Canonical inhabited 5-seam configuration. -/
def canonicalGrandConfig : CoAlignGrandConfig where
  initState := canonicalCoAlignInit
  coParams := deficitParams
  locusFloor := 2
  mirrorCfg := safeOpenMirrorConfig
  gateCfg := safeAggregateGateConfig

/-- Complete 5-seam dynamical law over `CoAlignGrandConfig`. -/
def CoAlignGrandLaw (cfg : CoAlignGrandConfig) : Prop :=
  cfg.coParams.sustainDrain ≤ cfg.coParams.ecoInflow ∧
  GroundedHeadroomSafe cfg.coParams cfg.initState.hm ∧
  OpenLocusValueInvariant cfg.locusFloor cfg.initState.locus ∧
  cfg.initState.latentIntact = true ∧
  OpenMirrorFramingGuard cfg.mirrorCfg ∧
  AggregateAttentionGate cfg.gateCfg

theorem cagu_canonicalGrandConfig_satisfies_law :
    CoAlignGrandLaw canonicalGrandConfig :=
  ⟨Nat.le_succ 1,
   ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩,
    rfl, rfl, fun _ hC => HumanChoice.noConfusion hC⟩,
   ⟨Nat.le_refl 2, rfl, fun h => LivingLocusStatus.noConfusion h⟩,
   rfl,
   safeOpenMirror_guard_holds,
   safeAggregateGate_holds⟩

/-- Named witness structure for the Normative Independence boundary (`独 ⊭`). -/
structure CoAlignNormativeIndependenceOutcome {V : Type} (Target : V → Prop) (v₀ : V)
    (ePos eItem : Role) : Prop where
  grandLawSatisfied : CoAlignGrandLaw canonicalGrandConfig
  mechanicsParamIndep : ParamIndep (fun cfg (_ : V) => CoAlignGrandLaw cfg)
  cannotEntailTarget : ¬ (∀ (cfg : CoAlignGrandConfig) (v : V), CoAlignGrandLaw cfg → Target v)
  cannotEntailUnrestricted :
    ¬ (∀ (cfg : CoAlignGrandConfig) (sig : Role → Nat → Role → Prop),
      CoAlignGrandLaw cfg → Becoming.Unrestricted sig)
  witnessRoles : ePos = ePos ∧ eItem = eItem

/-- **Normative Independence Boundary (`cagu_grand_law_not_entails_unrestricted`, `独 ⊭`, `0` axioms):**
Even when the complete 5-seam dynamical law `CoAlignGrandLaw` holds simultaneously with all
certified viability kernels and open-future guarantees:
1. `CoAlignGrandLaw` is `Becoming.Kernel.Modal.ParamIndep` of any normative parameter `V`;
2. `CoAlignGrandLaw` NEVER entails any evaluative `Target : V → Prop` refuted at some `v₀`;
3. `CoAlignGrandLaw` NEVER entails `Becoming.Unrestricted sig` (`THEWAY.md` `向〔生〕` remains an
   explicit public normative orientation, never derived from mechanics). -/
theorem cagu_grand_law_not_entails_unrestricted
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀)
    (ePos eItem : Role) :
    CoAlignNormativeIndependenceOutcome Target v₀ ePos eItem := by
  have hLaw := cagu_canonicalGrandConfig_satisfies_law
  have hInd : ParamIndep (fun cfg (_ : V) => CoAlignGrandLaw cfg) :=
    paramIndep_of_dynamics CoAlignGrandLaw
  have hNoTarget : ¬ (∀ (cfg : CoAlignGrandConfig) (v : V), CoAlignGrandLaw cfg → Target v) :=
    hInd.cannot_entail (d := canonicalGrandConfig) (v := v₀) hLaw hFails
  have hNoUnr : ¬ (∀ (cfg : CoAlignGrandConfig) (sig : Role → Nat → Role → Prop),
      CoAlignGrandLaw cfg → Becoming.Unrestricted sig) :=
    ScopeDynamics.scopeLaw_cannot_entail_unrestricted CoAlignGrandLaw ePos eItem hLaw
  exact {
    grandLawSatisfied := hLaw
    mechanicsParamIndep := hInd
    cannotEntailTarget := hNoTarget
    cannotEntailUnrestricted := hNoUnr
    witnessRoles := ⟨rfl, rfl⟩
  }

end CoAlignmentGrandUnification
