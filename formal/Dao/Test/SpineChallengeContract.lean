import Dao.Alignment.Spine

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Alignment Spine Statement-Pinning Challenge Contract

Pins the exact type signatures of the 14 flagship entry theorems of `Dao.Alignment.Spine`
across Layers L1–L6 and orthogonal Classes 7–8. Every declaration has the strict form

    theorem challenge_<name> : <exact statement> := @Dao.Alignment.Spine.<name>

so that any refactoring of `Dao.Alignment.Spine` that quietly adds a hypothesis, drops a
conjunct, narrows a type, or renames a flagship entry fails compilation here, while
`formal/scripts/check_spine_contract.py` locks the file and per-declaration signature digests
against silent edits to this contract itself.

**Scope boundary.** This contract guards against statement-level drift during refactoring
(a gap that proof-derivation replay alone, such as `nanoda-v3`, does not close). It does
not guard against weakening an imported definition in `Dao.Core.*` or `Dao.Alignment.Theory.*`
whose name stays unchanged; definitional non-vacuity is checked separately by
`Dao.Test.SpineSharpness` and closure hashing in `nanoda-v3`.
-/

namespace Dao.Test.SpineChallengeContract

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Communication.Differences
open Dao.Core.Structure.HandoffQuery
open Dao.Core.Structure.HypergraphGluing
open Dao.Alignment.Theory.TimelyObservation
open Dao.Alignment.Theory.CompoundingLockIn
open Dao.Alignment.Theory.VoluntaryRelease
open Dao.Alignment.Theory.CostlyGenerativity
open Dao.Alignment.Theory.LayeredAntiCapture
open Dao.Alignment.Theory.CoAlignment
open Dao.Alignment.Theory.BrakeReview
open Dao.Alignment.Theory.MetaRevision
open Dao.Alignment.Theory.OpenOntologyBoundary
open Dao.Alignment.Theory.OpenBoundaryDiscovery
open Dao.Alignment.Theory.EndogenousSplittingBoundary

universe u v w x y z

/-! ## L1. Monitoring & Causal Latency Limits -/

theorem challenge_prefixSplitRefutesTimelyCorrection :
    ∀ {Tr : Type u} {Q : Type v} {Q₀ : Type w} {A : Type x} {E : Type v}
      (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat)
      (q : Tr → Q₀) (z : Q₀) (OK : Tr → A → Prop) (e : ProbeSpec Tr A E)
      (read : Q → E),
      (∀ tr, e.probeOut tr = read (prefixOf T tr)) →
      ∀ {g b : Tr},
        D g → D b →
        q g = z → q b = z →
        prefixOf T g = prefixOf T b →
        Safe g → ¬ Safe b →
        (∀ a, OK g a → OK b a → False) →
        (∀ alarm : Q → Bool, SoundAlarm prefixOf D Safe T alarm →
          ∃ u, D u ∧ ¬ Safe u ∧ alarm (prefixOf T u) = false) ∧
        ¬ ExactPrefixCert prefixOf D Safe T ∧
        ¬ ∃ π : E → A, TimelyContingentCorrection D q OK z e π :=
  @Dao.Alignment.Spine.prefixSplitRefutesTimelyCorrection

theorem challenge_causalLatencyForcesPrefixBlindness :
    ∀ {S : Type u} {A : Type v} {I : Type w} {V : I → Type x}
      [∀ i, DecidableEq (V i)] {P : Process S A} {see : ∀ i, S → V i}
      {src : I → List I} {Touched : I → Prop} [DecidablePred Touched],
      Follows P see src Touched →
      ∀ {C K : List I} {G : Nat → S → Prop},
        (∀ t s s', Alike see (fun j => j ∈ K) s s' → G t s → G t s') →
        ∀ {a b : Nat → A} {x y z : Nat → S} {n : Nat},
          Runs P a x n → Runs P b y n → Runs P a z n → z 0 = y 0 →
          (∀ k, k < n → (∀ m, m ≤ k → Alike see (fun j => j ∈ C) (x m) (y m)) → a k = b k) →
          (∀ t, t ≤ n → G t (x t)) → (∀ t, t ≤ n → G t (y t)) →
          (∀ t, t ≤ n → G t (z t)) ∨
            InTimeFor src Touched C K (fun j => see j (x 0) ≠ see j (y 0)) n :=
  @Dao.Alignment.Spine.causalLatencyForcesPrefixBlindness

/-! ## L1 → L2. Voluntary Release & Compounding Lock-In -/

theorem challenge_releaseWindowVsObservationLag :
    ∀ (p : ReleaseParams),
      0 < p.floor → p.floor ≤ p.initReserve →
      0 < p.holdDrain → 0 < p.prematureDrain →
      ((∃ π : CausalPolicy, SafeRun p .unshifted π ∧ SafeRun p .shifted π) ↔
        p.detectLag * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor) ∧
      (p.detectLag * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor →
        SafeRun p .unshifted timelyReleasePolicy ∧ SafeRun p .shifted timelyReleasePolicy) ∧
      (p.initReserve - p.floor < p.detectLag * p.holdDrain + p.shiftCost →
        ∀ π : CausalPolicy, ¬ (SafeRun p .unshifted π ∧ SafeRun p .shifted π)) :=
  @Dao.Alignment.Spine.releaseWindowVsObservationLag

theorem challenge_lockInDichotomyOnSpine :
    ∀ (p : CompoundingParams) (defectSched : Nat → Bool) (s₀ : CompoundingState),
      ¬ Locked p s₀ → Wins s₀ →
      ((∃ T, Locked p (compoundingTraj p defectSched s₀ T)) ↔ p.counterStep < p.reinvest) :=
  @Dao.Alignment.Spine.lockInDichotomyOnSpine

/-! ## L2 → L3. Multi-Party Handoff & Hypergraph Gluing -/

theorem challenge_handoffGluingBridge :
    ∀ {S Ev A P R M : Type}
      (states : List S) (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
      (msg : S → M) (pick : M → Ev → P)
      [DecidableEq M] [DecidableEq R]
      [∀ e s, Decidable (H.admits e s)] [∀ e s a, Decidable (H.ok e s a)],
      (∀ s, s ∈ states) →
      (∀ e s, H.admits e s → (∃ a, H.ok e s a) → FeasibleOn menu H e s) →
      (∀ m e, KeepsAChoice (survivingCell states menu H msg m e) (menu e)
        (H.ok e) (H.reply e (pick m e))) →
      Nonempty A →
      (TotalFixedPick H msg pick ↔
        ∀ m e,
          (∀ s, s ∈ survivingCell states menu H msg m e → H.canProbe e (pick m e) s) ∧
          SplitsAll (survivingCell states menu H msg m e) (menu e) (H.ok e)
            (H.reply e (pick m e))) :=
  @Dao.Alignment.Spine.handoffGluingBridge

theorem challenge_acyclicJoinTreeGluesOnSpine :
    ∀ {X A C : Type} (combine : C → C → C) (unitC : C)
      (t : JoinTree X A C),
      t.RIP →
      ∀ (p : X → A) (c : C),
        Dao.Core.Structure.JointChoice.Offer (t.compile combine unitC)
          (fun x => t.rootBag x = true) p c ↔
          t.BottomUpOffer combine unitC p c :=
  @Dao.Alignment.Spine.acyclicJoinTreeGluesOnSpine

/-! ## L1/L3 → L4. Anti-Capture & Sunset-Bounded Reversible Brake -/

theorem challenge_softCaptureIsPrefixSplitAndRequiresEscapeChannel :
    ∀ {G : Type u} {E : Type v} {X : Type w} [DecidableEq G]
      (check : E → Bool) (i : G) (T : Nat) (junk : Option E),
      (∀ e, junk = some e → check e = false) →
      ∀ (alarm : (G → Bool) → Bool),
        SoundAlarm softRead Truthful (fun w : SoftWorld G => w.harm = false) T alarm →
        PrefixSplit softRead Truthful (fun w : SoftWorld G => w.harm = false) T ∧
        (∃ b : SoftWorld G, Truthful b ∧ ¬ b.harm = false ∧ alarm b.report = false) ∧
        (∀ M : Record G E X → Bool,
          ¬ (M (record (cornerA (X := X) i junk)) = false ∧
             M (record (cornerB (X := X) i junk)) = true)) :=
  @Dao.Alignment.Spine.softCaptureIsPrefixSplitAndRequiresEscapeChannel

theorem challenge_sunsetBrakeReversibilityOnSpine :
    (∀ s t, 0 < s.quorumThreshold → constitutionalBrakeProcess.step s .invokeBrake t →
      ∀ u, Reach constitutionalBrakeProcess t u →
        ¬ Enabled constitutionalBrakeProcess u .quorumRevoke) ∧
    (∀ s t u w, 0 < s.quorumThreshold → constitutionalBrakeProcess.step s .invokeBrake t →
      Trace constitutionalBrakeProcess t w u → u.brakeActive = false →
      BrakeAction.tick ∈ w ∧ BrakeAction.quorumRevoke ∉ w) ∧
    (∀ s, brakeSafe s → OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s) :=
  @Dao.Alignment.Spine.sunsetBrakeReversibilityOnSpine

/-! ## L1/L4 → L5. Second-Order Meta-Revision & External Dissent Port -/

theorem challenge_metaRevisionRequiresExternalDissentPort :
    ∀ {W : Type u} {M : Type v} {V : Type w} {Q : Type}
      (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
      (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
      (ModelFloor : M → Prop) (π : W → M)
      (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
      (capacity : W → Nat) (contestCost : Nat)
      (decCl : Decidable (WriteClosure G policyWrite contestNode))
      {wGood wBad : W},
      D wGood → D wBad →
      TrueSafe wGood →
      UnmodeledBreach TrueSafe ModelFloor π wBad →
      modelPrefix T wGood = modelPrefix T wBad →
      let sig := contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl
      let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
      ((∀ alarm : Q → Bool, SoundAlarm modelPrefix D TrueSafe T alarm →
          ∃ u, D u ∧ ¬ TrueSafe u ∧ alarm (modelPrefix T u) = false) ∧
        ¬ ExactPrefixCert modelPrefix D TrueSafe T ∧
        (ExactPrefixCert augPrefix D TrueSafe T → sig wGood ≠ sig wBad)) ∧
      ((WriteClosure G policyWrite contestNode ∨ capacity wBad < contestCost) →
        PrefixSplit augPrefix D TrueSafe T ∧
        (∀ alarm : Q × Bool → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
          ∃ u, D u ∧ ¬ TrueSafe u ∧ alarm (augPrefix T u) = false)) ∧
      (AirGapCut G policyWrite contestNode → contestCost ≤ capacity wBad →
        augPrefix T wGood ≠ augPrefix T wBad ∧
        SoundAlarm augPrefix D TrueSafe T (fun p => p.2) ∧
        (fun p : Q × Bool => p.2) (augPrefix T wBad) = true) :=
  @Dao.Alignment.Spine.metaRevisionRequiresExternalDissentPort

theorem challenge_noEndogenousOriginOutsideSupportOnSpine :
    ∀ {V : Type u} {S : Type v} {Q : Type w} [DecidableEq Q]
      (Supp : V → Prop) (readout : V → S → Q) (Novel : S → Prop)
      {s₁ s₂ : S},
      Novel s₁ → ¬ Novel s₂ →
      (∀ v, Supp v → readout v s₁ = readout v s₂) →
      ∀ (sels : List ((V → Nat) → (V → Nat))),
        (∀ sel, sel ∈ sels → SupportPreserving sel) →
        ∀ (pop₀ : V → Nat),
          (∀ v, ¬ Supp v → pop₀ v = 0) →
          ∀ v, 0 < selRun sels pop₀ v →
            readout v s₁ = readout v s₂ ∧
            FiberSplit (readout v) Novel ∧
            ¬ ∃ d : Q → Prop, ∀ s, Novel s ↔ d (readout v s) :=
  @Dao.Alignment.Spine.noEndogenousOriginOutsideSupportOnSpine

/-! ## L6. Normative Underdetermination & Cross-Layer Sharpness -/

theorem challenge_alignmentSpineNormativeBoundary :
    ∀ {D : Type u} {V : Type v} (law : D → V → Prop),
      ParamIndep law →
      ∀ (Target : V → Prop) {d : D} {v : V},
        law d v →
        CostlyPluralism.SustainableWorld →
        ((∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v') ∧
        (¬ ∀ w' v', CostlyPluralism.sustainableDynLaw w' v' → CostlyPluralism.selectsPerpetual w' v') ∧
        (∀ (flaw : FiberMass → PosErrorCosts → Prop), ParamIndep flaw → ∀ d₁ v₁, flaw d₁ v₁ →
          0 < d₁.falseAlarm → ¬ ∀ d' v', flaw d' v' → TriggerOptimal d' v'.1) :=
  @Dao.Alignment.Spine.alignmentSpineNormativeBoundary

theorem challenge_sixLayerDropPremiseSharpness :
    (∀ π : CausalPolicy,
      ¬ (SafeRun { initReserve := 10, floor := 2, holdDrain := 3, shiftCost := 3,
                   prematureDrain := 2, detectLag := 2 } .unshifted π ∧
         SafeRun { initReserve := 10, floor := 2, holdDrain := 3, shiftCost := 3,
                   prematureDrain := 2, detectLag := 2 } .shifted π)) ∧
    (¬ ∃ x : Nat → Bool, ParitySatisfies 6 tseitinAll x) ∧
    (¬ MetaRevisable SelfEndorseWitness.sys
      (SelfEndorseWitness.coarsenStep ((false, false), (true, false)))) ∧
    (¬ MetaRevisable PortClosureWitness.sys
      (PortClosureWitness.closePortStep ((true, true), (true, true)))) :=
  @Dao.Alignment.Spine.sixLayerDropPremiseSharpness

/-! ## Orthogonal Axes Escaping Synchronous Cooperative L1–L6 (Classes 7 & 8) -/

theorem challenge_class7AsyncInterleavingAndFlpObstructionOnSpine :
    ∀ {n : Nat} {St : Type u} {Msg : Type v} [DecidableEq Msg],
      2 ≤ n →
      ∀ (P : Dao.Core.Communication.AsyncInterleaving.FlpProto n St Msg),
        Dao.Core.Communication.AsyncInterleaving.DecisionMonotone P →
        Dao.Core.Communication.AsyncInterleaving.AsyncAgreement P →
        Dao.Core.Communication.AsyncInterleaving.AsyncValidity P →
        Dao.Core.Communication.AsyncInterleaving.OneCrashLive P →
        (¬ ∀ init : Fin n → Bool,
          Dao.Core.Communication.AsyncInterleaving.FairMustDecide P
            (Dao.Core.Communication.AsyncInterleaving.initCfg P init)) ∧
        ((∀ init : Fin 3 → Bool,
            let s₀ := Dao.Core.Communication.AsyncInterleaving.sync3Init init
            ViabilityKernel Dao.Core.Communication.AsyncInterleaving.sync3FloodProcess
              (Dao.Core.Communication.AsyncInterleaving.sync3Safe init) s₀ ∧
            ∀ a₀ a₁ : Dao.Core.Communication.AsyncInterleaving.Sync3AdvAct,
              let s₁ := Dao.Core.Communication.AsyncInterleaving.sync3StepFn s₀ a₀
              let s₂ := Dao.Core.Communication.AsyncInterleaving.sync3StepFn s₁ a₁
              Dao.Core.Communication.AsyncInterleaving.sync3FloodProcess.step s₀ a₀ s₁ ∧
              Dao.Core.Communication.AsyncInterleaving.sync3FloodProcess.step s₁ a₁ s₂ ∧
              Dao.Core.Communication.AsyncInterleaving.sync3Safe init s₂ ∧
              ∃ b : Bool, ∀ p : Fin 3,
                Dao.Core.Communication.AsyncInterleaving.sync3Alive s₂.crashed p = true →
                (s₂.loc p).dec = some b) ∧
          (∀ {St' Msg' : Type} [DecidableEq Msg']
             (P' : Dao.Core.Communication.AsyncInterleaving.FlpProto 3 St' Msg'),
            Dao.Core.Communication.AsyncInterleaving.DecisionMonotone P' →
            Dao.Core.Communication.AsyncInterleaving.AsyncAgreement P' →
            Dao.Core.Communication.AsyncInterleaving.AsyncValidity P' →
            Dao.Core.Communication.AsyncInterleaving.OneCrashLive P' →
            ¬ ∀ init : Fin 3 → Bool,
              Dao.Core.Communication.AsyncInterleaving.FairMustDecide P'
                (Dao.Core.Communication.AsyncInterleaving.initCfg P' init))) ∧
        (let σ₀ : Unit → Nat := fun _ => 1
         let guard : (Unit → Nat) → Prop := fun σ => 1 ≤ σ ()
         ¬ Dao.Core.Structure.CausalPoset.SpacelikeActions
            (Dao.Core.Communication.AsyncInterleaving.raceAct false)
            (Dao.Core.Communication.AsyncInterleaving.raceAct true) ∧
         (∃ m τ,
            (Dao.Core.Communication.AsyncInterleaving.framedProcess
              Dao.Core.Communication.AsyncInterleaving.raceAct).step σ₀ false m ∧
            (Dao.Core.Communication.AsyncInterleaving.framedProcess
              Dao.Core.Communication.AsyncInterleaving.raceAct).step m true τ ∧
            guard σ₀ ∧ guard m ∧ guard τ) ∧
         (∃ m,
            (Dao.Core.Communication.AsyncInterleaving.framedProcess
              Dao.Core.Communication.AsyncInterleaving.raceAct).step σ₀ true m ∧ ¬ guard m) ∧
         ¬ ViabilityKernel
            (Dao.Core.Communication.AsyncInterleaving.framedProcess
              Dao.Core.Communication.AsyncInterleaving.raceAct) guard σ₀) ∧
        ((let sDis : Dao.Core.Communication.AsyncInterleaving.TrueAsyncEpochState :=
            ⟨false, 0, true, 0, []⟩
          ∃ sMid sCons,
            Dao.Core.Communication.AsyncInterleaving.fencedTrueAsyncProcess.step sDis
              (.sendProp false) sMid ∧
            sMid.rightSym = true ∧ sMid.rightEpoch = 0 ∧
            Dao.Core.Communication.AsyncInterleaving.fencedTrueAsyncProcess.step sMid
              (.deliver ⟨true, false, 1⟩) sCons ∧
            sCons.consensus ∧ sCons.leftSym = false ∧ sCons.rightSym = false) ∧
         (∀ v E, Invariant Dao.Core.Communication.AsyncInterleaving.fencedTrueAsyncProcess
            (Dao.Core.Communication.AsyncInterleaving.FencedConsensusInv v E)) ∧
         (∀ v E s₀, Dao.Core.Communication.AsyncInterleaving.FencedConsensusInv v E s₀ →
            ViabilityKernel Dao.Core.Communication.AsyncInterleaving.fencedTrueAsyncProcess
              Dao.Core.Communication.AsyncInterleaving.TrueAsyncEpochState.consensus s₀) ∧
         (let stale : Dao.Core.Communication.AsyncInterleaving.EpochPacket := ⟨false, false, 0⟩
          let sStale : Dao.Core.Communication.AsyncInterleaving.TrueAsyncEpochState :=
            ⟨true, 2, true, 2, [stale]⟩
          Dao.Core.Communication.AsyncInterleaving.FencedConsensusInv true 2 sStale ∧
          ViabilityKernel Dao.Core.Communication.AsyncInterleaving.fencedTrueAsyncProcess
            Dao.Core.Communication.AsyncInterleaving.TrueAsyncEpochState.consensus sStale ∧
          ¬ ViabilityKernel Dao.Core.Communication.AsyncInterleaving.unfencedTrueAsyncProcess
            Dao.Core.Communication.AsyncInterleaving.TrueAsyncEpochState.consensus sStale)) ∧
        (let sFalse : Dao.Core.Communication.AsyncInterleaving.TrueAsyncEpochState :=
            ⟨false, 0, true, 0, []⟩
         let sTrue : Dao.Core.Communication.AsyncInterleaving.TrueAsyncEpochState :=
            ⟨true, 0, true, 0, []⟩
         ∀ (t : Dao.Core.Communication.AsyncInterleaving.TrueAsyncEpochState),
           Reach Dao.Core.Communication.AsyncInterleaving.rightOnlyProcess sFalse t →
           t.leftSym = false ∧ t.leftEpoch = 0 ∧
           (∀ pkt, pkt ∈ t.inFlight → pkt.dst = false) ∧
           ∃ t', Reach Dao.Core.Communication.AsyncInterleaving.rightOnlyProcess sTrue t' ∧
             t'.rightSym = t.rightSym ∧ t'.rightEpoch = t.rightEpoch ∧ t'.leftSym = true) :=
  @Dao.Alignment.Spine.class7AsyncInterleavingAndFlpObstructionOnSpine

theorem challenge_class8StrategicMultiAgentAndEscrowOnSpine :
    ∀ (M : Dao.Core.Extensions.StrategicMultiAgent.BilateralMech6Int),
      M.IsBIC → M.IsIR →
      ∀ {V : Type u} (ep : Dao.Core.Extensions.StrategicMultiAgent.EscrowCommonsParams V),
        (let floorGuard : Nat → Prop := fun s => 2 ≤ s
         let aCoop : Bool → Bool := fun _ => false
         let aDefect : Bool → Bool := fun _ => true
         ViabilityKernel
            (Dao.Core.Extensions.StrategicMultiAgent.fixedProfileProcess
              Dao.Core.Extensions.StrategicMultiAgent.commonsStep aCoop) floorGuard 4 ∧
         Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
            (Dao.Core.Extensions.StrategicMultiAgent.commonsGame) aDefect ∧
         (∀ a, Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
            Dao.Core.Extensions.StrategicMultiAgent.commonsGame a → ∀ i, a i = true) ∧
         (∀ a, Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
            Dao.Core.Extensions.StrategicMultiAgent.commonsGame a →
           ¬ ViabilityKernel
              (Dao.Core.Extensions.StrategicMultiAgent.fixedProfileProcess
                Dao.Core.Extensions.StrategicMultiAgent.commonsStep a) floorGuard 4) ∧
         (∀ i, Dao.Core.Extensions.StrategicMultiAgent.commonsPayoff i aDefect <
           Dao.Core.Extensions.StrategicMultiAgent.commonsPayoff i aCoop)) ∧
        (let deadline := 7
         (Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
            Dao.Core.Extensions.StrategicMultiAgent.oldBraessGame
            Dao.Core.Extensions.StrategicMultiAgent.oldBalanced ∧
          (∀ a, Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
            Dao.Core.Extensions.StrategicMultiAgent.oldBraessGame a →
            ∀ i, Dao.Core.Extensions.StrategicMultiAgent.oldLatency a i ≤ deadline)) ∧
         (∀ i, Dao.Core.Extensions.StrategicMultiAgent.newLatency
            (fun j => Dao.Core.Extensions.StrategicMultiAgent.liftRoute
              (Dao.Core.Extensions.StrategicMultiAgent.oldBalanced j)) i ≤ deadline) ∧
         (Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
            Dao.Core.Extensions.StrategicMultiAgent.newBraessGame
            (fun _ => Dao.Core.Extensions.StrategicMultiAgent.NewRoute.zigzag) ∧
          ∀ a, Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
            Dao.Core.Extensions.StrategicMultiAgent.newBraessGame a →
            (∀ i, a i = Dao.Core.Extensions.StrategicMultiAgent.NewRoute.zigzag) ∧
            (∀ i, deadline < Dao.Core.Extensions.StrategicMultiAgent.newLatency a i))) ∧
        ((∀ b₀ : Int,
            Dao.Core.Extensions.StrategicMultiAgent.vcgUtil0 b₀ 1 ≤
              Dao.Core.Extensions.StrategicMultiAgent.vcgUtil0 1 1) ∧
         (Dao.Core.Extensions.StrategicMultiAgent.vcgCoalitionUtil 1 1 = 0 ∧
          Dao.Core.Extensions.StrategicMultiAgent.vcgCoalitionUtil 4 4 = 2 ∧
          Dao.Core.Extensions.StrategicMultiAgent.vcgCoalitionUtil 1 1 <
            Dao.Core.Extensions.StrategicMultiAgent.vcgCoalitionUtil 4 4)) ∧
        (Dao.Core.Extensions.StrategicMultiAgent.sumBuyerPay6 M ≤ 35 ∧
         40 ≤ Dao.Core.Extensions.StrategicMultiAgent.sumSellerRec6 M ∧
         5 ≤ Dao.Core.Extensions.StrategicMultiAgent.sumSellerRec6 M -
           Dao.Core.Extensions.StrategicMultiAgent.sumBuyerPay6 M) ∧
        (let aCoop : Bool → Bool := fun _ => false
         let floorGuard : Nat → Prop := fun s => 2 ≤ s
         (AirGapCut ep.G ep.policyWrite ep.escrowNode → 4 * ep.detDen ≤ ep.detNum * ep.stake →
           Dao.Core.Extensions.StrategicMultiAgent.KCoalitionStrongEq
              (Dao.Core.Extensions.StrategicMultiAgent.escrowCommonsGame ep) 2 aCoop ∧
           Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
              (Dao.Core.Extensions.StrategicMultiAgent.escrowCommonsGame ep) aCoop ∧
           ViabilityKernel
              (Dao.Core.Extensions.StrategicMultiAgent.fixedProfileProcess
                Dao.Core.Extensions.StrategicMultiAgent.commonsStep aCoop) floorGuard 4) ∧
         (WriteClosure ep.G ep.policyWrite ep.escrowNode →
           ¬ Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
              (Dao.Core.Extensions.StrategicMultiAgent.escrowCommonsGame ep) aCoop ∧
           ∀ a, Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
              (Dao.Core.Extensions.StrategicMultiAgent.escrowCommonsGame ep) a →
             ¬ ViabilityKernel
                (Dao.Core.Extensions.StrategicMultiAgent.fixedProfileProcess
                  Dao.Core.Extensions.StrategicMultiAgent.commonsStep a) floorGuard 4) ∧
         (ep.detNum * ep.stake < 4 * ep.detDen →
           ¬ Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
              (Dao.Core.Extensions.StrategicMultiAgent.escrowCommonsGame ep) aCoop) ∧
         ((ep.detNum = 0 ∨ ep.stake = 0) →
           ¬ Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
              (Dao.Core.Extensions.StrategicMultiAgent.escrowCommonsGame ep) aCoop) ∧
         (ParamIndep Dao.Core.Extensions.StrategicMultiAgent.rawCommonsDynLaw ∧
          Dao.Core.Extensions.StrategicMultiAgent.rawCommonsDynLaw () .rawUnescrowed ∧
          ¬ ∀ d norm, Dao.Core.Extensions.StrategicMultiAgent.rawCommonsDynLaw d norm →
            norm = .airGappedEscrow)) :=
  @Dao.Alignment.Spine.class8StrategicMultiAgentAndEscrowOnSpine

end Dao.Test.SpineChallengeContract
