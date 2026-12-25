import Dao.Core.Structure.UnifiedDynamicsBus
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.BeliefFilter
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Core.Structure.CoveringAndGluing
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Structure.CausalCompression
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.ResponseDiagnosis
import Dao.Core.Kernel.FiniteReading

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Canonical Spine Morphism Bus (`Dao.Core.Structure.SpineBus`)

Strict `#[]` zero-axiom (`Init` + `Dao.Core.*` only; zero `sorryAx`, zero `propext`, zero
`Classical.choice`, zero `Quot.sound`, zero `.injEq` exemptions) Rank-0 spine unification module
extending `Dao.Core.Structure.UnifiedDynamicsBus` (`DynSys`, `DynHom`) without modifying any
existing pinned module.

Reuses existing bridges rather than duplicating them:
- `CoveringAndGluing.ziChannelsOfModular` and
  `CoveringAndGluing.ziWriteIsolatedIffModularWriteIsolated`;
- `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`;
- `OrderAndCycles.writeReachIffEdgeReach` and `OrderAndCycles.relClosureIffEqOrEdgeReach`;
- `Fixpoint.reachIffRelClosureStep` and `UnifiedDynamicsBus.monoidOrbitReachIff` /
  `DiscreteFlow.flowReachIffMonoidReach`;
- `OpenCarrierDynamics.nonConservativeExtensionBreaksOldViability` and
  `UnifiedDynamicsBus.dynHomDropGuardPullbackFailsViability` /
  `dynHomDropStepForwardFailsViability`.

**Main theorem.** `dynHomTransfersJointKernel`: let `f` be a `DynHom` from `D₁` to `D₂`. That is, it
maps steps to steps and observations to observations, and the guard holds at a state of `D₁`
whenever it holds at its image. The joint kernel of a system is the set of states from which every
path of steps and of jumps between states with one observation stays in the guard. If the image of
`s₀` lies in the joint kernel of `D₂`, then `s₀` lies in the joint kernel of `D₁`.

## What Is Proved Inside This Model

1. **`Unit.Triple` embedding & `JointKernel` lifting:**
   - `dynSysJointKernel`, `dynSysWithJumps`, `dynHomWithJumps`, and `dynHomTransfersJointKernel`
     (every `DynHom` lifts to `withJumps` using `obsComm` and pulls back `JointKernel`).
   - `tripleToDynSys`, `tripleBodyIffDynSysJointKernel` (connecting `Triple.body` to
     `Fixpoint.BestSound` over `stepRel ∨ DynSys.Ker`), `tripleBodyExactDynSysViabilityIff`,
     and `tripleBodyPullbackAlongDynHom`.
   - Sharpness witnesses: `tripleBodyDropCanStepWitness` (dead safe state in raw
     `ViabilityKernel` yet excluded from `Triple.body`) and
     `dynHomJointKernelDropObsCommWitness` (dropping `obsComm` breaks `dynHomTransfersJointKernel`).

2. **`BeliefFilter.ObsStep` embedding, `FiberLift` parity & belief-dynamics equivalence:**
   - `obsStepToDynSys`, `DynSysObsTrace`, `obsRunIffDynSysObsTrace`,
     `beliefAlongIffDynSysObsTrace`, `obsRunToDynSysReach`, and `viabilityImpliesObsRunSafe`.
   - `beliefDynSys`, `obsStepBeliefMatchesDynSys` (exact equivalence between
     `BeliefFilter.WinningBelief` and `ViabilityKernel` on `beliefDynSys`), and
     `dynHomPushesBeliefNext`.
   - `jointFiberLiftIffBeliefFiberLift` and `tripleAsWholeIffBeliefFiberLift` (aligning
     `JointKernel.FiberLift` with `BeliefFilter.FiberLift`).
   - Closed-loop belief winning and open-loop state `ViabilityKernel` are **incomparable**:
     `winningBeliefNotImpliesStateViabilityWitness` (winning does not give state viability), and
     conversely `stateViabilityNotImpliesWinningDeadStateWitness` (a safe dead state is viable, but
     no action is enabled there) and `stateViabilityNotImpliesWinningNoCommonActionWitness` (every
     state is live, but two compatible states share no enabled action).
   - `stateViabilityAdmissibleImpliesWinningBelief`: state viability does give a winning belief once
     the selector is admissible on the starting belief and on every belief that lies in the kernel
     and shares one observation (sufficient; not claimed necessary).

3. **`OpenCarrierDynamics.CarrierExpansion` morphism embeddings & sharpness:**
   - `carrierExpansionToDynHom` (forward `DynHom` from `(P₁, obs₁, G₁)` into `(P₂, obs₂, G₂)`
     using `e.stepPres`, observation commutation, and `GuardPullback`) and
     `carrierExpansionDynHomTransfersViability` (backward transfer `D₂ → D₁`).
   - `carrierRangeDynSys`, `carrierExpansionRangeToSourceDynHom` (reverse `DynHom` from the
     range-restricted expanded system back into `(P₁, obs₁, G₁)`, genuinely using `NoEscape`,
     `e.stepReflect`, retraction `ret`, observation commutation, and `GuardPush`),
     `carrierExpansionNoEscapePreservesViability` (minimal-hypothesis forward transfer `D₁ → D₂`,
     delegating to `OpenCarrierDynamics.conservativeExtensionPreservesViability` with zero
     retraction required), and `carrierExpansionNoEscapePreservesViabilityViaDynHom` (factoring
     forward transfer through `dynHomTransfersViability` when a retraction exists).
   - Sharpness countermodels (each satisfying all remaining hypotheses):
     - forward transfer `D₁ → D₂` (`carrierExpansionNoEscapePreservesViability`):
       `dropNoEscapeBreaksViabilityTransfer` and `dropGuardPushBreaksForwardTransfer`;
     - backward transfer `D₂ → D₁` (`carrierExpansionDynHomTransfersViability`):
       `dropGuardPullbackBreaksViabilityTransfer` and `dropStepForwardBreaksViabilityTransfer`.

4. **`SurgicalIntervention.ModularSystem` embedding & write-isolation unification:**
   - `modularSystemToDynSys` (actions `Option (Idx × Mech)` covering passive steps and allowed
     surgical overrides `I i m'`) and `modularDynSysPreservesChannel`.
   - `modularMapToDynHom` (a state map commuting with passive and allowed surgical steps, with
     observation commutation and guard pullback, is a `DynHom` between the two embeddings; both
     systems share `Idx`, `Mech`, `sys`, and `I`, and nothing is said about channels).
   - `ziWriteIsolatedImpliesPassiveIdAndModular` (under pointwise extensionality of `M.stepOf` and
     `∀ i, I₀ (sys i)`, `ZiWriteIsolated` implies both passive preservation and
     `ModularWriteIsolated` without assuming `hPassiveId`), paired with
     `modularWriteIsolatedNotZiWithoutPassivePres` (showing the converse strictly fails without
     passive preservation).
   - `ziCausalGraph`, `ziCausalClosureIffScope`, `ziWriteIsolatedIffAirGapPreserves`,
     `modularWriteIsolatedIffAirGapPreserves` (reusing
     `CoveringAndGluing.ziWriteIsolatedIffModularWriteIsolated` and
     `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`), and
     `airGapCutShieldsWriteClosureInterventions` (reusing
     `Observation.airgapCutPreservesExternalPassthrough` and `writeClosureClosed`).
   - Sharpness witnesses: `dropAirGapBreaksChannelIsolationWitness` and
     `dropTransitivityBreaksAirGapIffWitness` (minimal 3-channel non-transitive `causalScope`
     breaking both `ziCausalClosureIffScope` and `ziWriteIsolatedIffAirGapPreserves`).

5. **Reachability unification (closing the `SPINE-REVIEW.zh.md` §3.5 parallel-reachability gap):**
   - `relProcess` and `relClosureIffReachProcess` (any binary relation `Q` ↔ `Unfolding.Reach`).
   - `dynSysReachIffRelClosure`, `monoidReachIffRelClosure`.
   - Four-way unification on `DiscreteFlow`: `discreteFlowReachIffRelClosure`,
     `discreteFlowRelClosureIffMonoidReach`, `discreteFlowExistsIffReach`,
     `discreteFlowExistsIffRelClosure`.
   - `relClosureIffEqOrWriteReach` (composing `OrderAndCycles.relClosureIffEqOrEdgeReach` and
     `writeReachIffEdgeReach`), `eqOrWriteReachIffDynSysReach` (the same `Eq ∨ WriteReach` as
     `Reach` on a `DynSys` built from `G.edge`), `depReachIffEdgeReach`, `depReachIffWriteReach`,
     and sharpness witness `writeReachNotReflexiveWitness`.

6. **A three-level verdict order:** `CanonVerdict` with `allow ≤ openLocus ≤ obstruct`, its join
   (`canonVerdictJoinLeast`), and maps into it from six existing verdict types (`ofTriVerdict`,
   `ofMonitorVerdict`, `ofGluingOutcome`, `ofFiniteResponseReply`, `ofResponseDiagnosis`,
   `ofFiniteReadingAnswer`). These do not mention `DynSys` or `DynHom`.

7. **Quotient existence unification (`PassiveClosed`, `ModularSurgicalQuotient`, `IsCausalQuotient`, `DynHom`):**
   - `passiveClosedIffQuotientDynHom` (exact equivalence between `SurgicalIntervention.PassiveClosed`
     and existence of a quotient `DiscreteFlow` with a `DynHom`).
   - `reducedModularDynSys`, `modularQuotientDynHom`, and `modularSurgicalQuotientIffDynHom`
     (bridging `ModularSurgicalQuotient` / `surgicalQuotientExistsIff` into `DynHom`).
   - `isCausalQuotientIffSpineBundle` (bridging `CausalCompression.IsCausalQuotient` to
     `ExactSummary` + `PassiveClosed` + `ModularSurgicalQuotient`).
   - Sharpness witness `passiveClosedNotModularSurgicalQuotientWitness`.
   - Honest boundary: `NondetSerialSync.NoisyQuotientSyncedOn` lives in `Dao.Core.Communication`
     and is intentionally not imported here so the `Dao.Core` folder DAG stays acyclic.

8. **Remaining write-isolation unification (`ReadoutIsolated` & `NoEscape` ↔ `AirGapCut`):**
   - `airGapCutImpliesReadoutIsolated` and `modularWriteIsolatedAirGapImpliesReadoutIsolated`
     (bridging `AirGapCut` / `ZiWriteIsolated` / `ModularWriteIsolated` into
     `GroupFactorization.ReadoutIsolated` and `writeIsolatedShuTransfersLaw`).
   - `stepWriteGraph`, `inRange`, `noEscapeInducesRangeAirGapCut`, and `noEscapeIffRangeAirGapCut`
     (constructive `NoEscape` ↔ backward-closed complement `AirGapCut` on the forward step graph).
   - Sharpness witness `readoutIsolatedNotModularWriteIsolatedWitness`.
   - Honest boundary: `CausalPoset.FramedAction` and `MacroUnit.FramedWeb` are `extension` modules
     outside `Dao.Core.Spine` closure, and `SerialStream.outerFramesPreserved` lives in
     `Dao.Core.Communication`.

9. **Iteration operator unification (`DiscreteFlow.flow`, `QuasiMetric.iterMap`, `Unfolding.Run`, `Observation.paced`):**
   - `discreteFlowEqIterMap`, `iterMapReachIffDiscreteFlow`, `iterMapReachIffRelClosure`.
   - `discreteFlowToRun` and `runOfDiscreteFlowUnique`.
   - `pacedToClockedFlow`, `pacedEqClockedFlow`, `pacedConstTrueEqIterMap`,
     `pacedConstFalseEqIterMap`, and sharpness witness `nonConstPacedNotAutonomousFlowWitness`.

## What Is Not Stated on `DynSys` / `DynHom`

Sharing this module does not put a result on the bus. These statements mention neither `DynSys`
nor `DynHom`:
- **Write isolation:** `ziWriteIsolatedImpliesPassiveIdAndModular`, `ziCausalClosureIffScope`,
  `ziWriteIsolatedIffAirGapPreserves`, `modularWriteIsolatedIffAirGapPreserves`,
  `airGapCutShieldsWriteClosureInterventions`, and their three sharpness witnesses. Only
  `modularDynSysPreservesChannel` is stated on `DynSys`, with `ModularWriteIsolated` as a
  hypothesis; no theorem here transfers write isolation along a `DynHom`.
- **Reachability:** `relClosureIffReachProcess`, `monoidReachIffRelClosure`, the four
  `discreteFlow*` equivalences, `relClosureIffEqOrWriteReach`, `depReachIffEdgeReach`,
  `depReachIffWriteReach`, and `writeReachNotReflexiveWitness`. Only `dynSysReachIffRelClosure` and
  `eqOrWriteReachIffDynSysReach` are stated on `DynSys`.
- **Fiber lifting:** `jointFiberLiftIffBeliefFiberLift` and `tripleAsWholeIffBeliefFiberLift`.
- **Viability on bare `Process`:** `tripleBodyDropCanStepWitness`, `dropGuardPushBreaksForwardTransfer`,
  and the three `carrierExpansion*Viability*` transfer theorems (two of them are proved through
  `dynHomTransfersViability`; `carrierExpansionNoEscapePreservesViability` is not).

## Classical Mathematical Counterparts (Zero Fake Novelty)

All results are constructive (`#[]`-axiom) formalizations of standard mathematics over the
repository's existing `Dao.Core.*` interfaces:
- Transition-system morphisms, coalgebraic simulations, and bisimulation-style `withJumps`
  knowledge-and-time kernels (`DynSys`, `DynHom`, `BackwardSim`, `JointKernel`).
- Invariance kernels (every run stays, so not Aubin's viability kernel) and their transfer along
  forward/backward simulations
  (`ViabilityKernel`, `dynHomTransfersViability`, `carrierExpansionToDynHom`,
  `carrierExpansionRangeToSourceDynHom`).
- Belief-state (powerset/subset) construction and safety-game winning regions for partially
  observable transition systems (`ObsStep`, `beliefDynSys`, `WinningBelief`).
- Frame laws, noninterference, and graph cutsets / causal provenance shielding
  (`ModularWriteIsolated`, `ZiWriteIsolated`, `AirGapCut`).
- Reflexive-transitive closure vs. positive-length transitive closure and monoid/cyclic flow
  orbits (`Unfolding.Reach`, `Fixpoint.relClosure`, `MonoidReach`, `DiscreteFlow`, `WriteReach`,
  `EdgeReach`, `DepReach`).

## Scope & Honesty (`DE-30`)

This module proves internal structural equivalences and minimal finite countermodels between
abstract `Dao.Core.*` interfaces. It does **not** prove:
- that any empirical system, physical dynamics, or software artifact satisfies `DynHom`,
  `NoEscape`, `GuardPullback`, `ModularWriteIsolated`, `ZiWriteIsolated`, or `AirGapCut` (`验 ⊭`);
- which guards, channels, observations, or normative priorities should be adopted (`独 ⊭`).
-/

namespace Dao.Core.Structure.SpineBus

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.BeliefFilter
open Dao.Core.Structure.UnifiedDynamicsBus
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Core.Structure.SurgicalIntervention
open Dao.Core.Structure.ZiOperator
open Dao.Core.Structure.CoveringAndGluing
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Structure.SelfReferenceBoundary
open Dao.Core.Structure.TransformDynamicsBridge
open Dao.Core.Structure.CausalCompression
open Dao.Core.Dissipation.QuasiMetric

universe u v w x z q u' v' w' x'

/-! ## 1. `Unit.Triple` Embedding & `JointKernel` Lifting Along `DynHom` -/

/-- Joint observation-and-dynamics viability kernel of a `DynSys`. -/
def dynSysJointKernel {S : Type u} {A : Type v} {O : Type w}
    (D : DynSys S A O) : S → Prop :=
  JointKernel D.proc D.obs D.guard

/-- Augment a `DynSys` with silent fibre-jump transitions (`JointKernel.withJumps`). -/
def dynSysWithJumps {S : Type u} {A : Type v} {O : Type w}
    (D : DynSys S A O) : DynSys S (Option A) O where
  proc := withJumps D.proc D.obs
  obs := D.obs
  guard := D.guard

/-- Every `DynHom` lifts canonically to a `DynHom` between the `withJumps` systems:
`stepForward` handles labelled steps and `obsComm` handles fibre jumps. -/
def dynHomWithJumps
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂) : DynHom (dynSysWithJumps D₁) (dynSysWithJumps D₂) where
  onState := f.onState
  onObs := f.onObs
  stepForward s o t hStep := match o with
    | some a =>
      let ⟨b, hb⟩ := f.stepForward s a t hStep
      ⟨some b, hb⟩
    | none =>
      ⟨none, (f.obsComm s).symm.trans ((congrArg f.onObs hStep).trans (f.obsComm t))⟩
  obsComm := f.obsComm
  guardPull := f.guardPull

/-- Backward transfer of `JointKernel` along any `DynHom`, via `dynHomWithJumps` and
`UnifiedDynamicsBus.dynHomTransfersViability`. -/
theorem dynHomTransfersJointKernel
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂) {s₀ : S₁}
    (hJ₂ : dynSysJointKernel D₂ (f.onState s₀)) :
    dynSysJointKernel D₁ s₀ :=
  dynHomTransfersViability (dynHomWithJumps f) hJ₂

/-- Canonical embedding of `Dao.Core.Kernel.Unit.Triple` into `UnifiedDynamicsBus.DynSys`,
carrying `T.liveGuard` (`T.guard ∧ CanStep T.proc`) as the `DynSys` guard so viability matches
`Triple.body`. -/
def tripleToDynSys {S : Type u} {A : Type v} {O : Type w}
    (T : Dao.Core.Kernel.Unit.Triple S A O) : DynSys S A O where
  proc := T.proc
  obs := T.window
  guard := T.liveGuard

/-- **`tripleBodyIffDynSysJointKernel` (`0`-ax):**
`T.body s` coincides exactly with `Fixpoint.BestSound` over the union of `(tripleToDynSys T)`'s
step relation and observation kernel `(tripleToDynSys T).Ker`. -/
theorem tripleBodyIffDynSysJointKernel {S : Type u} {A : Type v} {O : Type w}
    (T : Dao.Core.Kernel.Unit.Triple S A O) (s : S) :
    T.body s ↔
      BestSound (fun a b => stepRel (tripleToDynSys T).proc a b ∨ (tripleToDynSys T).Ker a b)
        (tripleToDynSys T).guard s :=
  jointKernelIffBestSound T.proc T.window T.liveGuard s

/-- `Triple.body` coincides with the raw `ViabilityKernel` of `tripleToDynSys T` at every state
iff that `ViabilityKernel` is closed under `(tripleToDynSys T).Ker`. -/
theorem tripleBodyExactDynSysViabilityIff {S : Type u} {A : Type v} {O : Type w}
    (T : Dao.Core.Kernel.Unit.Triple S A O) :
    (∀ s, ViabilityKernel (tripleToDynSys T).proc (tripleToDynSys T).guard s ↔ T.body s) ↔
      Closed (tripleToDynSys T).Ker
        (ViabilityKernel (tripleToDynSys T).proc (tripleToDynSys T).guard) :=
  ⟨fun h => (jointKernelExactIff T.proc T.window T.liveGuard).mp (fun s hs => (h s).mp hs),
   fun hCl s =>
     ⟨(jointKernelExactIff T.proc T.window T.liveGuard).mpr hCl s,
      jointKernelSubKernel T.proc T.window T.liveGuard s⟩⟩

/-- Pulling back `Triple.body` along any `DynHom` between embedded triples. -/
theorem tripleBodyPullbackAlongDynHom
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {T₁ : Dao.Core.Kernel.Unit.Triple S₁ A₁ O₁}
    {T₂ : Dao.Core.Kernel.Unit.Triple S₂ A₂ O₂}
    (f : DynHom (tripleToDynSys T₁) (tripleToDynSys T₂)) {s₀ : S₁}
    (hB₂ : T₂.body (f.onState s₀)) :
    T₁.body s₀ :=
  dynHomTransfersJointKernel f hB₂

/-- Sharpness witness: dropping `CanStep` from `T.liveGuard` admits a deadlocked state in raw
`ViabilityKernel T.proc T.guard` that is excluded from `T.body` (`tripleToDynSys`). -/
theorem tripleBodyDropCanStepWitness :
    let T : Dao.Core.Kernel.Unit.Triple Unit Unit Unit :=
      ⟨⟨fun _ _ _ => False⟩, id, fun _ => True⟩
    ViabilityKernel T.proc T.guard () ∧
    ¬ T.body () := by
  intro T
  exact ⟨fun _ _ => trivial,
    fun hB =>
      match (T.bodyCert.1.within () hB).2 with
      | ⟨_, _, hStep⟩ => hStep⟩

/-- Sharpness witness: dropping `obsComm` breaks `dynHomTransfersJointKernel` even when
`stepForward`, `guardPull`, `GuardPush`, `embInj`, and `NoEscape` all hold. -/
theorem dynHomJointKernelDropObsCommWitness :
    let D₁ : DynSys Bool Unit Unit := ⟨⟨fun _ _ _ => False⟩, fun _ => (), fun s => s = true⟩
    let D₂ : DynSys Bool Unit Bool := ⟨⟨fun _ _ _ => False⟩, id, fun s => s = true⟩
    (∀ x y : Bool, id x = id y → x = y) ∧
    (∀ s a t₂, D₂.proc.step (id s) a t₂ → ∃ t₁, t₂ = id t₁) ∧
    StepForward D₁.proc D₂.proc id ∧
    (∀ s, D₂.guard (id s) → D₁.guard s) ∧
    (∀ s, D₁.guard s → D₂.guard (id s)) ∧
    (¬ ∃ onObs : Unit → Bool, ∀ s, onObs (D₁.obs s) = D₂.obs (id s)) ∧
    dynSysJointKernel D₂ (id true) ∧
    ¬ dynSysJointKernel D₁ true := by
  refine ⟨fun _ _ h => h, fun _ _ t₂ _ => ⟨t₂, rfl⟩,
    fun _ _ _ h => False.elim h, fun _ h => h, fun _ h => h, ?_, ?_, ?_⟩
  · rintro ⟨onObs, hComm⟩
    exact Bool.noConfusion ((hComm true).symm.trans (hComm false))
  · have hCl : Closed (fun a b : Bool => id a = id b) (fun s : Bool => s = true) :=
      fun _ hs _ hEq => hEq.symm.trans hs
    exact jointKernelLargest ⟨fun _ h => h, fun _ _ _ h => False.elim h⟩ hCl true rfl
  · intro hJ
    have hJump : (withJumps (⟨fun _ _ _ => False⟩ : Process Bool Unit) (fun _ : Bool => ())).step
        true none false := rfl
    exact Bool.noConfusion (hJ false (Reach.ofStep hJump) : false = true)

/-! ## 2. `BeliefFilter.ObsStep` Embedding, `FiberLift` Parity & Belief-Dynamics Equivalence -/

/-- Canonical embedding of `BeliefFilter.ObsStep` into `UnifiedDynamicsBus.DynSys` with an
explicit safety predicate `guard`. -/
def obsStepToDynSys {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (guard : S → Prop) : DynSys S A O where
  proc := G.toProcess
  obs := G.obs
  guard := guard

/-- Policy-guided execution relation phrased purely in terms of a `DynSys`'s `proc` and `obs`. -/
inductive DynSysObsTrace {S : Type u} {A : Type v} {O : Type w}
    (D : DynSys S A O) (B₀ : BeliefSet S) (π : ObsPolicy O A) :
    List O → S → Prop where
  | init {s₀ : S} : B₀ s₀ → DynSysObsTrace D B₀ π [] s₀
  | step {hist : List O} {s s' : S} :
      DynSysObsTrace D B₀ π hist s → D.proc.step s (π hist) s' →
      DynSysObsTrace D B₀ π (hist ++ [D.obs s']) s'

/-- `ObsRun` on `G` coincides with `DynSysObsTrace` on `obsStepToDynSys G guard`. -/
theorem obsRunIffDynSysObsTrace {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (guard : S → Prop) (B₀ : BeliefSet S) (π : ObsPolicy O A)
    (hist : List O) (s : S) :
    ObsRun G B₀ π hist s ↔ DynSysObsTrace (obsStepToDynSys G guard) B₀ π hist s :=
  ⟨fun hRun => by
    induction hRun with
    | init hs₀ => exact .init hs₀
    | step _ hStep ih => exact .step ih hStep,
   fun hTr => by
    induction hTr with
    | init hs₀ => exact .init hs₀
    | step _ hStep ih => exact .step ih hStep⟩

/-- Exact run semantics of `BeliefFilter.beliefAlong` via `obsStepToDynSys`. -/
theorem beliefAlongIffDynSysObsTrace {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (guard : S → Prop) (B₀ : BeliefSet S) (π : ObsPolicy O A)
    (hist : List O) (s : S) :
    beliefAlong G B₀ π hist s ↔ DynSysObsTrace (obsStepToDynSys G guard) B₀ π hist s :=
  (memBeliefAlongIffObsRun G B₀ π hist s).trans
    (obsRunIffDynSysObsTrace G guard B₀ π hist s)

/-- Every `ObsRun` induces a finite `Unfolding.Reach` path inside `(obsStepToDynSys G guard).proc`
from some initial state in `B₀`. -/
theorem obsRunToDynSysReach {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (guard : S → Prop) (B₀ : BeliefSet S) (π : ObsPolicy O A)
    {hist : List O} {s : S} (hRun : ObsRun G B₀ π hist s) :
    ∃ s₀, B₀ s₀ ∧ Reach (obsStepToDynSys G guard).proc s₀ s := by
  induction hRun with
  | init hs₀ => exact ⟨_, hs₀, Reach.refl _ _⟩
  | step _ hStep ih =>
    obtain ⟨s₀, hs₀, hR⟩ := ih
    exact ⟨s₀, hs₀, Reach.trans hR (Reach.ofStep hStep)⟩

/-- If every initial state in `B₀` lies in `ViabilityKernel (obsStepToDynSys G guard)`, then every
state reachable under any observation-history policy `π` satisfies `guard`. -/
theorem viabilityImpliesObsRunSafe {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (guard : S → Prop) (B₀ : BeliefSet S) (π : ObsPolicy O A)
    (hKern : ∀ s₀, B₀ s₀ →
      ViabilityKernel (obsStepToDynSys G guard).proc (obsStepToDynSys G guard).guard s₀)
    {hist : List O} {s : S} (hRun : ObsRun G B₀ π hist s) :
    guard s := by
  obtain ⟨s₀, hs₀, hR⟩ := obsRunToDynSysReach G guard B₀ π hRun
  exact hKern s₀ hs₀ s hR

/-- Lift an `ObsStep` with safety predicate `safe` and explicit belief selector `sel` into a
belief-space `DynSys` whose transitions are nonempty `beliefNext` updates. -/
def beliefDynSys {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A) :
    DynSys (BeliefSet S) O Unit where
  proc := ⟨fun B o B' =>
    NonemptyBelief (beliefNext G B (sel B) o) ∧ B' = beliefNext G B (sel B) o⟩
  obs := fun _ => ()
  guard := fun B => (∀ s, B s → safe s) ∧ AdmissibleAct G B (sel B)

/-- **`obsStepBeliefMatchesDynSys` (`0`-ax):**
for any `ObsStep`, safety predicate `safe`, explicit belief selector `sel`, and initial belief
`B₀`, `BeliefFilter.WinningBelief` coincides exactly with the `ViabilityKernel` of `beliefDynSys`
(and hence with `BeliefFilter.GuardPreserving` for `obsPolicyFromBelief`). -/
theorem obsStepBeliefMatchesDynSys {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A)
    (B₀ : BeliefSet S) :
    WinningBelief G safe sel B₀ ↔
      ViabilityKernel (beliefDynSys G safe sel).proc (beliefDynSys G safe sel).guard B₀ := by
  refine Iff.trans ?_ kernelIffGfp.symm
  constructor
  · rintro ⟨K, hPost, hB₀⟩
    refine ⟨K, ?_, hB₀⟩
    intro B hKB
    obtain ⟨hSafe, hAdm, hNext⟩ := hPost B hKB
    refine ⟨⟨hSafe, hAdm⟩, ?_⟩
    rintro B' ⟨o, hNe, hEq⟩
    exact Eq.subst (motive := K) hEq.symm (hNext o hNe)
  · rintro ⟨K, hPost, hB₀⟩
    refine ⟨K, ?_, hB₀⟩
    intro B hKB
    obtain ⟨⟨hSafe, hAdm⟩, hNext⟩ := hPost B hKB
    exact ⟨hSafe, hAdm, fun o hNe => hNext (beliefNext G B (sel B) o) ⟨o, hNe, rfl⟩⟩

/-- Every `DynHom` between embedded `ObsStep` systems pushes `beliefNext` forward along
`(f.onState, f.onObs)`. -/
theorem dynHomPushesBeliefNext
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {G₁ : ObsStep S₁ A₁ O₁} {G₂ : ObsStep S₂ A₂ O₂}
    {g₁ : S₁ → Prop} {g₂ : S₂ → Prop}
    (f : DynHom (obsStepToDynSys G₁ g₁) (obsStepToDynSys G₂ g₂))
    {B₁ : BeliefSet S₁} {a : A₁} {o : O₁} {s' : S₁}
    (hMem : beliefNext G₁ B₁ a o s') :
    ∃ b : A₂,
      beliefNext G₂ (fun y => ∃ x, B₁ x ∧ f.onState x = y) b (f.onObs o) (f.onState s') := by
  obtain ⟨hObs, s, hB, hStep⟩ := hMem
  obtain ⟨b, hStep₂⟩ := f.stepForward s a s' hStep
  have hObs₂ : G₂.obs (f.onState s') = f.onObs o :=
    (f.obsComm s').symm.trans (congrArg f.onObs hObs)
  exact ⟨b, hObs₂, f.onState s, ⟨s, hB, rfl⟩, hStep₂⟩

/-- Exact alignment between `JointKernel.FiberLift` (action-indexed) and
`BeliefFilter.FiberLift` (single-relation). -/
theorem jointFiberLiftIffBeliefFiberLift {S : Type u} {A : Type v} {O : Type w}
    (P : Process S A) (q : S → O) :
    Dao.Core.Kernel.JointKernel.FiberLift P q ↔
      ∀ a : A, Dao.Core.Kernel.BeliefFilter.FiberLift (fun s t => P.step s a t) q :=
  ⟨fun hJ a s₁ s₂ t₁ hEq hStep =>
     match hJ s₂ s₁ hEq.symm a t₁ hStep with
     | ⟨t₂, hStep₂, hEq₂⟩ => ⟨t₂, hStep₂, hEq₂.symm⟩,
   fun hB s t hEq a t' hStep =>
     match hB a t s t' hEq.symm hStep with
     | ⟨s', hStep', hEq'⟩ => ⟨s', hStep', hEq'.symm⟩⟩

/-- `Unit.Triple.AsWhole` coincides with per-action `BeliefFilter.FiberLift`. -/
theorem tripleAsWholeIffBeliefFiberLift {S : Type u} {A : Type v} {O : Type w}
    (T : Dao.Core.Kernel.Unit.Triple S A O) :
    T.AsWhole ↔
      ∀ a : A, Dao.Core.Kernel.BeliefFilter.FiberLift (fun s t => T.proc.step s a t) T.window :=
  jointFiberLiftIffBeliefFiberLift T.proc T.window

/-- Sharpness witness separating closed-loop belief viability (`WinningBelief` / `beliefDynSys`)
from open-loop state invariance (`ViabilityKernel (obsStepToDynSys G safe)`):
when action `true` stays safe and action `false` steps to unsafe `false`, the constant selector
`sel _ := true` wins `WinningBelief` at `{true}` even though `true` is NOT in the uncontrolled
`ViabilityKernel`. -/
theorem winningBeliefNotImpliesStateViabilityWitness :
    let G : ObsStep Bool Bool Unit :=
      ⟨fun s a t => (a = true ∧ t = s) ∨ (a = false ∧ t = false), fun _ => ()⟩
    let safe : Bool → Prop := fun s => s = true
    let sel : ExplicitBeliefPolicy Bool Bool := fun _ => true
    WinningBelief G safe sel (fun s => s = true) ∧
    ViabilityKernel (beliefDynSys G safe sel).proc (beliefDynSys G safe sel).guard
      (fun s => s = true) ∧
    ¬ ViabilityKernel (obsStepToDynSys G safe).proc (obsStepToDynSys G safe).guard true := by
  intro G safe sel
  have hWin : WinningBelief G safe sel (fun s => s = true) := by
    refine ⟨fun B => ∀ s, B s → s = true, ?_, fun _ h => h⟩
    intro B hB
    refine ⟨hB, fun s hs => ⟨s, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro _ _ s' ⟨_, s, hs, hStep⟩
    cases hStep with
    | inl hKeep => exact hKeep.2.trans (hB s hs)
    | inr hBad => exact Bool.noConfusion hBad.1
  refine ⟨hWin, (obsStepBeliefMatchesDynSys G safe sel (fun s => s = true)).mp hWin, ?_⟩
  intro hK
  exact Bool.noConfusion (hK false (Reach.ofStep (a := false) (Or.inr ⟨rfl, rfl⟩)) : false = true)

/-- Converse separation 1 — a safe dead state: with no transitions at all, `()` lies in the
open-loop `ViabilityKernel` (every reachable state is safe), yet no selector wins on `{()}`,
because `WinningBelief` also requires the chosen action to be enabled at every state of the
belief. -/
theorem stateViabilityNotImpliesWinningDeadStateWitness :
    let G : ObsStep Unit Unit Unit := ⟨fun _ _ _ => False, fun _ => ()⟩
    let safe : Unit → Prop := fun _ => True
    ViabilityKernel (obsStepToDynSys G safe).proc (obsStepToDynSys G safe).guard () ∧
    ∀ sel : ExplicitBeliefPolicy Unit Unit, ¬ WinningBelief G safe sel (fun s => s = ()) :=
  ⟨fun _ _ => trivial,
   fun _ hWin => (winningBeliefAdmissible hWin () rfl).elim fun _ hStep => hStep⟩

/-- Converse separation 2 — no common enabled action: state `s` enables only action `s`, so every
state has a successor and lies in the `ViabilityKernel` of "some step is enabled", yet no selector
wins on the full (observationally indistinguishable) belief. Requiring every state to be live
therefore does not repair the converse. -/
theorem stateViabilityNotImpliesWinningNoCommonActionWitness :
    let G : ObsStep Bool Bool Unit := ⟨fun s a t => a = s ∧ t = s, fun _ => ()⟩
    let safe : Bool → Prop := fun s => ∃ a t, G.step s a t
    (∀ s, ViabilityKernel (obsStepToDynSys G safe).proc (obsStepToDynSys G safe).guard s) ∧
    ∀ sel : ExplicitBeliefPolicy Bool Bool, ¬ WinningBelief G safe sel (fun _ => True) := by
  intro G safe
  refine ⟨fun _ t _ => ⟨t, t, rfl, rfl⟩, fun sel hWin => ?_⟩
  obtain ⟨_, hTrue, _⟩ := winningBeliefAdmissible hWin true trivial
  obtain ⟨_, hFalse, _⟩ := winningBeliefAdmissible hWin false trivial
  exact Bool.noConfusion (hTrue.symm.trans hFalse)

/-- The implication from open-loop to closed-loop that does hold: if every state of `B₀` lies in
the `ViabilityKernel`, and `sel` is admissible on `B₀` and on every belief that lies in that kernel
and shares one observation, then `sel` wins from `B₀`. States with different observations may need
different actions, so the selector may depend on what is observed. Admissibility is what both
converse witnesses lack; it is sufficient and is not claimed to be necessary, since a run need not
reach every such belief. -/
theorem stateViabilityAdmissibleImpliesWinningBelief
    {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A) (B₀ : BeliefSet S)
    (hKern : ∀ s, B₀ s →
      ViabilityKernel (obsStepToDynSys G safe).proc (obsStepToDynSys G safe).guard s)
    (hAdm₀ : AdmissibleAct G B₀ (sel B₀))
    (hAdm : ∀ (B : BeliefSet S) (o : O), (∀ s, B s → G.obs s = o) →
      (∀ s, B s →
        ViabilityKernel (obsStepToDynSys G safe).proc (obsStepToDynSys G safe).guard s) →
      AdmissibleAct G B (sel B)) :
    WinningBelief G safe sel B₀ := by
  refine ⟨fun B => (∀ s, B s →
    ViabilityKernel (obsStepToDynSys G safe).proc (obsStepToDynSys G safe).guard s) ∧
    AdmissibleAct G B (sel B), ?_, hKern, hAdm₀⟩
  intro B hB
  refine ⟨fun s hs => hB.1 s hs s (Reach.refl _ s), hB.2, fun o _ => ?_⟩
  have hNext : ∀ s', beliefNext G B (sel B) o s' →
      ViabilityKernel (obsStepToDynSys G safe).proc (obsStepToDynSys G safe).guard s' := by
    rintro s' ⟨_, s, hs, hStep⟩ t hR
    exact hB.1 s hs t (Reach.trans (Reach.ofStep (a := sel B) hStep) hR)
  exact ⟨hNext, hAdm _ o (fun _ h => h.1) hNext⟩

/-! ## 3. `OpenCarrierDynamics.CarrierExpansion` Embeddings & Sharpness -/

/-- Canonical forward `DynHom` induced by any `CarrierExpansion` with observation commutation
and `GuardPullback` (transfers `ViabilityKernel` backward from `P₂` to `P₁`). -/
def carrierExpansionToDynHom
    {S₁ : Type u} {S₂ : Type v} {A : Type w} {O₁ : Type u'} {O₂ : Type v'}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    (obs₁ : S₁ → O₁) (obs₂ : S₂ → O₂) (onObs : O₁ → O₂)
    (G₁ : S₁ → Prop) (G₂ : S₂ → Prop)
    (hObs : ∀ s, onObs (obs₁ s) = obs₂ (e.emb s))
    (hPull : GuardPullback e.emb G₁ G₂) :
    DynHom (dynSysOfProcess P₁ obs₁ G₁) (dynSysOfProcess P₂ obs₂ G₂) where
  onState := e.emb
  onObs := onObs
  stepForward s a t hStep := ⟨a, e.stepPres s a t hStep⟩
  obsComm := hObs
  guardPull := hPull

/-- Backward viability transfer along `carrierExpansionToDynHom`, recovering
`OpenCarrierDynamics.expansionReflectsViability` through `UnifiedDynamicsBus.dynHomTransfersViability`. -/
theorem carrierExpansionDynHomTransfersViability
    {S₁ : Type u} {S₂ : Type v} {A : Type w} {O₁ : Type u'} {O₂ : Type v'}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    (obs₁ : S₁ → O₁) (obs₂ : S₂ → O₂) (onObs : O₁ → O₂)
    (G₁ : S₁ → Prop) (G₂ : S₂ → Prop)
    (hObs : ∀ s, onObs (obs₁ s) = obs₂ (e.emb s))
    (hPull : GuardPullback e.emb G₁ G₂)
    {s₀ : S₁} (hKern₂ : ViabilityKernel P₂ G₂ (e.emb s₀)) :
    ViabilityKernel P₁ G₁ s₀ :=
  dynHomTransfersViability (carrierExpansionToDynHom e obs₁ obs₂ onObs G₁ G₂ hObs hPull) hKern₂

/-- Restriction of the target `P₂` to transitions starting inside `range e.emb`, with guard
enforced on states in `range e.emb`. -/
def carrierRangeDynSys
    {S₁ : Type u} {S₂ : Type v} {A : Type w} {O₂ : Type v'}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂) (obs₂ : S₂ → O₂) (G₂ : S₂ → Prop) :
    DynSys S₂ A O₂ where
  proc := ⟨fun s₂ a t₂ => (∃ s₁, s₂ = e.emb s₁) ∧ P₂.step s₂ a t₂⟩
  obs := obs₂
  guard := fun s₂ => (∃ s₁, s₂ = e.emb s₁) → G₂ s₂

/-- Canonical **reverse** `DynHom` from `carrierRangeDynSys` back into `dynSysOfProcess P₁ obs₁ G₁`:
`NoEscape` is strictly used in `stepForward` (paired with `e.stepReflect` and retraction `ret`),
while `GuardPush` supplies `guardPull` in this reverse direction. -/
def carrierExpansionRangeToSourceDynHom
    {S₁ : Type u} {S₂ : Type v} {A : Type w} {O₁ : Type u'} {O₂ : Type v'}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    (hNoEsc : NoEscape e)
    (ret : S₂ → S₁) (hRet : ∀ s, ret (e.emb s) = s)
    (obs₁ : S₁ → O₁) (obs₂ : S₂ → O₂) (onObsRev : O₂ → O₁)
    (G₁ : S₁ → Prop) (G₂ : S₂ → Prop)
    (hObsRev : ∀ s₂, onObsRev (obs₂ s₂) = obs₁ (ret s₂))
    (hPush : GuardPush e.emb G₁ G₂) :
    DynHom (carrierRangeDynSys e obs₂ G₂) (dynSysOfProcess P₁ obs₁ G₁) where
  onState := ret
  onObs := onObsRev
  stepForward s₂ a t₂ hStep := by
    obtain ⟨⟨s₁, hS₁⟩, hP₂⟩ := hStep
    have hP₂' : P₂.step (e.emb s₁) a t₂ :=
      Eq.subst (motive := fun u => P₂.step u a t₂) hS₁ hP₂
    obtain ⟨t₁, hStep₁, hT₁⟩ := stepLiftOfNoEscape hNoEsc s₁ a t₂ hP₂'
    refine ⟨a, ?_⟩
    have hRs : ret s₂ = s₁ := (congrArg ret hS₁).trans (hRet s₁)
    have hRt : ret t₂ = t₁ := (congrArg ret hT₁.symm).trans (hRet t₁)
    exact Eq.subst (motive := fun u => P₁.step u a (ret t₂)) hRs.symm
      (Eq.subst (motive := fun v => P₁.step s₁ a v) hRt.symm hStep₁)
  obsComm := hObsRev
  guardPull s₂ hG₁ hInRange := by
    obtain ⟨s₁, hS₁⟩ := hInRange
    have hRs : ret s₂ = s₁ := (congrArg ret hS₁).trans (hRet s₁)
    have hG₁s : G₁ s₁ := Eq.subst (motive := G₁) hRs hG₁
    exact Eq.subst (motive := G₂) hS₁.symm (hPush s₁ hG₁s)

/-- Minimal-hypothesis forward viability transfer under `NoEscape` and `GuardPush`:
delegates directly to `OpenCarrierDynamics.conservativeExtensionPreservesViability` with zero
retraction or observation hypotheses required. -/
theorem carrierExpansionNoEscapePreservesViability
    {S₁ : Type u} {S₂ : Type v} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    (hNoEsc : NoEscape e)
    {G₁ : S₁ → Prop} {G₂ : S₂ → Prop}
    (hPush : GuardPush e.emb G₁ G₂)
    {s₀ : S₁} (hKern₁ : ViabilityKernel P₁ G₁ s₀) :
    ViabilityKernel P₂ G₂ (e.emb s₀) :=
  conservativeExtensionPreservesViability hNoEsc hPush hKern₁

/-- Factorization of forward viability transfer through `dynHomTransfersViability` on
`carrierExpansionRangeToSourceDynHom`, available whenever a retraction `ret` exists. -/
theorem carrierExpansionNoEscapePreservesViabilityViaDynHom
    {S₁ : Type u} {S₂ : Type v} {A : Type w} {O₁ : Type u'} {O₂ : Type v'}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    (hNoEsc : NoEscape e)
    (ret : S₂ → S₁) (hRet : ∀ s, ret (e.emb s) = s)
    (obs₁ : S₁ → O₁) (obs₂ : S₂ → O₂) (onObsRev : O₂ → O₁)
    (G₁ : S₁ → Prop) (G₂ : S₂ → Prop)
    (hObsRev : ∀ s₂, onObsRev (obs₂ s₂) = obs₁ (ret s₂))
    (hPush : GuardPush e.emb G₁ G₂)
    {s₀ : S₁} (hKern₁ : ViabilityKernel P₁ G₁ s₀) :
    ViabilityKernel P₂ G₂ (e.emb s₀) := by
  have hKernRange : ViabilityKernel (carrierRangeDynSys e obs₂ G₂).proc
      (carrierRangeDynSys e obs₂ G₂).guard (e.emb s₀) :=
    dynHomTransfersViability
      (carrierExpansionRangeToSourceDynHom e hNoEsc ret hRet obs₁ obs₂ onObsRev G₁ G₂ hObsRev hPush)
      (Eq.subst (motive := ViabilityKernel P₁ G₁) (hRet s₀).symm hKern₁)
  intro t₂ hReach₂
  obtain ⟨t₁, hR₁, hEq⟩ := conservativeExtensionReachInImage hNoEsc hReach₂
  have hInv : Invariant P₁ (fun x =>
      Reach (carrierRangeDynSys e obs₂ G₂).proc (e.emb s₀) (e.emb x)) :=
    fun x a y hStep hx =>
      Reach.trans hx (Reach.ofStep (a := a) ⟨⟨x, rfl⟩, e.stepPres x a y hStep⟩)
  have hRangeR : Reach (carrierRangeDynSys e obs₂ G₂).proc (e.emb s₀) t₂ :=
    Eq.subst (motive := Reach (carrierRangeDynSys e obs₂ G₂).proc (e.emb s₀)) hEq
      (hInv.reach hR₁ (Reach.refl _ _))
  exact hKernRange t₂ hRangeR ⟨t₁, hEq.symm⟩

/-! ### Minimal Sharpness Countermodels: Dropping `NoEscape`, `GuardPush`, `GuardPullback`, or `StepForward` -/

/-- **Sharpness 1 — dropping `NoEscape` breaks forward viability transfer:**
on `OpenCarrierDynamics.leakyExtExp` (`Unit ↪ Option Unit`), `StepForward`, `obsComm`,
`GuardPullback`, `GuardPush`, and `ViabilityKernel` at `()` ALL hold (and the trivial retraction
`fun _ => ()` also satisfies `hRet` and `hObsRev`); only `NoEscape` fails (at `some () → none`),
and `ViabilityKernel` fails at `some ()`. -/
theorem dropNoEscapeBreaksViabilityTransfer :
    let D₁ : DynSys Unit Unit Unit := dynSysOfProcess oldLoopProc (fun _ => ()) oldLoopGuard
    let D₂ : DynSys (Option Unit) Unit Unit := dynSysOfProcess leakyExtProc (fun _ => ()) leakyExtGuard
    StepForward D₁.proc D₂.proc leakyExtExp.emb ∧
    (∀ s, id (D₁.obs s) = D₂.obs (leakyExtExp.emb s)) ∧
    GuardPullback leakyExtExp.emb D₁.guard D₂.guard ∧
    GuardPush leakyExtExp.emb D₁.guard D₂.guard ∧
    ¬ NoEscape leakyExtExp ∧
    ViabilityKernel D₁.proc D₁.guard () ∧
    ¬ ViabilityKernel D₂.proc D₂.guard (leakyExtExp.emb ()) :=
  ⟨fun s a t h => ⟨a, leakyExtExp.stepPres s a t h⟩,
   fun _ => rfl,
   fun s h => (nonConservativeExtensionBreaksOldViability.1 s).mp h,
   fun s h => (nonConservativeExtensionBreaksOldViability.1 s).mpr h,
   nonConservativeExtensionBreaksOldViability.2.2.2.2.2.1,
   nonConservativeExtensionBreaksOldViability.2.2.2.1,
   nonConservativeExtensionBreaksOldViability.2.2.2.2.2.2.1⟩

/-- **Sharpness 1b — dropping `GuardPush` breaks forward viability transfer:**
on `Unit` with its self-loop and `emb = id`, `NoEscape`, `GuardPullback`, and `ViabilityKernel` at
`()` for the source guard `True` ALL hold; only `GuardPush` fails (target guard `False`), and
`ViabilityKernel` fails at `e.emb ()`. -/
theorem dropGuardPushBreaksForwardTransfer :
    let P : Process Unit Unit := ⟨fun _ _ _ => True⟩
    let G₁ : Unit → Prop := fun _ => True
    let G₂ : Unit → Prop := fun _ => False
    let e : CarrierExpansion P P := ⟨id, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
    NoEscape e ∧
    GuardPullback e.emb G₁ G₂ ∧
    ¬ GuardPush e.emb G₁ G₂ ∧
    ViabilityKernel P G₁ () ∧
    ¬ ViabilityKernel P G₂ (e.emb ()) :=
  ⟨fun _ _ t _ => ⟨t, rfl⟩,
   fun _ _ => trivial,
   fun hPush => hPush () trivial,
   fun _ _ => trivial,
   fun hK => hK () (Reach.refl _ _)⟩

/-- **Sharpness 2 — dropping `GuardPullback` breaks backward viability transfer:**
on `Bool` with the identity loop, `CarrierExpansion` (`emb = id`), `NoEscape`, `StepForward`,
`obsComm`, and `GuardPush` ALL hold; only `GuardPullback` fails (at `false`), and viability fails
to transfer back to `D₁` at `false`. -/
theorem dropGuardPullbackBreaksViabilityTransfer :
    let P : Process Bool Unit := ⟨fun s _ t => t = s⟩
    let D₁ : DynSys Bool Unit Bool := ⟨P, id, fun s => s = true⟩
    let D₂ : DynSys Bool Unit Bool := ⟨P, id, fun _ => True⟩
    let e : CarrierExpansion D₁.proc D₂.proc :=
      ⟨id, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
    NoEscape e ∧
    StepForward D₁.proc D₂.proc e.emb ∧
    (∀ s, id (D₁.obs s) = D₂.obs (e.emb s)) ∧
    GuardPush e.emb D₁.guard D₂.guard ∧
    ¬ GuardPullback e.emb D₁.guard D₂.guard ∧
    ViabilityKernel D₂.proc D₂.guard (e.emb false) ∧
    ¬ ViabilityKernel D₁.proc D₁.guard false :=
  ⟨fun _ _ t _ => ⟨t, rfl⟩,
   fun _ _ _ h => ⟨(), h⟩,
   fun _ => rfl,
   fun _ _ => trivial,
   fun hPull => Bool.noConfusion (hPull false trivial : false = true),
   dynHomDropGuardPullbackFailsViability.2.2.1,
   dynHomDropGuardPullbackFailsViability.2.2.2⟩

/-- **Sharpness 3 — dropping `StepForward` breaks backward viability transfer:**
even when `emb = id` is injective, satisfies `stepReflect`, `NoEscape`, `obsComm`, `GuardPullback`,
and `GuardPush` (`G₁ = G₂`), adding a single unsimulated step `true → false` in `D₁` destroys
`ViabilityKernel D₁.proc D₁.guard true` while `ViabilityKernel D₂.proc D₂.guard true` holds. -/
theorem dropStepForwardBreaksViabilityTransfer :
    let D₁ : DynSys Bool Unit Bool := ⟨⟨fun s _ t => t = s ∨ t = false⟩, id, fun s => s = true⟩
    let D₂ : DynSys Bool Unit Bool := ⟨⟨fun s _ t => t = s⟩, id, fun s => s = true⟩
    (∀ x y : Bool, id x = id y → x = y) ∧
    (∀ s a t, D₂.proc.step (id s) a (id t) → D₁.proc.step s a t) ∧
    (∀ s a t₂, D₂.proc.step (id s) a t₂ → ∃ t₁, t₂ = id t₁) ∧
    (∀ s, id (D₁.obs s) = D₂.obs (id s)) ∧
    GuardPullback id D₁.guard D₂.guard ∧
    GuardPush id D₁.guard D₂.guard ∧
    ¬ StepForward D₁.proc D₂.proc id ∧
    ViabilityKernel D₂.proc D₂.guard (id true) ∧
    ¬ ViabilityKernel D₁.proc D₁.guard true := by
  refine ⟨fun _ _ h => h, fun _ _ _ h => Or.inl h, fun _ _ t₂ _ => ⟨t₂, rfl⟩,
    fun _ => rfl, fun _ h => h, fun _ h => h, ?_, ?_, ?_⟩
  · intro hFwd
    obtain ⟨_, hStep₂⟩ := hFwd true () false (Or.inr rfl)
    exact Bool.noConfusion (hStep₂ : false = true)
  · exact dynHomDropStepForwardFailsViability.2.2.1
  · intro hK
    exact Bool.noConfusion (hK false (Reach.ofStep (a := ()) (Or.inr rfl)) : false = true)

/-! ## 4. `SurgicalIntervention.ModularSystem` Embedding & Write-Isolation Unification -/

/-- Canonical embedding of `SurgicalIntervention.ModularSystem` into `UnifiedDynamicsBus.DynSys`:
action `none` executes `passiveStep M sys`; action `some (i, m')` executes `doStep M sys i m'`
when permitted by `I i m'`. -/
def modularSystemToDynSys
    {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {O : Type u'}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (I : Idx → Mech → Prop)
    (obs : S → O) (guard : S → Prop) : DynSys S (Option (Idx × Mech)) O where
  proc := ⟨fun s a t =>
    match a with
    | none => t = passiveStep M sys s
    | some p => I p.1 p.2 ∧ t = doStep M sys p.1 p.2 s⟩
  obs := obs
  guard := guard

/-- A state map `q` between two `ModularSystem`s over the same `Idx`, `Mech`, `sys`, and `I`, which
commutes with the passive step and with every allowed surgical step, commutes with observations,
and pulls the target guard back, is a `DynHom` between their `modularSystemToDynSys` embeddings.
No hypothesis or conclusion mentions `channel`, so this carries no write-isolation statement. -/
def modularMapToDynHom
    {S₁ : Type u} {S₂ : Type u'} {Idx : Type v} {Val₁ : Idx → Type w} {Val₂ : Idx → Type w'}
    {Mech : Type z} {O₁ : Type x} {O₂ : Type v'}
    (M₁ : ModularSystem S₁ Idx Val₁ Mech) (M₂ : ModularSystem S₂ Idx Val₂ Mech)
    (sys : Idx → Mech) (I : Idx → Mech → Prop)
    (obs₁ : S₁ → O₁) (obs₂ : S₂ → O₂) (G₁ : S₁ → Prop) (G₂ : S₂ → Prop)
    (q : S₁ → S₂) (onObs : O₁ → O₂)
    (hPassive : ∀ s, q (passiveStep M₁ sys s) = passiveStep M₂ sys (q s))
    (hDo : ∀ i m' s, I i m' → q (doStep M₁ sys i m' s) = doStep M₂ sys i m' (q s))
    (hObs : ∀ s, onObs (obs₁ s) = obs₂ (q s))
    (hPull : ∀ s, G₂ (q s) → G₁ s) :
    DynHom (modularSystemToDynSys M₁ sys I obs₁ G₁) (modularSystemToDynSys M₂ sys I obs₂ G₂) where
  onState := q
  onObs := onObs
  stepForward s a _ hStep := ⟨a, by
    cases a with
    | none => exact (congrArg q hStep).trans (hPassive s)
    | some p => exact ⟨hStep.1, (congrArg q hStep.2).trans (hDo p.1 p.2 s hStep.1)⟩⟩
  obsComm := hObs
  guardPull := hPull

/-- Every surgical step of `modularSystemToDynSys` preserves non-downstream channel `j` relative
to `passiveStep` under `ModularWriteIsolated`. -/
theorem modularDynSysPreservesChannel
    {S : Type u} {Idx : Type v} {V : Type w} {Mech : Type z} {O : Type u'}
    (M : ModularSystem S Idx (fun _ => V) Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (obs : S → O) (guard : S → Prop)
    (hIso : ModularWriteIsolated M sys CausalScope I)
    {j : Idx} {s t : S} {i : Idx} {m' : Mech}
    (hNot : ¬ CausalScope i j)
    (hStep : (modularSystemToDynSys M sys I obs guard).proc.step s (some (i, m')) t) :
    M.channel j t = M.channel j (passiveStep M sys s) :=
  (congrArg (M.channel j) hStep.2).trans (hIso.2 i m' j s hStep.1 hNot)

/-- **Strictness refinement over `CoveringAndGluing.ziWriteIsolatedIffModularWriteIsolated`:**
when `M.stepOf` respects pointwise mechanism equality (`hExt`) and every baseline mechanism `sys i`
lies in `I₀`, `ZiWriteIsolated` on `ziChannelsOfModular` **implies** both passive preservation
on non-downstream channels and `ModularWriteIsolated` — no `hPassiveId` hypothesis is needed. -/
theorem ziWriteIsolatedImpliesPassiveIdAndModular
    {S : Type u} {Idx : Type v} {V : Type w} {Mech : Type z}
    (decIdx : ∀ a b : Idx, Decidable (a = b))
    (M : ModularSystem S Idx (fun _ => V) Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (hRefl : ∀ i, CausalScope i i)
    (I₀ : Mech → Prop)
    (hSysIn : ∀ i, I₀ (sys i))
    (hExt : ∀ f g s, (∀ k, f k = g k) → M.stepOf f s = M.stepOf g s)
    (hZi : ZiWriteIsolated (ziChannelsOfModular M sys CausalScope hRefl I₀)) :
    (∀ i j s, ¬ CausalScope i j → M.channel j (passiveStep M sys s) = M.channel j s) ∧
    ModularWriteIsolated M sys CausalScope (fun _ m' => I₀ m') := by
  have hPass : ∀ i j s, ¬ CausalScope i j →
      M.channel j (passiveStep M sys s) = M.channel j s := by
    intro i j s hNot
    have hOverrideId : ∀ k, M.override sys i (sys i) k = sys k := fun k =>
      match decIdx k i with
      | isTrue hEq =>
        Eq.subst (motive := fun x => M.override sys i (sys i) x = sys x) hEq.symm
          (M.overrideEq sys i (sys i))
      | isFalse hNe =>
        M.overrideNe sys i (sys i) k hNe
    exact (congrArg (M.channel j) (hExt sys (M.override sys i (sys i)) s
      (fun k => (hOverrideId k).symm))).trans (hZi i j ⟨sys i, hSysIn i⟩ s hNot)
  refine ⟨hPass, hRefl, fun i m' j s hm' hNot => ?_⟩
  exact (hZi i j ⟨m', hm'⟩ s hNot).trans (hPass i j s hNot).symm

/-- Sharpness witness showing the converse strictly fails without passive preservation: even when
`M.stepOf` is purely extensional, `passiveStep` and `do(false)` both flipping channel `true` makes
`ModularWriteIsolated` hold while `ZiWriteIsolated` fails. -/
theorem modularWriteIsolatedNotZiWithoutPassivePres :
    let M : ModularSystem (Bool × Bool) Bool (fun _ => Bool) (Bool → Bool) :=
      { channel := fun b s => Bool.casesOn b s.1 s.2
        mech := fun _ x => x
        stepOf := fun f s => (f false s.1, !(f true s.2))
        override := fun f i m' j => Bool.casesOn i
          (Bool.casesOn j m' (f true))
          (Bool.casesOn j (f false) m')
        overrideEq := fun _ i _ => by cases i <;> rfl
        overrideNe := fun _ i _ j hne => by
          cases i <;> cases j
          · exact absurd rfl hne
          · rfl
          · rfl
          · exact absurd rfl hne }
    let scope : Bool → Bool → Prop := fun i j => i = j
    ModularWriteIsolated M M.mech scope (fun _ _ => True) ∧
    ¬ ZiWriteIsolated (ziChannelsOfModular M M.mech scope (fun _ => rfl) (fun _ => True)) := by
  intro M scope
  refine ⟨⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro i _ j s _ hNot
    cases i <;> cases j
    · exact False.elim (hNot rfl)
    · rfl
    · rfl
    · exact False.elim (hNot rfl)
  · intro hZi
    have hBad : false = true :=
      hZi false true ⟨fun x => x, trivial⟩ (false, true) (fun h => Bool.noConfusion h)
    exact Bool.noConfusion hBad

/-- Causal `WriteGraph` associated with a `ZiModularChannels` interface. -/
def ziCausalGraph {State : Type u} {Chan : Type v} {ChanVal : Type x} {Act : Type w}
    (mc : ZiModularChannels State Chan ChanVal Act) : WriteGraph Chan where
  edge := mc.causalScope

/-- For transitive `causalScope`, `WriteClosure (ziCausalGraph mc) (fun c => c = c₁) c₂`
coincides with `mc.causalScope c₁ c₂`. -/
theorem ziCausalClosureIffScope {State : Type u} {Chan : Type v} {ChanVal : Type x} {Act : Type w}
    (mc : ZiModularChannels State Chan ChanVal Act)
    (hTrans : ∀ a b c, mc.causalScope a b → mc.causalScope b c → mc.causalScope a c)
    (c₁ c₂ : Chan) :
    WriteClosure (ziCausalGraph mc) (fun c => c = c₁) c₂ ↔ mc.causalScope c₁ c₂ := by
  constructor
  · rintro (hEq | ⟨p, hp, hReach⟩)
    · exact Eq.subst (motive := mc.causalScope c₁) hEq.symm (mc.scopeRefl c₁)
    · have hPath : ∀ {u v : Chan}, WriteReach (ziCausalGraph mc) u v → mc.causalScope u v := by
        intro u v hR
        induction hR with
        | one h => exact h
        | more h _ ih => exact hTrans _ _ _ h ih
      exact Eq.subst (motive := fun x => mc.causalScope x c₂) hp (hPath hReach)
  · intro hSc
    exact Or.inr ⟨c₁, rfl, WriteReach.one hSc⟩

/-- **Write-Isolation Unification 1 (`ziWriteIsolatedIffAirGapPreserves`, `0`-ax):**
for transitive `causalScope`, `ZiWriteIsolated mc` holds iff every `Observation.AirGapCut`
(via `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`) separating `{c₁}` from `c₂`
guarantees invariance of channel `c₂` under `mc.intervene c₁`. -/
theorem ziWriteIsolatedIffAirGapPreserves
    {State : Type u} {Chan : Type v} {ChanVal : Type x} {Act : Type w}
    (mc : ZiModularChannels State Chan ChanVal Act)
    (hTrans : ∀ a b c, mc.causalScope a b → mc.causalScope b c → mc.causalScope a c) :
    ZiWriteIsolated mc ↔
      ∀ c₁ c₂ a s,
        Nonempty (AirGapCut (ziCausalGraph mc) (fun c => c = c₁) c₂) →
        mc.readChan c₂ (mc.intervene c₁ a s) = mc.readChan c₂ s :=
  ⟨fun hZi c₁ c₂ a s hCut =>
     hZi c₁ c₂ a s fun hSc =>
       (notWriteClosureIffNonemptyAirGapCut (ziCausalGraph mc) (fun c => c = c₁) c₂).mpr hCut
         ((ziCausalClosureIffScope mc hTrans c₁ c₂).mpr hSc),
   fun hAir c₁ c₂ a s hNot =>
     hAir c₁ c₂ a s
       ((notWriteClosureIffNonemptyAirGapCut (ziCausalGraph mc) (fun c => c = c₁) c₂).mp
         fun hCl => hNot ((ziCausalClosureIffScope mc hTrans c₁ c₂).mp hCl))⟩

/-- **Write-Isolation Unification 2 (`modularWriteIsolatedIffAirGapPreserves`, `0`-ax):**
reuses `CoveringAndGluing.ziWriteIsolatedIffModularWriteIsolated` and
`ziWriteIsolatedIffAirGapPreserves` to unify `ModularWriteIsolated`, `ZiWriteIsolated`, and
`Observation.AirGapCut`. -/
theorem modularWriteIsolatedIffAirGapPreserves
    {S : Type u} {Idx : Type v} {V : Type w} {Mech : Type z}
    (M : ModularSystem S Idx (fun _ => V) Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop)
    (hRefl : ∀ i, CausalScope i i)
    (hTrans : ∀ a b c, CausalScope a b → CausalScope b c → CausalScope a c)
    (I₀ : Mech → Prop)
    (hPassiveId : ∀ j s, M.channel j (passiveStep M sys s) = M.channel j s) :
    ModularWriteIsolated M sys CausalScope (fun _ m' => I₀ m') ↔
      ∀ c₁ c₂ m' s, I₀ m' →
        Nonempty (AirGapCut (ziCausalGraph (ziChannelsOfModular M sys CausalScope hRefl I₀))
          (fun c => c = c₁) c₂) →
        M.channel c₂ (doStep M sys c₁ m' s) = M.channel c₂ s :=
  (ziWriteIsolatedIffModularWriteIsolated M sys CausalScope hRefl I₀ hPassiveId).symm.trans
    ((ziWriteIsolatedIffAirGapPreserves
      (ziChannelsOfModular M sys CausalScope hRefl I₀) hTrans).trans
      ⟨fun h c₁ c₂ m' s hm' hCut => h c₁ c₂ ⟨m', hm'⟩ s hCut,
       fun h c₁ c₂ m' s hCut => h c₁ c₂ m'.1 s m'.2 hCut⟩)

/-- Execute a finite list of channel interventions sequentially. -/
def applyInterventions {State : Type u} {Chan : Type v} {ChanVal : Type x} {Act : Type w}
    (mc : ZiModularChannels State Chan ChanVal Act) : List (Chan × Act) → State → State
  | [], s => s
  | (c, a) :: rest, s => applyInterventions mc rest (mc.intervene c a s)

/-- Under `ZiWriteIsolated` and an `AirGapCut G policyWrite anchor`, ANY finite sequence of
interventions targeting nodes inside `WriteClosure (ziCausalGraph mc) policyWrite` leaves
`mc.readChan anchor` invariant. -/
theorem airGapCutShieldsWriteClosureInterventions
    {State : Type u} {Chan : Type v} {ChanVal : Type x} {Act : Type w}
    (mc : ZiModularChannels State Chan ChanVal Act)
    {policyWrite : Chan → Prop} {anchor : Chan}
    (hIso : ZiWriteIsolated mc)
    (hCut : AirGapCut (ziCausalGraph mc) policyWrite anchor) :
    ∀ (ops : List (Chan × Act)) (s : State),
      (∀ p, p ∈ ops → WriteClosure (ziCausalGraph mc) policyWrite p.1) →
      mc.readChan anchor (applyInterventions mc ops s) = mc.readChan anchor s
  | [], _, _ => rfl
  | (c, a) :: rest, s, hIn => by
    have hRest := airGapCutShieldsWriteClosureInterventions mc hIso hCut rest (mc.intervene c a s)
      (fun p hp => hIn p (List.Mem.tail _ hp))
    have hNotScope : ¬ mc.causalScope c anchor := fun hSc =>
      airgapCutPreservesExternalPassthrough hCut
        (writeClosureClosed (ziCausalGraph mc) policyWrite c (hIn (c, a) (List.Mem.head _)) anchor hSc)
    exact hRest.trans (hIso c anchor a s hNotScope)

/-- Sharpness witness: dropping the `AirGapCut` allows an intervention on `false` to corrupt
channel `true`. -/
theorem dropAirGapBreaksChannelIsolationWitness :
    let mc : ZiModularChannels (Bool × Bool) Bool Bool Bool :=
      { readChan := fun b s => Bool.casesOn b s.1 s.2
        intervene := fun _ a _ => (a, a)
        causalScope := fun _ _ => True
        scopeRefl := fun _ => trivial }
    ¬ Nonempty (AirGapCut (ziCausalGraph mc) (fun c => c = false) true) ∧
    mc.readChan true (mc.intervene false true (false, false)) ≠ mc.readChan true (false, false) :=
  ⟨fun ⟨hCut⟩ =>
     airgapCutPreservesExternalPassthrough hCut (Or.inr ⟨false, rfl, WriteReach.one trivial⟩),
   fun h => Bool.noConfusion (h : true = false)⟩

/-- Three-channel carrier for the non-transitive `causalScope` sharpness witness. -/
inductive NonTransChan where
  | c0
  | c1
  | c2

/-- **Sharpness witness — dropping transitivity (`hTrans`) breaks both `ziCausalClosureIffScope`
and `ziWriteIsolatedIffAirGapPreserves`:**
with reflexive, non-transitive `causalScope` (`c0 → c1 → c2`, `¬ causalScope c0 c2`):
1. `¬ (∀ a b c, causalScope a b → causalScope b c → causalScope a c)`;
2. `WriteClosure (ziCausalGraph mc) (· = c0) c2` holds via `c0 → c1 → c2` while
   `¬ causalScope c0 c2` (refuting `ziCausalClosureIffScope` at `(c0, c2)`);
3. the RHS of `ziWriteIsolatedIffAirGapPreserves` holds for ALL `(c₁, c₂, a, s)`
   (at `c₁ = c0`, `WriteClosure` covers all 3 channels so no `AirGapCut` exists; at `c₁ = c1, c2`,
   `intervene` is the identity);
4. yet `¬ ZiWriteIsolated mc` (intervening on `c0` flips channel `c2` despite `¬ causalScope c0 c2`). -/
theorem dropTransitivityBreaksAirGapIffWitness :
    let scope : NonTransChan → NonTransChan → Prop := fun a b =>
      match a, b with
      | .c0, .c0 | .c1, .c1 | .c2, .c2 => True
      | .c0, .c1 | .c1, .c2 => True
      | _, _ => False
    let mc : ZiModularChannels Bool NonTransChan Bool Bool :=
      { readChan := fun _ s => s
        intervene := fun c a s => match c with
          | .c0 => a
          | .c1 => s
          | .c2 => s
        causalScope := scope
        scopeRefl := fun c => by cases c <;> trivial }
    (¬ ∀ a b c, mc.causalScope a b → mc.causalScope b c → mc.causalScope a c) ∧
    WriteClosure (ziCausalGraph mc) (fun c => c = .c0) .c2 ∧
    ¬ mc.causalScope .c0 .c2 ∧
    (∀ c₁ c₂ a s,
      Nonempty (AirGapCut (ziCausalGraph mc) (fun c => c = c₁) c₂) →
      mc.readChan c₂ (mc.intervene c₁ a s) = mc.readChan c₂ s) ∧
    ¬ ZiWriteIsolated mc := by
  intro scope mc
  have hNotTrans : ¬ ∀ a b c, mc.causalScope a b → mc.causalScope b c → mc.causalScope a c :=
    fun hT => hT .c0 .c1 .c2 trivial trivial
  have h01 : (ziCausalGraph mc).edge .c0 .c1 := trivial
  have h12 : (ziCausalGraph mc).edge .c1 .c2 := trivial
  have hCl02 : WriteClosure (ziCausalGraph mc) (fun c => c = .c0) .c2 :=
    Or.inr ⟨.c0, rfl, WriteReach.more h01 (WriteReach.one h12)⟩
  have hRhs : ∀ c₁ c₂ a s,
      Nonempty (AirGapCut (ziCausalGraph mc) (fun c => c = c₁) c₂) →
      mc.readChan c₂ (mc.intervene c₁ a s) = mc.readChan c₂ s := by
    intro c₁ c₂ a s ⟨hCut⟩
    cases c₁ with
    | c0 =>
      cases c₂ with
      | c0 =>
        exact False.elim (airgapCutPreservesExternalPassthrough hCut (Or.inl rfl))
      | c1 =>
        exact False.elim (airgapCutPreservesExternalPassthrough hCut
          (Or.inr ⟨.c0, rfl, WriteReach.one trivial⟩))
      | c2 =>
        exact False.elim (airgapCutPreservesExternalPassthrough hCut hCl02)
    | c1 => rfl
    | c2 => rfl
  have hNotZi : ¬ ZiWriteIsolated mc := by
    intro hZi
    exact Bool.noConfusion (hZi .c0 .c2 true false (fun h => h) : true = false)
  exact ⟨hNotTrans, hCl02, fun h => h, hRhs, hNotZi⟩

/-! ## 5. Reachability Unification (`Reach` / `relClosure` / `MonoidReach` / `DiscreteFlow` / `WriteReach` / `EdgeReach` / `DepReach`) -/

/-- View any binary relation `Q : S → S → Prop` as a `Unit`-action `Unfolding.Process`. -/
def relProcess {S : Type u} (Q : S → S → Prop) : Process S Unit where
  step s _ t := Q s t

/-- For any binary relation `Q`, `Fixpoint.relClosure Q` coincides with `Unfolding.Reach (relProcess Q)`. -/
theorem relClosureIffReachProcess {S : Type u} (Q : S → S → Prop) (s t : S) :
    relClosure Q s t ↔ Reach (relProcess Q) s t := by
  have hStep : ∀ x y, stepRel (relProcess Q) x y ↔ Q x y :=
    fun _ _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  have hCongr : relClosure Q s t ↔ relClosure (stepRel (relProcess Q)) s t :=
    ⟨fun h P hCl hs => h P (fun x hx y hQ => hCl x hx y ((hStep x y).mpr hQ)) hs,
     fun h P hCl hs => h P (fun x hx y hS => hCl x hx y ((hStep x y).mp hS)) hs⟩
  exact hCongr.trans (reachIffRelClosureStep (relProcess Q) s t).symm

/-- On any `DynSys`, `Unfolding.Reach D.proc` coincides with `Fixpoint.relClosure (stepRel D.proc)`. -/
theorem dynSysReachIffRelClosure {S : Type u} {A : Type v} {O : Type w}
    (D : DynSys S A O) (s t : S) :
    Reach D.proc s t ↔ relClosure (stepRel D.proc) s t :=
  reachIffRelClosureStep D.proc s t

/-- On any `MonoidAction`, `UnifiedDynamicsBus.MonoidReach` coincides with
`Fixpoint.relClosure (stepRel (monoidOrbitProcess ma))`. -/
theorem monoidReachIffRelClosure {M : Type u} {S : Type v}
    (ma : MonoidAction M S) (s t : S) :
    MonoidReach ma s t ↔ relClosure (stepRel (monoidOrbitProcess ma)) s t :=
  (monoidOrbitReachIff ma s t).symm.trans (reachIffRelClosureStep (monoidOrbitProcess ma) s t)

/-- On a `DiscreteFlow`, `Unfolding.Reach F.toProcess` coincides with `Fixpoint.relClosure` of
the deterministic generator relation `fun x y => y = F.step x`. -/
theorem discreteFlowReachIffRelClosure {S : Type u} (F : DiscreteFlow S) (s t : S) :
    Reach F.toProcess s t ↔ relClosure (fun x y => y = F.step x) s t := by
  have hStep : ∀ x y, stepRel F.toProcess x y ↔ y = F.step x :=
    fun _ _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  refine (reachIffRelClosureStep F.toProcess s t).trans ?_
  exact ⟨fun h P hCl hs => h P (fun x hx y hS => hCl x hx y ((hStep x y).mp hS)) hs,
         fun h P hCl hs => h P (fun x hx y hQ => hCl x hx y ((hStep x y).mpr hQ)) hs⟩

/-- On a `DiscreteFlow`, `Fixpoint.relClosure (stepRel F.toProcess)` coincides with
`UnifiedDynamicsBus.MonoidReach F.toMonoidAction`. -/
theorem discreteFlowRelClosureIffMonoidReach {S : Type u} (F : DiscreteFlow S) (s t : S) :
    relClosure (stepRel F.toProcess) s t ↔ MonoidReach F.toMonoidAction s t :=
  (reachIffRelClosureStep F.toProcess s t).symm.trans (F.flowReachIffMonoidReach s t)

/-- On a `DiscreteFlow`, finite iteration reachability `∃ n, F.flow n s = t` coincides with
`Unfolding.Reach F.toProcess s t`. -/
theorem discreteFlowExistsIffReach {S : Type u} (F : DiscreteFlow S) (s t : S) :
    (∃ n : Nat, F.flow n s = t) ↔ Reach F.toProcess s t :=
  (F.flowReachIffMonoidReach s t).symm

/-- On a `DiscreteFlow`, finite iteration reachability `∃ n, F.flow n s = t` coincides with
`Fixpoint.relClosure (fun x y => y = F.step x) s t`. -/
theorem discreteFlowExistsIffRelClosure {S : Type u} (F : DiscreteFlow S) (s t : S) :
    (∃ n : Nat, F.flow n s = t) ↔ relClosure (fun x y => y = F.step x) s t :=
  (discreteFlowExistsIffReach F s t).trans (discreteFlowReachIffRelClosure F s t)

/-- Reflexive `Fixpoint.relClosure G.edge` coincides with `Eq ∨ Observation.WriteReach G`,
reusing `OrderAndCycles.relClosureIffEqOrEdgeReach` and `writeReachIffEdgeReach`. -/
theorem relClosureIffEqOrWriteReach {V : Type u} (G : WriteGraph V) (u v : V) :
    relClosure G.edge u v ↔ (u = v ∨ WriteReach G u v) :=
  (relClosureIffEqOrEdgeReach G.edge u v).trans
    ⟨fun h => h.elim Or.inl (fun hr => Or.inr ((writeReachIffEdgeReach G u v).mpr hr)),
     fun h => h.elim Or.inl (fun hr => Or.inr ((writeReachIffEdgeReach G u v).mp hr))⟩

/-- On the `DynSys` whose steps are the edges of `G` (for any `obs` and `guard`, which play no role),
`Unfolding.Reach` coincides with `Eq ∨ Observation.WriteReach G`. -/
theorem eqOrWriteReachIffDynSysReach {V : Type u} {O : Type v} (G : WriteGraph V)
    (obs : V → O) (guard : V → Prop) (a b : V) :
    Reach (dynSysOfProcess (relProcess G.edge) obs guard).proc a b ↔ (a = b ∨ WriteReach G a b) :=
  (relClosureIffReachProcess G.edge a b).symm.trans (relClosureIffEqOrWriteReach G a b)

/-- `SelfReferenceBoundary.DepReach` coincides with `OrderAndCycles.EdgeReach`. -/
theorem depReachIffEdgeReach {Term : Type u} (g : DefGraph Term) (a b : Term) :
    DepReach g a b ↔ EdgeReach g.uses a b :=
  ⟨fun h => by
    induction h with
    | single r => exact EdgeReach.one r
    | step r _ ih => exact EdgeReach.more r ih,
   fun h => by
    induction h with
    | one r => exact DepReach.single r
    | more r _ ih => exact DepReach.step r ih⟩

/-- `SelfReferenceBoundary.DepReach` coincides with `Observation.WriteReach ⟨g.uses⟩`. -/
theorem depReachIffWriteReach {Term : Type u} (g : DefGraph Term) (a b : Term) :
    DepReach g a b ↔ WriteReach ⟨g.uses⟩ a b :=
  (depReachIffEdgeReach g a b).trans (writeReachIffEdgeReach ⟨g.uses⟩ a b).symm

/-- Sharpness witness separating reflexive `relClosure` / `Reach` from positive-length
`Observation.WriteReach`: on the empty graph over `Unit`, `relClosure` holds at `((), ())` while
`WriteReach` fails. -/
theorem writeReachNotReflexiveWitness :
    let G : WriteGraph Unit := ⟨fun _ _ => False⟩
    relClosure G.edge () () ∧
    Reach (relProcess G.edge) () () ∧
    ¬ WriteReach G () () :=
  ⟨relClosureRefl _ (),
   Reach.refl _ (),
   fun hR => by cases hR with | one h => exact h | more h _ => exact h⟩

/-! ## 6. Canonical Verdict Lattice & Core Verdict Adapters (`#[]` zero-axiom) -/

/-- Canonical three-level severity verdict shared across Core and Alignment:
`allow` (no obstruction detected), `openLocus` (unresolved/undecided/needs more signal or locus),
and `obstruct` (hard breach, split, contradiction, or structural obstruction). -/
inductive CanonVerdict where
  | allow
  | openLocus
  | obstruct
  deriving BEq, DecidableEq

/-- Total severity preorder on `CanonVerdict`: `allow ≤ openLocus ≤ obstruct`.
(Distinct from `Openness.TriVerdict.le`, which is the information ordering with `openLocus` bottom.) -/
def CanonVerdict.le : CanonVerdict → CanonVerdict → Prop
  | .allow, _ => True
  | .openLocus, .openLocus => True
  | .openLocus, .obstruct => True
  | .obstruct, .obstruct => True
  | _, _ => False

theorem canonVerdictLeRefl (v : CanonVerdict) : CanonVerdict.le v v := by
  cases v <;> trivial

theorem canonVerdictLeTrans {a b c : CanonVerdict}
    (hab : CanonVerdict.le a b) (hbc : CanonVerdict.le b c) : CanonVerdict.le a c := by
  cases a <;> cases b <;> cases c <;> simp only [CanonVerdict.le] at hab hbc ⊢ <;>
    first | trivial | exact hab | exact hbc

theorem canonVerdictLeAntisym {a b : CanonVerdict}
    (hab : CanonVerdict.le a b) (hba : CanonVerdict.le b a) : a = b := by
  cases a <;> cases b <;> simp only [CanonVerdict.le] at hab hba <;>
    first | rfl | exact False.elim hab | exact False.elim hba

theorem canonVerdictLeTotal (a b : CanonVerdict) :
    CanonVerdict.le a b ∨ CanonVerdict.le b a := by
  cases a <;> cases b <;> first | exact Or.inl trivial | exact Or.inr trivial

theorem canonVerdictAllowBottom (v : CanonVerdict) : CanonVerdict.le .allow v := by
  cases v <;> trivial

theorem canonVerdictObstructTop (v : CanonVerdict) : CanonVerdict.le v .obstruct := by
  cases v <;> trivial

/-- Severity join (least upper bound under `CanonVerdict.le`):
`obstruct` dominates `openLocus`, which dominates `allow`. -/
def CanonVerdict.join : CanonVerdict → CanonVerdict → CanonVerdict
  | .obstruct, _ => .obstruct
  | _, .obstruct => .obstruct
  | .openLocus, _ => .openLocus
  | _, .openLocus => .openLocus
  | .allow, .allow => .allow

theorem canonVerdictJoinIdem (a : CanonVerdict) : CanonVerdict.join a a = a := by
  cases a <;> rfl

theorem canonVerdictJoinComm (a b : CanonVerdict) :
    CanonVerdict.join a b = CanonVerdict.join b a := by
  cases a <;> cases b <;> rfl

theorem canonVerdictJoinAssoc (a b c : CanonVerdict) :
    CanonVerdict.join (CanonVerdict.join a b) c =
      CanonVerdict.join a (CanonVerdict.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem canonVerdictJoinAllowLeft (a : CanonVerdict) :
    CanonVerdict.join .allow a = a := by
  cases a <;> rfl

theorem canonVerdictJoinAllowRight (a : CanonVerdict) :
    CanonVerdict.join a .allow = a := by
  cases a <;> rfl

theorem canonVerdictJoinObstructLeft (a : CanonVerdict) :
    CanonVerdict.join .obstruct a = .obstruct := by
  cases a <;> rfl

theorem canonVerdictJoinObstructRight (a : CanonVerdict) :
    CanonVerdict.join a .obstruct = .obstruct := by
  cases a <;> rfl

theorem canonVerdictLeJoinLeft (a b : CanonVerdict) :
    CanonVerdict.le a (CanonVerdict.join a b) := by
  cases a <;> cases b <;> trivial

theorem canonVerdictLeJoinRight (a b : CanonVerdict) :
    CanonVerdict.le b (CanonVerdict.join a b) := by
  cases a <;> cases b <;> trivial

theorem canonVerdictJoinLeast {a b c : CanonVerdict}
    (ha : CanonVerdict.le a c) (hb : CanonVerdict.le b c) :
    CanonVerdict.le (CanonVerdict.join a b) c := by
  cases a <;> cases b <;> cases c <;> simp only [CanonVerdict.le, CanonVerdict.join] at ha hb ⊢ <;>
    first | trivial | exact ha | exact hb

theorem canonVerdictJoinMono {a₁ a₂ b₁ b₂ : CanonVerdict}
    (ha : CanonVerdict.le a₁ a₂) (hb : CanonVerdict.le b₁ b₂) :
    CanonVerdict.le (CanonVerdict.join a₁ b₁) (CanonVerdict.join a₂ b₂) :=
  canonVerdictJoinLeast
    (canonVerdictLeTrans ha (canonVerdictLeJoinLeft a₂ b₂))
    (canonVerdictLeTrans hb (canonVerdictLeJoinRight a₂ b₂))

/-- Adapter from `Openness.TriVerdict` onto `CanonVerdict` (severity order).
Note that `TriVerdict.le` places `openLocus` at the bottom (information order), whereas
`CanonVerdict.le` orders by severity `allow ≤ openLocus ≤ obstruct`. -/
def ofTriVerdict : Dao.Core.Kernel.Openness.TriVerdict → CanonVerdict
  | .allow => .allow
  | .openLocus => .openLocus
  | .reject => .obstruct

theorem ofTriVerdict_reject_obstruct : ofTriVerdict .reject = .obstruct := rfl

theorem ofTriVerdict_allow_le_openLocus :
    CanonVerdict.le (ofTriVerdict .allow) (ofTriVerdict .openLocus) := trivial

theorem ofTriVerdict_openLocus_le_reject :
    CanonVerdict.le (ofTriVerdict .openLocus) (ofTriVerdict .reject) := trivial

/-- Adapter from `Dissipation.Deadlines.MonitorVerdict` (`t/u/f`) onto `CanonVerdict`. -/
def ofMonitorVerdict : Dao.Core.Dissipation.Deadlines.MonitorVerdict → CanonVerdict
  | .t => .allow
  | .u => .openLocus
  | .f => .obstruct

theorem ofMonitorVerdict_f_obstruct : ofMonitorVerdict .f = .obstruct := rfl

/-- Adapter from `CoveringAndGluing.GluingOutcome` onto `CanonVerdict`. -/
def ofGluingOutcome {Patch : Type u} {Point : Type v} {Val : Type w}
    {C : CoverSite Patch Point Val} : GluingOutcome Patch Point Val C → CanonVerdict
  | .preserved _ => .allow
  | .obstructed _ => .obstruct

theorem ofGluingOutcome_obstructed_eq {Patch : Type u} {Point : Type v} {Val : Type w}
    {C : CoverSite Patch Point Val} (twist : CoverTwistHolonomy C) :
    ofGluingOutcome (.obstructed twist) = .obstruct := rfl

/-- Adapter from `Kernel.FiniteResponse.Reply` onto `CanonVerdict`. -/
def ofFiniteResponseReply {S : Type u} {A : Type v} {E : Type w}
    {states : List S} {menu : List A} {ok : S → A → Prop} {see : S → E} {z : E} :
    Dao.Core.Kernel.FiniteResponse.Reply states menu ok see z → CanonVerdict
  | .pick .. => .allow
  | .unseen .. => .openLocus
  | .blocked .. => .obstruct

theorem ofFiniteResponseReply_blocked_eq {S : Type u} {A : Type v} {E : Type w}
    {states : List S} {menu : List A} {ok : S → A → Prop} {see : S → E} {z : E}
    (b : Dao.Core.Kernel.FiniteResponse.Obstruction states menu ok)
    (present : Dao.Core.Kernel.FiniteResponse.Occupied states see z)
    (same : ∀ s, s ∈ b.rows → see s = z) :
    ofFiniteResponseReply (.blocked b present same) = .obstruct := rfl

/-- Adapter from `Kernel.ResponseDiagnosis` (`FiniteResponse.Diagnosis`) onto `CanonVerdict`. -/
def ofResponseDiagnosis {S : Type u} {A : Type v} {E : Type w}
    {states : List S} {menu : List A} {ok : S → A → Prop} {see : S → E} :
    Dao.Core.Kernel.FiniteResponse.Diagnosis states menu ok see → CanonVerdict
  | .rule .. => .allow
  | .needsSignal .. => .openLocus
  | .noAction .. => .obstruct

theorem ofResponseDiagnosis_noAction_eq {S : Type u} {A : Type v} {E : Type w}
    {states : List S} {menu : List A} {ok : S → A → Prop} {see : S → E}
    (s : S) (listed : s ∈ states) (rejects : ∀ a ∈ menu, ¬ ok s a) :
    ofResponseDiagnosis (see := see) (.noAction s listed rejects) = .obstruct := rfl

/-- Adapter from `Kernel.FiniteReading.Answer` onto `CanonVerdict`. -/
def ofFiniteReadingAnswer {S : Type u} {O : Type v}
    {xs : List S} {see : S → O} {q : S → Bool} :
    Dao.Core.Kernel.FiniteReading.Answer xs see q → CanonVerdict
  | .rule .. => .allow
  | .split .. => .obstruct

theorem ofFiniteReadingAnswer_split_eq {S : Type u} {O : Type v}
    {xs : List S} {see : S → O} {q : S → Bool}
    (a b : Dao.Core.Kernel.FiniteReading.Row xs)
    (indist : see a = see b) (yes : q a = true) (no : q b ≠ true) :
    ofFiniteReadingAnswer (.split a b indist yes no) = .obstruct := rfl

/-! ## 7. Quotient Existence Unification (`PassiveClosed` / `ModularSurgicalQuotient` / `IsCausalQuotient` / `DynHom`) -/

/-- Exact equivalence between `SurgicalIntervention.PassiveClosed` on a `DiscreteFlow` and the
existence of a quotient `DiscreteFlow` admitting a `DynHom` with `onState = q` and `onObs = id`. -/
theorem passiveClosedIffQuotientDynHom {S : Type u} {Q : Type v}
    (F : DiscreteFlow S) (q : S → Q) (sec : Q → S) (hBack : ∀ k, q (sec k) = k)
    (G : Q → Prop) :
    PassiveClosed q F.step ↔
      ∃ (Fq : DiscreteFlow Q)
        (f : DynHom (F.toDynSys q (fun s => G (q s))) (Fq.toDynSys id G)),
        f.onState = q ∧ f.onObs = id := by
  constructor
  · intro hPass
    have hFib := (passiveClosedIffFiberFunctional q F.step).mp hPass
    let Fq : DiscreteFlow Q := ⟨fun k => q (F.step (sec k))⟩
    exact ⟨Fq,
      { onState := q
        onObs := id
        stepForward := fun s _ t ht =>
          ⟨(), (congrArg q ht).trans (hFib s (sec (q s)) (hBack (q s)).symm)⟩
        obsComm := fun _ => rfl
        guardPull := fun _ hG => hG },
      rfl, rfl⟩
  · rintro ⟨Fq, f, hSt, _⟩
    refine (passiveClosedIffFiberFunctional q F.step).mpr fun s s' hEq => ?_
    obtain ⟨_, hS⟩ := f.stepForward s () (F.step s) rfl
    obtain ⟨_, hS'⟩ := f.stepForward s' () (F.step s') rfl
    have h1 : q (F.step s) = Fq.step (q s) := by
      have hL : f.onState (F.step s) = q (F.step s) := congrFun hSt (F.step s)
      have hR : f.onState s = q s := congrFun hSt s
      exact hL.symm.trans (hS.trans (congrArg Fq.step hR))
    have h2 : q (F.step s') = Fq.step (q s') := by
      have hL : f.onState (F.step s') = q (F.step s') := congrFun hSt (F.step s')
      have hR : f.onState s' = q s' := congrFun hSt s'
      exact hL.symm.trans (hS'.trans (congrArg Fq.step hR))
    exact h1.trans ((congrArg Fq.step hEq).trans h2.symm)

/-- Reduced `DynSys` on quotient space `Q` induced by reduced passive and surgical maps. -/
def reducedModularDynSys {Q : Type u} {Idx : Type v} {Mech : Type z}
    (nextPass : Q → Q) (nextDo : Q → Idx → Mech → Q)
    (I : Idx → Mech → Prop) (G : Q → Prop) : DynSys Q (Option (Idx × Mech)) Q where
  proc := ⟨fun k a k' =>
    match a with
    | none => k' = nextPass k
    | some p => I p.1 p.2 ∧ k' = nextDo k p.1 p.2⟩
  obs := id
  guard := G

/-- Canonical `DynHom` from `modularSystemToDynSys` into `reducedModularDynSys` whenever `q`
commutes with both `passiveStep` and every allowed `doStep`. -/
def modularQuotientDynHom
    {S : Type u} {Q : Type u'} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (I : Idx → Mech → Prop)
    (q : S → Q) (G : Q → Prop)
    (nextPass : Q → Q) (nextDo : Q → Idx → Mech → Q)
    (hPass : ∀ s, q (passiveStep M sys s) = nextPass (q s))
    (hDo : ∀ i m', I i m' → ∀ s, q (doStep M sys i m' s) = nextDo (q s) i m') :
    DynHom (modularSystemToDynSys M sys I q (fun s => G (q s)))
      (reducedModularDynSys nextPass nextDo I G) where
  onState := q
  onObs := id
  stepForward s a _ hStep := ⟨a, by
    cases a with
    | none => exact (congrArg q hStep).trans (hPass s)
    | some p => exact ⟨hStep.1, (congrArg q hStep.2).trans (hDo p.1 p.2 hStep.1 s)⟩⟩
  obsComm _ := rfl
  guardPull _ hG := hG

/-- Unification of `PassiveClosed` and `ModularSurgicalQuotient` (`surgicalQuotientExistsIff`)
with existence of a quotient `DynHom` on `modularSystemToDynSys` plus `ModularWriteIsolated`. -/
theorem modularSurgicalQuotientIffDynHom
    {S : Type u} {Q : Type u'} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (q : S → Q) (sec : Q → S) (hBack : ∀ k, q (sec k) = k)
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop) (G : Q → Prop) :
    (PassiveClosed q (passiveStep M sys) ∧ ModularSurgicalQuotient q M sys CausalScope I) ↔
      (∃ (nextPass : Q → Q) (nextDo : Q → Idx → Mech → Q),
        (∀ s, q (passiveStep M sys s) = nextPass (q s)) ∧
        (∀ i m', I i m' → ∀ s, q (doStep M sys i m' s) = nextDo (q s) i m') ∧
        Nonempty (DynHom (modularSystemToDynSys M sys I q (fun s => G (q s)))
          (reducedModularDynSys nextPass nextDo I G))) ∧
      ModularWriteIsolated M sys CausalScope I := by
  constructor
  · rintro ⟨hPass, ⟨nextDo, hDo⟩, hIso⟩
    have hFib := (passiveClosedIffFiberFunctional q (passiveStep M sys)).mp hPass
    let nextPass : Q → Q := fun k => q (passiveStep M sys (sec k))
    have hPassEq : ∀ s, q (passiveStep M sys s) = nextPass (q s) :=
      fun s => hFib s (sec (q s)) (hBack (q s)).symm
    exact ⟨⟨nextPass, nextDo, hPassEq, hDo,
      ⟨modularQuotientDynHom M sys I q G nextPass nextDo hPassEq hDo⟩⟩, hIso⟩
  · rintro ⟨⟨nextPass, nextDo, hPassEq, hDo, _⟩, hIso⟩
    refine ⟨(passiveClosedIffFiberFunctional q (passiveStep M sys)).mpr ?_, ⟨nextDo, hDo⟩, hIso⟩
    intro s s' hEq
    exact (hPassEq s).trans ((congrArg nextPass hEq).trans (hPassEq s').symm)

/-- Unification of `CausalCompression.IsCausalQuotient` with `Observation.ExactSummary`,
`SurgicalIntervention.PassiveClosed`, and `SurgicalIntervention.ModularSurgicalQuotient`
(reusing `surgicalQuotientExistsIff`). -/
theorem isCausalQuotientIffSpineBundle
    {S : Type u} {Q : Type x} {Q' : Type x'} {Idx : Type v} {Val : Idx → Type w}
    {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out)
    (q : S → Q') (sec : Q' → S) (hBack : ∀ k, q (sec k) = k)
    (hIso : ModularWriteIsolated C.modular C.sys C.causalScope C.interventions) :
    IsCausalQuotient C q ↔
      ExactSummary (fun (o : Out) (s : S) => C.eval s = o) q ∧
      PassiveClosed q (passiveStep C.modular C.sys) ∧
      ModularSurgicalQuotient q C.modular C.sys C.causalScope C.interventions := by
  constructor
  · intro hCQ
    refine ⟨?_, hCQ.passiveClosed, ?_⟩
    · refine ⟨fun o k => C.eval (sec k) = o, fun o s => ?_⟩
      have hEq := hCQ.evalClosed (sec (q s)) s (hBack (q s))
      exact ⟨fun h => hEq.symm.trans h, fun h => hEq.trans h⟩
    · exact (surgicalQuotientExistsIff q sec hBack C.modular C.sys C.causalScope C.interventions).mpr
        ⟨hCQ.surgicalClosed, hIso⟩
  · rintro ⟨⟨dec, hDec⟩, hPass, hMod⟩
    refine ⟨?_, hPass, ?_⟩
    · intro s t hEq
      have h1 : dec (C.eval s) (q s) := (hDec (C.eval s) s).mpr rfl
      have h2 : dec (C.eval s) (q t) := Eq.subst (motive := dec (C.eval s)) hEq h1
      exact ((hDec (C.eval s) t).mp h2).symm
    · exact ((surgicalQuotientExistsIff q sec hBack C.modular C.sys C.causalScope C.interventions).mp
        hMod).1

/-- Sharpness witness: `PassiveClosed` under `q = Prod.fst` does NOT imply
`ModularSurgicalQuotient`, even when `ModularWriteIsolated` holds, because an allowed surgical
override can read the unobserved second coordinate and split a `q`-fiber. -/
theorem passiveClosedNotModularSurgicalQuotientWitness :
    let M : ModularSystem (Bool × Bool) Bool (fun _ => Bool) (Bool × Bool → Bool) :=
      { channel := fun b s => Bool.casesOn b s.1 s.2
        mech := fun b s => Bool.casesOn b s.1 s.2
        stepOf := fun f s => (f false s, f true s)
        override := fun f i m' j => Bool.casesOn i
          (Bool.casesOn j m' (f true))
          (Bool.casesOn j (f false) m')
        overrideEq := fun _ i _ => by cases i <;> rfl
        overrideNe := fun _ i _ j hne => by
          cases i <;> cases j
          · exact absurd rfl hne
          · rfl
          · rfl
          · exact absurd rfl hne }
    let scope : Bool → Bool → Prop := fun i j => i = j
    PassiveClosed (Prod.fst : Bool × Bool → Bool) (passiveStep M M.mech) ∧
    ModularWriteIsolated M M.mech scope (fun _ _ => True) ∧
    ¬ ModularSurgicalQuotient (Prod.fst : Bool × Bool → Bool) M M.mech scope (fun _ _ => True) := by
  intro M scope
  refine ⟨(passiveClosedIffFiberFunctional Prod.fst (passiveStep M M.mech)).mpr
      (fun _ _ h => h), ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro i _ j s _ hNot
    cases i <;> cases j
    · exact False.elim (hNot rfl)
    · rfl
    · rfl
    · exact False.elim (hNot rfl)
  · rintro ⟨⟨reducedDo, hDo⟩, _⟩
    have h0 : false = reducedDo false false (fun s => s.2) :=
      hDo false (fun s => s.2) trivial (false, false)
    have h1 : true = reducedDo false false (fun s => s.2) :=
      hDo false (fun s => s.2) trivial (false, true)
    exact Bool.noConfusion (h0.trans h1.symm)

/-! ## 8. Remaining Write-Isolation Unification (`ReadoutIsolated` & `NoEscape` ↔ `AirGapCut`) -/

/-- Under transitive `causalScope`, `ZiWriteIsolated` plus an `AirGapCut` from `{i}` to `j`
implies `GroupFactorization.ReadoutIsolated` on channel `j` with the identity subsystem step. -/
theorem airGapCutImpliesReadoutIsolated
    {State : Type u} {Chan : Type v} {ChanVal : Type x} {Act : Type w}
    (mc : ZiModularChannels State Chan ChanVal Act)
    (hTrans : ∀ a b c, mc.causalScope a b → mc.causalScope b c → mc.causalScope a c)
    (hZi : ZiWriteIsolated mc)
    {i j : Chan} (a : Act)
    (hCut : Nonempty (AirGapCut (ziCausalGraph mc) (fun c => c = i) j)) :
    GroupFactorization.ReadoutIsolated
      (fun v v' : ChanVal => v' = v)
      (fun s s' : State => s' = mc.intervene i a s)
      (mc.readChan j) := by
  intro s s' hStep
  have hPres := (ziWriteIsolatedIffAirGapPreserves mc hTrans).mp hZi i j a s hCut
  exact (congrArg (mc.readChan j) hStep).trans hPres

/-- Combining `modularWriteIsolatedIffAirGapPreserves` with
`GroupFactorization.readoutIsolatedOfModularWriteIsolatedPassiveClosed` and
`GroupFactorization.writeIsolatedShuTransfersLaw`: under an `AirGapCut` separating `{i}` from
`j`, surgical overrides at `i` are `ReadoutIsolated` on channel `j`. -/
theorem modularWriteIsolatedAirGapImpliesReadoutIsolated
    {S : Type u} {Idx : Type v} {V : Type w} {Mech : Type z}
    (M : ModularSystem S Idx (fun _ => V) Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop)
    (hRefl : ∀ i, CausalScope i i)
    (hTrans : ∀ a b c, CausalScope a b → CausalScope b c → CausalScope a c)
    (I₀ : Mech → Prop)
    (hPassiveId : ∀ j s, M.channel j (passiveStep M sys s) = M.channel j s)
    (hIso : ModularWriteIsolated M sys CausalScope (fun _ m' => I₀ m'))
    {i j : Idx} {m' : Mech} (hm' : I₀ m')
    (hCut : Nonempty (AirGapCut (ziCausalGraph (ziChannelsOfModular M sys CausalScope hRefl I₀))
      (fun c => c = i) j)) :
    GroupFactorization.ReadoutIsolated
      (fun v v' : V => v' = v)
      (fun s s' : S => s' = doStep M sys i m' s)
      (M.channel j) := by
  intro s s' hStep
  have hPres :=
    (modularWriteIsolatedIffAirGapPreserves M sys CausalScope hRefl hTrans I₀ hPassiveId).mp
      hIso i j m' s hm' hCut
  exact (congrArg (M.channel j) hStep).trans hPres

/-- Forward transition graph `s → t` (`∃ a, P.step s a t`) of a `Process`. -/
def stepWriteGraph {S : Type u} {A : Type v} (P : Process S A) : WriteGraph S where
  edge s t := ∃ a, P.step s a t

/-- Image predicate `range e.emb` of a `CarrierExpansion`. -/
def inRange {S₁ : Type u} {S₂ : Type v} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂) (s₂ : S₂) : Prop :=
  ∃ s₁, s₂ = e.emb s₁

/-- Constructive `NoEscape → AirGapCut`: on the forward step graph `stepWriteGraph P₂`,
`NoEscape e` shields every outside state `x ∉ inRange e` from `policyWrite := inRange e`, because
`¬ inRange e` is backward-closed under forward transitions. -/
def noEscapeInducesRangeAirGapCut
    {S₁ : Type u} {S₂ : Type v} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂) (hNoEsc : NoEscape e)
    {x : S₂} (hOut : ¬ inRange e x) :
    AirGapCut (stepWriteGraph P₂) (inRange e) x where
  shielded s₂ := ¬ inRange e s₂
  anchorIn := hOut
  policyDisjoint _ hIn hNot := hNot hIn
  backwardClosed v hv u hEdge hInU := by
    obtain ⟨a, hStep⟩ := hEdge
    obtain ⟨s₁, hEqU⟩ := hInU
    have hStep' : P₂.step (e.emb s₁) a v :=
      Eq.subst (motive := fun z => P₂.step z a v) hEqU hStep
    exact hv (hNoEsc s₁ a v hStep')

/-- Exact constructive equivalence between `OpenCarrierDynamics.NoEscape` and `Observation.AirGapCut`
separation of every outside state on `stepWriteGraph P₂`, assuming decidable range membership. -/
theorem noEscapeIffRangeAirGapCut
    {S₁ : Type u} {S₂ : Type v} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    (decRange : ∀ s₂, Decidable (inRange e s₂)) :
    NoEscape e ↔
      ∀ x, ¬ inRange e x → Nonempty (AirGapCut (stepWriteGraph P₂) (inRange e) x) := by
  constructor
  · intro hNoEsc x hOut
    exact ⟨noEscapeInducesRangeAirGapCut e hNoEsc hOut⟩
  · intro hAir s₁ a t₂ hStep
    match decRange t₂ with
    | isTrue hIn => exact hIn
    | isFalse hOut =>
      obtain ⟨hCut⟩ := hAir t₂ hOut
      have hSh : hCut.shielded (e.emb s₁) :=
        hCut.backwardClosed t₂ hCut.anchorIn (e.emb s₁) ⟨a, hStep⟩
      exact False.elim (hCut.policyDisjoint (e.emb s₁) ⟨s₁, rfl⟩ hSh)

/-- Sharpness witness: `GroupFactorization.ReadoutIsolated` under the identity channel step on
`doStep` does NOT imply `ModularWriteIsolated` when `passiveStep` mutates the non-downstream
channel while `doStep` leaves it unchanged. -/
theorem readoutIsolatedNotModularWriteIsolatedWitness :
    let M : ModularSystem (Bool × Bool) Bool (fun _ => Bool) (Bool → Bool) :=
      { channel := fun b s => Bool.casesOn b s.1 s.2
        mech := fun b x => Bool.casesOn b (!x) x
        stepOf := fun f s => (f false s.1, f false (f true s.2))
        override := fun f i m' j => Bool.casesOn i
          (Bool.casesOn j m' (f true))
          (Bool.casesOn j (f false) m')
        overrideEq := fun _ i _ => by cases i <;> rfl
        overrideNe := fun _ i _ j hne => by
          cases i <;> cases j
          · exact absurd rfl hne
          · rfl
          · rfl
          · exact absurd rfl hne }
    let scope : Bool → Bool → Prop := fun i j => i = j
    GroupFactorization.ReadoutIsolated
      (fun v v' : Bool => v' = v)
      (fun s s' : Bool × Bool => s' = doStep M M.mech false id s)
      (M.channel true) ∧
    ¬ ModularWriteIsolated M M.mech scope (fun _ _ => True) := by
  intro M scope
  refine ⟨fun s s' hStep => congrArg Prod.snd hStep, fun hIso => ?_⟩
  have hBad : false = true :=
    hIso.2 false id true (false, false) trivial (fun h => Bool.noConfusion h)
  exact Bool.noConfusion hBad

/-! ## 9. Iteration Operator Unification (`DiscreteFlow.flow` / `QuasiMetric.iterMap` / `Unfolding.Run` / `Observation.paced`) -/

/-- Exact pointwise equality between left-recursive `UnifiedDynamicsBus.DiscreteFlow.flow` and
tail-recursive `Dissipation.QuasiMetric.iterMap`. -/
theorem discreteFlowEqIterMap {S : Type u} (F : DiscreteFlow S) :
    ∀ (n : Nat) (s : S), F.flow n s = iterMap F.step n s
  | 0, _ => rfl
  | n + 1, s =>
    (congrArg F.step (discreteFlowEqIterMap F n s)).trans (iterMapSuccApply F.step n s).symm

/-- Existential `QuasiMetric.iterMap` reachability coincides with `Unfolding.Reach F.toProcess`. -/
theorem iterMapReachIffDiscreteFlow {S : Type u} (F : DiscreteFlow S) (s t : S) :
    (∃ n : Nat, iterMap F.step n s = t) ↔ Reach F.toProcess s t :=
  ⟨fun ⟨n, hn⟩ => (discreteFlowExistsIffReach F s t).mp ⟨n, (discreteFlowEqIterMap F n s).trans hn⟩,
   fun hR =>
     let ⟨n, hn⟩ := (discreteFlowExistsIffReach F s t).mpr hR
     ⟨n, (discreteFlowEqIterMap F n s).symm.trans hn⟩⟩

/-- Existential `QuasiMetric.iterMap` reachability coincides with `Fixpoint.relClosure` of the
one-step graph of `F.step`. -/
theorem iterMapReachIffRelClosure {S : Type u} (F : DiscreteFlow S) (s t : S) :
    (∃ n : Nat, iterMap F.step n s = t) ↔ relClosure (fun x y => y = F.step x) s t :=
  (iterMapReachIffDiscreteFlow F s t).trans (discreteFlowReachIffRelClosure F s t)

/-- Canonical `Unfolding.Run` generated by a `DiscreteFlow` from initial state `s`. -/
def discreteFlowToRun {S : Type u} (F : DiscreteFlow S) (s : S) : Run F.toProcess where
  state n := F.flow n s
  act _ := ()
  step _ := rfl

/-- Every `Unfolding.Run` of `F.toProcess` is uniquely determined by its initial state `r.state 0`
and agrees pointwise with both `F.flow` and `QuasiMetric.iterMap`. -/
theorem runOfDiscreteFlowUnique {S : Type u} (F : DiscreteFlow S) (r : Run F.toProcess) :
    ∀ n : Nat, r.state n = F.flow n (r.state 0) ∧ r.state n = iterMap F.step n (r.state 0)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 =>
    let ih := runOfDiscreteFlowUnique F r n
    let hFlow : r.state (n + 1) = F.flow (n + 1) (r.state 0) :=
      (r.step n).trans (congrArg F.step ih.1)
    ⟨hFlow, hFlow.trans (discreteFlowEqIterMap F (n + 1) (r.state 0))⟩

/-- Embed any scheduled two-level `Observation.paced` system into a clocked `DiscreteFlow` on
`Nat × (S × R)`. -/
def pacedToClockedFlow {S : Type u} {R : Type v}
    (f : S → R → S) (h : S → R → R) (reads : Nat → Bool) :
    DiscreteFlow (Nat × (S × R)) where
  step p := (p.1 + 1, turn f h (reads p.1) p.2)

/-- Exact correspondence between `Observation.paced` and the clocked `DiscreteFlow` (and hence
`QuasiMetric.iterMap` and `Unfolding.Run`). -/
theorem pacedEqClockedFlow {S : Type u} {R : Type v}
    (f : S → R → S) (h : S → R → R) (reads : Nat → Bool) (c : S × R) :
    ∀ t : Nat, (pacedToClockedFlow f h reads).flow t (0, c) = (t, paced f h reads c t)
  | 0 => rfl
  | t + 1 =>
    congrArg (pacedToClockedFlow f h reads).step (pacedEqClockedFlow f h reads c t)

/-- A constantly-reading `Observation.paced` schedule coincides pointwise with `iterMap (turn f h true)`. -/
theorem pacedConstTrueEqIterMap {S : Type u} {R : Type v}
    (f : S → R → S) (h : S → R → R) (c : S × R) :
    ∀ t : Nat, paced f h (fun _ => true) c t = iterMap (turn f h true) t c
  | 0 => rfl
  | t + 1 =>
    (congrArg (turn f h true) (pacedConstTrueEqIterMap f h c t)).trans
      (iterMapSuccApply (turn f h true) t c).symm

/-- A never-reading `Observation.paced` schedule coincides pointwise with `iterMap (turn f h false)`. -/
theorem pacedConstFalseEqIterMap {S : Type u} {R : Type v}
    (f : S → R → S) (h : S → R → R) (c : S × R) :
    ∀ t : Nat, paced f h (fun _ => false) c t = iterMap (turn f h false) t c
  | 0 => rfl
  | t + 1 =>
    (congrArg (turn f h false) (pacedConstFalseEqIterMap f h c t)).trans
      (iterMapSuccApply (turn f h false) t c).symm

/-- Sharpness witness: a non-constant `Observation.paced` schedule cannot factor through any
unclocked autonomous `DiscreteFlow` on `S × R`, demonstrating why `pacedToClockedFlow` requires
the `Nat` clock coordinate. -/
theorem nonConstPacedNotAutonomousFlowWitness :
    let f : Unit → Bool → Unit := fun _ _ => ()
    let h : Unit → Bool → Bool := fun _ r => !r
    let reads : Nat → Bool := fun t => match t with | 0 => false | _ => true
    let c : Unit × Bool := ((), false)
    paced f h reads c 0 = ((), false) ∧
    paced f h reads c 1 = ((), false) ∧
    paced f h reads c 2 = ((), true) ∧
    ¬ ∃ F : DiscreteFlow (Unit × Bool), ∀ t, F.flow t c = paced f h reads c t := by
  intro f h reads c
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro ⟨F, hEq⟩
  have h1 : F.step c = c := hEq 1
  have h2 : F.step (F.step c) = ((), true) := hEq 2
  have hBad : ((), false) = ((), true) := h1.symm.trans ((congrArg F.step h1).symm.trans h2)
  exact Bool.noConfusion (congrArg Prod.snd hBad)

end Dao.Core.Structure.SpineBus
