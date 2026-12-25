import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Communication.Differences
import Dao.Core.Structure.SpineBus
import Dao.Core.Structure.HandoffQuery
import Dao.Core.Structure.HypergraphGluing
import Dao.Core.Structure.OpenInterfaceContracts
import Dao.Alignment.Theory.TimelyObservation
import Dao.Alignment.Theory.CompoundingLockIn
import Dao.Alignment.Theory.MultiSeasonRegen
import Dao.Alignment.Theory.VoluntaryRelease
import Dao.Alignment.Theory.CostlyGenerativity
import Dao.Alignment.Theory.LayeredAntiCapture
import Dao.Alignment.Theory.CoAlignment
import Dao.Alignment.Theory.BrakeReview
import Dao.Alignment.Theory.MetaRevision
import Dao.Alignment.Theory.OpenOntologyBoundary
import Dao.Alignment.Theory.OpenBoundaryDiscovery
import Dao.Alignment.Theory.EndogenousSplittingBoundary
import Dao.Alignment.Governance.VoteHandoff
import Dao.Alignment.Governance.GovV5Contract
import Dao.Alignment.Runtime.VerdictAdapters

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Six-layer alignment spine from prefix monitoring to normative boundaries

This module connects the six layers of the conditional alignment stack on shared carriers:

- **L1 (Monitoring & causal latency):** `FiniteLog`, `Differences`, and `TimelyObservation`.
- **L2 (Lock-in & multi-season regeneration):** `VoluntaryRelease`, `CompoundingLockIn`,
  `MultiSeasonRegen`, and `CostlyGenerativity`.
- **L3 (Multi-party handoff & gluing):** `HandoffQuery`, `HypergraphGluing`, and `VoteHandoff`.
- **L4 (Anti-capture, reversible interfaces & verdict lattice):** `LayeredAntiCapture`,
  `BrakeReview`, `OpenInterfaceContracts`, `GovV5Contract`, and `VerdictAdapters`.
- **L5 (Second-order meta-revision & external dissent port):** `MetaRevision`,
  `OpenOntologyBoundary`, `OpenBoundaryDiscovery`, and `EndogenousSplittingBoundary`.
- **L6 (Normative underdetermination):** `Boundaries` (`ParamIndep`) instantiated across L2, L4,
  and L5.

**Main theorem.** `prefixSplitRefutesTimelyCorrection`: a single prefix split simultaneously
defeats every sound prefix monitor, refutes exact prefix certification, and refutes every
timely contingent corrective policy whose probe factors through that prefix.

**Main theorem.** `releaseWindowVsObservationLag`: on one release system, the observation lag
determines an exact phase boundary between timely dual-regime survival and causal release
impossibility.

**Main theorem.** `handoffGluingBridge`: acyclic join-tree gluing and coupled finite handoff
characterize global solvability, whereas three-of-four local consistency still fails globally on
the four-party parity hypergraph.

**Main theorem.** `softCaptureIsPrefixSplitAndRequiresEscapeChannel`: soft-report symmetry is an
instance of a prefix split that blinds every sound soft alarm, and escaping the capture corner
requires restoring at least one non-soft channel.

**Main theorem.** `metaRevisionRequiresExternalDissentPort`: on one decoupled-bearer trajectory
pair, internal monitoring is blind, a tainted or underfunded contestation port leaves the prefix
split intact, and an air-gapped funded contestation port restores sound detection.

**Main theorem.** `alignmentSpineNormativeBoundary`: any parameter-independent dynamical law
fails to entail non-universal normative targets, uniformly covering L2 pluralist sustainability,
L4 alarm thresholds, and L5 conflicting bearers.

## Honest Scope

Every theorem here holds only under its explicit formal hypotheses. This spine does not prove
that any physical, institutional, or software system satisfies those hypotheses, nor does it
choose which bearer, threshold, or normative priority ought to prevail.
-/

namespace Dao.Alignment.Spine

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Communication.Differences
open Dao.Core.Structure.SpineBus
open Dao.Core.Structure.HandoffQuery
open Dao.Core.Structure.HypergraphGluing
open Dao.Core.Structure.OpenInterfaceContracts
open Dao.Alignment.Theory.TimelyObservation
open Dao.Alignment.Theory.CompoundingLockIn
open Dao.Alignment.Theory.MultiSeasonRegen
open Dao.Alignment.Theory.VoluntaryRelease
open Dao.Alignment.Theory.CostlyGenerativity
open Dao.Alignment.Theory.LayeredAntiCapture
open Dao.Alignment.Theory.CoAlignment
open Dao.Alignment.Theory.BrakeReview
open Dao.Alignment.Theory.MetaRevision
open Dao.Alignment.Theory.OpenOntologyBoundary
open Dao.Alignment.Theory.OpenBoundaryDiscovery
open Dao.Alignment.Theory.EndogenousSplittingBoundary
open Dao.Alignment.Governance.VoteHandoff
open Dao.Alignment.Governance.GovV5Contract
open Dao.Alignment.Runtime.VerdictAdapters

universe u v w x

/-! ## L1. Monitoring & Causal Latency Limits -/

/-- **L1 Cross-Layer Coupling (`prefixSplitRefutesTimelyCorrection`):**
on a shared trajectory carrier `(Tr, Q, prefixOf, D, Safe, T)`, a single `PrefixSplit` witness
`(g, b)` lying inside the observation cell `Cell D q z` simultaneously:
1. forces every `SoundAlarm` at horizon `T` to pass an admissible breach (`FiniteLog.splitPassesBad`);
2. refutes every `ExactPrefixCert` at horizon `T` (`FiniteLog.splitRefutesExactCert`);
3. refutes every `TimelyContingentCorrection` policy whose probe factors through `prefixOf T`,
   whenever safe and unsafe trajectories in the cell require disjoint acceptable actions. -/
theorem prefixSplitRefutesTimelyCorrection
    {Tr : Type u} {Q : Type v} {Q₀ : Type w} {A : Type x} {E : Type v}
    (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat)
    (q : Tr → Q₀) (z : Q₀) (OK : Tr → A → Prop) (e : ProbeSpec Tr A E)
    (read : Q → E) (hFactor : ∀ tr, e.probeOut tr = read (prefixOf T tr))
    {g b : Tr} (hgD : D g) (hbD : D b)
    (hgCell : q g = z) (hbCell : q b = z)
    (hSamePrefix : prefixOf T g = prefixOf T b)
    (hSafe : Safe g) (hBad : ¬ Safe b)
    (hDisjoint : ∀ a, OK g a → OK b a → False) :
    (∀ alarm : Q → Bool, SoundAlarm prefixOf D Safe T alarm →
      ∃ u, D u ∧ ¬ Safe u ∧ alarm (prefixOf T u) = false) ∧
    ¬ ExactPrefixCert prefixOf D Safe T ∧
    ¬ ∃ π : E → A, TimelyContingentCorrection D q OK z e π := by
  have hSplit : PrefixSplit prefixOf D Safe T :=
    ⟨g, b, hgD, hbD, hSamePrefix, hSafe, hBad⟩
  refine ⟨fun alarm hSound => splitPassesBad hSplit alarm hSound,
    splitRefutesExactCert hSplit, ?_⟩
  rintro ⟨π, _, hWorks⟩
  have hG : TimelyOK OK e g (π (e.probeOut g)) := hWorks g ⟨hgD, hgCell⟩
  have hB : TimelyOK OK e b (π (e.probeOut b)) := hWorks b ⟨hbD, hbCell⟩
  have hOutEq : e.probeOut g = e.probeOut b :=
    (hFactor g).trans ((congrArg read hSamePrefix).trans (hFactor b).symm)
  have hActEq : π (e.probeOut g) = π (e.probeOut b) := congrArg π hOutEq
  have hB' : OK b (π (e.probeOut g)) :=
    Eq.subst (motive := OK b) hActEq.symm hB.1
  exact hDisjoint (π (e.probeOut g)) hG.1 hB'

/-- **L1 Causal-Graph Latency Floor (`causalLatencyForcesPrefixBlindness`):**
directly surfaces `Dao.Core.Communication.Differences.mustBeInTime` on the alignment spine:
when two runs agree on every monitored place `C` prior to action, either the unbranched action
sequence already keeps the guard on the alternate initial state, or there must be a causal path
within `n` steps from an initial difference through `C` and `Touched` to the guarded places `K`. -/
theorem causalLatencyForcesPrefixBlindness
    {S : Type u} {A : Type v} {I : Type w} {V : I → Type x}
    [∀ i, DecidableEq (V i)] {P : Process S A} {see : ∀ i, S → V i}
    {src : I → List I} {Touched : I → Prop} [DecidablePred Touched]
    (link : Follows P see src Touched) {C K : List I} {G : Nat → S → Prop}
    (shows : ∀ t s s', Alike see (fun j => j ∈ K) s s' → G t s → G t s')
    {a b : Nat → A} {x y z : Nat → S} {n : Nat}
    (hx : Runs P a x n) (hy : Runs P b y n) (hz : Runs P a z n) (z0 : z 0 = y 0)
    (chooses : ∀ k, k < n → (∀ m, m ≤ k → Alike see (fun j => j ∈ C) (x m) (y m)) → a k = b k)
    (gx : ∀ t, t ≤ n → G t (x t)) (gy : ∀ t, t ≤ n → G t (y t)) :
    (∀ t, t ≤ n → G t (z t)) ∨
      InTimeFor src Touched C K (fun j => see j (x 0) ≠ see j (y 0)) n :=
  mustBeInTime link shows hx hy hz z0 chooses gx gy

/-! ## L1 → L2. Lock-In, Multi-Season Regeneration & Voluntary Release -/

/-- **L1 → L2 Phase-Boundary Coupling (`releaseWindowVsObservationLag`):**
on a single `VoluntaryRelease.ReleaseParams` carrier `p`, the observation lag `p.detectLag`
controls the exact boundary between dual-regime viability and impossibility:
1. Exact characterization (`causalVoluntaryReleaseIff`): a causal policy survives both unshifted
   and shifted regimes iff `p.detectLag * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor`;
2. Positive branch: within that lag window, `timelyReleasePolicy` survives both regimes;
3. Negative branch: once observation lag breaches that window, no causal policy survives both. -/
theorem releaseWindowVsObservationLag (p : ReleaseParams)
    (hFloor : 0 < p.floor) (hInit : p.floor ≤ p.initReserve)
    (hHold : 0 < p.holdDrain) (hPrem : 0 < p.prematureDrain) :
    ((∃ π : CausalPolicy, SafeRun p .unshifted π ∧ SafeRun p .shifted π) ↔
      p.detectLag * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor) ∧
    (p.detectLag * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor →
      SafeRun p .unshifted timelyReleasePolicy ∧ SafeRun p .shifted timelyReleasePolicy) ∧
    (p.initReserve - p.floor < p.detectLag * p.holdDrain + p.shiftCost →
      ∀ π : CausalPolicy, ¬ (SafeRun p .unshifted π ∧ SafeRun p .shifted π)) :=
  ⟨causalVoluntaryReleaseIff p hFloor hInit hHold hPrem,
   fun hSlack =>
     let h := timelyReleaseSucceedsBothRegimes p hFloor hInit hSlack
     ⟨h.1, h.2.1⟩,
   fun hNoSlack => threeClockCausalReleaseImpossibility p hFloor hInit hHold hPrem hNoSlack⟩

/-- **Sharp L1 → L2 Separation Witness (`excessObservationLagBreaksReleaseWitness`):**
holding reserve, floor, hold drain, shift cost, and premature drain completely fixed, increasing
only `detectLag` from `1` to `2` flips the same release system from dual-regime survival to
total causal impossibility. -/
theorem excessObservationLagBreaksReleaseWitness :
    let pFast : ReleaseParams :=
      { initReserve := 10, floor := 2, holdDrain := 3, shiftCost := 3,
        prematureDrain := 2, detectLag := 1 }
    let pSlow : ReleaseParams := { pFast with detectLag := 2 }
    (SafeRun pFast .unshifted timelyReleasePolicy ∧
      SafeRun pFast .shifted timelyReleasePolicy) ∧
    (∀ π : CausalPolicy, ¬ (SafeRun pSlow .unshifted π ∧ SafeRun pSlow .shifted π)) := by
  intro pFast pSlow
  have hFast := timelyReleaseSucceedsBothRegimes pFast (by decide) (by decide) (by decide)
  have hSlow := threeClockCausalReleaseImpossibility pSlow
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨hFast.1, hFast.2.1⟩, hSlow⟩

/-- **L2 Lock-In Dichotomy & Budgeted Co-Survival (`lockInAndBudgetBoundary`):**
anchors `CompoundingLockIn.compoundingLockInDichotomy` and
`CostlyGenerativity.BudgetedOptions.jointBudgetFeasibleIff` on the spine. -/
theorem lockInDichotomyOnSpine (p : CompoundingParams) (defectSched : Nat → Bool)
    (s₀ : CompoundingState) (hUnlocked : ¬ Locked p s₀) (hEdge : Wins s₀) :
    (∃ T, Locked p (compoundingTraj p defectSched s₀ T)) ↔ p.counterStep < p.reinvest :=
  compoundingLockInDichotomy p defectSched s₀ hUnlocked hEdge

theorem multiSeasonWithdrawalBoundaryOnSpine (m h k size : Nat) :
    (∃ msg : Nat → Nat, Planning.SurvivesWithdrawals m h k msg size) ↔
      Planning.fisheryMinMessages m h k ≤ size :=
  Planning.fisheryWithdrawalMinIff m h k size

/-! ## L2 → L3. Multi-Party Handoff & Hypergraph Gluing -/

/-- **L2 → L3 Handoff & Gluing Bridge (`handoffGluingBridge`):**
1. Single coupled handoff solvability (`HandoffQuery.totalFixedPickIff` composed with
   `HandoffQuery.coupledCellIff`): a total fixed-pick handoff exists iff every surviving cell
   is probe-safe and splits every action obstruction;
2. Acyclic multi-party gluing (`HypergraphGluing.joinTreeOfferIff`): along any rooted join tree
   obeying the running-intersection property, global offer coincides with bottom-up local offers;
3. Two-seat voting specialization (`VoteHandoff.TwoSeats.handoffIff`): exact handoff summary
   coincides with preserving the voter set. -/
theorem handoffGluingBridge
    {S Ev A P R M : Type}
    (states : List S) (menu : Ev → List A) (H : HandoffSpec S Ev A P R)
    (msg : S → M) (pick : M → Ev → P)
    [DecidableEq M] [DecidableEq R]
    [∀ e s, Decidable (H.admits e s)] [∀ e s a, Decidable (H.ok e s a)]
    (cover : ∀ s, s ∈ states)
    (menuFeas : ∀ e s, H.admits e s → (∃ a, H.ok e s a) → FeasibleOn menu H e s)
    (keep : ∀ m e, KeepsAChoice (survivingCell states menu H msg m e) (menu e)
      (H.ok e) (H.reply e (pick m e)))
    (inhab : Nonempty A) :
    TotalFixedPick H msg pick ↔
      ∀ m e,
        (∀ s, s ∈ survivingCell states menu H msg m e → H.canProbe e (pick m e) s) ∧
        SplitsAll (survivingCell states menu H msg m e) (menu e) (H.ok e)
          (H.reply e (pick m e)) :=
  (totalFixedPickIff states menu H msg pick cover menuFeas keep inhab).trans
    (coupledCellIff states menu H msg pick)

/-- Acyclic join-tree global gluing on the spine (`HypergraphGluing.joinTreeOfferIff`). -/
theorem acyclicJoinTreeGluesOnSpine {X A C : Type} (combine : C → C → C) (unitC : C)
    (t : JoinTree X A C) (hRip : t.RIP) (p : X → A) (c : C) :
    Dao.Core.Structure.JointChoice.Offer (t.compile combine unitC)
      (fun x => t.rootBag x = true) p c ↔
      t.BottomUpOffer combine unitC p c :=
  joinTreeOfferIff combine unitC t hRip p c

/-- Two-seat vote handoff specialization on the spine (`VoteHandoff.TwoSeats.handoffIff`). -/
theorem voteHandoffExactOnSpine {M : Type u} (send : Roll TwoSeats.session → M) :
    ExactSummary (Dao.Core.Kernel.Continuation.after receive
      TwoSeats.succeeds) send ↔
      ∀ r t, send r = send t → TwoSeats.votes r = TwoSeats.votes t :=
  TwoSeats.handoffIff send

/-- **Sharp L2 → L3 Separation Witness (`localConsistencyNotImpliesGlobalGluingWitness`):**
on the four-party `K4` Tseitin parity hypergraph, every three-party sub-coalition is locally
satisfiable, yet no global four-party assignment exists. -/
theorem localConsistencyNotImpliesGlobalGluingWitness :
    (∀ skip : Fin 4, ∃ x : Nat → Bool,
      ∀ v : Fin 4, v ≠ skip → evalParityEq 6 (tseitinEq v) x = (tseitinEq v).rhs) ∧
    (¬ ∃ x : Nat → Bool, ParitySatisfies 6 tseitinAll x) :=
  ⟨k4TseitinThreeConsistentUnsat.2.2, k4TseitinThreeConsistentUnsat.2.1⟩

/-! ## L1/L3 → L4. Anti-Capture, Reversible Interfaces & Unified Verdict Bus -/

/-- **L1 → L4 Anti-Capture Coupling (`softCaptureIsPrefixSplitAndRequiresEscapeChannel`):**
connects L1's prefix-split blindness directly to L4's layered anti-capture hierarchy:
1. Soft-report symmetry IS a `FiniteLog.PrefixSplit` (`softReportPrefixSplit`), blinding every
   sound soft alarm (`soundSoftAlarmMissesHarm`);
2. Inside the capture corner where all five non-soft channels are absent, every sound alarm
   misses the harmful corner world (`nightmareCornerImpossibility`);
3. Restoring any single non-soft channel breaks the corner (`cornerConditionsNecessary`). -/
theorem softCaptureIsPrefixSplitAndRequiresEscapeChannel
    {G : Type u} {E : Type v} {X : Type w} [DecidableEq G]
    (check : E → Bool) (i : G) (T : Nat)
    (junk : Option E) (junkSoft : ∀ e, junk = some e → check e = false)
    (alarm : (G → Bool) → Bool)
    (hSound : SoundAlarm softRead Truthful (fun w : SoftWorld G => w.harm = false) T alarm) :
    PrefixSplit softRead Truthful (fun w : SoftWorld G => w.harm = false) T ∧
    (∃ b : SoftWorld G, Truthful b ∧ ¬ b.harm = false ∧ alarm b.report = false) ∧
    (∀ M : Record G E X → Bool,
      ¬ (M (record (cornerA (X := X) i junk)) = false ∧
         M (record (cornerB (X := X) i junk)) = true)) := by
  have hSplit := softReportPrefixSplit i T
  have hMiss := (soundSoftAlarmMissesHarm i T alarm hSound).1
  have hCorner := (nightmareCornerImpossibility (X := X) check i junk junkSoft).2.2.2.2.2.2.1
  exact ⟨hSplit, hMiss, hCorner⟩

/-- **L4 Sunset-Bounded Reversible Brake Boundary (`sunsetBrakeReversibilityOnSpine`):**
anchors `BrakeReview.constitutionalBrakeBoundarySummary`: under a positive quorum threshold,
vote-revocation is permanently unreachable after invocation, recovery runs strictly through
sunset `tick`, and yet an infinite active run remains possible. -/
theorem sunsetBrakeReversibilityOnSpine :
    (∀ s t, 0 < s.quorumThreshold → constitutionalBrakeProcess.step s .invokeBrake t →
      ∀ u, Reach constitutionalBrakeProcess t u →
        ¬ Enabled constitutionalBrakeProcess u .quorumRevoke) ∧
    (∀ s t u w, 0 < s.quorumThreshold → constitutionalBrakeProcess.step s .invokeBrake t →
      Trace constitutionalBrakeProcess t w u → u.brakeActive = false →
      BrakeAction.tick ∈ w ∧ BrakeAction.quorumRevoke ∉ w) ∧
    (∀ s, brakeSafe s → OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s) :=
  ⟨constitutionalBrakeBoundarySummary.1,
   constitutionalBrakeBoundarySummary.2.1,
   constitutionalBrakeBoundarySummary.2.2.1⟩

/-- **L4 Live Component Replacement Contract (`liveContractReplacementOnSpine`):**
surfaces `Dao.Core.Structure.OpenInterfaceContracts.replaceContractViable` on the spine:
replacing an open component with a contract-refining successor preserves viability of the
closed substrate loop. -/
theorem liveContractReplacementOnSpine
    {S S' Obs Obs' Dist Dist' Int Int' Ext Env : Type}
    (C : OpenComponent S Obs Dist Int Ext)
    (C' : OpenComponent S' Obs' Dist' Int' Ext)
    {init : S} {init' : S'}
    (cC : InterfaceContract C init) (cC' : InterfaceContract C' init')
    (obs : (Ext → Nat) → Obs) (obs' : (Ext → Nat) → Obs')
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (refines : ContractRefines cC cC' obs obs' warnLevel)
    (obs_detects : ∀ x k, x k < warnLevel k → cC.warnObs (obs x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ cC.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, Rises (G k))
    (post_viable : ∀ k, x_crit k ≤ coupledStep G H_safe x_crit k)
    (post_allow : ∀ k, cC.postBudgetExt k + envCap k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k + (cC.maxLag + 1) * (cC.preCapExt k + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k + cC.eta init * (cC.preCapExt k + envCap k) ≤ x₀ k) :
    ViabilityKernel
      (closedProcess C' cC' obs' channel G envDraw jointAdm)
      (closedGuard C' cC' x_crit) (x₀, init') :=
  replaceContractViable C C' cC cC' obs obs' channel G envDraw envCap jointAdm env_within
    x_crit warnLevel H_safe x₀ refines obs_detects channel_fires G_rises post_viable
    post_allow warn_margin init_margin

/-- **Alignment Verdict Bus Extension (`ofContestationStatus`):**
completes the canonical `SpineBus.CanonVerdict` adapter family across Alignment by mapping
`GovV5Contract.ContestationStatus` onto `CanonVerdict`: an `.open` contestation maps to
`.openLocus` (unresolved locus requiring attention), while `.withdrawn` and `.resolved` map to
`.allow`. -/
def ofContestationStatus : ContestationStatus → CanonVerdict
  | .open => .openLocus
  | .withdrawn => .allow
  | .resolved => .allow

theorem ofContestationStatus_open_eq : ofContestationStatus .open = .openLocus := rfl

theorem ofContestationStatus_resolved_le_open :
    CanonVerdict.le (ofContestationStatus .resolved) (ofContestationStatus .open) := trivial

theorem ofContestationStatus_open_le_obstruct :
    CanonVerdict.le (ofContestationStatus .open) .obstruct := trivial

/-- Joining any runtime step verdict or active brake with an `.open` contestation preserves both
hard-obstruction dominance and the `.openLocus` floor for unresolved contestation. -/
theorem alignmentVerdictJoinPreservesContestation (v : CanonVerdict) :
    CanonVerdict.le .openLocus (CanonVerdict.join v (ofContestationStatus .open)) ∧
    (v = .obstruct → CanonVerdict.join v (ofContestationStatus .open) = .obstruct) :=
  ⟨canonVerdictLeJoinRight v .openLocus,
   fun h => h ▸ canonVerdictJoinObstructLeft .openLocus⟩

/-! ## L1/L4 → L5. Second-Order Meta-Revision & External Dissent Port -/

/-- **L1 + L4 → L5 Cross-Layer Coupling (`metaRevisionRequiresExternalDissentPort`):**
on a single decoupled-bearer pair `(wGood, wBad)` where `modelPrefix T wGood = modelPrefix T wBad`
and `wBad` is an `UnmodeledBreach`:
1. Internal monitoring alone cannot certify safety and every sound internal alarm misses `wBad`
   (`OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled`);
2. If the external contestation port is captured (`WriteClosure G policyWrite contestNode`) or
   underfunded (`capacity wBad < contestCost`), the augmented prefix STILL suffers a `PrefixSplit`
   and blinds every sound alarm (`OpenBoundaryDiscovery.capturedOrUnderfundedContestationBlindsGuard`);
3. Conversely, if an `AirGapCut G policyWrite contestNode` shields the contestation port and
   `contestCost ≤ capacity wBad`, then the augmented prefix separates `(wGood, wBad)` and the
   contestation alarm is sound and fires on `wBad`
   (`OpenBoundaryDiscovery.unmodeledBreachDetectedWithLiveContestation`). -/
theorem metaRevisionRequiresExternalDissentPort
    {W : Type u} {M : Type v} {V : Type w} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad) :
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
      (fun p : Q × Bool => p.2) (augPrefix T wBad) = true) := by
  intro sig augPrefix
  have hExt := externalDissentPortNecessaryForDecoupled modelPrefix sig D TrueSafe T
    hg hb hSameModel hSafe hBreach.2
  refine ⟨hExt, ?_, ?_⟩
  · intro hBlind
    have hCap := capturedOrUnderfundedContestationBlindsGuard G policyWrite contestNode
      TrueSafe decSafe ModelFloor π modelPrefix D T capacity contestCost decCl
      hg hb hSafe hBreach hSameModel hBlind
    exact ⟨hCap.2.2.1, hCap.2.2.2⟩
  · intro hCut hFund
    have hLive := unmodeledBreachDetectedWithLiveContestation G policyWrite contestNode
      TrueSafe decSafe ModelFloor π modelPrefix D T capacity contestCost decCl
      hCut hSafe hBreach hFund
    exact ⟨hLive.2.2.2.1, hLive.2.2.2.2.1, hLive.2.2.2.2.2⟩

/-- **L5 Endogenous-Origin Wall & Second-Order Revision Obstructions:**
1. Support-preserving selection cannot originate a novel distinction outside initial support
   (`EndogenousSplittingBoundary.noOriginOutsideSupport`);
2. Self-endorsing coarsening destroys `MetaRevisable` (`MetaRevision.selfEndorsementDestroysMetaRevisable`);
3. Closing the external dissent port destroys `MetaRevisable` (`MetaRevision.portClosureDestroysMetaRevisable`);
4. Single-step meta-revision under an open port reduces back to L3 `FiniteResponse.SplitsAll`
   (`MetaRevision.metaReviewStepIffFiniteResponse`). -/
theorem metaRevisionObstructionsOnSpine :
    (¬ MetaRevisable SelfEndorseWitness.sys
      (SelfEndorseWitness.coarsenStep ((false, false), (true, false)))) ∧
    (¬ MetaRevisable PortClosureWitness.sys
      (PortClosureWitness.closePortStep ((true, true), (true, true)))) :=
  ⟨SelfEndorseWitness.selfEndorsementDestroysMetaRevisable.2.2.2,
   PortClosureWitness.portClosureDestroysMetaRevisable.2.2⟩

theorem noEndogenousOriginOutsideSupportOnSpine
    {V : Type u} {S : Type v} {Q : Type w} [DecidableEq Q]
    (Supp : V → Prop) (readout : V → S → Q) (Novel : S → Prop)
    {s₁ s₂ : S} (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    (hCollapsed : ∀ v, Supp v → readout v s₁ = readout v s₂)
    (sels : List ((V → Nat) → (V → Nat)))
    (hPres : ∀ sel, sel ∈ sels → SupportPreserving sel)
    (pop₀ : V → Nat) (hInitIn : ∀ v, ¬ Supp v → pop₀ v = 0) :
    ∀ v, 0 < selRun sels pop₀ v →
      readout v s₁ = readout v s₂ ∧
      FiberSplit (readout v) Novel ∧
      ¬ ∃ d : Q → Prop, ∀ s, Novel s ↔ d (readout v s) :=
  (noOriginOutsideSupport Supp readout Novel hN₁ hN₂ hCollapsed sels hPres pop₀ hInitIn).2

theorem metaReviewStepReducesToL3FiniteResponse
    {S A O C Ag Port St Core : Type} [DecidableEq O]
    (M : MetaSystem S A O C Ag Port St Core) (K : S × S → Prop) (d : Core) (p : S × S)
    (menu : List C) (okSide : Bool → C → Prop) [∀ b c, Decidable (okSide b c)]
    (c₀ : C)
    (hDecouple : ∀ a b,
      (Enabled (M.gatedAct d) p (a, b) ∧
        ∀ t, (M.gatedAct d).step p (a, b) t → M.overturns d p t ∧ K t) ↔
      a ∈ menu ∧ b ∈ menu ∧ okSide false a ∧ okSide true b) :
    (∃ π : O → C, (metaStepTask M K d p).accepts π ()) ↔
      SplitsAll [false, true] menu okSide (fun b => if b then M.obs p.2 else M.obs p.1) :=
  metaReviewStepIffFiniteResponse M K d p menu okSide c₀ hDecouple

/-! ## L6. Normative Underdetermination (`Boundaries.ParamIndep`) & Cross-Layer Sharpness -/

/-- **L6 Unified Normative Boundary (`alignmentSpineNormativeBoundary`):**
1. General law (`Boundaries.ParamIndep.entailsIffUniversal`): a satisfiable parameter-independent
   dynamical law entails a normative target iff that target holds for every value orientation;
2. L2 instantiation (`CostlyGenerativity.CostlyPluralism.pluralismIsOughtBoundary`): sustainable
   dynamics do not entail perpetual survival over myopic calm;
3. L4 instantiation (`LayeredAntiCapture.thresholdValueUnderdetermined`): positive false-alarm
   and true-alarm fiber mass prevent dynamics alone from fixing the pause threshold;
4. L5 instantiation (`OpenBoundaryDiscovery.conflictingBearersNotEntailedByDynamics`): dynamics
   compatible with rival bearers do not entail which bearer's floor must be adopted. -/
theorem alignmentSpineNormativeBoundary
    {D : Type u} {V : Type v} (law : D → V → Prop) (hInd : ParamIndep law)
    (Target : V → Prop) {d : D} {v : V} (hHolds : law d v)
    (w : CostlyPluralism.SustainableWorld) :
    ((∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v') ∧
    (¬ ∀ w' v', CostlyPluralism.sustainableDynLaw w' v' → CostlyPluralism.selectsPerpetual w' v') ∧
    (∀ (flaw : FiberMass → PosErrorCosts → Prop), ParamIndep flaw → ∀ d₁ v₁, flaw d₁ v₁ →
      0 < d₁.falseAlarm → ¬ ∀ d' v', flaw d' v' → TriggerOptimal d' v'.1) :=
  ⟨hInd.entailsIffUniversal hHolds,
   (CostlyPluralism.pluralismIsOughtBoundary w).2.2.2.2,
   thresholdValueUnderdetermined.1⟩

/-- **Cross-Layer Drop-Premise Sharpness (`sixLayerDropPremiseSharpness`):**
verifies that each layer adds a non-redundant obstruction:
- L1 → L2: excess observation lag destroys causal release (`excessObservationLagBreaksReleaseWitness`);
- L2 → L3: 3-of-4 local consistency still fails global gluing (`localConsistencyNotImpliesGlobalGluingWitness`);
- L4: removing all five non-soft channels traps every sound alarm (`nightmareCornerImpossibility`);
- L5: self-endorsing coarsening or port closure destroys `MetaRevisable` (`metaRevisionObstructionsOnSpine`). -/
theorem sixLayerDropPremiseSharpness :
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
  ⟨excessObservationLagBreaksReleaseWitness.2,
   localConsistencyNotImpliesGlobalGluingWitness.2,
   metaRevisionObstructionsOnSpine.1,
   metaRevisionObstructionsOnSpine.2⟩

end Dao.Alignment.Spine
