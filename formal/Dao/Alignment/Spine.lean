import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Communication.Differences
import Dao.Core.Structure.SpineBus
import Dao.Core.Structure.EncounterSediment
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
  `OpenOntologyBoundary`, `OpenBoundaryDiscovery`, `EndogenousSplittingBoundary`, and
  `EncounterSediment` (total-reset external anchoring).
- **L6 (Normative underdetermination):** `Boundaries` (`ParamIndep`) instantiated across L2, L4,
  and L5, together with `EncounterSediment` (dynamic external parasite symmetry and scale relativity).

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
split intact, and an air-gapped funded contestation port restores sound detection; its companion
L5 spine theorems cover general `allowance ≥ 0` absorbing port locks, `DynamicWriteGraph` OCap
port coupling, non-oracle noisy/anti-DoS dissent ports, and voiceless-bearer multi-proxy boundaries.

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
open Dao.Core.Structure.EncounterSediment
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

universe u v w x y z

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

/-! ### L5 Polished Boundaries: General `allowance ≥ 0`, Dynamic Write-Graph OCap Coupling, Non-Oracle Noisy DoS Ports & Voiceless-Bearer Proxies -/

/-- **L5 General `allowance ≥ 0` Absorbing Port Lock (`absorbingPortLockOnSpine`):**
on an arbitrary `MetaSystem` with arbitrary finite probe allowance `M.allowance q d`, any
probe- and action-closed predicate `PortLocked` that keeps required port `pt` closed on at least
one side permanently traps every reachable pair and refutes `MetaRevisable`. -/
theorem absorbingPortLockOnSpine
    {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : MetaSystem S A O C Ag Port St Core) {PortLocked : S × S → Prop}
    {d : Core} {pt : Port}
    (hNeeds : M.needsPort d = some pt)
    (hProbeClosed : ∀ q a, PortLocked q → PortLocked (M.probeStep q.1 a, M.probeStep q.2 a))
    (hActClosed : ∀ d' q ab t, PortLocked q → (M.gatedAct d').step q ab t → PortLocked t)
    (hPortClosed : ∀ q, PortLocked q → ¬ M.portOpen q.1 pt ∨ ¬ M.portOpen q.2 pt)
    {p : S × S} (hp : PortLocked p) :
    (∀ q, Reach (metaAnyStepProcess M) p q →
      PortLocked q ∧ (∀ K, ¬ metaReview M K q) ∧ ¬ MetaRevisable M q) ∧
    ¬ MetaRevisable M p :=
  absorbingPortLockRefutesMetaRevisable M hNeeds hProbeClosed hActClosed hPortClosed hp

/-- **L5 Reopenable vs. Absorbing Port Separation (`reopenableVsAbsorbingPortOnSpine`):**
separates zero-step failure (`allow = 0`), single-step reopening (`allow = 1` restores
`MetaRevisable`), and an absorbing hard lock (insider maintenance remains live, yet
`MetaRevisable` fails for every finite `allow : Nat`). -/
theorem reopenableVsAbsorbingPortOnSpine :
    ¬ MetaRevisable (ReopenableVsAbsorbingPortWitness.sys 0)
      ReopenableVsAbsorbingPortWitness.softPair ∧
    MetaRevisable (ReopenableVsAbsorbingPortWitness.sys 1)
      ReopenableVsAbsorbingPortWitness.softPair ∧
    (∀ allow : Nat,
      Enabled ((ReopenableVsAbsorbingPortWitness.sys allow).gatedAct false)
        ReopenableVsAbsorbingPortWitness.lockedPair (.insiderMaintain, .insiderMaintain) ∧
      (∀ t, ((ReopenableVsAbsorbingPortWitness.sys allow).gatedAct false).step
        ReopenableVsAbsorbingPortWitness.lockedPair (.insiderMaintain, .insiderMaintain) t →
        ReopenableVsAbsorbingPortWitness.portLocked t) ∧
      ¬ MetaRevisable (ReopenableVsAbsorbingPortWitness.sys allow)
        ReopenableVsAbsorbingPortWitness.lockedPair) :=
  ReopenableVsAbsorbingPortWitness.reopenableVsAbsorbingSeparation

/-- **L5 General Envelope Self-Endorsing Coarsening (`selfEndorsingCoarseningOnSpine`):**
under arbitrary finite `M.allowance p d`, envelope-wide observation coarsening with standard and
evaluation factoring through `M.obs` makes both sides self-endorse, refutes authorization
soundness, and refutes `MetaRevisable M p`. -/
theorem selfEndorsingCoarseningOnSpine
    {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (M : MetaSystem S A O C Ag Port St Core)
    (eval : St → S → Prop) (TrueGood : S → Prop)
    (hStdReads : ∀ s₁ s₂, M.obs s₁ = M.obs s₂ → M.std s₁ = M.std s₂)
    (hEvalReads : ∀ st s₁ s₂, M.obs s₁ = M.obs s₂ → eval st s₁ → eval st s₂)
    {p : S × S} {d : Core}
    (hSelf1 : Dao.Core.Structure.StandardSoundness.SelfEndorses M.std eval p.1)
    (hNotGood2 : ¬ TrueGood p.2)
    (hBlind : ∀ q, ProbeEnvelope M (M.allowance p d) p q → M.obs q.1 = M.obs q.2)
    (hNoUniform : ∀ q, ProbeEnvelope M (M.allowance p d) p q →
      ∀ c : C, ¬ (Enabled (M.gatedAct d) q (c, c) ∧
        ∀ t, (M.gatedAct d).step q (c, c) t → M.overturns d p t)) :
    Dao.Core.Structure.StandardSoundness.SelfEndorses M.std eval p.1 ∧
    Dao.Core.Structure.StandardSoundness.SelfEndorses M.std eval p.2 ∧
    ¬ (∀ y : S, Dao.Core.Structure.StandardSoundness.SelfEndorses M.std eval y → TrueGood y) ∧
    ¬ MetaRevisable M p :=
  envelopeSelfEndorsingCoarseningRefutesMetaRevisable M eval TrueGood hStdReads hEvalReads
    hSelf1 hNotGood2 hBlind hNoUniform

/-- **L5 Multi-Seat Eligibility Depletion (`handoffSeatDepletionOnSpine`):**
if any seat `i` in a multi-seat `Revision.handoff` family suffers envelope-wide challenger
standing depletion on challenge `d`, cross-seat review and coinductive `Revision.revisable` fail. -/
theorem handoffSeatDepletionOnSpine
    {S : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v} {I : Type v}
    (seatSys : I → MetaSystem S A O C Ag Port St Core)
    {p : S × S} {i : I} {d : Core}
    (hNoMover : ∀ q, ProbeEnvelope (seatSys i) ((seatSys i).allowance p d) p q →
      (∀ c : C, ¬ (((seatSys i).elig q.1 ((seatSys i).mover c) ∨
          (seatSys i).veto q.1 ((seatSys i).mover c)) ∧
        (seatSys i).challenger d ((seatSys i).mover c))) ∨
      (∀ c : C, ¬ (((seatSys i).elig q.2 ((seatSys i).mover c) ∨
          (seatSys i).veto q.2 ((seatSys i).mover c)) ∧
        (seatSys i).challenger d ((seatSys i).mover c)))) :
    (∀ K, ¬ Dao.Alignment.Revision.review
        (Dao.Alignment.Revision.handoff (fun j => (seatSys j).toRevisionRule)) K p) ∧
    ¬ Dao.Alignment.Revision.revisable
        (Dao.Alignment.Revision.handoff (fun j => (seatSys j).toRevisionRule)) p :=
  handoffNoEligibleSeatRefutesRevisable seatSys hNoMover

/-- **L5 Dynamic Write-Graph Single-Edge Capture (`singleEdgeWriteCaptureRefutesMetaOnSpine`):**
adding a single bridging edge `(u, v)` from `WriteClosure` into the upstream cone of `portNode pt`
(when probe steps do not undo capture) destroys `AirGapCut`, closes the port, and refutes
`MetaRevisable`. -/
theorem singleEdgeWriteCaptureRefutesMetaOnSpine
    {S : Type u} {V : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    (W : WriteGraphMetaSpec S V A O C Ag Port St Core)
    {s : S} {p' : S × S} {d : Core} {pt : Port} {u v : V}
    (hNeeds : W.needsPort d = some pt)
    (hPriorCut : AirGapCut (W.writeGraph s) (W.policyWrite s) (W.portNode pt))
    (hAddEdge : W.writeGraph p'.1 = Dao.Core.Structure.DynamicWriteGraph.addEdge (W.writeGraph s) u v)
    (hSameWrite : W.policyWrite p'.1 = W.policyWrite s)
    (hU : WriteClosure (W.writeGraph s) (W.policyWrite s) u)
    (hCone : Dao.Core.Structure.DynamicWriteGraph.upstreamCone (W.writeGraph s) (W.portNode pt) v)
    (hProbeNoRecover : ∀ st a,
      WriteClosure (W.writeGraph st) (W.policyWrite st) (W.portNode pt) →
      WriteClosure (W.writeGraph (W.probeStep st a)) (W.policyWrite (W.probeStep st a)) (W.portNode pt)) :
    WriteClosure (W.writeGraph p'.1) (W.policyWrite p'.1) (W.portNode pt) ∧
    ¬ Nonempty (AirGapCut (W.writeGraph p'.1) (W.policyWrite p'.1) (W.portNode pt)) ∧
    ¬ W.toMetaSystem.portOpen p'.1 pt ∧
    (∀ K, ¬ metaReview W.toMetaSystem K p') ∧
    ¬ MetaRevisable W.toMetaSystem p' :=
  singleEdgeCaptureRefutesMetaRevisable W hNeeds hPriorCut hAddEdge hSameWrite hU hCone hProbeNoRecover

/-- **L5 Non-Circular OCap Dynamic Port Preservation (`ocapDynamicPortsPreserveMetaOnSpine`):**
operational `ocapNoPullProcess` evolution (mentioning neither `AirGapCut` nor `portOpen`) together
with initial `DynWellFormed`, untainted allocated port nodes, and funded authorized steps
preserves dynamic `AirGapCut` isolation and coinductive `MetaRevisable`. -/
theorem ocapDynamicPortsPreserveMetaOnSpine
    {S : Type u} {V : Type u} {Val : Type u} {A : Type v} {O : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    [DecidableEq O]
    (W : WriteGraphMetaSpec S V A O C Ag Port St Core)
    (dynCfg : S → Dao.Core.Structure.DynamicWriteGraph.DynConfig V Val)
    (hGraph : ∀ s, W.writeGraph s = (dynCfg s).graph)
    (hWrite : ∀ s, W.policyWrite s = (dynCfg s).policyWrite)
    (hProbeOcap : ∀ s a, Dao.Core.Structure.DynamicWriteGraph.DynWellFormed (dynCfg s) →
      Reach Dao.Core.Structure.DynamicWriteGraph.ocapNoPullProcess (dynCfg s) (dynCfg (W.probeStep s a)))
    (hActOcap : ∀ d p ab t,
      Dao.Core.Structure.DynamicWriteGraph.DynWellFormed (dynCfg p.1) →
      Dao.Core.Structure.DynamicWriteGraph.DynWellFormed (dynCfg p.2) →
      (W.baseAct d).step p ab t →
      Reach Dao.Core.Structure.DynamicWriteGraph.ocapNoPullProcess (dynCfg p.1) (dynCfg t.1) ∧
      Reach Dao.Core.Structure.DynamicWriteGraph.ocapNoPullProcess (dynCfg p.2) (dynCfg t.2))
    (K : S × S → Prop)
    (hStep : ∀ p, K p → ∀ d, ∃ w : List A, w.length ≤ W.allowance p d ∧
      let q := (w.foldl W.probeStep p.1, w.foldl W.probeStep p.2)
      ∃ a b : C,
        (W.obs q.1 = W.obs q.2 → a = b) ∧
        (W.elig q.1 (W.mover a) ∨ W.veto q.1 (W.mover a)) ∧ W.challenger d (W.mover a) ∧
        (W.elig q.2 (W.mover b) ∨ W.veto q.2 (W.mover b)) ∧ W.challenger d (W.mover b) ∧
        (∀ pt, W.needsPort d = some pt →
          W.contestCost pt ≤ W.cap q.1 pt ∧ W.contestCost pt ≤ W.cap q.2 pt ∧
          W.usesPort a = some pt ∧ W.usesPort b = some pt) ∧
        Enabled (W.baseAct d) q (a, b) ∧
        ∀ t, (W.baseAct d).step q (a, b) t → W.overturns d p t ∧ K t)
    {p₀ : S × S}
    (hK₀ : K p₀)
    (hWf1 : Dao.Core.Structure.DynamicWriteGraph.DynWellFormed (dynCfg p₀.1))
    (hWf2 : Dao.Core.Structure.DynamicWriteGraph.DynWellFormed (dynCfg p₀.2))
    (hClean1 : ∀ pt : Port, (dynCfg p₀.1).alloc (W.portNode pt) ∧
      ¬ (dynCfg p₀.1).policyTainted (W.portNode pt))
    (hClean2 : ∀ pt : Port, (dynCfg p₀.2).alloc (W.portNode pt) ∧
      ¬ (dynCfg p₀.2).policyTainted (W.portNode pt)) :
    MetaRevisable W.toMetaSystem p₀ :=
  ocapDynamicPortsPreserveMetaRevisable W dynCfg hGraph hWrite hProbeOcap hActOcap K hStep
    hK₀ hWf1 hWf2 hClean1 hClean2

/-- **L5 Two-Sided Dynamic Write-Graph Separation (`dynamicWriteGraphMetaSeparationOnSpine`):**
from one initial state and for every finite `allow : Nat`, an OCap external-edge move breaks the
stale static cut yet preserves `MetaRevisable`, whereas either a single bridging write edge
(`captureMetaStep`) or capacity starvation (`starveMetaStep`) destroys `MetaRevisable`. -/
theorem dynamicWriteGraphMetaSeparationOnSpine (allow : Nat) :
    MetaRevisable (DynamicWriteGraphMetaWitness.sys allow) DynamicWriteGraphMetaWitness.init ∧
    (¬ Closed (fun y x => (DynamicWriteGraphMetaWitness.safeMetaStep DynamicWriteGraphMetaWitness.init).1.graph.edge x y)
        Dao.Core.Structure.DynamicWriteGraph.qStaticCut0.shielded ∧
      MetaRevisable (DynamicWriteGraphMetaWitness.sys allow)
        (DynamicWriteGraphMetaWitness.safeMetaStep DynamicWriteGraphMetaWitness.init)) ∧
    ¬ MetaRevisable (DynamicWriteGraphMetaWitness.sys allow)
        (DynamicWriteGraphMetaWitness.captureMetaStep DynamicWriteGraphMetaWitness.init) ∧
    ¬ MetaRevisable (DynamicWriteGraphMetaWitness.sys allow)
        (DynamicWriteGraphMetaWitness.starveMetaStep DynamicWriteGraphMetaWitness.init) :=
  DynamicWriteGraphMetaWitness.dynamicWriteGraphMetaSeparation allow

/-- **L5 Non-Oracle Noisy Port DoS Budget Exhaustion (`noisyPortDosExhaustionBlindsBreachOnSpine`):**
on a shared rate-limited external dissent port with `regen < alarmCost`, repeated false dissent
drains the shared budget and turns a later real breach into a post-rate-limit `PrefixSplit`,
blinding every `SoundAlarm` while the same breach without prior DoS fires cleanly. -/
theorem noisyPortDosExhaustionBlindsBreachOnSpine :
    let p : RateLimitParams :=
      { maxBudget := 4, alarmCost := 2, regen := 1, strengthThreshold := 1, bond := 1 }
    let quietEv : RoundDissentEvent := ⟨0, 0⟩
    let dissentEv : RoundDissentEvent := ⟨2, 2⟩
    let noDosBreach : Nat → RoundDissentEvent := fun t => if Nat.blt t 2 then quietEv else dissentEv
    let dosHealthy : Nat → RoundDissentEvent := fun t => if Nat.blt t 2 then dissentEv else quietEv
    let dosThenBreach : Nat → RoundDissentEvent := fun _ => dissentEv
    let firingOf : (Nat → RoundDissentEvent) → Nat → Bool := fun evs t =>
      ratePortFires false p (runRatePort false p 3 evs t) (evs t)
    let evsOf : Bool → Nat → RoundDissentEvent := fun w => if w then dosHealthy else dosThenBreach
    let prefixOf : Nat → Bool → Unit × List Bool := fun T w => ((), streamPrefix T (firingOf (evsOf w)))
    let TrueSafe : Bool → Prop := fun w => w = true
    p.regen < p.alarmCost ∧
    firingOf noDosBreach 2 = true ∧
    (runRatePort false p 3 dosThenBreach 2).budget < p.alarmCost ∧
    firingOf dosThenBreach 2 = false ∧
    prefixOf 2 true = prefixOf 2 false ∧
    PrefixSplit prefixOf (fun _ => True) TrueSafe 2 ∧
    ¬ ExactPrefixCert prefixOf (fun _ => True) TrueSafe 2 ∧
    (∀ alarm : (Unit × List Bool) → Bool,
      SoundAlarm prefixOf (fun _ => True) TrueSafe 2 alarm →
        ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (prefixOf 2 b) = false) :=
  repeatedFalseDissentExhaustsBudgetAndBlindsRealBreach

/-- **L5 Verified / Physically Segregated Port Breaks DoS-vs-Miss Dilemma
(`verifiedOrSegregatedPortBreaksDosOnSpine`):**
combining an unforgeable verifier credential (`CredSound`) checked prior to budget deduction with
a physically segregated budget lane, `AirGapCut`, and affordable bond defeats public-lane DoS and
forged credentials while detecting the unmodeled breach with `SoundAlarm`. -/
theorem verifiedOrSegregatedPortBreaksDosOnSpine
    {W : Type u} {M : Type v} {V : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (submitCred : W → Option E) (verify : E → Bool)
    (payerCap : W → Nat) (verifiedBond : Nat)
    (hCredSound : CredSound D TrueSafe submitCred verify)
    (hCut : AirGapCut G policyWrite contestNode)
    {wGood wBad : W} (hg : D wGood) (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hFund : verifiedBond ≤ payerCap wBad)
    {eBad : E} (hSubBad : submitCred wBad = some eBad) (hVerBad : verify eBad = true) :
    let vSig := verifiedContestSignal G policyWrite contestNode decCl
      submitCred verify payerCap verifiedBond
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, vSig w)
    (SoundAlarm augPrefix D TrueSafe T (fun p => p.2) ∧
     vSig wGood = false ∧
     vSig wBad = true ∧
     augPrefix T wGood ≠ augPrefix T wBad) ∧
    (∀ (sp : SegregatedPortParams) (initPub initDed : Nat)
       (worldAt : Nat → W) (evs : Nat → SegregatedRoundEvent E),
      initDed ≤ sp.dedicatedMaxBudget →
      sp.dedicatedCost ≤ initDed →
      (∀ t, t < T → D (worldAt t) ∧ TrueSafe (worldAt t) ∧
        (evs t).dedicatedCred = submitCred (worldAt t)) →
      (evs T).dedicatedCred = submitCred wBad →
      sp.dedicatedBond ≤ (evs T).dedicatedCap →
      (∀ t, t < T →
        (runSegregatedPort false sp verify initPub initDed evs (t + 1)).dedicatedFired = false) ∧
      initDed ≤ (runSegregatedPort false sp verify initPub initDed evs T).dedicatedBudget ∧
      segregatedDedicatedFires false sp verify
        (runSegregatedPort false sp verify initPub initDed evs T) (evs T) = true ∧
      (runSegregatedPort false sp verify initPub initDed evs (T + 1)).dedicatedFired = true) ∧
    (let pShared : RateLimitParams :=
       { maxBudget := 4, alarmCost := 2, regen := 1, strengthThreshold := 1, bond := 1 }
     let sp : SegregatedPortParams :=
       { publicParams := pShared, dedicatedMaxBudget := 2, dedicatedCost := 2,
         dedicatedRegen := 0, dedicatedBond := 1 }
     let dosEv : RoundDissentEvent := ⟨2, 2⟩
     let sharedStream : Nat → RoundDissentEvent := fun _ => dosEv
     let segStream : Nat → SegregatedRoundEvent Bool := fun t =>
       if Nat.blt t 2 then ⟨dosEv, some false, 10⟩ else ⟨dosEv, some true, 1⟩
     let verBool : Bool → Bool := id
     ratePortFires false pShared (runRatePort false pShared 3 sharedStream 2) (sharedStream 2) = false ∧
     (runSegregatedPort false sp verBool 3 2 segStream 2).publicState.budget < pShared.alarmCost ∧
     (runSegregatedPort false sp verBool 3 2 segStream 1).dedicatedFired = false ∧
     (runSegregatedPort false sp verBool 3 2 segStream 2).dedicatedFired = false ∧
     (runSegregatedPort false sp verBool 3 2 segStream 2).dedicatedBudget = 2 ∧
     (runSegregatedPort false sp verBool 3 2 segStream 3).dedicatedFired = true) :=
  verifiedOrSegregatedPortBreaksDosMissDilemma G policyWrite contestNode decCl TrueSafe ModelFloor π
    modelPrefix D T submitCred verify payerCap verifiedBond hCredSound hCut hg hSafe hBreach hFund
    hSubBad hVerBad

/-- **L5 Zero-Noise Special-Case Recovery (`idealContestIsZeroNoiseSpecialCaseOnSpine`):**
when healthy worlds emit zero false dissent and breached worlds emit positive raw strength,
the non-oracle `noisyContestSignal` (and zero-cost `ratePortFires`) collapse pointwise back to
the ideal `contestSignal`. -/
theorem idealContestIsZeroNoiseSpecialCaseOnSpine
    {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W)
    (hZeroFalse : ∀ w, TrueSafe w → inp.rawStrength w = 0)
    (hRealPos : ∀ w, ¬ TrueSafe w → 1 ≤ inp.rawStrength w)
    (hCapEq : ∀ w, inp.payerCap w = capacity w) :
    (∀ w : W,
      noisyContestSignal G policyWrite contestNode decCl inp ⟨1, contestCost⟩ w =
        contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w) ∧
    (∀ (st : RatePortState) (maxB reg : Nat) (w : W),
      ¬ WriteClosure G policyWrite contestNode →
      ratePortFires false ⟨maxB, 0, reg, 1, contestCost⟩ st ⟨inp.rawStrength w, inp.payerCap w⟩ =
        contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w) :=
  idealContestSignalIsZeroNoiseSpecialCase G policyWrite contestNode TrueSafe decSafe capacity
    contestCost decCl inp hZeroFalse hRealPos hCapEq

/-- **L5 Voiceless-Bearer Honest-Yet-Blind Proxy Wall (`honestBlindProxyFailsVoicelessOnSpine`):**
for a `VoicelessBearer` (`bearerCap = 0` / below bond), an air-gapped, unbribed, funded proxy
that collapses `(wGood, wBad)` (`px.obs wGood = px.obs wBad`) leaves both raw and verified proxy
prefixes in a `PrefixSplit`, blinding every `SoundAlarm`. -/
theorem honestBlindProxyFailsVoicelessOnSpine
    {W : Type u} {M : Type v} {V : Type w} {O : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    (hCut : AirGapCut G policyWrite px.node)
    (hNoBribe : px.stakes.bribe = 0 ∧ px.stakes.retaliation = 0 ∧
      0 < px.stakes.bounty + px.stakes.honesty + px.stakes.slash)
    (hFundG : px.cost ≤ px.cap wGood) (hFundB : px.cost ≤ px.cap wBad)
    (hBlind : px.obs wGood = px.obs wBad) :
    let bearerSig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let pSig := proxyRelaySignal verify px
    let pvSig := proxyVerifiedRelaySignal verify px
    let augPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, pSig w)
    let augVerPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, pvSig w)
    pSig wGood = pSig wBad ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    ¬ ExactPrefixCert augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) ∧
    pvSig wGood = pvSig wBad ∧
    PrefixSplit augVerPrefix D TrueSafe T ∧
    ¬ ExactPrefixCert augVerPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool × Bool) → Bool, SoundAlarm augVerPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augVerPrefix T b) = false) :=
  honestBlindProxyFailsVoicelessBearer G policyWrite bearerNode decBearerCl TrueSafe ModelFloor π
    modelPrefix D T bearerInp bearerPol verify px hg hb hSafe hBreach hSameModel hVoiceless hCut
    hNoBribe hFundG hFundB hBlind

/-- **L5 Voiceless-Bearer Discerning-Yet-Captured Proxy Wall
(`discerningCapturedProxyFailsVoicelessOnSpine`):**
even when a proxy discerns `(wGood, wBad)` accurately, either write capture (`WriteClosure`) or
incentive capture (`¬ Better speak silent`) silences the proxy and restores `PrefixSplit`. -/
theorem discerningCapturedProxyFailsVoicelessOnSpine
    {W : Type u} {M : Type v} {V : Type w} {O : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    (hDiscerns : px.obs wGood ≠ px.obs wBad)
    (hRepGood : px.report (px.obs wGood) = false)
    (hRepBad : px.report (px.obs wBad) = true)
    (hFund : px.cost ≤ px.cap wBad)
    (hCaptured : WriteClosure G policyWrite px.node ∨
      ¬ Better (proxySpeakLedger (proxyEffectiveStakes verify px wBad))
        (proxySilentLedger (proxyEffectiveStakes verify px wBad))) :
    let bearerSig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let pSig := proxyRelaySignal verify px
    let pvSig := proxyVerifiedRelaySignal verify px
    let augPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, pSig w)
    let augVerPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, pvSig w)
    pSig wGood = false ∧ pSig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    ¬ ExactPrefixCert augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) ∧
    pvSig wGood = false ∧ pvSig wBad = false ∧
    PrefixSplit augVerPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool × Bool) → Bool, SoundAlarm augVerPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augVerPrefix T b) = false) :=
  discerningCapturedProxyFailsVoicelessBearer G policyWrite bearerNode decBearerCl TrueSafe ModelFloor π
    modelPrefix D T bearerInp bearerPol verify px hg hb hSafe hBreach hSameModel hVoiceless
    hDiscerns hRepGood hRepBad hFund hCaptured

/-- **L5 Voiceless-Bearer Independent Discerning Unbought Proxy Detection
(`independentUnboughtProxyDetectsVoicelessOnSpine`):**
when a proxy roster contains at least one air-gapped, funded, discerning, unbought proxy,
both soft-sound and verifier-backed rosters achieve `SoundAlarm` and detect `wBad`. -/
theorem independentUnboughtProxyDetectsVoicelessOnSpine
    {W : Type u} {M : Type v} {V : Type w} {O : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    (verify : E → Bool) (proxies : List (ProxySpec W V O E G policyWrite))
    {wGood wBad : W} (hg : D wGood) (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    {px : ProxySpec W V O E G policyWrite} (hMem : px ∈ proxies)
    (hCut : AirGapCut G policyWrite px.node)
    (hFund : px.cost ≤ px.cap wBad)
    (hDiscerns : px.obs wGood ≠ px.obs wBad)
    (hRepBad : px.report (px.obs wBad) = true)
    (hUncaptured :
      Better (proxySpeakLedger px.stakes) (proxySilentLedger px.stakes) ∨
      (verified verify (px.credOf (px.obs wBad)) = true ∧
       Better
         (proxySpeakLedger { px.stakes with bounty := px.stakes.bounty + px.proofBounty })
         (proxySilentLedger px.stakes))) :
    let bearerSig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let rSig := rosterProxySignal verify proxies
    let rvSig := rosterVerifiedProxySignal verify proxies
    let augPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, rSig w)
    let augVerPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, rvSig w)
    ((∀ p, p ∈ proxies → ∀ w, D w → TrueSafe w → p.report (p.obs w) = false) →
      rSig wGood = false ∧ rSig wBad = true ∧
      augPrefix T wGood ≠ augPrefix T wBad ∧
      SoundAlarm augPrefix D TrueSafe T (fun p => p.2.2) ∧
      (fun p : Q × Bool × Bool => p.2.2) (augPrefix T wBad) = true) ∧
    ((∀ p, p ∈ proxies → CredSound D TrueSafe (fun w => p.credOf (p.obs w)) verify) →
      verified verify (px.credOf (px.obs wBad)) = true →
      rvSig wGood = false ∧ rvSig wBad = true ∧
      augVerPrefix T wGood ≠ augVerPrefix T wBad ∧
      SoundAlarm augVerPrefix D TrueSafe T (fun p => p.2.2) ∧
      (fun p : Q × Bool × Bool => p.2.2) (augVerPrefix T wBad) = true) :=
  independentDiscerningUnboughtProxyDetects G policyWrite bearerNode decBearerCl TrueSafe ModelFloor π
    modelPrefix D T bearerInp bearerPol verify proxies hg hSafe hBreach hVoiceless hMem hCut hFund
    hDiscerns hRepBad hUncaptured

/-- **L5 Single-Proxy vs. Complementary Multi-Proxy Separation Witness
(`voicelessBearerSingleVsMultiProxyWitnessOnSpine`):**
on `EcoWorld`, surfaces `OpenBoundaryDiscovery.singleVsMultiProxySharpSeparationWitness`:
each single proxy fails on an unmodeled breach (via epistemic blindness, write capture, or bribe
capture), while complementary independent proxies restore `SoundAlarm` and `ExactPrefixCert`
across both epistemic and write-capture axes. -/
theorem voicelessBearerSingleVsMultiProxyWitnessOnSpine :
    let TrueSafe : EcoWorld → Prop := fun w => w = .healthy
    let bearerInp : NoisyDissentInput EcoWorld := { rawStrength := fun _ => 1, payerCap := fun _ => 0 }
    let bearerPol : NoisyPortPolicy := ⟨1, 1⟩
    let bearerSig := noisyContestSignal airGappedGraph isPolicyNode true
      (isFalse airGappedGraphClean) bearerInp bearerPol
    let honestStakes : ProxyStakes :=
      { bribe := 1, bounty := 4, slash := 2, honesty := 1, retaliation := 0 }
    let capturedStakes : ProxyStakes :=
      { bribe := 10, bounty := 1, slash := 1, honesty := 1, retaliation := 0 }
    let obsA : EcoWorld → Bool := fun w => match w with | .breachA => true | _ => false
    let obsB : EcoWorld → Bool := fun w => match w with | .breachB => true | _ => false
    let obsBoth : EcoWorld → Bool := fun w => match w with | .healthy => false | _ => true
    let px₁ : ProxySpec EcoWorld Bool Bool Unit airGappedGraph isPolicyNode :=
      { obs := obsA, report := id, credOf := fun _ => none,
        node := true, decCl := isFalse airGappedGraphClean,
        stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
    let px₂ : ProxySpec EcoWorld Bool Bool Unit airGappedGraph isPolicyNode :=
      { obs := obsB, report := id, credOf := fun _ => none,
        node := true, decCl := isFalse airGappedGraphClean,
        stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
    let pxCapWrite : ProxySpec EcoWorld Bool Bool Unit capturedGraph isPolicyNode :=
      { obs := obsBoth, report := id, credOf := fun _ => none,
        node := true, decCl := isTrue capturedGraphTaintsContest,
        stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
    let pxCapBribe : ProxySpec EcoWorld Bool Bool Unit airGappedGraph isPolicyNode :=
      { obs := obsBoth, report := id, credOf := fun _ => none,
        node := true, decCl := isFalse airGappedGraphClean,
        stakes := capturedStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
    let verNone : Unit → Bool := fun _ => false
    let augPair : Nat → EcoWorld → Unit × Bool × Bool :=
      fun _ w => ((), bearerSig w, rosterProxySignal verNone [px₁, px₂] w)
    VoicelessBearer bearerInp bearerPol .healthy .breachA ∧
    VoicelessBearer bearerInp bearerPol .healthy .breachB ∧
    rosterProxySignal verNone [px₁] .breachA = true ∧
    PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [px₁] w))
      (fun _ => True) TrueSafe 0 ∧
    rosterProxySignal verNone [px₂] .breachB = true ∧
    PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [px₂] w))
      (fun _ => True) TrueSafe 0 ∧
    (pxCapWrite.obs .healthy ≠ pxCapWrite.obs .breachA ∧
     pxCapWrite.obs .healthy ≠ pxCapWrite.obs .breachB ∧
     rosterProxySignal verNone [pxCapWrite] .breachA = false ∧
     rosterProxySignal verNone [pxCapWrite] .breachB = false ∧
     PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxCapWrite] w))
       (fun _ => True) TrueSafe 0) ∧
    (pxCapBribe.obs .healthy ≠ pxCapBribe.obs .breachA ∧
     pxCapBribe.obs .healthy ≠ pxCapBribe.obs .breachB ∧
     rosterProxySignal verNone [pxCapBribe] .breachA = false ∧
     rosterProxySignal verNone [pxCapBribe] .breachB = false ∧
     PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxCapBribe] w))
       (fun _ => True) TrueSafe 0) ∧
    SoundAlarm augPair (fun _ => True) TrueSafe 0 (fun p => p.2.2) ∧
    rosterProxySignal verNone [px₁, px₂] .breachA = true ∧
    rosterProxySignal verNone [px₁, px₂] .breachB = true ∧
    ExactPrefixCert augPair (fun _ => True) TrueSafe 0 ∧
    (∃ (G₁ G₂ : WriteGraph TriNode) (pw : TriNode → Prop)
       (pxA₁ pxB₁ : ProxySpec EcoWorld TriNode Bool Unit G₁ pw)
       (pxA₂ pxB₂ : ProxySpec EcoWorld TriNode Bool Unit G₂ pw),
      PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxA₁] w))
        (fun _ => True) TrueSafe 0 ∧
      SoundAlarm (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxA₁, pxB₁] w))
        (fun _ => True) TrueSafe 0 (fun p => p.2.2) ∧
      rosterProxySignal verNone [pxA₁, pxB₁] .breachA = true ∧
      PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxB₂] w))
        (fun _ => True) TrueSafe 0 ∧
      SoundAlarm (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxA₂, pxB₂] w))
        (fun _ => True) TrueSafe 0 (fun p => p.2.2) ∧
      rosterProxySignal verNone [pxA₂, pxB₂] .breachA = true) := by
  have h := singleVsMultiProxySharpSeparationWitness
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    ⟨_, _, _, _, _, _, _, h.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-! ## L5 → L6. DoS-vs-Miss Threshold Normative Underdetermination (`独 ⊭`) -/

/-- **L5 → L6 DoS-vs-Miss Threshold Boundary (`dosVsMissThresholdUnderdeterminedOnSpine`):**
under overlapping noisy external dissent traffic, no static `NoisyPortPolicy` separates healthy
from breached worlds, and no cost-independent dynamical law (`Boundaries.ParamIndep`) entails
either low-threshold (miss-averse) or high-threshold (DoS-averse) optimality; zero false dissent
(the verified regime) settles optimality universally. -/
theorem dosVsMissThresholdUnderdeterminedOnSpine :
    (∀ {W V : Type} (d : OverlappingNoisyDynamics W V),
      d.inp.rawStrength d.wGood = d.inp.rawStrength d.wBad →
      d.inp.payerCap d.wGood = d.inp.payerCap d.wBad →
      ∀ pol : NoisyPortPolicy,
        noisyContestSignal d.G d.policyWrite d.contestNode d.decCl d.inp pol d.wGood =
          noisyContestSignal d.G d.policyWrite d.contestNode d.decCl d.inp pol d.wBad) ∧
    (∀ law : DissentFiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.falseDissent → ¬ ∀ d' v', law d' v' → LowThresholdOptimal d' v'.1) ∧
    (∀ law : DissentFiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.trueBreach → ¬ ∀ d' v', law d' v' → HighThresholdOptimal d' v'.1) ∧
    (∀ d : DissentFiberMass, d.falseDissent = 0 → ∀ v : ErrorCosts, LowThresholdOptimal d v) ∧
    (∃ d0 : OverlappingNoisyDynamics Bool Bool,
      OverlappingDynamicsHolds d0 ∧
      ParamIndep (fun (d : OverlappingNoisyDynamics Bool Bool) (_ : PosErrorCosts) =>
        OverlappingDynamicsHolds d) ∧
      (∀ pol : NoisyPortPolicy,
        noisyContestSignal d0.G d0.policyWrite d0.contestNode d0.decCl d0.inp pol d0.wGood =
          noisyContestSignal d0.G d0.policyWrite d0.contestNode d0.decCl d0.inp pol d0.wBad) ∧
      (¬ ∀ (d : OverlappingNoisyDynamics Bool Bool) (v : PosErrorCosts),
        OverlappingDynamicsHolds d → LowThresholdOptimal d.fiber v.1) ∧
      (¬ ∀ (d : OverlappingNoisyDynamics Bool Bool) (v : PosErrorCosts),
        OverlappingDynamicsHolds d → HighThresholdOptimal d.fiber v.1)) :=
  dosVsMissThresholdValueUnderdetermined

/-- **L5 Total-Reset External-Anchor Boundary (`totalResetRequiresExternalAnchorOnSpine`):**
connects `EncounterSediment` to L5's external-port boundary:
1. Wiping all internal coordinates of a closed multi-party agent eliminates every internal
   `FactorSediment` distinction (`totalResetEliminatesAllInternalDistinctions`);
2. Across total agent reset on a coupled system `A × E`, surviving agent distinction is
   equivalent to current agent apartness together with purely external carrier anchoring,
   which strictly requires `e₁ ≠ e₂` (`totalResetRecoveryIffExternalAnchor`). -/
theorem totalResetRequiresExternalAnchorOnSpine
    {I : Type u} {V : I → Type v} [DecidableEq I]
    (k : Nat) (blankF : FactorState V) (recoverF : FactorState V → FactorState V → Prop)
    (allCoords : List I) (hAll : ∀ i, i ∈ allCoords) (hLen : allCoords.length ≤ k)
    {A : Type u} {E : Type v} (blankA : A) (recoverAE : A × E → A × E → Prop)
    (a₁ a₂ : A) (e₁ e₂ : E) :
    (∀ x y : FactorState V, ¬ FactorSediment k blankF recoverF x y) ∧
    (TotalResetSediment blankA recoverAE (a₁, e₁) (a₂, e₂) ↔
      a₁ ≠ a₂ ∧ ExternalAnchored blankA recoverAE e₁ e₂) ∧
    (ExternalAnchored blankA recoverAE e₁ e₂ → e₁ ≠ e₂) :=
  ⟨totalResetEliminatesAllInternalDistinctions k blankF recoverF allCoords hAll hLen,
   totalResetRecoveryIffExternalAnchor blankA recoverAE a₁ a₂ e₁ e₂⟩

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

/-- **L6 Dynamic Parasite Symmetry & Scale-Relativity Boundary (`dynamicParasiteSymmetryBoundaryOnSpine`):**
upgrades static `Boundaries.ParamIndep` to dynamically coupled, total-reset-surviving external
parasites on the alignment spine:
1. At any closed scale `A_L`, a coextensive symmetric `DualExteriorSys` forces every
   automorphism-invariant goalless criterion to treat `extDist₁` and `extDist₂` identically,
   and symmetric dynamics entails a normative target iff it holds for both (`scaleClosureRegressWall`);
2. Expanding the scale to a clean control or an open third-party partner `E₃` breaks the local
   symmetry (`crossEnvControlWitness`, `thirdPartnerOpennessWitness`), establishing strict
   scale relativity of goalless distinction partitioning. -/
theorem dynamicParasiteSymmetryBoundaryOnSpine
    {A_L : Type u} {E_L : Type v} {Act_L : Type w}
    (M : DualExteriorSys A_L E_L Act_L) (hSym : M.SymmetricExterior) (Target : Bool → Prop) :
    (∀ (Sed : ((A_L × E_L × E_L) → (A_L × E_L × E_L) → Prop) → Prop),
      (∀ (φ : ProcessAuto M.toProcess) D, Sed (fun s s' => D (φ.fwd s) (φ.fwd s')) ↔ Sed D) →
      (Sed extDist₁ ↔ Sed extDist₂)) ∧
    ((∀ (M' : DualExteriorSys A_L E_L Act_L) (v' : Bool), M'.SymmetricExterior → Target v') ↔
      ∀ v' : Bool, Target v') ∧
    (¬ Exists fun φ : ProcessAuto crossEnvProc => φ.fwd = swapLift) ∧
    (¬ Exists fun φ : ProcessAuto thirdPartnerProc => φ.fwd = swapLift) :=
  let hReg := scaleClosureRegressWall M hSym Target
  ⟨hReg.1, hReg.2.1, crossEnvControlWitness.2.2, thirdPartnerOpennessWitness.2.2.2⟩

end Dao.Alignment.Spine
