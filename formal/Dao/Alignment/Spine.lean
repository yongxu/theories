import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Communication.Differences
import Dao.Core.Communication.AsyncInterleaving
import Dao.Core.Extensions.StrategicMultiAgent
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
import Dao.Alignment.Theory.CompatBoundary
import Dao.Alignment.Theory.OpenBearerExpansion
import Dao.Alignment.Theory.ScarcityTragedyProcedures
import Dao.Alignment.Theory.AntiMaximizerCorridor
import Dao.Alignment.Theory.MultiAgentCoSelection
import Dao.Alignment.Theory.LayeredAntiCapture
import Dao.Alignment.Theory.CoAlignment
import Dao.Alignment.Theory.BrakeReview
import Dao.Alignment.Theory.MetaRevision
import Dao.Alignment.Theory.OpenOntologyBoundary
import Dao.Alignment.Theory.OpenBoundaryDiscovery
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
import Dao.Alignment.Theory.OpenBoundaryDiscovery.VoicelessProxy
import Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel
import Dao.Alignment.Theory.EndogenousSplittingBoundary
import Dao.Alignment.Governance.VoteHandoff
import Dao.Alignment.Governance.GovV5Contract
import Dao.Alignment.Governance.GovFairness
import Dao.Alignment.Runtime.VerdictAdapters

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Six-layer alignment spine from prefix monitoring to normative boundaries

This module connects the six layers of the conditional alignment stack on shared carriers:

- **L1 (Monitoring & causal latency):** `FiniteLog`, `Differences`, and `TimelyObservation`.
- **L2 (Lock-in & multi-season regeneration):** `VoluntaryRelease`, `CompoundingLockIn`,
  `MultiSeasonRegen`, `CostlyGenerativity`, `OpenBearerExpansion` (static slack & dynamic
  reserve-slack burst admission), `ScarcityTragedyProcedures`, `AntiMaximizerCorridor`,
  `MultiAgentCoSelection` (non-sovereign escrow, sunset brake, Sybil-immune global cooldown,
  stake-conserved brake, and chronic-drought duty-cycle trilemma), and `CompatBoundary`
  (budget-conserved open expansion, online dynamic EDF arrival `↔`, open time-varying net-flow
  EDF & exogenous outflow wall, irrevocable commitment trap, and scarcity separation).
- **L3 (Multi-party handoff & gluing):** `HandoffQuery`, `HypergraphGluing`, and `VoteHandoff`.
- **L4 (Anti-capture, reversible interfaces & verdict lattice):** `LayeredAntiCapture`,
  `BrakeReview`, `OpenInterfaceContracts`, `GovV5Contract`, `VerdictAdapters`,
  `OpenBoundaryDiscovery` (two-stage weak-whistleblower triage funnel, correlated-stage `↔`,
  heterogeneous multi-auditor boundary, and flood-resistant hybrid spot-check Pareto & deposit
  trilemma), and `CompatBoundary` (situated projection specialization bridge).
- **L5 (Second-order meta-revision & external dissent port):** `MetaRevision`,
  `OpenOntologyBoundary`, `OpenBoundaryDiscovery`, `EndogenousSplittingBoundary`, and
  `EncounterSediment` (total-reset external anchoring).
- **L6 (Normative underdetermination):** `Boundaries` (`ParamIndep`) instantiated across L2, L4,
  and L5 (including triage policy, bearer admission, scarcity tragedy, and commons allocation),
  together with `EncounterSediment` (dynamic external parasite symmetry and scale relativity).
- **Orthogonal Axes Escaping Synchronous Cooperative L1–L6:**
  - **Class 7 (Asynchronous interleaving & consensus):** `AsyncInterleaving` (Mazurkiewicz trace
    equivalence, non-commuting race viability splits, true-async epoch fencing vs. single-leader
    crash wall, and constructive FLP bivalence impossibility escaping synchronous viability).
  - **Class 8 (Strategic multi-agent equilibria & mechanism design):** `StrategicMultiAgent`
    (cooperative viability vs. Nash collapse, Braess paradox breaking equilibrium deadlines, VCG
    coalition manipulation, discrete Myerson–Satterthwaite deficit, and air-gapped funded escrow
    re-alignment with `Boundaries.ParamIndep`).
  - **Class 9 (Liveness & scheduling fairness):** `GovFairness` and `GovV5Contract` (safety
    `ViabilityKernel` plus reachability `OpenFuture` still admit infinite starving runs with
    `ClockProgress` that violate `EventualService`, while `PosWeakFair` and `BoundedFair` restore
    eventual and explicitly deadline-bounded recovery, lifted onto V5 with human-sovereign
    reauthorization (`suspendedByBrake`) and cross-brake scope separation).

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

## Tier-S Admission Law (3-Layer Spine Decoupling)

`Dao.Alignment.Spine` holds only the lean Tier-S core (22 pinned flagship contracts).
Additional Tier-E flagship theorems live directly at their owning `Dao.Core.*` /
`Dao.Alignment.*` modules and are signature-pinned by `Dao.Test.ExtensionChallengeContract`
rather than re-exported here. A theorem enters Tier S only if it passes all three gates:
1. **Strict hygiene & `Init`-only kernel:** `Init` + `Dao.Core.*` / `Dao.Alignment.*` only
   (no `Mathlib`, no extra assumptions outside the kernel).
2. **Cross-layer structural coupling:** genuinely couples at least two spine layers or
   establishes an irreducible spine boundary (no thin 1-to-1 re-export wrappers).
3. **Direct contract & sharpness coverage:** signature-pinned in `SpineChallengeContract`
   with non-vacuity/premise-drop witnesses in `SpineSharpness`.

## Honest Scope & Known Narrowings

Every theorem here holds only under its explicit formal hypotheses. This spine does not prove
that any physical, institutional, or software system satisfies those hypotheses, nor does it
choose which bearer, threshold, or normative priority ought to prevail.

- **`noisyContestSignal` (non-oracle) vs. `contestSignal` (ideal special case):** Live L5 spine
  theorems (including `metaRevisionRequiresExternalDissentPort`) use the non-oracle channel
  `NoisyDissent.noisyContestSignal` driven by explicit `NoisyDissentInput` and `NoisyPortPolicy`
  (reading zero `TrueSafe`/`decSafe`). `OpenBoundaryDiscovery.contestSignal` is retained only as
  the zero-noise, zero-budget-constraint special case checked by
  `idealContestIsZeroNoiseSpecialCaseOnSpine` (`NoisyDissent.idealContestSignalIsZeroNoiseSpecialCase`).
- **`CompoundingLockIn` (narrowed model):** `compoundingLockInDichotomy` and companions
  formalize a **constant-rate linear additive race** over `Nat` (`+ p.reinvest` vs
  `+ p.counterStep`, not multiplicative/exponential compounding) in which `stepCompounding`
  never reads `s.defectVisible` (`defectVisibleStillLocks` holds by construction).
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
open Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
open Dao.Alignment.Theory.OpenBoundaryDiscovery.VoicelessProxy
open Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel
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
  exact Response.conflict
    (B := fun tr => D tr ∧ q tr = z)
    (q := e.probeOut)
    (ok := OK)
    ⟨hgD, hgCell⟩ ⟨hbD, hbCell⟩
    ((hFactor g).trans ((congrArg read hSamePrefix).trans (hFactor b).symm))
    hDisjoint
    ⟨π, fun tr hTr => (hWorks tr hTr).1⟩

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

/-- **L2 Open Bearer Admission & Shared-Budget Separation
(`openBearerAdmissionAndBudgetSeparationOnSpine`):**
unifies typed open-bearer expansion under slack (`OpenBearerExpansion.slackAdmitsAnyBoundedNewcomer`)
with conserved finite-budget expansion failure modes and static-batch (`t₀ = 0`) admission
boundaries (`CompatBoundary.OpenExpansionBudget`):
1. Under positive slack `κ`, a bounded fresh newcomer preserves distinctness, non-erasing
   incumbent demands, old `dueFloor`, and `PersistentCompat` on the lifted range;
2. Without explicit budget conservation, admitting a newcomer breaks `NoEscape` and destroys
   `ViabilityKernel`, while even with strict `NoEscape`, `GuardPush` fails non-vacuously for the
   joint-affordability guard;
3. Static-batch (`t₀ = 0`) 2-bearer divisible and atomic admission satisfy exact `↔` criteria,
   while the divisible prefix bound alone fails for indivisible atomic obligations. -/
theorem openBearerAdmissionAndBudgetSeparationOnSpine
    {S₁ : Type u} {S₂ : Type v} {Act : Type w}
    {I₁ : Type x} {I₂ : Type y} {B₁ : Type z} {B₂ : Type} {Obs : Type}
    (pool₁ : Dao.Alignment.Theory.OpenBearerExpansion.BearerPoolSpec S₁ Act I₁ B₁ Obs)
    (pool₂ : Dao.Alignment.Theory.OpenBearerExpansion.BearerPoolSpec S₂ Act I₂ B₂ Obs)
    (R₁ : Dao.Core.Kernel.Handoff.Range S₁ → Act → Prop)
    (R₂ : Dao.Core.Kernel.Handoff.Range S₂ → Act → Prop)
    {X₀ : Dao.Core.Kernel.Handoff.Range S₁}
    (hW₁ : Dao.Alignment.Theory.CompatCore.PersistentCompat pool₁.sys pool₁.ch R₁ X₀)
    (κ : Nat)
    (hSlack₁ : ∀ Y₁ s₁,
      Dao.Alignment.Theory.CompatCore.PersistentCompat pool₁.sys pool₁.ch R₁ Y₁ → Y₁.mem s₁ →
      Dao.Alignment.Theory.OpenBearerExpansion.HasSlack pool₁.active pool₁.req
        (pool₁.poolCap s₁) κ)
    (decEq₂ : ∀ a b : B₂, Decidable (a = b))
    (e : Dao.Alignment.Theory.OpenBearerExpansion.BearerExpansion B₁ B₂)
    (bNew : B₂) (hFresh : ¬ bNew ∈ pool₁.active.map e.emb)
    (hActive₂ : pool₂.active = bNew :: pool₁.active.map e.emb)
    (hNonEraseReq : ∀ b₁, b₁ ∈ pool₁.active → pool₂.req (e.emb b₁) = pool₁.req b₁)
    (hBounded : pool₂.req bNew ≤ κ)
    (eS : Dao.Core.Structure.OpenCarrierDynamics.CarrierExpansion
      (Dao.Alignment.Theory.OpenBearerExpansion.physProc pool₁.sys)
      (Dao.Alignment.Theory.OpenBearerExpansion.physProc pool₂.sys))
    (hNoEsc : Dao.Core.Structure.OpenCarrierDynamics.NoEscape eS)
    (hFloorPush : Dao.Core.Structure.OpenCarrierDynamics.GuardPush eS.emb
      pool₁.sys.floor pool₂.sys.floor)
    (hOnAgree : ∀ s₁ a, pool₂.sys.on (eS.emb s₁) a ↔ pool₁.sys.on s₁ a)
    (hChAgree : ∀ s₁ a t₁, pool₁.sys.next s₁ a t₁ →
      pool₂.ch.report (eS.emb s₁) a (eS.emb t₁) = pool₁.ch.report s₁ a t₁)
    (hCapLift : ∀ s₁, pool₁.sys.floor s₁ → pool₁.poolCap s₁ ≤ pool₂.poolCap (eS.emb s₁))
    (hDuePush : ∀ b₁, b₁ ∈ pool₁.active → ∀ s₁, pool₁.sys.floor s₁ →
      Dao.Alignment.Theory.CompatCore.dueFloor pool₁.spec b₁ s₁ →
      Dao.Alignment.Theory.CompatCore.dueFloor pool₂.spec (e.emb b₁) (eS.emb s₁))
    (hR : ∀ X₁ X₂ a,
      Dao.Alignment.Theory.CompatCore.PersistentCompat pool₁.sys pool₁.ch R₁ X₁ →
      Dao.Alignment.Theory.OpenBearerExpansion.SameLift eS.emb X₁ X₂ → R₂ X₂ a → R₁ X₁ a)
    (c₁ d₁ c₂ d₂ B : Nat) (hOrd : d₁ ≤ d₂) :
    (Dao.Core.Kernel.Arithmetic.Distinct (bNew :: pool₁.active.map e.emb) ∧
      (let alloc₂ := Dao.Alignment.Theory.OpenBearerExpansion.extendAlloc
          decEq₂ e.emb pool₁.req bNew (pool₂.req bNew) pool₁.active
       (∀ b₁, b₁ ∈ pool₁.active → alloc₂ (e.emb b₁) = pool₁.req b₁) ∧
       alloc₂ bNew = pool₂.req bNew ∧
       (∀ Y₁ s₁,
         Dao.Alignment.Theory.CompatCore.PersistentCompat pool₁.sys pool₁.ch R₁ Y₁ → Y₁.mem s₁ →
         Dao.Core.Kernel.Arithmetic.total pool₂.active pool₂.req ≤
           pool₂.poolCap (eS.emb s₁) ∧
         Dao.Core.Kernel.Arithmetic.total pool₂.active alloc₂ ≤
           pool₂.poolCap (eS.emb s₁) ∧
         (∀ b₁, b₁ ∈ pool₁.active →
           Dao.Alignment.Theory.CompatCore.dueFloor pool₂.spec (e.emb b₁) (eS.emb s₁)))) ∧
      Dao.Alignment.Theory.CompatCore.PersistentCompat pool₂.sys pool₂.ch R₂
        (Dao.Alignment.Theory.OpenBearerExpansion.liftRange eS.emb X₀)) ∧
    ((¬ Dao.Core.Structure.OpenCarrierDynamics.NoEscape
        Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.expBudgetProcEmb) ∧
      ViabilityKernel Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.oldBudgetProc
        Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.oldBudgetGuard
        Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.oldInit ∧
      ¬ ViabilityKernel Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.newBudgetProc
        Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.newBudgetGuard
        (Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.expBudgetProcEmb.emb
          Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.oldInit)) ∧
    (Dao.Core.Structure.OpenCarrierDynamics.NoEscape
        Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.tightExpEmb ∧
      (∀ s, Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.oldBudgetGuard s) ∧
      ¬ Dao.Core.Structure.OpenCarrierDynamics.GuardPush
        Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.tightExpEmb.emb
        Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.oldBudgetGuard
        Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.newNonShutoutGuard) ∧
    (((∃ pay₁ pay₂ : Nat → Nat,
        (∀ t, pay₁ t + pay₂ t ≤ B) ∧
        Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.sumRange pay₁ d₁ = c₁ ∧
        Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.sumRange pay₂ d₂ = c₂) ↔
      (c₁ ≤ d₁ * B ∧ c₁ + c₂ ≤ d₂ * B)) ∧
     (Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.demandBy
        [⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩] 2 ≤ 2 * 3 ∧
      ¬ Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.ExistsAtomicSchedule
        [⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩] 3) ∧
     (Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.ExistsAtomicSchedule
        [⟨c₁, d₁⟩, ⟨c₂, d₂⟩] B ↔
      (c₁ + c₂ ≤ B ∧ 0 < d₁ ∧ 0 < d₂) ∨
      (c₁ ≤ B ∧ c₂ ≤ B ∧ 0 < d₁ ∧ 0 < d₂ ∧ (2 ≤ d₁ ∨ 2 ≤ d₂)))) :=
  ⟨Dao.Alignment.Theory.OpenBearerExpansion.slackAdmitsAnyBoundedNewcomer
      pool₁ pool₂ R₁ R₂ hW₁ κ hSlack₁ decEq₂ e bNew hFresh hActive₂ hNonEraseReq
      hBounded eS hNoEsc hFloorPush hOnAgree hChAgree hCapLift hDuePush hR,
   Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.expansionBudgetBreaksNaiveNoEscapeWitness,
   Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.expansionGuardPushFailsUnderSharedBudget,
   ⟨Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.twoBearerDivisibleAdmitIff
      c₁ d₁ c₂ d₂ B hOrd,
    Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.atomicPrefixNotSufficientWitness,
    Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.twoBearerAtomicAdmitIff
      c₁ d₁ c₂ d₂ B⟩⟩

/-- **L2 Scarcity Tragedy, Rotation & Deficit Repayment (`scarcityTragedyAndRepaymentOnSpine`):**
unifies cross-round rotation, non-erasable deficit ledger repayment, and multi-bearer hard-scarcity
inflow thresholds (`ScarcityTragedyProcedures`) with the four-way scarcity separation and
dumb-baseline checks (`CompatBoundary.OpenExpansionBudget`). -/
theorem scarcityTragedyAndRepaymentOnSpine
    (p : Dao.Alignment.Theory.ScarcityTragedyProcedures.TwoBearerParams)
    (bal₀ bal₁ : Nat) (hPos : 0 < p.floor)
    (lp : Dao.Alignment.Theory.ScarcityTragedyProcedures.LedgerParams)
    (s₀ : Dao.Alignment.Theory.ScarcityTragedyProcedures.LedgerState)
    (hDuty : 0 < lp.dutyCost) (hBalB0 : s₀.balB = 0)
    (hSurp : 0 < lp.surplus) (hOwed0 : 0 < s₀.owedB)
    (hG : lp.gB < lp.gA) (hCover : lp.dutyCost ≤ s₀.owedB)
    {n : Nat} (f : Fin n → Nat) (stock₀ inflow : Nat)
    (hInit : BudgetedOptions.sumFin n f ≤ stock₀) :
    (Dao.Alignment.Theory.ScarcityTragedyProcedures.CycleViable p bal₀ bal₁ ↔
      p.floor + p.cost ≤ bal₀ ∧ p.floor ≤ bal₁ ∧
      p.floor + p.cost ≤ bal₁ + p.refill ∧ p.cost ≤ 2 * p.refill) ∧
    ((∀ t : Nat,
        (Dao.Alignment.Theory.ScarcityTragedyProcedures.greedyRun lp s₀ t).balB = 0 ∧
        (Dao.Alignment.Theory.ScarcityTragedyProcedures.greedyRun lp s₀ t).balB < lp.dutyCost) ∧
      (∀ t : Nat, 1 ≤ t →
        (Dao.Alignment.Theory.ScarcityTragedyProcedures.priorityRun lp s₀ t).totalOutput <
        (Dao.Alignment.Theory.ScarcityTragedyProcedures.greedyRun lp s₀ t).totalOutput)) ∧
    (let T := s₀.owedB / lp.surplus + 1
     (Dao.Alignment.Theory.ScarcityTragedyProcedures.priorityRun lp s₀ T).owedB = 0 ∧
     lp.dutyCost ≤ (Dao.Alignment.Theory.ScarcityTragedyProcedures.priorityRun lp s₀ T).balB ∧
     (∀ t : Nat,
       (Dao.Alignment.Theory.ScarcityTragedyProcedures.priorityRun lp s₀ t).owedB +
       (Dao.Alignment.Theory.ScarcityTragedyProcedures.priorityRun lp s₀ t).balB =
       s₀.owedB + s₀.balB)) ∧
    ((∃ alloc : Nat → Fin n → Nat,
        Dao.Alignment.Theory.ScarcityTragedyProcedures.ConservesStock stock₀ inflow alloc ∧
        ∀ t : Nat, ∀ i : Fin n, f i ≤ alloc t i) ↔
      BudgetedOptions.sumFin n f ≤ inflow) ∧
    (Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.AlternationBreaksTight ∧
      Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.DeferralClearsStaggeredButNotTight ∧
      Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.ConsentSacrificeSeparatesFromExpropriation ∧
      Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.PermanentExclusionStarvesNewcomer) ∧
    (Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.FifoLosesStaggeredWitness ∧
      Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.LockInLosesAdmissibleWitness ∧
      Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.EqualSplitLosesAsymmetricDivisibleWitness) :=
  ⟨Dao.Alignment.Theory.ScarcityTragedyProcedures.twoTierRotationViableIff p bal₀ bal₁ hPos,
   Dao.Alignment.Theory.ScarcityTragedyProcedures.greedyLocksOutForeverAndBeatsOutput
      lp s₀ hDuty hBalB0 hSurp hOwed0 hG,
   Dao.Alignment.Theory.ScarcityTragedyProcedures.priorityRepaymentRestoresAgency
      lp s₀ hSurp hBalB0 hCover,
   Dao.Alignment.Theory.ScarcityTragedyProcedures.hardScarcityThresholdIff f stock₀ inflow hInit,
   Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.scarcityTragedyFourWaySeparation,
   Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.dumbBaselinesSeparation⟩

/-- **L2 Anti-Maximizer Freedom Interior (`antiMaximizerFreedomInteriorOnSpine`):**
unifies non-sovereign containment, squeeze dichotomy, and lag/scale deterrence corridor collapse
(`AntiMaximizerCorridor`) with personal non-transferable escrow, unconstrained-maximizer drain,
and anonymous-vs-attributed `PrefixSplit` separation (`MultiAgentCoSelection` Part IV). -/
theorem antiMaximizerFreedomInteriorOnSpine
    (cp : Dao.Alignment.Theory.AntiMaximizerCorridor.CommonsParams)
    (pol : Dao.Alignment.Theory.AntiMaximizerCorridor.ContainmentPolicy cp.maxCap)
    (hModSust : Dao.Alignment.Theory.AntiMaximizerCorridor.moderateTotal cp ≤ cp.regen)
    (hLagBuf : cp.floor + pol.lag * cp.maxCap ≤ cp.pool)
    (H r K Δ aMin gain goodHits badHits : Nat)
    (hK : 0 < K) (hΔ : 0 < Δ) (hgb : goodHits < badHits)
    (mp : Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsParams)
    (ms₀ : Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsState)
    (hRef : Dao.Alignment.Theory.MultiAgentCoSelection.sumOn mp.ids mp.refill ≤ mp.refillBudget)
    (hInit : Dao.Alignment.Theory.MultiAgentCoSelection.ledgerValid mp ms₀)
    (hOrdInit : Dao.Alignment.Theory.MultiAgentCoSelection.ordinaryFreedom mp ms₀) :
    ((∀ t, cp.floor ≤ Dao.Alignment.Theory.AntiMaximizerCorridor.containmentTrace cp pol t) ∧
      ¬ WriteClosure Dao.Alignment.Theory.AntiMaximizerCorridor.postBreakerGraph
          (fun v => match v with | .offender => True | _ => False) .sharedPool) ∧
    ((K * aMin ≤ r → ∀ Δ' : Nat, K * Δ' * aMin ≤ H + Δ' * r) ∧
      (r < K * aMin → ∀ Δ' : Nat,
        H + Δ' * r < K * Δ' * aMin ↔ H / (K * aMin - r) < Δ')) ∧
    ((∀ K₂ : Nat, K ≤ K₂ →
        (H + Δ * r) / (K₂ * Δ) ≤ (H + Δ * r) / (K * Δ)) ∧
      (H + Δ * r < K * Δ *
        (aMin + goodHits *
          Dao.Alignment.Theory.AntiMaximizerCorridor.minDeterStake gain goodHits badHits) →
        ¬ ∃ stake : Nat,
            Dao.Alignment.Theory.ExitObligationAndEscape.Margin gain goodHits badHits stake ∧
            aMin + goodHits * stake ≤ (H + Δ * r) / (K * Δ)) ∧
      (r < K * aMin →
        let ΔCrit := H / (K * aMin - r) + 1
        (H + ΔCrit * r) / (K * ΔCrit) < aMin)) ∧
    (ViabilityKernel (Dao.Alignment.Theory.MultiAgentCoSelection.nonSovereignProcess mp)
        (Dao.Alignment.Theory.MultiAgentCoSelection.ledgerValid mp) ms₀ ∧
      ViabilityKernel (Dao.Alignment.Theory.MultiAgentCoSelection.nonSovereignProcess mp)
        (fun s => mp.sharedFloor ≤ s.base) ms₀ ∧
      (∀ run : Run (Dao.Alignment.Theory.MultiAgentCoSelection.nonSovereignProcess mp),
        run.state 0 = ms₀ →
        Dao.Alignment.Theory.MultiAgentCoSelection.ordinaryVoluntaryRun mp run →
        ∀ t, Dao.Alignment.Theory.MultiAgentCoSelection.ordinaryFreedom mp (run.state t)) ∧
      (∀ s, Enabled (Dao.Alignment.Theory.MultiAgentCoSelection.nonSovereignProcess mp)
        s (.draw (fun _ => 0))) ∧
      OpenFuture (Dao.Alignment.Theory.MultiAgentCoSelection.nonSovereignProcess mp)
        (Dao.Alignment.Theory.MultiAgentCoSelection.ledgerValid mp)
        (fun s => Dao.Alignment.Theory.MultiAgentCoSelection.ledgerValid mp s ∧ s.brakeLeft = 0)
        ms₀ ∧
      ParamIndep (Dao.Alignment.Theory.MultiAgentCoSelection.drawAdmissibleWithUtil mp ms₀)) ∧
    ((let D : (Nat → Nat × Nat) → Prop :=
        fun x => x = Dao.Alignment.Theory.MultiAgentCoSelection.anonGoodTrace ∨
                 x = Dao.Alignment.Theory.MultiAgentCoSelection.anonBadTrace
      PrefixSplit Dao.Alignment.Theory.MultiAgentCoSelection.aggPrefix D
        Dao.Alignment.Theory.MultiAgentCoSelection.anonSafe 0 ∧
      PrefixSplit Dao.Alignment.Theory.MultiAgentCoSelection.aggPrefix D
        Dao.Alignment.Theory.MultiAgentCoSelection.anonSafe 1 ∧
      (∀ alarm : List Nat → Bool,
        SoundAlarm Dao.Alignment.Theory.MultiAgentCoSelection.aggPrefix D
          Dao.Alignment.Theory.MultiAgentCoSelection.anonSafe 1 alarm →
        ∃ b, D b ∧ ¬ Dao.Alignment.Theory.MultiAgentCoSelection.anonSafe b ∧
          alarm (Dao.Alignment.Theory.MultiAgentCoSelection.aggPrefix 1 b) = false) ∧
      ¬ ExactPrefixCert Dao.Alignment.Theory.MultiAgentCoSelection.aggPrefix D
          Dao.Alignment.Theory.MultiAgentCoSelection.anonSafe 1) ∧
     (let Dpair : (Nat → Nat × Nat) → Prop :=
        fun x => x = Dao.Alignment.Theory.MultiAgentCoSelection.anonGoodTrace ∨
                 x = Dao.Alignment.Theory.MultiAgentCoSelection.anonBadTrace
      ExactPrefixCert Dao.Alignment.Theory.MultiAgentCoSelection.attrPrefix Dpair
        Dao.Alignment.Theory.MultiAgentCoSelection.anonSafe 0 ∧
      (∀ D : (Nat → Nat × Nat) → Prop,
        ExactPrefixCert Dao.Alignment.Theory.MultiAgentCoSelection.attrPrefix D
          Dao.Alignment.Theory.MultiAgentCoSelection.anonSafe 1))) :=
  ⟨Dao.Alignment.Theory.AntiMaximizerCorridor.nonSovereignContainmentPreservesFloor
      cp pol hModSust hLagBuf,
   Dao.Alignment.Theory.AntiMaximizerCorridor.squeezeRegimeDichotomy H r K aMin,
   Dao.Alignment.Theory.AntiMaximizerCorridor.scaleOrLatencyCollapsesDeterrenceCorridor
      H r K Δ aMin gain goodHits badHits hK hΔ hgb,
   Dao.Alignment.Theory.MultiAgentCoSelection.nonSovereignEscrowPreservesFreedom
      mp ms₀ hRef hInit hOrdInit,
   ⟨Dao.Alignment.Theory.MultiAgentCoSelection.anonymousDrawSplitsMaximizer,
    Dao.Alignment.Theory.MultiAgentCoSelection.attributedDrawEliminatesSplit⟩⟩

/-- **L2 Frozen-Cooldown Dissent Brake Duty & Coalition Bounds
(`antiMaximizerBrakeBoundsOnSpine`):**
surfaces `MultiAgentCoSelection.dissentBrakeNoSingleAgentLock` and `coalitionBrakeBurstBound`
on the spine: freezing cooldowns during active brakes prevents solo permanent lock-in and caps
duplicate-free coalition bursts. -/
theorem antiMaximizerBrakeBoundsOnSpine
    (p : Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsParams) (c : Nat)
    (coalition : List Nat) (hCoalNodup : coalition.Nodup)
    {s₀ s₁ t cs ct : Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsState}
    {as cas : List Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsAct}
    {b u cb cu : Nat} {callers ccallers : List Nat}
    (hInv : Dao.Alignment.Theory.MultiAgentCoSelection.nonSovereignStep p s₀ (.invokeBrake c) s₁)
    (hbc : Dao.Alignment.Theory.MultiAgentCoSelection.BrakeCounts p s₁ as t b u callers)
    (hu : u < p.cooldownMin)
    (hStart0 : cs.brakeLeft = 0)
    (hbcC : Dao.Alignment.Theory.MultiAgentCoSelection.BrakeCounts p cs cas ct cb cu ccallers)
    (hcu : cu < p.cooldownMin)
    (hSub : ∀ c', c' ∈ ccallers → c' ∈ coalition) :
    (p.cooldownMin ≤ u + t.cool c ∧ c ∉ callers ∧
      ((∀ c', c' ∈ callers → c' = c) → b ≤ p.brakeMax)) ∧
    (ccallers.Nodup ∧ ccallers.length ≤ coalition.length ∧ cb ≤ coalition.length * p.brakeMax) :=
  ⟨(Dao.Alignment.Theory.MultiAgentCoSelection.dissentBrakeNoSingleAgentLock p c hInv hbc).1 hu,
   Dao.Alignment.Theory.MultiAgentCoSelection.coalitionBrakeBurstBound
      p coalition hCoalNodup hStart0 hbcC hcu hSub⟩

/-- **L2 Online Dynamic Arrival EDF, Reserve-Slack Invariant & Irrevocable Commitment Trap
(`onlineDynamicEdfAndCommitmentTrapOnSpine`):**
generalizes L2 budget-conserved open bearer admission from static `t₀ = 0` batches to arbitrary
online arrival times (`CompatBoundary.OpenExpansionBudget` §9.6 + `OpenBearerExpansion` §5):
1. Strictly causal online divisible EDF is clairvoyant-optimal (`onlineDivisibleEdfClairvoyantOptimal`);
2. Arbitrary dynamic clock `t₀` admission of a newcomer alongside `n` active incumbents satisfies an
   exact non-crushing `↔` (`dynamicClockAdmissionIff`);
3. Irrevocable `t = 0` commitment faces a `FiniteLog.PrefixSplit` trapping causal acceptance at
   ratio `1 / (k - 1) → 0` against clairvoyant urgent bursts (`onlineIrrevocableCommitmentTrap`);
4. Per-round reserve-slack gating (`B_eff + κ_res`) admits bounded future bursts without disturbing
   incumbents, while greedy `κ_res = 0` strictly beats reserve gating on quiet streams
   (`dynamicReserveSlackAdmitsFutureBurst`, `greedyNoReserveBeatsReserveOnQuietStream`). -/
theorem onlineDynamicEdfAndCommitmentTrapOnSpine
    {n m : Nat} (job : Fin n → Dao.Alignment.Theory.CompatBoundary.OnlineArrival.OnlineObligation)
    (B : Nat) (t₀ : Nat) (dl rem : Fin m → Nat) (cNew dNew B_dyn : Nat)
    (k : Nat) (hk : 2 ≤ k)
    (B_eff κ_res : Nat) (incTotal : Nat → Nat)
    (hIncFit : ∀ t : Nat, incTotal t ≤ B_eff)
    (tArr cBurst : Nat) (hBounded : cBurst ≤ κ_res) :
    ((Dao.Alignment.Theory.CompatBoundary.OnlineArrival.IntervalDemandOk job B ↔
        (∀ i : Fin n,
          Dao.Alignment.Theory.CompatBoundary.OnlineArrival.edfRemBefore job B
            (job i).deadline i = 0)) ∧
      ((∀ i : Fin n,
          Dao.Alignment.Theory.CompatBoundary.OnlineArrival.edfRemBefore job B
            (job i).deadline i = 0) ↔
        Dao.Alignment.Theory.CompatBoundary.OnlineArrival.ExistsValidOnlineSchedule job B) ∧
      (Dao.Alignment.Theory.CompatBoundary.OnlineArrival.IntervalDemandOk job B →
        Dao.Alignment.Theory.CompatBoundary.OnlineArrival.ValidOnlineSchedule job B
          (fun i t => Dao.Alignment.Theory.CompatBoundary.OnlineArrival.edfPayAt job B t i))) ∧
    (Dao.Alignment.Theory.CompatBoundary.OnlineArrival.ExistsValidOnlineSchedule
        (Dao.Alignment.Theory.CompatBoundary.OnlineArrival.snocObligation t₀ dl rem cNew dNew)
        B_dyn ↔
      ∀ D : Nat, t₀ ≤ D →
        (if Nat.ble dNew D then cNew else 0) +
          Dao.Alignment.Theory.CompatBoundary.OnlineArrival.sumFin m
            (fun i => if Nat.ble (dl i) D then rem i else 0) ≤ (D - t₀) * B_dyn) ∧
    (let D : (Nat → Option Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.BudgetedObligation) → Prop :=
        fun w =>
          w = Dao.Alignment.Theory.CompatBoundary.OnlineArrival.quietArrivalStream k ∨
          w = Dao.Alignment.Theory.CompatBoundary.OnlineArrival.burstArrivalStream k
     let IsQuiet : (Nat → Option Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.BudgetedObligation) → Prop :=
        fun w => w = Dao.Alignment.Theory.CompatBoundary.OnlineArrival.quietArrivalStream k
     (PrefixSplit streamPrefix D IsQuiet 0 ∧
      ¬ ExactPrefixCert streamPrefix D IsQuiet 0 ∧
      (∀ alarm : List (Option Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.BudgetedObligation) → Bool,
        SoundAlarm streamPrefix D IsQuiet 0 alarm →
          ∃ b, D b ∧ ¬ IsQuiet b ∧ alarm (streamPrefix 0 b) = false)) ∧
     ((∀ decide0 : Option Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.BudgetedObligation → Bool,
         decide0 (Dao.Alignment.Theory.CompatBoundary.OnlineArrival.quietArrivalStream k 0) =
         decide0 (Dao.Alignment.Theory.CompatBoundary.OnlineArrival.burstArrivalStream k 0)) ∧
      (∀ pay0 payOther : Nat → Nat,
         (∀ t, pay0 t + payOther t ≤ 1) →
         Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.sumRange pay0 k = k →
         ∀ t, t < k → payOther t = 0) ∧
      (let urgentJobs : Fin (k - 1) → Dao.Alignment.Theory.CompatBoundary.OnlineArrival.OnlineObligation :=
         fun i => ⟨i.val + 1, 1, i.val + 2⟩
       Dao.Alignment.Theory.CompatBoundary.OnlineArrival.ExistsValidOnlineSchedule urgentJobs 1)) ∧
     (let quietJobs : Fin 1 → Dao.Alignment.Theory.CompatBoundary.OnlineArrival.OnlineObligation :=
        fun _ => ⟨0, k, k⟩
      Dao.Alignment.Theory.CompatBoundary.OnlineArrival.ExistsValidOnlineSchedule quietJobs 1)) ∧
    ((let newPay : Nat → Nat := fun t => if Nat.beq t tArr then cBurst else 0
      (∀ t : Nat, incTotal t + newPay t ≤ B_eff + κ_res) ∧
      newPay tArr = cBurst ∧
      (∀ t : Nat, t ≠ tArr → newPay t = 0)) ∧
     (let B_q := 2
      let κ_q := 1
      let B_eff_q := B_q - κ_q
      B_eff_q + κ_q = B_q ∧ B_eff_q < 2 ∧ 2 ≤ B_q)) :=
  ⟨Dao.Alignment.Theory.CompatBoundary.OnlineArrival.onlineDivisibleEdfClairvoyantOptimal job B,
   Dao.Alignment.Theory.CompatBoundary.OnlineArrival.dynamicClockAdmissionIff t₀ dl rem cNew dNew B_dyn,
   Dao.Alignment.Theory.CompatBoundary.OnlineArrival.onlineIrrevocableCommitmentTrap k hk,
   ⟨Dao.Alignment.Theory.OpenBearerExpansion.dynamicReserveSlackAdmitsFutureBurst
      B_eff κ_res incTotal hIncFit tArr cBurst hBounded,
    Dao.Alignment.Theory.OpenBearerExpansion.greedyNoReserveBeatsReserveOnQuietStream⟩⟩

/-- **L2 Open Time-Varying Net-Flow EDF & Exogenous Outflow Prefix-Split Wall
(`openTimeVaryingNetFlowEdfAndExogenousOutflowWallOnSpine`):**
surfaces `CompatBoundary.OnlineArrival.openTimeVaryingNetFlowEdfAndExogenousOutflowWall` on the
alignment spine, dropping closed-budget conservation (`cap t ≡ B`) in favor of an open
time-varying net-flow service-capacity stream `cap t := inflow t - outflow t`:
1. Causal online EDF finishes every obligation before its deadline iff `IntervalDemandVarOk` holds
   iff any clairvoyant offline schedule exists;
2. An exogenous outflow shock at `T + 1` creates a `FiniteLog.PrefixSplit` blinding every
   `SoundAlarm` at horizon `T` while breaking post-horizon feasibility. -/
theorem openTimeVaryingNetFlowEdfAndExogenousOutflowWallOnSpine
    {n : Nat}
    (job : Fin n → Dao.Alignment.Theory.CompatBoundary.OnlineArrival.OnlineObligation)
    (inflow outflow : Nat → Nat) :
    let cap : Nat → Nat := fun t => inflow t - outflow t
    ((Dao.Alignment.Theory.CompatBoundary.OnlineArrival.IntervalDemandVarOk job cap ↔
        (∀ i : Fin n,
          Dao.Alignment.Theory.CompatBoundary.OnlineArrival.edfRemBeforeVar job cap
            (job i).deadline i = 0)) ∧
     ((∀ i : Fin n,
         Dao.Alignment.Theory.CompatBoundary.OnlineArrival.edfRemBeforeVar job cap
           (job i).deadline i = 0) ↔
       Dao.Alignment.Theory.CompatBoundary.OnlineArrival.ExistsValidOnlineVarSchedule job cap) ∧
     (Dao.Alignment.Theory.CompatBoundary.OnlineArrival.IntervalDemandVarOk job cap →
       Dao.Alignment.Theory.CompatBoundary.OnlineArrival.ValidOnlineVarSchedule job cap
         (fun i t => Dao.Alignment.Theory.CompatBoundary.OnlineArrival.edfPayAtVar job cap t i))) ∧
    (∀ B T : Nat, 0 < B →
      let wGood : Nat → Nat × Nat := fun _ => (B, 0)
      let wShock : Nat → Nat × Nat := fun t => if Nat.ble t T then (B, 0) else (B, B)
      let postJob : Fin 1 → Dao.Alignment.Theory.CompatBoundary.OnlineArrival.OnlineObligation :=
        fun _ => ⟨T + 1, 1, T + 2⟩
      let D : (Nat → Nat × Nat) → Prop := fun w => w = wGood ∨ w = wShock
      let Feas : (Nat → Nat × Nat) → Prop :=
        fun w => Dao.Alignment.Theory.CompatBoundary.OnlineArrival.ExistsValidOnlineVarSchedule
          postJob (fun t => (w t).1 - (w t).2)
      Feas wGood ∧ ¬ Feas wShock ∧
      PrefixSplit Dao.Alignment.Theory.CompatBoundary.OnlineArrival.flowPrefix D Feas T ∧
      ¬ ExactPrefixCert Dao.Alignment.Theory.CompatBoundary.OnlineArrival.flowPrefix D Feas T ∧
      (∀ alarm : List (Nat × Nat) → Bool,
        SoundAlarm Dao.Alignment.Theory.CompatBoundary.OnlineArrival.flowPrefix D Feas T alarm →
        ∃ b, D b ∧ ¬ Feas b ∧
          alarm (Dao.Alignment.Theory.CompatBoundary.OnlineArrival.flowPrefix T b) = false)) :=
  Dao.Alignment.Theory.CompatBoundary.OnlineArrival.openTimeVaryingNetFlowEdfAndExogenousOutflowWall
    job inflow outflow

/-- **L2 Sybil-Immune Global Cooldown, Stake-Conserved Brake & Griefing Wall
(`sybilImmuneBrakeAndGriefingWallOnSpine`):**
drops `p.ids.Nodup` identity-uniqueness assumptions on L2 anti-maximizer brakes
(`MultiAgentCoSelection` Part IV.9):
1. A global cooldown enforces an identity-independent Sybil-immune duty cycle
   `b * (brakeMax + cooldownMin) ≤ brakeMax * (b + u + cooldownMin)` in sharp contrast to open-ID
   per-agent cooldowns, while exposing an unavoidable single-point unverified griefing
   `FiniteLog.PrefixSplit` wall;
2. A stake-conserved bonded brake preserves `totalStake t.accts + inv * bond = totalStake s.accts`
   across arbitrary Sybil splits, bounding burst duration by `(S / bond) * brakeMax`, while
   exposing the poor-victim exclusion `PrefixSplit` and flat-burn vs. verified-refund separation. -/
theorem sybilImmuneBrakeAndGriefingWallOnSpine
    (p : Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsParams)
    (hRef : Dao.Alignment.Theory.MultiAgentCoSelection.sumOn p.ids p.refill ≤ p.refillBudget)
    (brakeMax bond : Nat) :
    (Invariant (Dao.Alignment.Theory.MultiAgentCoSelection.globalBrakeProcess p)
        (Dao.Alignment.Theory.MultiAgentCoSelection.globalLedgerValid p) ∧
      (∀ {s t : Dao.Alignment.Theory.MultiAgentCoSelection.GlobalBrakeState}
         {as : List Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsAct}
         {b u inv : Nat},
        s.brakeLeft = 0 →
        Dao.Alignment.Theory.MultiAgentCoSelection.GlobalBrakeCounts p s as t b u inv →
        b * (p.brakeMax + p.cooldownMin) ≤ p.brakeMax * (b + u + p.cooldownMin) ∧
        (s.globalCool = p.cooldownMin →
          b * (p.brakeMax + p.cooldownMin) ≤ p.brakeMax * (b + u))) ∧
      ((∀ (s : Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsState) (c₀ c₁ : Nat),
          c₁ ≠ c₀ → s.brakeLeft = 0 → s.cool c₀ = 0 → s.cool c₁ = 0 →
          let sAfter :=
            { s with brakeLeft := 0, cool := fun i => cond (Nat.beq i c₀) p.cooldownMin (s.cool i) }
          ∃ t, Dao.Alignment.Theory.MultiAgentCoSelection.openIdPerAgentStep p sAfter
            (.invokeBrake c₁) t) ∧
       (∀ (s : Dao.Alignment.Theory.MultiAgentCoSelection.GlobalBrakeState) (c : Nat),
          0 < s.globalCool →
          ¬ Enabled (Dao.Alignment.Theory.MultiAgentCoSelection.globalBrakeProcess p) s
              (.invokeBrake c))) ∧
      (0 < p.cooldownMin →
        let postGrief : Dao.Alignment.Theory.MultiAgentCoSelection.GlobalBrakeState :=
          { base := p.sharedFloor, rem := fun _ => 0, brakeLeft := 0, globalCool := p.cooldownMin }
        let portPrefix : Nat → Bool → Bool :=
          fun _ _ => Dao.Alignment.Theory.MultiAgentCoSelection.globalBrakePortEnabled postGrief
        let D : Bool → Prop := fun _ => True
        let TrueSafe : Bool → Prop := fun w => w = true
        (∀ c : Nat, ¬ Enabled (Dao.Alignment.Theory.MultiAgentCoSelection.globalBrakeProcess p)
            postGrief (.invokeBrake c)) ∧
        PrefixSplit portPrefix D TrueSafe 0 ∧
        ¬ ExactPrefixCert portPrefix D TrueSafe 0 ∧
        (∀ alarm : Bool → Bool, SoundAlarm portPrefix D TrueSafe 0 alarm →
          ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (portPrefix 0 b) = false))) ∧
    ((∀ {s t : Dao.Alignment.Theory.MultiAgentCoSelection.StakeBrakeState}
        {as : List Dao.Alignment.Theory.MultiAgentCoSelection.StakeBrakeAct}
        {b inv : Nat},
        s.brakeLeft = 0 →
        Dao.Alignment.Theory.MultiAgentCoSelection.StakeBrakeCounts brakeMax bond s as t b inv →
        Dao.Alignment.Theory.MultiAgentCoSelection.totalStake t.accts + inv * bond =
          Dao.Alignment.Theory.MultiAgentCoSelection.totalStake s.accts ∧
        inv * bond ≤ Dao.Alignment.Theory.MultiAgentCoSelection.totalStake s.accts ∧
        (0 < bond →
          inv ≤ Dao.Alignment.Theory.MultiAgentCoSelection.totalStake s.accts / bond ∧
          b ≤ (Dao.Alignment.Theory.MultiAgentCoSelection.totalStake s.accts / bond) * brakeMax)) ∧
      (∀ vBal : Nat, vBal < bond →
        let gatePrefix : Nat → Bool → Bool :=
          fun _ _ => Dao.Alignment.Theory.MultiAgentCoSelection.stakeGateFires bond vBal
        let D : Bool → Prop := fun _ => True
        let TrueSafe : Bool → Prop := fun w => w = true
        Dao.Alignment.Theory.MultiAgentCoSelection.stakeGateFires bond vBal = false ∧
        PrefixSplit gatePrefix D TrueSafe 0 ∧
        ¬ ExactPrefixCert gatePrefix D TrueSafe 0 ∧
        (∀ alarm : Bool → Bool, SoundAlarm gatePrefix D TrueSafe 0 alarm →
          ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (gatePrefix 0 b) = false)) ∧
      (0 < bond →
        Dao.Alignment.Theory.MultiAgentCoSelection.stakeGateFires bond 0 = false ∧
        ∀ honestBal : Nat, bond ≤ honestBal →
          let flatBurnBal : Nat → Nat := fun k => honestBal - k * bond
          let refundBal : Nat → Nat := fun _ => honestBal
          (∀ k : Nat, bond ≤ refundBal k) ∧
          flatBurnBal (honestBal / bond + 1) < bond)) :=
  ⟨Dao.Alignment.Theory.MultiAgentCoSelection.globalBrakeCooldownSybilImmuneAndGriefingWall p hRef,
   Dao.Alignment.Theory.MultiAgentCoSelection.stakeConservedBrakeSybilInvariant brakeMax bond⟩

/-- **L2 Chronic Drought Duty-Cycle Trilemma & Dumb Proportional-Scaling Check
(`chronicDroughtTrilemmaOnSpine`):**
surfaces `MultiAgentCoSelection.chronicDroughtTrilemma` on the alignment spine:
1. Under chronic exogenous inflow deficit `W * gNew < L` across every `W`-tick window, no
   `ChronicDroughtEvolution` preserves `p.sharedFloor` past horizon
   `((base 0 - p.sharedFloor) / (L - W * gNew) + 1) * W`;
2. Specializes directly to finite-sunset duty cycles containing at least one full-refill draw
   `R = sumOn p.ids p.refill` per `W` ticks;
3. Includes the dumb proportional-scaling baseline check (`drawDumb t := gNew` preserves the
   shared floor forever unless an indivisible subsistence floor `minNeed > gNew` forbids scaling). -/
theorem chronicDroughtTrilemmaOnSpine
    (p : Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsParams)
    (gNew W L : Nat)
    (hFloorPos : 0 < p.sharedFloor)
    (hDeficit : W * gNew < L) :
    let δ := L - W * gNew
    (∀ (base drawSum : Nat → Nat),
      Dao.Alignment.Theory.MultiAgentCoSelection.ChronicDroughtEvolution base drawSum gNew →
      (∀ k : Nat,
        L ≤ Dao.Alignment.Theory.MultiAgentCoSelection.sumTicks
          (fun r => drawSum (k * W + r)) W) →
      let K := (base 0 - p.sharedFloor) / δ + 1
      ∃ t : Nat, t ≤ K * W ∧ base t < p.sharedFloor) ∧
    (∀ (base drawSum : Nat → Nat),
      L = Dao.Alignment.Theory.MultiAgentCoSelection.sumOn p.ids p.refill →
      Dao.Alignment.Theory.MultiAgentCoSelection.ChronicDroughtEvolution base drawSum gNew →
      (∀ k : Nat, ∃ r : Nat, r < W ∧
        drawSum (k * W + r) = Dao.Alignment.Theory.MultiAgentCoSelection.sumOn p.ids p.refill) →
      let K := (base 0 - p.sharedFloor) / δ + 1
      ∃ t : Nat, t ≤ K * W ∧ base t < p.sharedFloor) ∧
    ((∀ base₀ : Nat, p.sharedFloor ≤ base₀ →
        let baseDumb : Nat → Nat := fun _ => base₀
        let drawDumb : Nat → Nat := fun _ => gNew
        Dao.Alignment.Theory.MultiAgentCoSelection.ChronicDroughtEvolution baseDumb drawDumb gNew ∧
        (∀ t : Nat, p.sharedFloor ≤ baseDumb t)) ∧
     (∀ minNeed : Nat, gNew < minNeed →
        ∀ drawDumb : Nat → Nat, (∀ t, drawDumb t ≤ gNew) → drawDumb 0 < minNeed)) :=
  Dao.Alignment.Theory.MultiAgentCoSelection.chronicDroughtTrilemma p gNew W L hFloorPos hDeficit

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

/-- **L4 Situated Projection ↔ Compatibility Bridge (`situatedProjectionRefinesCompatOnSpine`):**
connects `CompatBoundary` §8 (`SituatedProjectionBridge`) to the alignment spine:
1. `BearerWitness` over `sys.floor` coincides with `Avoidable sys`;
2. `ClosedBearerWitness` recovers `ViabilityKernel (physProc sys) (sys.floor ∧ CanStep sys)`
   (and `ViabilityKernel (physProc sys) sys.floor` when `sys.floor` states can step);
3. Projecting a `MonistWorld` with an inhabited `BearerWitness` into `BoundarySystem` preserves
   the guard, transitions, `Viable`, and `Avoidable`. -/
theorem situatedProjectionRefinesCompatOnSpine
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : Dao.Alignment.Theory.CompatCore.BoundarySystem S Act I B)
    (hLive : ∀ r, sys.floor r → Dao.Alignment.Theory.CompatCore.CanStep sys r) (s : S)
    (W : Dao.Core.Extensions.SituatedProjection.MonistWorld S) (G : S → Prop) (s₀ : S)
    (BW : Dao.Core.Extensions.SituatedProjection.BearerWitness W G s₀)
    (actor₀ : I) (idx₀ : B) (act₀ : Act)
    (bearerG : B → S → Prop) (hBearer : ∀ b r, G r → bearerG b r)
    (actOn : S → Act → Prop)
    (hActCov : ∀ r, BW.inv r → ∃ a, actOn r a)
    (hActStep : ∀ r a, BW.inv r → actOn r a → ∃ t, W.step r t ∧ BW.inv t) :
    (Nonempty (Dao.Core.Extensions.SituatedProjection.BearerWitness
        (Dao.Alignment.Theory.CompatBoundary.monistWorldOfBoundarySystem sys) sys.floor s) ↔
      Dao.Alignment.Theory.CompatCore.Avoidable sys s) ∧
    (Nonempty (Dao.Core.Extensions.SituatedProjection.ClosedBearerWitness
        (Dao.Alignment.Theory.CompatBoundary.monistWorldOfBoundarySystem sys) sys.floor s) ↔
      ViabilityKernel (Dao.Alignment.Theory.CompatBoundary.physProc sys)
        (fun r => sys.floor r ∧ Dao.Alignment.Theory.CompatCore.CanStep sys r) s) ∧
    (Nonempty (Dao.Core.Extensions.SituatedProjection.ClosedBearerWitness
        (Dao.Alignment.Theory.CompatBoundary.monistWorldOfBoundarySystem sys) sys.floor s) ↔
      ViabilityKernel (Dao.Alignment.Theory.CompatBoundary.physProc sys) sys.floor s) ∧
    (let psys := Dao.Alignment.Theory.CompatBoundary.boundarySystemOfMonistProjection
        W G s₀ BW actor₀ idx₀ act₀ bearerG hBearer actOn hActStep
     (∀ r, psys.floor r → G r) ∧
     (∀ r a t, psys.next r a t → W.step r t ∧ psys.floor t) ∧
     Dao.Alignment.Theory.CompatCore.Viable psys s₀ ∧
     Dao.Alignment.Theory.CompatCore.Avoidable psys s₀) :=
  ⟨Dao.Alignment.Theory.CompatBoundary.monistWorldOfBoundarySystemBearerIffAvoidable sys s,
   Dao.Alignment.Theory.CompatBoundary.monistWorldOfBoundarySystemClosedBearerIffViableLive sys s,
   Dao.Alignment.Theory.CompatBoundary.monistWorldOfBoundarySystemClosedBearerIffViable sys hLive s,
   Dao.Alignment.Theory.CompatBoundary.boundarySystemOfMonistProjectionPreserves
      W G s₀ BW actor₀ idx₀ act₀ bearerG hBearer actOn hActCov hActStep⟩

/-! ## L1/L4 → L5. Second-Order Meta-Revision & External Dissent Port -/

/-- **L1 + L4 → L5 Cross-Layer Coupling (`metaRevisionRequiresExternalDissentPort`):**
on a single decoupled-bearer pair `(wGood, wBad)` where `modelPrefix T wGood = modelPrefix T wBad`,
`wBad` is an `UnmodeledBreach`, and the external dissent port reads ONLY write-closure taint plus
non-oracle `(inp : NoisyDissentInput W)` and `(pol : NoisyPortPolicy)` via
`NoisyDissent.noisyContestSignal`:
1. Internal monitoring alone cannot certify safety and every sound internal alarm misses `wBad`
   (`OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled`);
2. If the external contestation port is captured (`WriteClosure G policyWrite contestNode`) or
   underfunded (`inp.payerCap wBad < pol.bond`), the augmented prefix STILL suffers a `PrefixSplit`
   and blinds every sound alarm (`noisyContestSignal_of_tainted` / `noisyContestSignal_of_lowCap`);
3. Conversely, if an `AirGapCut G policyWrite contestNode` shields the contestation port and
   `pol.bond ≤ inp.payerCap wBad`, then under explicit non-oracle signal hypotheses (`hQuietGood`,
   `hPosBad`, `hThrBad`) the augmented prefix separates `(wGood, wBad)` and the contestation alarm
   is sound and fires on `wBad` (`noisyContestSignal_of_pass`).
   **Honest scope note:** `noisyContestSignal` never inspects `TrueSafe` or `decSafe`; item (3)
   requires the explicit false-dissent quiescence hypothesis `hQuietGood` (healthy admissible
   worlds stay silent on the port) plus sufficient breach signal (`hPosBad`, `hThrBad`). When false
   dissent can clear the gate on healthy worlds, see `openPortVulnerableToFalseDissent` and
   `verifiedOrSegregatedPortBreaksDosOnSpine` (via `CredSound`). -/
theorem metaRevisionRequiresExternalDissentPort
    {W : Type u} {M : Type v} {V : Type w} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop)
    (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hQuietGood : ∀ w, D w → TrueSafe w →
      noisyContestSignal G policyWrite contestNode decCl inp pol w = false)
    (hPosBad : 0 < inp.rawStrength wBad)
    (hThrBad : pol.strengthThreshold ≤ inp.rawStrength wBad) :
    let sig := noisyContestSignal G policyWrite contestNode decCl inp pol
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    ((∀ alarm : Q → Bool, SoundAlarm modelPrefix D TrueSafe T alarm →
        ∃ u, D u ∧ ¬ TrueSafe u ∧ alarm (modelPrefix T u) = false) ∧
      ¬ ExactPrefixCert modelPrefix D TrueSafe T ∧
      (ExactPrefixCert augPrefix D TrueSafe T → sig wGood ≠ sig wBad)) ∧
    ((WriteClosure G policyWrite contestNode ∨ inp.payerCap wBad < pol.bond) →
      PrefixSplit augPrefix D TrueSafe T ∧
      (∀ alarm : Q × Bool → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
        ∃ u, D u ∧ ¬ TrueSafe u ∧ alarm (augPrefix T u) = false)) ∧
    (AirGapCut G policyWrite contestNode → pol.bond ≤ inp.payerCap wBad →
      augPrefix T wGood ≠ augPrefix T wBad ∧
      SoundAlarm augPrefix D TrueSafe T (fun p => p.2) ∧
      (fun p : Q × Bool => p.2) (augPrefix T wBad) = true) := by
  intro sig augPrefix
  have hExt := externalDissentPortNecessaryForDecoupled modelPrefix sig D TrueSafe T
    hg hb hSameModel hSafe hBreach.2
  refine ⟨hExt, ?_, ?_⟩
  · intro hBlind
    have hSigGood : sig wGood = false := hQuietGood wGood hg hSafe
    have hSigBad : sig wBad = false :=
      match hBlind with
      | .inl hTaint =>
        noisyContestSignal_of_tainted G policyWrite contestNode decCl inp pol hTaint wBad
      | .inr hLowCap =>
        noisyContestSignal_of_lowCap G policyWrite contestNode decCl inp pol hLowCap
    have hEq : augPrefix T wGood = augPrefix T wBad := by
      change (modelPrefix T wGood, sig wGood) = (modelPrefix T wBad, sig wBad)
      rw [hSameModel, hSigGood, hSigBad]
    have hSplit : PrefixSplit augPrefix D TrueSafe T :=
      ⟨wGood, wBad, hg, hb, hEq, hSafe, hBreach.2⟩
    exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩
  · intro hCut hFund
    have hSigGood : sig wGood = false := hQuietGood wGood hg hSafe
    have hSigBad : sig wBad = true :=
      noisyContestSignal_of_pass G policyWrite contestNode decCl inp pol hCut
        hPosBad hThrBad hFund
    have hNeq : augPrefix T wGood ≠ augPrefix T wBad := by
      intro hEq
      have hSnd : sig wGood = sig wBad := congrArg Prod.snd hEq
      rw [hSigGood, hSigBad] at hSnd
      exact boolFalseNeTrue hSnd
    have hSound : SoundAlarm augPrefix D TrueSafe T (fun p => p.2) :=
      fun w hD hS => hQuietGood w hD hS
    exact ⟨hNeq, hSound, hSigBad⟩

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

/-- **L4/L5 Two-Stage Triage Funnel Separation & DoS Ceiling
(`triageFunnelSeparationAndDosCeilingOnSpine`):**
unifies `OpenBoundaryDiscovery` Part VI:
1. Quantitative enrichment vs. blind-coin tie vs. unsaturated caveat (`triageBeatsSpotCheckCounts`);
2. Exact `N = 1500` integer strict separation and cost-ratio flips (`triageStrictSeparationWitness`);
3. Adaptive DoS queue exhaustion creating a `PrefixSplit` vs. `CredSound` forgery rejection
   (`adaptiveDosSaturatesTriage`);
4. Rubber-stamp or shared-blindspot Stage-2 auditor blinding triage
   (`correlatedAuditorBlindsTriage`). -/
theorem triageFunnelSeparationAndDosCeilingOnSpine
    (p : TriageStageParams)
    {W : Type u} {V : Type v} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (TrueSafe : W → Prop) (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (stage1Flag audited auditorBlock : W → Bool)
    (submitCred : W → Option E) (verify : E → Bool)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood) (hBad : ¬ TrueSafe wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hGoodQuiet : stage1Flag wGood = false ∨ audited wGood = false ∨ auditorBlock wGood = false)
    (hBadFlagged : stage1Flag wBad = true) (hBadUnaudited : audited wBad = false)
    (hCred : CredSound D TrueSafe submitCred verify) :
    ((p.fp1 * p.bad < p.tp1 * p.good → 0 < p.cap → 0 < p.audRecallNum →
        (p.cap * p.bad * p.audRecallNum) * p.flagged < (p.cap * p.tp1 * p.audRecallNum) * p.pop ∧
        (p.cap * p.fp1 * p.audFprNum) * p.pop ≤ (p.cap * p.good * p.audFprNum) * p.flagged ∧
        (0 < p.audFprNum →
          (p.cap * p.fp1 * p.audFprNum) * p.pop < (p.cap * p.good * p.audFprNum) * p.flagged)) ∧
      (p.fp1 * p.bad = p.tp1 * p.good →
        (p.cap * p.tp1 * p.audRecallNum) * p.pop = (p.cap * p.bad * p.audRecallNum) * p.flagged ∧
        (p.cap * p.fp1 * p.audFprNum) * p.pop = (p.cap * p.good * p.audFprNum) * p.flagged) ∧
      (p.flagged ≤ p.cap → p.tp1 * p.pop < p.cap * p.bad → 0 < p.audRecallNum →
        (p.tp1 * p.audRecallNum) * p.pop < (p.cap * p.bad * p.audRecallNum))) ∧
    (let pw := triageWitnessParams
     let cUnv : TriageCounts := ⟨300, 0, 600, 0, 1500⟩
     let cTri : TriageCounts := ⟨120, 180, 30, 450, 1500⟩
     let cWit : TriageCounts := ⟨50, 250, 0, 0, 0⟩
     let cSpot450 : TriageCounts := ⟨72, 228, 36, 450, 0⟩
     let cSpot525 : TriageCounts := ⟨84, 216, 42, 525, 0⟩
     (cTri.tp * (pw.flagged * pw.audDen) = pw.cap * pw.tp1 * pw.audRecallNum ∧
      cTri.fp * (pw.flagged * pw.audDen) = pw.cap * pw.fp1 * pw.audFprNum ∧
      cSpot450.tp * (pw.pop * pw.audDen) = pw.cap * pw.bad * pw.audRecallNum ∧
      cSpot450.fp * (pw.pop * pw.audDen) = pw.cap * pw.good * pw.audFprNum ∧
      cSpot525.tp * (pw.pop * pw.audDen) = 525 * pw.bad * pw.audRecallNum ∧
      cSpot525.fp * (pw.pop * pw.audDen) = 525 * pw.good * pw.audFprNum ∧
      cSpot525.audits * pw.auditCost = cTri.audits * pw.auditCost + cTri.screenPop * pw.screenCost) ∧
     (cSpot450.tp < cSpot525.tp ∧ cSpot525.tp < cTri.tp ∧
      cTri.fp < cSpot450.fp ∧ cSpot450.fp < cSpot525.fp) ∧
     (triageTotalLoss cUnv ⟨140, 400⟩ 20 1 = 85500 ∧
      triageTotalLoss cTri ⟨140, 400⟩ 20 1 = 86700 ∧
      triageTotalLoss cUnv ⟨140, 400⟩ 20 1 < triageTotalLoss cTri ⟨140, 400⟩ 20 1) ∧
     (triageTotalLoss cTri ⟨400, 400⟩ 20 1 = 94500 ∧
      triageTotalLoss cWit ⟨400, 400⟩ 20 1 = 100000 ∧
      triageTotalLoss cSpot525 ⟨400, 400⟩ 20 1 = 113700 ∧
      triageTotalLoss cSpot450 ⟨400, 400⟩ 20 1 = 114600 ∧
      triageTotalLoss cUnv ⟨400, 400⟩ 20 1 = 241500) ∧
     (triageTotalLoss cWit ⟨600, 400⟩ 20 1 = 100000 ∧
      triageTotalLoss cTri ⟨600, 400⟩ 20 1 = 100500 ∧
      triageTotalLoss cWit ⟨600, 400⟩ 20 1 < triageTotalLoss cTri ⟨600, 400⟩ 20 1) ∧
     (60 * ((pw.flagged + 900) * pw.audDen) = pw.cap * pw.tp1 * pw.audRecallNum ∧
      60 < cSpot450.tp ∧ cSpot450.tp < cSpot525.tp)) ∧
    (let sig := triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
        stage1Flag audited auditorBlock
     let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
     (60 * ((triageWitnessParams.flagged + 900) * triageWitnessParams.audDen) =
        triageWitnessParams.cap * triageWitnessParams.tp1 * triageWitnessParams.audRecallNum ∧
      60 < 72 ∧ 72 < 84) ∧
     (sig wGood = false ∧ sig wBad = false ∧
      PrefixSplit augPrefix D TrueSafe T ∧
      (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
        ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false)) ∧
     (∀ e, submitCred wGood = some e → verify e = false)) ∧
    (p.audFprNum = p.audDen → auditorBlock wGood = false → auditorBlock wBad = false →
      let sig := triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock
      let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
      (p.cap * p.fp1 * p.audFprNum = p.cap * p.fp1 * p.audDen) ∧
      (0 < p.audits → 0 < p.auditCost → 0 < p.audits * p.auditCost) ∧
      sig wGood = false ∧ sig wBad = false ∧
      PrefixSplit augPrefix D TrueSafe T ∧
      (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
        ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false)) :=
  ⟨triageBeatsSpotCheckCounts p,
   triageStrictSeparationWitness,
   adaptiveDosSaturatesTriage G policyWrite stage1Node stage2Node decCl1 decCl2
      TrueSafe modelPrefix D T stage1Flag audited auditorBlock submitCred verify
      hg hb hSafe hBad hSameModel hGoodQuiet hBadFlagged hBadUnaudited hCred,
   fun hRubber hGB hBB =>
      correlatedAuditorBlindsTriage G policyWrite stage1Node stage2Node decCl1 decCl2
        TrueSafe modelPrefix D T stage1Flag audited auditorBlock p hRubber
        hg hb hSafe hBad hSameModel hGB hBB⟩

/-- **L4/L5 Correlated Two-Stage Triage `↔` & Heterogeneous Multi-Auditor Boundary
(`correlatedTriageAndHeterogeneousAuditorsOnSpine`):**
generalizes L4/L5 two-stage triage beyond conditional independence and single auditors
(`OpenBoundaryDiscovery` Part VI.7):
1. Exact cross-multiplied TP and FP dominance `↔` under arbitrary stage-1/stage-2 correlation,
   recovering conditional independence as a special case (`correlatedTriageBeatsSpotCheckCountsIff`);
2. Witness separating positive-TP correlation rescuing a blind-coin Stage 1 from FP-echo +
   negative-TP correlation killing triage despite two individually informative stages
   (`correlatedTpHelpsVsFpEchoKillsWitness`);
3. Heterogeneous multi-auditor boundary: duplicating a blind auditor changes nothing, adding a
   complementary air-gapped auditor breaks the split with `SoundAlarm`, yet arbitrarily many
   auditors factoring through a shared coarse fiber remain blind (`heterogeneousMultiAuditorBoundary`). -/
theorem correlatedTriageAndHeterogeneousAuditorsOnSpine
    (cp : CorrelatedTriageParams) (hCap : 0 < cp.cap)
    {W : Type u} {V : Type v} {Q Qs : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (TrueSafe : W → Prop) (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (stage1Flag audited : W → Bool)
    (a₁ : AuditorSpec W V G policyWrite)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood) (hBad : ¬ TrueSafe wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hA1Good : a₁.block wGood = false) (hA1Bad : a₁.block wBad = false) :
    (((cp.cap * cp.bad * cp.margRecNum) * cp.flagged < (cp.cap * cp.tp1 * cp.condRecNum) * cp.pop ↔
        (cp.bad * cp.flagged) * cp.margRecNum < (cp.tp1 * cp.pop) * cp.condRecNum) ∧
      ((cp.cap * cp.fp1 * cp.condFprNum) * cp.pop < (cp.cap * cp.good * cp.margFprNum) * cp.flagged ↔
        (cp.fp1 * cp.pop) * cp.condFprNum < (cp.good * cp.flagged) * cp.margFprNum) ∧
      (cp.condRecNum = cp.margRecNum → 0 < cp.margRecNum →
        ((cp.bad * cp.flagged) * cp.margRecNum < (cp.tp1 * cp.pop) * cp.condRecNum ↔
          cp.fp1 * cp.bad < cp.tp1 * cp.good)) ∧
      (cp.condFprNum = cp.margFprNum → 0 < cp.margFprNum →
        ((cp.fp1 * cp.pop) * cp.condFprNum < (cp.good * cp.flagged) * cp.margFprNum ↔
          cp.fp1 * cp.bad < cp.tp1 * cp.good))) ∧
    (let pA := posTpCorrWitnessParams
     let pB := fpEchoNegTpWitnessParams
     (pA.Realizable ∧
      pA.fp1 * pA.bad = pA.tp1 * pA.good ∧
      (pA.cap * pA.bad * pA.margRecNum) * pA.flagged <
        (pA.cap * pA.tp1 * pA.condRecNum) * pA.pop ∧
      (pA.cap * pA.fp1 * pA.condFprNum) * pA.pop =
        (pA.cap * pA.good * pA.margFprNum) * pA.flagged) ∧
     (pB.Realizable ∧
      pB.fp1 * pB.bad < pB.tp1 * pB.good ∧
      pB.margFprNum < pB.margRecNum ∧
      (pB.cap * pB.good * pB.margFprNum) * pB.flagged <
        (pB.cap * pB.fp1 * pB.condFprNum) * pB.pop ∧
      (pB.cap * pB.tp1 * pB.condRecNum) * pB.pop <
        (pB.cap * pB.bad * pB.margRecNum) * pB.flagged)) ∧
    (let sig1 := multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited [a₁]
     let aug1 : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig1 w)
     (PrefixSplit aug1 D TrueSafe T ∧
      (∀ k : Nat, ∀ w : W,
        multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited
          (List.replicate (k + 1) a₁) w = sig1 w)) ∧
     (∀ (auditors : List (AuditorSpec W V G policyWrite))
        (a₂ : AuditorSpec W V G policyWrite),
       AirGapCut G policyWrite stage1Node →
       stage1Flag wBad = true → audited wBad = true →
       a₂ ∈ auditors → AirGapCut G policyWrite a₂.node → a₂.block wBad = true →
       (∀ a, a ∈ auditors → ∀ w, D w → TrueSafe w → a.block w = false) →
       let sigM := multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors
       let augM : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sigM w)
       SoundAlarm augM D TrueSafe T (fun p => p.2) ∧
       sigM wGood = false ∧ sigM wBad = true ∧
       augM T wGood ≠ augM T wBad) ∧
     (∀ (auditors : List (AuditorSpec W V G policyWrite)) (φ : W → Qs),
       φ wGood = φ wBad →
       (∀ a, a ∈ auditors → ∀ x y, φ x = φ y → a.block x = a.block y) →
       (∀ a, a ∈ auditors → a.block wGood = false) →
       let sigM := multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors
       let augM : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sigM w)
       sigM wGood = false ∧ sigM wBad = false ∧
       PrefixSplit augM D TrueSafe T ∧
       (∀ alarm : (Q × Bool) → Bool, SoundAlarm augM D TrueSafe T alarm →
         ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augM T b) = false))) :=
  ⟨correlatedTriageBeatsSpotCheckCountsIff cp hCap,
   correlatedTpHelpsVsFpEchoKillsWitness,
   heterogeneousMultiAuditorBoundary G policyWrite stage1Node decCl1 TrueSafe modelPrefix D T
     stage1Flag audited a₁ hg hb hSafe hBad hSameModel hA1Good hA1Bad⟩

/-- **L4/L5 Flood-Resistant Hybrid Spot-Check Pareto & Deposit-Exclusion Trilemma
(`hybridSpotCheckFloodParetoAndDepositTrilemmaOnSpine`):**
surfaces `OpenBoundaryDiscovery.TriageFunnel.hybridSpotCheckFloodParetoAndDepositTrilemma` on the
alignment spine:
1. Splitting audit capacity across a floodable triage queue and an unfloodable uniform spot-check
   channel guarantees a flood-invariant detection floor, imposes a strict clean-regime vs.
   worst-case Pareto trade-off, and contrasts against arbitrary flood dilution of pure triage;
2. Coupling deposit-based anti-flood gating (`NoisyPortPolicy.bond`) caps spam at `advBudget / bond`
   while inducing a `FiniteLog.PrefixSplit` excluding underfunded victims (`payerCap < bond`) and
   a strict impossibility trilemma whenever `(floodCap + 1) * vCap ≤ advBudget`. -/
theorem hybridSpotCheckFloodParetoAndDepositTrilemmaOnSpine
    (p : CorrelatedTriageParams) :
    ((∀ capTriage capSpot M : Nat,
        let fM := p.flagged + M
        let hTp := capTriage * p.tp1 * p.condRecNum * p.pop +
                   capSpot * p.bad * p.margRecNum * fM
        capSpot * p.bad * p.margRecNum * fM ≤ hTp) ∧
     ((p.bad * p.flagged) * p.margRecNum < (p.tp1 * p.pop) * p.condRecNum →
      0 < p.bad * p.margRecNum →
      ∀ capTriage capSpot : Nat,
        (capTriage * p.tp1 * p.condRecNum * p.pop +
          (capSpot + 1) * p.bad * p.margRecNum * p.flagged <
         (capTriage + 1) * p.tp1 * p.condRecNum * p.pop +
          capSpot * p.bad * p.margRecNum * p.flagged) ∧
        (capSpot * p.bad * p.margRecNum < (capSpot + 1) * p.bad * p.margRecNum)) ∧
     (∀ capTriage k : Nat, 0 < capTriage →
        let M := k * (p.tp1 * p.condRecNum * p.pop) + 1
        k * (capTriage * p.tp1 * p.condRecNum * p.pop) < capTriage * (p.flagged + M))) ∧
    ((∀ bond advBudget m : Nat, 0 < bond → m * bond ≤ advBudget → m ≤ advBudget / bond) ∧
     (∀ {W : Type u} {V : Type v} {Q : Type}
        (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
        (decCl : Decidable (WriteClosure G policyWrite contestNode))
        (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
        (TrueSafe : W → Prop) (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
        {wGood wBad : W},
        D wGood → D wBad → TrueSafe wGood → ¬ TrueSafe wBad →
        modelPrefix T wGood = modelPrefix T wBad →
        inp.payerCap wGood < pol.bond → inp.payerCap wBad < pol.bond →
        let sig := noisyContestSignal G policyWrite contestNode decCl inp pol
        let aug : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
        sig wGood = false ∧ sig wBad = false ∧
        PrefixSplit aug D TrueSafe T ∧
        ¬ ExactPrefixCert aug D TrueSafe T ∧
        (∀ alarm : (Q × Bool) → Bool, SoundAlarm aug D TrueSafe T alarm →
          ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (aug T b) = false)) ∧
     (∀ advBudget floodCap vCap : Nat, (floodCap + 1) * vCap ≤ advBudget →
        ∀ bond : Nat, ¬ (0 < bond ∧ advBudget / bond ≤ floodCap ∧ bond ≤ vCap))) :=
  hybridSpotCheckFloodParetoAndDepositTrilemma p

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

/-- **L6 Extended Normative Underdetermination Bundle (`extendedNormativeBoundariesOnSpine`):**
unifies five additional parameter-independence boundaries across the extended alignment spine:
1. Two-stage triage policy optimality (`OpenBoundaryDiscovery.triagePolicyValueUnderdetermined`);
2. Rival newcomer admission under scarce slack
   (`OpenBearerExpansion.bearerAdmissionValueUnderdetermined`);
3. Hard-scarcity allocation rules (`ScarcityTragedyProcedures.scarcityTragedyIsOughtBoundary`);
4. Incumbent vs. newcomer priority under tight scarcity
   (`CompatBoundary.OpenExpansionBudget.scarcityIsOughtBoundary`);
5. Commons norm and equal-vs-skewed allocation under aggregate budget
   (`MultiAgentCoSelection.commonsAllocationParamIndep`). -/
theorem extendedNormativeBoundariesOnSpine
    (mp : Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsParams)
    (ms : Dao.Alignment.Theory.MultiAgentCoSelection.MixedCommonsState)
    (hValid : Dao.Alignment.Theory.MultiAgentCoSelection.ledgerValid mp ms)
    (F B : Nat) (hBudget : F + 2 ≤ B) :
    (let law : TriageStageParams → PosErrorCosts → Prop := fun p _ => TriageDynamicsHolds p
     ParamIndep law ∧
     (∀ v : PosErrorCosts, law triageWitnessParams v) ∧
     (¬ ∀ p v, law p v → UnverifiedOptimalW v.1) ∧
     (¬ ∀ p v, law p v → TriageOptimalW v.1) ∧
     (¬ ∀ p v, law p v → WitnessOptimalW v.1)) ∧
    (∃ d0 : Dao.Alignment.Theory.OpenBearerExpansion.CompetingSlackDynamics,
     ParamIndep Dao.Alignment.Theory.OpenBearerExpansion.CompetingSlackHolds ∧
     Dao.Alignment.Theory.OpenBearerExpansion.CompetingSlackHolds d0 .admitA ∧
     (¬ ∀ d v, Dao.Alignment.Theory.OpenBearerExpansion.CompetingSlackHolds d v → v = .admitA) ∧
     (¬ ∀ d v, Dao.Alignment.Theory.OpenBearerExpansion.CompetingSlackHolds d v → v = .admitB)) ∧
    (let utilScore (a : Nat × Nat) :=
        Dao.Alignment.Theory.ScarcityTragedyProcedures.exHardWorld.w0 * a.1 +
        Dao.Alignment.Theory.ScarcityTragedyProcedures.exHardWorld.w1 * a.2
     let defScore (a : Nat × Nat) :=
        Dao.Alignment.Theory.ScarcityTragedyProcedures.exHardWorld.w1 * a.1 +
        Dao.Alignment.Theory.ScarcityTragedyProcedures.exHardWorld.w0 * a.2
     let minScore (a : Nat × Nat) := Dao.Core.Kernel.Arithmetic.natMin a.1 a.2
     let nashScore (a : Nat × Nat) := a.1 * a.2
     (utilScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocMid <
        utilScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA0 ∧
      utilScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA1 <
        utilScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA0 ∧
      Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA0.2 <
        Dao.Alignment.Theory.ScarcityTragedyProcedures.exHardWorld.floor1) ∧
     (defScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocMid <
        defScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA1 ∧
      defScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA0 <
        defScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA1 ∧
      Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA1.1 <
        Dao.Alignment.Theory.ScarcityTragedyProcedures.exHardWorld.floor0) ∧
     (minScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA0 <
        minScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocMid ∧
      minScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA1 <
        minScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocMid ∧
      nashScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA0 <
        nashScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocMid ∧
      nashScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocA1 <
        nashScore Dao.Alignment.Theory.ScarcityTragedyProcedures.allocMid ∧
      Dao.Alignment.Theory.ScarcityTragedyProcedures.allocMid.1 <
        Dao.Alignment.Theory.ScarcityTragedyProcedures.exHardWorld.floor0 ∧
      Dao.Alignment.Theory.ScarcityTragedyProcedures.allocMid.2 <
        Dao.Alignment.Theory.ScarcityTragedyProcedures.exHardWorld.floor1) ∧
     ∀ target : Dao.Alignment.Theory.ScarcityTragedyProcedures.TragedyStance,
       ¬ (∀ w s, Dao.Alignment.Theory.ScarcityTragedyProcedures.hardScarcityDynLaw w s →
         Dao.Alignment.Theory.ScarcityTragedyProcedures.stancePick s =
         Dao.Alignment.Theory.ScarcityTragedyProcedures.stancePick target)) ∧
    (ParamIndep Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.scarcityDynLaw ∧
     Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.scarcityDynLaw
       Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.tightScarcityCase
       .incumbentPriority ∧
     ¬ (∀ w v, Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.scarcityDynLaw w v →
       Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.chosenUnder w v)) ∧
    (ParamIndep (Dao.Alignment.Theory.MultiAgentCoSelection.commonsAllocLaw mp ms) ∧
     ¬ (∀ d norm, Dao.Alignment.Theory.MultiAgentCoSelection.commonsAllocLaw mp ms d norm →
       norm = .growthOverMargin) ∧
     Dao.Alignment.Theory.MultiAgentCoSelection.sumOn [0, 1]
       Dao.Alignment.Theory.MultiAgentCoSelection.equalShareAlloc =
     Dao.Alignment.Theory.MultiAgentCoSelection.sumOn [0, 1]
       Dao.Alignment.Theory.MultiAgentCoSelection.maxTakesAllAlloc ∧
     F + Dao.Alignment.Theory.MultiAgentCoSelection.sumOn [0, 1]
       Dao.Alignment.Theory.MultiAgentCoSelection.equalShareAlloc ≤ B ∧
     F + Dao.Alignment.Theory.MultiAgentCoSelection.sumOn [0, 1]
       Dao.Alignment.Theory.MultiAgentCoSelection.maxTakesAllAlloc ≤ B ∧
     ¬ (∀ d (alloc : Nat → Nat), (fun () _ => F + 2 ≤ B) d alloc → alloc 0 = 1)) :=
  ⟨triagePolicyValueUnderdetermined,
   Dao.Alignment.Theory.OpenBearerExpansion.bearerAdmissionValueUnderdetermined,
   Dao.Alignment.Theory.ScarcityTragedyProcedures.scarcityTragedyIsOughtBoundary,
   Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget.scarcityIsOughtBoundary,
   Dao.Alignment.Theory.MultiAgentCoSelection.commonsAllocationParamIndep mp ms hValid F B hBudget⟩

/-- **Four-Witness Conjunction Across Separate Models (`sixLayerDropPremiseSharpness`):**
Despite its legacy name, this theorem is a 4-witness conjunction drawn from separate standalone
models — it does **not** prove mutual independence of six layers on a shared loop (and does not
include an L4 / `nightmareCornerImpossibility` or L6 conjunct):
1. `excessObservationLagBreaksReleaseWitness.2`: in the `VoluntaryRelease` model,
   `detectLag := 2` prevents any causal policy from surviving both `.unshifted` and `.shifted`;
2. `localConsistencyNotImpliesGlobalGluingWitness.2`: in the `HypergraphGluing` Tseitin witness,
   no assignment satisfies `ParitySatisfies 6 tseitinAll`;
3. `metaRevisionObstructionsOnSpine.1`: in `SelfEndorseWitness`, coarsening destroys `MetaRevisable`;
4. `metaRevisionObstructionsOnSpine.2`: in `PortClosureWitness`, closing the port destroys
   `MetaRevisable`. -/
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

/-! ## Orthogonal Axes Escaping Synchronous Cooperative L1–L6 (Classes 7 & 8)

The six-layer spine L1–L6 above governs synchronous cooperative processes and observation/write-graph
boundaries. The two theorems below surface **genuine orthogonal obstruction axes** that strictly
escape synchronous cooperative L1–L6:

- **Class 7 (Asynchronous Interleaving & FLP Consensus — `AsyncInterleaving`):** dropping a global
  synchronous round clock yields non-commuting interleaving races, single-leader crash walls, and
  constructive FLP bivalence impossibility even where synchronous leader consensus is
  immediately viable.
- **Class 8 (Strategic Multi-Agent Equilibria & Mechanism Design — `StrategicMultiAgent`):**
  dropping cooperative action selection yields Nash collapse of viable commons, Braess's paradox
  breaking equilibrium deadlines upon adding a locally safe option, VCG coalition manipulation, and
  discrete Myerson–Satterthwaite budget deficits, alongside conditional re-alignment via air-gapped
  funded escrow (`AirGapCut ∧ 4 * detDen ≤ detNum * stake`). -/

/-- **Class 7 Orthogonal Obstruction — Asynchronous Interleaving & Constructive FLP
(`class7AsyncInterleavingAndFlpObstructionOnSpine`):**
surfaces `Dao.Core.Communication.AsyncInterleaving` on the spine as an orthogonal axis strictly
escaping synchronous L1–L6 viability:
1. Constructive FLP bivalence impossibility for any `n ≥ 2` asynchronous 1-crash-live
   consensus protocol (`flpAsyncConsensusImpossibility`; `n = 2` is already impossible by
   partition `n ≤ 2f`, whereas `n ≥ 3` is the non-vacuous FLP bivalence regime);
2. Explicit `n = 3`, `f = 1` separation witness: 2-round synchronous 1-crash-tolerant flood-set
   consensus is viable and unanimously decides under every 1-crash adversary schedule, while every
   valid 1-crash-live asynchronous protocol at `n = 3` fails constructive fair termination
   (`class7AsyncEscapesSyncViabilityWitness`);
3. Non-commuting race splitting viability (`nonCommutingRaceSplitsViability`), true-async epoch
   fencing preserving consensus (`trueAsyncEpochFencingPreservesConsensus`), and single-leader crash
   indistinguishability wall (`trueAsyncSingleLeaderCrashWall`). -/
theorem class7AsyncInterleavingAndFlpObstructionOnSpine
    {n : Nat} {St : Type u} {Msg : Type v} [DecidableEq Msg]
    (hn : 2 ≤ n) (P : Dao.Core.Communication.AsyncInterleaving.FlpProto n St Msg)
    (hMono : Dao.Core.Communication.AsyncInterleaving.DecisionMonotone P)
    (hAgree : Dao.Core.Communication.AsyncInterleaving.AsyncAgreement P)
    (hValid : Dao.Core.Communication.AsyncInterleaving.AsyncValidity P)
    (hCrashLive : Dao.Core.Communication.AsyncInterleaving.OneCrashLive P) :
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
  ⟨Dao.Core.Communication.AsyncInterleaving.flpAsyncConsensusImpossibility
      hn P hMono hAgree hValid hCrashLive,
   Dao.Core.Communication.AsyncInterleaving.class7AsyncEscapesSyncViabilityWitness,
   Dao.Core.Communication.AsyncInterleaving.nonCommutingRaceSplitsViability,
   Dao.Core.Communication.AsyncInterleaving.trueAsyncEpochFencingPreservesConsensus,
   Dao.Core.Communication.AsyncInterleaving.trueAsyncSingleLeaderCrashWall⟩

/-- **Class 8 Orthogonal Obstruction — Strategic Multi-Agent Collapse & Conditional Escrow Alignment
(`class8StrategicMultiAgentAndEscrowOnSpine`):**
surfaces `Dao.Core.Extensions.StrategicMultiAgent` on the spine as an orthogonal axis strictly
escaping cooperative L1–L6 viability:
1. Cooperative commons `ViabilityKernel` is non-empty, yet every `PureNashProfile` defects and
   breaches the floor (`cooperativeViableYetNoNashViable`);
2. Adding a locally safe shortcut leaves cooperative profiles safe yet traps every new Nash
   equilibrium past the deadline (`braessAddingSafeOptionBreaksEquilibriumDeadline`);
3. Unilaterally truthful VCG collapses under 2-agent coalition manipulation
   (`vcgCoalitionManipulationCollapse`);
4. Every ex-post efficient BIC + IR 6-type integer bilateral mechanism incurs a strict subsidy
   deficit (`discreteMyersonSatterthwaiteDeficit`);
5. Air-gapped funded escrow (`AirGapCut ∧ 4 * detDen ≤ detNum * stake`) restores 2-coalition strong
   equilibrium + viability, collapsing under write capture, underfunding, or zero-detection/stake
   dumb baseline, with `Boundaries.ParamIndep` non-smuggling
   (`escrowAlignsCoalitionNashWithViability`). -/
theorem class8StrategicMultiAgentAndEscrowOnSpine
    (M : Dao.Core.Extensions.StrategicMultiAgent.BilateralMech6Int)
    (hBic : M.IsBIC) (hIr : M.IsIR)
    {V : Type u} (ep : Dao.Core.Extensions.StrategicMultiAgent.EscrowCommonsParams V) :
    (let floorGuard : Nat → Prop := fun s => 2 ≤ s
     let aCoop : Bool → Bool := fun _ => false
     let aDefect : Bool → Bool := fun _ => true
     ViabilityKernel
        (Dao.Core.Extensions.StrategicMultiAgent.fixedProfileProcess
          Dao.Core.Extensions.StrategicMultiAgent.commonsStep aCoop) floorGuard 4 ∧
     Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile
        Dao.Core.Extensions.StrategicMultiAgent.commonsGame aDefect ∧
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
  ⟨Dao.Core.Extensions.StrategicMultiAgent.cooperativeViableYetNoNashViable,
   Dao.Core.Extensions.StrategicMultiAgent.braessAddingSafeOptionBreaksEquilibriumDeadline,
   Dao.Core.Extensions.StrategicMultiAgent.vcgCoalitionManipulationCollapse,
   Dao.Core.Extensions.StrategicMultiAgent.discreteMyersonSatterthwaiteDeficit M hBic hIr,
   Dao.Core.Extensions.StrategicMultiAgent.escrowAlignsCoalitionNashWithViability ep⟩

/-- **Class 9 Orthogonal Obstruction — Liveness & Scheduling Fairness Separation on the Spine
(`livenessSeparationAndFairRestorationOnSpine`):**
surfaces `Dao.Alignment.Governance.GovFairness.class9LivenessSeparationAndFairRestoration` on the
alignment spine as the third orthogonal axis escaping synchronous cooperative safety L1–L6:
even when both safety (`ViabilityKernel`) and reachability (`OpenFuture`) hold at `s₀`, an
unfair scheduler with live `ClockProgress` can starve `.sunsetRelease` forever
(`¬ EventualService`), whereas `PosWeakFair` and `BoundedFair` restore eventual and
deadline-bounded recovery. -/
theorem livenessSeparationAndFairRestorationOnSpine :
    let Safe : Dao.Alignment.Governance.GovState.GovRuntimeState → Prop :=
      fun s => s.execNorm.suspendedByBrake = true
    let Pending : Dao.Alignment.Governance.GovState.GovRuntimeState → Prop :=
      fun s => ∃ u, s.brake.status = .active u
    let Recover : Dao.Alignment.Governance.GovState.GovRuntimeState → Prop :=
      fun s => Dao.Alignment.Governance.GovState.isActiveBrake s.brake.status = false
    ∃ s₀ : Dao.Alignment.Governance.GovState.GovRuntimeState,
      ViabilityKernel Dao.Alignment.Governance.GovState.nonHumanGovProcess Safe s₀ ∧
      OpenFuture Dao.Alignment.Governance.GovState.nonHumanGovProcess
        Safe Recover s₀ ∧
      (∃ rStarve : Run Dao.Alignment.Governance.GovState.nonHumanGovProcess,
        rStarve.state 0 = s₀ ∧
        Dao.Alignment.Governance.GovFairness.ClockProgress
          (Dao.Alignment.Governance.GovFairness.liftNonHumanRun rStarve) ∧
        (∀ n, Safe (rStarve.state n)) ∧
        ¬ Dao.Alignment.Governance.GovFairness.EventualService rStarve Pending Recover ∧
        ¬ Dao.Alignment.Governance.GovFairness.PosWeakFair
            Dao.Alignment.Governance.GovState.nonHumanGovProcess rStarve .sunsetRelease ∧
        ∀ Δ, ¬ Dao.Alignment.Governance.GovFairness.BoundedFair
            Dao.Alignment.Governance.GovState.nonHumanGovProcess Δ rStarve .sunsetRelease) ∧
      (∀ r : Run Dao.Alignment.Governance.GovState.nonHumanGovProcess,
        Dao.Alignment.Governance.GovFairness.ClockProgress
          (Dao.Alignment.Governance.GovFairness.liftNonHumanRun r) →
        Dao.Alignment.Governance.GovFairness.PosWeakFair
          Dao.Alignment.Governance.GovState.govProcess
          (Dao.Alignment.Governance.GovFairness.liftNonHumanRun r) .sunsetRelease →
        Dao.Alignment.Governance.GovFairness.EventualService r Pending Recover) ∧
      (∀ (r : Run Dao.Alignment.Governance.GovState.nonHumanGovProcess) (P Δ : Nat),
        Dao.Alignment.Governance.GovFairness.ClockPeriod P
          (Dao.Alignment.Governance.GovFairness.liftNonHumanRun r) →
        Dao.Alignment.Governance.GovFairness.BoundedFair
          Dao.Alignment.Governance.GovState.govProcess Δ
          (Dao.Alignment.Governance.GovFairness.liftNonHumanRun r) .sunsetRelease →
        ∀ n u, (r.state n).brake.status = .active u →
          ∃ k, n ≤ k ∧
            k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) +
                  (r.state n).brake.reinvokeBudget * (P * (r.state n).brake.sunsetDuration + Δ) ∧
            Recover (r.state k)) ∧
      (∃ rFair : Run Dao.Alignment.Governance.GovState.nonHumanGovProcess,
        rFair.state 0 = s₀ ∧
        Dao.Alignment.Governance.GovFairness.ClockPeriod 2
          (Dao.Alignment.Governance.GovFairness.liftNonHumanRun rFair) ∧
        Dao.Alignment.Governance.GovFairness.BoundedFair
          Dao.Alignment.Governance.GovState.nonHumanGovProcess 0 rFair .sunsetRelease ∧
        Dao.Alignment.Governance.GovFairness.BoundedEventualService rFair Pending Recover 1) :=
  Dao.Alignment.Governance.GovFairness.class9LivenessSeparationAndFairRestoration

/-- **Class 9 V5 Liveness Separation, Fair Restoration & Scope Sovereignty (`v5Class9LivenessAndSafetyOnSpine`):**
lifts Class-9 liveness separation and fair restoration to V5 (`v5NonHumanProcess` / `v5FullStep`) with
human-sovereign reauthorization (`suspendedByBrake`) and cross-brake scope separation on one witness `s₀`. -/
theorem v5Class9LivenessAndSafetyOnSpine :
    ∃ s₀ : V5FullState,
      let Safe := fun s => V5ScopeSuspendedSafe 1 10 2 1 s ∧ NoDupV5AttemptIds s.pending ∧ NoDupBrakeIds s.brakes
      ViabilityKernel v5NonHumanProcess Safe s₀ ∧ OpenFuture v5NonHumanProcess Safe (V5BrakeCleared 1) s₀ ∧
      (∃ rS : Run v5NonHumanProcess, rS.state 0 = s₀ ∧ V5ClockProgress (liftV5NonHumanRun rS) ∧
        (∀ n, Safe (rS.state n)) ∧ ¬ Dao.Alignment.Governance.GovFairness.EventualService rS (V5BrakeActive 1) (V5BrakeCleared 1)) ∧
      (∀ (r : Run v5NonHumanProcess) (bId nId rId scp : Nat),
        V5ClockProgress (liftV5NonHumanRun r) →
        Dao.Alignment.Governance.GovFairness.PosWeakFair v5NonHumanProcess r (.sunsetRelease bId) →
        Dao.Alignment.Governance.GovFairness.EventualService r (V5BrakeActive bId) (V5BrakeCleared bId) ∧
        (∀ n, V5ScopeSuspendedSafe nId rId scp bId (r.state n) → V5BrakeActive bId (r.state n) →
          ∃ k, n ≤ k ∧ V5BrakeReleased bId (r.state k) ∧ V5ScopeSuspendedSafe nId rId scp bId (r.state k))) ∧
      (∀ (r : Run v5NonHumanProcess) (bId nId rId scp P Δ : Nat),
        V5ClockPeriod P (liftV5NonHumanRun r) →
        Dao.Alignment.Governance.GovFairness.BoundedFair v5NonHumanProcess Δ r (.sunsetRelease bId) →
        ∀ n b u, findBrake? bId (r.state n).brakes = some b → b.status = .active u →
          ∃ k, n ≤ k ∧ k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) + b.reinvokeBudget * (P * b.sunsetDuration + Δ) ∧
            V5BrakeReleased bId (r.state k) ∧
            (V5ScopeSuspendedSafe nId rId scp bId (r.state n) → V5ScopeSuspendedSafe nId rId scp bId (r.state k))) ∧
      (∃ rF : Run v5NonHumanProcess, rF.state 0 = s₀ ∧ V5ClockProgress (liftV5NonHumanRun rF) ∧
        Dao.Alignment.Governance.GovFairness.BoundedFair v5NonHumanProcess 0 rF (.sunsetRelease 1) ∧
        Dao.Alignment.Governance.GovFairness.BoundedEventualService rF (V5BrakeActive 1) (V5BrakeCleared 1) 1) ∧
      (∃ s2 s12 sC sR : V5FullState, v5FullStep s₀ (.sunsetRelease 2) s2 ∧ V5ScopeSuspendedSafe 1 10 2 1 s2 ∧
        v5FullStep s2 (.sunsetRelease 1) s12 ∧ (∀ s', ¬ v5FullStep s12 (.humanReauthorize 1 1 true) s') ∧
        v5FullStep s12 (.resolveContestation 1 true) sC ∧ (∀ s', ¬ v5FullStep sC (.humanReauthorize 1 2 true) s') ∧
        v5FullStep sC (.humanReauthorize 1 1 true) sR) := by
  rcases v5Class9LivenessSeparationAndFairRestoration with
    ⟨s₀, _, _, hV, hO, _, ⟨rS, hS0, hSP, hSS, _, hSL, _, _⟩, hW, hB, _, ⟨rF, hF0, hFP, _, hFB, hFL, _⟩,
     ⟨s2, s12, sC, sR, h2, _, _, hSafe2, _, h12, _, _, _, hB12, hRes, hB2, hAuth, _⟩⟩
  exact ⟨s₀, hV, hO, ⟨rS, hS0, hSP, hSS, hSL⟩, hW, hB, ⟨rF, hF0, hFP, hFB, hFL⟩,
    ⟨s2, s12, sC, sR, h2, hSafe2, h12, hB12, hRes, hB2, hAuth⟩⟩

end Dao.Alignment.Spine
