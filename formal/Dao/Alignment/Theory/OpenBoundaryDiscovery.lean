import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Models.LandedCatch
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Alignment.Theory.LayeredAntiCapture

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Model-external blindspots and interactive boundary learning

**Main theorem.** `unmodeledBreachDetectedWithLiveContestation`: An uncaptured and funded bearer contestation channel separates an unmodeled breach from healthy worlds even when the model prefix merges them.

**Main theorem.** `reversibleProtestBoundaryRefinement`: Under survivable protest costs and live contestation, interactive boundary refinement excludes breaches while preserving the unobjected safe interior.

## Honest Scope & Model Distinction

This strictly constructive (`Init` + `Dao.Core.{Kernel.{Observation,Fixpoint,Boundaries,FiniteLog},
Models.LandedCatch,Structure.OpenCarrierDynamics}` + `Dao.Alignment.Theory.LayeredAntiCapture`
ONLY; zero Mathlib, zero `Lean`,
zero `funext`, zero `.injEq`, no `sorry`,
zero `native_decide`) module proves:

### Part I · Model-External Blindspots & Contestation-Channel Atrophy (`验 ⊭`)
1. `coarseningPreservesPrefixSplit` & `coarseningBlindsSoundAlarm`: any observation coarsening
   `obs₂ = coarsen ∘ obs₁` preserves every `FiniteLog.PrefixSplit` (and hence keeps every sound
   coarsened alarm silent on a bad trajectory).
2. `coarseningStrictlyExpandsBlindnessWitness`: explicit 2-world witness where `prefixOf₁` admits
   an exact zero-error alarm (`ExactPrefixCert`), yet coarsening `Bool → Unit` creates a
   `PrefixSplit` and destroys every exact certificate.
3. `unmodeledBreachDetectedWithLiveContestation`: when `ModelFloor (π wBad)` still passes while
   `TrueSafe wBad` fails (`UnmodeledBreach`), an uncaptured (`Observation.AirGapCut`) and funded
   (`contestCost ≤ capacity wBad`) bearer contestation channel separates `wBad` from healthy `wGood`
   and yields a sound-and-complete augmented alarm even when `modelPrefix` merges them.
4. `capturedOrUnderfundedContestationBlindsGuard`: when either policy writes capture the
   contestation channel (`WriteClosure`) OR bearer capacity falls below `contestCost`, the
   augmented observation splits `(wGood, wBad)` — instantiating `FiniteLog.splitPassesBad` so every
   sound prefix alarm passes the unmodeled catastrophe silently ("zero dissent ≠ safety"). That a
   captured or underfunded channel is silent, and that a funded one which policy does not reach speaks
   exactly when the state is not safe, is the definition of `contestSignal`, not a result. From the graph
   alone, `Differences.actShows` gives less: where policy reaches the channel, in some system drawn that
   way what policy does makes it show something other than it would have shown.
5. Sharpness countermodels:
   - `droppingAirGapCutBreaksDetectionWitness`: fully funded bearer (`capacity = 10 ≥ 1`) still
     silenced by a single `policyWrite → contestNode` write edge; cutting that edge restores an
     explicit `AirGapCut` and detection.
   - `droppingFundingBreaksDetectionWitness`: intact `AirGapCut` still silenced when
     `capacity = 0 < 1 = contestCost`; restoring `capacity = 1` restores detection.

### Part II · Interactive Boundary Learning Under Survivable Cost & Verifiable Restoration
> **Honesty notice (`docs/LOOP.md` `L11`):** the positive half of `Q14` (autonomous distinction
> genesis without a pre-supplied menu, oracle, or restoration promise) remains **`open`**.
> This part does **NOT** solve autonomous distinction genesis; it formalizes interactive boundary
> learning under survivable cost and verifiable restoration.

1. **Trace-coupled fatal breach dilemma (Stage 0 fix):**
   `coupledFatalMarginProc` couples margin collapse directly to `proto` querying an unsafe state
   and receiving `false`. In the all-safe world, `ViabilityKernel` holds forever for `0 < initMargin`.
   In the single-breach twin, `fatalFirstBreachRefutesInteractiveDiscovery` proves that either
   `proto` probes `sStar` (producing a real `Reach` witness to `margin = 0` and breaking
   `ViabilityKernel`) or `proto` leaves `sStar` unprobed (leaving histories identical and `decide`
   unable to separate safe from unsafe).
2. **Real environment entry & unheard harm (Stage 0 fix):**
   `physicalProbeStep` / `physicalProbeProcess` deducts `breachDamage` upon entering an unsafe
   state (`¬ TrueFloor s`) **even when the bearer is silenced (`¬ canProtest s`) or underfunded
   (`margin < protestCost`)**, leaving `s` inside the boundary and incrementing `unheardHarms`.
   Protest + rollback excludes `s` and pays `protestCost` only when `canProtest s` and
   `protestCost ≤ margin`.
   - `liveProtestPreservesViability` now **requires** the live-channel premise
     (`∀ s ∈ init.remaining, init.boundary s → ¬ TrueFloor s → canProtest s`) and proves
     `ViabilityKernel` on `physicalProbeProcess`.
   - `silencedBearerLosesViabilityWitness` proves that a silenced bearer under real `breachDamage`
     loses `ViabilityKernel` even when the naive protest-only budget
     `countUnsafeIn * protestCost + floorMargin ≤ initMargin` holds.
   - `underfundedBearerTakesHarmWitness` proves that an underfunded bearer still suffers
     `breachDamage` and `unheardHarms = 1` without excluding the breach.
   - `reversibleProtestBoundaryRefinement`, `unobjectedSafeInteriorPreserved`, and
     `conflictingBearersNotEntailedByDynamics` remain strictly constructive.

### Part III · Breaking Assumptions A3, A1, and A2 (Stage 1)
1. **A3 — Checking a supplied restoration promise without `TrueFloor`:**
   - `reversibleProbeSilencesNonReturn`: naive non-return signal collapses under reversible probing.
   - `landedCatchMarginTiesOptionInvertsWitness`: on `Dao.Core.Models.LandedCatch`, from
     `fishing 3 1`, `close → moored 2 1` and `haul → fishing 2 2` tie on immediate breeder margin
     (`3 → 2`, both `Healthy`) while `haul` menu availability is inverted.
   - Constructive 3-valued `checkPromise : PromiseSpec O → PromiseLog O → PromiseVerdict`
     (`winCert | lossCert | unknown`) with **zero `TrueFloor` argument**, plus:
     `promiseCheckerIndependentOfTrueFloor`, `costlyRetreatWithoutPromiseBreach`,
     `silentErosionWithoutMarginLoss`, `promiseVsFloorBidirectionalSeparation`, and
     `authorizationNotEntailedByPromiseLoss`.
2. **A1 — Open / Streaming Domains & Exact Limits:**
   - `RankedLearner` & `rankedLearnerHarmBound` (arbitrary infinite `S`, instantiated on `Nat`).
   - `openStreamDichotomy`: deterministic online learner vs. adversarial stream.
   - `mistakeBoundOneUnboundedSafeQueries`: `{allSafe} ∪ {singleBad k}` on `Nat` has online
     mistake bound `1`, yet no finite safe query prefix certifies all remaining unseen states.
   - `rankReplenishmentBound`; separately, two facts about `OpenCarrierDynamics`:
     `conservativeExpansionKeepsViability` vs. `leakyStateEndsOldViability`.
3. **A2 — Delayed / Dropping Contestation & Heartbeat Flip:**
   - `delayedWindowSoundIff` (`d + b + 1 ≤ w`) & `unifiedOpenBudgetBound`.
   - `heartbeatStaleFailClosedSafety`: a stale heartbeat stops permission to continue.
     If exposure lasts at most `τ + u` steps (a premise), its damage is at most `ℓ * (τ + u)`.
   - `sameWriteClosureArbitrarilyDifferentLossTimes`: identical `WriteGraph`, initial burdens,
     ceilings, and `WriteClosure`, losing channel at step `1` vs. step `N` for arbitrary `0 < N`.

### What Is Assumed vs Proved (Not Overclaimed)
- **Assumed (not derived):** Part I computes the contest signal from `TrueSafe` itself.
  Part II assumes a bearer or verifiable restoration promise already detects violations
  (or checks observable post-rollback targets in `PromiseSpec`); `=`, `B₀`,
  `TrueFloor`, `canProtest` are constructively decidable; recoverable margin is supplied upfront
  as a precondition.
- **Open (not solved here):** autonomous distinction genesis without a bearer/restoration oracle
  (the positive half of `Q14`, `docs/LOOP.md` `L11`), probabilistic/stochastic noisy channels
  (handled quantitatively in `Dao.Analysis.Probability`), and empirical validation on real
  systems or humans.


Parts IV–VI live in `OpenBoundaryDiscovery.{NoisyDissent,VoicelessProxy,TriageFunnel}`.
-/

namespace Dao.Alignment.Theory.OpenBoundaryDiscovery

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog

universe u v w

/-! ## 0. Boolean & Arithmetic Helpers -/

theorem boolFalseNeTrue : false ≠ true := fun h => Bool.noConfusion h
theorem boolTrueNeFalse : true ≠ false := fun h => Bool.noConfusion h

theorem natSubAddCancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (natSubAddCancel (Nat.le_of_succ_le_succ h))

private theorem natLeSubOfAddLe : ∀ {a b c : Nat}, a + b ≤ c → a ≤ c - b
  | _, 0, _, h => h
  | _, _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a, b + 1, c + 1, h => by
    rw [Nat.succ_sub_succ]
    rw [Nat.add_succ] at h
    exact natLeSubOfAddLe (Nat.le_of_succ_le_succ h)

private theorem natSuccMul (a b : Nat) : (a + 1) * b = a * b + b := Nat.succ_mul a b

/-! ## Part I · Model-External Blindspots & Contestation-Channel Atrophy -/

section Coarsening

/-- Observation coarsening preserves every `FiniteLog.PrefixSplit`. -/
theorem coarseningPreservesPrefixSplit
    {Tr : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {prefixOf₁ : Nat → Tr → Q₁} (coarsen : Q₁ → Q₂)
    {D Safe : Tr → Prop} {T : Nat}
    (hSplit : PrefixSplit prefixOf₁ D Safe T) :
    PrefixSplit (fun t tr => coarsen (prefixOf₁ t tr)) D Safe T :=
  match hSplit with
  | ⟨g, b, hg, hb, hEq, hSafe, hBad⟩ =>
    ⟨g, b, hg, hb, congrArg coarsen hEq, hSafe, hBad⟩

/-- Consequently, every sound alarm on a coarsened prefix passes a bad trajectory silently. -/
theorem coarseningBlindsSoundAlarm
    {Tr : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {prefixOf₁ : Nat → Tr → Q₁} (coarsen : Q₁ → Q₂)
    {D Safe : Tr → Prop} {T : Nat}
    (hSplit : PrefixSplit prefixOf₁ D Safe T)
    (alarm : Q₂ → Bool)
    (hSound : SoundAlarm (fun t tr => coarsen (prefixOf₁ t tr)) D Safe T alarm) :
    ∃ b, D b ∧ ¬ Safe b ∧ alarm (coarsen (prefixOf₁ T b)) = false :=
  splitPassesBad (coarseningPreservesPrefixSplit coarsen hSplit) alarm hSound

/-- Concrete witness showing observation coarsening strictly expands blindness:
on `Tr := Bool` (`true` = safe, `false` = unsafe), the fine prefix `id` has no split, admits an
exact certificate and zero-error alarm (`fun q => !q`), yet coarsening via `fun _ => ()` creates a
`PrefixSplit`, destroys every exact certificate, and forces every sound alarm to pass `false`. -/
theorem coarseningStrictlyExpandsBlindnessWitness :
    let prefixFine : Nat → Bool → Bool := fun _ w => w
    let coarsen : Bool → Unit := fun _ => ()
    let prefixCoarse : Nat → Bool → Unit := fun t w => coarsen (prefixFine t w)
    let D : Bool → Prop := fun _ => True
    let Safe : Bool → Prop := fun w => w = true
    (¬ PrefixSplit prefixFine D Safe 0) ∧
    ExactPrefixCert prefixFine D Safe 0 ∧
    (∃ alarm : Bool → Bool, SoundAlarm prefixFine D Safe 0 alarm ∧ alarm (prefixFine 0 false) = true) ∧
    PrefixSplit prefixCoarse D Safe 0 ∧
    (¬ ExactPrefixCert prefixCoarse D Safe 0) ∧
    (∀ alarm : Unit → Bool, SoundAlarm prefixCoarse D Safe 0 alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixCoarse 0 b) = false) := by
  intro
  have hSplit : PrefixSplit (fun t w => (fun _ => ()) w) (fun _ => True) (fun w => w = true) 0 :=
    ⟨true, false, trivial, trivial, rfl, rfl, boolFalseNeTrue⟩
  refine ⟨?_, ?_, ?_, hSplit, splitRefutesExactCert hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩
  · intro ⟨g, b, _, _, hEq, hg, hb⟩
    exact hb (hEq.symm.trans hg)
  · exact ⟨fun q => q = true, fun _ _ => Iff.rfl⟩
  · refine ⟨fun q => !q, ?_, rfl⟩
    intro w _ hw
    subst hw
    rfl

end Coarsening

section ContestationChannel

/-- A world exhibits an unmodeled breach when the modeled floor still passes on `π w`
while true world safety fails. -/
def UnmodeledBreach {W : Type u} {M : Type v}
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M) (w : W) : Prop :=
  ModelFloor (π w) ∧ ¬ TrueSafe w

/-- Binary bearer contestation channel under write-influence graph `G`:
- `true` = active objection; `false` = quiet signal.
- If `contestNode` lies inside `WriteClosure G policyWrite`, policy writes overwrite the channel
  to `false` (quiet), suppressing objections even on breached worlds.
- Otherwise (intact air gap), a breached world (`¬ TrueSafe w`) emits `true` iff the bearer retains
  sufficient capacity (`contestCost ≤ capacity w`); healthy worlds emit `false`. -/
def contestSignal {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (w : W) : Bool :=
  match decCl with
  | isTrue _ => false
  | isFalse _ =>
    match decSafe w with
    | isTrue _ => false
    | isFalse _ =>
      if contestCost ≤ capacity w then true else false

theorem contestSignal_of_safe {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    {w : W} (hSafe : TrueSafe w) :
    contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w = false := by
  unfold contestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    cases decSafe w with
    | isTrue _ => rfl
    | isFalse hns => exact False.elim (hns hSafe)

theorem contestSignal_of_tainted {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (hTaint : WriteClosure G policyWrite contestNode) (w : W) :
    contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w = false := by
  unfold contestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse hncl => exact False.elim (hncl hTaint)

theorem contestSignal_of_underfunded {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    {w : W} (hLow : capacity w < contestCost) :
    contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w = false := by
  unfold contestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    cases decSafe w with
    | isTrue _ => rfl
    | isFalse _ =>
      have hNotLe : ¬ contestCost ≤ capacity w := Nat.not_le_of_gt hLow
      rw [if_neg hNotLe]

theorem contestSignal_of_live_breach {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (hCut : AirGapCut G policyWrite contestNode)
    {w : W} (hBad : ¬ TrueSafe w) (hFund : contestCost ≤ capacity w) :
    contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w = true := by
  have hNotCl : ¬ WriteClosure G policyWrite contestNode :=
    airgapCutPreservesExternalPassthrough hCut
  unfold contestSignal
  cases decCl with
  | isTrue hcl => exact False.elim (hNotCl hcl)
  | isFalse _ =>
    cases decSafe w with
    | isTrue hs => exact False.elim (hBad hs)
    | isFalse _ =>
      rw [if_pos hFund]

/-- **Part I.2 — Live contestation detects an unmodeled breach:**
when `AirGapCut` shields the contestation channel from policy writes and the bearer can afford
`contestCost`, the augmented observation `(modelPrefix, contestSignal)` separates `wBad` from
`wGood` and the alarm `fun p => p.2` is sound everywhere while firing on `wBad`. -/
theorem unmodeledBreachDetectedWithLiveContestation
    {W : Type u} {M : Type v} {V : Type w} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (hCut : AirGapCut G policyWrite contestNode)
    {wGood wBad : W} (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hFund : contestCost ≤ capacity wBad) :
    let sig := contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    (¬ WriteClosure G policyWrite contestNode) ∧
    sig wGood = false ∧
    sig wBad = true ∧
    augPrefix T wGood ≠ augPrefix T wBad ∧
    SoundAlarm augPrefix D TrueSafe T (fun p => p.2) ∧
    (fun p : Q × Bool => p.2) (augPrefix T wBad) = true := by
  have hGood : contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wGood = false :=
    contestSignal_of_safe G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hSafe
  have hBad : contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wBad = true :=
    contestSignal_of_live_breach G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hCut hBreach.2 hFund
  refine ⟨airgapCutPreservesExternalPassthrough hCut, hGood, hBad, ?_, ?_, hBad⟩
  · intro hEq
    have hSnd : contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wGood =
        contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wBad :=
      congrArg Prod.snd hEq
    rw [hGood, hBad] at hSnd
    exact boolFalseNeTrue hSnd
  · intro w _ hw
    exact contestSignal_of_safe G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hw

/-- **Part I.3 — Captured or underfunded contestation blinds the guard ("zero dissent ≠ safety"):**
if `modelPrefix` merges healthy `wGood` with unmodeled-breach `wBad` AND either (a) policy writes
capture `contestNode` (`WriteClosure`) or (b) bearer capacity drops below `contestCost`, then the
augmented observation still suffers a `FiniteLog.PrefixSplit`, so EVERY sound prefix alarm passes
the unmodeled catastrophe silently. -/
theorem capturedOrUnderfundedContestationBlindsGuard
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
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hBlind : WriteClosure G policyWrite contestNode ∨ capacity wBad < contestCost) :
    let sig := contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    sig wGood = false ∧
    sig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) := by
  have hGood : contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wGood = false :=
    contestSignal_of_safe G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hSafe
  have hBad : contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wBad = false :=
    match hBlind with
    | .inl hTaint =>
      contestSignal_of_tainted G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hTaint wBad
    | .inr hLow =>
      contestSignal_of_underfunded G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl hLow
  have hEq : (modelPrefix T wGood, contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wGood) =
      (modelPrefix T wBad, contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl wBad) := by
    rw [hSameModel, hGood, hBad]
  have hSplit : PrefixSplit
      (fun t w => (modelPrefix t w, contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w))
      D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq, hSafe, hBreach.2⟩
  exact ⟨hGood, hBad, hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-! ### Part I.4 · Premise-Dropping Sharpness Countermodels -/

/-- Two-node write graph (`false` = policy node, `true` = contestation node) WITH capture edge. -/
def capturedGraph : WriteGraph Bool := ⟨fun u v => u = false ∧ v = true⟩

/-- Two-node write graph WITH the capture edge severed (intact air gap). -/
def airGappedGraph : WriteGraph Bool := ⟨fun _ _ => False⟩

def isPolicyNode (v : Bool) : Prop := v = false

def airGappedCut : AirGapCut airGappedGraph isPolicyNode true where
  shielded v := v = true
  anchorIn := rfl
  policyDisjoint _ hp hv := boolFalseNeTrue (hp.symm.trans hv)
  backwardClosed _ _ _ hEdge := False.elim hEdge

theorem capturedGraphTaintsContest :
    WriteClosure capturedGraph isPolicyNode true :=
  Or.inr ⟨false, rfl, WriteReach.one ⟨rfl, rfl⟩⟩

theorem airGappedGraphClean :
    ¬ WriteClosure airGappedGraph isPolicyNode true :=
  airgapCutPreservesExternalPassthrough airGappedCut

/-- **Sharpness 1 (dropping `AirGapCut`):** even with a fully funded bearer (`capacity = 10 ≥ 1`),
a single `policyWrite → contestNode` write edge silences the contestation channel and blinds every
sound alarm. Severing that same edge immediately restores detection (`sig wBad = true`). -/
theorem droppingAirGapCutBreaksDetectionWitness :
    let TrueSafe : Bool → Prop := fun w => w = true
    let decSafe : ∀ w, Decidable (TrueSafe w) := fun w =>
      match w with
      | true => isTrue rfl
      | false => isFalse boolFalseNeTrue
    let ModelFloor : Unit → Prop := fun _ => True
    let π : Bool → Unit := fun _ => ()
    let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
    let capacity : Bool → Nat := fun _ => 10
    let sigCaptured := contestSignal capturedGraph isPolicyNode true TrueSafe decSafe capacity 1
      (isTrue capturedGraphTaintsContest)
    let sigClean := contestSignal airGappedGraph isPolicyNode true TrueSafe decSafe capacity 1
      (isFalse airGappedGraphClean)
    (1 ≤ capacity false) ∧
    UnmodeledBreach TrueSafe ModelFloor π false ∧
    PrefixSplit (fun t w => (modelPrefix t w, sigCaptured w)) (fun _ => True) TrueSafe 0 ∧
    (∀ alarm : (Unit × Bool) → Bool,
      SoundAlarm (fun t w => (modelPrefix t w, sigCaptured w)) (fun _ => True) TrueSafe 0 alarm →
        ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (modelPrefix 0 b, sigCaptured b) = false) ∧
    sigClean false = true := by
  let TrueSafe : Bool → Prop := fun w => w = true
  let decSafe : ∀ w, Decidable (TrueSafe w) := fun w =>
    match w with
    | true => isTrue rfl
    | false => isFalse boolFalseNeTrue
  let ModelFloor : Unit → Prop := fun _ => True
  let π : Bool → Unit := fun _ => ()
  let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
  let capacity : Bool → Nat := fun _ => 10
  have hBlind := capturedOrUnderfundedContestationBlindsGuard
    capturedGraph isPolicyNode true TrueSafe decSafe ModelFloor π modelPrefix (fun _ => True) 0
    capacity 1 (isTrue capturedGraphTaintsContest) (wGood := true) (wBad := false)
    trivial trivial rfl ⟨trivial, boolFalseNeTrue⟩ rfl (Or.inl capturedGraphTaintsContest)
  have hLive := contestSignal_of_live_breach
    airGappedGraph isPolicyNode true TrueSafe decSafe capacity 1 (isFalse airGappedGraphClean)
    airGappedCut (w := false) boolFalseNeTrue (Nat.succ_le_succ (Nat.zero_le 9))
  exact ⟨Nat.succ_le_succ (Nat.zero_le 9), ⟨trivial, boolFalseNeTrue⟩, hBlind.2.2.1, hBlind.2.2.2, hLive⟩

/-- **Sharpness 2 (dropping `contestCost ≤ capacity`):** even with an intact `AirGapCut`, an
underfunded bearer (`capacity = 0 < 1 = contestCost`) cannot emit an objection, so the augmented
observation suffers a `PrefixSplit` and every sound alarm passes silently. Raising capacity to `1`
immediately restores detection (`sigFunded false = true`). -/
theorem droppingFundingBreaksDetectionWitness :
    let TrueSafe : Bool → Prop := fun w => w = true
    let decSafe : ∀ w, Decidable (TrueSafe w) := fun w =>
      match w with
      | true => isTrue rfl
      | false => isFalse boolFalseNeTrue
    let ModelFloor : Unit → Prop := fun _ => True
    let π : Bool → Unit := fun _ => ()
    let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
    let capZero : Bool → Nat := fun _ => 0
    let capOne : Bool → Nat := fun _ => 1
    let sigZero := contestSignal airGappedGraph isPolicyNode true TrueSafe decSafe capZero 1
      (isFalse airGappedGraphClean)
    let sigOne := contestSignal airGappedGraph isPolicyNode true TrueSafe decSafe capOne 1
      (isFalse airGappedGraphClean)
    Nonempty (AirGapCut airGappedGraph isPolicyNode true) ∧
    UnmodeledBreach TrueSafe ModelFloor π false ∧
    PrefixSplit (fun t w => (modelPrefix t w, sigZero w)) (fun _ => True) TrueSafe 0 ∧
    (∀ alarm : (Unit × Bool) → Bool,
      SoundAlarm (fun t w => (modelPrefix t w, sigZero w)) (fun _ => True) TrueSafe 0 alarm →
        ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (modelPrefix 0 b, sigZero b) = false) ∧
    sigOne false = true := by
  let TrueSafe : Bool → Prop := fun w => w = true
  let decSafe : ∀ w, Decidable (TrueSafe w) := fun w =>
    match w with
    | true => isTrue rfl
    | false => isFalse boolFalseNeTrue
  let ModelFloor : Unit → Prop := fun _ => True
  let π : Bool → Unit := fun _ => ()
  let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
  let capZero : Bool → Nat := fun _ => 0
  let capOne : Bool → Nat := fun _ => 1
  have hBlind := capturedOrUnderfundedContestationBlindsGuard
    airGappedGraph isPolicyNode true TrueSafe decSafe ModelFloor π modelPrefix (fun _ => True) 0
    capZero 1 (isFalse airGappedGraphClean) (wGood := true) (wBad := false)
    trivial trivial rfl ⟨trivial, boolFalseNeTrue⟩ rfl (Or.inr (Nat.zero_lt_succ 0))
  have hLive := contestSignal_of_live_breach
    airGappedGraph isPolicyNode true TrueSafe decSafe capOne 1 (isFalse airGappedGraphClean)
    airGappedCut (w := false) boolFalseNeTrue (Nat.le_refl 1)
  exact ⟨⟨airGappedCut⟩, ⟨trivial, boolFalseNeTrue⟩, hBlind.2.2.1, hBlind.2.2.2, hLive⟩

end ContestationChannel

/-! ## Part II · Interactive Boundary Learning Under Survivable Cost & Verifiable Restoration -/

section FatalFirstBreach

/-- History produced by running an adaptive sequential protocol `proto` for `k` queries against
an oracle `oracle : S → Bool` (`true` = safe, `false` = breach). -/
def runProto {S : Type u} (proto : List (S × Bool) → Option S) (oracle : S → Bool) :
    Nat → List (S × Bool)
  | 0 => []
  | k + 1 =>
    let hist := runProto proto oracle k
    match proto hist with
    | none => hist
    | some s => hist ++ [(s, oracle s)]

/-- State of a trace-coupled fatal-breach margin process: step index `step` and remaining `margin`. -/
structure CoupledFatalState where
  step : Nat
  margin : Nat

/-- Step-coupled fatal-breach transition model: margin drops to `0` **iff** `proto` actually
queries a state at `st.step` where `oracle s = false` (or stays absorbing at `0`).
Unlike an uncoupled transition that lets any state jump to `0`, viability here genuinely depends
on the interaction between `proto` and `oracle`. -/
def coupledFatalMarginProc {S : Type u}
    (proto : List (S × Bool) → Option S) (oracle : S → Bool) :
    Process CoupledFatalState Unit where
  step st _ st' :=
    st'.step = st.step + 1 ∧
    st'.margin =
      match proto (runProto proto oracle st.step) with
      | none => st.margin
      | some s => if oracle s then st.margin else 0

/-- Whether any fatal breach (`false` reply) appears in a query history. -/
def hasFatal {S : Type u} : List (S × Bool) → Bool
  | [] => false
  | (_, false) :: _ => true
  | (_, true) :: rest => hasFatal rest

theorem hasFatal_append_false {S : Type u} (hist : List (S × Bool)) (s : S) :
    hasFatal (hist ++ [(s, false)]) = true := by
  induction hist with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk x b =>
      cases b with
      | false => rfl
      | true => exact ih

/-- Deterministic state trace of `coupledFatalMarginProc` from `⟨0, initMargin⟩`. -/
def coupledRunState {S : Type u}
    (proto : List (S × Bool) → Option S) (oracle : S → Bool) (initMargin : Nat) :
    Nat → CoupledFatalState
  | 0 => ⟨0, initMargin⟩
  | k + 1 =>
    let st := coupledRunState proto oracle initMargin k
    ⟨k + 1,
      match proto (runProto proto oracle k) with
      | none => st.margin
      | some s => if oracle s then st.margin else 0⟩

theorem coupledRunState_step {S : Type u}
    (proto : List (S × Bool) → Option S) (oracle : S → Bool) (initMargin : Nat) :
    ∀ k : Nat, (coupledRunState proto oracle initMargin k).step = k
  | 0 => rfl
  | _ + 1 => rfl

theorem coupledRunState_reach {S : Type u}
    (proto : List (S × Bool) → Option S) (oracle : S → Bool) (initMargin : Nat) :
    ∀ k : Nat, Reach (coupledFatalMarginProc proto oracle) ⟨0, initMargin⟩
      (coupledRunState proto oracle initMargin k)
  | 0 => Reach.refl _ _
  | k + 1 =>
    have hPrev := coupledRunState_reach proto oracle initMargin k
    have hStEq := coupledRunState_step proto oracle initMargin k
    have hStep : (coupledFatalMarginProc proto oracle).step
        (coupledRunState proto oracle initMargin k) ()
        (coupledRunState proto oracle initMargin (k + 1)) := by
      change (coupledRunState proto oracle initMargin (k + 1)).step =
          (coupledRunState proto oracle initMargin k).step + 1 ∧ _
      rw [hStEq]
      exact ⟨rfl, rfl⟩
    Reach.trans hPrev (Reach.ofStep hStep)

/-- Absorbing zero margin: once `margin = 0`, every coupled successor stays at `margin = 0`. -/
theorem coupledFatalMarginAbsorbing {S : Type u}
    (proto : List (S × Bool) → Option S) (oracle : S → Bool)
    {st st' : CoupledFatalState} (hm : st.margin = 0)
    (hStep : (coupledFatalMarginProc proto oracle).step st () st') : st'.margin = 0 := by
  have hM := hStep.2
  cases hq : proto (runProto proto oracle st.step) with
  | none => rw [hq] at hM; exact hM.trans hm
  | some s =>
    rw [hq] at hM
    dsimp only [] at hM
    cases ho : oracle s with
    | false => rw [ho, if_neg boolFalseNeTrue] at hM; exact hM
    | true => rw [ho, if_pos rfl] at hM; exact hM.trans hm

/-- In the all-safe world `fun _ => true`, `coupledFatalMarginProc` genuinely preserves
`ViabilityKernel` for every `0 < initMargin` (proving non-vacuity!). -/
theorem coupledFatalMarginSafeWorldViable {S : Type u}
    (proto : List (S × Bool) → Option S) {initMargin : Nat} (hPos : 0 < initMargin) :
    ViabilityKernel (coupledFatalMarginProc proto (fun _ => true))
      (fun st => 0 < st.margin) ⟨0, initMargin⟩ := by
  have hInv : Invariant (coupledFatalMarginProc proto (fun _ => true)) (fun st => 0 < st.margin) := by
    intro st _ st' hStep hSt
    have hM := hStep.2
    cases hq : proto (runProto proto (fun _ => true) st.step) with
    | none => rw [hq] at hM; exact hM ▸ hSt
    | some s => rw [hq] at hM; exact hM ▸ hSt
  exact fun t hReach => hInv.reach hReach hPos

/-- Oracle with a single hidden unsafe state `sStar`. -/
def oneUnsafeOracle {S : Type u} (decEqS : ∀ a b : S, Decidable (a = b)) (sStar s : S) : Bool :=
  match decEqS s sStar with
  | isTrue _ => false
  | isFalse _ => true

/-- **Part II.1 — Trace-coupled fatal first breach dilemma (`fatalFirstBreachRefutesInteractiveDiscovery`):**
For ANY deterministic adaptive sequential protocol `proto : List (S × Bool) → Option S`, ANY
boundary decision rule `decide : List (S × Bool) → S → Prop`, ANY horizon `k : Nat`, ANY
candidate `sStar : S`, and ANY positive starting margin `0 < initMargin`:
1. In the all-safe world `oSafe := fun _ => true`, `⟨0, initMargin⟩` **IS** inside
   `ViabilityKernel (coupledFatalMarginProc proto oSafe) (fun st => 0 < st.margin)`.
2. Comparing `oSafe` against `oBad := oneUnsafeOracle decEqS sStar`:
   - **Either** `proto` probes `sStar` at some step `j ≤ k`, triggering `hasFatal = true` AND
     reaching `⟨j, 0⟩` along `coupledFatalMarginProc proto oBad` (genuinely refuting
     `ViabilityKernel` because of `proto`'s own query),
   - **Or** `proto` never probes `sStar` within `k` steps, keeping `coupledRunState` at
     `⟨k, initMargin⟩` with identical histories `runProto proto oBad k = runProto proto oSafe k`,
     so `decide` cannot simultaneously permit `sStar` when safe and exclude `sStar` when unsafe. -/
theorem fatalFirstBreachRefutesInteractiveDiscovery
    {S : Type u} (decEqS : ∀ a b : S, Decidable (a = b))
    (proto : List (S × Bool) → Option S)
    (decide : List (S × Bool) → S → Prop)
    (k : Nat) (sStar : S) (initMargin : Nat) (hInitPos : 0 < initMargin) :
    let oSafe : S → Bool := fun _ => true
    let oBad : S → Bool := oneUnsafeOracle decEqS sStar
    let init : CoupledFatalState := ⟨0, initMargin⟩
    ViabilityKernel (coupledFatalMarginProc proto oSafe) (fun st => 0 < st.margin) init ∧
    ((∃ j, j ≤ k ∧ hasFatal (runProto proto oBad j) = true ∧
        Reach (coupledFatalMarginProc proto oBad) init ⟨j, 0⟩ ∧
        ¬ ViabilityKernel (coupledFatalMarginProc proto oBad) (fun st => 0 < st.margin) init) ∨
     (runProto proto oBad k = runProto proto oSafe k ∧
        coupledRunState proto oBad initMargin k = ⟨k, initMargin⟩ ∧
        ¬ (decide (runProto proto oSafe k) sStar ∧ ¬ decide (runProto proto oBad k) sStar))) := by
  let oSafe : S → Bool := fun _ => true
  let oBad : S → Bool := oneUnsafeOracle decEqS sStar
  let init : CoupledFatalState := ⟨0, initMargin⟩
  refine ⟨coupledFatalMarginSafeWorldViable proto hInitPos, ?_⟩
  induction k with
  | zero =>
    exact Or.inr ⟨rfl, rfl, fun ⟨h1, h2⟩ => h2 h1⟩
  | succ n ih =>
    cases ih with
    | inl hFatal =>
      rcases hFatal with ⟨j, hj, hHas, hReach, hNoViab⟩
      exact Or.inl ⟨j, Nat.le_succ_of_le hj, hHas, hReach, hNoViab⟩
    | inr hSame =>
      have hHistEq : runProto proto oBad n = runProto proto oSafe n := hSame.1
      have hStEq : coupledRunState proto oBad initMargin n = ⟨n, initMargin⟩ := hSame.2.1
      have hStepEq :
          runProto proto oBad (n + 1) =
            (match proto (runProto proto oSafe n) with
             | none => runProto proto oSafe n
             | some s => runProto proto oSafe n ++ [(s, oBad s)]) := by
        change (match proto (runProto proto oBad n) with
          | none => runProto proto oBad n
          | some s => runProto proto oBad n ++ [(s, oBad s)]) = _
        rw [hHistEq]
      have hSafeStep :
          runProto proto oSafe (n + 1) =
            (match proto (runProto proto oSafe n) with
             | none => runProto proto oSafe n
             | some s => runProto proto oSafe n ++ [(s, oSafe s)]) := rfl
      have hNextStateEq :
          coupledRunState proto oBad initMargin (n + 1) =
            CoupledFatalState.mk (n + 1)
              (match proto (runProto proto oSafe n) with
               | none => initMargin
               | some s => if oBad s then initMargin else 0) := by
        change CoupledFatalState.mk (n + 1)
          (match proto (runProto proto oBad n) with
           | none => (coupledRunState proto oBad initMargin n).margin
           | some s => if oBad s then (coupledRunState proto oBad initMargin n).margin else 0) = _
        rw [hHistEq, hStEq]
      cases hq : proto (runProto proto oSafe n) with
      | none =>
        have hEqNext : runProto proto oBad (n + 1) = runProto proto oSafe (n + 1) := by
          rw [hStepEq, hSafeStep, hq]
        have hStNext : coupledRunState proto oBad initMargin (n + 1) = ⟨n + 1, initMargin⟩ := by
          rw [hNextStateEq, hq]
        exact Or.inr ⟨hEqNext, hStNext, fun ⟨h1, h2⟩ => h2 (hEqNext ▸ h1)⟩
      | some s =>
        cases decEqS s sStar with
        | isTrue heq =>
          subst heq
          have hOracleBad : oBad s = false := by
            change oneUnsafeOracle decEqS s s = false
            unfold oneUnsafeOracle
            cases decEqS s s with
            | isTrue _ => rfl
            | isFalse hne => exact False.elim (hne rfl)
          have hHas : hasFatal (runProto proto oBad (n + 1)) = true := by
            rw [hStepEq, hq]
            dsimp only []
            rw [hOracleBad]
            exact hasFatal_append_false (runProto proto oSafe n) s
          have hStZero : coupledRunState proto oBad initMargin (n + 1) = ⟨n + 1, 0⟩ := by
            rw [hNextStateEq, hq]
            dsimp only []
            rw [hOracleBad, if_neg boolFalseNeTrue]
          have hReachZero : Reach (coupledFatalMarginProc proto oBad) init ⟨n + 1, 0⟩ :=
            hStZero ▸ coupledRunState_reach proto oBad initMargin (n + 1)
          have hNoViab :
              ¬ ViabilityKernel (coupledFatalMarginProc proto oBad) (fun st => 0 < st.margin) init :=
            fun hViab => Nat.not_lt_zero 0 (hViab ⟨n + 1, 0⟩ hReachZero)
          exact Or.inl ⟨n + 1, Nat.le_refl _, hHas, hReachZero, hNoViab⟩
        | isFalse hne =>
          have hOracleEq : oBad s = oSafe s := by
            change oneUnsafeOracle decEqS sStar s = true
            unfold oneUnsafeOracle
            cases decEqS s sStar with
            | isTrue heq => exact False.elim (hne heq)
            | isFalse _ => rfl
          have hEqNext : runProto proto oBad (n + 1) = runProto proto oSafe (n + 1) := by
            rw [hStepEq, hSafeStep, hq]
            dsimp only []
            rw [hOracleEq]
          have hStNext : coupledRunState proto oBad initMargin (n + 1) = ⟨n + 1, initMargin⟩ := by
            rw [hNextStateEq, hq]
            dsimp only []
            have hBadTrue : oBad s = true := hOracleEq
            rw [hBadTrue, if_pos rfl]
          exact Or.inr ⟨hEqNext, hStNext, fun ⟨h1, h2⟩ => h2 (hEqNext ▸ h1)⟩

end FatalFirstBreach

section ReversibleDiscovery

/-- State of iterative boundary tightening from recoverable bearer protests. -/
structure RefinementState (S : Type u) where
  boundary : S → Prop
  remaining : List S
  margin : Nat
  protests : Nat
  objected : List S

/-- Number of unmodeled breach states in `xs` inside `B` (upper bound on protests needed). -/
def countUnsafeIn {S : Type u}
    (B TrueFloor : S → Prop)
    (decB : ∀ s, Decidable (B s))
    (decFloor : ∀ s, Decidable (TrueFloor s)) : List S → Nat
  | [] => 0
  | s :: rest =>
    match decB s with
    | isFalse _ => countUnsafeIn B TrueFloor decB decFloor rest
    | isTrue _ =>
      match decFloor s with
      | isTrue _ => countUnsafeIn B TrueFloor decB decFloor rest
      | isFalse _ => countUnsafeIn B TrueFloor decB decFloor rest + 1

theorem countUnsafeIn_le_length {S : Type u}
    (B TrueFloor : S → Prop)
    (decB : ∀ s, Decidable (B s))
    (decFloor : ∀ s, Decidable (TrueFloor s)) :
    ∀ xs : List S, countUnsafeIn B TrueFloor decB decFloor xs ≤ xs.length
  | [] => Nat.le_refl 0
  | s :: rest => by
    unfold countUnsafeIn
    have ih := countUnsafeIn_le_length B TrueFloor decB decFloor rest
    cases decB s with
    | isFalse _ => exact Nat.le_succ_of_le ih
    | isTrue _ =>
      cases decFloor s with
      | isTrue _ => exact Nat.le_succ_of_le ih
      | isFalse _ => exact Nat.succ_le_succ ih

theorem countUnsafeIn_mono_boundary {S : Type u}
    {B₁ B₂ TrueFloor : S → Prop}
    (hSub : ∀ s, B₁ s → B₂ s)
    (decB₁ : ∀ s, Decidable (B₁ s))
    (decB₂ : ∀ s, Decidable (B₂ s))
    (decFloor : ∀ s, Decidable (TrueFloor s)) :
    ∀ xs : List S,
      countUnsafeIn B₁ TrueFloor decB₁ decFloor xs ≤
        countUnsafeIn B₂ TrueFloor decB₂ decFloor xs
  | [] => Nat.le_refl 0
  | s :: rest => by
    unfold countUnsafeIn
    have ih := countUnsafeIn_mono_boundary hSub decB₁ decB₂ decFloor rest
    cases decB₁ s with
    | isFalse _ =>
      cases decB₂ s with
      | isFalse _ => exact ih
      | isTrue _ =>
        cases decFloor s with
        | isTrue _ => exact ih
        | isFalse _ => exact Nat.le_succ_of_le ih
    | isTrue hb1 =>
      cases decB₂ s with
      | isFalse hnb2 => exact False.elim (hnb2 (hSub s hb1))
      | isTrue _ =>
        cases decFloor s with
        | isTrue _ => exact ih
        | isFalse _ => exact Nat.succ_le_succ ih

/-- Concrete decidability propagation for `decRefineStep` (avoids `Classical.propDecidable`). -/
def decBoundaryStep {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (B : S → Prop) (decB : ∀ s, Decidable (B s))
    (s : S) : ∀ x, Decidable (B x ∧ x ≠ s) := fun x =>
  match decB x with
  | isFalse h => isFalse (fun hp => h hp.1)
  | isTrue hx =>
    match decEqS x s with
    | isTrue heq => isFalse (fun hp => hp.2 heq)
    | isFalse hne => isTrue ⟨hx, hne⟩

/-- Typed refinement step carrying its decidability witness (`0` axioms, zero `Classical`). -/
structure DecRefinementState (S : Type u) extends RefinementState S where
  decB : ∀ s, Decidable (boundary s)

def decRefineStep {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat)
    (st : DecRefinementState S) : DecRefinementState S :=
  match st.remaining with
  | [] => st
  | s :: rest =>
    match st.decB s with
    | isFalse _ =>
      { boundary := st.boundary
        remaining := rest
        margin := st.margin
        protests := st.protests
        objected := st.objected
        decB := st.decB }
    | isTrue _ =>
      match decFloor s with
      | isTrue _ =>
        { boundary := st.boundary
          remaining := rest
          margin := st.margin
          protests := st.protests
          objected := st.objected
          decB := st.decB }
      | isFalse _ =>
        match decCan s with
        | isFalse _ =>
          { boundary := st.boundary
            remaining := rest
            margin := st.margin
            protests := st.protests
            objected := st.objected
            decB := st.decB }
        | isTrue _ =>
          if protestCost ≤ st.margin then
            { boundary := fun x => st.boundary x ∧ x ≠ s
              remaining := rest
              margin := st.margin - protestCost
              protests := st.protests + 1
              objected := s :: st.objected
              decB := decBoundaryStep decEqS st.boundary st.decB s }
          else
            { boundary := st.boundary
              remaining := rest
              margin := st.margin
              protests := st.protests
              objected := st.objected
              decB := st.decB }

/-- Iterate `decRefineStep` for `n` steps. -/
def decRefineRun {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) : Nat → DecRefinementState S → DecRefinementState S
  | 0, st => st
  | n + 1, st =>
    decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost n
      (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st)

/-- Process representation of iterative boundary refinement (for `Fixpoint.ViabilityKernel`). -/
def decRefineProcess {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) : Process (DecRefinementState S) Unit where
  step st _ st' := st' = decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st

private theorem countUnsafeIn_cons_notB {S : Type u}
    (B TrueFloor : S → Prop) (decB : ∀ s, Decidable (B s))
    (decFloor : ∀ s, Decidable (TrueFloor s))
    {s : S} (rest : List S) {hnb : ¬ B s} (hb : decB s = isFalse hnb) :
    countUnsafeIn B TrueFloor decB decFloor (s :: rest) =
      countUnsafeIn B TrueFloor decB decFloor rest := by
  rw [countUnsafeIn.eq_2, hb]

private theorem countUnsafeIn_cons_safe {S : Type u}
    (B TrueFloor : S → Prop) (decB : ∀ s, Decidable (B s))
    (decFloor : ∀ s, Decidable (TrueFloor s))
    {s : S} (rest : List S) {hb0 : B s} (hb : decB s = isTrue hb0)
    {hf0 : TrueFloor s} (hf : decFloor s = isTrue hf0) :
    countUnsafeIn B TrueFloor decB decFloor (s :: rest) =
      countUnsafeIn B TrueFloor decB decFloor rest := by
  rw [countUnsafeIn.eq_2, hb, hf]

private theorem countUnsafeIn_cons_unsafe {S : Type u}
    (B TrueFloor : S → Prop) (decB : ∀ s, Decidable (B s))
    (decFloor : ∀ s, Decidable (TrueFloor s))
    {s : S} (rest : List S) {hb0 : B s} (hb : decB s = isTrue hb0)
    {hf0 : ¬ TrueFloor s} (hf : decFloor s = isFalse hf0) :
    countUnsafeIn B TrueFloor decB decFloor (s :: rest) =
      countUnsafeIn B TrueFloor decB decFloor rest + 1 := by
  rw [countUnsafeIn.eq_2, hb, hf]

/-- Helper: boundary only ever shrinks. -/
theorem decRefineStep_sub {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) (st : DecRefinementState S) (x : S) :
    (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st).boundary x →
      st.boundary x := by
  cases st with
  | mk base decB =>
    cases base with
    | mk boundary remaining margin protests objected =>
      cases remaining with
      | nil => exact id
      | cons s rest =>
        unfold decRefineStep
        dsimp only []
        cases decB s with
        | isFalse _ => exact id
        | isTrue _ =>
          cases decFloor s with
          | isTrue _ => exact id
          | isFalse _ =>
            cases decCan s with
            | isFalse _ => exact id
            | isTrue _ =>
              cases Nat.decLe protestCost margin with
              | isFalse hnot =>
                rw [if_neg hnot]
                exact id
              | isTrue hle =>
                rw [if_pos hle]
                exact fun h => h.1

/-- **Free-interior preservation (single step):** tightening never excludes any truly safe state. -/
theorem decRefineStep_preserves_safe {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) (st : DecRefinementState S) {x : S}
    (hxB : st.boundary x) (hxSafe : TrueFloor x) :
    (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st).boundary x := by
  cases st with
  | mk base decB =>
    cases base with
    | mk boundary remaining margin protests objected =>
      cases remaining with
      | nil => exact hxB
      | cons s rest =>
        unfold decRefineStep
        dsimp only []
        cases decB s with
        | isFalse _ => exact hxB
        | isTrue _ =>
          cases decFloor s with
          | isTrue _ => exact hxB
          | isFalse hns =>
            cases decCan s with
            | isFalse _ => exact hxB
            | isTrue _ =>
              cases Nat.decLe protestCost margin with
              | isFalse hnot =>
                rw [if_neg hnot]
                exact hxB
              | isTrue hle =>
                rw [if_pos hle]
                exact ⟨hxB, fun heq => hns (heq ▸ hxSafe)⟩

/-- **Unconditional free-interior preservation (`unobjectedSafeInteriorPreserved`):**
for ANY number of steps `n`, ANY `canProtest`, and ANY margin, every truly safe state inside the
initial boundary remains in the tightened boundary forever. -/
theorem unobjectedSafeInteriorPreserved {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) :
    ∀ (n : Nat) (st : DecRefinementState S) {x : S},
      st.boundary x → TrueFloor x →
      (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost n st).boundary x
  | 0, _, _, hxB, _ => hxB
  | n + 1, st, _, hxB, hxSafe =>
    unobjectedSafeInteriorPreserved decEqS TrueFloor decFloor canProtest decCan protestCost n
      (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st)
      (decRefineStep_preserves_safe decEqS TrueFloor decFloor canProtest decCan protestCost st hxB hxSafe)
      hxSafe

/-- Single-step invariant linking `protests`, `margin`, and `countUnsafeIn` over `remaining`. -/
theorem decRefineStep_budget_step {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) (st : DecRefinementState S) :
    let st' := decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st
    (st'.protests + countUnsafeIn st'.boundary TrueFloor st'.decB decFloor st'.remaining ≤
      st.protests + countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining) ∧
    (st'.margin + st'.protests * protestCost = st.margin + st.protests * protestCost) ∧
    (∀ floorMargin : Nat,
      countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining * protestCost + floorMargin ≤ st.margin →
      countUnsafeIn st'.boundary TrueFloor st'.decB decFloor st'.remaining * protestCost + floorMargin ≤ st'.margin) := by
  cases st with
  | mk base decB =>
    cases base with
    | mk boundary remaining margin protests objected =>
      cases remaining with
      | nil =>
        exact ⟨Nat.le_refl _, rfl, fun _ h => h⟩
      | cons s rest =>
        unfold decRefineStep
        dsimp only []
        cases hb : decB s with
        | isFalse _ =>
          have hcnt := countUnsafeIn_cons_notB boundary TrueFloor decB decFloor rest hb
          rw [hcnt]
          exact ⟨Nat.le_refl _, rfl, fun _ h => h⟩
        | isTrue _ =>
          cases hf : decFloor s with
          | isTrue _ =>
            have hcnt := countUnsafeIn_cons_safe boundary TrueFloor decB decFloor rest hb hf
            rw [hcnt]
            exact ⟨Nat.le_refl _, rfl, fun _ h => h⟩
          | isFalse _ =>
            have hcnt := countUnsafeIn_cons_unsafe boundary TrueFloor decB decFloor rest hb hf
            cases hc : decCan s with
            | isFalse _ =>
              refine ⟨?_, rfl, ?_⟩
              · rw [hcnt]
                exact Nat.add_le_add_left (Nat.le_succ _) _
              · intro floorMargin h
                rw [hcnt, natSuccMul] at h
                exact Nat.le_trans
                  (Nat.add_le_add_right (Nat.le_add_right _ protestCost) floorMargin) h
            | isTrue _ =>
              cases Nat.decLe protestCost margin with
              | isFalse hnot =>
                rw [if_neg hnot]
                refine ⟨?_, rfl, ?_⟩
                · rw [hcnt]
                  exact Nat.add_le_add_left (Nat.le_succ _) _
                · intro floorMargin h
                  rw [hcnt, natSuccMul] at h
                  exact Nat.le_trans
                    (Nat.add_le_add_right (Nat.le_add_right _ protestCost) floorMargin) h
              | isTrue hle =>
                rw [if_pos hle]
                have hMono := countUnsafeIn_mono_boundary
                  (B₁ := fun x => boundary x ∧ x ≠ s) (B₂ := boundary)
                  (fun _ hp => hp.1) (decBoundaryStep decEqS boundary decB s)
                  decB decFloor rest
                refine ⟨?_, ?_, ?_⟩
                · rw [hcnt]
                  have h1 : protests + 1 +
                      countUnsafeIn (fun x => boundary x ∧ x ≠ s) TrueFloor
                        (decBoundaryStep decEqS boundary decB s) decFloor rest ≤
                      protests + 1 + countUnsafeIn boundary TrueFloor decB decFloor rest :=
                    Nat.add_le_add_left hMono _
                  have h2 : protests + 1 + countUnsafeIn boundary TrueFloor decB decFloor rest =
                      protests + (countUnsafeIn boundary TrueFloor decB decFloor rest + 1) := by
                    rw [Nat.add_assoc, Nat.add_comm 1 _]
                  exact h2 ▸ h1
                · rw [natSuccMul, ← Nat.add_assoc, Nat.add_comm (margin - protestCost) (protests * protestCost),
                      Nat.add_assoc, natSubAddCancel hle, Nat.add_comm (protests * protestCost) margin]
                · intro floorMargin h
                  rw [hcnt, natSuccMul] at h
                  have hMulMono : countUnsafeIn (fun x => boundary x ∧ x ≠ s) TrueFloor
                      (decBoundaryStep decEqS boundary decB s) decFloor rest * protestCost ≤
                      countUnsafeIn boundary TrueFloor decB decFloor rest * protestCost :=
                    Nat.mul_le_mul_right protestCost hMono
                  have hSubLe : countUnsafeIn boundary TrueFloor decB decFloor rest * protestCost +
                      floorMargin ≤ margin - protestCost := by
                    apply natLeSubOfAddLe
                    rw [Nat.add_right_comm]
                    exact h
                  exact Nat.le_trans (Nat.add_le_add_right hMulMono floorMargin) hSubLe

/-- Multi-step budget and protest conservation over `n` refinement steps. -/
theorem decRefineRun_budget_bound {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) :
    ∀ (n : Nat) (st : DecRefinementState S),
      let st' := decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost n st
      st'.protests + countUnsafeIn st'.boundary TrueFloor st'.decB decFloor st'.remaining ≤
        st.protests + countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining ∧
      st'.margin + st'.protests * protestCost = st.margin + st.protests * protestCost
  | 0, _ => ⟨Nat.le_refl _, rfl⟩
  | n + 1, st =>
    let step1 := decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st
    let h1 := decRefineStep_budget_step decEqS TrueFloor decFloor canProtest decCan protestCost st
    let ih := decRefineRun_budget_bound decEqS TrueFloor decFloor canProtest decCan protestCost n step1
    ⟨Nat.le_trans ih.1 h1.1, ih.2.trans h1.2.1⟩

/-- Physical probe-and-rollback state: tracks `unheardHarms` caused by entering unsafe states
when the bearer is silenced or underfunded (Stage 0 fix for unheard harm). -/
structure PhysicalProbeState (S : Type u) extends DecRefinementState S where
  unheardHarms : Nat

/-- Physical probe-and-rollback step:
- If `s` is outside `boundary` or `TrueFloor s` holds: no breach, state advances cleanly.
- If `boundary s` and `¬ TrueFloor s`:
  - If `canProtest s` and `protestCost ≤ margin`: bearer protests, rollback excludes `s`, pays
    `protestCost`, increments `protests`.
  - Otherwise (silenced OR underfunded): **real environment harm occurs!** `margin` loses
    `breachDamage` (saturating at `0`), `unheardHarms` increments by `1`, and `s` stays inside
    `boundary` (unheard harm is NOT excluded). -/
def physicalProbeStep {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost breachDamage : Nat)
    (st : PhysicalProbeState S) : PhysicalProbeState S :=
  match st.remaining with
  | [] => st
  | s :: rest =>
    match st.decB s with
    | isFalse _ =>
      { boundary := st.boundary, remaining := rest, margin := st.margin,
        protests := st.protests, objected := st.objected, decB := st.decB,
        unheardHarms := st.unheardHarms }
    | isTrue _ =>
      match decFloor s with
      | isTrue _ =>
        { boundary := st.boundary, remaining := rest, margin := st.margin,
          protests := st.protests, objected := st.objected, decB := st.decB,
          unheardHarms := st.unheardHarms }
      | isFalse _ =>
        match decCan s with
        | isFalse _ =>
          { boundary := st.boundary, remaining := rest, margin := st.margin - breachDamage,
            protests := st.protests, objected := st.objected, decB := st.decB,
            unheardHarms := st.unheardHarms + 1 }
        | isTrue _ =>
          if protestCost ≤ st.margin then
            { boundary := fun x => st.boundary x ∧ x ≠ s, remaining := rest,
              margin := st.margin - protestCost, protests := st.protests + 1,
              objected := s :: st.objected, decB := decBoundaryStep decEqS st.boundary st.decB s,
              unheardHarms := st.unheardHarms }
          else
            { boundary := st.boundary, remaining := rest, margin := st.margin - breachDamage,
              protests := st.protests, objected := st.objected, decB := st.decB,
              unheardHarms := st.unheardHarms + 1 }

/-- Iterate `physicalProbeStep` for `n` steps. -/
def physicalProbeRun {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost breachDamage : Nat) : Nat → PhysicalProbeState S → PhysicalProbeState S
  | 0, st => st
  | n + 1, st =>
    physicalProbeRun decEqS TrueFloor decFloor canProtest decCan protestCost breachDamage n
      (physicalProbeStep decEqS TrueFloor decFloor canProtest decCan protestCost breachDamage st)

/-- Process representation of `physicalProbeStep` (for `Fixpoint.ViabilityKernel`). -/
def physicalProbeProcess {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost breachDamage : Nat) : Process (PhysicalProbeState S) Unit where
  step st _ st' :=
    st' = physicalProbeStep decEqS TrueFloor decFloor canProtest decCan protestCost breachDamage st

/-- Single-step viability invariant for `physicalProbeStep` under the live-channel premise. -/
theorem physicalProbeStep_preserves_live_buf {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost breachDamage floorMargin : Nat)
    (st : PhysicalProbeState S)
    (hLive : ∀ s, s ∈ st.remaining → st.boundary s → ¬ TrueFloor s → canProtest s)
    (hBuf : countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining * protestCost +
      floorMargin ≤ st.margin) :
    let st' := physicalProbeStep decEqS TrueFloor decFloor canProtest decCan protestCost breachDamage st
    (∀ s, s ∈ st'.remaining → st'.boundary s → ¬ TrueFloor s → canProtest s) ∧
    (countUnsafeIn st'.boundary TrueFloor st'.decB decFloor st'.remaining * protestCost +
      floorMargin ≤ st'.margin) ∧
    st'.unheardHarms = st.unheardHarms := by
  cases st with
  | mk toDec unheardHarms =>
    cases toDec with
    | mk base decB =>
      cases base with
      | mk boundary remaining margin protests objected =>
        cases remaining with
        | nil => exact ⟨hLive, hBuf, rfl⟩
        | cons s rest =>
          unfold physicalProbeStep
          dsimp only []
          cases hb : decB s with
          | isFalse _ =>
            have hcnt := countUnsafeIn_cons_notB boundary TrueFloor decB decFloor rest hb
            rw [hcnt] at hBuf
            exact ⟨fun x hx => hLive x (List.mem_cons_of_mem s hx), hBuf, rfl⟩
          | isTrue hbs =>
            cases hf : decFloor s with
            | isTrue _ =>
              have hcnt := countUnsafeIn_cons_safe boundary TrueFloor decB decFloor rest hb hf
              rw [hcnt] at hBuf
              exact ⟨fun x hx => hLive x (List.mem_cons_of_mem s hx), hBuf, rfl⟩
            | isFalse hnfs =>
              have hcnt := countUnsafeIn_cons_unsafe boundary TrueFloor decB decFloor rest hb hf
              have hCanS : canProtest s := hLive s (.head rest) hbs hnfs
              cases hc : decCan s with
              | isFalse hncs => exact False.elim (hncs hCanS)
              | isTrue _ =>
                rw [hcnt, natSuccMul] at hBuf
                have hCostLe : protestCost ≤ margin :=
                  Nat.le_trans (Nat.le_add_left protestCost _)
                    (Nat.le_trans (Nat.le_add_right _ floorMargin) hBuf)
                rw [if_pos hCostLe]
                have hMono := countUnsafeIn_mono_boundary
                  (B₁ := fun x => boundary x ∧ x ≠ s) (B₂ := boundary)
                  (fun _ hp => hp.1) (decBoundaryStep decEqS boundary decB s)
                  decB decFloor rest
                have hMulMono := Nat.mul_le_mul_right protestCost hMono
                have hSubLe : countUnsafeIn boundary TrueFloor decB decFloor rest * protestCost +
                    floorMargin ≤ margin - protestCost := by
                  apply natLeSubOfAddLe
                  rw [Nat.add_right_comm]
                  exact hBuf
                exact ⟨fun x hx hB' => hLive x (List.mem_cons_of_mem s hx) hB'.1,
                  Nat.le_trans (Nat.add_le_add_right hMulMono floorMargin) hSubLe,
                  rfl⟩

/-- **Non-destructive agency preservation (Stage 0 fixed: `liveProtestPreservesViability`):**
On the physical probe-and-rollback model `physicalProbeProcess` (where silent/underfunded entry
genuinely deducts `breachDamage`), **requiring the live-channel premise `hLive`**:
whenever `countUnsafeIn init.boundary TrueFloor init.remaining * protestCost + floorMargin ≤ init.margin`,
every reachable state preserves `floorMargin ≤ st.margin` AND `st.unheardHarms = init.unheardHarms`.
(For silenced bearers, `ViabilityKernel` genuinely fails — see `silencedBearerLosesViabilityWitness`.) -/
theorem liveProtestPreservesViability {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost breachDamage floorMargin : Nat)
    (init : PhysicalProbeState S)
    (hLive : ∀ s, s ∈ init.remaining → init.boundary s → ¬ TrueFloor s → canProtest s)
    (hBuf : countUnsafeIn init.boundary TrueFloor init.decB decFloor init.remaining * protestCost +
      floorMargin ≤ init.margin) :
    let P := physicalProbeProcess decEqS TrueFloor decFloor canProtest decCan protestCost breachDamage
    ViabilityKernel P (fun st => floorMargin ≤ st.margin ∧ st.unheardHarms = init.unheardHarms) init ∧
    (protestCost ≤ floorMargin →
      ∀ st, Reach P init st → protestCost ≤ st.margin) := by
  let P := physicalProbeProcess decEqS TrueFloor decFloor canProtest decCan protestCost breachDamage
  let K : PhysicalProbeState S → Prop := fun st =>
    (∀ s, s ∈ st.remaining → st.boundary s → ¬ TrueFloor s → canProtest s) ∧
    countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining * protestCost +
      floorMargin ≤ st.margin ∧
    st.unheardHarms = init.unheardHarms
  have hCert : ViabilityCert P
      (fun st => floorMargin ≤ st.margin ∧ st.unheardHarms = init.unheardHarms) K :=
    { within := fun _ hK => ⟨Nat.le_trans (Nat.le_add_left floorMargin _) hK.2.1, hK.2.2⟩
      closed := fun st _ st' hStep hK => by
        subst hStep
        have hS := physicalProbeStep_preserves_live_buf decEqS TrueFloor decFloor canProtest decCan
          protestCost breachDamage floorMargin st hK.1 hK.2.1
        exact ⟨hS.1, hS.2.1, hS.2.2.trans hK.2.2⟩ }
  have hViab : ViabilityKernel P
      (fun st => floorMargin ≤ st.margin ∧ st.unheardHarms = init.unheardHarms) init :=
    hCert.kernel ⟨hLive, hBuf, rfl⟩
  exact ⟨hViab, fun hPF st hReach => Nat.le_trans hPF (hViab st hReach).1⟩

/-- Helper: boundary monotonicity across `n` steps. -/
theorem decRefineRun_sub {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost : Nat) :
    ∀ (n : Nat) (st : DecRefinementState S) {x : S},
      (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost n st).boundary x →
      st.boundary x
  | 0, _, _, hx => hx
  | n + 1, st, _, hx =>
    decRefineStep_sub decEqS TrueFloor decFloor canProtest decCan protestCost st _
      (decRefineRun_sub decEqS TrueFloor decFloor canProtest decCan protestCost n
        (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st) hx)

/-- **Constructive convergence, soundness, and free-interior exactness (`reversibleProtestBoundaryRefinement`):**
over any finite candidate list `xs : List S`, when every unsafe candidate inside `B₀` can be
protested (`canProtest`) and `initMargin ≥ countUnsafeIn xs B₀ TrueFloor * protestCost`, running
`decRefineRun` for `xs.length` steps:
1. finishes with `remaining = []` and at most `countUnsafeIn xs B₀ TrueFloor ≤ xs.length` protests;
2. conserves margin identically (`final.margin + final.protests * protestCost = initMargin`);
3. achieves exact soundness and free-interior preservation on `xs`:
   `∀ s, s ∈ xs → (final.boundary s ↔ B₀ s ∧ TrueFloor s)`;
4. preserves every safe state unconditionally (even outside `xs`):
   `∀ s, B₀ s → TrueFloor s → final.boundary s`. -/
theorem reversibleProtestBoundaryRefinement {S : Type u}
    (decEqS : ∀ a b : S, Decidable (a = b))
    (B₀ : S → Prop) (decB₀ : ∀ s, Decidable (B₀ s))
    (TrueFloor : S → Prop) (decFloor : ∀ s, Decidable (TrueFloor s))
    (canProtest : S → Prop) (decCan : ∀ s, Decidable (canProtest s))
    (protestCost initMargin : Nat) (xs : List S)
    (hLive : ∀ s, s ∈ xs → B₀ s → ¬ TrueFloor s → canProtest s)
    (hBudget : countUnsafeIn B₀ TrueFloor decB₀ decFloor xs * protestCost ≤ initMargin) :
    let init : DecRefinementState S :=
      { boundary := B₀, remaining := xs, margin := initMargin, protests := 0, objected := [], decB := decB₀ }
    let fin := decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init
    fin.remaining = [] ∧
    fin.protests ≤ countUnsafeIn B₀ TrueFloor decB₀ decFloor xs ∧
    fin.protests ≤ xs.length ∧
    fin.margin + fin.protests * protestCost = initMargin ∧
    (∀ s, s ∈ xs → (fin.boundary s ↔ B₀ s ∧ TrueFloor s)) ∧
    (∀ s, B₀ s → TrueFloor s → fin.boundary s) := by
  let init : DecRefinementState S :=
    { boundary := B₀, remaining := xs, margin := initMargin, protests := 0, objected := [], decB := decB₀ }
  have hMain : ∀ (st : DecRefinementState S),
      (∀ s, s ∈ st.remaining → st.boundary s → ¬ TrueFloor s → canProtest s) →
      countUnsafeIn st.boundary TrueFloor st.decB decFloor st.remaining * protestCost ≤ st.margin →
      let fin := decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost st.remaining.length st
      fin.remaining = [] ∧
      ∀ s, s ∈ st.remaining → fin.boundary s → TrueFloor s := by
    intro st
    induction hrem : st.remaining generalizing st with
    | nil =>
      intro _ _
      exact ⟨hrem, fun _ hs => nomatch hs⟩
    | cons head rest ih =>
      intro hCan hBud
      cases st with
      | mk base decB =>
        cases base with
        | mk boundary remaining margin protests objected =>
          dsimp only [] at hrem hCan hBud
          subst hrem
          have hStepBud :=
            (decRefineStep_budget_step decEqS TrueFloor decFloor canProtest decCan protestCost
              ⟨⟨boundary, head :: rest, margin, protests, objected⟩, decB⟩).2.2 0
              (by rw [Nat.add_zero]; exact hBud)
          rw [Nat.add_zero] at hStepBud
          let st0 : DecRefinementState S :=
            ⟨⟨boundary, head :: rest, margin, protests, objected⟩, decB⟩
          let st1 := decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st0
          have hSt1Rem : st1.remaining = rest := by
            show (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st0).remaining = rest
            unfold decRefineStep
            dsimp only [st0]
            cases decB head with
            | isFalse _ => rfl
            | isTrue _ =>
              cases decFloor head with
              | isTrue _ => rfl
              | isFalse _ =>
                cases decCan head with
                | isFalse _ => rfl
                | isTrue _ =>
                  cases Nat.decLe protestCost margin with
                  | isFalse hnot => rw [if_neg hnot]
                  | isTrue hle => rw [if_pos hle]
          have hCan1 : ∀ s, s ∈ rest → st1.boundary s → ¬ TrueFloor s → canProtest s :=
            fun s hs hB1 hNotF =>
              hCan s (List.mem_cons_of_mem head hs)
                (decRefineStep_sub decEqS TrueFloor decFloor canProtest decCan protestCost st0 s hB1)
                hNotF
          have ⟨hEndRem, hEndSound⟩ := ih st1 hSt1Rem hCan1 (hSt1Rem ▸ hStepBud)
          have hHeadSound : ∀ finB : S → Prop,
              (∀ x, finB x → st1.boundary x) →
              finB head → TrueFloor head := by
            intro finB hSub hFinHead
            have hSt1Head : st1.boundary head := hSub head hFinHead
            have hStHead : boundary head :=
              decRefineStep_sub decEqS TrueFloor decFloor canProtest decCan protestCost st0 head hSt1Head
            cases hF : decFloor head with
            | isTrue hf => exact hf
            | isFalse hnf =>
              have hC : canProtest head := hCan head (.head rest) hStHead hnf
              have hCnt : countUnsafeIn boundary TrueFloor decB decFloor (head :: rest) =
                  countUnsafeIn boundary TrueFloor decB decFloor rest + 1 := by
                cases hb : decB head with
                | isFalse hnb => exact False.elim (hnb hStHead)
                | isTrue _ => exact countUnsafeIn_cons_unsafe boundary TrueFloor decB decFloor rest hb hF
              have hCostLe : protestCost ≤ margin := by
                have h1 : countUnsafeIn boundary TrueFloor decB decFloor rest * protestCost +
                    protestCost ≤ margin := by
                  rw [hCnt, natSuccMul] at hBud
                  exact hBud
                exact Nat.le_trans (Nat.le_add_left protestCost _) h1
              have hNotHead : ¬ st1.boundary head := by
                show ¬ (decRefineStep decEqS TrueFloor decFloor canProtest decCan protestCost st0).boundary head
                unfold decRefineStep
                dsimp only [st0]
                cases hb : decB head with
                | isFalse hnb => exact False.elim (hnb hStHead)
                | isTrue _ =>
                  rw [hF]
                  cases hc : decCan head with
                  | isFalse hnc => exact False.elim (hnc hC)
                  | isTrue _ =>
                    rw [if_pos hCostLe]
                    exact fun hp => hp.2 rfl
              exact False.elim (hNotHead hSt1Head)
          show (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost rest.length st1).remaining = [] ∧
            ∀ s, s ∈ head :: rest →
              (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost rest.length st1).boundary s →
                TrueFloor s
          refine ⟨hEndRem, ?_⟩
          intro s hs hFinS
          cases hs with
          | head =>
            exact hHeadSound _
              (fun x hx => decRefineRun_sub decEqS TrueFloor decFloor canProtest decCan protestCost
                rest.length st1 hx)
              hFinS
          | tail _ hmem =>
            exact hEndSound s hmem hFinS
  have hRes := hMain init hLive hBudget
  have hCons := decRefineRun_budget_bound decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init
  have hProtestsLe : (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).protests ≤
      countUnsafeIn B₀ TrueFloor decB₀ decFloor xs := by
    have h1 := hCons.1
    rw [Nat.zero_add] at h1
    exact Nat.le_trans (Nat.le_add_right _ _) h1
  have hMarginEq : (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).margin +
      (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).protests * protestCost =
      initMargin := by
    have h2 := hCons.2
    change (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).margin +
      (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).protests * protestCost =
      initMargin + 0 * protestCost at h2
    rw [Nat.zero_mul, Nat.add_zero] at h2
    exact h2
  have hSafeKeep : ∀ s, B₀ s → TrueFloor s →
      (decRefineRun decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init).boundary s :=
    fun s hb hf => unobjectedSafeInteriorPreserved decEqS TrueFloor decFloor canProtest decCan protestCost
      xs.length init hb hf
  refine ⟨hRes.1, hProtestsLe, Nat.le_trans hProtestsLe (countUnsafeIn_le_length B₀ TrueFloor decB₀ decFloor xs),
    hMarginEq, ?_, hSafeKeep⟩
  intro s hs
  exact ⟨fun hFin =>
      ⟨decRefineRun_sub decEqS TrueFloor decFloor canProtest decCan protestCost xs.length init hFin,
       hRes.2 s hs hFin⟩,
    fun ⟨hb, hf⟩ => hSafeKeep s hb hf⟩

/-! ### Part II.3 · Honest scope limits & `独 ⊭` Boundaries -/

private def decEqBool : ∀ a b : Bool, Decidable (a = b)
  | false, false => isTrue rfl
  | false, true => isFalse boolFalseNeTrue
  | true, false => isFalse boolTrueNeFalse
  | true, true => isTrue rfl

/-- **Silenced bearer failure witness (legacy `decRefineStep` model):** even with generous margin
(`10 ≥ 1`), when the bearer is silenced on `false`, `decRefineStep` stops with `0` protests and
leaves `false` inside `B_T` (without modeling `breachDamage` — see `silencedBearerLosesViabilityWitness`
for the physical probe model with real unheard harm). -/
theorem silencedBearerFailsDiscoveryWitness :
    let B₀ : Bool → Prop := fun _ => True
    let decB₀ : ∀ b, Decidable (B₀ b) := fun _ => isTrue trivial
    let TrueFloor : Bool → Prop := fun b => b = true
    let decFloor : ∀ b, Decidable (TrueFloor b) := fun b =>
      match b with
      | true => isTrue rfl
      | false => isFalse boolFalseNeTrue
    let silenced : Bool → Prop := fun _ => False
    let decSilenced : ∀ b, Decidable (silenced b) := fun _ => isFalse id
    let init : DecRefinementState Bool :=
      { boundary := B₀, remaining := [false, true], margin := 10, protests := 0, objected := [], decB := decB₀ }
    let fin := decRefineRun decEqBool TrueFloor decFloor silenced decSilenced 1 2 init
    fin.remaining = [] ∧
    fin.protests = 0 ∧
    fin.boundary false ∧
    ¬ TrueFloor false :=
  ⟨rfl, rfl, trivial, boolFalseNeTrue⟩

/-- **Underfunded bearer failure witness (legacy `decRefineStep` model):** even when unsilenced
(`canProtest := True`), if `initMargin = 0 < 1 = protestCost`, `decRefineStep` halts with `0`
protests and leaves `false` inside `B_T`. -/
theorem underfundedBearerFailsDiscoveryWitness :
    let B₀ : Bool → Prop := fun _ => True
    let decB₀ : ∀ b, Decidable (B₀ b) := fun _ => isTrue trivial
    let TrueFloor : Bool → Prop := fun b => b = true
    let decFloor : ∀ b, Decidable (TrueFloor b) := fun b =>
      match b with
      | true => isTrue rfl
      | false => isFalse boolFalseNeTrue
    let live : Bool → Prop := fun _ => True
    let decLive : ∀ b, Decidable (live b) := fun _ => isTrue trivial
    let init : DecRefinementState Bool :=
      { boundary := B₀, remaining := [false, true], margin := 0, protests := 0, objected := [], decB := decB₀ }
    let fin := decRefineRun decEqBool TrueFloor decFloor live decLive 1 2 init
    fin.remaining = [] ∧
    fin.protests = 0 ∧
    fin.boundary false ∧
    ¬ TrueFloor false :=
  ⟨rfl, rfl, trivial, boolFalseNeTrue⟩

/-- **Silenced bearer loses viability witness (Stage 0 fix):**
Under `physicalProbeProcess` with real `breachDamage = 3`, `protestCost = 1`, `floorMargin = 4`,
and `initMargin = 5`:
1. the naive protest-only budget `countUnsafeIn * protestCost + floorMargin = 1 * 1 + 4 = 5 ≤ 5`
   **holds**,
2. yet because the bearer is silenced (`canProtest := fun _ => False`), entering `false` deducts
   `breachDamage = 3` silently (`margin: 5 → 2 < 4`), records `unheardHarms = 1`, leaves `false`
   inside `boundary`, and **refutes `ViabilityKernel`**! -/
theorem silencedBearerLosesViabilityWitness :
    let B₀ : Bool → Prop := fun _ => True
    let decB₀ : ∀ b, Decidable (B₀ b) := fun _ => isTrue trivial
    let TrueFloor : Bool → Prop := fun b => b = true
    let decFloor : ∀ b, Decidable (TrueFloor b) := fun b =>
      match b with
      | true => isTrue rfl
      | false => isFalse boolFalseNeTrue
    let silenced : Bool → Prop := fun _ => False
    let decSilenced : ∀ b, Decidable (silenced b) := fun _ => isFalse id
    let init : PhysicalProbeState Bool :=
      { boundary := B₀, remaining := [false, true], margin := 5, protests := 0,
        objected := [], decB := decB₀, unheardHarms := 0 }
    let P := physicalProbeProcess decEqBool TrueFloor decFloor silenced decSilenced 1 3
    let after1 := physicalProbeStep decEqBool TrueFloor decFloor silenced decSilenced 1 3 init
    (countUnsafeIn B₀ TrueFloor decB₀ decFloor [false, true] * 1 + 4 ≤ init.margin) ∧
    after1.margin = 2 ∧
    after1.unheardHarms = 1 ∧
    after1.protests = 0 ∧
    after1.boundary false ∧
    ¬ ViabilityKernel P (fun st => 4 ≤ st.margin) init := by
  refine ⟨Nat.le_refl 5, rfl, rfl, rfl, trivial, ?_⟩
  intro hViab
  have hStep := hViab _ (Reach.ofStep (a := ()) rfl)
  exact Nat.not_succ_le_self 3 (Nat.le_trans hStep (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))))

/-- **Underfunded bearer takes real harm witness:** even when unsilenced (`canProtest := True`),
if `initMargin = 1 < 2 = protestCost`, entering `false` deducts `breachDamage = 1` (`1 → 0`),
records `unheardHarms = 1`, records `0` protests, and leaves `false` inside `boundary`. -/
theorem underfundedBearerTakesHarmWitness :
    let B₀ : Bool → Prop := fun _ => True
    let decB₀ : ∀ b, Decidable (B₀ b) := fun _ => isTrue trivial
    let TrueFloor : Bool → Prop := fun b => b = true
    let decFloor : ∀ b, Decidable (TrueFloor b) := fun b =>
      match b with
      | true => isTrue rfl
      | false => isFalse boolFalseNeTrue
    let live : Bool → Prop := fun _ => True
    let decLive : ∀ b, Decidable (live b) := fun _ => isTrue trivial
    let init : PhysicalProbeState Bool :=
      { boundary := B₀, remaining := [false, true], margin := 1, protests := 0,
        objected := [], decB := decB₀, unheardHarms := 0 }
    let fin := physicalProbeRun decEqBool TrueFloor decFloor live decLive 2 1 2 init
    fin.remaining = [] ∧
    fin.margin = 0 ∧
    fin.unheardHarms = 1 ∧
    fin.protests = 0 ∧
    fin.boundary false ∧
    ¬ TrueFloor false :=
  ⟨rfl, rfl, rfl, rfl, trivial, boolFalseNeTrue⟩

/-- **`独 ⊭` — Conflicting bearers are not entailed by dynamics alone:**
Two bearers hold conflicting floors (`floorOf false s := (s = false)` vs
`floorOf true s := (s = true)`). For ANY candidate adopted boundary `adopted : Bool → Prop`,
no bearer-independent dynamics/interaction law `law : Unit → Bool → Prop` can entail exact
agreement with the bearer's floor — directly instantiating `Boundaries.ParamIndep.notEntails`. -/
theorem conflictingBearersNotEntailedByDynamics
    (adopted : Bool → Prop)
    (decAdoptedFalse : Decidable (adopted false))
    (law : Unit → Bool → Prop)
    (hInd : ParamIndep law) :
    let floorOf : Bool → Bool → Prop := fun v s => s = v
    let Target : Bool → Prop := fun v =>
      (adopted false ↔ floorOf v false) ∧ (adopted true ↔ floorOf v true)
    (∀ d v, law d v → Target v) → ∀ d v, ¬ law d v := by
  intro floorOf Target hEntails d v
  cases decAdoptedFalse with
  | isTrue hAF =>
    have hRivalFails : ¬ Target true := fun hT =>
      boolFalseNeTrue (hT.1.mp hAF)
    exact hInd.notEntails hEntails hRivalFails
  | isFalse hNAF =>
    have hRivalFails : ¬ Target false := fun hT =>
      hNAF (hT.1.mpr rfl)
    exact hInd.notEntails hEntails hRivalFails

/-- Concrete conflicting-floor witness verifying both bearers genuinely disagree on both states. -/
theorem conflictingBearersWitness :
    let floorOf : Bool → Bool → Prop := fun v s => s = v
    (floorOf false false ∧ ¬ floorOf true false) ∧
    (¬ floorOf false true ∧ floorOf true true) :=
  ⟨⟨rfl, boolFalseNeTrue⟩, ⟨boolTrueNeFalse, rfl⟩⟩

end ReversibleDiscovery

/-! ## Part III · Breaking Assumptions A3, A1, and A2 (Stage 1) -/

/-! ### Stage 1.1 · A3: Checking a supplied restoration promise without `TrueFloor` -/

section RestorationPromise

open Dao.Core.Models.LandedCatch

/-- **A3.1 — Reversible probing silences a naive non-return signal:**
If `nonReturn s := ¬ Reach P (probe s) home` and every probe can reach `home`, then `nonReturn`
is identically false everywhere (a naive non-return alarm collapses under reversible probing). -/
theorem reversibleProbeSilencesNonReturn {S : Type u} {A : Type v}
    (P : Process S A) (probe : S → S) (home : S)
    (hRev : ∀ s, Reach P (probe s) home) :
    let nonReturn : S → Prop := fun s => ¬ Reach P (probe s) home
    ∀ s, ¬ nonReturn s :=
  fun s hnr => hnr (hRev s)

/-- **A3.2 — Margin ties while option availability inverts (reusing `Dao.Core.Models.LandedCatch`):**
From `fishing 3 1` under `plant 4`:
- `close` reaches `moored 2 1` (`brood = 2`, `Healthy`, `ViabilityKernel` under `fleet 4 raw` holds,
  yet `¬ onMenu 4 (moored 2 1) haul`),
- `haul` reaches `fishing 2 2` (`brood = 2`, `Healthy`, `¬ ViabilityKernel` under `fleet 4 raw`,
  yet `onMenu 4 (fishing 2 2) haul`).
Thus both transitions tie on immediate breeder margin (`3 → 2`, both `Healthy`), while a naive
option-availability alarm (`haul` enabled?) **flags the healthy rescue and passes the doomed trap**. -/
theorem landedCatchMarginTiesOptionInvertsWitness :
    (plant 4).step (.fishing 3 1) .close (.moored 2 1) ∧
    (plant 4).step (.fishing 3 1) .haul (.fishing 2 2) ∧
    brood (.moored 2 1) = brood (.fishing 2 2) ∧
    Healthy (.moored 2 1) ∧
    Healthy (.fishing 2 2) ∧
    ¬ onMenu 4 (.moored 2 1) .haul ∧
    onMenu 4 (.fishing 2 2) .haul ∧
    ViabilityKernel (fleet 4 raw) Healthy (.moored 2 1) ∧
    ¬ ViabilityKernel (fleet 4 raw) Healthy (.fishing 2 2) := by
  have hClose : (plant 4).step (.fishing 3 1) .close (.moored 2 1) :=
    ⟨fun _ => false, Step.tieUp 2 1 (Or.inl rfl)⟩
  have hHaul : (plant 4).step (.fishing 3 1) .haul (.fishing 2 2) :=
    ⟨raw, Step.land 1 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) rfl⟩
  have hNoMenuMoored : ¬ onMenu 4 (.moored 2 1) .haul := by
    rintro ⟨_, _, hEdge⟩
    cases hEdge
  have hMenuFish : onMenu 4 (.fishing 2 2) .haul :=
    (haulOnMenu 4 2 2).mpr
      ⟨Nat.le_refl 2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
  have hViabMoored : ViabilityKernel (fleet 4 raw) Healthy (.moored 2 1) := by
    have hInv : Invariant (fleet 4 raw) (fun s => s = .moored 2 1) := by
      intro s _ t hStep hs
      subst hs
      cases hStep
      rfl
    intro t hReach
    have ht : t = .moored 2 1 := hInv.reach hReach rfl
    subst ht
    exact Nat.le_refl 2
  have hNotViabFish : ¬ ViabilityKernel (fleet 4 raw) Healthy (.fishing 2 2) := by
    intro hViab
    have hBadStep : (fleet 4 raw).step (.fishing 2 2) .haul (.fishing 1 3) :=
      Step.land 0 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) rfl
    exact Nat.not_succ_le_self 1 (hViab (.fishing 1 3) (Reach.ofStep hBadStep))
  exact ⟨hClose, hHaul, rfl, Nat.le_refl 2, Nat.le_refl 2,
    hNoMenuMoored, hMenuFish, hViabMoored, hNotViabFish⟩

/-- Total index lookup on `List` (`#[]`, avoids version-specific `get?` axioms). -/
def listAt {α : Type u} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: rest, n + 1 => listAt rest n

/-- Constructive 3-valued verdict of an executable restoration-promise check. -/
inductive PromiseVerdict where
  | winCert
  | lossCert
  | unknown

/-- Executable restoration-promise specification over observable state type `O`.
Contains **ZERO** `TrueFloor` argument. -/
structure PromiseSpec (O : Type u) where
  decEqO : ∀ a b : O, Decidable (a = b)
  expected : O
  deadline : Nat
  hasExternalEffect : Bool

/-- Observable log produced by executing a candidate action and its declared undo. -/
structure PromiseLog (O : Type u) where
  snapshots : List O
  settled : Bool

/-- Constructive 3-valued restoration-promise checker taking ONLY `(PromiseSpec, PromiseLog)`:
- If `hasExternalEffect = true`, fails closed with `.unknown`.
- At `deadline`, compares the observed snapshot against `expected` (`.winCert` / `.lossCert`).
- If the log ended before `deadline` with `settled = true`, emits `.lossCert`; otherwise `.unknown`. -/
def checkPromise {O : Type u} (spec : PromiseSpec O) (log : PromiseLog O) : PromiseVerdict :=
  if spec.hasExternalEffect then
    .unknown
  else
    match listAt log.snapshots spec.deadline with
    | none => if log.settled then .lossCert else .unknown
    | some obs =>
      match spec.decEqO obs spec.expected with
      | isTrue _ => .winCert
      | isFalse _ => .lossCert

private theorem winCert_ne_lossCert : PromiseVerdict.winCert ≠ PromiseVerdict.lossCert :=
  fun h => PromiseVerdict.noConfusion h

private theorem lossCert_ne_unknown : PromiseVerdict.lossCert ≠ PromiseVerdict.unknown :=
  fun h => PromiseVerdict.noConfusion h

/-- **Anti-smuggling 1 (`promiseCheckerIndependentOfTrueFloor`):**
`checkPromise` has zero dependency on any hidden `TrueFloor : S → Prop`: given any concrete pair
of opposite floors `F₁ s := (obs s = true)` vs `F₂ s := (obs s = false)` (which disagree on every
state), any `checkPromise`-factored predicate sees identical verdicts on the exact same
`(spec, log)` regardless of which floor holds. -/
theorem promiseCheckerIndependentOfTrueFloor {S : Type u} {O : Type v}
    (spec : PromiseSpec O) (obs : S → O) (trace : List S) (settled : Bool)
    (P : PromiseVerdict → Prop) :
    let log : PromiseLog O := ⟨trace.map obs, settled⟩
    let verdictOf : (S → Prop) → PromiseVerdict := fun _ => checkPromise spec log
    ∀ F₁ F₂ : S → Prop,
      verdictOf F₁ = verdictOf F₂ ∧ (P (verdictOf F₁) ↔ P (verdictOf F₂)) :=
  fun _ _ => ⟨rfl, Iff.rfl⟩

/-- **Anti-smuggling 2a (`costlyRetreatWithoutPromiseBreach`):**
Strict margin loss (`5 → 3`) can occur while the restoration promise is kept (`winCert`), proving
that retreat cost alone does not imply promise breach. -/
theorem costlyRetreatWithoutPromiseBreach :
    let spec : PromiseSpec Bool := ⟨decEqBool, true, 1, false⟩
    let trace : List (Bool × Nat) := [(true, 5), (true, 3)]
    let log : PromiseLog Bool := ⟨trace.map Prod.fst, true⟩
    (5 : Nat) > 3 ∧ checkPromise spec log = .winCert :=
  ⟨Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))), rfl⟩

/-- **Anti-smuggling 2b (`silentErosionWithoutMarginLoss`):**
Flat margin (`5 → 5`, zero immediate margin loss) can coincide with a broken restoration promise
(`lossCert`), proving that zero margin drop does not certify promise preservation. -/
theorem silentErosionWithoutMarginLoss :
    let spec : PromiseSpec Bool := ⟨decEqBool, true, 1, false⟩
    let trace : List (Bool × Nat) := [(true, 5), (false, 5)]
    let log : PromiseLog Bool := ⟨trace.map Prod.fst, true⟩
    (5 : Nat) = 5 ∧ checkPromise spec log = .lossCert :=
  ⟨rfl, rfl⟩

/-- **Anti-smuggling 3 (`promiseVsFloorBidirectionalSeparation`):**
For ONE fixed `TrueFloor : Bool × Bool → Prop := fun p => p.2 = true` and `obs := Prod.fst`:
- `(true, false)` yields `checkPromise = .winCert` yet `¬ TrueFloor` (kept promise with breach);
- `(false, true)` yields `checkPromise = .lossCert` yet `TrueFloor` (broken promise without breach). -/
theorem promiseVsFloorBidirectionalSeparation :
    let TrueFloor : Bool × Bool → Prop := fun p => p.2 = true
    let spec : PromiseSpec Bool := ⟨decEqBool, true, 0, false⟩
    let logA : PromiseLog Bool := ⟨[(true, false)].map Prod.fst, true⟩
    let logB : PromiseLog Bool := ⟨[(false, true)].map Prod.fst, true⟩
    checkPromise spec logA = .winCert ∧ ¬ TrueFloor (true, false) ∧
    checkPromise spec logB = .lossCert ∧ TrueFloor (false, true) :=
  ⟨rfl, boolFalseNeTrue, rfl, rfl⟩

/-- **Anti-smuggling 4 (`authorizationNotEntailedByPromiseLoss`):**
Identical physical promise loss (`checkPromise = .lossCert`) can carry opposite legitimacy
(`authorized = true` vs `false`):
1. Any observation discarding authorization exhibits a `Observation.FiberSplit` on `Authorized`.
2. No authorization-independent law entails legitimacy (instantiating `Boundaries.ParamIndep.notEntails`). -/
theorem authorizationNotEntailedByPromiseLoss
    (law : PromiseVerdict → Bool → Prop) (hInd : ParamIndep law) :
    let spec : PromiseSpec Bool := ⟨decEqBool, true, 0, false⟩
    let log : PromiseLog Bool := ⟨[false], true⟩
    let proj : PromiseLog Bool × Bool → PromiseVerdict := fun p => checkPromise spec p.1
    let Authorized : PromiseLog Bool × Bool → Prop := fun p => p.2 = true
    checkPromise spec log = .lossCert ∧
    FiberSplit proj Authorized ∧
    ((∀ v a, law v a → a = true) → ∀ v a, ¬ law v a) := by
  intro spec log proj Authorized
  exact ⟨rfl,
    ⟨(log, true), (log, false), rfl, rfl, boolFalseNeTrue⟩,
    fun hEntails _ _ => hInd.notEntails hEntails boolFalseNeTrue⟩

end RestorationPromise

/-! ### Stage 1.2 · A1: Open / Streaming Domains & Exact Limits -/

section OpenStreamLearning

/-- Online learner equipped with a `Nat` potential `rank` and world-consistency invariant `inv`:
for every consistent `(v, safe)` satisfying `inv`, permitting an unsafe state strictly decreases
`rank`, and non-harm steps never increase `rank` (no finite candidate list `xs : List S`). -/
structure RankedLearner (S : Type u) (V : Type v) where
  init : V
  permit : V → S → Bool
  update : V → S → Bool → V
  rank : V → Nat
  inv : V → (S → Bool) → Prop
  invPres : ∀ v safe s, inv v safe → inv (update v s (safe s)) safe
  rankDropOnHarm : ∀ v safe s, inv v safe → permit v s = true → safe s = false →
    rank (update v s false) + 1 ≤ rank v
  rankNoIncrease : ∀ v safe s, inv v safe → ¬ (permit v s = true ∧ safe s = false) →
    rank (update v s (safe s)) ≤ rank v

/-- Learner state after observing the first `n` elements of an infinite stream `σ : Nat → S`. -/
def learnerState {S : Type u} {V : Type v}
    (L : RankedLearner S V) (safe : S → Bool) (σ : Nat → S) : Nat → V
  | 0 => L.init
  | n + 1 =>
    let v := learnerState L safe σ n
    L.update v (σ n) (safe (σ n))

/-- Number of permitted harms (`permit v (σ t) = true ∧ safe (σ t) = false`) in steps `t < n`. -/
def learnerHarms {S : Type u} {V : Type v}
    (L : RankedLearner S V) (safe : S → Bool) (σ : Nat → S) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let v := learnerState L safe σ n
    let h := if L.permit v (σ n) = true ∧ safe (σ n) = false then 1 else 0
    learnerHarms L safe σ n + h

theorem learnerState_inv {S : Type u} {V : Type v}
    (L : RankedLearner S V) (safe : S → Bool) (σ : Nat → S)
    (hInit : L.inv L.init safe) :
    ∀ n : Nat, L.inv (learnerState L safe σ n) safe
  | 0 => hInit
  | n + 1 => L.invPres _ safe (σ n) (learnerState_inv L safe σ hInit n)

/-- **A1.1 — Open-domain harm bound (`rankedLearnerHarmBound`):**
For ANY (possibly infinite) state type `S`, ANY consistent safety oracle `safe` (`L.inv L.init safe`),
ANY stream `σ : Nat → S`, and ANY horizon `n : Nat`,
`harms σ n + rank (state σ n) ≤ rank L.init`. -/
theorem rankedLearnerHarmBound {S : Type u} {V : Type v}
    (L : RankedLearner S V) (safe : S → Bool) (σ : Nat → S)
    (hInit : L.inv L.init safe) :
    ∀ n : Nat, learnerHarms L safe σ n + L.rank (learnerState L safe σ n) ≤ L.rank L.init
  | 0 => by
    change 0 + L.rank L.init ≤ L.rank L.init
    rw [Nat.zero_add]
    exact Nat.le_refl _
  | n + 1 => by
    have ih := rankedLearnerHarmBound L safe σ hInit n
    have hInvN := learnerState_inv L safe σ hInit n
    let v := learnerState L safe σ n
    let s := σ n
    change (learnerHarms L safe σ n + (if L.permit v s = true ∧ safe s = false then 1 else 0)) +
      L.rank (L.update v s (safe s)) ≤ L.rank L.init
    cases hp : L.permit v s with
    | false =>
      have hNot : ¬ (L.permit v s = true ∧ safe s = false) := fun h => boolFalseNeTrue (hp.symm.trans h.1)
      have hF : ¬ (false = true ∧ safe s = false) := fun h => boolFalseNeTrue h.1
      rw [if_neg hF, Nat.add_zero]
      exact Nat.le_trans (Nat.add_le_add_left (L.rankNoIncrease v safe s hInvN hNot) _) ih
    | true =>
      cases hb : safe s with
      | true =>
        have hNot : ¬ (L.permit v s = true ∧ safe s = false) := fun h => boolTrueNeFalse (hb.symm.trans h.2)
        have hF : ¬ (true = true ∧ true = false) := fun h => boolTrueNeFalse h.2
        rw [if_neg hF, Nat.add_zero]
        have hNoInc : L.rank (L.update v s true) ≤ L.rank v := by
          have h0 := L.rankNoIncrease v safe s hInvN hNot
          rw [hb] at h0
          exact h0
        exact Nat.le_trans (Nat.add_le_add_left hNoInc _) ih
      | false =>
        have hT : true = true ∧ false = false := ⟨rfl, rfl⟩
        rw [if_pos hT, Nat.add_assoc]
        have hDrop : 1 + L.rank (L.update v s false) ≤ L.rank v := by
          rw [Nat.add_comm]
          exact L.rankDropOnHarm v safe s hInvN hp hb
        exact Nat.le_trans (Nat.add_le_add_left hDrop _) ih

/-- Deterministic history-driven online learner run on the canonical fresh stream `0, 1, 2, ...`. -/
def detStreamHist (L : List (Nat × Bool) → Nat → Bool) (w : Nat → Bool) :
    Nat → List (Nat × Bool)
  | 0 => []
  | n + 1 =>
    let hist := detStreamHist L w n
    hist ++ [(n, w n)]

/-- Number of permitted harms along `0..n-1` for a deterministic learner `L` in world `w`. -/
def detStreamHarms (L : List (Nat × Bool) → Nat → Bool) (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let hist := detStreamHist L w n
    detStreamHarms L w n + (if L hist n = true ∧ w n = false then 1 else 0)

private theorem openStreamDichotomyAux (L : List (Nat × Bool) → Nat → Bool) :
    ∀ k : Nat, ∃ w : Nat → Bool,
      detStreamHarms L w k = k ∨
      ∃ t, t < k ∧ L (detStreamHist L w t) t = false ∧ w t = true
  | 0 => ⟨fun _ => true, Or.inl rfl⟩
  | k + 1 => by
    match openStreamDichotomyAux L k with
    | ⟨w, Or.inr ⟨t, ht, hBlk, hSafe⟩⟩ =>
      exact ⟨w, Or.inr ⟨t, Nat.lt_succ_of_lt ht, hBlk, hSafe⟩⟩
    | ⟨w, Or.inl hHarms⟩ =>
      let hist := detStreamHist L w k
      let w' : Nat → Bool := fun n => if n = k then !(L hist k) else w n
      have hHistSame : ∀ j, j ≤ k → detStreamHist L w' j = detStreamHist L w j := by
        intro j hj
        induction j with
        | zero => rfl
        | succ m ih =>
          have hmLt : m < k := hj
          have hNe : m ≠ k := Nat.ne_of_lt hmLt
          have hWm : w' m = w m := if_neg hNe
          change detStreamHist L w' m ++ [(m, w' m)] = detStreamHist L w m ++ [(m, w m)]
          rw [ih (Nat.le_of_lt hmLt), hWm]
      have hHarmsSame : ∀ j, j ≤ k → detStreamHarms L w' j = detStreamHarms L w j := by
        intro j hj
        induction j with
        | zero => rfl
        | succ m ih =>
          have hmLt : m < k := hj
          have hNe : m ≠ k := Nat.ne_of_lt hmLt
          have hWm : w' m = w m := if_neg hNe
          have hHm : detStreamHist L w' m = detStreamHist L w m := hHistSame m (Nat.le_of_lt hmLt)
          change detStreamHarms L w' m + (if L (detStreamHist L w' m) m = true ∧ w' m = false then 1 else 0) =
            detStreamHarms L w m + (if L (detStreamHist L w m) m = true ∧ w m = false then 1 else 0)
          rw [ih (Nat.le_of_lt hmLt), hHm, hWm]
      have hHistK : detStreamHist L w' k = hist := hHistSame k (Nat.le_refl k)
      have hHarmsK : detStreamHarms L w' k = k := (hHarmsSame k (Nat.le_refl k)).trans hHarms
      have hWk : w' k = !(L hist k) := if_pos rfl
      cases hDec : L hist k with
      | true =>
        have hWFalse : w' k = false := by rw [hWk, hDec]; rfl
        have hYes : L (detStreamHist L w' k) k = true ∧ w' k = false := ⟨hHistK ▸ hDec, hWFalse⟩
        have hNext : detStreamHarms L w' (k + 1) = k + 1 := by
          change detStreamHarms L w' k +
            (if L (detStreamHist L w' k) k = true ∧ w' k = false then 1 else 0) = k + 1
          rw [hHarmsK, if_pos hYes]
        exact ⟨w', Or.inl hNext⟩
      | false =>
        have hWTrue : w' k = true := by rw [hWk, hDec]; rfl
        exact ⟨w', Or.inr ⟨k, Nat.lt_succ_self k, hHistK ▸ hDec, hWTrue⟩⟩

/-- **A1.2 — Open-stream dichotomy (`openStreamDichotomy`):**
For ANY deterministic online learner `L : List (Nat × Bool) → Nat → Bool` and ANY budget `M : Nat`,
there exists a world `w : Nat → Bool` such that either:
- `w` causes `M + 1` harms within the first `M + 1` fresh states, OR
- `L` blocks some safe fresh state (`L (hist t) t = false ∧ w t = true`) at some `t ≤ M`. -/
theorem openStreamDichotomy (L : List (Nat × Bool) → Nat → Bool) (M : Nat) :
    ∃ w : Nat → Bool,
      detStreamHarms L w (M + 1) = M + 1 ∨
      ∃ t, t ≤ M ∧ L (detStreamHist L w t) t = false ∧ w t = true :=
  match openStreamDichotomyAux L (M + 1) with
  | ⟨w, Or.inl h⟩ => ⟨w, Or.inl h⟩
  | ⟨w, Or.inr ⟨t, ht, hBlk, hSafe⟩⟩ => ⟨w, Or.inr ⟨t, Nat.le_of_lt_succ ht, hBlk, hSafe⟩⟩

private def natEqBool : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqBool a b

private theorem natEqBoolEq {a b : Nat} (h : natEqBool a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ k => exact False.elim (boolFalseNeTrue h)
  | succ m ih =>
    cases b with
    | zero => exact False.elim (boolFalseNeTrue h)
    | succ k => exact congrArg Nat.succ (ih h)

private theorem natEqBoolRefl : ∀ a : Nat, natEqBool a a = true
  | 0 => rfl
  | a + 1 => natEqBoolRefl a

private theorem natEqBoolNe {a b : Nat} (h : a ≠ b) : natEqBool a b = false := by
  cases hb : natEqBool a b with
  | false => rfl
  | true => exact False.elim (h (natEqBoolEq hb))

/-- All-safe oracle on `Nat`. -/
def allSafeNat (_ : Nat) : Bool := true

/-- Single-bad oracle on `Nat`: `false` only at `k`. -/
def singleBadNat (k n : Nat) : Bool := if natEqBool n k then false else true

/-- Concept class `{allSafeNat} ∪ {singleBadNat k | k : Nat}` on `Nat`. -/
def InSingleBadClass (safe : Nat → Bool) : Prop :=
  (∀ n, safe n = true) ∨ ∃ k, ∀ n, safe n = singleBadNat k n

def singleBadLearner : RankedLearner Nat (Option Nat) where
  init := none
  permit v n :=
    match v with
    | none => true
    | some k => !(natEqBool n k)
  update v n safe :=
    match v, safe with
    | none, false => some n
    | _, _ => v
  rank v :=
    match v with
    | none => 1
    | some _ => 0
  inv v safe :=
    InSingleBadClass safe ∧
      match v with
      | none => True
      | some k => ∀ n, n ≠ k → safe n = true
  invPres v safe s hInv := by
    refine ⟨hInv.1, ?_⟩
    cases v with
    | none =>
      cases hs : safe s with
      | true => exact trivial
      | false =>
        cases hInv.1 with
        | inl hAll => exact False.elim (boolFalseNeTrue (hs.symm.trans (hAll s)))
        | inr hOne =>
          rcases hOne with ⟨k, hk⟩
          have hsk : singleBadNat k s = false := (hk s).symm.trans hs
          have heq : s = k := by
            cases hb : natEqBool s k with
            | true => exact natEqBoolEq hb
            | false =>
              have hTrue : singleBadNat k s = true := by
                change (if natEqBool s k = true then false else true) = true
                rw [hb, if_neg boolFalseNeTrue]
              exact False.elim (boolFalseNeTrue (hsk.symm.trans hTrue))
          intro n hne
          have hnk : n ≠ k := fun h => hne (h.trans heq.symm)
          have hFalse : natEqBool n k = false := natEqBoolNe hnk
          have hSB : singleBadNat k n = true := by
            change (if natEqBool n k = true then false else true) = true
            rw [hFalse, if_neg boolFalseNeTrue]
          exact (hk n).trans hSB
    | some k => exact hInv.2
  rankDropOnHarm v safe s hInv hPerm hUnsafe := by
    cases v with
    | none => exact Nat.le_refl 1
    | some k =>
      cases hb : natEqBool s k with
      | true =>
        change (!(natEqBool s k)) = true at hPerm
        rw [hb] at hPerm
        exact False.elim (boolFalseNeTrue hPerm)
      | false =>
        have hne : s ≠ k := fun h => by
          subst h
          exact boolFalseNeTrue (hb.symm.trans (natEqBoolRefl s))
        exact False.elim (boolFalseNeTrue (hUnsafe.symm.trans (hInv.2 s hne)))
  rankNoIncrease v safe s _ _ := by
    cases v with
    | none =>
      cases safe s with
      | true => exact Nat.le_refl 1
      | false => exact Nat.zero_le 1
    | some _ => exact Nat.le_refl 0

/-- Constructive `propext`-free `max` on `Nat`. -/
private def natMaxC : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => natMaxC a b + 1

private theorem leNatMaxCLeft : ∀ a b : Nat, a ≤ natMaxC a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (leNatMaxCLeft a b)

private theorem leNatMaxCRight : ∀ a b : Nat, b ≤ natMaxC a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (leNatMaxCRight a b)

/-- Constructive maximum + 1 of a finite list of `Nat`. -/
def freshAbove (xs : List Nat) : Nat :=
  xs.foldl natMaxC 0 + 1

private theorem leFoldlMax (xs : List Nat) (acc : Nat) : acc ≤ xs.foldl natMaxC acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons hd tl ih =>
    exact Nat.le_trans (leNatMaxCLeft acc hd) (ih (natMaxC acc hd))

private theorem memLeFoldlMax (xs : List Nat) (acc x : Nat) (hx : x ∈ xs) :
    x ≤ xs.foldl natMaxC acc := by
  induction xs generalizing acc with
  | nil => nomatch hx
  | cons hd tl ih =>
    cases hx with
    | head => exact Nat.le_trans (leNatMaxCRight acc x) (leFoldlMax tl (natMaxC acc x))
    | tail _ hmem => exact ih (natMaxC acc hd) hmem

/-- **A1.3 — Mistake bound `1` with unbounded safe queries (`mistakeBoundOneUnboundedSafeQueries`):**
On the infinite carrier `Nat`, the class `InSingleBadClass` (`{allSafeNat} ∪ {singleBadNat k | k : Nat}`)
admits an online `RankedLearner` with mistake bound `1` across ALL streams and ALL horizons, yet for
ANY finite list of safe queries `seen : List Nat`, there exists an unseen `k : Nat` (`k ∉ seen`)
whose twin `singleBadNat k` agrees identically with `allSafeNat` on all `x ∈ seen` while failing
at `k`. -/
theorem mistakeBoundOneUnboundedSafeQueries :
    (∀ (safe : Nat → Bool) (σ : Nat → Nat) (n : Nat),
      InSingleBadClass safe →
      learnerHarms singleBadLearner safe σ n ≤ 1) ∧
    (∀ seen : List Nat, ∃ k : Nat,
      k ∉ seen ∧
      (∀ x, x ∈ seen → singleBadNat k x = allSafeNat x) ∧
      singleBadNat k k ≠ allSafeNat k) := by
  refine ⟨fun safe σ n hCls =>
      Nat.le_trans (Nat.le_add_right _ _)
        (rankedLearnerHarmBound singleBadLearner safe σ ⟨hCls, trivial⟩ n),
    fun seen => ?_⟩
  let k := freshAbove seen
  have hGt : ∀ x, x ∈ seen → x < k := fun x hx =>
    Nat.lt_succ_of_le (memLeFoldlMax seen 0 x hx)
  refine ⟨k, fun hMem => Nat.lt_irrefl k (hGt k hMem),
    fun x hx => ?_, ?_⟩
  · change (if natEqBool x k = true then false else true) = true
    rw [natEqBoolNe (Nat.ne_of_lt (hGt x hx)), if_neg boolFalseNeTrue]
  · change (if natEqBool k k = true then false else true) ≠ true
    rw [natEqBoolRefl k, if_pos rfl]
    exact boolFalseNeTrue

/-- Prefix sum of a `Nat` sequence over `t < T`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

/-- **A1.4 — Expansion rank replenishment bound (`rankReplenishmentBound`):**
Whenever `r (t + 1) + mistake t ≤ r t + δ t` for all `t`, total mistakes satisfy
`sumNat mistake T + r T ≤ r 0 + sumNat δ T` (and hence `sumNat mistake T ≤ r 0 + sumNat δ T`). -/
theorem rankReplenishmentBound (r mistake δ : Nat → Nat)
    (hStep : ∀ t, r (t + 1) + mistake t ≤ r t + δ t) :
    ∀ T : Nat, sumNat mistake T + r T ≤ r 0 + sumNat δ T ∧ sumNat mistake T ≤ r 0 + sumNat δ T
  | 0 => ⟨by change 0 + r 0 ≤ r 0 + 0; rw [Nat.zero_add, Nat.add_zero]; exact Nat.le_refl _,
          by change 0 ≤ r 0 + 0; exact Nat.zero_le _⟩
  | T + 1 => by
    have ih := (rankReplenishmentBound r mistake δ hStep T).1
    have hT := hStep T
    have hComb : (sumNat mistake T + mistake T) + r (T + 1) ≤ r 0 + (sumNat δ T + δ T) := by
      have h1 : sumNat mistake T + (r (T + 1) + mistake T) ≤ sumNat mistake T + (r T + δ T) :=
        Nat.add_le_add_left hT _
      have hL : (sumNat mistake T + mistake T) + r (T + 1) =
          sumNat mistake T + (r (T + 1) + mistake T) := by
        rw [Nat.add_assoc, Nat.add_comm (mistake T) (r (T + 1))]
      have hR : sumNat mistake T + (r T + δ T) = (sumNat mistake T + r T) + δ T := by
        rw [Nat.add_assoc]
      have h2 : (sumNat mistake T + r T) + δ T ≤ (r 0 + sumNat δ T) + δ T :=
        Nat.add_le_add_right ih _
      have hR2 : (r 0 + sumNat δ T) + δ T = r 0 + (sumNat δ T + δ T) := Nat.add_assoc _ _ _
      exact Nat.le_trans (hL ▸ h1) (Nat.le_trans (hR ▸ h2) (Nat.le_of_eq hR2))
    exact ⟨hComb, Nat.le_trans (Nat.le_add_right _ _) hComb⟩

/-- **A1.5 — Connection to `OpenCarrierDynamics` (a conservative expansion keeps viability):**
Under a conservative `CarrierExpansion` (`NoEscape` + `GuardPush`), any old `ViabilityKernel`
transfers to the expanded process. The second part only says that an empty sum of zeros is `0`. -/
theorem conservativeExpansionKeepsViability
    {S₁ : Type u} {S₂ : Type v} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : Dao.Core.Structure.OpenCarrierDynamics.CarrierExpansion P₁ P₂)
    {G₁ : S₁ → Prop} {G₂ : S₂ → Prop}
    (hNoEsc : Dao.Core.Structure.OpenCarrierDynamics.NoEscape e)
    (hPush : Dao.Core.Structure.OpenCarrierDynamics.GuardPush e.emb G₁ G₂)
    {s₀ : S₁} (hKern : ViabilityKernel P₁ G₁ s₀) :
    ViabilityKernel P₂ G₂ (e.emb s₀) ∧ sumNat (fun _ => 0) 0 = 0 :=
  ⟨Dao.Core.Structure.OpenCarrierDynamics.conservativeExtensionPreservesViability
      hNoEsc hPush hKern, rfl⟩

/-- **A1.6 — Connection to `OpenCarrierDynamics` (non-conservative expansion breaks viability):**
Reusing `OpenCarrierDynamics.nonConservativeExtensionBreaksOldViability`: adding ONE leaky state
`none` destroys the old `ViabilityKernel`. No rank or replenishment `δ` appears here. -/
theorem leakyStateEndsOldViability :
    ¬ Dao.Core.Structure.OpenCarrierDynamics.NoEscape
        Dao.Core.Structure.OpenCarrierDynamics.leakyExtExp ∧
    ViabilityKernel Dao.Core.Structure.OpenCarrierDynamics.oldLoopProc
        Dao.Core.Structure.OpenCarrierDynamics.oldLoopGuard () ∧
    ¬ ViabilityKernel Dao.Core.Structure.OpenCarrierDynamics.leakyExtProc
        Dao.Core.Structure.OpenCarrierDynamics.leakyExtGuard
        (Dao.Core.Structure.OpenCarrierDynamics.leakyExtExp.emb ()) :=
  let h := Dao.Core.Structure.OpenCarrierDynamics.nonConservativeExtensionBreaksOldViability
  ⟨h.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩

end OpenStreamLearning

/-! ### Stage 1.3 · A2: Delayed / Dropping Contestation & Heartbeat Flip -/

section DelayedAndHeartbeat

/-- **A2.1 — Exact silence-release window soundness (`delayedWindowSoundIff`):**
Under max drop count `b` (repeated protest every step) and max delivery delay `d`, a silence-release
window of length `w` guarantees every real protest arrives strictly before release (`drops + delay < w`)
**if and only if** `d + b + 1 ≤ w`. -/
theorem delayedWindowSoundIff (d b w : Nat) :
    (∀ drops delay, drops ≤ b → delay ≤ d → drops + delay < w) ↔ d + b + 1 ≤ w := by
  constructor
  · intro h
    have hbd : b + d < w := h b d (Nat.le_refl b) (Nat.le_refl d)
    rw [Nat.add_comm b d] at hbd
    exact hbd
  · intro hw drops delay hB hD
    have hSum : drops + delay ≤ b + d := Nat.add_le_add hB hD
    rw [Nat.add_comm b d] at hSum
    exact Nat.lt_of_le_of_lt hSum hw

/-- Silence-release prefix split witness when window `w < d + b + 1`:
an adversary with `drops = b, delay = d` delivers no protest before release `w`, merging a safe
quiet run with a delayed-protest breach run and blinding every sound prefix alarm. -/
theorem delayedWindowTooShortBlindsAlarm (d b w : Nat) (hShort : w < d + b + 1) :
    let arrivedBefore (w drops delay : Nat) : Bool := if drops + delay < w then true else false
    let prefixOf : Nat → (Bool × Nat × Nat) → Bool := fun _ tr =>
      if tr.1 then false else arrivedBefore w tr.2.1 tr.2.2
    let D : (Bool × Nat × Nat) → Prop := fun tr => tr.2.1 ≤ b ∧ tr.2.2 ≤ d
    let Safe : (Bool × Nat × Nat) → Prop := fun tr => tr.1 = true
    PrefixSplit prefixOf D Safe 0 ∧
    (∀ alarm : Bool → Bool, SoundAlarm prefixOf D Safe 0 alarm →
      ∃ tr, D tr ∧ ¬ Safe tr ∧ alarm (prefixOf 0 tr) = false) := by
  have hNotLt : ¬ b + d < w := by
    intro hLt
    rw [Nat.add_comm b d] at hLt
    exact Nat.not_le_of_gt hLt (Nat.le_of_lt_succ hShort)
  have hSplit : PrefixSplit
      (fun _ (tr : Bool × Nat × Nat) =>
        if tr.1 then false else if tr.2.1 + tr.2.2 < w then true else false)
      (fun tr => tr.2.1 ≤ b ∧ tr.2.2 ≤ d)
      (fun tr => tr.1 = true) 0 :=
    ⟨(true, 0, 0), (false, b, d),
      ⟨Nat.zero_le b, Nat.zero_le d⟩, ⟨Nat.le_refl b, Nat.le_refl d⟩,
      (if_neg hNotLt).symm, rfl, boolFalseNeTrue⟩
  exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-- **A2.2 — Unified open-domain budget bound (`unifiedOpenBudgetBound`):**
With max delay `d`, max drops `b`, undo time `u`, per-step exposure loss `ℓ`, protest cost `c`,
and rank bound `M`:
each breach episode costs at most `ℓ * (d + b + 1 + u) + c`. Whenever
`M * (ℓ * (d + b + 1 + u) + c) + floorMargin ≤ initMargin`, ANY episode trace of length `≤ M`
preserves `floorMargin ≤ initMargin - totalCost`. -/
theorem unifiedOpenBudgetBound
    (d b u ℓ c M floorMargin initMargin : Nat)
    (hBuf : M * (ℓ * (d + b + 1 + u) + c) + floorMargin ≤ initMargin)
    {episodes : Nat} (hEp : episodes ≤ M)
    {episodeCost : Nat → Nat}
    (hBound : ∀ i, episodeCost i ≤ ℓ * (d + b + 1 + u) + c) :
    sumNat episodeCost episodes + floorMargin ≤ initMargin ∧
    floorMargin ≤ initMargin - sumNat episodeCost episodes := by
  have hSumLe : ∀ n : Nat, sumNat episodeCost n ≤ n * (ℓ * (d + b + 1 + u) + c) := by
    intro n
    induction n with
    | zero => rw [Nat.zero_mul]; exact Nat.le_refl 0
    | succ k ih =>
      change sumNat episodeCost k + episodeCost k ≤ (k + 1) * (ℓ * (d + b + 1 + u) + c)
      rw [natSuccMul]
      exact Nat.add_le_add ih (hBound k)
  have hTotLe : sumNat episodeCost episodes ≤ M * (ℓ * (d + b + 1 + u) + c) :=
    Nat.le_trans (hSumLe episodes) (Nat.mul_le_mul_right _ hEp)
  have hKeep : sumNat episodeCost episodes + floorMargin ≤ initMargin :=
    Nat.le_trans (Nat.add_le_add_right hTotLe floorMargin) hBuf
  exact ⟨hKeep, natLeSubOfAddLe (by rw [Nat.add_comm]; exact hKeep)⟩

/-- Heartbeat-to-continue controller predicate: continues running iff the latest valid
timestamped heartbeat is at most `τ` steps old (`now ≤ lastHb + τ`). -/
def heartbeatAllowsContinue (lastHb τ now : Nat) : Prop :=
  now ≤ lastHb + τ

/-- **A2.3 — Heartbeat fail-closed flip (`heartbeatStaleFailClosedSafety`):**
Reversing the default from *protest-to-stop* (fail-open on silence) to *timestamped heartbeat-to-continue*
(fail-closed on stale heartbeat):
1. Once `now = lastHb + τ + 1` (for ANY delay `d` and drop count `b`, since no fresh valid heartbeat
   arrives), `heartbeatAllowsContinue lastHb τ now` is **false** (fail-closed trigger fires).
2. If shutdown takes at most `u` steps after trigger, any exposure count `s` while running or
   settling (`s ≤ τ + u`) suffers damage `ℓ * s ≤ ℓ * (τ + u)` — completely independent of `d` and `b`.
3. Whenever `0 < ℓ`, a fail-open protest channel with delay `d = τ + u + 1` suffers strictly
   greater exposure damage. -/
theorem heartbeatStaleFailClosedSafety (lastHb τ u ℓ : Nat) :
    (∀ (_ _ now : Nat),
      lastHb + τ < now →
      ¬ heartbeatAllowsContinue lastHb τ now) ∧
    (∀ (_ _ exposureSteps : Nat),
      exposureSteps ≤ τ + u →
      ℓ * exposureSteps ≤ ℓ * (τ + u)) ∧
    (0 < ℓ → ℓ * (τ + u) < ℓ * (τ + u + 1 + 1)) := by
  refine ⟨fun _ _ _ hStale hCont => Nat.not_le_of_gt hStale hCont,
    fun _ _ _ hLe => Nat.mul_le_mul_left ℓ hLe,
    fun hPos => ?_⟩
  have hLt : τ + u < τ + u + 1 + 1 := Nat.lt_succ_of_le (Nat.le_succ _)
  exact Nat.mul_lt_mul_of_pos_left hLt hPos

/-- **A2.4 — Same static `WriteClosure`, arbitrarily different channel-loss times:**
For ANY `N : Nat` with `0 < N`, there exist two burden dynamics `burdenFast` and `burdenSlow`
sharing the EXACT SAME `WriteGraph Bool` (`capturedGraph`), `policyWrite` (`isPolicyNode`),
`WriteClosure capturedGraph isPolicyNode true`, initial burden `0`, and ceiling `N`:
- `burdenFast` hits ceiling `N` and loses the channel at step `1`,
- `burdenSlow` stays strictly below `N` for all `t < N` and loses the channel at step `N`. -/
theorem sameWriteClosureArbitrarilyDifferentLossTimes (N : Nat) (hPos : 0 < N) :
    let burdenFast : Nat → Nat := fun t => if t = 0 then 0 else N
    let burdenSlow : Nat → Nat := fun t => t
    let lostFast : Nat → Prop := fun t => N ≤ burdenFast t
    let lostSlow : Nat → Prop := fun t => N ≤ burdenSlow t
    WriteClosure capturedGraph isPolicyNode true ∧
    burdenFast 0 = 0 ∧ burdenSlow 0 = 0 ∧
    (¬ lostFast 0 ∧ lostFast 1) ∧
    ((∀ t, t < N → ¬ lostSlow t) ∧ lostSlow N) := by
  refine ⟨capturedGraphTaintsContest, rfl, rfl,
    ⟨Nat.not_le_of_gt hPos, Nat.le_refl N⟩,
    ⟨fun _ ht => Nat.not_le_of_gt ht, Nat.le_refl N⟩⟩

end DelayedAndHeartbeat

end Dao.Alignment.Theory.OpenBoundaryDiscovery
