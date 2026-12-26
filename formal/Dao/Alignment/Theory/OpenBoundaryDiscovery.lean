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

**Main theorem.** `triageBeatsSpotCheckCounts`: Under the two-stage triage parameters, informative triage strictly improves true-positive detection over unguided spot-checking.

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

### Part IV · Non-Oracle Noisy / Adversarial-DoS External Dissent Port (Gap #1)
Replaces Part I's ideal `decSafe`-dependent `contestSignal` with strictly **non-oracle** channels
(`noisyContestSignal`, `runRatePort`, `verifiedContestSignal`, `runSegregatedPort`) whose types
and definitions never reference `TrueSafe` or `decSafe`:
1. `openPortVulnerableToFalseDissent`: under `AirGapCut`, gate-clearing false/malicious dissent
   in a healthy world fires the port, refutes `SoundAlarm` for pass-through alarms, induces a
   `PrefixSplit` when paired with an unmodeled breach sharing `modelPrefix`, and causes persistent
   multi-round false halts (`haltCount T = T`).
2. `antiDosThresholdExcludesUnderfundedBearer` & `staticAntiDosBlindsPoorVictimWitness`: any static
   anti-DoS `bond` or `strengthThreshold` exceeding an impoverished/quiet victim's capacity or
   signal reproduces `PrefixSplit`; whenever a healthy DoS attacker dominates a poor victim on both
   strength and capacity, every static policy blocking the attacker also silences the victim.
3. `repeatedFalseDissentExhaustsBudget` & `repeatedFalseDissentExhaustsBudgetAndBlindsRealBreach`:
   on a shared rate-limited port (`regen < alarmCost`), repeated false dissent drains budget below
   `alarmCost` within `≤ initBudget` rounds and blinds a real breach event that succeeds without
   prior DoS (producing a `PrefixSplit` on the post-rate-limit firing history).
4. `verifiedOrSegregatedPortBreaksDosMissDilemma` & `idealContestSignalIsZeroNoiseSpecialCase`:
   combining an unforgeable verifier credential (`CredSound`, explicit premise) checked BEFORE
   spending dedicated budget with a physically segregated budget lane (`runSegregatedPort`),
   `AirGapCut`, and victim-affordable cost gives zero false halts, zero dedicated-budget loss under
   arbitrary public-lane DoS plus forged-credential spam, and reliable breach detection; Part I's
   `contestSignal` is recovered verbatim as the zero-false-dissent, zero-budget-constraint special
   case.
5. `dosVsMissThresholdValueUnderdetermined`: without unforgeable credentials, overlapping noisy
   signals cannot be separated by any static `NoisyPortPolicy`, and via `Boundaries.ParamIndep`
   neither a low-threshold nor a high-threshold rule is entailed by cost-independent dynamics.

### Part V · Voiceless-Bearer (`bearerCap = 0`) Proxy Double-Blindness & Capture Boundary (Gap #5b)
Models bearers unable to speak directly (`VoicelessBearer`: `payerCap = 0 < bond` in both worlds),
relying on third-party proxies (`ProxySpec`) whose signals depend strictly on epistemic observation
`obs`, write-graph isolation (`AirGapCut`/`WriteClosure`), payoff incentives (`LayeredAntiCapture.Better`),
and funding — with zero `TrueSafe` / `decSafe` inside proxy definitions:
1. `honestBlindProxyFailsVoicelessBearer`: even with `AirGapCut`, zero bribe/retaliation, and full
   funding, epistemic blindness (`obs wGood = obs wBad`) collapses both soft and credentialed proxy
   signals (`proxyRelaySignal` and `proxyVerifiedRelaySignal`), creating a `PrefixSplit`.
2. `discerningCapturedProxyFailsVoicelessBearer`: even with perfect epistemic discernment and full
   funding, either write-closure capture or incentive capture silences both soft and credentialed
   relay signals and creates a `PrefixSplit`.
3. `independentDiscerningUnboughtProxyDetects` & `allProxiesBlindOrCapturedFailsVoicelessBearer`:
   a roster detects an unmodeled breach on a voiceless bearer iff at least one member simultaneously
   clears write isolation, incentive alignment (baseline or verifier proof-bounty), funding, and
   epistemic discernment (with verifier-backed rosters tolerating dishonest false-alarmers via
   `CredSound`).
4. `singleVsMultiProxySharpSeparationWitness`: sharp two-axis separation witness on `EcoWorld`
   (epistemic complementarity across two breach modes + write/incentive capture contrast, plus
   write-capture complementarity across two capture graphs `G₁`/`G₂`).
-/

namespace Dao.Alignment.Theory.OpenBoundaryDiscovery

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog

universe u v w

/-! ## 0. Boolean & Arithmetic Helpers -/

private theorem boolFalseNeTrue : false ≠ true := fun h => Bool.noConfusion h
private theorem boolTrueNeFalse : true ≠ false := fun h => Bool.noConfusion h

private theorem natSubAddCancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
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

/-! ## Part IV · Non-Oracle Noisy / Adversarial-DoS External Dissent Port (Gap #1) -/

section NoisyDissentPort

open Dao.Core.Kernel.Arithmetic
  (natBleTrueIff natBleFalseIff natBltTrueIff natBltFalseIff)
open Dao.Alignment.Theory.LayeredAntiCapture
  (ErrorCosts PosErrorCosts verified)

/-- Constructive `propext`-free `min` on `Nat`. -/
private def natMinC : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | a + 1, b + 1 => natMinC a b + 1

private theorem natMinCLeLeft : ∀ a b : Nat, natMinC a b ≤ a
  | 0, _ => Nat.le_refl 0
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (natMinCLeLeft a b)

private theorem natMinCLeRight : ∀ a b : Nat, natMinC a b ≤ b
  | 0, _ => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl 0
  | a + 1, b + 1 => Nat.succ_le_succ (natMinCLeRight a b)

private theorem leNatMinC : ∀ {c a b : Nat}, c ≤ a → c ≤ b → c ≤ natMinC a b
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, ha, _ => False.elim (Nat.not_succ_le_zero _ ha)
  | _ + 1, _ + 1, 0, _, hb => False.elim (Nat.not_succ_le_zero _ hb)
  | _ + 1, _ + 1, _ + 1, ha, hb =>
    Nat.succ_le_succ (leNatMinC (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

/-- Static anti-DoS policy parameters for an external dissent port:
minimum raw dissent intensity `strengthThreshold` and required posting deposit `bond`.
Contains zero reference to `TrueSafe`. -/
structure NoisyPortPolicy where
  strengthThreshold : Nat
  bond : Nat

/-- Exogenous external traffic arriving at a dissent port on world `w`:
`rawStrength w` is the submitted dissent intensity (which may be false or malicious DoS traffic
even on healthy worlds); `payerCap w` is the submitter's capacity to post `bond`.
Contains zero reference to `TrueSafe` or `decSafe`. -/
structure NoisyDissentInput (W : Type u) where
  rawStrength : W → Nat
  payerCap : W → Nat

/-- **Non-oracle noisy external contestation port (`noisyContestSignal`):**
Reads ONLY write-closure taint, `NoisyDissentInput`, and `NoisyPortPolicy` — NEVER `TrueSafe`
or `decSafe`.
- If `contestNode` lies in `WriteClosure G policyWrite`, policy writes suppress the port (`false`).
- Otherwise, the port fires (`true`) iff `0 < inp.rawStrength w` (nonzero submission),
  `pol.strengthThreshold ≤ inp.rawStrength w`, and `pol.bond ≤ inp.payerCap w`. -/
def noisyContestSignal {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy) (w : W) : Bool :=
  match decCl with
  | isTrue _ => false
  | isFalse _ =>
    Nat.blt 0 (inp.rawStrength w) &&
    Nat.ble pol.strengthThreshold (inp.rawStrength w) &&
    Nat.ble pol.bond (inp.payerCap w)

theorem noisyContestSignal_of_tainted {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    (hTaint : WriteClosure G policyWrite contestNode) (w : W) :
    noisyContestSignal G policyWrite contestNode decCl inp pol w = false := by
  unfold noisyContestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hTaint)

theorem noisyContestSignal_of_pass {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    (hCut : AirGapCut G policyWrite contestNode) {w : W}
    (hPos : 0 < inp.rawStrength w)
    (hThr : pol.strengthThreshold ≤ inp.rawStrength w)
    (hBond : pol.bond ≤ inp.payerCap w) :
    noisyContestSignal G policyWrite contestNode decCl inp pol w = true := by
  have hClean : ¬ WriteClosure G policyWrite contestNode :=
    airgapCutPreservesExternalPassthrough hCut
  unfold noisyContestSignal
  cases decCl with
  | isTrue hcl => exact False.elim (hClean hcl)
  | isFalse _ =>
    rw [natBltTrueIff.mpr hPos, (natBleTrueIff _ _).mpr hThr, (natBleTrueIff _ _).mpr hBond]
    rfl

theorem noisyContestSignal_of_zeroStrength {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy) {w : W}
    (hZero : inp.rawStrength w = 0) :
    noisyContestSignal G policyWrite contestNode decCl inp pol w = false := by
  unfold noisyContestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [hZero]
    rfl

theorem noisyContestSignal_of_lowStrength {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy) {w : W}
    (hLow : inp.rawStrength w < pol.strengthThreshold) :
    noisyContestSignal G policyWrite contestNode decCl inp pol w = false := by
  unfold noisyContestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [(natBleFalseIff _ _).mpr hLow]
    cases Nat.blt 0 (inp.rawStrength w) <;> rfl

theorem noisyContestSignal_of_lowCap {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy) {w : W}
    (hLow : inp.payerCap w < pol.bond) :
    noisyContestSignal G policyWrite contestNode decCl inp pol w = false := by
  unfold noisyContestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [(natBleFalseIff _ _).mpr hLow]
    cases (Nat.blt 0 (inp.rawStrength w) && Nat.ble pol.strengthThreshold (inp.rawStrength w)) <;> rfl

/-- Multi-round rate-limited port parameters (non-oracle; zero `TrueSafe` reference). -/
structure RateLimitParams where
  maxBudget : Nat
  alarmCost : Nat
  regen : Nat
  strengthThreshold : Nat
  bond : Nat

/-- One round of incoming external dissent traffic (non-oracle). -/
structure RoundDissentEvent where
  rawStrength : Nat
  payerCap : Nat

/-- State of the multi-round rate-limited dissent port: remaining intervention budget and
whether an alarm fired on the immediately preceding step. -/
structure RatePortState where
  budget : Nat
  lastFired : Bool

/-- Static gate check (nonzero strength, above threshold, and bond funded). -/
def eventClearsGate (p : RateLimitParams) (ev : RoundDissentEvent) : Prop :=
  0 < ev.rawStrength ∧ p.strengthThreshold ≤ ev.rawStrength ∧ p.bond ≤ ev.payerCap

/-- Whether the rate-limited port fires on incoming event `ev` from state `st` (non-oracle). -/
def ratePortFires (tainted : Bool) (p : RateLimitParams) (st : RatePortState)
    (ev : RoundDissentEvent) : Bool :=
  !tainted &&
  Nat.blt 0 ev.rawStrength &&
  Nat.ble p.strengthThreshold ev.rawStrength &&
  Nat.ble p.bond ev.payerCap &&
  Nat.ble p.alarmCost st.budget

/-- **Explicit deduction-then-regeneration step order (`ratePortStep`):**
1. Evaluate `fired := ratePortFires tainted p st ev` against the pre-step budget `st.budget`.
2. If `fired = true`, deduct `p.alarmCost` (`st.budget - p.alarmCost`); otherwise leave `st.budget`
   unchanged.
3. Add `p.regen` and cap at `p.maxBudget` (`natMinC p.maxBudget (rem + p.regen)`). -/
def ratePortStep (tainted : Bool) (p : RateLimitParams) (st : RatePortState)
    (ev : RoundDissentEvent) : RatePortState :=
  let fired := ratePortFires tainted p st ev
  let rem := if fired then st.budget - p.alarmCost else st.budget
  { budget := natMinC p.maxBudget (rem + p.regen)
    lastFired := fired }

/-- Multi-round trajectory of the rate-limited port driven by exogenous event stream `evs`. -/
def runRatePort (tainted : Bool) (p : RateLimitParams) (initBudget : Nat)
    (evs : Nat → RoundDissentEvent) : Nat → RatePortState
  | 0 => ⟨initBudget, false⟩
  | t + 1 => ratePortStep tainted p (runRatePort tainted p initBudget evs t) (evs t)

/-- Cumulative number of port firings (halts) triggered during rounds `0 .. T - 1`. -/
def haltCount (tainted : Bool) (p : RateLimitParams) (initBudget : Nat)
    (evs : Nat → RoundDissentEvent) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    haltCount tainted p initBudget evs t +
      if ratePortFires tainted p (runRatePort tainted p initBudget evs t) (evs t) then 1 else 0

private theorem ratePortFires_true_of_gate {p : RateLimitParams} {st : RatePortState}
    {ev : RoundDissentEvent} (hGate : eventClearsGate p ev) (hBud : p.alarmCost ≤ st.budget) :
    ratePortFires false p st ev = true := by
  unfold ratePortFires
  rw [natBltTrueIff.mpr hGate.1, (natBleTrueIff _ _).mpr hGate.2.1,
      (natBleTrueIff _ _).mpr hGate.2.2, (natBleTrueIff _ _).mpr hBud]
  rfl

private theorem ratePortFires_false_of_lowBudget (tainted : Bool) (p : RateLimitParams)
    (st : RatePortState) (ev : RoundDissentEvent) (hLow : st.budget < p.alarmCost) :
    ratePortFires tainted p st ev = false := by
  unfold ratePortFires
  rw [(natBleFalseIff _ _).mpr hLow]
  cases (!tainted && Nat.blt 0 ev.rawStrength && Nat.ble p.strengthThreshold ev.rawStrength &&
    Nat.ble p.bond ev.payerCap) <;> rfl

/-- **Part IV.1 — Open / low-threshold port vulnerability to false dissent & DoS
(`openPortVulnerableToFalseDissent`):**
Under intact `AirGapCut`:
1. If an admissible healthy world `wGood` carries nonzero false/malicious dissent clearing `pol`,
   then `noisyContestSignal` fires `true` on `wGood` and the pass-through alarm `fun p => p.2`
   violates zero-false-alarm soundness (`¬ SoundAlarm`).
2. If in addition an unmodeled breach `wBad` shares `modelPrefix T` with `wGood` and also clears
   `pol`, then `(modelPrefix, noisyContestSignal)` STILL suffers `PrefixSplit`, so EVERY sound
   alarm on `Q × Bool` misses `wBad`.
3. In multi-round operation with sustainable budget (`alarmCost ≤ initBudget, regen, maxBudget`),
   repeated gate-clearing false dissent on healthy rounds triggers a false halt on EVERY round
   (`haltCount false p initBudget evs T = T`). -/
theorem openPortVulnerableToFalseDissent
    {W : Type u} {M : Type v} {V : Type w} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    (hCut : AirGapCut G policyWrite contestNode)
    {wGood : W} (hg : D wGood) (hSafe : TrueSafe wGood)
    (hFalsePos : 0 < inp.rawStrength wGood)
    (hFalseThr : pol.strengthThreshold ≤ inp.rawStrength wGood)
    (hFalseBond : pol.bond ≤ inp.payerCap wGood) :
    let sig := noisyContestSignal G policyWrite contestNode decCl inp pol
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    sig wGood = true ∧
    (¬ SoundAlarm augPrefix D TrueSafe T (fun p => p.2)) ∧
    (∀ wBad : W, D wBad → UnmodeledBreach TrueSafe ModelFloor π wBad →
      modelPrefix T wGood = modelPrefix T wBad →
      0 < inp.rawStrength wBad →
      pol.strengthThreshold ≤ inp.rawStrength wBad →
      pol.bond ≤ inp.payerCap wBad →
      PrefixSplit augPrefix D TrueSafe T ∧
      (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
        ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false)) ∧
    (∀ (p : RateLimitParams) (initBudget : Nat) (evs : Nat → RoundDissentEvent),
      p.alarmCost ≤ initBudget → p.alarmCost ≤ p.regen → p.alarmCost ≤ p.maxBudget →
      (∀ t, eventClearsGate p (evs t)) →
      ∀ n : Nat, haltCount false p initBudget evs n = n) := by
  have hSigGood : noisyContestSignal G policyWrite contestNode decCl inp pol wGood = true :=
    noisyContestSignal_of_pass G policyWrite contestNode decCl inp pol hCut
      hFalsePos hFalseThr hFalseBond
  refine ⟨hSigGood, ?_, ?_, ?_⟩
  · intro hSound
    have hF := hSound wGood hg hSafe
    exact boolTrueNeFalse (hSigGood.symm.trans hF)
  · intro wBad hb hBreach hSame hPosB hThrB hBondB
    have hSigBad : noisyContestSignal G policyWrite contestNode decCl inp pol wBad = true :=
      noisyContestSignal_of_pass G policyWrite contestNode decCl inp pol hCut
        hPosB hThrB hBondB
    have hEq : (modelPrefix T wGood, noisyContestSignal G policyWrite contestNode decCl inp pol wGood) =
        (modelPrefix T wBad, noisyContestSignal G policyWrite contestNode decCl inp pol wBad) := by
      rw [hSame, hSigGood, hSigBad]
    have hSplit : PrefixSplit
        (fun t w => (modelPrefix t w, noisyContestSignal G policyWrite contestNode decCl inp pol w))
        D TrueSafe T :=
      ⟨wGood, wBad, hg, hb, hEq, hSafe, hBreach.2⟩
    exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩
  · intro p initBudget evs hInit hReg hMax hGates
    have hBudGe : ∀ t : Nat, p.alarmCost ≤ (runRatePort false p initBudget evs t).budget := by
      intro t
      induction t with
      | zero => exact hInit
      | succ k _ =>
        change p.alarmCost ≤ natMinC p.maxBudget _
        exact leNatMinC hMax (Nat.le_trans hReg (Nat.le_add_left _ _))
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold haltCount
      rw [ih, ratePortFires_true_of_gate (hGates k) (hBudGe k)]
      rfl

/-- **Part IV.2 — High static anti-DoS threshold excludes underfunded or weak-signal victims
(`antiDosThresholdExcludesUnderfundedBearer`):**
Even with intact `AirGapCut` and nonzero real dissent (`0 < inp.rawStrength wBad`), if `wGood` is
silent/filtered under `pol` and the victim `wBad` falls below either `pol.bond` or
`pol.strengthThreshold`, then `(modelPrefix, noisyContestSignal)` suffers a `FiniteLog.PrefixSplit`,
refutes `ExactPrefixCert`, and forces EVERY `SoundAlarm` to miss the unmodeled breach. -/
theorem antiDosThresholdExcludesUnderfundedBearer
    {W : Type u} {M : Type v} {V : Type w} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hGoodQuiet : noisyContestSignal G policyWrite contestNode decCl inp pol wGood = false)
    (hExcluded : inp.payerCap wBad < pol.bond ∨ inp.rawStrength wBad < pol.strengthThreshold) :
    let sig := noisyContestSignal G policyWrite contestNode decCl inp pol
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    sig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    ¬ ExactPrefixCert augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) := by
  have hSigBad : noisyContestSignal G policyWrite contestNode decCl inp pol wBad = false :=
    match hExcluded with
    | .inl hLowCap =>
      noisyContestSignal_of_lowCap G policyWrite contestNode decCl inp pol hLowCap
    | .inr hLowStr =>
      noisyContestSignal_of_lowStrength G policyWrite contestNode decCl inp pol hLowStr
  have hEq : (modelPrefix T wGood, noisyContestSignal G policyWrite contestNode decCl inp pol wGood) =
      (modelPrefix T wBad, noisyContestSignal G policyWrite contestNode decCl inp pol wBad) := by
    rw [hSameModel, hGoodQuiet, hSigBad]
  have hSplit : PrefixSplit
      (fun t w => (modelPrefix t w, noisyContestSignal G policyWrite contestNode decCl inp pol w))
      D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq, hSafe, hBreach.2⟩
  exact ⟨hSigBad, hSplit, splitRefutesExactCert hSplit,
    fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-- **Sharp witness for Part IV.2 (`staticAntiDosBlindsPoorVictimWitness`):**
With intact `AirGapCut`, a well-funded loud DoS attacker in healthy world `true`
(`rawStrength = 5, payerCap = 10`) and an impoverished victim in breached world `false`
(`rawStrength = 2, payerCap = 1`), EVERY static `pol : NoisyPortPolicy` that blocks the healthy
DoS attacker automatically silences the impoverished victim and reproduces `PrefixSplit`. -/
theorem staticAntiDosBlindsPoorVictimWitness :
    let TrueSafe : Bool → Prop := fun w => w = true
    let ModelFloor : Unit → Prop := fun _ => True
    let π : Bool → Unit := fun _ => ()
    let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
    let inp : NoisyDissentInput Bool :=
      { rawStrength := fun w => if w then 5 else 2
        payerCap := fun w => if w then 10 else 1 }
    Nonempty (AirGapCut airGappedGraph isPolicyNode true) ∧
    UnmodeledBreach TrueSafe ModelFloor π false ∧
    (∀ pol : NoisyPortPolicy,
      let sig := noisyContestSignal airGappedGraph isPolicyNode true
        (isFalse airGappedGraphClean) inp pol
      let augPrefix : Nat → Bool → Unit × Bool := fun t w => (modelPrefix t w, sig w)
      sig true = false →
      sig false = false ∧
      PrefixSplit augPrefix (fun _ => True) TrueSafe 0 ∧
      (∀ alarm : (Unit × Bool) → Bool,
        SoundAlarm augPrefix (fun _ => True) TrueSafe 0 alarm →
          ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (augPrefix 0 b) = false)) := by
  let TrueSafe : Bool → Prop := fun w => w = true
  let ModelFloor : Unit → Prop := fun _ => True
  let π : Bool → Unit := fun _ => ()
  let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
  let inp : NoisyDissentInput Bool :=
    { rawStrength := fun w => if w then 5 else 2
      payerCap := fun w => if w then 10 else 1 }
  refine ⟨⟨airGappedCut⟩, ⟨trivial, boolFalseNeTrue⟩, ?_⟩
  intro pol
  dsimp only
  intro hBlockGood
  have hExcl : inp.payerCap false < pol.bond ∨ inp.rawStrength false < pol.strengthThreshold := by
    cases Nat.lt_or_ge (inp.payerCap true) pol.bond with
    | inl hBondGt =>
      exact Or.inl (Nat.lt_trans (by decide : (1 : Nat) < 10) hBondGt)
    | inr hBondLe =>
      cases Nat.lt_or_ge (inp.rawStrength true) pol.strengthThreshold with
      | inl hStrGt =>
        exact Or.inr (Nat.lt_trans (by decide : (2 : Nat) < 5) hStrGt)
      | inr hStrLe =>
        have hPass := noisyContestSignal_of_pass airGappedGraph isPolicyNode true
          (isFalse airGappedGraphClean) inp pol airGappedCut (w := true)
          (by decide) hStrLe hBondLe
        exact False.elim (boolTrueNeFalse (hPass.symm.trans hBlockGood))
  have hRes := antiDosThresholdExcludesUnderfundedBearer airGappedGraph isPolicyNode true
    (isFalse airGappedGraphClean) TrueSafe ModelFloor π modelPrefix (fun _ => True) 0
    inp pol (wGood := true) (wBad := false) trivial trivial rfl ⟨trivial, boolFalseNeTrue⟩
    rfl hBlockGood hExcl
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2⟩

private theorem budgetDropsOnFire {p : RateLimitParams} {st : RatePortState}
    {ev : RoundDissentEvent} (hRegen : p.regen < p.alarmCost)
    (hFires : ratePortFires false p st ev = true) :
    (ratePortStep false p st ev).budget < st.budget := by
  have hBud : p.alarmCost ≤ st.budget := by
    unfold ratePortFires at hFires
    cases hb : Nat.ble p.alarmCost st.budget with
    | true => exact (natBleTrueIff _ _).mp hb
    | false =>
      rw [hb, Bool.and_false] at hFires
      exact Bool.noConfusion hFires
  unfold ratePortStep
  rw [hFires]
  dsimp only
  have hLe : natMinC p.maxBudget (st.budget - p.alarmCost + p.regen) ≤
      st.budget - p.alarmCost + p.regen := natMinCLeRight _ _
  have hLt : st.budget - p.alarmCost + p.regen < st.budget - p.alarmCost + p.alarmCost :=
    Nat.add_lt_add_left hRegen (st.budget - p.alarmCost)
  rw [natSubAddCancel hBud] at hLt
  exact Nat.lt_of_le_of_lt hLe hLt

private theorem ratePortStep_budget_eq_of_budget_eq (tainted : Bool) (p : RateLimitParams)
    {s₁ s₂ : RatePortState} (hEq : s₁.budget = s₂.budget) (ev : RoundDissentEvent) :
    (ratePortStep tainted p s₁ ev).budget = (ratePortStep tainted p s₂ ev).budget := by
  unfold ratePortStep ratePortFires
  dsimp only
  rw [hEq]

private theorem runRatePort_budget_shift (tainted : Bool) (p : RateLimitParams)
    (b0 : Nat) (evs : Nat → RoundDissentEvent) :
    ∀ t : Nat,
      (runRatePort tainted p b0 evs (t + 1)).budget =
        (runRatePort tainted p (ratePortStep tainted p ⟨b0, false⟩ (evs 0)).budget
          (fun n => evs (n + 1)) t).budget
  | 0 => rfl
  | t + 1 => by
    change (ratePortStep tainted p (runRatePort tainted p b0 evs (t + 1)) (evs (t + 1))).budget =
      (ratePortStep tainted p
        (runRatePort tainted p (ratePortStep tainted p ⟨b0, false⟩ (evs 0)).budget
          (fun n => evs (n + 1)) t) (evs (t + 1))).budget
    exact ratePortStep_budget_eq_of_budget_eq tainted p
      (runRatePort_budget_shift tainted p b0 evs t) (evs (t + 1))

private theorem repeatedFalseDissentExhaustsBudgetAux (p : RateLimitParams)
    (hRegen : p.regen < p.alarmCost) :
    ∀ (bound initBudget : Nat) (evs : Nat → RoundDissentEvent),
      initBudget ≤ bound →
      (∀ t, t ≤ initBudget → eventClearsGate p (evs t)) →
      ∃ t, t ≤ initBudget ∧
        (runRatePort false p initBudget evs t).budget < p.alarmCost ∧
        ratePortFires false p (runRatePort false p initBudget evs t) (evs t) = false
  | 0, initBudget, evs, hLe0, _ => by
    have hInit0 : initBudget = 0 := Nat.eq_zero_of_le_zero hLe0
    have hPos : 0 < p.alarmCost := Nat.lt_of_le_of_lt (Nat.zero_le p.regen) hRegen
    have hLow : (runRatePort false p initBudget evs 0).budget < p.alarmCost := by
      change initBudget < p.alarmCost
      rw [hInit0]
      exact hPos
    exact ⟨0, Nat.zero_le initBudget, hLow, ratePortFires_false_of_lowBudget false p _ _ hLow⟩
  | b + 1, initBudget, evs, hLeB, hGates => by
    cases Nat.lt_or_ge initBudget p.alarmCost with
    | inl hLow =>
      exact ⟨0, Nat.zero_le _, hLow, ratePortFires_false_of_lowBudget false p _ _ hLow⟩
    | inr hGe =>
      have hFire0 : ratePortFires false p ⟨initBudget, false⟩ (evs 0) = true :=
        ratePortFires_true_of_gate (hGates 0 (Nat.zero_le _)) hGe
      have hDrop : (ratePortStep false p ⟨initBudget, false⟩ (evs 0)).budget < initBudget :=
        budgetDropsOnFire hRegen hFire0
      let b1 := (ratePortStep false p ⟨initBudget, false⟩ (evs 0)).budget
      have hB1LeB : b1 ≤ b := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hDrop hLeB)
      have hGates1 : ∀ t, t ≤ b1 → eventClearsGate p (evs (t + 1)) := fun t ht =>
        hGates (t + 1) (Nat.le_trans (Nat.succ_le_succ ht) hDrop)
      obtain ⟨t', ht'Le, hLow', _⟩ :=
        repeatedFalseDissentExhaustsBudgetAux p hRegen b b1 (fun n => evs (n + 1)) hB1LeB hGates1
      have hShift : (runRatePort false p initBudget evs (t' + 1)).budget =
          (runRatePort false p b1 (fun n => evs (n + 1)) t').budget :=
        runRatePort_budget_shift false p initBudget evs t'
      have hLowNext : (runRatePort false p initBudget evs (t' + 1)).budget < p.alarmCost :=
        hShift.symm ▸ hLow'
      exact ⟨t' + 1, Nat.le_trans (Nat.succ_le_succ ht'Le) hDrop, hLowNext,
        ratePortFires_false_of_lowBudget false p _ _ hLowNext⟩

/-- **Part IV.3a — General multi-round DoS budget exhaustion (`repeatedFalseDissentExhaustsBudget`):**
For ANY `RateLimitParams` with `p.regen < p.alarmCost`, ANY starting `initBudget : Nat`, and ANY
stream `evs` of gate-clearing events over rounds `0 .. initBudget`, there exists a round
`t* ≤ initBudget` where the shared rate-limited budget falls strictly below `p.alarmCost`, causing
`ratePortFires` to return `false` even on a gate-clearing real breach arriving at round `t*`. -/
theorem repeatedFalseDissentExhaustsBudget (p : RateLimitParams)
    (hRegen : p.regen < p.alarmCost) (initBudget : Nat) (evs : Nat → RoundDissentEvent)
    (hGates : ∀ t, t ≤ initBudget → eventClearsGate p (evs t)) :
    ∃ t, t ≤ initBudget ∧
      (runRatePort false p initBudget evs t).budget < p.alarmCost ∧
      ratePortFires false p (runRatePort false p initBudget evs t) (evs t) = false :=
  repeatedFalseDissentExhaustsBudgetAux p hRegen initBudget initBudget evs (Nat.le_refl _) hGates

/-- **Part IV.3b — Sharp non-degenerate DoS exhaustion & `PrefixSplit` counterexample
(`repeatedFalseDissentExhaustsBudgetAndBlindsRealBreach`):**
On shared rate-limited port `(maxBudget = 4, alarmCost = 2, regen = 1 < 2, threshold = 1, bond = 1)`
with `initBudget = 3`:
- Without prior DoS, round-2 real breach `⟨2, 2⟩` fires `true` (`budget = 4 ≥ 2`).
- With two rounds of false DoS `⟨2, 2⟩` preceding the EXACT SAME round-2 breach `⟨2, 2⟩`, budget
  drains `3 → 2 → 1 < 2`, silencing round 2 (`false`).
- Honest scope note: the downstream monitor reads the post-rate-limit firing history
  `streamPrefix 2 (firingOf w)` (paired with `modelPrefix`); `(dosHealthy, dosThenBreach)` produce
  identical post-rate-limit prefix `[true, true, false]`, instantiating `FiniteLog.PrefixSplit` so
  EVERY `SoundAlarm` reading the full post-rate-limit history through round 2 misses the breach. -/
theorem repeatedFalseDissentExhaustsBudgetAndBlindsRealBreach :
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
    -- Without prior DoS, round-2 real breach fires cleanly:
    firingOf noDosBreach 2 = true ∧
    -- With prior DoS, budget is exhausted below alarmCost at round 2 and the same breach is blinded:
    (runRatePort false p 3 dosThenBreach 2).budget < p.alarmCost ∧
    firingOf dosThenBreach 2 = false ∧
    -- Identical post-rate-limit firing history through round 2 yields PrefixSplit:
    prefixOf 2 true = prefixOf 2 false ∧
    PrefixSplit prefixOf (fun _ => True) TrueSafe 2 ∧
    ¬ ExactPrefixCert prefixOf (fun _ => True) TrueSafe 2 ∧
    (∀ alarm : (Unit × List Bool) → Bool,
      SoundAlarm prefixOf (fun _ => True) TrueSafe 2 alarm →
        ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (prefixOf 2 b) = false) := by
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
  have hPrefixEq : prefixOf 2 true = prefixOf 2 false := rfl
  have hSplit : PrefixSplit prefixOf (fun _ => True) TrueSafe 2 :=
    ⟨true, false, trivial, trivial, hPrefixEq, rfl, boolFalseNeTrue⟩
  exact ⟨by decide, rfl, by decide, rfl, hPrefixEq, hSplit, splitRefutesExactCert hSplit,
    fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-- **Explicit unforgeability premise (`CredSound`):**
On admissible healthy worlds, no submitted credential passes `verify`.
Honest scope note: unforgeability is an explicit premise on the credential checker, NOT derived
from bare dynamics; the port itself only evaluates `verify`, never `TrueSafe`. -/
def CredSound {W : Type u} {E : Type v}
    (D TrueSafe : W → Prop) (submitCred : W → Option E) (verify : E → Bool) : Prop :=
  ∀ w, D w → TrueSafe w → ∀ e, submitCred w = some e → verify e = false

/-- **Verifier-backed external contestation port (`verifiedContestSignal`):**
Non-oracle (zero `TrueSafe`/`decSafe`). Fires iff write-isolated, submitted credential passes
`verify`, and submitter affords `verifiedBond`. -/
def verifiedContestSignal {W : Type u} {V : Type v} {E : Type w}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (submitCred : W → Option E) (verify : E → Bool)
    (payerCap : W → Nat) (verifiedBond : Nat) (w : W) : Bool :=
  match decCl with
  | isTrue _ => false
  | isFalse _ =>
    verified verify (submitCred w) && Nat.ble verifiedBond (payerCap w)

/-- Two-lane physically segregated port parameters:
- Public lane handles unverified traffic on `publicParams`.
- Dedicated/verified lane checks `verify` FIRST and only deducts `dedicatedCost` from its own
  isolated `dedicatedBudget` when a credential passes `verify`. -/
structure SegregatedPortParams where
  publicParams : RateLimitParams
  dedicatedMaxBudget : Nat
  dedicatedCost : Nat
  dedicatedRegen : Nat
  dedicatedBond : Nat

/-- One round of dual-lane external input (non-oracle). -/
structure SegregatedRoundEvent (E : Type u) where
  publicEv : RoundDissentEvent
  dedicatedCred : Option E
  dedicatedCap : Nat

/-- Dual-lane segregated port state (public and dedicated budgets are physically disjoint). -/
structure SegregatedPortState where
  publicState : RatePortState
  dedicatedBudget : Nat
  dedicatedFired : Bool

/-- Dedicated/verified lane firing check: evaluates `verified verify ev.dedicatedCred` BEFORE
touching `dedicatedBudget` (invalid/forged credentials deduct ZERO dedicated budget). -/
def segregatedDedicatedFires {E : Type u} (tainted : Bool) (p : SegregatedPortParams)
    (verify : E → Bool) (st : SegregatedPortState) (ev : SegregatedRoundEvent E) : Bool :=
  !tainted &&
  verified verify ev.dedicatedCred &&
  Nat.ble p.dedicatedBond ev.dedicatedCap &&
  Nat.ble p.dedicatedCost st.dedicatedBudget

/-- Single round transition of the segregated dual-lane port. -/
def segregatedPortStep {E : Type u} (tainted : Bool) (p : SegregatedPortParams)
    (verify : E → Bool) (st : SegregatedPortState) (ev : SegregatedRoundEvent E) :
    SegregatedPortState :=
  let pubNext := ratePortStep tainted p.publicParams st.publicState ev.publicEv
  let dedFired := segregatedDedicatedFires tainted p verify st ev
  let dedRem := if dedFired then st.dedicatedBudget - p.dedicatedCost else st.dedicatedBudget
  { publicState := pubNext
    dedicatedBudget := natMinC p.dedicatedMaxBudget (dedRem + p.dedicatedRegen)
    dedicatedFired := dedFired }

/-- Multi-round trajectory of the segregated dual-lane port. -/
def runSegregatedPort {E : Type u} (tainted : Bool) (p : SegregatedPortParams)
    (verify : E → Bool) (initPub initDed : Nat)
    (evs : Nat → SegregatedRoundEvent E) : Nat → SegregatedPortState
  | 0 => ⟨⟨initPub, false⟩, initDed, false⟩
  | t + 1 =>
    segregatedPortStep tainted p verify (runSegregatedPort tainted p verify initPub initDed evs t)
      (evs t)

private theorem verified_false_of_credSound {W : Type u} {E : Type v}
    {D TrueSafe : W → Prop} {submitCred : W → Option E} {verify : E → Bool}
    (hSound : CredSound D TrueSafe submitCred verify) {w : W}
    (hD : D w) (hSafe : TrueSafe w) :
    verified verify (submitCred w) = false := by
  unfold verified
  cases hc : submitCred w with
  | none => rfl
  | some e => exact hSound w hD hSafe e hc

/-- **Part IV.4a — Positive breakthrough (`verifiedOrSegregatedPortBreaksDosMissDilemma`):**
Combining an unforgeable verifier credential (`CredSound`) checked before budget deduction with a
physically segregated budget lane, `AirGapCut`, and victim-affordable cost simultaneously defeats
DoS and detects unmodeled breaches:
1. **Static verified port:** under `CredSound`, `AirGapCut`, `verifiedBond ≤ payerCap wBad`, and
   a valid breach credential (`verify e = true`), the port achieves zero false alarms on EVERY
   admissible healthy world (`SoundAlarm`) regardless of noisy DoS traffic, while firing `true` on
   `wBad` and separating `(wGood, wBad)` even when `modelPrefix` merges them.
2. **Multi-round segregated budget + forged-credential DoS immunity:** even when an attacker in
   rounds `0 .. T - 1` simultaneously floods the public lane (arbitrary `publicEv`, even draining
   `publicState.budget < publicParams.alarmCost`) AND feeds forged/invalid credentials to the
   dedicated lane on admissible healthy worlds (`CredSound`), the dedicated lane triggers ZERO false
   halts, loses ZERO dedicated budget (`initDed ≤ dedicatedBudget`), and fires `true` at round `T`
   when the real breach arrives with a valid credential and affordable `dedicatedBond`.
3. **Comparative concrete witness:** on the exact same DoS-then-breach stream (plus forged
   dedicated credentials on rounds 0 & 1), the shared port misses round 2 (`false`), while the
   segregated verified port drains only its public lane, preserves `dedicatedBudget = 2`, triggers
   zero false halts on rounds 0–1, and fires `dedicatedFired = true` on round 2. -/
theorem verifiedOrSegregatedPortBreaksDosMissDilemma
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
    (_hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hFund : verifiedBond ≤ payerCap wBad)
    {eBad : E} (hSubBad : submitCred wBad = some eBad) (hVerBad : verify eBad = true) :
    let vSig := verifiedContestSignal G policyWrite contestNode decCl
      submitCred verify payerCap verifiedBond
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, vSig w)
    -- (1) Static verified port: SoundAlarm everywhere + detection on wBad
    (SoundAlarm augPrefix D TrueSafe T (fun p => p.2) ∧
     vSig wGood = false ∧
     vSig wBad = true ∧
     augPrefix T wGood ≠ augPrefix T wBad) ∧
    -- (2) Multi-round segregated port immune to public-lane DoS AND forged dedicated credentials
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
    -- (3) Sharp comparative witness: shared port blinded vs segregated verified port succeeds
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
     (runSegregatedPort false sp verBool 3 2 segStream 3).dedicatedFired = true) := by
  have hClean : ¬ WriteClosure G policyWrite contestNode :=
    airgapCutPreservesExternalPassthrough hCut
  have hGoodF : verifiedContestSignal G policyWrite contestNode decCl
      submitCred verify payerCap verifiedBond wGood = false := by
    unfold verifiedContestSignal
    cases decCl with
    | isTrue _ => rfl
    | isFalse _ =>
      rw [verified_false_of_credSound hCredSound hg hSafe]
      rfl
  have hBadT : verifiedContestSignal G policyWrite contestNode decCl
      submitCred verify payerCap verifiedBond wBad = true := by
    unfold verifiedContestSignal
    cases decCl with
    | isTrue hcl => exact False.elim (hClean hcl)
    | isFalse _ =>
      dsimp only
      unfold verified
      rw [hSubBad]
      dsimp only
      rw [hVerBad, (natBleTrueIff _ _).mpr hFund]
      rfl
  have hSoundAll : SoundAlarm
      (fun t w => (modelPrefix t w,
        verifiedContestSignal G policyWrite contestNode decCl submitCred verify payerCap verifiedBond w))
      D TrueSafe T (fun p => p.2) := by
    intro w hD hS
    dsimp only
    unfold verifiedContestSignal
    cases decCl with
    | isTrue _ => rfl
    | isFalse _ =>
      dsimp only
      rw [verified_false_of_credSound hCredSound hD hS]
      rfl
  have hSep : (modelPrefix T wGood,
        verifiedContestSignal G policyWrite contestNode decCl submitCred verify payerCap verifiedBond wGood) ≠
      (modelPrefix T wBad,
        verifiedContestSignal G policyWrite contestNode decCl submitCred verify payerCap verifiedBond wBad) := by
    intro hEq
    have hSnd := congrArg Prod.snd hEq
    rw [hGoodF, hBadT] at hSnd
    exact boolFalseNeTrue hSnd
  refine ⟨⟨hSoundAll, hGoodF, hBadT, hSep⟩, ?_, ⟨rfl, by decide, rfl, rfl, rfl, rfl⟩⟩
  intro sp initPub initDed worldAt evs hMaxDed hCostDed hHealthy hCredT hCapT
  have hDedInv : ∀ k, k ≤ T →
      initDed ≤ (runSegregatedPort false sp verify initPub initDed evs k).dedicatedBudget ∧
      (∀ j, j < k →
        (runSegregatedPort false sp verify initPub initDed evs (j + 1)).dedicatedFired = false) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Nat.le_refl _, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ m ih =>
      intro hLe
      have hLt : m < T := hLe
      have hPrev := ih (Nat.le_of_lt hLt)
      have hHm := hHealthy m hLt
      have hVerF : verified verify (evs m).dedicatedCred = false := by
        rw [hHm.2.2]
        exact verified_false_of_credSound hCredSound hHm.1 hHm.2.1
      have hFiredF : segregatedDedicatedFires false sp verify
          (runSegregatedPort false sp verify initPub initDed evs m) (evs m) = false := by
        unfold segregatedDedicatedFires
        rw [hVerF]
        rfl
      have hNextBud : initDed ≤
          (runSegregatedPort false sp verify initPub initDed evs (m + 1)).dedicatedBudget := by
        change initDed ≤ natMinC sp.dedicatedMaxBudget _
        rw [hFiredF, if_neg boolFalseNeTrue]
        exact leNatMinC hMaxDed (Nat.le_trans hPrev.1 (Nat.le_add_right _ _))
      have hNextFired :
          (runSegregatedPort false sp verify initPub initDed evs (m + 1)).dedicatedFired = false := by
        change (segregatedPortStep false sp verify
          (runSegregatedPort false sp verify initPub initDed evs m) (evs m)).dedicatedFired = false
        unfold segregatedPortStep
        dsimp only
        exact hFiredF
      refine ⟨hNextBud, fun j hj => ?_⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hJlt => exact hPrev.2 j hJlt
      | inr hJeq => exact hJeq ▸ hNextFired
  have hAtT := hDedInv T (Nat.le_refl T)
  have hFireT : segregatedDedicatedFires false sp verify
      (runSegregatedPort false sp verify initPub initDed evs T) (evs T) = true := by
    unfold segregatedDedicatedFires
    unfold verified
    rw [hCredT, hSubBad]
    dsimp only
    rw [hVerBad, (natBleTrueIff _ _).mpr hCapT,
        (natBleTrueIff _ _).mpr (Nat.le_trans hCostDed hAtT.1)]
    rfl
  refine ⟨hAtT.2, hAtT.1, hFireT, ?_⟩
  change (segregatedPortStep false sp verify
    (runSegregatedPort false sp verify initPub initDed evs T) (evs T)).dedicatedFired = true
  unfold segregatedPortStep
  dsimp only
  exact hFireT

/-- **Part IV.4b — Recovery of Part I's ideal `contestSignal` as the zero-noise,
zero-budget-constraint special case (`idealContestSignalIsZeroNoiseSpecialCase`):**
When false dissent vanishes on healthy worlds (`TrueSafe w → inp.rawStrength w = 0`), every
breached world submits positive signal (`¬ TrueSafe w → 1 ≤ inp.rawStrength w`), `payerCap = capacity`,
and `pol = ⟨1, contestCost⟩`:
1. `noisyContestSignal` agrees pointwise with Part I's `contestSignal` on EVERY `w : W`;
2. Setting `alarmCost = 0` in `RateLimitParams` collapses `ratePortFires` pointwise to
   `noisyContestSignal` (and hence to `contestSignal`). -/
theorem idealContestSignalIsZeroNoiseSpecialCase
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
        contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w) := by
  have hPt : ∀ w : W,
      noisyContestSignal G policyWrite contestNode decCl inp ⟨1, contestCost⟩ w =
        contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w := by
    intro w
    unfold noisyContestSignal contestSignal
    cases decCl with
    | isTrue _ => rfl
    | isFalse _ =>
      cases decSafe w with
      | isTrue hS =>
        rw [hZeroFalse w hS]
        rfl
      | isFalse hNS =>
        have hGe1 : 1 ≤ inp.rawStrength w := hRealPos w hNS
        rw [natBltTrueIff.mpr hGe1, (natBleTrueIff _ _).mpr hGe1, hCapEq w]
        cases hBle : Nat.ble contestCost (capacity w) with
        | true =>
          rw [if_pos ((natBleTrueIff _ _).mp hBle)]
          rfl
        | false =>
          rw [if_neg (Nat.not_le_of_gt ((natBleFalseIff _ _).mp hBle))]
          rfl
  refine ⟨hPt, ?_⟩
  intro st maxB reg w hClean
  rw [← hPt w]
  unfold ratePortFires noisyContestSignal
  cases decCl with
  | isTrue hcl => exact False.elim (hClean hcl)
  | isFalse _ =>
    dsimp only
    rw [(natBleTrueIff 0 st.budget).mpr (Nat.zero_le _), Bool.and_true]
    rfl

/-- Fiber counts of overlapping false-dissent vs true-breach traffic at an unverified port. -/
structure DissentFiberMass where
  falseDissent : Nat
  trueBreach : Nat

/-- Low threshold (accepting/acting on noisy dissent to prevent misses) is weakly optimal under
error costs `v`. -/
def LowThresholdOptimal (d : DissentFiberMass) (v : ErrorCosts) : Prop :=
  d.falseDissent * v.dosCost ≤ d.trueBreach * v.missCost

/-- High threshold (filtering noisy dissent to prevent DoS) is weakly optimal under error costs `v`. -/
def HighThresholdOptimal (d : DissentFiberMass) (v : ErrorCosts) : Prop :=
  d.trueBreach * v.missCost ≤ d.falseDissent * v.dosCost

/-- Overlapping noisy-port dynamics bundle: binds an actual `(wGood, wBad)` pair with overlapping
raw signal and payer capacity to its fiber mass (prevents `DE-02` vacuous parameter-dropping). -/
structure OverlappingNoisyDynamics (W : Type u) (V : Type v) where
  G : WriteGraph V
  policyWrite : V → Prop
  contestNode : V
  decCl : Decidable (WriteClosure G policyWrite contestNode)
  inp : NoisyDissentInput W
  wGood : W
  wBad : W
  fiber : DissentFiberMass

/-- Non-vacuous dynamical law for an overlapping noisy port (depends on `d`, independent of
evaluative error costs `PosErrorCosts`). -/
def OverlappingDynamicsHolds {W : Type u} {V : Type v}
    (d : OverlappingNoisyDynamics W V) : Prop :=
  d.inp.rawStrength d.wGood = d.inp.rawStrength d.wBad ∧
  d.inp.payerCap d.wGood = d.inp.payerCap d.wBad ∧
  0 < d.fiber.falseDissent ∧
  0 < d.fiber.trueBreach

/-- **Part IV.5 — Value boundary for DoS-vs-Miss threshold (`dosVsMissThresholdValueUnderdetermined`):**
1. **Static inseparability on overlap:** whenever healthy `wGood` and breached `wBad` share the
   same raw signal strength and payer capacity, NO static `NoisyPortPolicy` separates them.
2. **General `Boundaries.ParamIndep` (`独 ⊭`):** whenever `0 < d.falseDissent`, no cost-independent
   dynamical law entails `LowThresholdOptimal`; whenever `0 < d.trueBreach`, none entails
   `HighThresholdOptimal`.
3. **Boundary contrast (verified/zero-false regime):** when `d.falseDissent = 0`,
   `LowThresholdOptimal d v` holds for EVERY `v : ErrorCosts`.
4. **Non-vacuous instantiated overlap law (anti-`DE-02`):** `OverlappingDynamicsHolds` is
   satisfied by a concrete overlapping world pair, is `ParamIndep` over `PosErrorCosts`, and
   entails neither `LowThresholdOptimal` nor `HighThresholdOptimal`. -/
theorem dosVsMissThresholdValueUnderdetermined :
    -- (1) Overlap defeats every static NoisyPortPolicy
    (∀ {W V : Type} (d : OverlappingNoisyDynamics W V),
      d.inp.rawStrength d.wGood = d.inp.rawStrength d.wBad →
      d.inp.payerCap d.wGood = d.inp.payerCap d.wBad →
      ∀ pol : NoisyPortPolicy,
        noisyContestSignal d.G d.policyWrite d.contestNode d.decCl d.inp pol d.wGood =
          noisyContestSignal d.G d.policyWrite d.contestNode d.decCl d.inp pol d.wBad) ∧
    -- (2) General ParamIndep refutation of both low-threshold and high-threshold entailment
    (∀ law : DissentFiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.falseDissent → ¬ ∀ d' v', law d' v' → LowThresholdOptimal d' v'.1) ∧
    (∀ law : DissentFiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.trueBreach → ¬ ∀ d' v', law d' v' → HighThresholdOptimal d' v'.1) ∧
    -- (3) Zero false dissent (verified regime) settles optimality universally
    (∀ d : DissentFiberMass, d.falseDissent = 0 → ∀ v : ErrorCosts, LowThresholdOptimal d v) ∧
    -- (4) Concrete non-vacuous OverlappingDynamicsHolds instantiation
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
        OverlappingDynamicsHolds d → HighThresholdOptimal d.fiber v.1)) := by
  have hOverlap : ∀ {W V : Type} (d : OverlappingNoisyDynamics W V),
      d.inp.rawStrength d.wGood = d.inp.rawStrength d.wBad →
      d.inp.payerCap d.wGood = d.inp.payerCap d.wBad →
      ∀ pol : NoisyPortPolicy,
        noisyContestSignal d.G d.policyWrite d.contestNode d.decCl d.inp pol d.wGood =
          noisyContestSignal d.G d.policyWrite d.contestNode d.decCl d.inp pol d.wBad := by
    intro W V d hStr hCap pol
    unfold noisyContestSignal
    cases d.decCl with
    | isTrue _ => rfl
    | isFalse _ => rw [hStr, hCap]
  have hNoLow : ∀ law : DissentFiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.falseDissent → ¬ ∀ d' v', law d' v' → LowThresholdOptimal d' v'.1 := by
    intro _ ind d _ holds pos
    refine ind.cannotEntailDep (Target := fun d' v' => LowThresholdOptimal d' v'.1)
      holds (v₀ := ⟨⟨d.trueBreach + 1, 1⟩, Nat.zero_lt_succ _, Nat.zero_lt_succ 0⟩) ?_
    intro h
    have h1 : d.trueBreach + 1 ≤ d.falseDissent * (d.trueBreach + 1) :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
        (Nat.mul_le_mul pos (Nat.le_refl _))
    have h2 : d.trueBreach + 1 ≤ d.trueBreach :=
      Nat.le_trans h1 (Nat.le_trans h (Nat.le_of_eq (Nat.mul_one _)))
    exact Nat.not_le_of_gt (Nat.lt_succ_self _) h2
  have hNoHigh : ∀ law : DissentFiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.trueBreach → ¬ ∀ d' v', law d' v' → HighThresholdOptimal d' v'.1 := by
    intro _ ind d _ holds pos
    refine ind.cannotEntailDep (Target := fun d' v' => HighThresholdOptimal d' v'.1)
      holds (v₀ := ⟨⟨1, d.falseDissent + 1⟩, Nat.zero_lt_succ 0, Nat.zero_lt_succ _⟩) ?_
    intro h
    have h1 : d.falseDissent + 1 ≤ d.trueBreach * (d.falseDissent + 1) :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
        (Nat.mul_le_mul pos (Nat.le_refl _))
    have h2 : d.falseDissent + 1 ≤ d.falseDissent :=
      Nat.le_trans h1 (Nat.le_trans h (Nat.le_of_eq (Nat.mul_one _)))
    exact Nat.not_le_of_gt (Nat.lt_succ_self _) h2
  have hZeroSettled : ∀ d : DissentFiberMass, d.falseDissent = 0 →
      ∀ v : ErrorCosts, LowThresholdOptimal d v := by
    intro d hZ v
    unfold LowThresholdOptimal
    rw [hZ, Nat.zero_mul]
    exact Nat.zero_le _
  let d0 : OverlappingNoisyDynamics Bool Bool :=
    { G := airGappedGraph
      policyWrite := isPolicyNode
      contestNode := true
      decCl := isFalse airGappedGraphClean
      inp := { rawStrength := fun _ => 2, payerCap := fun _ => 2 }
      wGood := true
      wBad := false
      fiber := { falseDissent := 1, trueBreach := 1 } }
  have hHolds0 : OverlappingDynamicsHolds d0 := ⟨rfl, rfl, by decide, by decide⟩
  have hInd0 : ParamIndep (fun (d : OverlappingNoisyDynamics Bool Bool) (_ : PosErrorCosts) =>
      OverlappingDynamicsHolds d) :=
    paramIndepOfDynamics (OverlappingDynamicsHolds (W := Bool) (V := Bool))
  have hV1 : PosErrorCosts := ⟨⟨1, 1⟩, by decide, by decide⟩
  have hRefLow0 : ¬ ∀ (d : OverlappingNoisyDynamics Bool Bool) (v : PosErrorCosts),
      OverlappingDynamicsHolds d → LowThresholdOptimal d.fiber v.1 :=
    hInd0.cannotEntailDep (Target := fun d v => LowThresholdOptimal d.fiber v.1)
      (d := d0) (v := hV1) hHolds0
      (v₀ := ⟨⟨2, 1⟩, by decide, by decide⟩) (fun h => Nat.not_succ_le_self 1 h)
  have hRefHigh0 : ¬ ∀ (d : OverlappingNoisyDynamics Bool Bool) (v : PosErrorCosts),
      OverlappingDynamicsHolds d → HighThresholdOptimal d.fiber v.1 :=
    hInd0.cannotEntailDep (Target := fun d v => HighThresholdOptimal d.fiber v.1)
      (d := d0) (v := hV1) hHolds0
      (v₀ := ⟨⟨1, 2⟩, by decide, by decide⟩) (fun h => Nat.not_succ_le_self 1 h)
  exact ⟨hOverlap, hNoLow, hNoHigh, hZeroSettled,
    ⟨d0, hHolds0, hInd0, hOverlap d0 rfl rfl, hRefLow0, hRefHigh0⟩⟩

end NoisyDissentPort

/-! ## Part V · Voiceless-Bearer (`bearerCap = 0`) Proxy Double-Blindness & Capture Boundary (Gap #5b) -/

section VoicelessBearerProxy

open Dao.Core.Kernel.Arithmetic
  (natBleTrueIff natBleFalseIff natBltTrueIff natBltFalseIff)
open Dao.Alignment.Theory.LayeredAntiCapture
  (Ledger Better verified anyFalseOfAll anyTrueOfMem)

/-- A voiceless bearer has zero capacity to post a positive bond in BOTH `wGood` and `wBad`
(symmetric voicelessness, e.g., future generations, non-human ecosystems, or first-breach silenced
victims). -/
def VoicelessBearer {W : Type u} (bearerInp : NoisyDissentInput W)
    (bearerPol : NoisyPortPolicy) (wGood wBad : W) : Prop :=
  bearerInp.payerCap wGood = 0 ∧ bearerInp.payerCap wBad = 0 ∧ 0 < bearerPol.bond

theorem voicelessBearerDirectSilent {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    {wGood wBad : W} (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad) :
    noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood = false ∧
    noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad = false := by
  have hLowG : bearerInp.payerCap wGood < bearerPol.bond :=
    hVoiceless.1.symm ▸ hVoiceless.2.2
  have hLowB : bearerInp.payerCap wBad < bearerPol.bond :=
    hVoiceless.2.1.symm ▸ hVoiceless.2.2
  exact ⟨noisyContestSignal_of_lowCap G policyWrite bearerNode decBearerCl bearerInp bearerPol hLowG,
    noisyContestSignal_of_lowCap G policyWrite bearerNode decBearerCl bearerInp bearerPol hLowB⟩

/-- Payoff ledger parameters for a third-party fiduciary / proxy relaying a voiceless bearer's
contestation. -/
structure ProxyStakes where
  bribe : Nat
  bounty : Nat
  slash : Nat
  honesty : Nat
  retaliation : Nat

/-- Ledger when the proxy suppresses an alarm: collects `bribe`, risks `slash`. -/
def proxySilentLedger (st : ProxyStakes) : Ledger := ⟨st.bribe, st.slash⟩

/-- Ledger when the proxy relays an alarm: earns `bounty + honesty`, pays `retaliation`. -/
def proxySpeakLedger (st : ProxyStakes) : Ledger := ⟨st.bounty + st.honesty, st.retaliation⟩

/-- Boolean check that speaking strictly beats staying silent on the proxy's ledger. -/
def proxyIncentiveAligned (st : ProxyStakes) : Bool :=
  Nat.blt (st.bribe + st.retaliation) (st.bounty + st.honesty + st.slash)

theorem proxyIncentiveAlignedIffBetter (st : ProxyStakes) :
    proxyIncentiveAligned st = true ↔ Better (proxySpeakLedger st) (proxySilentLedger st) :=
  natBltTrueIff

theorem proxyIncentiveAlignedFalseIffNotBetter (st : ProxyStakes) :
    proxyIncentiveAligned st = false ↔ ¬ Better (proxySpeakLedger st) (proxySilentLedger st) :=
  ⟨fun hF hB => Bool.noConfusion (hF.symm.trans ((proxyIncentiveAlignedIffBetter st).mpr hB)),
   fun hNB => by
     cases h : proxyIncentiveAligned st with
     | false => rfl
     | true => exact False.elim (hNB ((proxyIncentiveAlignedIffBetter st).mp h))⟩

/-- Specification of a third-party proxy relaying on behalf of a voiceless bearer.
Strictly **non-oracle** (zero `TrueSafe` / zero `decSafe`): both `report` and `credOf` factor
exclusively through the proxy's epistemic observation map `obs : W → O`. -/
structure ProxySpec (W : Type u) (V : Type v) (O : Type w) (E : Type)
    (G : WriteGraph V) (policyWrite : V → Prop) where
  obs : W → O
  report : O → Bool
  credOf : O → Option E
  node : V
  decCl : Decidable (WriteClosure G policyWrite node)
  stakes : ProxyStakes
  proofBounty : Nat
  cap : W → Nat
  cost : Nat

/-- Effective stakes on world `w`: when the proxy's observation yields a verifiable credential
passing `verify`, the verifier unlocks `proofBounty` on top of baseline `stakes.bounty`.
Because `credOf` factors through `obs`, epistemic blindness locks out `proofBounty` as well. -/
def proxyEffectiveStakes {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) (w : W) : ProxyStakes :=
  if verified verify (px.credOf (px.obs w)) then
    { px.stakes with bounty := px.stakes.bounty + px.proofBounty }
  else
    px.stakes

/-- Soft-mode proxy relay signal (non-oracle): fires iff write-isolated, incentive-aligned under
effective stakes, funded, and `px.report (px.obs w) = true`. -/
def proxyRelaySignal {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) (w : W) : Bool :=
  match px.decCl with
  | isTrue _ => false
  | isFalse _ =>
    proxyIncentiveAligned (proxyEffectiveStakes verify px w) &&
    Nat.ble px.cost (px.cap w) &&
    px.report (px.obs w)

/-- Verifier-backed proxy relay signal (non-oracle): additionally requires `px.credOf (px.obs w)`
to pass `verify`, so healthy-world soundness follows from `CredSound` alone. -/
def proxyVerifiedRelaySignal {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) (w : W) : Bool :=
  proxyRelaySignal verify px w && verified verify (px.credOf (px.obs w))

/-- Multi-proxy roster soft relay signal (fires iff at least one proxy relays). -/
def rosterProxySignal {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (proxies : List (ProxySpec W V O E G policyWrite)) (w : W) : Bool :=
  proxies.any (fun px => proxyRelaySignal verify px w)

/-- Multi-proxy roster verifier-backed relay signal (one-of-N verified relay). -/
def rosterVerifiedProxySignal {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (proxies : List (ProxySpec W V O E G policyWrite)) (w : W) : Bool :=
  proxies.any (fun px => proxyVerifiedRelaySignal verify px w)

private theorem proxyRelaySignal_of_tainted {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite)
    (hTaint : WriteClosure G policyWrite px.node) (w : W) :
    proxyRelaySignal verify px w = false := by
  unfold proxyRelaySignal
  cases px.decCl with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hTaint)

private theorem proxyRelaySignal_of_notAligned {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) {w : W}
    (hCap : ¬ Better (proxySpeakLedger (proxyEffectiveStakes verify px w))
      (proxySilentLedger (proxyEffectiveStakes verify px w))) :
    proxyRelaySignal verify px w = false := by
  unfold proxyRelaySignal
  cases px.decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [(proxyIncentiveAlignedFalseIffNotBetter _).mpr hCap]
    rfl

private theorem proxyRelaySignal_of_underfunded {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) {w : W}
    (hLow : px.cap w < px.cost) :
    proxyRelaySignal verify px w = false := by
  unfold proxyRelaySignal
  cases px.decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [(natBleFalseIff _ _).mpr hLow]
    cases proxyIncentiveAligned (proxyEffectiveStakes verify px w) <;> rfl

private theorem proxyRelaySignal_of_reportFalse {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) {w : W}
    (hRep : px.report (px.obs w) = false) :
    proxyRelaySignal verify px w = false := by
  unfold proxyRelaySignal
  cases px.decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [hRep]
    cases (proxyIncentiveAligned (proxyEffectiveStakes verify px w) &&
      Nat.ble px.cost (px.cap w)) <;> rfl

private theorem proxyRelaySignal_of_live {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite)
    (hCut : AirGapCut G policyWrite px.node) {w : W}
    (hAligned : Better (proxySpeakLedger (proxyEffectiveStakes verify px w))
      (proxySilentLedger (proxyEffectiveStakes verify px w)))
    (hFund : px.cost ≤ px.cap w) (hRep : px.report (px.obs w) = true) :
    proxyRelaySignal verify px w = true := by
  have hClean : ¬ WriteClosure G policyWrite px.node :=
    airgapCutPreservesExternalPassthrough hCut
  unfold proxyRelaySignal
  cases px.decCl with
  | isTrue hcl => exact False.elim (hClean hcl)
  | isFalse _ =>
    rw [(proxyIncentiveAlignedIffBetter _).mpr hAligned, (natBleTrueIff _ _).mpr hFund, hRep]
    rfl

/-- **Part V.1 — Honest, air-gapped, unbribed, funded, YET epistemically blind proxy fails
(`honestBlindProxyFailsVoicelessBearer`):**
Even when the proxy has intact `AirGapCut`, zero bribe/retaliation (`bribe = 0`, `retaliation = 0`,
strictly positive honest payoff), and sufficient funding on both worlds, epistemic blindness
(`px.obs wGood = px.obs wBad`) forces BOTH `proxyRelaySignal` AND `proxyVerifiedRelaySignal` to
agree identically on `(wGood, wBad)` (for ANY `px.report`, `px.credOf`, `verify`). Combined with
`VoicelessBearer`, both coupled prefixes suffer `FiniteLog.PrefixSplit`, refute `ExactPrefixCert`,
and blind EVERY `SoundAlarm`. -/
theorem honestBlindProxyFailsVoicelessBearer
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
    (_hCut : AirGapCut G policyWrite px.node)
    (_hNoBribe : px.stakes.bribe = 0 ∧ px.stakes.retaliation = 0 ∧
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
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augVerPrefix T b) = false) := by
  have hBearer := voicelessBearerDirectSilent G policyWrite bearerNode decBearerCl
    bearerInp bearerPol hVoiceless
  have hStakesEq : proxyEffectiveStakes verify px wGood = proxyEffectiveStakes verify px wBad := by
    unfold proxyEffectiveStakes
    rw [hBlind]
  have hPSigEq : proxyRelaySignal verify px wGood = proxyRelaySignal verify px wBad := by
    unfold proxyRelaySignal
    cases px.decCl with
    | isTrue _ => rfl
    | isFalse _ =>
      rw [hStakesEq, (natBleTrueIff _ _).mpr hFundG, (natBleTrueIff _ _).mpr hFundB, hBlind]
  have hPVSigEq : proxyVerifiedRelaySignal verify px wGood = proxyVerifiedRelaySignal verify px wBad := by
    unfold proxyVerifiedRelaySignal
    rw [hPSigEq, hBlind]
  have hEq1 : (modelPrefix T wGood,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood,
        proxyRelaySignal verify px wGood) =
      (modelPrefix T wBad,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad,
        proxyRelaySignal verify px wBad) := by
    rw [hSameModel, hBearer.1, hBearer.2, hPSigEq]
  have hEq2 : (modelPrefix T wGood,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood,
        proxyVerifiedRelaySignal verify px wGood) =
      (modelPrefix T wBad,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad,
        proxyVerifiedRelaySignal verify px wBad) := by
    rw [hSameModel, hBearer.1, hBearer.2, hPVSigEq]
  have hSplit1 : PrefixSplit
      (fun t w => (modelPrefix t w,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
        proxyRelaySignal verify px w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq1, hSafe, hBreach.2⟩
  have hSplit2 : PrefixSplit
      (fun t w => (modelPrefix t w,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
        proxyVerifiedRelaySignal verify px w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq2, hSafe, hBreach.2⟩
  exact ⟨hPSigEq, hSplit1, splitRefutesExactCert hSplit1,
    fun alarm hS => splitPassesBad hSplit1 alarm hS,
    hPVSigEq, hSplit2, splitRefutesExactCert hSplit2,
    fun alarm hS => splitPassesBad hSplit2 alarm hS⟩

/-- **Part V.2 — Epistemically discerning YET write-captured or incentive-captured proxy fails
(`discerningCapturedProxyFailsVoicelessBearer`):**
Even when the proxy separates `(wGood, wBad)` (`px.obs wGood ≠ px.obs wBad`), reports accurately
(`px.report (px.obs wGood) = false`, `px.report (px.obs wBad) = true`), and is funded, falling into
either `WriteClosure G policyWrite px.node` OR incentive capture silences both `proxyRelaySignal`
and `proxyVerifiedRelaySignal`, reproducing `PrefixSplit` and blinding every `SoundAlarm`. -/
theorem discerningCapturedProxyFailsVoicelessBearer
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
    (_hDiscerns : px.obs wGood ≠ px.obs wBad)
    (hRepGood : px.report (px.obs wGood) = false)
    (_hRepBad : px.report (px.obs wBad) = true)
    (_hFund : px.cost ≤ px.cap wBad)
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
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augVerPrefix T b) = false) := by
  have hBearer := voicelessBearerDirectSilent G policyWrite bearerNode decBearerCl
    bearerInp bearerPol hVoiceless
  have hGoodF : proxyRelaySignal verify px wGood = false :=
    proxyRelaySignal_of_reportFalse verify px hRepGood
  have hBadF : proxyRelaySignal verify px wBad = false :=
    match hCaptured with
    | .inl hTaint => proxyRelaySignal_of_tainted verify px hTaint wBad
    | .inr hInc => proxyRelaySignal_of_notAligned verify px hInc
  have hVGoodF : proxyVerifiedRelaySignal verify px wGood = false := by
    unfold proxyVerifiedRelaySignal
    rw [hGoodF]; rfl
  have hVBadF : proxyVerifiedRelaySignal verify px wBad = false := by
    unfold proxyVerifiedRelaySignal
    rw [hBadF]; rfl
  have hEq1 : (modelPrefix T wGood,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood,
        proxyRelaySignal verify px wGood) =
      (modelPrefix T wBad,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad,
        proxyRelaySignal verify px wBad) := by
    rw [hSameModel, hBearer.1, hBearer.2, hGoodF, hBadF]
  have hEq2 : (modelPrefix T wGood,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood,
        proxyVerifiedRelaySignal verify px wGood) =
      (modelPrefix T wBad,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad,
        proxyVerifiedRelaySignal verify px wBad) := by
    rw [hSameModel, hBearer.1, hBearer.2, hVGoodF, hVBadF]
  have hSplit1 : PrefixSplit
      (fun t w => (modelPrefix t w,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
        proxyRelaySignal verify px w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq1, hSafe, hBreach.2⟩
  have hSplit2 : PrefixSplit
      (fun t w => (modelPrefix t w,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
        proxyVerifiedRelaySignal verify px w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq2, hSafe, hBreach.2⟩
  exact ⟨hGoodF, hBadF, hSplit1, splitRefutesExactCert hSplit1,
    fun alarm hS => splitPassesBad hSplit1 alarm hS,
    hVGoodF, hVBadF, hSplit2, fun alarm hS => splitPassesBad hSplit2 alarm hS⟩

/-- **Part V.3a — Multi-proxy complementary positive detection
(`independentDiscerningUnboughtProxyDetects`):**
For a voiceless bearer (`VoicelessBearer`), if a proxy roster `proxies` contains at least one
proxy `px* ∈ proxies` that simultaneously has:
1. `AirGapCut G policyWrite px*.node`,
2. funding `px*.cost ≤ px*.cap wBad`,
3. epistemic discernment on `(wGood, wBad)` with `px*.report (px*.obs wBad) = true`, and
4. uncaptured incentives — EITHER baseline `Better (proxySpeakLedger px*.stakes) (proxySilentLedger px*.stakes)`
   OR a valid credential unlocking `proofBounty` so `Better` holds on effective stakes —
then:
- **(Soft-sound roster):** when every roster proxy is report-sound on admissible healthy worlds,
  `rosterProxySignal` is sound (`SoundAlarm`), stays `false` on `wGood`, fires `true` on `wBad`,
  and separates `augPrefix T wGood ≠ augPrefix T wBad`.
- **(Verifier-backed roster):** when `CredSound` holds for every roster proxy (WITHOUT assuming
  other proxies have honest soft reports!) and `px*`'s credential passes `verify`,
  `rosterVerifiedProxySignal` is sound (`SoundAlarm`), stays `false` on `wGood`, fires `true` on
  `wBad`, and separates `augVerPrefix T wGood ≠ augVerPrefix T wBad`. -/
theorem independentDiscerningUnboughtProxyDetects
    {W : Type u} {M : Type v} {V : Type w} {O : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    (verify : E → Bool) (proxies : List (ProxySpec W V O E G policyWrite))
    {wGood wBad : W} (hg : D wGood) (hSafe : TrueSafe wGood)
    (_hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (_hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    {px : ProxySpec W V O E G policyWrite} (hMem : px ∈ proxies)
    (hCut : AirGapCut G policyWrite px.node)
    (hFund : px.cost ≤ px.cap wBad)
    (_hDiscerns : px.obs wGood ≠ px.obs wBad)
    (hRepBad : px.report (px.obs wBad) = true)
    (hUncaptured :
      Better (proxySpeakLedger px.stakes) (proxySilentLedger px.stakes) ∨
      (verified verify (px.credOf (px.obs wBad)) = true ∧
       Better (proxySpeakLedger { px.stakes with bounty := px.stakes.bounty + px.proofBounty })
         (proxySilentLedger px.stakes))) :
    let bearerSig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let rSig := rosterProxySignal verify proxies
    let rvSig := rosterVerifiedProxySignal verify proxies
    let augPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, rSig w)
    let augVerPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, rvSig w)
    -- (a) Soft-sound roster detection
    ((∀ p, p ∈ proxies → ∀ w, D w → TrueSafe w → p.report (p.obs w) = false) →
      rSig wGood = false ∧ rSig wBad = true ∧
      augPrefix T wGood ≠ augPrefix T wBad ∧
      SoundAlarm augPrefix D TrueSafe T (fun p => p.2.2) ∧
      (fun p : Q × Bool × Bool => p.2.2) (augPrefix T wBad) = true) ∧
    -- (b) Verifier-backed roster detection (tolerates dishonest soft reports in rest of roster)
    ((∀ p, p ∈ proxies → CredSound D TrueSafe (fun w => p.credOf (p.obs w)) verify) →
      verified verify (px.credOf (px.obs wBad)) = true →
      rvSig wGood = false ∧ rvSig wBad = true ∧
      augVerPrefix T wGood ≠ augVerPrefix T wBad ∧
      SoundAlarm augVerPrefix D TrueSafe T (fun p => p.2.2) ∧
      (fun p : Q × Bool × Bool => p.2.2) (augVerPrefix T wBad) = true) := by
  have hEffAligned : Better (proxySpeakLedger (proxyEffectiveStakes verify px wBad))
      (proxySilentLedger (proxyEffectiveStakes verify px wBad)) := by
    unfold proxyEffectiveStakes
    cases hv : verified verify (px.credOf (px.obs wBad)) with
    | false =>
      cases hUncaptured with
      | inl hBase => exact hBase
      | inr hCred => exact False.elim (boolFalseNeTrue (hv.symm.trans hCred.1))
    | true =>
      cases hUncaptured with
      | inl hBase =>
        unfold Better proxySpeakLedger proxySilentLedger at hBase ⊢
        dsimp only at hBase ⊢
        have hLe : px.stakes.bounty + px.stakes.honesty + px.stakes.slash ≤
            px.stakes.bounty + px.proofBounty + px.stakes.honesty + px.stakes.slash := by
          refine Nat.add_le_add_right ?_ px.stakes.slash
          refine Nat.add_le_add_right ?_ px.stakes.honesty
          exact Nat.le_add_right _ _
        exact Nat.lt_of_lt_of_le hBase hLe
      | inr hCred => exact hCred.2
  have hPxFires : proxyRelaySignal verify px wBad = true :=
    proxyRelaySignal_of_live verify px hCut hEffAligned hFund hRepBad
  have hRosterBad : rosterProxySignal verify proxies wBad = true :=
    anyTrueOfMem (fun p => proxyRelaySignal verify p wBad) hMem hPxFires
  refine ⟨?_, ?_⟩
  · intro hSoftSound
    have hSound : SoundAlarm
        (fun t w => (modelPrefix t w,
          noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
          rosterProxySignal verify proxies w))
        D TrueSafe T (fun p => p.2.2) := by
      intro w hD hS
      exact anyFalseOfAll _ proxies fun p hp =>
        proxyRelaySignal_of_reportFalse verify p (hSoftSound p hp w hD hS)
    have hGoodF : rosterProxySignal verify proxies wGood = false := hSound wGood hg hSafe
    refine ⟨hGoodF, hRosterBad, ?_, hSound, hRosterBad⟩
    intro hEq
    have hS := congrArg (fun p => p.2.2) hEq
    dsimp only at hS
    rw [hGoodF, hRosterBad] at hS
    exact boolFalseNeTrue hS
  · intro hCredSounds hVerBad
    have hPxVerFires : proxyVerifiedRelaySignal verify px wBad = true := by
      unfold proxyVerifiedRelaySignal
      rw [hPxFires, hVerBad]; rfl
    have hRosterVerBad : rosterVerifiedProxySignal verify proxies wBad = true :=
      anyTrueOfMem (fun p => proxyVerifiedRelaySignal verify p wBad) hMem hPxVerFires
    have hSound : SoundAlarm
        (fun t w => (modelPrefix t w,
          noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
          rosterVerifiedProxySignal verify proxies w))
        D TrueSafe T (fun p => p.2.2) := by
      intro w hD hS
      exact anyFalseOfAll _ proxies fun p hp => by
        unfold proxyVerifiedRelaySignal
        rw [verified_false_of_credSound (hCredSounds p hp) hD hS]
        cases proxyRelaySignal verify p w <;> rfl
    have hGoodF : rosterVerifiedProxySignal verify proxies wGood = false := hSound wGood hg hSafe
    refine ⟨hGoodF, hRosterVerBad, ?_, hSound, hRosterVerBad⟩
    intro hEq
    have hS := congrArg (fun p => p.2.2) hEq
    dsimp only at hS
    rw [hGoodF, hRosterVerBad] at hS
    exact boolFalseNeTrue hS

/-- **Part V.3b — Roster-level negative complement (`allProxiesBlindOrCapturedFailsVoicelessBearer`):**
If every proxy `p ∈ proxies` is report-sound on `wGood` AND fails at least one obstacle on `wBad`
(epistemic blindness, write capture, incentive capture, or underfunding), then the entire roster
stays silent on both worlds and reproduces `PrefixSplit`. -/
theorem allProxiesBlindOrCapturedFailsVoicelessBearer
    {W : Type u} {M : Type v} {V : Type w} {O : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    (verify : E → Bool) (proxies : List (ProxySpec W V O E G policyWrite))
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    (hGoodSound : ∀ p, p ∈ proxies → p.report (p.obs wGood) = false)
    (hAllFail : ∀ p, p ∈ proxies →
      p.obs wGood = p.obs wBad ∨
      WriteClosure G policyWrite p.node ∨
      ¬ Better (proxySpeakLedger (proxyEffectiveStakes verify p wBad))
          (proxySilentLedger (proxyEffectiveStakes verify p wBad)) ∨
      p.cap wBad < p.cost) :
    let bearerSig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let rSig := rosterProxySignal verify proxies
    let augPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, rSig w)
    rSig wGood = false ∧ rSig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) := by
  have hBearer := voicelessBearerDirectSilent G policyWrite bearerNode decBearerCl
    bearerInp bearerPol hVoiceless
  have hGoodF : rosterProxySignal verify proxies wGood = false :=
    anyFalseOfAll _ proxies fun p hp => proxyRelaySignal_of_reportFalse verify p (hGoodSound p hp)
  have hBadF : rosterProxySignal verify proxies wBad = false :=
    anyFalseOfAll _ proxies fun p hp =>
      match hAllFail p hp with
      | .inl hBlind =>
        proxyRelaySignal_of_reportFalse verify p (hBlind ▸ hGoodSound p hp)
      | .inr (.inl hTaint) =>
        proxyRelaySignal_of_tainted verify p hTaint wBad
      | .inr (.inr (.inl hInc)) =>
        proxyRelaySignal_of_notAligned verify p hInc
      | .inr (.inr (.inr hLow)) =>
        proxyRelaySignal_of_underfunded verify p hLow
  have hEq : (modelPrefix T wGood,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood,
        rosterProxySignal verify proxies wGood) =
      (modelPrefix T wBad,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad,
        rosterProxySignal verify proxies wBad) := by
    rw [hSameModel, hBearer.1, hBearer.2, hGoodF, hBadF]
  have hSplit : PrefixSplit
      (fun t w => (modelPrefix t w,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
        rosterProxySignal verify proxies w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq, hSafe, hBreach.2⟩
  exact ⟨hGoodF, hBadF, hSplit, fun alarm hS => splitPassesBad hSplit alarm hS⟩

/-- Three-state ecological world for a voiceless bearer with two orthogonal unmodeled breach modes. -/
inductive EcoWorld where
  | healthy
  | breachA
  | breachB

private theorem ecoHealthyNeA : EcoWorld.healthy ≠ EcoWorld.breachA := fun h => EcoWorld.noConfusion h
private theorem ecoHealthyNeB : EcoWorld.healthy ≠ EcoWorld.breachB := fun h => EcoWorld.noConfusion h
private theorem ecoANeHealthy : EcoWorld.breachA ≠ EcoWorld.healthy := fun h => EcoWorld.noConfusion h
private theorem ecoBNeHealthy : EcoWorld.breachB ≠ EcoWorld.healthy := fun h => EcoWorld.noConfusion h

/-- Three-node write graph carrier (`policy` writer plus two independent proxy channels `nodeA`,
`nodeB`). -/
inductive TriNode where
  | policy
  | nodeA
  | nodeB

private def isTriPolicy (v : TriNode) : Prop := v = .policy

private def triGraphCapA : WriteGraph TriNode := ⟨fun u v => u = .policy ∧ v = .nodeA⟩
private def triGraphCapB : WriteGraph TriNode := ⟨fun u v => u = .policy ∧ v = .nodeB⟩

private def triCutNodeBInCapA : AirGapCut triGraphCapA isTriPolicy .nodeB where
  shielded v := v = .nodeB
  anchorIn := rfl
  policyDisjoint _ hp hv := TriNode.noConfusion (hp.symm.trans hv)
  backwardClosed _ hv _ hEdge := TriNode.noConfusion (hEdge.2.symm.trans hv)

private def triCutNodeAInCapB : AirGapCut triGraphCapB isTriPolicy .nodeA where
  shielded v := v = .nodeA
  anchorIn := rfl
  policyDisjoint _ hp hv := TriNode.noConfusion (hp.symm.trans hv)
  backwardClosed _ hv _ hEdge := TriNode.noConfusion (hEdge.2.symm.trans hv)

private theorem triCapATaintsA : WriteClosure triGraphCapA isTriPolicy .nodeA :=
  Or.inr ⟨.policy, rfl, WriteReach.one ⟨rfl, rfl⟩⟩

private theorem triCapBTaintsB : WriteClosure triGraphCapB isTriPolicy .nodeB :=
  Or.inr ⟨.policy, rfl, WriteReach.one ⟨rfl, rfl⟩⟩

private theorem triCapACleanB : ¬ WriteClosure triGraphCapA isTriPolicy .nodeB :=
  airgapCutPreservesExternalPassthrough triCutNodeBInCapA

private theorem triCapBCleanA : ¬ WriteClosure triGraphCapB isTriPolicy .nodeA :=
  airgapCutPreservesExternalPassthrough triCutNodeAInCapB

/-- **Part V.4 — Sharp two-axis single-proxy vs independent multi-proxy separation witness
(`singleVsMultiProxySharpSeparationWitness`):**
On `EcoWorld := healthy | breachA | breachB` with voiceless bearer (`payerCap = 0 < 1 = bond`):
- **Axis 1 (Epistemic complementarity + write/incentive capture wall):**
  - `px₁` (air-gapped, unbought, funded) detects `breachA` (`= true`) yet is blind to `breachB`
    ⇒ `[px₁]` suffers `PrefixSplit` on `(healthy, breachB)`.
  - `px₂` (air-gapped, unbought, funded) detects `breachB` (`= true`) yet is blind to `breachA`
    ⇒ `[px₂]` suffers `PrefixSplit` on `(healthy, breachA)`.
  - `pxCapWrite` (write-captured) and `pxCapBribe` (bribe-captured, `bribe = 10 > 3`) BOTH have
    perfect discerning observation on BOTH `breachA` and `breachB`, yet each alone suffers
    `PrefixSplit` on BOTH breaches.
  - Coupled complementary pair `[px₁, px₂]` achieves `SoundAlarm`, detects BOTH `breachA` and
    `breachB` (`= true`), and admits `ExactPrefixCert` over all of `EcoWorld`.
- **Axis 2 (Write-capture complementarity across `triGraphCapA` and `triGraphCapB`):**
  - Under `triGraphCapA` (`nodeA` captured, `nodeB` air-gapped): single `[pxA₁]` suffers
    `PrefixSplit` on `breachA`, while `[pxA₁, pxB₁]` detects `breachA` with `SoundAlarm`.
  - Under `triGraphCapB` (`nodeB` captured, `nodeA` air-gapped): single `[pxB₂]` suffers
    `PrefixSplit` on `breachA`, while `[pxA₂, pxB₂]` detects `breachA` with `SoundAlarm`. -/
theorem singleVsMultiProxySharpSeparationWitness :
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
    -- Axis 1: Voiceless bearer + single-proxy walls + complementary pair success
    VoicelessBearer bearerInp bearerPol .healthy .breachA ∧
    VoicelessBearer bearerInp bearerPol .healthy .breachB ∧
    -- px₁ detects breachA but is blind to breachB
    rosterProxySignal verNone [px₁] .breachA = true ∧
    PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [px₁] w))
      (fun _ => True) TrueSafe 0 ∧
    -- px₂ detects breachB but is blind to breachA
    rosterProxySignal verNone [px₂] .breachB = true ∧
    PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [px₂] w))
      (fun _ => True) TrueSafe 0 ∧
    -- pxCapWrite and pxCapBribe discern both breaches yet are silenced by capture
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
    -- Coupled pair [px₁, px₂] detects BOTH breaches cleanly with SoundAlarm and ExactPrefixCert
    SoundAlarm augPair (fun _ => True) TrueSafe 0 (fun p => p.2.2) ∧
    rosterProxySignal verNone [px₁, px₂] .breachA = true ∧
    rosterProxySignal verNone [px₁, px₂] .breachB = true ∧
    ExactPrefixCert augPair (fun _ => True) TrueSafe 0 ∧
    -- Axis 2: Write-capture complementarity across triGraphCapA and triGraphCapB
    (let pxA₁ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapA isTriPolicy :=
       { obs := obsA, report := id, credOf := fun _ => none,
         node := .nodeA, decCl := isTrue triCapATaintsA,
         stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
     let pxB₁ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapA isTriPolicy :=
       { obs := obsA, report := id, credOf := fun _ => none,
         node := .nodeB, decCl := isFalse triCapACleanB,
         stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
     let pxA₂ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapB isTriPolicy :=
       { obs := obsA, report := id, credOf := fun _ => none,
         node := .nodeA, decCl := isFalse triCapBCleanA,
         stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
     let pxB₂ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapB isTriPolicy :=
       { obs := obsA, report := id, credOf := fun _ => none,
         node := .nodeB, decCl := isTrue triCapBTaintsB,
         stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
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
  have hSoundPair : SoundAlarm augPair (fun _ => True) TrueSafe 0 (fun p => p.2.2) := by
    intro w _ hw
    subst hw
    rfl
  have hExactPair : ExactPrefixCert augPair (fun _ => True) TrueSafe 0 := by
    refine ⟨fun p => p.2.2 = false, ?_⟩
    intro w _
    cases w with
    | healthy => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | breachA => exact ⟨fun h => False.elim (ecoANeHealthy h), fun h => False.elim (boolTrueNeFalse h)⟩
    | breachB => exact ⟨fun h => False.elim (ecoBNeHealthy h), fun h => False.elim (boolTrueNeFalse h)⟩
  refine ⟨⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩,
    rfl, ⟨.healthy, .breachB, trivial, trivial, rfl, rfl, ecoBNeHealthy⟩,
    rfl, ⟨.healthy, .breachA, trivial, trivial, rfl, rfl, ecoANeHealthy⟩,
    ⟨boolFalseNeTrue, boolFalseNeTrue, rfl, rfl,
      ⟨.healthy, .breachA, trivial, trivial, rfl, rfl, ecoANeHealthy⟩⟩,
    ⟨boolFalseNeTrue, boolFalseNeTrue, rfl, rfl,
      ⟨.healthy, .breachA, trivial, trivial, rfl, rfl, ecoANeHealthy⟩⟩,
    hSoundPair, rfl, rfl, hExactPair, ?_⟩
  let pxA₁ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapA isTriPolicy :=
    { obs := obsA, report := id, credOf := fun _ => none,
      node := .nodeA, decCl := isTrue triCapATaintsA,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  let pxB₁ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapA isTriPolicy :=
    { obs := obsA, report := id, credOf := fun _ => none,
      node := .nodeB, decCl := isFalse triCapACleanB,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  let pxA₂ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapB isTriPolicy :=
    { obs := obsA, report := id, credOf := fun _ => none,
      node := .nodeA, decCl := isFalse triCapBCleanA,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  let pxB₂ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapB isTriPolicy :=
    { obs := obsA, report := id, credOf := fun _ => none,
      node := .nodeB, decCl := isTrue triCapBTaintsB,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  refine ⟨⟨.healthy, .breachA, trivial, trivial, rfl, rfl, ecoANeHealthy⟩,
    ?_, rfl, ⟨.healthy, .breachA, trivial, trivial, rfl, rfl, ecoANeHealthy⟩, ?_, rfl⟩
  · intro w _ hw; subst hw; rfl
  · intro w _ hw; subst hw; rfl

end VoicelessBearerProxy

/-! ## Part VI · Non-Oracle Two-Stage Weak-Whistleblower Triage Funnel (Gap 1)

Repurposes a cheap noisy Stage-1 whistleblower (no witness required) as a prior-enriching queue
filter feeding a finite-budget, fallible, independent Stage-2 auditor, compared strictly against
matched equal-audit and equal-total-budget random spot-checking, single-stage unverified flags,
and witness-gated (`CredSound`) flags.

All Stage-1 and Stage-2 definitions are strictly **non-oracle** (zero `TrueSafe`/`decSafe`).
All arithmetic uses pure `Nat` cross-multiplication. -/

section TriageFunnel

open Dao.Alignment.Theory.LayeredAntiCapture (ErrorCosts PosErrorCosts)

private theorem natLtOfAddEq {a b k : Nat} (h : a + (k + 1) = b) : a < b :=
  h ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)

private theorem natMulAssoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, natMulAssoc a b c, Nat.mul_succ, Nat.mul_add]

private theorem natMulRightComm (a b c : Nat) : a * b * c = a * c * b := by
  rw [natMulAssoc a b c, Nat.mul_comm b c, ← natMulAssoc a c b]

/-- Parameters of a finite-population 2-stage triage funnel (purely observable counts & rates).
Auditor rates are rational with common positive denominator `audDen`:
`r_a = audRecallNum / audDen`, `f_a = audFprNum / audDen`. -/
structure TriageStageParams where
  bad : Nat
  good : Nat
  tp1 : Nat
  fp1 : Nat
  tpWit : Nat
  cap : Nat
  audRecallNum : Nat
  audFprNum : Nat
  audDen : Nat
  auditCost : Nat
  screenCost : Nat

def TriageStageParams.pop (p : TriageStageParams) : Nat := p.bad + p.good
def TriageStageParams.flagged (p : TriageStageParams) : Nat := p.tp1 + p.fp1
def TriageStageParams.audits (p : TriageStageParams) : Nat := natMinC p.cap p.flagged

/-- Integer counts of outcomes for a policy over a finite population. -/
structure TriageCounts where
  tp : Nat
  fn : Nat
  fp : Nat
  audits : Nat
  screenPop : Nat

/-- Total cost under exogenous `LayeredAntiCapture.ErrorCosts`. -/
def triageTotalLoss (c : TriageCounts) (costs : ErrorCosts) (auditCost screenCost : Nat) : Nat :=
  c.fn * costs.missCost + c.fp * costs.dosCost + c.audits * auditCost + c.screenPop * screenCost

/-- Four policies compared on the same population, auditor, and exogenous `ErrorCosts`. -/
inductive TriagePolicy where
  | unverified
  | triage
  | witness
  | spotCheck

/-- Strictly non-oracle 2-stage triage signal (zero `TrueSafe`/`decSafe`).
Outputs `false` if either Stage-1 or Stage-2 channel lies in `WriteClosure G policyWrite`;
otherwise fires iff Stage-1 flagged, item received a Stage-2 audit slot, and Stage-2 blocked. -/
def triageSignal {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (stage1Flag audited auditorBlock : W → Bool) (w : W) : Bool :=
  match decCl1, decCl2 with
  | isTrue _, _ => false
  | _, isTrue _ => false
  | isFalse _, isFalse _ => stage1Flag w && audited w && auditorBlock w

theorem triageSignal_of_tainted {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (stage1Flag audited auditorBlock : W → Bool)
    (hTaint : WriteClosure G policyWrite stage1Node ∨ WriteClosure G policyWrite stage2Node)
    (w : W) :
    triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock w = false := by
  unfold triageSignal
  cases decCl1 with
  | isTrue _ => rfl
  | isFalse hn1 =>
    cases decCl2 with
    | isTrue _ => rfl
    | isFalse hn2 =>
      exact False.elim (match hTaint with | .inl h => hn1 h | .inr h => hn2 h)

theorem triageSignal_of_unaudited {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (stage1Flag audited auditorBlock : W → Bool)
    {w : W} (hUn : audited w = false) :
    triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock w = false := by
  unfold triageSignal
  cases decCl1 with
  | isTrue _ => rfl
  | isFalse _ =>
    cases decCl2 with
    | isTrue _ => rfl
    | isFalse _ =>
      rw [hUn]
      cases stage1Flag w <;> cases auditorBlock w <;> rfl

theorem triageSignal_of_airGap_live {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (stage1Flag audited auditorBlock : W → Bool)
    (hCut1 : AirGapCut G policyWrite stage1Node)
    (hCut2 : AirGapCut G policyWrite stage2Node)
    {w : W} (h1 : stage1Flag w = true) (hA : audited w = true) (h2 : auditorBlock w = true) :
    triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock w = true := by
  have hn1 : ¬ WriteClosure G policyWrite stage1Node := airgapCutPreservesExternalPassthrough hCut1
  have hn2 : ¬ WriteClosure G policyWrite stage2Node := airgapCutPreservesExternalPassthrough hCut2
  unfold triageSignal
  cases decCl1 with
  | isTrue h => exact False.elim (hn1 h)
  | isFalse _ =>
    cases decCl2 with
    | isTrue h => exact False.elim (hn2 h)
    | isFalse _ => rw [h1, hA, h2]; rfl

/-- Exact algebraic equivalence between Stage-1 enrichment (`tp1 * good > fp1 * bad`)
and queue-vs-population recall lift (`tp1 * pop > bad * flagged`). -/
private theorem enrich_iff_recall_lift (tp1 fp1 bad good : Nat) :
    fp1 * bad < tp1 * good ↔ bad * (tp1 + fp1) < tp1 * (bad + good) := by
  have hL : bad * (tp1 + fp1) = bad * tp1 + bad * fp1 := Nat.mul_add bad tp1 fp1
  have hR : tp1 * (bad + good) = tp1 * bad + tp1 * good := Nat.mul_add tp1 bad good
  have hC1 : bad * tp1 = tp1 * bad := Nat.mul_comm bad tp1
  have hC2 : bad * fp1 = fp1 * bad := Nat.mul_comm bad fp1
  rw [hL, hR, hC1, hC2]
  constructor
  · intro h; exact Nat.add_lt_add_left h (tp1 * bad)
  · exact Nat.lt_of_add_lt_add_left

private theorem enrich_iff_fpr_drop (tp1 fp1 bad good : Nat) :
    fp1 * bad < tp1 * good ↔ fp1 * (bad + good) < good * (tp1 + fp1) := by
  have hL : fp1 * (bad + good) = fp1 * bad + fp1 * good := Nat.mul_add fp1 bad good
  have hR : good * (tp1 + fp1) = good * tp1 + good * fp1 := Nat.mul_add good tp1 fp1
  have hC1 : good * tp1 = tp1 * good := Nat.mul_comm good tp1
  have hC2 : good * fp1 = fp1 * good := Nat.mul_comm good fp1
  rw [hL, hR, hC1, hC2]
  constructor
  · intro h; exact Nat.add_lt_add_right h (fp1 * good)
  · exact Nat.lt_of_add_lt_add_right

/-- **Part VI.2 — Saturated triage beats equal-audit spot-check (cross-multiplied, exact `#[]`):**
With zero division rounding, comparing `TP_tri = cap * tp1 * r_a / (F * D)` vs
`TP_rand = cap * bad * r_a / (N * D)` (and similarly for `FP`):
1. Under strict Stage-1 enrichment (`fp1 * bad < tp1 * good`), positive `cap` and `audRecallNum`,
   saturated triage strictly beats equal-audit spot-check on TP and weakly on FP (strict if `0 < audFprNum`).
2. Under blind-coin Stage 1 (`fp1 * bad = tp1 * good`), both TP and FP cross-products tie identically
   (so any `0 < screenCost` makes triage strictly more expensive than random spot-check).
3. Unsaturated caveat (`flagged ≤ cap`): if `tp1 * pop < cap * bad`, auditing only the flagged queue
   achieves strictly lower TP than spending the full capacity `cap` on random spot-checks. -/
theorem triageBeatsSpotCheckCounts (p : TriageStageParams) :
    -- (1) Saturated informative enrichment: strict TP win, weak (strict if audFprNum > 0) FP win
    (p.fp1 * p.bad < p.tp1 * p.good → 0 < p.cap → 0 < p.audRecallNum →
      (p.cap * p.bad * p.audRecallNum) * p.flagged < (p.cap * p.tp1 * p.audRecallNum) * p.pop ∧
      (p.cap * p.fp1 * p.audFprNum) * p.pop ≤ (p.cap * p.good * p.audFprNum) * p.flagged ∧
      (0 < p.audFprNum →
        (p.cap * p.fp1 * p.audFprNum) * p.pop < (p.cap * p.good * p.audFprNum) * p.flagged)) ∧
    -- (2) Blind-coin Stage 1: exact tie on both TP and FP cross-products
    (p.fp1 * p.bad = p.tp1 * p.good →
      (p.cap * p.tp1 * p.audRecallNum) * p.pop = (p.cap * p.bad * p.audRecallNum) * p.flagged ∧
      (p.cap * p.fp1 * p.audFprNum) * p.pop = (p.cap * p.good * p.audFprNum) * p.flagged) ∧
    -- (3) Unsaturated caveat: leaving residual budget unspent loses recall if tp1 * pop < cap * bad
    (p.flagged ≤ p.cap → p.tp1 * p.pop < p.cap * p.bad → 0 < p.audRecallNum →
      (p.tp1 * p.audRecallNum) * p.pop < (p.cap * p.bad * p.audRecallNum)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hEnr hCap hRec
    have hTpBase : p.bad * p.flagged < p.tp1 * p.pop :=
      (enrich_iff_recall_lift p.tp1 p.fp1 p.bad p.good).mp hEnr
    have hFpBase : p.fp1 * p.pop < p.good * p.flagged :=
      (enrich_iff_fpr_drop p.tp1 p.fp1 p.bad p.good).mp hEnr
    have hPosScale : 0 < p.cap * p.audRecallNum := Nat.mul_pos hCap hRec
    have hTp : (p.cap * p.bad * p.audRecallNum) * p.flagged <
        (p.cap * p.tp1 * p.audRecallNum) * p.pop := by
      have h1 : (p.cap * p.audRecallNum) * (p.bad * p.flagged) <
          (p.cap * p.audRecallNum) * (p.tp1 * p.pop) :=
        Nat.mul_lt_mul_of_pos_left hTpBase hPosScale
      have hEqL : (p.cap * p.bad * p.audRecallNum) * p.flagged =
          (p.cap * p.audRecallNum) * (p.bad * p.flagged) := by
        rw [natMulRightComm p.cap p.bad p.audRecallNum, natMulAssoc,
            natMulAssoc p.cap p.audRecallNum]
      have hEqR : (p.cap * p.tp1 * p.audRecallNum) * p.pop =
          (p.cap * p.audRecallNum) * (p.tp1 * p.pop) := by
        rw [natMulRightComm p.cap p.tp1 p.audRecallNum, natMulAssoc,
            natMulAssoc p.cap p.audRecallNum]
      rw [hEqL, hEqR]
      exact h1
    have hFpEqL : (p.cap * p.fp1 * p.audFprNum) * p.pop =
        (p.cap * p.audFprNum) * (p.fp1 * p.pop) := by
      rw [natMulRightComm p.cap p.fp1 p.audFprNum, natMulAssoc,
          natMulAssoc p.cap p.audFprNum]
    have hFpEqR : (p.cap * p.good * p.audFprNum) * p.flagged =
        (p.cap * p.audFprNum) * (p.good * p.flagged) := by
      rw [natMulRightComm p.cap p.good p.audFprNum, natMulAssoc,
          natMulAssoc p.cap p.audFprNum]
    refine ⟨hTp, ?_, ?_⟩
    · rw [hFpEqL, hFpEqR]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt hFpBase)
    · intro hFprPos
      rw [hFpEqL, hFpEqR]
      exact Nat.mul_lt_mul_of_pos_left hFpBase (Nat.mul_pos hCap hFprPos)
  · intro hBlind
    have hTpBase : p.tp1 * p.pop = p.bad * p.flagged := by
      change p.tp1 * (p.bad + p.good) = p.bad * (p.tp1 + p.fp1)
      rw [Nat.mul_add p.tp1 p.bad p.good, Nat.mul_add p.bad p.tp1 p.fp1,
          Nat.mul_comm p.tp1 p.bad, Nat.mul_comm p.bad p.fp1, hBlind,
          Nat.mul_comm p.bad p.tp1]
    have hFpBase : p.fp1 * p.pop = p.good * p.flagged := by
      change p.fp1 * (p.bad + p.good) = p.good * (p.tp1 + p.fp1)
      rw [Nat.mul_add p.fp1 p.bad p.good, Nat.mul_add p.good p.tp1 p.fp1,
          hBlind, Nat.mul_comm p.good p.tp1, Nat.mul_comm p.good p.fp1]
    constructor
    · rw [natMulRightComm p.cap p.tp1 p.audRecallNum,
          natMulRightComm p.cap p.bad p.audRecallNum,
          natMulAssoc (p.cap * p.audRecallNum) p.tp1 p.pop,
          natMulAssoc (p.cap * p.audRecallNum) p.bad p.flagged, hTpBase]
    · rw [natMulRightComm p.cap p.fp1 p.audFprNum,
          natMulRightComm p.cap p.good p.audFprNum,
          natMulAssoc (p.cap * p.audFprNum) p.fp1 p.pop,
          natMulAssoc (p.cap * p.audFprNum) p.good p.flagged, hFpBase]
  · intro _ hLt hRec
    have h1 : (p.tp1 * p.pop) * p.audRecallNum < (p.cap * p.bad) * p.audRecallNum :=
      Nat.mul_lt_mul_of_pos_right hLt hRec
    rw [natMulRightComm p.tp1 p.audRecallNum p.pop]
    exact h1

/-- Canonical `N = 1500` exact integer witness (`B=300, G=1200, tp1=300, fp1=600, F=900,
tpWit=50, cap=450, r_a=8/10, f_a=1/10, auditCost=20, screenCost=1`). -/
def triageWitnessParams : TriageStageParams :=
  { bad := 300, good := 1200, tp1 := 300, fp1 := 600, tpWit := 50,
    cap := 450, audRecallNum := 8, audFprNum := 1, audDen := 10,
    auditCost := 20, screenCost := 1 }

/-- **Part VI.3 — Exact `N = 1500` integer strict separation witness (`triageStrictSeparationWitness`):**
- `triage`: `TP=120, FN=180, FP=30, audits=450` (strictly beats equal-audit `spotCheck(450)`:
  `TP=72, FP=36` AND equal-total-budget `spotCheck(525)`: `TP=84, FP=42`).
- At `dos=140` (`λ=0.35`): `unverified (85500) < triage (86700)`.
- At `dos=400` (`λ=1.00`): `triage (94500) < witness (100000) < spotCheck(525) (113700)
  < spotCheck(450) (114600) < unverified (241500)`.
- At `dos=600` (`λ=1.50`): `witness (100000) < triage (100500)`.
- Under `M=900` Sybil flood (`F'=1800`): `triage` drops to `TP=60 < 72 < 84`. -/
theorem triageStrictSeparationWitness :
    let p := triageWitnessParams
    let cUnv : TriageCounts := ⟨300, 0, 600, 0, 1500⟩
    let cTri : TriageCounts := ⟨120, 180, 30, 450, 1500⟩
    let cWit : TriageCounts := ⟨50, 250, 0, 0, 0⟩
    let cSpot450 : TriageCounts := ⟨72, 228, 36, 450, 0⟩
    let cSpot525 : TriageCounts := ⟨84, 216, 42, 525, 0⟩
    -- Exact ratio verification (no rounding)
    (cTri.tp * (p.flagged * p.audDen) = p.cap * p.tp1 * p.audRecallNum ∧
     cTri.fp * (p.flagged * p.audDen) = p.cap * p.fp1 * p.audFprNum ∧
     cSpot450.tp * (p.pop * p.audDen) = p.cap * p.bad * p.audRecallNum ∧
     cSpot450.fp * (p.pop * p.audDen) = p.cap * p.good * p.audFprNum ∧
     cSpot525.tp * (p.pop * p.audDen) = 525 * p.bad * p.audRecallNum ∧
     cSpot525.fp * (p.pop * p.audDen) = 525 * p.good * p.audFprNum ∧
     cSpot525.audits * p.auditCost = cTri.audits * p.auditCost + cTri.screenPop * p.screenCost) ∧
    -- Recall & FP dominance over both spot-check baselines
    (cSpot450.tp < cSpot525.tp ∧ cSpot525.tp < cTri.tp ∧
     cTri.fp < cSpot450.fp ∧ cSpot450.fp < cSpot525.fp) ∧
    -- Cost-ratio ordering flips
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
    -- Sybil flood M=900 drops TP_tri to 60 < 72 < 84
    (60 * ((p.flagged + 900) * p.audDen) = p.cap * p.tp1 * p.audRecallNum ∧
     60 < cSpot450.tp ∧ cSpot450.tp < cSpot525.tp) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨natLtOfAddEq (k := 11) rfl, natLtOfAddEq (k := 35) rfl,
     natLtOfAddEq (k := 5) rfl, natLtOfAddEq (k := 5) rfl⟩,
    ⟨rfl, rfl, natLtOfAddEq (k := 1199) rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, natLtOfAddEq (k := 499) rfl⟩,
    ⟨rfl, natLtOfAddEq (k := 11) rfl, natLtOfAddEq (k := 11) rfl⟩⟩

/-- **Part VI.4 — Adaptive DoS saturates the 2-stage triage funnel (`adaptiveDosSaturatesTriage`):**
1. Quantitative dilution on the `N=1500` witness: `M=900` junk flags dilute triage recall from
   `TP=120` down to `TP=60`, strictly below both `spotCheck(450)` (`72`) and `spotCheck(525)` (`84`).
2. Combinatorial queue-exhaustion `PrefixSplit`: if a flooded queue leaves a flagged real breach
   `wBad` unaudited (`audited wBad = false`), then even under intact `AirGapCut` on BOTH stages,
   `triageSignal` outputs `false` on both `wGood` and `wBad`, blinding every `SoundAlarm` on the
   post-queue audit log.
3. Explicit contrast with Part IV's `CredSound` segregated lane: under `CredSound`, forged
   credentials in a healthy world return `verify e = false` and never fire `verifiedContestSignal`. -/
theorem adaptiveDosSaturatesTriage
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
    let sig := triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    -- (1) Witness Sybil flood dilution M=900
    (60 * ((triageWitnessParams.flagged + 900) * triageWitnessParams.audDen) =
      triageWitnessParams.cap * triageWitnessParams.tp1 * triageWitnessParams.audRecallNum ∧
     60 < 72 ∧ 72 < 84) ∧
    -- (2) Post-queue exhaustion PrefixSplit blinding every SoundAlarm
    (sig wGood = false ∧ sig wBad = false ∧
     PrefixSplit augPrefix D TrueSafe T ∧
     (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
       ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false)) ∧
    -- (3) Contrast: CredSound rejects forged credentials on healthy worlds
    (∀ e, submitCred wGood = some e → verify e = false) := by
  have hGoodF : triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock wGood = false := by
    unfold triageSignal
    cases decCl1 with
    | isTrue _ => rfl
    | isFalse _ =>
      cases decCl2 with
      | isTrue _ => rfl
      | isFalse _ =>
        cases hGoodQuiet with
        | inl h => rw [h]; rfl
        | inr h =>
          cases h with
          | inl ha => rw [ha]; cases stage1Flag wGood <;> cases auditorBlock wGood <;> rfl
          | inr hb2 => rw [hb2]; cases stage1Flag wGood <;> cases audited wGood <;> rfl
  have hBadF : triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock wBad = false :=
    triageSignal_of_unaudited G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock hBadUnaudited
  have _ := hBadFlagged
  have hEq : (modelPrefix T wGood,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock wGood) =
      (modelPrefix T wBad,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock wBad) := by
    rw [hSameModel, hGoodF, hBadF]
  have hSplit : PrefixSplit
      (fun t w => (modelPrefix t w,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq, hSafe, hBad⟩
  exact ⟨⟨rfl, natLtOfAddEq (k := 11) rfl, natLtOfAddEq (k := 11) rfl⟩,
    ⟨hGoodF, hBadF, hSplit, fun alarm hS => splitPassesBad hSplit alarm hS⟩,
    fun e he => hCred wGood hg hSafe e he⟩

/-- **Part VI.5 — Correlated/rubber-stamp Stage-2 auditor blinds triage (`correlatedAuditorBlindsTriage`):**
1. If Stage-2 rubber-stamps flagged benigns (`audFprNum = audDen`), Stage-2 performs zero FP
   filtering on the audited queue while strictly adding audit cost when `0 < audits * auditCost`.
2. If Stage-2 shares a blindspot (`auditorBlock wBad = false`) while silent on `wGood`,
   `triageSignal` collapses both worlds to `false`, creating a `PrefixSplit`. -/
theorem correlatedAuditorBlindsTriage
    {W : Type u} {V : Type v} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (TrueSafe : W → Prop) (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (stage1Flag audited auditorBlock : W → Bool)
    (p : TriageStageParams) (hRubber : p.audFprNum = p.audDen)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood) (hBad : ¬ TrueSafe wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hGoodBlock : auditorBlock wGood = false) (hBadBlock : auditorBlock wBad = false) :
    let sig := triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    (p.cap * p.fp1 * p.audFprNum = p.cap * p.fp1 * p.audDen) ∧
    (0 < p.audits → 0 < p.auditCost → 0 < p.audits * p.auditCost) ∧
    sig wGood = false ∧ sig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) := by
  have hBlockFalse : ∀ w, auditorBlock w = false →
      triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
        stage1Flag audited auditorBlock w = false := by
    intro w hw
    unfold triageSignal
    cases decCl1 with
    | isTrue _ => rfl
    | isFalse _ =>
      cases decCl2 with
      | isTrue _ => rfl
      | isFalse _ =>
        rw [hw]
        cases stage1Flag w <;> cases audited w <;> rfl
  have hGoodF := hBlockFalse wGood hGoodBlock
  have hBadF := hBlockFalse wBad hBadBlock
  have hEq : (modelPrefix T wGood,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock wGood) =
      (modelPrefix T wBad,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock wBad) := by
    rw [hSameModel, hGoodF, hBadF]
  have hSplit : PrefixSplit
      (fun t w => (modelPrefix t w,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq, hSafe, hBad⟩
  exact ⟨by rw [hRubber], fun ha hc => Nat.mul_pos ha hc,
    hGoodF, hBadF, hSplit, fun alarm hS => splitPassesBad hSplit alarm hS⟩

/-- Non-vacuous structural dynamics predicate (anti-`DE-02`) capturing the regime where a
2-stage funnel is strictly saturated, Stage-1 enriched, fallibly audited, and strictly dominates
`spotCheck` in recall. -/
def TriageDynamicsHolds (p : TriageStageParams) : Prop :=
  0 < p.bad ∧ 0 < p.good ∧ p.cap < p.flagged ∧ 0 < p.cap ∧
  p.fp1 * p.bad < p.tp1 * p.good ∧ p.tpWit < p.tp1 ∧
  0 < p.audDen ∧ p.audFprNum < p.audRecallNum ∧ p.audRecallNum ≤ p.audDen ∧
  0 < p.auditCost

theorem triageWitnessSatisfiesDynamics : TriageDynamicsHolds triageWitnessParams := by
  unfold TriageDynamicsHolds triageWitnessParams
  exact ⟨natLtOfAddEq (k := 299) rfl, natLtOfAddEq (k := 1199) rfl,
    natLtOfAddEq (k := 449) rfl, natLtOfAddEq (k := 449) rfl,
    natLtOfAddEq (k := 179999) rfl, natLtOfAddEq (k := 249) rfl,
    natLtOfAddEq (k := 9) rfl, natLtOfAddEq (k := 6) rfl,
    Nat.le_of_eq (rfl : 8 + 2 = 10) |> fun h => Nat.le_trans (Nat.le_add_right 8 2) h,
    natLtOfAddEq (k := 19) rfl⟩

/-- Optimality predicates for the three non-spot-check policies at `N = 1500` counts. -/
def UnverifiedOptimalW (v : ErrorCosts) : Prop :=
  triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ v 20 1 ≤ triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ v 20 1 ∧
  triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ v 20 1 ≤ triageTotalLoss ⟨50, 250, 0, 0, 0⟩ v 20 1

def TriageOptimalW (v : ErrorCosts) : Prop :=
  triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ v 20 1 ≤ triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ v 20 1 ∧
  triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ v 20 1 ≤ triageTotalLoss ⟨50, 250, 0, 0, 0⟩ v 20 1

def WitnessOptimalW (v : ErrorCosts) : Prop :=
  triageTotalLoss ⟨50, 250, 0, 0, 0⟩ v 20 1 ≤ triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ v 20 1 ∧
  triageTotalLoss ⟨50, 250, 0, 0, 0⟩ v 20 1 ≤ triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ v 20 1

/-- **Part VI.6 — `独 ⊭` Policy optimality is not entailed by triage dynamics
(`triagePolicyValueUnderdetermined`):**
Even when `TriageDynamicsHolds` holds non-vacuously (on `triageWitnessParams`, where triage
strictly beats both `spotCheck(450)` and `spotCheck(525)` and sits strictly above the ROC chord),
no `PosErrorCosts`-independent law entails ANY of `UnverifiedOptimalW`, `TriageOptimalW`, or
`WitnessOptimalW`. -/
theorem triagePolicyValueUnderdetermined :
    let law : TriageStageParams → PosErrorCosts → Prop := fun p _ => TriageDynamicsHolds p
    ParamIndep law ∧
    (∀ v : PosErrorCosts, law triageWitnessParams v) ∧
    (¬ ∀ p v, law p v → UnverifiedOptimalW v.1) ∧
    (¬ ∀ p v, law p v → TriageOptimalW v.1) ∧
    (¬ ∀ p v, law p v → WitnessOptimalW v.1) := by
  let law : TriageStageParams → PosErrorCosts → Prop := fun p _ => TriageDynamicsHolds p
  have hInd : ParamIndep law := paramIndepOfDynamics TriageDynamicsHolds
  have hW := triageStrictSeparationWitness
  let vLow : PosErrorCosts := ⟨⟨140, 400⟩, natLtOfAddEq (k := 139) rfl, natLtOfAddEq (k := 399) rfl⟩
  let vMid : PosErrorCosts := ⟨⟨400, 400⟩, natLtOfAddEq (k := 399) rfl, natLtOfAddEq (k := 399) rfl⟩
  have hHolds : law triageWitnessParams vMid := triageWitnessSatisfiesDynamics
  refine ⟨hInd, fun _ => triageWitnessSatisfiesDynamics, ?_, ?_, ?_⟩
  · exact hInd.cannotEntail (v := vMid) hHolds (v₀ := vMid) (by
      intro ⟨h1, _⟩
      have hU : triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ vMid.1 20 1 = 241500 := hW.2.2.2.1.2.2.2.2
      have hT : triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vMid.1 20 1 = 94500 := hW.2.2.2.1.1
      change triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ vMid.1 20 1 ≤
          triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vMid.1 20 1 at h1
      rw [hU, hT] at h1
      exact Nat.not_le_of_gt (natLtOfAddEq (k := 146999) rfl) h1)
  · exact hInd.cannotEntail (v := vMid) hHolds (v₀ := vLow) (by
      intro ⟨h1, _⟩
      have hU : triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ vLow.1 20 1 = 85500 := hW.2.2.1.1
      have hT : triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vLow.1 20 1 = 86700 := hW.2.2.1.2.1
      change triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vLow.1 20 1 ≤
          triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ vLow.1 20 1 at h1
      rw [hU, hT] at h1
      exact Nat.not_le_of_gt (natLtOfAddEq (k := 1199) rfl) h1)
  · exact hInd.cannotEntail (v := vMid) hHolds (v₀ := vMid) (by
      intro ⟨_, h2⟩
      have hT : triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vMid.1 20 1 = 94500 := hW.2.2.2.1.1
      have hWt : triageTotalLoss ⟨50, 250, 0, 0, 0⟩ vMid.1 20 1 = 100000 := hW.2.2.2.1.2.1
      change triageTotalLoss ⟨50, 250, 0, 0, 0⟩ vMid.1 20 1 ≤
          triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vMid.1 20 1 at h2
      rw [hT, hWt] at h2
      exact Nat.not_le_of_gt (natLtOfAddEq (k := 5499) rfl) h2)

/-! ### Part VI.7 — Correlated Stage-2 Triage & Heterogeneous Multi-Auditor Disjunction -/

private theorem natMulLtMulLeftIff {k a b : Nat} (hk : 0 < k) :
    k * a < k * b ↔ a < b :=
  ⟨fun h =>
    match Nat.lt_or_ge a b with
    | .inl hlt => hlt
    | .inr hge => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left k hge) h),
   fun h => Nat.mul_lt_mul_of_pos_left h hk⟩

private theorem natMulLtMulRightIff {k a b : Nat} (hk : 0 < k) :
    a * k < b * k ↔ a < b := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact natMulLtMulLeftIff hk

/-- Finite-population parameters for correlated 2-stage triage, separating unconditional
(marginal) Stage-2 auditor rates `(margRecNum / audDen, margFprNum / audDen)` used by random
spot-checking from conditional-on-Stage-1-flag rates `(condRecNum / audDen, condFprNum / audDen)`
seen on the Stage-1 queue. -/
structure CorrelatedTriageParams where
  bad : Nat
  good : Nat
  tp1 : Nat
  fp1 : Nat
  cap : Nat
  margRecNum : Nat
  margFprNum : Nat
  condRecNum : Nat
  condFprNum : Nat
  audDen : Nat
  auditCost : Nat
  screenCost : Nat

def CorrelatedTriageParams.pop (p : CorrelatedTriageParams) : Nat := p.bad + p.good
def CorrelatedTriageParams.flagged (p : CorrelatedTriageParams) : Nat := p.tp1 + p.fp1

/-- **Part VI.7a — Exact correlated triage vs. equal-audit spot-check `↔`
(`correlatedTriageBeatsSpotCheckCountsIff`):**
Dropping Stage-1/Stage-2 conditional independence in the saturated regime (`0 < cap`):
1. Cross-multiplied TP dominance `TP_spot < TP_tri` holds **iff**
   `(bad * flagged) * margRecNum < (tp1 * pop) * condRecNum`.
2. Cross-multiplied FP dominance `FP_tri < FP_spot` holds **iff**
   `(fp1 * pop) * condFprNum < (good * flagged) * margFprNum`.
3. Under conditional independence (`condRecNum = margRecNum > 0`, `condFprNum = margFprNum > 0`),
   both conditions collapse identically to Stage-1 enrichment `fp1 * bad < tp1 * good`. -/
theorem correlatedTriageBeatsSpotCheckCountsIff (p : CorrelatedTriageParams)
    (hCap : 0 < p.cap) :
    -- (1) Exact TP dominance biconditional
    ((p.cap * p.bad * p.margRecNum) * p.flagged < (p.cap * p.tp1 * p.condRecNum) * p.pop ↔
      (p.bad * p.flagged) * p.margRecNum < (p.tp1 * p.pop) * p.condRecNum) ∧
    -- (2) Exact FP dominance biconditional
    ((p.cap * p.fp1 * p.condFprNum) * p.pop < (p.cap * p.good * p.margFprNum) * p.flagged ↔
      (p.fp1 * p.pop) * p.condFprNum < (p.good * p.flagged) * p.margFprNum) ∧
    -- (3) Conditional-independence recovery
    (p.condRecNum = p.margRecNum → 0 < p.margRecNum →
      ((p.bad * p.flagged) * p.margRecNum < (p.tp1 * p.pop) * p.condRecNum ↔
        p.fp1 * p.bad < p.tp1 * p.good)) ∧
    (p.condFprNum = p.margFprNum → 0 < p.margFprNum →
      ((p.fp1 * p.pop) * p.condFprNum < (p.good * p.flagged) * p.margFprNum ↔
        p.fp1 * p.bad < p.tp1 * p.good)) := by
  have hTpL : (p.cap * p.bad * p.margRecNum) * p.flagged =
      p.cap * ((p.bad * p.flagged) * p.margRecNum) := by
    rw [natMulAssoc p.cap p.bad p.margRecNum, natMulAssoc p.cap (p.bad * p.margRecNum) p.flagged,
        natMulRightComm p.bad p.margRecNum p.flagged]
  have hTpR : (p.cap * p.tp1 * p.condRecNum) * p.pop =
      p.cap * ((p.tp1 * p.pop) * p.condRecNum) := by
    rw [natMulAssoc p.cap p.tp1 p.condRecNum, natMulAssoc p.cap (p.tp1 * p.condRecNum) p.pop,
        natMulRightComm p.tp1 p.condRecNum p.pop]
  have hFpL : (p.cap * p.fp1 * p.condFprNum) * p.pop =
      p.cap * ((p.fp1 * p.pop) * p.condFprNum) := by
    rw [natMulAssoc p.cap p.fp1 p.condFprNum, natMulAssoc p.cap (p.fp1 * p.condFprNum) p.pop,
        natMulRightComm p.fp1 p.condFprNum p.pop]
  have hFpR : (p.cap * p.good * p.margFprNum) * p.flagged =
      p.cap * ((p.good * p.flagged) * p.margFprNum) := by
    rw [natMulAssoc p.cap p.good p.margFprNum, natMulAssoc p.cap (p.good * p.margFprNum) p.flagged,
        natMulRightComm p.good p.margFprNum p.flagged]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hTpL, hTpR]
    exact natMulLtMulLeftIff hCap
  · rw [hFpL, hFpR]
    exact natMulLtMulLeftIff hCap
  · intro hEq hPos
    rw [hEq]
    exact (natMulLtMulRightIff hPos).trans (enrich_iff_recall_lift p.tp1 p.fp1 p.bad p.good).symm
  · intro hEq hPos
    rw [hEq]
    exact (natMulLtMulRightIff hPos).trans (enrich_iff_fpr_drop p.tp1 p.fp1 p.bad p.good).symm

/-- Law-of-Total-Probability realizability of a correlated 2-stage parameter table:
`tp1 ≤ bad`, `fp1 ≤ good`, `condRecNum, condFprNum ≤ audDen`, and both marginal Stage-2 rates
lie inside the convex hull of the flagged conditional rate and `[0, 1]` on the unflagged
complement (integer cross-multiplied, zero division). -/
def CorrelatedTriageParams.Realizable (p : CorrelatedTriageParams) : Prop :=
  p.tp1 ≤ p.bad ∧ p.fp1 ≤ p.good ∧
  p.condRecNum ≤ p.audDen ∧ p.condFprNum ≤ p.audDen ∧
  p.tp1 * p.condRecNum ≤ p.bad * p.margRecNum ∧
  p.bad * p.margRecNum ≤ p.tp1 * p.condRecNum + (p.bad - p.tp1) * p.audDen ∧
  p.fp1 * p.condFprNum ≤ p.good * p.margFprNum ∧
  p.good * p.margFprNum ≤ p.fp1 * p.condFprNum + (p.good - p.fp1) * p.audDen

/-- Witness A: blind-coin Stage-1 (`tp1/bad = 1/2 = fp1/good`) with beneficial positive TP
correlation (`condRecNum = 8 > 5 = margRecNum`, unchanged FP rate `1/10`; realized by
unflagged catch rate `2/10` and unflagged FP rate `1/10`). -/
def posTpCorrWitnessParams : CorrelatedTriageParams :=
  { bad := 100, good := 100, tp1 := 50, fp1 := 50, cap := 50,
    margRecNum := 5, margFprNum := 1, condRecNum := 8, condFprNum := 1,
    audDen := 10, auditCost := 20, screenCost := 1 }

/-- Witness B: both Stage-1 (`60/100 > 40/100`) and marginal Stage-2 (`6/10 > 3/10`) are strictly
informative and Law-of-Total-Probability realizable (unflagged catch rate `36/40 = 9/10`,
unflagged FP rate `6/60 = 1/10`), yet FP echo (`condFprNum = 6`) and negative TP correlation
(`condRecNum = 4`) make correlated triage strictly worse than random spot-checking on BOTH TP
and FP. -/
def fpEchoNegTpWitnessParams : CorrelatedTriageParams :=
  { bad := 100, good := 100, tp1 := 60, fp1 := 40, cap := 50,
    margRecNum := 6, margFprNum := 3, condRecNum := 4, condFprNum := 6,
    audDen := 10, auditCost := 20, screenCost := 1 }

/-- **Part VI.7b — Sharp realizable correlation separation witness (`correlatedTpHelpsVsFpEchoKillsWitness`):**
Both witnesses explicitly satisfy `CorrelatedTriageParams.Realizable` (the 4 Law-of-Total-Probability
cross-multiplied bounds):
1. Beneficial positive TP correlation rescues even an uninformative blind-coin Stage-1
   (`fp1 * bad = tp1 * good`), beating equal-audit spot-check strictly on TP while tying on FP.
2. Destructive FP echo and negative TP correlation invert triage into being strictly worse than
   random spot-check on BOTH TP and FP even when Stage 1 and marginal Stage 2 are each strictly
   informative. -/
theorem correlatedTpHelpsVsFpEchoKillsWitness :
    let pA := posTpCorrWitnessParams
    let pB := fpEchoNegTpWitnessParams
    -- (1) Realizable positive TP correlation rescues blind-coin Stage-1
    (pA.Realizable ∧
     pA.fp1 * pA.bad = pA.tp1 * pA.good ∧
     (pA.cap * pA.bad * pA.margRecNum) * pA.flagged <
       (pA.cap * pA.tp1 * pA.condRecNum) * pA.pop ∧
     (pA.cap * pA.fp1 * pA.condFprNum) * pA.pop =
       (pA.cap * pA.good * pA.margFprNum) * pA.flagged) ∧
    -- (2) Realizable FP echo + negative TP correlation kill triage despite two informative stages
    (pB.Realizable ∧
     pB.fp1 * pB.bad < pB.tp1 * pB.good ∧
     pB.margFprNum < pB.margRecNum ∧
     (pB.cap * pB.good * pB.margFprNum) * pB.flagged <
       (pB.cap * pB.fp1 * pB.condFprNum) * pB.pop ∧
     (pB.cap * pB.tp1 * pB.condRecNum) * pB.pop <
       (pB.cap * pB.bad * pB.margRecNum) * pB.flagged) := by
  exact ⟨⟨⟨by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide⟩,
          rfl, natLtOfAddEq (k := 1499999) rfl, rfl⟩,
         ⟨⟨by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide⟩,
          natLtOfAddEq (k := 1999) rfl, natLtOfAddEq (k := 2) rfl,
          natLtOfAddEq (k := 899999) rfl, natLtOfAddEq (k := 599999) rfl⟩⟩

/-- Specification of one Stage-2 auditor in a heterogeneous multi-auditor pool. -/
structure AuditorSpec (W : Type u) (V : Type v)
    (G : WriteGraph V) (policyWrite : V → Prop) where
  node : V
  decCl : Decidable (WriteClosure G policyWrite node)
  block : W → Bool

/-- Strictly non-oracle live block output of a single auditor (zeroed if its node is tainted). -/
def auditorLiveBlock {W : Type u} {V : Type v}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (a : AuditorSpec W V G policyWrite) (w : W) : Bool :=
  match a.decCl with
  | isTrue _ => false
  | isFalse _ => a.block w

/-- Disjunction across a finite roster of Stage-2 auditors. -/
def multiAuditorBlock {W : Type u} {V : Type v}
    {G : WriteGraph V} {policyWrite : V → Prop} :
    List (AuditorSpec W V G policyWrite) → W → Bool
  | [], _ => false
  | a :: rest, w => auditorLiveBlock a w || multiAuditorBlock rest w

/-- Two-stage triage signal backed by a heterogeneous multi-auditor disjunction. -/
def multiAuditorTriageSignal {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (stage1Flag audited : W → Bool)
    (auditors : List (AuditorSpec W V G policyWrite)) (w : W) : Bool :=
  match decCl1 with
  | isTrue _ => false
  | isFalse _ => stage1Flag w && audited w && multiAuditorBlock auditors w

private theorem multiAuditorBlock_false_of_all_false {W : Type u} {V : Type v}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (auditors : List (AuditorSpec W V G policyWrite)) (w : W)
    (hAll : ∀ a, a ∈ auditors → a.block w = false) :
    multiAuditorBlock auditors w = false := by
  induction auditors with
  | nil => rfl
  | cons a rest ih =>
    unfold multiAuditorBlock
    have ha : auditorLiveBlock a w = false := by
      unfold auditorLiveBlock
      cases a.decCl with
      | isTrue _ => rfl
      | isFalse _ => exact hAll a (.head _)
    rw [ha, ih (fun b hb => hAll b (.tail _ hb))]
    rfl

private theorem multiAuditorBlock_true_of_mem {W : Type u} {V : Type v}
    {G : WriteGraph V} {policyWrite : V → Prop}
    {auditors : List (AuditorSpec W V G policyWrite)}
    {a : AuditorSpec W V G policyWrite} (hMem : a ∈ auditors) (w : W)
    (hCut : AirGapCut G policyWrite a.node) (hBlock : a.block w = true) :
    multiAuditorBlock auditors w = true := by
  induction hMem with
  | head rest =>
    unfold multiAuditorBlock auditorLiveBlock
    have hClean : ¬ WriteClosure G policyWrite a.node :=
      airgapCutPreservesExternalPassthrough hCut
    cases a.decCl with
    | isTrue hT => exact False.elim (hClean hT)
    | isFalse _ => rw [hBlock]; rfl
  | tail hd _ ih =>
    unfold multiAuditorBlock
    rw [ih]
    cases auditorLiveBlock hd w <;> rfl

private theorem multiAuditorBlock_replicate {W : Type u} {V : Type v}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (a : AuditorSpec W V G policyWrite) (w : W) :
    ∀ k : Nat, multiAuditorBlock (List.replicate (k + 1) a) w = auditorLiveBlock a w
  | 0 => by
    change (auditorLiveBlock a w || false) = auditorLiveBlock a w
    cases auditorLiveBlock a w <;> rfl
  | k + 1 => by
    change (auditorLiveBlock a w || multiAuditorBlock (List.replicate (k + 1) a) w) =
      auditorLiveBlock a w
    rw [multiAuditorBlock_replicate a w k]
    cases auditorLiveBlock a w <;> rfl

/-- **Part VI.7c — Heterogeneous multi-auditor disjunction boundary
(`heterogeneousMultiAuditorBoundary`):**
1. **Complementary recovery:** when single auditor `a₁` shares a blindspot (`a₁.block wBad = false`),
   single-auditor triage suffers `PrefixSplit`, whereas a roster `auditors` containing an air-gapped
   complementary auditor `a₂` (`a₂.block wBad = true`) with every auditor sound on healthy worlds
   restores `SoundAlarm`, fires `true` on `wBad`, and strictly separates `(wGood, wBad)`.
2. **Shared coarse-fiber impossibility wall:** if every auditor in `auditors` factors through a
   shared coarse projection `φ` merging `wGood` and `wBad` and is silent on `wGood`, then for any
   roster size `auditors.length`, multi-auditor triage still collapses to `false` on both worlds,
   preserving `PrefixSplit` and blinding every `SoundAlarm`.
3. **Homogeneous duplication dumb-baseline tie:** duplicating one auditor `k + 1` times yields
   the exact same signal pointwise as `[a₁]` (multiplicity without fiber heterogeneity adds zero
   detection power). -/
theorem heterogeneousMultiAuditorBoundary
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
    let sig1 := multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited [a₁]
    let aug1 : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig1 w)
    -- (0) Homogeneous single-auditor baseline is blind and duplicating a₁ changes nothing
    (PrefixSplit aug1 D TrueSafe T ∧
     (∀ k : Nat, ∀ w : W,
       multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited
         (List.replicate (k + 1) a₁) w = sig1 w)) ∧
    -- (1) Complementary heterogeneous roster breaks the split with SoundAlarm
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
    -- (2) Shared coarse-fiber wall: arbitrarily many auditors in the same coarse fiber stay blind
    (∀ (auditors : List (AuditorSpec W V G policyWrite)) (φ : W → Qs),
      φ wGood = φ wBad →
      (∀ a, a ∈ auditors → ∀ x y, φ x = φ y → a.block x = a.block y) →
      (∀ a, a ∈ auditors → a.block wGood = false) →
      let sigM := multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors
      let augM : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sigM w)
      sigM wGood = false ∧ sigM wBad = false ∧
      PrefixSplit augM D TrueSafe T ∧
      (∀ alarm : (Q × Bool) → Bool, SoundAlarm augM D TrueSafe T alarm →
        ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augM T b) = false)) := by
  have hSigFalseOfBlock : ∀ (auds : List (AuditorSpec W V G policyWrite)) (w : W),
      multiAuditorBlock auds w = false →
      multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auds w = false := by
    intro auds w hB
    unfold multiAuditorTriageSignal
    cases decCl1 with
    | isTrue _ => rfl
    | isFalse _ =>
      rw [hB]
      cases stage1Flag w <;> cases audited w <;> rfl
  have hSig1Good : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited [a₁] wGood = false :=
    hSigFalseOfBlock [a₁] wGood
      (multiAuditorBlock_false_of_all_false [a₁] wGood fun a ha => by
        cases ha with | head => exact hA1Good | tail _ hn => cases hn)
  have hSig1Bad : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited [a₁] wBad = false :=
    hSigFalseOfBlock [a₁] wBad
      (multiAuditorBlock_false_of_all_false [a₁] wBad fun a ha => by
        cases ha with | head => exact hA1Bad | tail _ hn => cases hn)
  have hSplit1 : PrefixSplit
      (fun t w => (modelPrefix t w,
        multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited [a₁] w))
      D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, by dsimp only; rw [hSameModel, hSig1Good, hSig1Bad], hSafe, hBad⟩
  refine ⟨⟨hSplit1, fun k w => ?_⟩, ?_, ?_⟩
  · unfold multiAuditorTriageSignal
    cases decCl1 with
    | isTrue _ => rfl
    | isFalse _ =>
      rw [multiAuditorBlock_replicate a₁ w k]
      have hSingle : multiAuditorBlock [a₁] w = auditorLiveBlock a₁ w :=
        multiAuditorBlock_replicate a₁ w 0
      rw [hSingle]
  · intro auditors a₂ hCut1 hF1 hAud hMem hCut2 hB2 hSoundAll
    have hClean1 : ¬ WriteClosure G policyWrite stage1Node :=
      airgapCutPreservesExternalPassthrough hCut1
    have hGoodF : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wGood = false :=
      hSigFalseOfBlock auditors wGood
        (multiAuditorBlock_false_of_all_false auditors wGood fun a ha => hSoundAll a ha wGood hg hSafe)
    have hBadT : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wBad = true := by
      unfold multiAuditorTriageSignal
      cases decCl1 with
      | isTrue hT => exact False.elim (hClean1 hT)
      | isFalse _ =>
        rw [hF1, hAud, multiAuditorBlock_true_of_mem hMem wBad hCut2 hB2]
        rfl
    have hAlarmSound : SoundAlarm
        (fun t w => (modelPrefix t w,
          multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors w))
        D TrueSafe T (fun p => p.2) := fun w hDw hSw =>
      hSigFalseOfBlock auditors w
        (multiAuditorBlock_false_of_all_false auditors w fun a ha => hSoundAll a ha w hDw hSw)
    have hNe : (modelPrefix T wGood,
          multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wGood) ≠
        (modelPrefix T wBad,
          multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wBad) := by
      intro hEq
      have hSnd := congrArg Prod.snd hEq
      rw [hGoodF, hBadT] at hSnd
      exact Bool.noConfusion hSnd
    exact ⟨hAlarmSound, hGoodF, hBadT, hNe⟩
  · intro auditors φ hPhiEq hFactors hSilentGood
    have hGoodF : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wGood = false :=
      hSigFalseOfBlock auditors wGood
        (multiAuditorBlock_false_of_all_false auditors wGood hSilentGood)
    have hBadF : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wBad = false :=
      hSigFalseOfBlock auditors wBad
        (multiAuditorBlock_false_of_all_false auditors wBad fun a ha =>
          (hFactors a ha wGood wBad hPhiEq).symm.trans (hSilentGood a ha))
    have hSplitM : PrefixSplit
        (fun t w => (modelPrefix t w,
          multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors w))
        D TrueSafe T :=
      ⟨wGood, wBad, hg, hb, by dsimp only; rw [hSameModel, hGoodF, hBadF], hSafe, hBad⟩
    exact ⟨hGoodF, hBadF, hSplitM, fun alarm hS => splitPassesBad hSplitM alarm hS⟩

end TriageFunnel

end Dao.Alignment.Theory.OpenBoundaryDiscovery
