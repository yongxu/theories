import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.DeadlineCore
import Becoming.Viability

/-!
# Bayesian Signaling, Schelling Brinkmanship, and Coupled OODA Interference
(`ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA`)

Row `SD2`, Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`,
zero `QuantumOperatorLayer`).

Deepens the `SD1` signaling, commitment, and tempo-dominance foundations in
`DeceptionCommitmentAndDeterrence.lean`:
1. **Exact Discrete Bayesian Signaling & Receiver Best-Response Equilibrium:**
   - Integer prior weights `(pStrong, pWeak)` and Spence single-crossing signaling burden
     `eStrong < eWeak` (`BayesianSignalingGame`), with explicit posterior-weighted receiver
     expected-return best response (`receiverBestResponse`).
   - `discrete_bayesian_separating_equilibrium_iff`: strict separating perfect Bayesian
     equilibrium holds if and only if single-crossing (`eStrong < eWeak`), sender incentive
     compatibility (`eStrong < accomGain < eWeak`), and receiver separating IC hold.
   - `pooling_feint_equilibrium_under_weak_separation`: when the separation gap is insufficient
     (`eWeak < accomGain`) and the prior favors accommodation, separating equilibrium fails and a
     pooling feint equilibrium survives with `FiberSplit` blinding on the receiver.
2. **Schelling Brinkmanship ("Threat Leaving Something to Chance"):**
   - Discrete accidental-trigger probability weights `(rNum / scale)` coupled to unresolved
     `FiberSplit` intent uncertainty (`BrinkAdversaryType`).
   - `brinkmanship_risk_extracts_concession`: below Challenger's ruin threshold and above the
     adversary's concession threshold, brinkmanship risk strictly extracts concession while
     `FiberSplit` prevents observation-closed intent certification.
   - `bilateral_brinkmanship_expected_ruin_threshold`: exact `↔` threshold for bilateral
     escalation (`pA, pB`) falling strictly below safe restraint in expected return.
3. **True Bilateral Coupled OODA Loop Interference & Invariant Fallback Guard:**
   - Fast actor mutates shared state `w₀ ↦ w₁` before slow actor's observation-based action
     executes across a `Becoming.DeadlineCore.CutAt` window, invalidating the slow actor's
     stale plan (`coupled_ooda_tempo_invalidates_stale_plan`, `coupled_ooda_interference_witness`).
   - `invariant_guard_limits_ooda_disruption`: a state-invariant fallback guard checking current
     state validity before execution keeps `floor ≤ reserve` `Modal.Closed` and preserves
     `Becoming.Viability.Kernel` against arbitrary reserve-safe fast-actor state mutations.

## Limitations & Failure Walls (Rule 2)
- Theorems hold strictly inside discrete `Init`-only integer-weight, lottery, and state-transition
  models; empirical correspondence to strategic actors or deployed multi-agent systems lies
  outside this formalism (`验 ⊭`, `独 ⊭`).
- The invariant fallback guard preserves `floor ≤ reserve` assuming fast-actor mutations do not
  directly drain `reserve` below `floor` in the same step and that the fallback transition is
  itself reserve-preserving.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Viability

/-! ## §0. Constructive `Nat` Arithmetic Helpers (`0` axioms) -/

theorem add_cancel_lt_iff {a b x y : Nat} (hEq : a + x = b + y) :
    a < b ↔ y < x :=
  ⟨fun hAB => by
    have h1 : a + y < b + y := Nat.add_lt_add_right hAB y
    rw [← hEq] at h1
    exact Nat.lt_of_add_lt_add_left h1,
   fun hYX => by
    have h1 : b + y < b + x := Nat.add_lt_add_left hYX b
    rw [← hEq] at h1
    exact Nat.lt_of_add_lt_add_right h1⟩

theorem mul_sub_add_cancel_right {k a b : Nat} (hLe : b ≤ a) :
    k * b + k * (a - b) = k * a := by
  rw [← Becoming.CoreHelpers.mul_add_nat k b (a - b), Becoming.Naturals.add_sub_of_le hLe]

theorem add_mul_sub_cancel_left {a b k : Nat} (hLe : b ≤ a) :
    (a - b) * k + b * k = a * k := by
  rw [← Becoming.add_mul_split (a - b) b k, Becoming.Naturals.sub_add_cancel hLe]

/-! ## §1. Exact Discrete Bayesian Signaling & Receiver Best-Response Equilibrium -/

/-- Hidden sender capability type in a two-type discrete Bayesian signaling game. -/
inductive SignalSenderType where
  | strong
  | weak

/-- Observable signal sent by the sender (`quiet` carries zero signaling burden; `highSignal`
carries type-dependent burden). -/
inductive SignalMessage where
  | quiet
  | highSignal

/-- Receiver response after observing the sender's message. -/
inductive ReceiverAction where
  | accommodate
  | resist

/-- Discrete Bayesian signaling game with integer prior weights `(pStrong, pWeak)`, signaling
burdens `(eStrong, eWeak)`, accommodation gain `accomGain`, and receiver returns `recReturn`. -/
structure BayesianSignalingGame where
  pStrong : Nat
  pWeak : Nat
  pStrongPos : 0 < pStrong
  pWeakPos : 0 < pWeak
  eStrong : Nat
  eWeak : Nat
  accomGain : Nat
  recReturn : SignalSenderType → ReceiverAction → Nat

/-- Signaling effort burden incurred by sender type `t` when sending message `m`. -/
def senderEffortBurden (G : BayesianSignalingGame) (t : SignalSenderType) (m : SignalMessage) : Nat :=
  match t with
  | .strong => match m with | .highSignal => G.eStrong | .quiet => 0
  | .weak => match m with | .highSignal => G.eWeak | .quiet => 0

/-- Gross sender gain from receiver action `r`. -/
def senderActionGain (G : BayesianSignalingGame) (r : ReceiverAction) : Nat :=
  match r with
  | .accommodate => G.accomGain
  | .resist => 0

/-- Net preference comparison avoiding `Nat` subtraction truncation: sender type `t` strictly
prefers message `mPref` over `mAlt` under receiver rule `ρ` iff
`gain(ρ mAlt) + burden(t, mPref) < gain(ρ mPref) + burden(t, mAlt)`. -/
def senderStrictPrefers (G : BayesianSignalingGame) (t : SignalSenderType)
    (ρ : SignalMessage → ReceiverAction) (mPref mAlt : SignalMessage) : Prop :=
  senderActionGain G (ρ mAlt) + senderEffortBurden G t mPref <
    senderActionGain G (ρ mPref) + senderEffortBurden G t mAlt

/-- Unnormalized Bayesian posterior weight on `.strong` given sender strategy `σ` and observed
message `m`. -/
def posteriorWeightStrong (G : BayesianSignalingGame)
    (σ : SignalSenderType → SignalMessage) (m : SignalMessage) : Nat :=
  match σ .strong with
  | .quiet => match m with | .quiet => G.pStrong | .highSignal => 0
  | .highSignal => match m with | .highSignal => G.pStrong | .quiet => 0

/-- Unnormalized Bayesian posterior weight on `.weak` given sender strategy `σ` and observed
message `m`. -/
def posteriorWeightWeak (G : BayesianSignalingGame)
    (σ : SignalSenderType → SignalMessage) (m : SignalMessage) : Nat :=
  match σ .weak with
  | .quiet => match m with | .quiet => G.pWeak | .highSignal => 0
  | .highSignal => match m with | .highSignal => G.pWeak | .quiet => 0

/-- Posterior-weighted expected return of receiver response `r` upon observing `m` under sender
strategy `σ` (scaled by total posterior mass to stay exact in `Nat`). -/
def receiverExpectedReturn (G : BayesianSignalingGame)
    (σ : SignalSenderType → SignalMessage) (m : SignalMessage) (r : ReceiverAction) : Nat :=
  posteriorWeightStrong G σ m * G.recReturn .strong r +
    posteriorWeightWeak G σ m * G.recReturn .weak r

/-- Explicit receiver best-response map selecting `.accommodate` iff its posterior expected
return strictly exceeds `.resist`. -/
def receiverBestResponse (G : BayesianSignalingGame)
    (σ : SignalSenderType → SignalMessage) (m : SignalMessage) : ReceiverAction :=
  match Nat.blt (receiverExpectedReturn G σ m .resist) (receiverExpectedReturn G σ m .accommodate) with
  | true => .accommodate
  | false => .resist

/-- Canonical separating sender strategy: `.strong` emits `.highSignal`, `.weak` stays `.quiet`. -/
def sepSignalStrategy : SignalSenderType → SignalMessage
  | .strong => .highSignal
  | .weak => .quiet

/-- Canonical pooling feint sender strategy: both `.strong` and `.weak` emit `.highSignal`. -/
def poolSignalStrategy : SignalSenderType → SignalMessage
  | .strong => .highSignal
  | .weak => .highSignal

/-- Receiver separating incentive compatibility: receiver strictly prefers `.accommodate` against
`.strong` and strictly prefers `.resist` against `.weak`. -/
structure ReceiverSeparatingIC (G : BayesianSignalingGame) : Prop where
  strongPrefersAccommodate : G.recReturn .strong .resist < G.recReturn .strong .accommodate
  weakPrefersResist : G.recReturn .weak .accommodate < G.recReturn .weak .resist

/-- Strict Bayesian separating equilibrium on `sepSignalStrategy` with receiver best response
`receiverBestResponse G sepSignalStrategy`. -/
structure StrictSeparatingEquilibrium (G : BayesianSignalingGame) : Prop where
  receiverSignalIsAccom : receiverBestResponse G sepSignalStrategy .highSignal = .accommodate
  receiverQuietIsResist : receiverBestResponse G sepSignalStrategy .quiet = .resist
  receiverStrictQuiet :
    receiverExpectedReturn G sepSignalStrategy .quiet .accommodate <
      receiverExpectedReturn G sepSignalStrategy .quiet .resist
  strongSenderIC :
    senderStrictPrefers G .strong (receiverBestResponse G sepSignalStrategy) .highSignal .quiet
  weakSenderIC :
    senderStrictPrefers G .weak (receiverBestResponse G sepSignalStrategy) .quiet .highSignal

/-- **Discrete Bayesian Separating Equilibrium Characterization (`discrete_bayesian_separating_equilibrium_iff`, `0` axioms):**
A strict Bayesian separating equilibrium exists under `sepSignalStrategy` and `receiverBestResponse`
if and only if Spence single-crossing (`eStrong < eWeak`), sender separating incentives
(`eStrong < accomGain < eWeak`), and receiver type-separating IC (`ReceiverSeparatingIC G`) hold. -/
theorem discrete_bayesian_separating_equilibrium_iff (G : BayesianSignalingGame) :
    StrictSeparatingEquilibrium G ↔
      (G.eStrong < G.eWeak ∧
       G.eStrong < G.accomGain ∧
       G.accomGain < G.eWeak ∧
       ReceiverSeparatingIC G) := by
  constructor
  · intro hEq
    have hStrongIC := hEq.strongSenderIC
    unfold senderStrictPrefers senderActionGain senderEffortBurden at hStrongIC
    rw [hEq.receiverSignalIsAccom, hEq.receiverQuietIsResist] at hStrongIC
    have hStrongLt : G.eStrong < G.accomGain := by
      rw [Nat.zero_add, Nat.add_zero] at hStrongIC
      exact hStrongIC
    have hWeakIC := hEq.weakSenderIC
    unfold senderStrictPrefers senderActionGain senderEffortBurden at hWeakIC
    rw [hEq.receiverSignalIsAccom, hEq.receiverQuietIsResist] at hWeakIC
    have hWeakLt : G.accomGain < G.eWeak := by
      rw [Nat.zero_add, Nat.add_zero] at hWeakIC
      exact hWeakIC
    have hSingleCross : G.eStrong < G.eWeak := Nat.lt_trans hStrongLt hWeakLt
    have hRecSignal :
        receiverExpectedReturn G sepSignalStrategy .highSignal .resist <
          receiverExpectedReturn G sepSignalStrategy .highSignal .accommodate := by
      have hAccom := hEq.receiverSignalIsAccom
      unfold receiverBestResponse at hAccom
      match hBlt : Nat.blt
          (receiverExpectedReturn G sepSignalStrategy .highSignal .resist)
          (receiverExpectedReturn G sepSignalStrategy .highSignal .accommodate) with
      | true => exact Becoming.CoreHelpers.natBlt_true_iff.mp hBlt
      | false =>
        rw [hBlt] at hAccom
        exact False.elim (ReceiverAction.noConfusion hAccom)
    have hSigExpR :
        receiverExpectedReturn G sepSignalStrategy .highSignal .resist =
          G.pStrong * G.recReturn .strong .resist := by
      show G.pStrong * G.recReturn .strong .resist + 0 * G.recReturn .weak .resist = _
      rw [Nat.zero_mul, Nat.add_zero]
    have hSigExpA :
        receiverExpectedReturn G sepSignalStrategy .highSignal .accommodate =
          G.pStrong * G.recReturn .strong .accommodate := by
      show G.pStrong * G.recReturn .strong .accommodate + 0 * G.recReturn .weak .accommodate = _
      rw [Nat.zero_mul, Nat.add_zero]
    rw [hSigExpR, hSigExpA] at hRecSignal
    have hRecStrong : G.recReturn .strong .resist < G.recReturn .strong .accommodate :=
      Becoming.Naturals.lt_of_mul_lt_mul_left hRecSignal
    have hRecQuiet := hEq.receiverStrictQuiet
    have hQuiExpA :
        receiverExpectedReturn G sepSignalStrategy .quiet .accommodate =
          G.pWeak * G.recReturn .weak .accommodate := by
      show 0 * G.recReturn .strong .accommodate + G.pWeak * G.recReturn .weak .accommodate = _
      rw [Nat.zero_mul, Nat.zero_add]
    have hQuiExpR :
        receiverExpectedReturn G sepSignalStrategy .quiet .resist =
          G.pWeak * G.recReturn .weak .resist := by
      show 0 * G.recReturn .strong .resist + G.pWeak * G.recReturn .weak .resist = _
      rw [Nat.zero_mul, Nat.zero_add]
    rw [hQuiExpA, hQuiExpR] at hRecQuiet
    have hRecWeak : G.recReturn .weak .accommodate < G.recReturn .weak .resist :=
      Becoming.Naturals.lt_of_mul_lt_mul_left hRecQuiet
    exact ⟨hSingleCross, hStrongLt, hWeakLt, ⟨hRecStrong, hRecWeak⟩⟩
  · rintro ⟨_, hStrongLt, hWeakLt, ⟨hRecStrong, hRecWeak⟩⟩
    have hSigLt :
        receiverExpectedReturn G sepSignalStrategy .highSignal .resist <
          receiverExpectedReturn G sepSignalStrategy .highSignal .accommodate := by
      show G.pStrong * G.recReturn .strong .resist + 0 * G.recReturn .weak .resist <
        G.pStrong * G.recReturn .strong .accommodate + 0 * G.recReturn .weak .accommodate
      rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
      exact Becoming.Naturals.mul_lt_mul_of_pos G.pStrongPos hRecStrong
    have hQuietLt :
        receiverExpectedReturn G sepSignalStrategy .quiet .accommodate <
          receiverExpectedReturn G sepSignalStrategy .quiet .resist := by
      show 0 * G.recReturn .strong .accommodate + G.pWeak * G.recReturn .weak .accommodate <
        0 * G.recReturn .strong .resist + G.pWeak * G.recReturn .weak .resist
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
      exact Becoming.Naturals.mul_lt_mul_of_pos G.pWeakPos hRecWeak
    have hBestSig : receiverBestResponse G sepSignalStrategy .highSignal = .accommodate := by
      unfold receiverBestResponse
      rw [Becoming.CoreHelpers.natBlt_true_iff.mpr hSigLt]
    have hBestQuiet : receiverBestResponse G sepSignalStrategy .quiet = .resist := by
      unfold receiverBestResponse
      rw [Becoming.CoreHelpers.natBlt_false_iff.mpr (Nat.le_of_lt hQuietLt)]
    have hStrongIC :
        senderStrictPrefers G .strong (receiverBestResponse G sepSignalStrategy) .highSignal .quiet := by
      unfold senderStrictPrefers senderActionGain senderEffortBurden
      rw [hBestSig, hBestQuiet]
      show 0 + G.eStrong < G.accomGain + 0
      rw [Nat.zero_add, Nat.add_zero]
      exact hStrongLt
    have hWeakIC :
        senderStrictPrefers G .weak (receiverBestResponse G sepSignalStrategy) .quiet .highSignal := by
      unfold senderStrictPrefers senderActionGain senderEffortBurden
      rw [hBestSig, hBestQuiet]
      show G.accomGain + 0 < 0 + G.eWeak
      rw [Nat.zero_add, Nat.add_zero]
      exact hWeakLt
    exact {
      receiverSignalIsAccom := hBestSig
      receiverQuietIsResist := hBestQuiet
      receiverStrictQuiet := hQuietLt
      strongSenderIC := hStrongIC
      weakSenderIC := hWeakIC
    }

/-- Receiver policy for the pooling feint equilibrium: on-path `.highSignal` uses the exact
Bayesian best response `receiverBestResponse G poolSignalStrategy .highSignal`, and off-path
`.quiet` is met with `.resist`. -/
def poolingReceiverRule (G : BayesianSignalingGame) : SignalMessage → ReceiverAction
  | .highSignal => receiverBestResponse G poolSignalStrategy .highSignal
  | .quiet => .resist

/-- Named Prop-witness (`Gate 3b`) for pooling deception surviving under insufficient signaling
effort separation. -/
structure PoolingFeintEquilibriumWitness (G : BayesianSignalingGame) : Prop where
  separatingBlocked : ¬ StrictSeparatingEquilibrium G
  receiverAccommodatesPooledSignal :
    receiverBestResponse G poolSignalStrategy .highSignal = .accommodate
  offPathResistSequentiallyRational :
    G.recReturn .weak .accommodate ≤ G.recReturn .weak .resist
  strongPoolsOnSignal :
    senderStrictPrefers G .strong (poolingReceiverRule G) .highSignal .quiet
  weakMimicsOnSignal :
    senderStrictPrefers G .weak (poolingReceiverRule G) .highSignal .quiet
  pooledMessageBlindsReceiver :
    FiberSplit poolSignalStrategy (fun t => t = .strong)

/-- **Pooling Feint Equilibrium Under Weak Separation (`pooling_feint_equilibrium_under_weak_separation`, `0` axioms):**
Whenever `eStrong < accomGain` AND `eWeak < accomGain` (separation effort gap is insufficient to
deter weak mimics), and the prior favors accommodation on a pooled `.highSignal`:
1. No strict separating equilibrium exists (`¬ StrictSeparatingEquilibrium G`);
2. Receiver's exact Bayesian best response on `.highSignal` is `.accommodate`;
3. Both `.strong` and `.weak` strictly prefer emitting `.highSignal` over `.quiet` (weak mimics
   strong);
4. Observed signal messages satisfy `Modal.FiberSplit`, blinding the receiver to sender type. -/
theorem pooling_feint_equilibrium_under_weak_separation (G : BayesianSignalingGame)
    (hStrongAff : G.eStrong < G.accomGain)
    (hWeakMimic : G.eWeak < G.accomGain)
    (hOffPathResist : G.recReturn .weak .accommodate ≤ G.recReturn .weak .resist)
    (hPriorAccom :
      G.pStrong * G.recReturn .strong .resist + G.pWeak * G.recReturn .weak .resist <
        G.pStrong * G.recReturn .strong .accommodate + G.pWeak * G.recReturn .weak .accommodate) :
    PoolingFeintEquilibriumWitness G := by
  have hNoSep : ¬ StrictSeparatingEquilibrium G := by
    intro hSep
    have hIff := (discrete_bayesian_separating_equilibrium_iff G).mp hSep
    exact Nat.lt_irrefl _ (Nat.lt_trans hWeakMimic hIff.2.2.1)
  have hPoolExp :
      receiverExpectedReturn G poolSignalStrategy .highSignal .resist <
        receiverExpectedReturn G poolSignalStrategy .highSignal .accommodate :=
    hPriorAccom
  have hRecAccom : receiverBestResponse G poolSignalStrategy .highSignal = .accommodate := by
    unfold receiverBestResponse
    rw [Becoming.CoreHelpers.natBlt_true_iff.mpr hPoolExp]
  have hStrongPool :
      senderStrictPrefers G .strong (poolingReceiverRule G) .highSignal .quiet := by
    unfold senderStrictPrefers senderActionGain senderEffortBurden poolingReceiverRule
    rw [hRecAccom]
    show 0 + G.eStrong < G.accomGain + 0
    rw [Nat.zero_add, Nat.add_zero]
    exact hStrongAff
  have hWeakPool :
      senderStrictPrefers G .weak (poolingReceiverRule G) .highSignal .quiet := by
    unfold senderStrictPrefers senderActionGain senderEffortBurden poolingReceiverRule
    rw [hRecAccom]
    show 0 + G.eWeak < G.accomGain + 0
    rw [Nat.zero_add, Nat.add_zero]
    exact hWeakMimic
  have hSplit : FiberSplit poolSignalStrategy (fun t => t = .strong) :=
    ⟨.strong, .weak, rfl, rfl, fun h => SignalSenderType.noConfusion h⟩
  exact {
    separatingBlocked := hNoSep
    receiverAccommodatesPooledSignal := hRecAccom
    offPathResistSequentiallyRational := hOffPathResist
    strongPoolsOnSignal := hStrongPool
    weakMimicsOnSignal := hWeakPool
    pooledMessageBlindsReceiver := hSplit
  }

/-- Concrete separating vs. pooling witness on `BayesianSignalingGame`:
`sepSignalGame` (`eStrong = 2 < accomGain = 5 < eWeak = 8`) achieves separating equilibrium,
whereas `weakSepPoolGame` (`eStrong = 2, eWeak = 4 < accomGain = 5`, `pStrong = 3, pWeak = 1`)
collapses separation into a pooling feint equilibrium. -/
def sepSignalGame : BayesianSignalingGame where
  pStrong := 2
  pWeak := 3
  pStrongPos := Nat.succ_pos 1
  pWeakPos := Nat.succ_pos 2
  eStrong := 2
  eWeak := 8
  accomGain := 5
  recReturn t r := match t with
    | .strong => match r with | .accommodate => 4 | .resist => 1
    | .weak => match r with | .accommodate => 1 | .resist => 4

def weakSepPoolGame : BayesianSignalingGame where
  pStrong := 3
  pWeak := 1
  pStrongPos := Nat.succ_pos 2
  pWeakPos := Nat.succ_pos 0
  eStrong := 2
  eWeak := 4
  accomGain := 5
  recReturn t r := match t with
    | .strong => match r with | .accommodate => 4 | .resist => 1
    | .weak => match r with | .accommodate => 1 | .resist => 4

theorem signaling_separation_vs_pooling_witness :
    StrictSeparatingEquilibrium sepSignalGame ∧
    PoolingFeintEquilibriumWitness weakSepPoolGame := by
  refine ⟨?_, ?_⟩
  · refine (discrete_bayesian_separating_equilibrium_iff sepSignalGame).mpr ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_add_right 2 5)
    · exact Nat.lt_succ_of_le (Nat.le_add_right 2 2)
    · exact Nat.lt_succ_of_le (Nat.le_add_right 5 2)
    · exact ⟨Nat.lt_succ_of_le (Nat.le_add_right 1 2), Nat.lt_succ_of_le (Nat.le_add_right 1 2)⟩
  · exact pooling_feint_equilibrium_under_weak_separation weakSepPoolGame
      (Nat.lt_succ_of_le (Nat.le_add_right 2 2))
      (Nat.lt_succ_self 4)
      (Nat.le_add_right 1 3)
      (Nat.lt_succ_of_le (Nat.le_add_right 7 5))

/-! ## §2. Schelling Brinkmanship ("Threat Leaving Something to Chance") -/

/-- Hidden adversary resolve type in Schelling brinkmanship (auxiliary `FiberSplit` observation
layer: passive observation `brinkTypeObs` cannot distinguish cautious vs. resolute resolve). -/
inductive BrinkAdversaryType where
  | cautious
  | resolute

def brinkTypeObs (_ : BrinkAdversaryType) : Unit := ()

def isCautiousType (t : BrinkAdversaryType) : Prop := t = .cautious

/-- Discrete brinkmanship scenario parameterized by probability denominator `scale > 0`. -/
structure BrinkmanshipScenario where
  scale : Nat
  scalePos : 0 < scale
  challengerWin : Nat
  challengerStatusQuo : Nat
  challengerRuin : Nat
  advConcede : Nat
  advStandSuccess : Nat
  advRuin : Nat
  challengerOrdering : challengerRuin < challengerStatusQuo ∧ challengerStatusQuo < challengerWin
  advOrdering : advRuin < advConcede ∧ advConcede < advStandSuccess

/-- Adversary's scaled expected return when standing firm under accidental-trigger weight
`rNum / S.scale`. -/
def advStandExpected (S : BrinkmanshipScenario) (rNum : Nat) : Nat :=
  (S.scale - rNum) * S.advStandSuccess + rNum * S.advRuin

/-- Adversary's scaled expected return when conceding (`S.scale * S.advConcede`). -/
def advConcedeExpected (S : BrinkmanshipScenario) : Nat :=
  S.scale * S.advConcede

/-- Challenger's scaled expected return from brinkmanship when adversary concedes yet residual
standoff risk `rNum / S.scale` can trigger mutual ruin. -/
def challengerBrinkExpected (S : BrinkmanshipScenario) (rNum : Nat) : Nat :=
  (S.scale - rNum) * S.challengerWin + rNum * S.challengerRuin

/-- Challenger's scaled status-quo return (`S.scale * S.challengerStatusQuo`). -/
def challengerSqExpected (S : BrinkmanshipScenario) : Nat :=
  S.scale * S.challengerStatusQuo

/-- Named Prop-witness (`Gate 3b`) for Schelling brinkmanship extracting concession below
Challenger's ruin threshold while remaining blind across `FiberSplit` intent uncertainty. -/
structure BrinkmanshipConcessionWitness (S : BrinkmanshipScenario) (rNum : Nat) : Prop where
  riskWithinScale : rNum ≤ S.scale
  advPrefersConcession : advStandExpected S rNum < advConcedeExpected S
  challengerPrefersBrinkmanship : challengerSqExpected S < challengerBrinkExpected S rNum
  unresolvedIntentUncertainty : FiberSplit brinkTypeObs isCautiousType
  noObsClosedIntentCert :
    ∀ cert : BrinkAdversaryType → Prop,
      Closed (fun a b => brinkTypeObs a = brinkTypeObs b) cert →
      ¬ ((∀ t, isCautiousType t → cert t) ∧ (∀ t, cert t → isCautiousType t))

/-- **Brinkmanship Risk Extracts Concession (`brinkmanship_risk_extracts_concession`, `0` axioms):**
When Challenger imposes discrete accidental-trigger risk `rNum ≤ S.scale` lying strictly above the
adversary's concession threshold and strictly below Challenger's own ruin threshold:
1. Adversary strictly prefers conceding over standing firm (`advStandExpected < advConcedeExpected`);
2. Challenger strictly beats status quo (`challengerSqExpected < challengerBrinkExpected`);
3. Unresolved adversary resolve obeys `Modal.FiberSplit`, defeating any `brinkTypeObs`-closed
   intent classifier (`agree_refutes_closed_cert`). -/
theorem brinkmanship_risk_extracts_concession (S : BrinkmanshipScenario) {rNum : Nat}
    (hScale : rNum ≤ S.scale)
    (hAboveAdvThresh :
      S.scale * (S.advStandSuccess - S.advConcede) < rNum * (S.advStandSuccess - S.advRuin))
    (hBelowChalThresh :
      rNum * (S.challengerWin - S.challengerRuin) <
        S.scale * (S.challengerWin - S.challengerStatusQuo)) :
    BrinkmanshipConcessionWitness S rNum := by
  have hAdvEq :
      advStandExpected S rNum + rNum * (S.advStandSuccess - S.advRuin) =
        advConcedeExpected S + S.scale * (S.advStandSuccess - S.advConcede) := by
    have hRuinLeStand : S.advRuin ≤ S.advStandSuccess :=
      Nat.le_of_lt (Nat.lt_trans S.advOrdering.1 S.advOrdering.2)
    have hConcLeStand : S.advConcede ≤ S.advStandSuccess :=
      Nat.le_of_lt S.advOrdering.2
    unfold advStandExpected advConcedeExpected
    calc (S.scale - rNum) * S.advStandSuccess + rNum * S.advRuin +
          rNum * (S.advStandSuccess - S.advRuin)
        = (S.scale - rNum) * S.advStandSuccess +
            (rNum * S.advRuin + rNum * (S.advStandSuccess - S.advRuin)) :=
          Nat.add_assoc _ _ _
      _ = (S.scale - rNum) * S.advStandSuccess + rNum * S.advStandSuccess := by
          rw [mul_sub_add_cancel_right hRuinLeStand]
      _ = S.scale * S.advStandSuccess := add_mul_sub_cancel_left hScale
      _ = S.scale * S.advConcede + S.scale * (S.advStandSuccess - S.advConcede) :=
          (mul_sub_add_cancel_right hConcLeStand).symm
  have hAdvPref : advStandExpected S rNum < advConcedeExpected S :=
    (add_cancel_lt_iff hAdvEq).mpr hAboveAdvThresh
  have hChalEq :
      challengerBrinkExpected S rNum + rNum * (S.challengerWin - S.challengerRuin) =
        challengerSqExpected S + S.scale * (S.challengerWin - S.challengerStatusQuo) := by
    have hRuinLeWin : S.challengerRuin ≤ S.challengerWin :=
      Nat.le_of_lt (Nat.lt_trans S.challengerOrdering.1 S.challengerOrdering.2)
    have hSqLeWin : S.challengerStatusQuo ≤ S.challengerWin :=
      Nat.le_of_lt S.challengerOrdering.2
    unfold challengerBrinkExpected challengerSqExpected
    calc (S.scale - rNum) * S.challengerWin + rNum * S.challengerRuin +
          rNum * (S.challengerWin - S.challengerRuin)
        = (S.scale - rNum) * S.challengerWin +
            (rNum * S.challengerRuin + rNum * (S.challengerWin - S.challengerRuin)) :=
          Nat.add_assoc _ _ _
      _ = (S.scale - rNum) * S.challengerWin + rNum * S.challengerWin := by
          rw [mul_sub_add_cancel_right hRuinLeWin]
      _ = S.scale * S.challengerWin := add_mul_sub_cancel_left hScale
      _ = S.scale * S.challengerStatusQuo +
            S.scale * (S.challengerWin - S.challengerStatusQuo) :=
          (mul_sub_add_cancel_right hSqLeWin).symm
  have hChalPref : challengerSqExpected S < challengerBrinkExpected S rNum :=
    (add_cancel_lt_iff hChalEq.symm).mpr hBelowChalThresh
  have hSplit : FiberSplit brinkTypeObs isCautiousType :=
    ⟨.cautious, .resolute, rfl, rfl, fun h => BrinkAdversaryType.noConfusion h⟩
  exact {
    riskWithinScale := hScale
    advPrefersConcession := hAdvPref
    challengerPrefersBrinkmanship := hChalPref
    unresolvedIntentUncertainty := hSplit
    noObsClosedIntentCert := fun cert hClosed =>
      (agree_refutes_closed_cert (Agree := fun a b => brinkTypeObs a = brinkTypeObs b)
        (PropU := isCautiousType) (u₁ := .cautious) (u₂ := .resolute)
        rfl rfl (fun h => BrinkAdversaryType.noConfusion h)
        cert hClosed).2.2
  }

/-- Joint non-trigger weight `(scale - pA) * (scale - pB)` under independent bilateral escalation
risk weights `(pA, pB)` out of `scale`. -/
def neitherTriggersWeight (scale pA pB : Nat) : Nat :=
  (scale - pA) * (scale - pB)

/-- Complementary accidental mutual-ruin weight `pA * scale + (scale - pA) * pB` on the
`scale * scale` product event space. -/
def ruinTriggerWeight (scale pA pB : Nat) : Nat :=
  pA * scale + (scale - pA) * pB

/-- Exact probability-weight partition on `scale * scale`. -/
theorem bilateral_weight_partition (scale pA pB : Nat)
    (hpA : pA ≤ scale) (hpB : pB ≤ scale) :
    neitherTriggersWeight scale pA pB + ruinTriggerWeight scale pA pB = scale * scale := by
  unfold neitherTriggersWeight ruinTriggerWeight
  calc (scale - pA) * (scale - pB) + (pA * scale + (scale - pA) * pB)
      = pA * scale + ((scale - pA) * (scale - pB) + (scale - pA) * pB) :=
        Nat.add_left_comm _ _ _
    _ = pA * scale + (scale - pA) * ((scale - pB) + pB) := by
        rw [Becoming.CoreHelpers.mul_add_nat]
    _ = pA * scale + (scale - pA) * scale := by
        rw [Becoming.Naturals.sub_add_cancel hpB]
    _ = (pA + (scale - pA)) * scale := (Becoming.add_mul_split pA (scale - pA) scale).symm
    _ = scale * scale := by rw [Becoming.Naturals.add_sub_of_le hpA]

/-- Bilateral expected return scaled by `scale * scale` under non-trigger standoff return
`standoff` and mutual-ruin return `ruin`. -/
def bilateralExpectedReturn (scale pA pB standoff ruin : Nat) : Nat :=
  neitherTriggersWeight scale pA pB * standoff + ruinTriggerWeight scale pA pB * ruin

/-- Safe restraint return scaled by `scale * scale`. -/
def bilateralRestraintScaled (scale restraint : Nat) : Nat :=
  (scale * scale) * restraint

/-- **Bilateral Brinkmanship Expected Ruin Threshold (`bilateral_brinkmanship_expected_ruin_threshold`, `0` axioms):**
Under bilateral accidental-trigger weights `(pA, pB)` on scale `scale` with `ruin ≤ restraint ≤ standoff`,
bilateral escalation falls strictly below safe restraint (`bilateralExpectedReturn < bilateralRestraintScaled`)
if and only if the expected accidental-ruin loss exceeds the non-trigger standoff surplus:
`neitherTriggersWeight * (standoff - restraint) < ruinTriggerWeight * (restraint - ruin)`. -/
theorem bilateral_brinkmanship_expected_ruin_threshold (scale pA pB standoff restraint ruin : Nat)
    (hpA : pA ≤ scale) (hpB : pB ≤ scale)
    (hRuinLe : ruin ≤ restraint) (hRestLe : restraint ≤ standoff) :
    bilateralExpectedReturn scale pA pB standoff ruin <
      bilateralRestraintScaled scale restraint ↔
    neitherTriggersWeight scale pA pB * (standoff - restraint) <
      ruinTriggerWeight scale pA pB * (restraint - ruin) := by
  have hPart := bilateral_weight_partition scale pA pB hpA hpB
  have hEq :
      bilateralExpectedReturn scale pA pB standoff ruin +
        ruinTriggerWeight scale pA pB * (restraint - ruin) =
      bilateralRestraintScaled scale restraint +
        neitherTriggersWeight scale pA pB * (standoff - restraint) := by
    unfold bilateralExpectedReturn bilateralRestraintScaled
    calc neitherTriggersWeight scale pA pB * standoff +
          ruinTriggerWeight scale pA pB * ruin +
          ruinTriggerWeight scale pA pB * (restraint - ruin)
        = neitherTriggersWeight scale pA pB * standoff +
            (ruinTriggerWeight scale pA pB * ruin +
              ruinTriggerWeight scale pA pB * (restraint - ruin)) :=
          Nat.add_assoc _ _ _
      _ = neitherTriggersWeight scale pA pB * standoff +
            ruinTriggerWeight scale pA pB * restraint := by
          rw [mul_sub_add_cancel_right hRuinLe]
      _ = (neitherTriggersWeight scale pA pB * restraint +
            neitherTriggersWeight scale pA pB * (standoff - restraint)) +
            ruinTriggerWeight scale pA pB * restraint := by
          rw [mul_sub_add_cancel_right hRestLe]
      _ = (neitherTriggersWeight scale pA pB * restraint +
            ruinTriggerWeight scale pA pB * restraint) +
            neitherTriggersWeight scale pA pB * (standoff - restraint) :=
          Nat.add_right_comm _ _ _
      _ = (neitherTriggersWeight scale pA pB + ruinTriggerWeight scale pA pB) * restraint +
            neitherTriggersWeight scale pA pB * (standoff - restraint) := by
          rw [← Becoming.add_mul_split]
      _ = (scale * scale) * restraint +
            neitherTriggersWeight scale pA pB * (standoff - restraint) := by
          rw [hPart]
  exact add_cancel_lt_iff hEq

/-- Concrete inverted-U brinkmanship witness: on `scale = 10`, moderate unilateral risk `rNum = 4`
extracts concession (`challengerSqExpected < challengerBrinkExpected`), while bilateral escalation
`(pA = 5, pB = 5)` drops expected return strictly below safe restraint. -/
def concreteBrinkScenario : BrinkmanshipScenario where
  scale := 10
  scalePos := Nat.succ_pos 9
  challengerWin := 10
  challengerStatusQuo := 5
  challengerRuin := 0
  advConcede := 4
  advStandSuccess := 6
  advRuin := 0
  challengerOrdering := ⟨Nat.succ_pos 4, Nat.lt_succ_of_le (Nat.le_add_right 5 4)⟩
  advOrdering := ⟨Nat.succ_pos 3, Nat.lt_succ_of_le (Nat.le_succ 4)⟩

theorem concrete_bilateral_brinkmanship_witness :
    BrinkmanshipConcessionWitness concreteBrinkScenario 4 ∧
    bilateralExpectedReturn 10 5 5 6 0 < bilateralRestraintScaled 10 4 := by
  refine ⟨?_, ?_⟩
  · exact brinkmanship_risk_extracts_concession concreteBrinkScenario
      (Nat.le_add_right 4 6)
      (Nat.lt_succ_of_le (Nat.le_add_right 20 3))
      (Nat.lt_succ_of_le (Nat.le_add_right 40 9))
  · exact (bilateral_brinkmanship_expected_ruin_threshold 10 5 5 6 4 0
      (Nat.le_add_right 5 5) (Nat.le_add_right 5 5)
      (Nat.zero_le 4) (Nat.le_add_right 4 2)).mpr
      (Nat.lt_succ_of_le (Nat.le_add_right 50 249))

/-! ## §3. True Bilateral Coupled OODA Interference & Invariant Fallback Guard -/

/-- Shared coupled OODA world state with regime flag `regime` and safety `reserve`. -/
structure OODAWorld where
  regime : Bool
  reserve : Nat

/-- Fast actor's pre-execution state mutation flipping `regime` while leaving `reserve` intact. -/
def fastActorMutate (w : OODAWorld) : OODAWorld :=
  { regime := !w.regime, reserve := w.reserve }

/-- Unguarded slow-actor execution of `planRegime` on `w`: safe if `w.regime = planRegime`, but
incurs mismatch drain `mismatchDrain` when fast-actor mutation invalidated the stale plan. -/
def unguardedSlowExec (mismatchDrain : Nat) (planRegime : Bool) (w : OODAWorld) : OODAWorld :=
  match Becoming.CoreHelpers.boolEq w.regime planRegime with
  | true => w
  | false => { regime := w.regime, reserve := w.reserve - mismatchDrain }

/-- Named Prop-witness (`Gate 3b`) for coupled OODA tempo interference across `DeadlineCore.CutAt`:
fast actor completes before cut `N` and mutates `w₀ ↦ w₁`, invalidating slow actor's stale plan
and breaching `floor ≤ reserve` upon slow execution. -/
structure CoupledOODAInterferenceWitness (Rec : Nat → Prop)
    (N t₀ δFast δSlow floor mismatchDrain : Nat) (w₀ : OODAWorld) : Prop where
  tempoDominance : δFast < δSlow
  fastInsideCut : Rec (t₀ + δFast)
  slowMissesCut : ¬ Rec (t₀ + δSlow)
  stalePlanSafeWithoutMutation : floor ≤ (unguardedSlowExec mismatchDrain w₀.regime w₀).reserve
  fastMutationInvalidatesPlan : (fastActorMutate w₀).regime ≠ w₀.regime
  stalePlanFailsAfterMutation :
    (unguardedSlowExec mismatchDrain w₀.regime (fastActorMutate w₀)).reserve < floor

/-- **Coupled OODA Tempo Invalidates Stale Plan (`coupled_ooda_tempo_invalidates_stale_plan`, `0` axioms):**
Under an antitone recoverability predicate `Rec` with `Becoming.DeadlineCore.CutAt Rec N`, if
`t₀ + δFast < N ≤ t₀ + δSlow` and `w₀.reserve < floor + mismatchDrain` while `floor ≤ w₀.reserve`:
1. Fast actor strictly precedes slow actor inside `CutAt` (`Rec (t₀ + δFast)` vs `¬ Rec (t₀ + δSlow)`);
2. Slow actor's observed plan `w₀.regime` is safe on unmutated `w₀`;
3. Fast actor's intervening mutation `fastActorMutate w₀` invalidates the stale plan and causes
   `unguardedSlowExec` to breach `floor`! -/
theorem coupled_ooda_tempo_invalidates_stale_plan {Rec : Nat → Prop}
    (hAnti : AntitoneNat Rec) {N t₀ δFast δSlow floor mismatchDrain : Nat}
    (cut : CutAt Rec N) (hFast : t₀ + δFast < N) (hSlow : N ≤ t₀ + δSlow)
    (w₀ : OODAWorld) (hFloorPos : 0 < floor) (hInitSafe : floor ≤ w₀.reserve)
    (hDrainBreach : w₀.reserve < floor + mismatchDrain) :
    CoupledOODAInterferenceWitness Rec N t₀ δFast δSlow floor mismatchDrain w₀ := by
  have hTempo : δFast < δSlow :=
    Becoming.Naturals.le_of_add_le_add_left (k := t₀) (Nat.lt_of_lt_of_le hFast hSlow)
  have hFastIn : Rec (t₀ + δFast) := (CutAt.turn_in_time_iff hAnti cut t₀ δFast).mpr hFast
  have hSlowOut : ¬ Rec (t₀ + δSlow) := CutAt.late_turn_fails hAnti cut hSlow
  have hSafeUnmut : floor ≤ (unguardedSlowExec mismatchDrain w₀.regime w₀).reserve := by
    unfold unguardedSlowExec
    rw [Becoming.CoreHelpers.boolEq_refl w₀.regime]
    exact hInitSafe
  have hInvReg : (fastActorMutate w₀).regime ≠ w₀.regime := by
    intro hEq
    cases hR : w₀.regime with
    | true =>
      have h0 : (!w₀.regime) = w₀.regime := hEq
      rw [hR] at h0
      exact Bool.noConfusion h0
    | false =>
      have h0 : (!w₀.regime) = w₀.regime := hEq
      rw [hR] at h0
      exact Bool.noConfusion h0
  have hBeqFalse : Becoming.CoreHelpers.boolEq (fastActorMutate w₀).regime w₀.regime = false := by
    unfold fastActorMutate
    cases hR : w₀.regime <;> rfl
  have hBreach : (unguardedSlowExec mismatchDrain w₀.regime (fastActorMutate w₀)).reserve < floor := by
    unfold unguardedSlowExec
    rw [hBeqFalse]
    show w₀.reserve - mismatchDrain < floor
    cases Nat.le_total mismatchDrain w₀.reserve with
    | inl hLe =>
      have hAdd : (w₀.reserve - mismatchDrain) + mismatchDrain < floor + mismatchDrain := by
        rw [Becoming.Naturals.sub_add_cancel hLe]
        exact hDrainBreach
      exact Nat.lt_of_add_lt_add_right hAdd
    | inr hGe =>
      rw [Becoming.sub_eq_zero_of_le hGe]
      exact hFloorPos
  exact {
    tempoDominance := hTempo
    fastInsideCut := hFastIn
    slowMissesCut := hSlowOut
    stalePlanSafeWithoutMutation := hSafeUnmut
    fastMutationInvalidatesPlan := hInvReg
    stalePlanFailsAfterMutation := hBreach
  }

/-- Concrete coupled OODA interference witness built on `Becoming.DeadlineCore.monotone_reserve_antitone`. -/
theorem coupled_ooda_interference_witness :
    CoupledOODAInterferenceWitness (fun step => 4 ≤ 10 - step) 7 1 2 6 4 3 ⟨true, 5⟩ := by
  have hAnti : AntitoneNat (fun step => 4 ≤ 10 - step) :=
    monotone_reserve_antitone (Nat.succ_pos 3) (Nat.le_add_right 4 6) (fun _ _ h => h)
  have hCut : CutAt (fun step => 4 ≤ 10 - step) 7 := by
    refine ⟨Nat.not_le_of_gt (Nat.lt_succ_self 3), fun n hn => ?_⟩
    exact (reserve_margin_viable_iff (Nat.succ_pos 3) (Nat.le_add_right 4 6)).mpr
      (Nat.le_of_lt_succ hn)
  exact coupled_ooda_tempo_invalidates_stale_plan hAnti hCut
    (Nat.lt_succ_of_le (Nat.le_add_right 3 3)) (Nat.le_refl 7)
    ⟨true, 5⟩ (Nat.succ_pos 3) (Nat.le_succ 4) (Nat.lt_succ_of_le (Nat.le_succ 5))

/-- State-invariant guarded slow-actor execution: validates current `w.regime == planRegime` at
execution time and routes any stale/invalidated plan to a state-invariant `fallback w`,
rescuing an arbitrary regime-conditional `normalExec : Bool → OODAWorld → OODAWorld` (including
`unguardedSlowExec mismatchDrain`). -/
def guardedSlowExec (normalExec : Bool → OODAWorld → OODAWorld) (fallbackExec : OODAWorld → OODAWorld)
    (planRegime : Bool) (w : OODAWorld) : OODAWorld :=
  match Becoming.CoreHelpers.boolEq w.regime planRegime with
  | true => normalExec planRegime w
  | false => fallbackExec w

/-- Coupled `(fastMut, guardedSlowExec)` process where each step first allows arbitrary fast-actor
mutation `fastMut` and then applies `guardedSlowExec` against any candidate `planRegime : Bool`. -/
def guardedOODAProcess (fastMut : OODAWorld → OODAWorld)
    (normalExec : Bool → OODAWorld → OODAWorld) (fallbackExec : OODAWorld → OODAWorld) :
    Process OODAWorld Bool :=
  ⟨fun w planRegime w' => w' = guardedSlowExec normalExec fallbackExec planRegime (fastMut w)⟩

/-- Named Prop-witness (`Gate 3b`) for the state-invariant fallback guard mitigating coupled OODA
disruption. -/
structure InvariantGuardMitigationWitness
    (fastMut : OODAWorld → OODAWorld) (normalExec : Bool → OODAWorld → OODAWorld)
    (fallbackExec : OODAWorld → OODAWorld) (floor : Nat) (w₀ : OODAWorld) : Prop where
  guardPreservesFloorClosed :
    Closed (procStepRel (guardedOODAProcess fastMut normalExec fallbackExec))
      (fun w => floor ≤ w.reserve)
  viabilityKernelHolds :
    Viability.Kernel (guardedOODAProcess fastMut normalExec fallbackExec)
      (fun w => floor ≤ w.reserve) w₀
  fallbackProtectsAnyStalePlan :
    ∀ w planRegime, (fastMut w).regime ≠ planRegime →
      floor ≤ w.reserve →
      floor ≤ (guardedSlowExec normalExec fallbackExec planRegime (fastMut w)).reserve

/-- **Invariant Guard Limits OODA Disruption (`invariant_guard_limits_ooda_disruption`, `0` axioms):**
Whenever `fastMut` and `fallbackExec` preserve `floor ≤ reserve`, and `normalExec p` is ONLY
required to preserve `floor ≤ reserve` on regime-matched states (`w.regime = p`, satisfied directly
by `unguardedSlowExec mismatchDrain`), equipping the slow actor with `guardedSlowExec` makes
`fun w => floor ≤ w.reserve` `Modal.Closed` under every coupled transition, preserves
`Becoming.Viability.Kernel` from `w₀`, and neutralizes stale-plan invalidation by routing every
mutated state `(fastMut w).regime ≠ planRegime` to `fallbackExec`. -/
theorem invariant_guard_limits_ooda_disruption
    (fastMut : OODAWorld → OODAWorld) (normalExec : Bool → OODAWorld → OODAWorld)
    (fallbackExec : OODAWorld → OODAWorld) (floor : Nat) (w₀ : OODAWorld)
    (hInit : floor ≤ w₀.reserve)
    (hFastSafe : ∀ w, floor ≤ w.reserve → floor ≤ (fastMut w).reserve)
    (hNormSafe : ∀ w p, w.regime = p → floor ≤ w.reserve → floor ≤ (normalExec p w).reserve)
    (hFallSafe : ∀ w, floor ≤ w.reserve → floor ≤ (fallbackExec w).reserve) :
    InvariantGuardMitigationWitness fastMut normalExec fallbackExec floor w₀ := by
  have hStepInv :
      ∀ w planRegime, floor ≤ w.reserve →
        floor ≤ (guardedSlowExec normalExec fallbackExec planRegime (fastMut w)).reserve := by
    intro w planRegime hW
    have hMut : floor ≤ (fastMut w).reserve := hFastSafe w hW
    unfold guardedSlowExec
    cases hEq : Becoming.CoreHelpers.boolEq (fastMut w).regime planRegime with
    | true =>
      exact hNormSafe (fastMut w) planRegime
        ((Becoming.CoreHelpers.boolEq_true_iff (fastMut w).regime planRegime).mp hEq) hMut
    | false => exact hFallSafe (fastMut w) hMut
  have hInv :
      Invariant (guardedOODAProcess fastMut normalExec fallbackExec) (fun w => floor ≤ w.reserve) := by
    intro w planRegime w' hStep hW
    rw [hStep]
    exact hStepInv w planRegime hW
  have hClosed :
      Closed (procStepRel (guardedOODAProcess fastMut normalExec fallbackExec))
        (fun w => floor ≤ w.reserve) :=
    closed_iff_process_invariant.mpr hInv
  have hCert :
      Viability.Certificate (guardedOODAProcess fastMut normalExec fallbackExec)
        (fun w => floor ≤ w.reserve) (fun w => floor ≤ w.reserve) :=
    ⟨fun _ h => h, hInv⟩
  exact {
    guardPreservesFloorClosed := hClosed
    viabilityKernelHolds := hCert.kernel hInit
    fallbackProtectsAnyStalePlan := fun w planRegime hNeq hW => by
      have hMut : floor ≤ (fastMut w).reserve := hFastSafe w hW
      unfold guardedSlowExec
      have hFalse : Becoming.CoreHelpers.boolEq (fastMut w).regime planRegime = false :=
        (Becoming.CoreHelpers.boolEq_false_iff (fastMut w).regime planRegime).mpr hNeq
      rw [hFalse]
      exact hFallSafe (fastMut w) hMut
  }

/-- Direct rescue of the failing `unguardedSlowExec mismatchDrain` executor under `guardedSlowExec`:
even when `w₀.reserve < floor + mismatchDrain`, wrapping `unguardedSlowExec mismatchDrain` with
a state-invariant fallback prevents reserve breach across arbitrary regime mutations. -/
theorem guarded_slow_exec_rescues_unguarded_executor
    (mismatchDrain floor : Nat) (w₀ : OODAWorld) (hInit : floor ≤ w₀.reserve) :
    InvariantGuardMitigationWitness fastActorMutate (unguardedSlowExec mismatchDrain)
      (fun w => w) floor w₀ := by
  refine invariant_guard_limits_ooda_disruption fastActorMutate (unguardedSlowExec mismatchDrain)
    (fun w => w) floor w₀ hInit (fun _ h => h) ?_ (fun _ h => h)
  intro w p hReg hRes
  unfold unguardedSlowExec
  rw [(Becoming.CoreHelpers.boolEq_true_iff w.regime p).mpr hReg]
  exact hRes

end ReflexiveEpistemicGame.BayesianSignalingBrinkmanshipAndCoupledOODA
