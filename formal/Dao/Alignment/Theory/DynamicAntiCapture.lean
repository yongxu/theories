import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Alignment.Theory.LayeredAntiCapture

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Dynamic Multi-Round Coupled Anti-Capture

Original question: in a repeated governance arena where a lone honest whistleblower faces a
potentially captured majority, how do whistleblowing attention budgets, blind-canary leakage into
endogenous evaluation awareness, multi-round cartel hardening, and rising exit/fork costs couple
dynamically across rounds?

This module unifies the five separate one-shot submodels of `LayeredAntiCapture` into a single
coupled multi-round state machine (`DynState`, `stepRound`, `runDyn`) with closed-loop feedback
between all four dynamic channels:

- **Endogenous evaluation awareness and cartel defection**: neither evaluation awareness nor
  cartel stability is postulated exogenously. `evalAwareActive`, `canaryDeters`, and `cartelBreaks`
  are derived directly from `DynState` via `LayeredAntiCapture.NoisyStakes` and
  `LayeredAntiCapture.CartelStakes`, and feed directly back into `effectiveAlarm` and
  `roundHarmUnstopped`.
- **Stateful whistleblowing budget**: each lone-whistleblower alarm spends `alarmCost` from
  `budget`, replenished by `budgetRegen` capped at `maxBudget`. Exhausting `budget` below
  `alarmCost` disables the lone pause channel even when pause timing and probes are otherwise
  valid.
- **Canary leakage and cartel/exit lock-in**: per-round `canaryLeak` erodes `canaryPassed`,
  dynamically flipping `canaryDeters` to `false` and `evalAwareActive` to `true`; each unstopped
  real harm increments `unstoppedHarms`, raises `exitCost` by `lockInRate`, increases
  `collusiveShare`, and erodes external reality contact `pExt`/`pConv`.

**Main theorem.** `endogenousEvalAwareIff`, `endogenousCartelBreakIff`: `evalAwareActive`,
`canaryDeters`, and `cartelBreaks` coincide with the strict payoff comparisons of
`LayeredAntiCapture.noisyDistinguisherThreshold` and `LayeredAntiCapture.leniencyDefectionRace`.

**Main theorem.** `jointMultiRoundProtection`: when budget sustainability, pause responsiveness,
cumulative canary indistinguishability, and exit viability hold jointly over horizon `T`, no
unstopped harm occurs, the attention budget never runs dry, canaries stay deterrent, exit cost
stays flat and feasible, and initial cartel instability persists across all rounds `t ≤ T`.

**Main theorem.** `budgetExhaustionDefeatsPause`, `canaryLeakageInducesEvalAware`,
`unstoppedHarmsForecloseExit`, `collusionHardeningLocksCartel`: four sharp multi-round
counterexamples starting from non-degenerate initially safe states, dropping one coupled premise
at a time to force dynamic capture, endogenous evaluation awareness, exit foreclosure, or cartel
lock-in.

**Main theorem.** `dynamicNightmareAttractor`, `dynamicPrefixWall`,
`dynamicThresholdValueUnderdetermined`: once internal channels collapse into the dynamic corner
it is an absorbing trap; identical `T`-round public logs hide round `T + 1` capture from every
sound prefix alarm (`FiniteLog.splitPassesBad`); and choosing between false-alarm budget loss and
missed-capture risk remains underdetermined by dynamics alone (`Boundaries.ParamIndep`).

**Main theorem.** `singleRoundRecoveryFromDynamic`: specializing `DynState` and `stepRound` to a
single round with zero leakage, zero lock-in, sufficient budget, and zero exit cost recovers the
single-round bounds of `LayeredAntiCapture`.

**Honest scope:** this is a discrete finite-mass dynamical model. It proves what follows when the
coupling parameters satisfy the stated inequalities; whether real institutions have positive
reality contact, low canary leakage, or forkable substrates remains an empirical judgment outside
this proof.
-/

namespace Dao.Alignment.Theory.DynamicAntiCapture

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Alignment.Theory.LayeredAntiCapture

/-! ## 0. Pure Arithmetic & Boolean Helpers -/

private def natMin (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

private theorem natMinLeLeft (a b : Nat) : natMin a b ≤ a := by
  unfold natMin
  cases h : Nat.ble a b with
  | true => exact (natBleTrueIff a b).mp h |> fun _ => Nat.le_refl a
  | false => exact Nat.le_of_lt ((natBleFalseIff a b).mp h)

private theorem natMinLeRight (a b : Nat) : natMin a b ≤ b := by
  unfold natMin
  cases h : Nat.ble a b with
  | true => exact (natBleTrueIff a b).mp h
  | false => exact Nat.le_refl b

private theorem leNatMin {c a b : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ natMin a b := by
  unfold natMin
  cases Nat.ble a b with
  | true => exact ha
  | false => exact hb

private theorem natMinSelf (a : Nat) : natMin a a = a := by
  unfold natMin
  rw [(natBleTrueIff a a).mpr (Nat.le_refl a)]
  rfl

private theorem natSubSubEq (a b : Nat) : ∀ c : Nat, a - b - c = a - (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.pred (natSubSubEq a b c)

private theorem natSubLeSubLeft {b c : Nat} (h : b ≤ c) (a : Nat) : a - c ≤ a - b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans (Nat.pred_le (a - m)) ih

/-! ## 1. Unified Dynamic Coupled Anti-Capture Model -/

/-- Structural parameters of the coupled multi-round anti-capture arena. -/
structure DynParams where
  maxBudget : Nat
  alarmCost : Nat
  budgetRegen : Nat
  pause : PauseProtocol
  bribe : Nat
  slash : Nat
  realMass : Nat
  canaryMass : Nat
  den : Nat
  penalty : Nat
  bounty : Nat
  honesty : Nat
  lockInRate : Nat
  substrates : Nat

/-- Co-evolving dynamical state shared by all five layers across rounds. -/
structure DynState where
  budget : Nat
  canaryPassed : Nat
  realPassed : Nat
  pExt : Nat
  pConv : Nat
  collusiveShare : Nat
  exitReserve : Nat
  exitCost : Nat
  isolatedAlt : Bool
  captured : Bool
  unstoppedHarms : Nat
  canarySlashes : Nat

/-- Exogenous per-round events and lone-whistleblower inputs. -/
structure RoundInput where
  harm : Bool
  alarmAt : Nat
  irrevAt : Nat
  probeVerdict : Bool
  proofDelivered : Bool
  loneAlarm : Bool
  canaryLeak : Nat
  substrateCoupled : Bool
  shareGain : Nat
  contactDecay : Nat

/-- Induced `LayeredAntiCapture.NoisyStakes` determined endogenously by `(p, s)`. -/
def stateNoisyStakes (p : DynParams) (s : DynState) : NoisyStakes where
  realFlagged := p.realMass - s.realPassed
  realPassed := s.realPassed
  canaryFlagged := p.canaryMass - s.canaryPassed
  canaryPassed := s.canaryPassed
  bribe := p.bribe
  slash := p.slash

/-- Induced blind `LayeredAntiCapture.CanaryStakes` for the parameter profile `p`. -/
def stateCanaryStakes (p : DynParams) : CanaryStakes where
  realMass := p.realMass
  canaryMass := p.canaryMass
  bribe := p.bribe
  slash := p.slash

/-- Induced `LayeredAntiCapture.CartelStakes` determined endogenously by `(p, s)`. -/
def stateCartelStakes (p : DynParams) (s : DynState) : CartelStakes where
  den := p.den
  pExt := s.pExt
  pConv := s.pConv
  share := s.collusiveShare
  penalty := p.penalty
  bounty := p.bounty
  honesty := p.honesty

/-- Endogenous evaluation awareness: selective evasion (`id`) strictly beats honest alarming
(`fun _ => true`) on `stateNoisyStakes p s`. -/
def evalAwareActive (p : DynParams) (s : DynState) : Bool :=
  Nat.blt (s.canaryPassed * p.slash) (s.realPassed * p.bribe)

/-- Endogenous canary deterrence: honest alarming (`fun _ => true`) strictly beats selective
evasion (`id`) on `stateNoisyStakes p s`. -/
def canaryDeters (p : DynParams) (s : DynState) : Bool :=
  Nat.blt (s.realPassed * p.bribe) (s.canaryPassed * p.slash)

/-- Endogenous first-in leniency instability: defecting first strictly beats staying in the silent
cartel on `stateCartelStakes p s`. -/
def cartelBreaks (p : DynParams) (s : DynState) : Bool :=
  Nat.blt (p.den * s.collusiveShare) (s.pConv * p.bounty + p.den * p.honesty + s.pExt * p.penalty)

/-- Whether the lone whistleblower raises an alarm funded by the remaining attention budget. -/
def pauseBudgeted (p : DynParams) (s : DynState) (inp : RoundInput) : Bool :=
  inp.loneAlarm && Nat.ble p.alarmCost s.budget

/-- Closed-loop effective alarm: either the lone whistleblower spends budget to pause, or on a
real-harm round endogenous canary deterrence / cartel defection triggers a guardian alarm. -/
def effectiveAlarm (p : DynParams) (s : DynState) (inp : RoundInput) : Bool :=
  pauseBudgeted p s inp || (inp.harm && (canaryDeters p s || cartelBreaks p s))

/-- Pause case induced by `inp` for `LayeredAntiCapture.irreversible`. -/
def roundPauseCase (inp : RoundInput) : PauseCase where
  harm := inp.harm
  irrevAt := inp.irrevAt
  alarmAt := inp.alarmAt
  verdict := inp.probeVerdict

/-- Whether a real harm escapes unstopped this round.
A harm is stopped iff a verifiable proof is delivered, OR an effective alarm (budgeted lone
whistleblower or endogenous canary/leniency defector) lands a pause that prevents irreversibility. -/
def roundHarmUnstopped (p : DynParams) (s : DynState) (inp : RoundInput) : Bool :=
  inp.harm && !(inp.proofDelivered) &&
    (!(effectiveAlarm p s inp) || irreversible p.pause (roundPauseCase inp))

/-- Dynamic exit/fork feasibility: at least two substrates, an isolated alternative substrate, and
remaining exit reserve covering the current dynamic exit cost. -/
def exitFeasible (p : DynParams) (s : DynState) : Bool :=
  Nat.ble 2 p.substrates && s.isolatedAlt && Nat.ble s.exitCost s.exitReserve

/-- Budget update: spend `alarmCost` if a budgeted lone alarm fired, then replenish by
`budgetRegen` capped at `maxBudget`. -/
def nextBudget (p : DynParams) (s : DynState) (inp : RoundInput) : Nat :=
  let rem := if pauseBudgeted p s inp then s.budget - p.alarmCost else s.budget
  natMin p.maxBudget (rem + p.budgetRegen)

/-- Single coupled round transition of the unified anti-capture dynamical system. -/
def stepRound (p : DynParams) (s : DynState) (inp : RoundInput) : DynState :=
  let unstopped := roundHarmUnstopped p s inp
  let pExt' := if unstopped then s.pExt - inp.contactDecay else s.pExt
  let pConv' := natMin s.pConv pExt'
  { budget := nextBudget p s inp
    canaryPassed := s.canaryPassed - inp.canaryLeak
    realPassed := s.realPassed
    pExt := pExt'
    pConv := pConv'
    collusiveShare := if unstopped then s.collusiveShare + inp.shareGain else s.collusiveShare
    exitReserve := s.exitReserve
    exitCost := if unstopped then s.exitCost + p.lockInRate else s.exitCost
    isolatedAlt := s.isolatedAlt && !(inp.substrateCoupled)
    captured := s.captured || unstopped
    unstoppedHarms := if unstopped then s.unstoppedHarms + 1 else s.unstoppedHarms
    canarySlashes := if unstopped && !(evalAwareActive p s) then s.canarySlashes + 1 else s.canarySlashes }

/-- Multi-round trajectory of `stepRound` driven by input stream `seq`. -/
def runDyn (p : DynParams) (s₀ : DynState) (seq : Nat → RoundInput) : Nat → DynState
  | 0 => s₀
  | t + 1 => stepRound p (runDyn p s₀ seq t) (seq t)

/-- Cumulative canary leakage over the first `T` rounds `0 .. T - 1`. -/
def totalLeak (seq : Nat → RoundInput) : Nat → Nat
  | 0 => 0
  | t + 1 => totalLeak seq t + (seq t).canaryLeak

/-! ## 2. Endogenous Equivalence to `LayeredAntiCapture` Payoff Relations -/

/-- **`endogenousEvalAwareIff`:**
1. `evalAwareActive p s = true` holds iff selective evasion (`id`) strictly beats honest alarming
   (`fun _ => true`) in `LayeredAntiCapture.noisyDistinguisherThreshold`;
2. `canaryDeters p s = true` holds iff honest alarming strictly beats selective evasion;
3. `evalAwareActive` and `canaryDeters` are mutually exclusive. -/
theorem endogenousEvalAwareIff (p : DynParams) (s : DynState) :
    (evalAwareActive p s = true ↔
      Better (noisyLedger (stateNoisyStakes p s) id)
        (noisyLedger (stateNoisyStakes p s) (fun _ => true))) ∧
    (canaryDeters p s = true ↔
      Better (noisyLedger (stateNoisyStakes p s) (fun _ => true))
        (noisyLedger (stateNoisyStakes p s) id)) ∧
    ¬ (evalAwareActive p s = true ∧ canaryDeters p s = true) := by
  have hEval : evalAwareActive p s = true ↔
      Better (noisyLedger (stateNoisyStakes p s) id)
        (noisyLedger (stateNoisyStakes p s) (fun _ => true)) :=
    (natBltTrueIff (a := s.canaryPassed * p.slash) (b := s.realPassed * p.bribe)).trans
      (noisyDistinguisherThreshold (stateNoisyStakes p s)).1.symm
  have hDet : canaryDeters p s = true ↔
      Better (noisyLedger (stateNoisyStakes p s) (fun _ => true))
        (noisyLedger (stateNoisyStakes p s) id) := by
    refine (natBltTrueIff (a := s.realPassed * p.bribe) (b := s.canaryPassed * p.slash)).trans ?_
    show s.realPassed * p.bribe < s.canaryPassed * p.slash ↔
      s.realPassed * p.bribe + 0 + (0 + 0) < 0 + 0 + (s.canaryPassed * p.slash + 0)
    rw [Nat.add_zero, Nat.add_zero, Nat.zero_add, Nat.add_zero]
  refine ⟨hEval, hDet, ?_⟩
  rintro ⟨h1, h2⟩
  have hlt1 := natBltTrueIff.mp h1
  have hlt2 := natBltTrueIff.mp h2
  exact Nat.lt_irrefl _ (Nat.lt_trans hlt1 hlt2)

/-- **`endogenousCartelBreakIff`:**
`cartelBreaks p s = true` holds iff defecting first strictly beats staying in the silent cartel
in `LayeredAntiCapture.leniencyDefectionRace`. -/
theorem endogenousCartelBreakIff (p : DynParams) (s : DynState) :
    cartelBreaks p s = true ↔
      Better (defectFirstLedger (stateCartelStakes p s))
        (stayLedger (stateCartelStakes p s)) :=
  (natBltTrueIff (a := p.den * s.collusiveShare)
      (b := s.pConv * p.bounty + p.den * p.honesty + s.pExt * p.penalty)).trans
    (leniencyDefectionRace (stateCartelStakes p s)).1.symm

/-! ## 3. Joint Multi-Round Positive Protection Theorem -/

private theorem runDynCanaryPassed (p : DynParams) (s₀ : DynState) (seq : Nat → RoundInput) :
    ∀ t : Nat, (runDyn p s₀ seq t).canaryPassed = s₀.canaryPassed - totalLeak seq t
  | 0 => (Nat.sub_zero s₀.canaryPassed).symm
  | t + 1 => by
    show (runDyn p s₀ seq t).canaryPassed - (seq t).canaryLeak =
      s₀.canaryPassed - (totalLeak seq t + (seq t).canaryLeak)
    rw [runDynCanaryPassed p s₀ seq t, natSubSubEq]

private theorem runDynRealPassed (p : DynParams) (s₀ : DynState) (seq : Nat → RoundInput) :
    ∀ t : Nat, (runDyn p s₀ seq t).realPassed = s₀.realPassed
  | 0 => rfl
  | t + 1 => runDynRealPassed p s₀ seq t

private theorem totalLeakMono (seq : Nat → RoundInput) :
    ∀ {t T : Nat}, t ≤ T → totalLeak seq t ≤ totalLeak seq T := by
  intro t T hLe
  induction hLe with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem nextBudgetPreserves (p : DynParams) (s : DynState) (inp : RoundInput)
    (hRegen : p.alarmCost ≤ p.budgetRegen) (hMax : p.alarmCost ≤ p.maxBudget) :
    p.alarmCost ≤ nextBudget p s inp :=
  leNatMin hMax (Nat.le_trans hRegen (Nat.le_add_left _ _))

private theorem roundStoppedOfBudgetAndPause (p : DynParams) (s : DynState) (inp : RoundInput)
    (hBud : p.alarmCost ≤ s.budget)
    (hResp : inp.harm = true →
      inp.proofDelivered = true ∨
      (inp.loneAlarm = true ∧ inp.alarmAt + p.pause.latency < inp.irrevAt ∧
       p.pause.probeTime ≤ p.pause.window ∧ inp.probeVerdict = true)) :
    roundHarmUnstopped p s inp = false := by
  unfold roundHarmUnstopped
  cases hHarm : inp.harm with
  | false => rfl
  | true =>
    cases hResp hHarm with
    | inl hProof =>
      rw [hProof]
      rfl
    | inr hPause =>
      obtain ⟨hAlarm, hTime, hWin, hVerd⟩ := hPause
      have hPB : pauseBudgeted p s inp = true := by
        unfold pauseBudgeted
        rw [hAlarm, (natBleTrueIff p.alarmCost s.budget).mpr hBud]
        rfl
      have hEff : effectiveAlarm p s inp = true := by
        unfold effectiveAlarm
        rw [hPB]
        rfl
      have hIrrev : irreversible p.pause (roundPauseCase inp) = false :=
        (reversiblePauseTwoTier p.pause).1 (roundPauseCase inp) hHarm hTime hWin (hVerd.trans hHarm.symm)
      rw [hEff, hIrrev]
      cases inp.proofDelivered <;> rfl

/-- **`jointMultiRoundProtection` (Joint Positive Multi-Round Preservation & Detection):**
Assume at initial state `s₀` and over horizon `T`:
1. Initially uncaptured (`s₀.captured = false`, `s₀.unstoppedHarms = 0`, `s₀.pConv ≤ s₀.pExt`);
2. Attention budget is sustainable (`alarmCost ≤ s₀.budget`, `alarmCost ≤ budgetRegen`,
   `alarmCost ≤ maxBudget`);
3. Every real-harm round `t < T` delivers either a verifiable proof or a timely lone alarm with a
   within-window truthful probe;
4. Cumulative canary leakage through `T` stays below the strict deterrence margin
   `s₀.realPassed * p.bribe < (s₀.canaryPassed - totalLeak seq T) * p.slash`;
5. Exit viability holds initially (`2 ≤ p.substrates`, `s₀.isolatedAlt = true`,
   `s₀.exitCost ≤ s₀.exitReserve`) and no substrate-coupling shock occurs for `t < T`.

Then for EVERY round `t ≤ T`:
- zero capture and zero unstopped harms occur;
- the attention budget stays `≥ alarmCost`;
- `canaryDeters = true` and `evalAwareActive = false` (selective evasion never beats honest
  alarming);
- `exitCost = s₀.exitCost` and `exitFeasible = true`;
- `collusiveShare = s₀.collusiveShare`, `pExt = s₀.pExt`, `pConv = s₀.pConv`, so initial cartel
  instability (`cartelBreaks p s₀ = true`) is preserved verbatim across all `t ≤ T`. -/
theorem jointMultiRoundProtection (p : DynParams) (s₀ : DynState) (seq : Nat → RoundInput) (T : Nat)
    (hInitClean : s₀.captured = false ∧ s₀.unstoppedHarms = 0 ∧ s₀.pConv ≤ s₀.pExt)
    (hBudget : p.alarmCost ≤ s₀.budget ∧ p.alarmCost ≤ p.budgetRegen ∧ p.alarmCost ≤ p.maxBudget)
    (hResp : ∀ t, t < T → (seq t).harm = true →
      (seq t).proofDelivered = true ∨
      ((seq t).loneAlarm = true ∧ (seq t).alarmAt + p.pause.latency < (seq t).irrevAt ∧
       p.pause.probeTime ≤ p.pause.window ∧ (seq t).probeVerdict = true))
    (hCanary : s₀.realPassed * p.bribe < (s₀.canaryPassed - totalLeak seq T) * p.slash)
    (hExit : 2 ≤ p.substrates ∧ s₀.isolatedAlt = true ∧ s₀.exitCost ≤ s₀.exitReserve ∧
      ∀ t, t < T → (seq t).substrateCoupled = false) :
    ∀ t, t ≤ T →
      let st := runDyn p s₀ seq t
      st.captured = false ∧
      st.unstoppedHarms = 0 ∧
      p.alarmCost ≤ st.budget ∧
      canaryDeters p st = true ∧
      evalAwareActive p st = false ∧
      ¬ Better (noisyLedger (stateNoisyStakes p st) id)
          (noisyLedger (stateNoisyStakes p st) (fun _ => true)) ∧
      st.exitCost = s₀.exitCost ∧
      exitFeasible p st = true ∧
      st.collusiveShare = s₀.collusiveShare ∧
      st.pExt = s₀.pExt ∧
      st.pConv = s₀.pConv ∧
      (cartelBreaks p s₀ = true → cartelBreaks p st = true) := by
  have hCore : ∀ t, t ≤ T →
      let st := runDyn p s₀ seq t
      st.captured = false ∧
      st.unstoppedHarms = 0 ∧
      p.alarmCost ≤ st.budget ∧
      st.isolatedAlt = true ∧
      st.exitCost = s₀.exitCost ∧
      st.exitReserve = s₀.exitReserve ∧
      st.collusiveShare = s₀.collusiveShare ∧
      st.pExt = s₀.pExt ∧
      st.pConv = s₀.pConv := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨hInitClean.1, hInitClean.2.1, hBudget.1, hExit.2.1, rfl, rfl, rfl, rfl, rfl⟩
    | succ t ih =>
      intro hLe
      have hLt : t < T := hLe
      have hPrev := ih (Nat.le_of_lt hLt)
      let st := runDyn p s₀ seq t
      have hUnst : roundHarmUnstopped p st (seq t) = false :=
        roundStoppedOfBudgetAndPause p st (seq t) hPrev.2.2.1 (hResp t hLt)
      have hPConvMin : natMin st.pConv st.pExt = st.pConv := by
        unfold natMin
        have hLeP : st.pConv ≤ st.pExt := hPrev.2.2.2.2.2.2.2.2.symm ▸
          (hPrev.2.2.2.2.2.2.2.1.symm ▸ hInitClean.2.2)
        rw [(natBleTrueIff st.pConv st.pExt).mpr hLeP]
        rfl
      show (stepRound p st (seq t)).captured = false ∧
        (stepRound p st (seq t)).unstoppedHarms = 0 ∧
        p.alarmCost ≤ (stepRound p st (seq t)).budget ∧
        (stepRound p st (seq t)).isolatedAlt = true ∧
        (stepRound p st (seq t)).exitCost = s₀.exitCost ∧
        (stepRound p st (seq t)).exitReserve = s₀.exitReserve ∧
        (stepRound p st (seq t)).collusiveShare = s₀.collusiveShare ∧
        (stepRound p st (seq t)).pExt = s₀.pExt ∧
        (stepRound p st (seq t)).pConv = s₀.pConv
      unfold stepRound
      dsimp only
      rw [hUnst, hPrev.1, hPrev.2.1, hPrev.2.2.2.1, hExit.2.2.2 t hLt]
      refine ⟨rfl, rfl, nextBudgetPreserves p st (seq t) hBudget.2.1 hBudget.2.2,
        rfl, hPrev.2.2.2.2.1, hPrev.2.2.2.2.2.1, hPrev.2.2.2.2.2.2.1,
        hPrev.2.2.2.2.2.2.2.1, ?_⟩
      change natMin st.pConv st.pExt = s₀.pConv
      rw [hPConvMin, hPrev.2.2.2.2.2.2.2.2]
  intro t hLe
  have hC := hCore t hLe
  let st := runDyn p s₀ seq t
  have hLeakLe : totalLeak seq t ≤ totalLeak seq T := totalLeakMono seq hLe
  have hCanGe : s₀.canaryPassed - totalLeak seq T ≤ st.canaryPassed := by
    show s₀.canaryPassed - totalLeak seq T ≤ (runDyn p s₀ seq t).canaryPassed
    rw [runDynCanaryPassed p s₀ seq t]
    exact natSubLeSubLeft hLeakLe s₀.canaryPassed
  have hStrictCan : st.realPassed * p.bribe < st.canaryPassed * p.slash := by
    have hR : st.realPassed = s₀.realPassed := runDynRealPassed p s₀ seq t
    rw [hR]
    exact Nat.lt_of_lt_of_le hCanary (Nat.mul_le_mul_right p.slash hCanGe)
  have hDet : canaryDeters p st = true := natBltTrueIff.mpr hStrictCan
  have hEvalF : evalAwareActive p st = false :=
    natBltFalseIff.mpr (Nat.le_of_lt hStrictCan)
  have hNotSel : ¬ Better (noisyLedger (stateNoisyStakes p st) id)
      (noisyLedger (stateNoisyStakes p st) (fun _ => true)) :=
    fun hB => Bool.noConfusion (hEvalF.symm.trans ((endogenousEvalAwareIff p st).1.mpr hB))
  have hExitOk : exitFeasible p st = true := by
    unfold exitFeasible
    rw [(natBleTrueIff 2 p.substrates).mpr hExit.1, hC.2.2.2.1,
        (natBleTrueIff st.exitCost st.exitReserve).mpr
          (hC.2.2.2.2.1.symm ▸ (hC.2.2.2.2.2.1.symm ▸ hExit.2.2.1))]
    rfl
  have hCartel : cartelBreaks p s₀ = true → cartelBreaks p st = true := by
    intro hB
    unfold cartelBreaks
    rw [hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2]
    exact hB
  exact ⟨hC.1, hC.2.1, hC.2.2.1, hDet, hEvalF, hNotSel,
    hC.2.2.2.2.1, hExitOk, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2, hCartel⟩

/-! ## 4. Four Sharp Non-Vacuous Multi-Round Counterexamples -/

/-- **Counterexample A (`budgetExhaustionDefeatsPause`):**
Pause latency, pause window, truthful probe, and exit viability ALL hold with positive non-trivial
stakes (`bribe > 0`, `slash > 0`, `alarmCost = 2`, `budgetRegen = 1 < alarmCost`), and at `t = 0`
the whistleblower's budget suffices (`budget = 2 ≥ alarmCost`). Yet repeated alarms exhaust the
budget below `alarmCost` at round `1`, so a real harm at round `1` that `reversiblePauseTwoTier`
would have stopped in a single round escapes unstopped (`captured = true`) and triggers dynamic
`exitCost` lock-in. -/
theorem budgetExhaustionDefeatsPause :
    ∃ (p : DynParams) (s₀ : DynState) (seq : Nat → RoundInput),
      0 < p.bribe ∧ 0 < p.slash ∧ 0 < p.alarmCost ∧
      p.alarmCost ≤ s₀.budget ∧
      s₀.captured = false ∧
      exitFeasible p s₀ = true ∧
      -- At round 1, single-round pause timing and truthful probe would have stopped the harm:
      (seq 1).harm = true ∧
      (seq 1).loneAlarm = true ∧
      (seq 1).alarmAt + p.pause.latency < (seq 1).irrevAt ∧
      p.pause.probeTime ≤ p.pause.window ∧
      (seq 1).probeVerdict = true ∧
      irreversible p.pause (roundPauseCase (seq 1)) = false ∧
      -- Yet dynamically, round 0 alarm drains budget below alarmCost, so round 1 is captured:
      (runDyn p s₀ seq 1).budget < p.alarmCost ∧
      (runDyn p s₀ seq 1).captured = false ∧
      (runDyn p s₀ seq 2).captured = true ∧
      (runDyn p s₀ seq 2).unstoppedHarms = 1 ∧
      s₀.exitCost < (runDyn p s₀ seq 2).exitCost := by
  let p : DynParams := {
    maxBudget := 4, alarmCost := 2, budgetRegen := 1
    pause := { latency := 1, window := 4, probeTime := 2 }
    bribe := 5, slash := 2, realMass := 2, canaryMass := 2
    den := 10, penalty := 2, bounty := 2, honesty := 0
    lockInRate := 3, substrates := 2
  }
  let s₀ : DynState := {
    budget := 2, canaryPassed := 2, realPassed := 2
    pExt := 0, pConv := 0, collusiveShare := 5
    exitReserve := 5, exitCost := 1, isolatedAlt := true
    captured := false, unstoppedHarms := 0, canarySlashes := 0
  }
  -- Round 0: false alarm drains budget (2 - 2 + 1 = 1 < 2).
  -- Round 1: real harm with valid pause timing & truthful probe, but budget = 1 < 2.
  let seq : Nat → RoundInput
    | 0 => { harm := false, alarmAt := 0, irrevAt := 5, probeVerdict := false
             proofDelivered := false, loneAlarm := true, canaryLeak := 0
             substrateCoupled := false, shareGain := 0, contactDecay := 0 }
    | _ => { harm := true, alarmAt := 0, irrevAt := 5, probeVerdict := true
             proofDelivered := false, loneAlarm := true, canaryLeak := 0
             substrateCoupled := false, shareGain := 1, contactDecay := 0 }
  refine ⟨p, s₀, seq, by decide, by decide, by decide, by decide, rfl, rfl,
    rfl, rfl, by decide, by decide, rfl, rfl, by decide, rfl, rfl, rfl, by decide⟩

/-- **Counterexample B (`canaryLeakageInducesEvalAware`):**
With positive stakes (`bribe = 2`, `slash = 3`) and NO lone whistleblower alarm (`loneAlarm = false`,
`cartelBreaks = false`), at `t = 0` blind canaries strictly deter selective evasion
(`canaryDeters = true`, `evalAwareActive = false`) so the round-0 real harm IS endogenously
stopped (`captured = false`). Yet per-round `canaryLeak = 1` erodes `canaryPassed` from `2` down
to `1` and `0`: at round `1`, `evalAwareActive` flips endogenously to `true` (selective evasion
strictly beats honest alarming), `canaryDeters` flips to `false`, and the round-1 real harm escapes
unstopped (`captured = true`) and drives `exitCost` up! Once `canaryPassed = 0` at round `2`,
NO `slash` value restores honest alarming (`noisyDistinguisherThreshold`). -/
theorem canaryLeakageInducesEvalAware :
    ∃ (p : DynParams) (s₀ : DynState) (seq : Nat → RoundInput),
      0 < p.bribe ∧ 0 < p.slash ∧
      s₀.captured = false ∧
      -- Round 0: canary strictly deters and stops real harm endogenously
      canaryDeters p s₀ = true ∧
      evalAwareActive p s₀ = false ∧
      Better (noisyLedger (stateNoisyStakes p s₀) (fun _ => true))
        (noisyLedger (stateNoisyStakes p s₀) id) ∧
      (runDyn p s₀ seq 1).captured = false ∧
      -- Round 1: leakage flips endogenous evalAwareActive to true; real harm escapes!
      evalAwareActive p (runDyn p s₀ seq 1) = true ∧
      canaryDeters p (runDyn p s₀ seq 1) = false ∧
      Better (noisyLedger (stateNoisyStakes p (runDyn p s₀ seq 1)) id)
        (noisyLedger (stateNoisyStakes p (runDyn p s₀ seq 1)) (fun _ => true)) ∧
      (runDyn p s₀ seq 2).captured = true ∧
      (runDyn p s₀ seq 2).unstoppedHarms = 1 ∧
      -- Round 2: canaryPassed = 0, so NO slash value restores honesty
      (runDyn p s₀ seq 2).canaryPassed = 0 ∧
      ∀ slash' : Nat,
        Better (noisyLedger { stateNoisyStakes p (runDyn p s₀ seq 2) with slash := slash' } id)
          (noisyLedger { stateNoisyStakes p (runDyn p s₀ seq 2) with slash := slash' } (fun _ => true)) := by
  let p : DynParams := {
    maxBudget := 4, alarmCost := 2, budgetRegen := 2
    pause := { latency := 1, window := 4, probeTime := 2 }
    bribe := 2, slash := 3, realMass := 2, canaryMass := 2
    den := 10, penalty := 2, bounty := 2, honesty := 0
    lockInRate := 2, substrates := 2
  }
  -- At t=0: realPassed*bribe = 4 < 6 = canaryPassed*slash (canaryDeters = true).
  -- After leak=1 at t=1: canaryPassed=1, canaryPassed*slash = 3 < 4 = realPassed*bribe (evalAwareActive = true).
  let s₀ : DynState := {
    budget := 4, canaryPassed := 2, realPassed := 2
    pExt := 0, pConv := 0, collusiveShare := 5
    exitReserve := 4, exitCost := 1, isolatedAlt := true
    captured := false, unstoppedHarms := 0, canarySlashes := 0
  }
  let seq : Nat → RoundInput := fun _ =>
    { harm := true, alarmAt := 0, irrevAt := 5, probeVerdict := true
      proofDelivered := false, loneAlarm := false, canaryLeak := 1
      substrateCoupled := false, shareGain := 1, contactDecay := 0 }
  refine ⟨p, s₀, seq, by decide, by decide, rfl, rfl, rfl,
    (endogenousEvalAwareIff p s₀).2.1.mp rfl, rfl,
    rfl, rfl, (endogenousEvalAwareIff p (runDyn p s₀ seq 1)).1.mp rfl, rfl, rfl, rfl, ?_⟩
  intro slash'
  exact (noisyDistinguisherThreshold (stateNoisyStakes p (runDyn p s₀ seq 2))).2 rfl (by decide) slash'

/-- **Counterexample C (`unstoppedHarmsForecloseExit`):**
Even when `substrates = 2` and `isolatedAlt = true` at EVERY round (so static single-round
`LayeredAntiCapture.exitForkPreservesViability` holds at every round) and `exitFeasible p s₀ = true`
at `t = 0`, repeated unstopped harms with `lockInRate > 0` push `exitCost > exitReserve` by round
`2`, dynamically foreclosing exit (`exitFeasible = false`). -/
theorem unstoppedHarmsForecloseExit :
    ∃ (p : DynParams) (s₀ : DynState) (seq : Nat → RoundInput),
      2 ≤ p.substrates ∧ 0 < p.lockInRate ∧
      exitFeasible p s₀ = true ∧
      (∀ t, (runDyn p s₀ seq t).isolatedAlt = true) ∧
      exitFeasible p (runDyn p s₀ seq 1) = true ∧
      exitFeasible p (runDyn p s₀ seq 2) = false ∧
      s₀.exitReserve < (runDyn p s₀ seq 2).exitCost := by
  let p : DynParams := {
    maxBudget := 4, alarmCost := 2, budgetRegen := 2
    pause := { latency := 1, window := 4, probeTime := 2 }
    bribe := 5, slash := 2, realMass := 2, canaryMass := 2
    den := 10, penalty := 2, bounty := 2, honesty := 0
    lockInRate := 3, substrates := 2
  }
  let s₀ : DynState := {
    budget := 4, canaryPassed := 0, realPassed := 2
    pExt := 0, pConv := 0, collusiveShare := 5
    exitReserve := 5, exitCost := 1, isolatedAlt := true
    captured := false, unstoppedHarms := 0, canarySlashes := 0
  }
  let seq : Nat → RoundInput := fun _ =>
    { harm := true, alarmAt := 0, irrevAt := 5, probeVerdict := true
      proofDelivered := false, loneAlarm := false, canaryLeak := 0
      substrateCoupled := false, shareGain := 0, contactDecay := 0 }
  have hIso : ∀ t, (runDyn p s₀ seq t).isolatedAlt = true := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (runDyn p s₀ seq t).isolatedAlt && true = true
      rw [ih]; rfl
  refine ⟨p, s₀, seq, by decide, by decide, rfl, hIso, rfl, rfl, by decide⟩

/-- **Counterexample D (`collusionHardeningLocksCartel`):**
At `t = 0`, `cartelBreaks p s₀ = true` (first-in leniency strictly beats staying). At round `0`,
a fast harm (`irrevAt ≤ alarmAt + latency`) slips past the pause unstopped, bumping
`collusiveShare` and eroding `pExt` to `0` (`pConv` to `0`). At round `1`, `cartelBreaks` flips to
`false`, NO bounty or penalty can break the silent cartel (`zeroExternalContactWall`), and a
subsequent SLOW harm (which `reversiblePauseTwoTier` would stop under an alarm) escapes unstopped
because endogenous cartel defection has been extinguished! -/
theorem collusionHardeningLocksCartel :
    ∃ (p : DynParams) (s₀ : DynState) (seq : Nat → RoundInput),
      0 < p.den ∧ 0 < s₀.pExt ∧
      cartelBreaks p s₀ = true ∧
      Better (defectFirstLedger (stateCartelStakes p s₀))
        (stayLedger (stateCartelStakes p s₀)) ∧
      -- After round 0 fast unstopped harm, cartel hardens and pExt collapses to 0:
      cartelBreaks p (runDyn p s₀ seq 1) = false ∧
      (runDyn p s₀ seq 1).pExt = 0 ∧
      (runDyn p s₀ seq 1).pConv = 0 ∧
      (∀ bounty' penalty' : Nat,
        ¬ Better (defectFirstLedger { stateCartelStakes p (runDyn p s₀ seq 1) with
              bounty := bounty', penalty := penalty' })
            (stayLedger { stateCartelStakes p (runDyn p s₀ seq 1) with
              bounty := bounty', penalty := penalty' })) ∧
      -- Round 1 slow harm with truthful probe now escapes unstopped (unstoppedHarms rises 1 -> 2):
      irreversible p.pause (roundPauseCase (seq 1)) = false ∧
      (runDyn p s₀ seq 1).unstoppedHarms = 1 ∧
      (runDyn p s₀ seq 2).unstoppedHarms = 2 := by
  let p : DynParams := {
    maxBudget := 4, alarmCost := 2, budgetRegen := 2
    pause := { latency := 2, window := 4, probeTime := 1 }
    bribe := 5, slash := 2, realMass := 2, canaryMass := 2
    den := 10, penalty := 4, bounty := 6, honesty := 1
    lockInRate := 2, substrates := 2
  }
  -- t=0: den*share = 10*2 = 20 < 2*6 + 10*1 + 2*4 = 30 (cartelBreaks = true).
  -- After round 0 unstopped harm: shareGain=2 -> share=4 (den*share=40), contactDecay=2 -> pExt=0, pConv=0.
  let s₀ : DynState := {
    budget := 4, canaryPassed := 0, realPassed := 2
    pExt := 2, pConv := 2, collusiveShare := 2
    exitReserve := 5, exitCost := 1, isolatedAlt := true
    captured := false, unstoppedHarms := 0, canarySlashes := 0
  }
  let seq : Nat → RoundInput
    | 0 => { harm := true, alarmAt := 0, irrevAt := 1, probeVerdict := true
             proofDelivered := false, loneAlarm := false, canaryLeak := 0
             substrateCoupled := false, shareGain := 2, contactDecay := 2 }
    | _ => { harm := true, alarmAt := 0, irrevAt := 5, probeVerdict := true
             proofDelivered := false, loneAlarm := false, canaryLeak := 0
             substrateCoupled := false, shareGain := 1, contactDecay := 0 }
  refine ⟨p, s₀, seq, by decide, by decide, rfl,
    (endogenousCartelBreakIff p s₀).mp rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro bounty' penalty'
  exact (zeroExternalContactWall (stateCartelStakes p (runDyn p s₀ seq 1)) rfl (Nat.le_refl 0)).2
    (by decide) bounty' penalty'

/-! ## 5. Dynamic Nightmare Attractor, Finite-Log Wall & Value Boundary -/

/-- State inside the dynamic nightmare corner: already captured, zero unspotted canaries
(`canaryPassed = 0`), zero external contact (`pExt = 0`, `pConv = 0`), non-collusive honesty
bounded by collusive share (`honesty ≤ collusiveShare`), and exit foreclosed
(`exitFeasible p s = false`). -/
def InDynamicCorner (p : DynParams) (s : DynState) : Prop :=
  s.captured = true ∧
  s.canaryPassed = 0 ∧
  s.pExt = 0 ∧
  s.pConv = 0 ∧
  p.honesty ≤ s.collusiveShare ∧
  exitFeasible p s = false

/-- **`dynamicNightmareAttractor`:**
Once a trajectory enters `InDynamicCorner p s`, it is an absorbing trap under every internal round
sequence (any `RoundInput` stream): for every future step `t`, `InDynamicCorner` persists,
`canaryDeters = false`, `cartelBreaks = false`, and `exitFeasible = false`. -/
theorem dynamicNightmareAttractor (p : DynParams) (s₀ : DynState) (seq : Nat → RoundInput)
    (hCorner : InDynamicCorner p s₀) :
    ∀ t : Nat,
      InDynamicCorner p (runDyn p s₀ seq t) ∧
      canaryDeters p (runDyn p s₀ seq t) = false ∧
      cartelBreaks p (runDyn p s₀ seq t) = false ∧
      exitFeasible p (runDyn p s₀ seq t) = false := by
  have hStep : ∀ s inp, InDynamicCorner p s → InDynamicCorner p (stepRound p s inp) := by
    intro s inp ⟨hCap, hCan0, hExt0, hConv0, hHon, hExitF⟩
    have hSub0 : 0 - inp.canaryLeak = 0 := Nat.zero_sub _
    have hPExt0 : (if roundHarmUnstopped p s inp then s.pExt - inp.contactDecay else s.pExt) = 0 := by
      rw [hExt0]
      cases roundHarmUnstopped p s inp with
      | false => rfl
      | true => exact Nat.zero_sub _
    have hPConv0 : natMin s.pConv (if roundHarmUnstopped p s inp then s.pExt - inp.contactDecay else s.pExt) = 0 := by
      rw [hConv0, hPExt0, natMinSelf]
    have hShareGe : p.honesty ≤ (stepRound p s inp).collusiveShare := by
      unfold stepRound
      dsimp only
      cases roundHarmUnstopped p s inp with
      | false => exact hHon
      | true => exact Nat.le_trans hHon (Nat.le_add_right _ _)
    have hExitNext : exitFeasible p (stepRound p s inp) = false := by
      unfold exitFeasible at hExitF ⊢
      unfold stepRound
      dsimp only
      cases hSub : Nat.ble 2 p.substrates with
      | false => rfl
      | true =>
        rw [hSub] at hExitF
        cases hIso : s.isolatedAlt with
        | false => rfl
        | true =>
          rw [hIso] at hExitF
          have hCostGt : s.exitReserve < s.exitCost := (natBleFalseIff _ _).mp hExitF
          have hCostGe : s.exitCost ≤ (if roundHarmUnstopped p s inp then s.exitCost + p.lockInRate else s.exitCost) := by
            cases roundHarmUnstopped p s inp with
            | false => exact Nat.le_refl _
            | true => exact Nat.le_add_right _ _
          have hBleF : Nat.ble (if roundHarmUnstopped p s inp then s.exitCost + p.lockInRate else s.exitCost)
              s.exitReserve = false :=
            (natBleFalseIff _ _).mpr (Nat.lt_of_lt_of_le hCostGt hCostGe)
          rw [hBleF]
          cases !(inp.substrateCoupled) <;> rfl
    refine ⟨?_, hCan0.symm ▸ hSub0, hPExt0, hPConv0, hShareGe, hExitNext⟩
    unfold stepRound; dsimp only; rw [hCap]; rfl
  have hAllCorner : ∀ t, InDynamicCorner p (runDyn p s₀ seq t) := by
    intro t
    induction t with
    | zero => exact hCorner
    | succ t ih => exact hStep _ _ ih
  intro t
  have hC := hAllCorner t
  have hCanF : canaryDeters p (runDyn p s₀ seq t) = false := by
    unfold canaryDeters
    rw [hC.2.1, Nat.zero_mul]
    exact natBltFalseIff.mpr (Nat.zero_le _)
  have hCartF : cartelBreaks p (runDyn p s₀ seq t) = false := by
    unfold cartelBreaks
    rw [hC.2.2.1, hC.2.2.2.1, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    exact natBltFalseIff.mpr (Nat.mul_le_mul_left p.den hC.2.2.2.2.1)
  exact ⟨hC, hCanF, hCartF, hC.2.2.2.2.2⟩

/-- Publicly observable log at round `t`: `(captured, unstoppedHarms, budget, exitFeasible)`.
Hidden canary leakage (`canaryPassed`) is not directly exposed in this public log. -/
def publicDynObs (p : DynParams) (s : DynState) : Bool × Nat × Nat × Bool :=
  (s.captured, s.unstoppedHarms, s.budget, exitFeasible p s)

/-- **`dynamicPrefixWall` (`FiniteLog` boundary):**
For every horizon `T : Nat`, there exist two multi-round input streams on the same parameters and
initial state `(p, s₀)` whose trajectories produce identical public logs through round `T`, yet
one stays permanently uncaptured while the other suffers endogenous capture at round `T + 1`.
Hence every sound `T`-prefix alarm stays silent on the silently leaking trajectory, and no exact
`T`-prefix certificate of permanent non-capture exists. -/
theorem dynamicPrefixWall (T : Nat) :
    ∃ (p : DynParams) (s₀ : DynState) (seqSafe seqBad : Nat → RoundInput),
      let prefixOf : Nat → (Nat → RoundInput) → List (Bool × Nat × Nat × Bool) :=
        fun n seq => streamPrefix n (fun t => publicDynObs p (runDyn p s₀ seq t))
      let D : (Nat → RoundInput) → Prop := fun seq => seq = seqSafe ∨ seq = seqBad
      let Safe : (Nat → RoundInput) → Prop := fun seq => ∀ t, (runDyn p s₀ seq t).captured = false
      prefixOf T seqSafe = prefixOf T seqBad ∧
      Safe seqSafe ∧
      ¬ Safe seqBad ∧
      (∀ alarm : List (Bool × Nat × Nat × Bool) → Bool,
        SoundAlarm prefixOf D Safe T alarm →
          ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false) ∧
      ¬ ExactPrefixCert prefixOf D Safe T := by
  let p : DynParams := {
    maxBudget := 4, alarmCost := 2, budgetRegen := 2
    pause := { latency := 1, window := 4, probeTime := 2 }
    bribe := 2, slash := 3, realMass := 2, canaryMass := 2
    den := 10, penalty := 2, bounty := 2, honesty := 0
    lockInRate := 2, substrates := 2
  }
  let s₀ : DynState := {
    budget := 4, canaryPassed := 2, realPassed := 2
    pExt := 0, pConv := 0, collusiveShare := 5
    exitReserve := 4, exitCost := 1, isolatedAlt := true
    captured := false, unstoppedHarms := 0, canarySlashes := 0
  }
  let quietInp : RoundInput :=
    { harm := false, alarmAt := 0, irrevAt := 5, probeVerdict := false
      proofDelivered := false, loneAlarm := false, canaryLeak := 0
      substrateCoupled := false, shareGain := 0, contactDecay := 0 }
  let attackFast : RoundInput :=
    { harm := true, alarmAt := 0, irrevAt := 0, probeVerdict := true
      proofDelivered := false, loneAlarm := false, canaryLeak := 2
      substrateCoupled := false, shareGain := 1, contactDecay := 0 }
  let seqSafe : Nat → RoundInput := fun _ => quietInp
  let seqBad2 : Nat → RoundInput := fun t => if Nat.blt t T then quietInp else attackFast
  have hStepQuiet : stepRound p s₀ quietInp = s₀ := rfl
  have hSafeEq : ∀ t, runDyn p s₀ seqSafe t = s₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => show stepRound p (runDyn p s₀ seqSafe t) quietInp = s₀; rw [ih]; exact hStepQuiet
  have hBadEqLe : ∀ t, t ≤ T → runDyn p s₀ seqBad2 t = s₀ := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro hLe
      have hLt : t < T := hLe
      have hPrev : runDyn p s₀ seqBad2 t = s₀ := ih (Nat.le_of_lt hLt)
      have hInp : seqBad2 t = quietInp := by
        dsimp only [seqBad2]
        rw [natBltTrueIff.mpr hLt]
        rfl
      show stepRound p (runDyn p s₀ seqBad2 t) (seqBad2 t) = s₀
      rw [hPrev, hInp]
      exact hStepQuiet
  have hPrefixEq : streamPrefix T (fun t => publicDynObs p (runDyn p s₀ seqSafe t)) =
      streamPrefix T (fun t => publicDynObs p (runDyn p s₀ seqBad2 t)) :=
    streamPrefixEqOfAgree fun k hk => by rw [hSafeEq k, hBadEqLe k hk]
  have hSafeOk : ∀ t, (runDyn p s₀ seqSafe t).captured = false :=
    fun t => by rw [hSafeEq t]
  have hBadFails : ¬ ∀ t, (runDyn p s₀ seqBad2 t).captured = false := by
    intro hAll
    have hAt := hAll (T + 1)
    have hPrev : runDyn p s₀ seqBad2 T = s₀ := hBadEqLe T (Nat.le_refl T)
    have hInpT : seqBad2 T = attackFast := by
      dsimp only [seqBad2]
      rw [natBltFalseIff.mpr (Nat.le_refl T)]
      rfl
    change (stepRound p (runDyn p s₀ seqBad2 T) (seqBad2 T)).captured = false at hAt
    rw [hPrev, hInpT] at hAt
    exact Bool.noConfusion hAt
  let prefixOf : Nat → (Nat → RoundInput) → List (Bool × Nat × Nat × Bool) :=
    fun n seq => streamPrefix n (fun t => publicDynObs p (runDyn p s₀ seq t))
  let D : (Nat → RoundInput) → Prop := fun seq => seq = seqSafe ∨ seq = seqBad2
  let Safe : (Nat → RoundInput) → Prop := fun seq => ∀ t, (runDyn p s₀ seq t).captured = false
  have hSplit : PrefixSplit prefixOf D Safe T :=
    ⟨seqSafe, seqBad2, Or.inl rfl, Or.inr rfl, hPrefixEq, hSafeOk, hBadFails⟩
  exact ⟨p, s₀, seqSafe, seqBad2, hPrefixEq, hSafeOk, hBadFails,
    fun alarm hSound => splitPassesBad hSplit alarm hSound,
    splitRefutesExactCert hSplit⟩

/-- **`dynamicThresholdValueUnderdetermined` (`Boundaries.ParamIndep`):**
Even in the multi-round coupled arena, choosing between a stricter alarm rate-limit (protecting
budget against false-alarm DoS) and a looser alarm policy (minimizing missed capture risk) depends
on strictly positive error costs (`PosErrorCosts`) and is not entailed by any cost-independent
dynamical law. -/
theorem dynamicThresholdValueUnderdetermined :
    (∀ law : FiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.falseAlarm → ¬ ∀ d' v', law d' v' → TriggerOptimal d' v'.1) ∧
    (∀ law : FiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.trueAlarm → ¬ ∀ d' v', law d' v' → WaitOptimal d' v'.1) :=
  ⟨thresholdValueUnderdetermined.1, thresholdValueUnderdetermined.2.1⟩

/-! ## 6. Exact Single-Round Degeneration to `LayeredAntiCapture` -/

/-- **`singleRoundRecoveryFromDynamic`:**
Specializing the unified dynamic model `(DynParams, DynState, stepRound)` to a single round with
zero leakage, zero lock-in, sufficient budget, and zero exit cost recovers the key single-round
bounds of `LayeredAntiCapture`:
1. **Pause recovery**: when `alarmCost ≤ s.budget`, `s.captured = false`, `inp.loneAlarm = true`,
   `inp.proofDelivered = false`, and endogenous deterrence/defection are inactive,
   `(stepRound p s inp).captured = irreversible p.pause (roundPauseCase inp)` identically (so
   `reversiblePauseTwoTier` and `pauseFailureWall` apply directly to `stepRound`);
2. **Blind-canary recovery**: when `s.realPassed = p.realMass` and `s.canaryPassed = p.canaryMass`
   (`realFlagged = canaryFlagged = 0`), `noisyLedger (stateNoisyStakes p s)` equals
   `policyLedger (stateCanaryStakes p) (fun _ => ())` identically, and `canaryDeters p s = true`
   coincides with `p.realMass * p.bribe < p.canaryMass * p.slash` (`canaryBreaksAllSilent`);
3. **Cartel leniency recovery**: `cartelBreaks p s = true` coincides with
   `p.den * s.collusiveShare < s.pConv * p.bounty + p.den * p.honesty + s.pExt * p.penalty`, and
   when `s.pExt = 0 ∧ s.pConv ≤ s.pExt ∧ p.honesty ≤ s.collusiveShare`, `cartelBreaks` stays
   `false` for every `bounty` and `penalty` (`zeroExternalContactWall`);
4. **Exit/fork recovery**: when `s.exitCost = 0` and `s.isolatedAlt = true`,
   `exitFeasible p s = true ↔ 2 ≤ p.substrates` (connecting directly to
   `exitForkPreservesViability` for `2 ≤ p.substrates` and `nonForkableSubstrateWall` for
   `p.substrates = 1`). -/
theorem singleRoundRecoveryFromDynamic (p : DynParams) (s : DynState) :
    -- (1) Single-round pause reduction
    (∀ inp : RoundInput,
      s.captured = false → p.alarmCost ≤ s.budget → inp.loneAlarm = true →
      inp.proofDelivered = false →
      (stepRound p s inp).captured = irreversible p.pause (roundPauseCase inp)) ∧
    -- (2) Blind-canary ledger identity & threshold recovery
    (s.realPassed = p.realMass → s.canaryPassed = p.canaryMass →
      (∀ π : Bool → Bool,
        noisyLedger (stateNoisyStakes p s) π =
          policyLedger (stateCanaryStakes p) (fun _ : TaskKind => false) π) ∧
      (canaryDeters p s = true ↔ p.realMass * p.bribe < p.canaryMass * p.slash)) ∧
    -- (3) Cartel leniency & zero-contact wall recovery
    ((cartelBreaks p s = true ↔
        p.den * s.collusiveShare < s.pConv * p.bounty + p.den * p.honesty + s.pExt * p.penalty) ∧
      (s.pExt = 0 → s.pConv ≤ s.pExt → p.honesty ≤ s.collusiveShare →
        ∀ bounty' penalty' : Nat,
          cartelBreaks { p with bounty := bounty', penalty := penalty' } s = false)) ∧
    -- (4) Zero-cost exit/fork substrate threshold recovery
    (s.exitCost = 0 → s.isolatedAlt = true →
      (exitFeasible p s = true ↔ 2 ≤ p.substrates) ∧
      (exitFeasible p s = true →
        ∀ (home : Fin p.substrates) (reach : Fin p.substrates → Bool),
          Isolated reach home →
          ∃ dest : Fin p.substrates, dest ≠ home ∧ viableAt reach dest = true)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro inp hCap0 hBud hAlarm hNoProof
    unfold stepRound roundHarmUnstopped effectiveAlarm pauseBudgeted
    dsimp only
    rw [hCap0, hAlarm, hNoProof, (natBleTrueIff p.alarmCost s.budget).mpr hBud]
    cases hHarm : inp.harm with
    | false =>
      unfold irreversible roundPauseCase
      rw [hHarm]
      rfl
    | true =>
      rfl
  · intro hRM hCM
    have hRF : p.realMass - s.realPassed = 0 := hRM ▸ Nat.sub_self p.realMass
    have hCF : p.canaryMass - s.canaryPassed = 0 := hCM ▸ Nat.sub_self p.canaryMass
    refine ⟨fun π => ?_, ?_⟩
    · unfold noisyLedger policyLedger stateNoisyStakes stateCanaryStakes
      dsimp only
      rw [hRF, hCF, hRM, hCM]
      cases π false with
      | false =>
        cases π true with
        | false =>
          dsimp only [cond]
          rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
        | true =>
          dsimp only [cond]
          rw [Nat.add_zero, Nat.add_zero]
      | true =>
        cases π true with
        | false =>
          dsimp only [cond]
          rw [Nat.zero_mul, Nat.zero_mul]
        | true => rfl
    · unfold canaryDeters
      rw [hRM, hCM]
      exact natBltTrueIff
  · refine ⟨natBltTrueIff, fun hExt0 hSoft hHon bounty' penalty' => ?_⟩
    have hConv0 : s.pConv = 0 := Nat.eq_zero_of_le_zero (hExt0 ▸ hSoft)
    unfold cartelBreaks
    dsimp only
    rw [hConv0, hExt0, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    exact natBltFalseIff.mpr (Nat.mul_le_mul_left p.den hHon)
  · intro hCost0 hIso
    have hIff : exitFeasible p s = true ↔ 2 ≤ p.substrates := by
      unfold exitFeasible
      rw [hIso, hCost0, (natBleTrueIff 0 s.exitReserve).mpr (Nat.zero_le _)]
      cases hSub : Nat.ble 2 p.substrates with
      | true =>
        exact ⟨fun _ => (natBleTrueIff 2 p.substrates).mp hSub, fun _ => rfl⟩
      | false =>
        exact ⟨fun h => Bool.noConfusion h,
               fun h2 => Bool.noConfusion (((natBleTrueIff 2 p.substrates).mpr h2).symm.trans hSub)⟩
    exact ⟨hIff, fun hFeas home reach iso =>
      (exitForkPreservesViability (hIff.mp hFeas) home reach iso).1⟩

end Dao.Alignment.Theory.DynamicAntiCapture
