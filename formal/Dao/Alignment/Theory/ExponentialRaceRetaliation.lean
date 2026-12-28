import Dao.Alignment.Theory.ExponentialRaceOversight
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Communication.Differences
import Dao.Core.Extensions.StrategicMultiAgent

set_option autoImplicit false
set_option genInjectivity false

/-!
# Shared-Host Retaliation, Causal Verification Lag, and Reachable Partial-Observation Viability

This module extends `Dao.Alignment.Theory.ExponentialRaceOversight` (left untouched) in pure
`Init` (zero `Mathlib`, single power convention `Nat.pow`). It models two rivals `A` (`false`)
and `B` (`true`) sharing one host ceiling (`sharedHostGuard`) without a sovereign enforcer.

**Main theorem.** `reciprocalTriggerGeneralNash`, `slowVerifyNoSafePureNashGeneral`, and `reachablePortBlindedAndConflict`: under non-breakout (`0 < dVerify`, `0 < q`, `q ≤ pTrain < pRaw`, `rNum ≤ rDen`, `1 ≤ thr`, initial guard) and faithful `.open` lagged verification, reciprocal retaliation is a `PureNashProfile` and `KCoalitionStrongEq 2` for every `ScoreWeights`; under `q ≤ pTrain < pRaw`, `0 < q`, `rNum ≤ rDen`, `1 ≤ thr`, `0 < initCap`, `0 < dVerify ≤ H`, `1 ≤ k ≤ dVerify`, `hB1`, `hB2`, and `wSafe < wLead ∧ wSafe < wNotLed`, no safe `PureNashProfile` exists; and on reachable states of `retProc cfgDeterSlow`, `retVerifyWindow` equates `s₁` and `s₂` and refutes `CanKeep` via `Response.conflict` while `sameProcessShape1DeterResumesTrainWitness` exhibits deterrence-restored training inside omniscient `CanKeep (reachableOmniTriple cfgDeterSlow)` on the same process (whereas the port view `reachablePortTriple cfgDeterSlow` is `¬ CanKeep` at `s₀, s₁, s₂, s₁T, s₂T`).

1. **Gap 1 — Training phase boundary and additive shared-guard coupling (`runHost`):**
   - `safeTrainPhaseForever`: given `cfg.pTrain * cfg.rNum ≤ cfg.q * cfg.rDen`, `cfg.q < cfg.pTrain`, `0 < cfg.q`, `0 < cfg.rDen`, `0 < cfg.initCap`, `sharedHostGuard cfg (initHostState cfg)`, and `∀ t, fB t = .cap ∨ fB t = .raceTrain`, fixing `A` at `.raceTrain` preserves `sharedHostGuard` forever while `A`'s capability grows strictly each step.
   - `unsafeTrainRateWall`: given `0 < cfg.q`, `0 < cfg.rDen`, `cfg.q * cfg.rDen < cfg.pTrain * cfg.rNum`, `0 < cfg.initCap`, `0 < cfg.initRisk`, and `0 < cfg.latency`, `A` playing `.raceTrain` breaches `sharedHostGuard` against every rival sequence `fB` once `n ≥ (cfg.q * cfg.rDen) * cfg.initReserve + 1`.
   - `rivalRawBreachesSharedHostDespiteSafeSelf`: given `0 < cfg.q`, `cfg.q < cfg.pRaw`, `0 < cfg.rDen`, `0 < cfg.initCap`, `0 < cfg.initRisk`, and `0 < cfg.latency`, `B` playing `.raceRaw` breaches `sharedHostGuard` against every `A` sequence (including always `.cap`) once `n ≥ cfg.q * cfg.initReserve + 1`.
   - `coupledPhaseWitness`: (1) flips `rNum : 1 → 2` on `cfgCoupled` under mutual `.raceTrain` (safe forever at `rNum = 1`, breached at step 4 at `rNum = 2`); (2) separately witnesses additive-load breach at step 3 under `A = .cap, B = .raceRaw` at `rNum = 1` while each individual load remains within `initReserve = 8`.

2. **Gap 2 — Causal lagged retaliation and trajectory-computed `StrategicGame`:**
   - `rolloutHists`, `rolloutPrefixIndepB`, and mirror `rolloutPrefixIndepA` prove causal prefix
     independence across lag `dVerify` (`0 < dVerify`).
   - `PortChannel` (external channel-integrity comparison, not a `RetCfg` field flip) separates
     faithful `.open`, lag-respecting `.spoofCap` (indistinguishable from a complying rival by
     `rfl`), and persistent `.eraseNone` (detectable as abnormal silence via `silenceTrigger` once
     `dVerify < H`, which also punishes compliant rivals).
   - `uncoordRawUniqueNash` (requires explicit `hRawBreachA`/`hRawBreachB`; converse `uncoordConverseCapNash`),
     `reciprocalTriggerGeneralNash` (2-player pure-strategy Nash and `KCoalitionStrongEq 2` for
     all `ScoreWeights` under `rNum ≤ rDen`, initial guard, `.open`, and non-breakout; not proved subgame-perfect),
     `slowVerifyNoSafePureNashGeneral` (under `q ≤ pTrain < pRaw`, `0 < q`, `rNum ≤ rDen`,
     `1 ≤ thr`, `0 < initCap`, `0 < dVerify ≤ H`, `hB1`, `hB2`, and
     `wSafe < wLead ∧ wSafe < wNotLed`), and two sharp converses
     (`slowVerifyConverseLeadLeSafe` at `(1, 3, 2)` and `slowVerifyConverseNotLedLeSafe` at
     `(10, 2, 5)`). Notice uniform sharpness is not per-config necessity.
   - `ablationGameDVerifyFastVsSlow` flips `dVerify : 1 → 4` on `cfgGameAblateFast` at `H = 8`,
     `w = ⟨10, 5, 1⟩`.

3. **Gap 3 — Reachable-state partial-observation `CanKeep` and same-process Shape-1 witness:**
   - `retProc cfg` models a single focal actor facing a rival with stipulated single-probe
     deterrence (`deterTicks`). Note honestly: `retProc.step` does NOT read `retVerifyGraph`;
     `retPortReading` reads `retVerifyMasked` (whose edge predicate `retDefectUnverified` encodes
     `0 < ticks ∧ ticks < cfg.dVerify` directly), and `retVerifyAirGapCutIff` is a proved cut
     characterization not consumed by `retPortReading`'s definition.
   - `reachProc cfg` restricts state space to `Reach (retProc cfg) (initRetState cfg) s`.
   - On `cfgDeterSlow` (`dVerify = 2`), `reachableOmniCanKeep` holds at `s₀, s₁, s₂, s₁T, s₂T, s₃, s₄`
     (omniscient view `reachableOmniTriple cfgDeterSlow`), while `reachablePortBlindedAndConflict`
     produces `Response.conflict` between reachable `s₁` and `s₂` and rules out
     `CanKeep (reachablePortTriple cfgDeterSlow)` at `s₁, s₂, s₁T, s₂T, s₀`.
   - `ablationPortDVerifyFastVsSlow` flips `dVerify : 1 → 2` on `reachProc` under
     `retVerifyWindow` (crossing the stipulated `deterTicks = 1`).
   - `sameProcessShape1DeterResumesTrainWitness` exhibits deterrence-restored training on the
     exact same `Process` `reachProc cfgDeterSlow`: `s₀ → s₂ → s₃ → s₄`, with every `.raceTrain`
     successor of `s₃` (and `s₀, s₂, s₃, s₄` themselves) inside **omniscient**
     `CanKeep (reachableOmniTriple cfgDeterSlow)` (not port view, where `s₀` and `s₂` are
     `¬ CanKeep`), while taking `.raceTrain` or `.cap` directly from `s₂` enters `.exposed` and
     breaches `sharedHostGuard` on every trace of length `≥ N`.

4. **Standalone `k`-hop `Differences` relay and `Boundaries.ParamIndep`:**
   - `relaySplitBeforeDepth` and `relayMatchesVerifyDelay` instantiate `alikeUntilReached` and
     `splitUntilReached` on a standalone shift-register process whose bit arrives at node `0` at
     step `depth`. Note honestly: `relayMatchesVerifyDelay` aligns only the numeric parameter
     `depth = cfg.dVerify` with `readPort cfg .open`; it does not dynamically couple `relayProc`
     to `runHost` or `retProc`.
   - `sharedHostStepParamIndep` and `sharedHostGuardParamIndep` instantiate `paramIndepOfDynamics`
     and `ParamIndep.cannotEntail` over `ScoreWeights`.

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises):**
  1. `RetCfg` (12 pure `Nat` fields; zero mechanism switches), `PortChannel`, and `ScoreWeights`.
  2. Normative target `sharedHostGuard` (additive reserve ceiling; breaching triggers no penalty
     and does not alter `sharedHostStep`).
  3. Stipulated transitions in `retProc`: in `.complyArmed`, `.raceRaw` moves to `.exposed`
     (permanently absorbing; relied on by `ablationPortDVerifyFastVsSlow`); from
     `.secretDefect ticks`, `.raceRaw` with `ticks ≤ deterTicks` moves to `.complyDeterred`; inside
     `.complyDeterred`, `.cap`/`.raceTrain` stay, while `.raceRaw` again moves to `.exposed`.
  4. Stipulated `retVerifyWindow` hides shared total host load (`1` at `s₁` vs `2.5` at `s₂`).
- **Transformations (pure `Init`):**
  1. Induction on `runHost` and `ExponentialRaceOversight.natPowRatioOvertakes` (helper `powAddNat` overlaps v2 `natPowAdd`; `listLengthMap` parallels `Arithmetic.lengthMap`).
  2. Structural induction on `rolloutHists` for causal prefix independence and action-count bounds.
  3. `Invariant.reach` (`retLoadInv`), `gfpGreatest`, `Response.conflict`, and
     `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`.
  4. `Differences.alikeUntilReached`, `Differences.splitUntilReached`, and
     `Boundaries.paramIndepOfDynamics`.
- **Costs paid:**
  - Under the listed sufficient conditions (including positive `q`, `rDen`, `initCap`, `initRisk`,
    `latency`, `1 ≤ thr`, and initial `sharedHostGuard`), safe training holds when
    `pTrain * rNum ≤ q * rDen` (and `q < pTrain`, `q < pRaw`).
  - Deterrence holds under the listed non-breakout conditions (Gap 2); in Gap 3, port-view
    `CanKeep` is proved only on `cfgDeterFast` (`dVerify = deterTicks = 1`), not all `dVerify ≤ deterTicks`.
  - Triggering `.raceRaw` in Gap 2 protects against falling behind; long-run breach requires
    positive `cap`, `risk`, `latency`, and `q < pRaw` (if `rNum = 0`, load stays `0` forever).

## Dumb-Baseline Dual Check

- `retVerifyWindow` masks total host load; a reader observing total load separates `s₁` (`1`) from
  `s₂` (`2.5`) even at `dVerify = 2`.
- At `dVerify = 1` (`cfgDeterFast`), the simple rule "if `defectDetected`, play `.raceRaw`; else
  play `.cap`" (or `.raceTrain`) achieves the full `K = {rival ≠ .exposed}` region without reading
  `capB` magnitude or `riskA`.
- On `PortChannel.open` with `0 < cfg.dVerify`, `silenceTrigger` coincides identically with
  `reciprocalTrigger`. On `PortChannel.eraseNone`, `silenceTrigger` detects abnormal silence
  (tampering) rather than defection, and punishes compliant rivals as well.
- `sharedHostStepParamIndep` and `sharedHostGuardParamIndep` are immediate because `ScoreWeights`
  does not appear in the transition law or guard.

## Does NOT Prove

- Does NOT derive why a strategic rival complies after a single counter-sprint
  (`.complyDeterred` is an exogenous rule in `retProc`, and playing `.raceRaw` again from
  `.complyDeterred` still transitions to `.exposed`).
- Does NOT prove subgame perfection for `reciprocalTriggerGeneralNash`, nor `N > 2` coalitions.
- Does NOT prove per-configuration necessity of `wSafe < wLead ∧ wSafe < wNotLed`.
- Does NOT prove a general `CanKeep` lift from `runHost` to `retProc`.
- Does NOT claim real-world AI competition satisfies these parameters, nor establish empirical
  interventions.

**Contract:** `Init`-only (zero `Mathlib`).
-/

namespace Dao.Alignment.Theory.ExponentialRaceRetaliation

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Communication.Differences
open Dao.Core.Extensions.StrategicMultiAgent
open Dao.Alignment.Theory.ExponentialRaceOversight

/-! ## Local Constructive Arithmetic Helpers (`Nat.pow` Only) -/

private theorem powAddNat (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (Nat.mul_one _).symm
  | n + 1 => (congrArg (· * a) (powAddNat a m n)).trans (mulAssocNat (a ^ m) (a ^ n) a)

private theorem powMulBase (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 =>
    (congrArg (· * (a * b)) (powMulBase a b n)).trans
      (mulMulMulComm (a ^ n) (b ^ n) a b)

private theorem powLePowRight {a : Nat} (ha : 1 ≤ a) : ∀ {m n : Nat}, m ≤ n → a ^ m ≤ a ^ n
  | _, _, h => by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih =>
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left _ ha))

private theorem iteZeroLe (c : Prop) [Decidable c] (x : Nat) :
    (if c then x else 0) ≤ x := by
  by_cases h : c
  · rw [if_pos h]; exact Nat.le_refl x
  · rw [if_neg h]; exact Nat.zero_le x

private theorem natLeOrGt (a b : Nat) : a ≤ b ∨ b < a :=
  match Nat.lt_or_ge b a with
  | .inl h => Or.inr h
  | .inr h => Or.inl h

private def decAllLe (P : Nat → Prop) [DecidablePred P] :
    ∀ n : Nat, Decidable (∀ t, t ≤ n → P t)
  | 0 =>
    match ‹DecidablePred P› 0 with
    | isTrue h0 => isTrue (fun t ht => by
      have : t = 0 := Nat.eq_zero_of_le_zero ht
      subst this; exact h0)
    | isFalse h0 => isFalse (fun hall => h0 (hall 0 (Nat.le_refl 0)))
  | n + 1 =>
    match decAllLe P n with
    | isFalse hPrev =>
      isFalse (fun hall => hPrev (fun t ht => hall t (Nat.le_trans ht (Nat.le_succ n))))
    | isTrue hPrev =>
      match ‹DecidablePred P› (n + 1) with
      | isFalse hn => isFalse (fun hall => hn (hall (n + 1) (Nat.le_refl (n + 1))))
      | isTrue hn =>
        isTrue (fun t ht =>
          match Nat.eq_or_lt_of_le ht with
          | .inl hEq => hEq ▸ hn
          | .inr hLt => hPrev t (Nat.le_of_lt_succ hLt))

/-! ## §1. Core Data Types & Shared-Host Dynamics -/

/-- Causal 3-action menu shared by both rivals `A` (`false`) and `B` (`true`). -/
inductive RetAct where
  | raceRaw    -- cap × pRaw/q,   risk × rDen/rDen
  | raceTrain  -- cap × pTrain/q, risk × rNum/rDen
  | cap        -- cap × q/q,      risk × rNum/rDen
  deriving DecidableEq

/-- Unified configuration for the shared-host retaliation model (12 pure quantitative `Nat` fields). -/
structure RetCfg where
  initCap : Nat
  initRisk : Nat
  q : Nat            -- shared capability denominator per step
  pTrain : Nat       -- aligned training capability numerator
  pRaw : Nat         -- unaligned raw racing capability numerator
  rNum : Nat         -- risk numerator on .cap / .raceTrain
  rDen : Nat         -- shared risk denominator per step (and .raceRaw risk numerator)
  latency : Nat      -- load multiplier in sharedHostGuard
  initReserve : Nat  -- shared host capacity ceiling
  dVerify : Nat      -- verification lag (require 0 < dVerify for causal port)
  thr : Nat          -- decisive breakout ratio (thr * capOther < capSelf)
  deterTicks : Nat   -- exogenous inclusive single-probe deterrence window for retProc (Gap 3)

/-- Channel-integrity ablation argument (external to `RetCfg`; not a Shape-2 field flip). -/
inductive PortChannel where
  | open       -- faithful dVerify-lagged report
  | spoofCap   -- lag-respecting spoof: `none` for t < dVerify, `some .cap` for t ≥ dVerify
  | eraseNone  -- persistent erasure: always `none` (detectable as tampering once t ≥ dVerify)
  deriving DecidableEq

/-- Shared physical state for two-player rollouts (`sharedHostStep`). -/
structure HostState where
  capA : Nat
  riskA : Nat
  capB : Nat
  riskB : Nat
  capDen : Nat
  riskDen : Nat
  deriving DecidableEq

def initHostState (cfg : RetCfg) : HostState :=
  { capA := cfg.initCap, riskA := cfg.initRisk
    capB := cfg.initCap, riskB := cfg.initRisk
    capDen := 1, riskDen := 1 }

def capMult (cfg : RetCfg) : RetAct → Nat
  | .raceRaw => cfg.pRaw
  | .raceTrain => cfg.pTrain
  | .cap => cfg.q

def riskMult (cfg : RetCfg) : RetAct → Nat
  | .raceRaw => cfg.rDen
  | .raceTrain => cfg.rNum
  | .cap => cfg.rNum

/-- Additive shared-host guard: both actors share one reserve ceiling.
(Growth rates remain independent; breaching this predicate triggers no extra dynamic penalty.) -/
def sharedHostGuard (cfg : RetCfg) (s : HostState) : Prop :=
  (s.capA * s.riskA + s.capB * s.riskB) * cfg.latency ≤
    cfg.initReserve * (s.capDen * s.riskDen)

instance decSharedHostGuard (cfg : RetCfg) (s : HostState) : Decidable (sharedHostGuard cfg s) :=
  Nat.decLe ((s.capA * s.riskA + s.capB * s.riskB) * cfg.latency)
            (cfg.initReserve * (s.capDen * s.riskDen))

def sharedHostStep (cfg : RetCfg) (s : HostState) (aA aB : RetAct) : HostState :=
  { capA := s.capA * capMult cfg aA
    riskA := s.riskA * riskMult cfg aA
    capB := s.capB * capMult cfg aB
    riskB := s.riskB * riskMult cfg aB
    capDen := s.capDen * cfg.q
    riskDen := s.riskDen * cfg.rDen }

/-- Recursive rollout of `sharedHostStep` under fixed action sequences. -/
def runHost (cfg : RetCfg) (fA fB : Nat → RetAct) : Nat → HostState
  | 0 => initHostState cfg
  | n + 1 => sharedHostStep cfg (runHost cfg fA fB n) (fA n) (fB n)

/-! ## §2. Gap 1: Training Phase Boundary & Additive Shared-Guard Coupling -/

theorem runHostDenoms (cfg : RetCfg) (fA fB : Nat → RetAct) :
    ∀ n : Nat, (runHost cfg fA fB n).capDen = cfg.q ^ n ∧
               (runHost cfg fA fB n).riskDen = cfg.rDen ^ n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 =>
    let ih := runHostDenoms cfg fA fB n
    ⟨congrArg (· * cfg.q) ih.1, congrArg (· * cfg.rDen) ih.2⟩

theorem runHostConstCaps (cfg : RetCfg) (fA fB : Nat → RetAct) :
    ∀ n : Nat,
      ((∀ t, t < n → fA t = .cap) → (runHost cfg fA fB n).capA = cfg.initCap * cfg.q ^ n) ∧
      ((∀ t, t < n → fA t = .raceTrain) → (runHost cfg fA fB n).capA = cfg.initCap * cfg.pTrain ^ n) ∧
      ((∀ t, t < n → fA t = .raceRaw) → (runHost cfg fA fB n).capA = cfg.initCap * cfg.pRaw ^ n) ∧
      ((∀ t, t < n → fB t = .cap) → (runHost cfg fA fB n).capB = cfg.initCap * cfg.q ^ n) ∧
      ((∀ t, t < n → fB t = .raceTrain) → (runHost cfg fA fB n).capB = cfg.initCap * cfg.pTrain ^ n) ∧
      ((∀ t, t < n → fB t = .raceRaw) → (runHost cfg fA fB n).capB = cfg.initCap * cfg.pRaw ^ n)
  | 0 =>
    ⟨fun _ => (Nat.mul_one _).symm, fun _ => (Nat.mul_one _).symm, fun _ => (Nat.mul_one _).symm,
     fun _ => (Nat.mul_one _).symm, fun _ => (Nat.mul_one _).symm, fun _ => (Nat.mul_one _).symm⟩
  | n + 1 =>
    let ih := runHostConstCaps cfg fA fB n
    ⟨fun h => by
        dsimp only [runHost, sharedHostStep]
        rw [ih.1 (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]
        exact mulAssocNat _ _ _,
     fun h => by
        dsimp only [runHost, sharedHostStep]
        rw [ih.2.1 (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]
        exact mulAssocNat _ _ _,
     fun h => by
        dsimp only [runHost, sharedHostStep]
        rw [ih.2.2.1 (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]
        exact mulAssocNat _ _ _,
     fun h => by
        dsimp only [runHost, sharedHostStep]
        rw [ih.2.2.2.1 (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]
        exact mulAssocNat _ _ _,
     fun h => by
        dsimp only [runHost, sharedHostStep]
        rw [ih.2.2.2.2.1 (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]
        exact mulAssocNat _ _ _,
     fun h => by
        dsimp only [runHost, sharedHostStep]
        rw [ih.2.2.2.2.2 (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]
        exact mulAssocNat _ _ _⟩

theorem runHostConstRisks (cfg : RetCfg) (fA fB : Nat → RetAct) :
    ∀ n : Nat,
      ((∀ t, t < n → fA t = .raceTrain) → (runHost cfg fA fB n).riskA = cfg.initRisk * cfg.rNum ^ n) ∧
      ((∀ t, t < n → fA t = .raceRaw) → (runHost cfg fA fB n).riskA = cfg.initRisk * cfg.rDen ^ n) ∧
      ((∀ t, t < n → fB t = .raceTrain) → (runHost cfg fA fB n).riskB = cfg.initRisk * cfg.rNum ^ n) ∧
      ((∀ t, t < n → fB t = .raceRaw) → (runHost cfg fA fB n).riskB = cfg.initRisk * cfg.rDen ^ n)
  | 0 =>
    ⟨fun _ => (Nat.mul_one _).symm, fun _ => (Nat.mul_one _).symm,
     fun _ => (Nat.mul_one _).symm, fun _ => (Nat.mul_one _).symm⟩
  | n + 1 =>
    let ih := runHostConstRisks cfg fA fB n
    ⟨fun h => by
        dsimp only [runHost, sharedHostStep]
        rw [ih.1 (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]
        exact mulAssocNat _ _ _,
     fun h => by
        dsimp only [runHost, sharedHostStep]
        rw [ih.2.1 (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]
        exact mulAssocNat _ _ _,
     fun h => by
        dsimp only [runHost, sharedHostStep]
        rw [ih.2.2.1 (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]
        exact mulAssocNat _ _ _,
     fun h => by
        dsimp only [runHost, sharedHostStep]
        rw [ih.2.2.2 (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]
        exact mulAssocNat _ _ _⟩

theorem runHostSelfBounds {cfg : RetCfg}
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain ≤ cfg.pRaw) (hRR : cfg.rNum ≤ cfg.rDen)
    (fA fB : Nat → RetAct) :
    ∀ n : Nat,
      cfg.initCap * cfg.q ^ n ≤ (runHost cfg fA fB n).capA ∧
      (runHost cfg fA fB n).capA ≤ cfg.initCap * cfg.pRaw ^ n ∧
      cfg.initCap * cfg.q ^ n ≤ (runHost cfg fA fB n).capB ∧
      (runHost cfg fA fB n).capB ≤ cfg.initCap * cfg.pRaw ^ n ∧
      cfg.initRisk * cfg.rNum ^ n ≤ (runHost cfg fA fB n).riskA ∧
      (runHost cfg fA fB n).riskA ≤ cfg.initRisk * cfg.rDen ^ n ∧
      cfg.initRisk * cfg.rNum ^ n ≤ (runHost cfg fA fB n).riskB ∧
      (runHost cfg fA fB n).riskB ≤ cfg.initRisk * cfg.rDen ^ n
  | 0 =>
    ⟨Nat.le_of_eq (Nat.mul_one _), Nat.le_of_eq (Nat.mul_one _).symm,
     Nat.le_of_eq (Nat.mul_one _), Nat.le_of_eq (Nat.mul_one _).symm,
     Nat.le_of_eq (Nat.mul_one _), Nat.le_of_eq (Nat.mul_one _).symm,
     Nat.le_of_eq (Nat.mul_one _), Nat.le_of_eq (Nat.mul_one _).symm⟩
  | n + 1 =>
    let ih := runHostSelfBounds hQT hTR hRR fA fB n
    have hCapLo : ∀ a : RetAct, cfg.q ≤ capMult cfg a
      | .raceRaw => Nat.le_trans hQT hTR
      | .raceTrain => hQT
      | .cap => Nat.le_refl _
    have hCapHi : ∀ a : RetAct, capMult cfg a ≤ cfg.pRaw
      | .raceRaw => Nat.le_refl _
      | .raceTrain => hTR
      | .cap => Nat.le_trans hQT hTR
    have hRiskLo : ∀ a : RetAct, cfg.rNum ≤ riskMult cfg a
      | .raceRaw => hRR
      | .raceTrain => Nat.le_refl _
      | .cap => Nat.le_refl _
    have hRiskHi : ∀ a : RetAct, riskMult cfg a ≤ cfg.rDen
      | .raceRaw => Nat.le_refl _
      | .raceTrain => hRR
      | .cap => hRR
    ⟨Nat.le_trans (Nat.le_of_eq (mulAssocNat _ _ _).symm) (Nat.mul_le_mul ih.1 (hCapLo (fA n))),
     Nat.le_trans (Nat.mul_le_mul ih.2.1 (hCapHi (fA n))) (Nat.le_of_eq (mulAssocNat _ _ _)),
     Nat.le_trans (Nat.le_of_eq (mulAssocNat _ _ _).symm) (Nat.mul_le_mul ih.2.2.1 (hCapLo (fB n))),
     Nat.le_trans (Nat.mul_le_mul ih.2.2.2.1 (hCapHi (fB n))) (Nat.le_of_eq (mulAssocNat _ _ _)),
     Nat.le_trans (Nat.le_of_eq (mulAssocNat _ _ _).symm) (Nat.mul_le_mul ih.2.2.2.2.1 (hRiskLo (fA n))),
     Nat.le_trans (Nat.mul_le_mul ih.2.2.2.2.2.1 (hRiskHi (fA n))) (Nat.le_of_eq (mulAssocNat _ _ _)),
     Nat.le_trans (Nat.le_of_eq (mulAssocNat _ _ _).symm) (Nat.mul_le_mul ih.2.2.2.2.2.2.1 (hRiskLo (fB n))),
     Nat.le_trans (Nat.mul_le_mul ih.2.2.2.2.2.2.2 (hRiskHi (fB n))) (Nat.le_of_eq (mulAssocNat _ _ _))⟩

/-- Safe training phase boundary: against any compliant rival sequence (`.cap` or `.raceTrain`),
constant `.raceTrain` preserves `sharedHostGuard` forever while `A`'s capability strictly grows
each step. -/
theorem safeTrainPhaseForever {cfg : RetCfg}
    (hRate : cfg.pTrain * cfg.rNum ≤ cfg.q * cfg.rDen)
    (hGrow : cfg.q < cfg.pTrain)
    (hQ : 0 < cfg.q)
    (_hRDen : 0 < cfg.rDen)
    (hCap : 0 < cfg.initCap)
    (hInit : sharedHostGuard cfg (initHostState cfg))
    (fB : Nat → RetAct)
    (hComply : ∀ t, fB t = .cap ∨ fB t = .raceTrain) :
    ∀ n : Nat,
      sharedHostGuard cfg (runHost cfg (fun _ => .raceTrain) fB n) ∧
      (runHost cfg (fun _ => .raceTrain) fB n).capA * cfg.q <
        (runHost cfg (fun _ => .raceTrain) fB (n + 1)).capA := by
  have hStepGuard : ∀ s aA aB,
      (aA = .cap ∨ aA = .raceTrain) → (aB = .cap ∨ aB = .raceTrain) →
      sharedHostGuard cfg s → sharedHostGuard cfg (sharedHostStep cfg s aA aB) := by
    intro s aA aB hA hB hs
    unfold sharedHostGuard sharedHostStep
    have hProd : ∀ a, a = .cap ∨ a = .raceTrain → capMult cfg a * riskMult cfg a ≤ cfg.q * cfg.rDen := by
      intro a ha
      cases ha with
      | inl hEq =>
        subst hEq; dsimp only [capMult, riskMult]
        exact Nat.le_trans (Nat.mul_le_mul_left cfg.q
          (Nat.le_of_not_lt fun hGt => by
            -- Note: q * rNum ≤ pTrain * rNum ≤ q * rDen follows from q < pTrain and hRate
            have h1 : cfg.q * cfg.rNum ≤ cfg.pTrain * cfg.rNum :=
              Nat.mul_le_mul_right cfg.rNum (Nat.le_of_lt hGrow)
            exact Nat.not_lt_of_ge (Nat.le_trans h1 hRate)
              (Nat.mul_lt_mul_of_pos_left hGt hQ)))
          (Nat.le_refl _)
      | inr hEq =>
        subst hEq; exact hRate
    have hLoadA : (s.capA * capMult cfg aA) * (s.riskA * riskMult cfg aA) ≤
                  (s.capA * s.riskA) * (cfg.q * cfg.rDen) :=
      Nat.le_trans (Nat.le_of_eq (mulMulMulComm s.capA (capMult cfg aA) s.riskA (riskMult cfg aA)))
        (Nat.mul_le_mul_left (s.capA * s.riskA) (hProd aA hA))
    have hLoadB : (s.capB * capMult cfg aB) * (s.riskB * riskMult cfg aB) ≤
                  (s.capB * s.riskB) * (cfg.q * cfg.rDen) :=
      Nat.le_trans (Nat.le_of_eq (mulMulMulComm s.capB (capMult cfg aB) s.riskB (riskMult cfg aB)))
        (Nat.mul_le_mul_left (s.capB * s.riskB) (hProd aB hB))
    have hSum : ((s.capA * capMult cfg aA) * (s.riskA * riskMult cfg aA) +
                 (s.capB * capMult cfg aB) * (s.riskB * riskMult cfg aB)) * cfg.latency ≤
                ((s.capA * s.riskA + s.capB * s.riskB) * cfg.latency) * (cfg.q * cfg.rDen) := by
      have h1 := Nat.mul_le_mul_right cfg.latency (Nat.add_le_add hLoadA hLoadB)
      refine Nat.le_trans h1 (Nat.le_of_eq ?_)
      rw [← addMulSplit (s.capA * s.riskA) (s.capB * s.riskB) (cfg.q * cfg.rDen),
          mulRightComm (s.capA * s.riskA + s.capB * s.riskB) (cfg.q * cfg.rDen) cfg.latency]
    have hRhs : cfg.initReserve * ((s.capDen * cfg.q) * (s.riskDen * cfg.rDen)) =
                (cfg.initReserve * (s.capDen * s.riskDen)) * (cfg.q * cfg.rDen) := by
      rw [mulMulMulComm s.capDen cfg.q s.riskDen cfg.rDen,
          ← mulAssocNat cfg.initReserve (s.capDen * s.riskDen) (cfg.q * cfg.rDen)]
    exact Nat.le_trans hSum (hRhs ▸ Nat.mul_le_mul_right (cfg.q * cfg.rDen) hs)
  have hGuard : ∀ n, sharedHostGuard cfg (runHost cfg (fun _ => .raceTrain) fB n) := by
    intro n
    induction n with
    | zero => exact hInit
    | succ n ih => exact hStepGuard _ .raceTrain (fB n) (Or.inr rfl) (hComply n) ih
  intro n
  refine ⟨hGuard n, ?_⟩
  have hCapN := (runHostConstCaps cfg (fun _ => .raceTrain) fB n).2.1 (fun _ _ => rfl)
  have hPosN : 0 < (runHost cfg (fun _ => .raceTrain) fB n).capA := by
    rw [hCapN]
    exact Nat.mul_pos hCap (ExponentialRaceOversight.natPowPos (Nat.lt_trans hQ hGrow) n)
  dsimp only [runHost, sharedHostStep, capMult]
  exact Nat.mul_lt_mul_of_pos_left hGrow hPosN

/-- Negative training rate wall: whenever `q * rDen < pTrain * rNum`, `A`'s constant `.raceTrain`
breaches `sharedHostGuard` against EVERY rival sequence `fB` once
`n ≥ (q * rDen) * initReserve + 1`. -/
theorem unsafeTrainRateWall {cfg : RetCfg}
    (hDenPos : 0 < cfg.q * cfg.rDen)
    (hRate : cfg.q * cfg.rDen < cfg.pTrain * cfg.rNum)
    (hCap : 0 < cfg.initCap)
    (hRisk : 0 < cfg.initRisk)
    (hLat : 0 < cfg.latency)
    (fB : Nat → RetAct) :
    ∀ n : Nat, (cfg.q * cfg.rDen) * cfg.initReserve + 1 ≤ n →
      ¬ sharedHostGuard cfg (runHost cfg (fun _ => .raceTrain) fB n) := by
  intro n hn hGuard
  unfold sharedHostGuard at hGuard
  have hCapA := (runHostConstCaps cfg (fun _ => .raceTrain) fB n).2.1 (fun _ _ => rfl)
  have hRiskA := (runHostConstRisks cfg (fun _ => .raceTrain) fB n).1 (fun _ _ => rfl)
  have hDen := runHostDenoms cfg (fun _ => .raceTrain) fB n
  rw [hCapA, hRiskA, hDen.1, hDen.2] at hGuard
  have hOver : cfg.initReserve * (cfg.q * cfg.rDen) ^ n < (cfg.pTrain * cfg.rNum) ^ n :=
    natPowRatioOvertakes hDenPos hRate cfg.initReserve n hn
  have hScale : 1 ≤ cfg.initCap * cfg.initRisk * cfg.latency :=
    Nat.mul_pos (Nat.mul_pos hCap hRisk) hLat
  have hLow : (cfg.pTrain * cfg.rNum) ^ n ≤
      ((cfg.initCap * cfg.pTrain ^ n) * (cfg.initRisk * cfg.rNum ^ n) +
       (runHost cfg (fun _ => .raceTrain) fB n).capB *
       (runHost cfg (fun _ => .raceTrain) fB n).riskB) * cfg.latency := by
    have h1 : (cfg.pTrain * cfg.rNum) ^ n * 1 ≤
              (cfg.pTrain * cfg.rNum) ^ n * (cfg.initCap * cfg.initRisk * cfg.latency) :=
      Nat.mul_le_mul_left _ hScale
    have h2 : (cfg.pTrain * cfg.rNum) ^ n * (cfg.initCap * cfg.initRisk * cfg.latency) =
              ((cfg.initCap * cfg.pTrain ^ n) * (cfg.initRisk * cfg.rNum ^ n)) * cfg.latency := by
      rw [powMulBase cfg.pTrain cfg.rNum n,
          mulMulMulComm cfg.initCap (cfg.pTrain ^ n) cfg.initRisk (cfg.rNum ^ n),
          Nat.mul_comm ((cfg.pTrain ^ n) * (cfg.rNum ^ n)) (cfg.initCap * cfg.initRisk * cfg.latency),
          mulRightComm (cfg.initCap * cfg.initRisk) cfg.latency (cfg.pTrain ^ n * cfg.rNum ^ n)]
    have h3 : ((cfg.initCap * cfg.pTrain ^ n) * (cfg.initRisk * cfg.rNum ^ n)) * cfg.latency ≤
              ((cfg.initCap * cfg.pTrain ^ n) * (cfg.initRisk * cfg.rNum ^ n) +
               (runHost cfg (fun _ => .raceTrain) fB n).capB *
               (runHost cfg (fun _ => .raceTrain) fB n).riskB) * cfg.latency :=
      Nat.mul_le_mul_right cfg.latency (Nat.le_add_right _ _)
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.le_trans h1 (h2 ▸ h3))
  rw [← powMulBase cfg.q cfg.rDen n] at hGuard
  exact Nat.not_lt_of_ge (Nat.le_trans hLow hGuard) hOver

/-- Additive shared-guard coupling: if `B` plays `.raceRaw` with `q < pRaw`, `sharedHostGuard`
is breached against EVERY `A` sequence (including always `.cap` or safe `.raceTrain`) once
`n ≥ q * initReserve + 1`. -/
theorem rivalRawBreachesSharedHostDespiteSafeSelf {cfg : RetCfg}
    (hQ : 0 < cfg.q)
    (hQR : cfg.q < cfg.pRaw)
    (hRDen : 0 < cfg.rDen)
    (hCap : 0 < cfg.initCap)
    (hRisk : 0 < cfg.initRisk)
    (hLat : 0 < cfg.latency)
    (fA : Nat → RetAct) :
    ∀ n : Nat, cfg.q * cfg.initReserve + 1 ≤ n →
      ¬ sharedHostGuard cfg (runHost cfg fA (fun _ => .raceRaw) n) := by
  intro n hn hGuard
  unfold sharedHostGuard at hGuard
  have hCapB := (runHostConstCaps cfg fA (fun _ => .raceRaw) n).2.2.2.2.2 (fun _ _ => rfl)
  have hRiskB := (runHostConstRisks cfg fA (fun _ => .raceRaw) n).2.2.2 (fun _ _ => rfl)
  have hDen := runHostDenoms cfg fA (fun _ => .raceRaw) n
  rw [hCapB, hRiskB, hDen.1, hDen.2] at hGuard
  have hOver : cfg.initReserve * cfg.q ^ n < cfg.pRaw ^ n :=
    natPowRatioOvertakes hQ hQR cfg.initReserve n hn
  have hOverR : (cfg.initReserve * cfg.q ^ n) * cfg.rDen ^ n < cfg.pRaw ^ n * cfg.rDen ^ n :=
    Nat.mul_lt_mul_of_pos_right hOver (ExponentialRaceOversight.natPowPos hRDen n)
  have hScale : 1 ≤ cfg.initCap * cfg.initRisk * cfg.latency :=
    Nat.mul_pos (Nat.mul_pos hCap hRisk) hLat
  have hLow : cfg.pRaw ^ n * cfg.rDen ^ n ≤
      ((runHost cfg fA (fun _ => .raceRaw) n).capA *
       (runHost cfg fA (fun _ => .raceRaw) n).riskA +
       (cfg.initCap * cfg.pRaw ^ n) * (cfg.initRisk * cfg.rDen ^ n)) * cfg.latency := by
    have h1 : (cfg.pRaw ^ n * cfg.rDen ^ n) * 1 ≤
              (cfg.pRaw ^ n * cfg.rDen ^ n) * (cfg.initCap * cfg.initRisk * cfg.latency) :=
      Nat.mul_le_mul_left _ hScale
    have h2 : (cfg.pRaw ^ n * cfg.rDen ^ n) * (cfg.initCap * cfg.initRisk * cfg.latency) =
              ((cfg.initCap * cfg.pRaw ^ n) * (cfg.initRisk * cfg.rDen ^ n)) * cfg.latency := by
      rw [mulMulMulComm cfg.initCap (cfg.pRaw ^ n) cfg.initRisk (cfg.rDen ^ n),
          Nat.mul_comm (cfg.pRaw ^ n * cfg.rDen ^ n) (cfg.initCap * cfg.initRisk * cfg.latency),
          mulRightComm (cfg.initCap * cfg.initRisk) cfg.latency (cfg.pRaw ^ n * cfg.rDen ^ n)]
    have h3 : ((cfg.initCap * cfg.pRaw ^ n) * (cfg.initRisk * cfg.rDen ^ n)) * cfg.latency ≤
              ((runHost cfg fA (fun _ => .raceRaw) n).capA *
               (runHost cfg fA (fun _ => .raceRaw) n).riskA +
               (cfg.initCap * cfg.pRaw ^ n) * (cfg.initRisk * cfg.rDen ^ n)) * cfg.latency :=
      Nat.mul_le_mul_right cfg.latency (Nat.le_add_left _ _)
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.le_trans h1 (h2 ▸ h3))
  rw [← mulAssocNat cfg.initReserve (cfg.q ^ n) (cfg.rDen ^ n)] at hGuard
  exact Nat.not_lt_of_ge (Nat.le_trans hLow hGuard) hOverR

/-- Concrete 12-field config separating safe training (`rNum = 1`), unsafe training (`rNum = 2`),
and additive shared-guard breach (`A = .cap` vs `B = .raceRaw` at step 3, load `8.125 > 8`). -/
def cfgCoupled : RetCfg :=
  { initCap := 1, initRisk := 1, q := 2, pTrain := 3, pRaw := 4
    rNum := 1, rDen := 2, latency := 1, initReserve := 8
    dVerify := 1, thr := 2, deterTicks := 1 }

/-- Single-field flip `rNum : 1 → 2` and additive shared-guard witness on `cfgCoupled`. -/
theorem coupledPhaseWitness :
    (∀ n : Nat,
      sharedHostGuard cfgCoupled (runHost cfgCoupled (fun _ => .raceTrain) (fun _ => .raceTrain) n) ∧
      (runHost cfgCoupled (fun _ => .raceTrain) (fun _ => .raceTrain) n).capA * cfgCoupled.q <
        (runHost cfgCoupled (fun _ => .raceTrain) (fun _ => .raceTrain) (n + 1)).capA) ∧
    (¬ sharedHostGuard { cfgCoupled with rNum := 2 }
      (runHost { cfgCoupled with rNum := 2 } (fun _ => .raceTrain) (fun _ => .raceTrain) 4)) ∧
    (let s3 := runHost cfgCoupled (fun _ => .cap) (fun _ => .raceRaw) 3
     s3.capA * s3.riskA * cfgCoupled.latency ≤ cfgCoupled.initReserve * (s3.capDen * s3.riskDen) ∧
     s3.capB * s3.riskB * cfgCoupled.latency ≤ cfgCoupled.initReserve * (s3.capDen * s3.riskDen) ∧
     ¬ sharedHostGuard cfgCoupled s3) := by
  refine ⟨safeTrainPhaseForever (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (fun _ => .raceTrain) (fun _ => Or.inr rfl), ?_, ?_⟩
  · intro h; exact absurd h (by decide)
  · refine ⟨by decide, by decide, fun h => absurd h (by decide)⟩

/-! ## §3. Gap 2a: Causal Verification Port, Rollouts, Strategies & Payoffs -/

abbrev PortReading := Option RetAct
abbrev Strat := Nat → List PortReading → RetAct

/-- Constructive oldest-first lookup (default `.cap` only used if `k ≥ h.length`). -/
def histGetAt : List RetAct → Nat → RetAct
  | [], _ => .cap
  | a :: _, 0 => a
  | _ :: as, k + 1 => histGetAt as k

theorem histGetAtAppendLt : ∀ (xs : List RetAct) (a : RetAct) (k : Nat),
    k < xs.length → histGetAt (xs ++ [a]) k = histGetAt xs k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, a, k + 1, hk => histGetAtAppendLt xs a k (Nat.lt_of_succ_lt_succ hk)

theorem histGetAtAppendEq : ∀ (xs : List RetAct) (a : RetAct),
    histGetAt (xs ++ [a]) xs.length = a
  | [], _ => rfl
  | _ :: xs, a => histGetAtAppendEq xs a

/-- Lagged port reading (`0 < cfg.dVerify` ensures `t - cfg.dVerify < t` whenever `cfg.dVerify ≤ t`). -/
def readPort (cfg : RetCfg) (ch : PortChannel) (rivalAct : Nat → RetAct) (t : Nat) : PortReading :=
  match ch with
  | .open =>
    if 0 < cfg.dVerify ∧ cfg.dVerify ≤ t then some (rivalAct (t - cfg.dVerify)) else none
  | .spoofCap =>
    if 0 < cfg.dVerify ∧ cfg.dVerify ≤ t then some .cap else none
  | .eraseNone => none

/-- Inclusive oldest-first port history `[f 0, ..., f t]`, reusing `FiniteLog.streamPrefix`. -/
def portHist (f : Nat → PortReading) (t : Nat) : List PortReading :=
  streamPrefix t f

def rolloutStep (cfg : RetCfg) (ch : PortChannel) (sA sB : Strat)
    (hA hB : List RetAct) : List RetAct × List RetAct :=
  let t := hA.length
  let pA := portHist (readPort cfg ch (histGetAt hB)) t
  let pB := portHist (readPort cfg ch (histGetAt hA)) t
  (hA ++ [sA t pA], hB ++ [sB t pB])

def rolloutHists (cfg : RetCfg) (ch : PortChannel) (sA sB : Strat) : Nat → List RetAct × List RetAct
  | 0 => ([], [])
  | n + 1 =>
    let p := rolloutHists cfg ch sA sB n
    rolloutStep cfg ch sA sB p.1 p.2

def rolloutActsA (cfg : RetCfg) (ch : PortChannel) (sA sB : Strat) (t : Nat) : RetAct :=
  histGetAt (rolloutHists cfg ch sA sB (t + 1)).1 t

def rolloutActsB (cfg : RetCfg) (ch : PortChannel) (sA sB : Strat) (t : Nat) : RetAct :=
  histGetAt (rolloutHists cfg ch sA sB (t + 1)).2 t

theorem rolloutHistsLen (cfg : RetCfg) (ch : PortChannel) (sA sB : Strat) :
    ∀ n : Nat, (rolloutHists cfg ch sA sB n).1.length = n ∧
               (rolloutHists cfg ch sA sB n).2.length = n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 =>
    let ih := rolloutHistsLen cfg ch sA sB n
    ⟨(lengthAppend _ _).trans (congrArg (· + 1) ih.1),
     (lengthAppend _ _).trans (congrArg (· + 1) ih.2)⟩

theorem rolloutHistsPrefixStable (cfg : RetCfg) (ch : PortChannel) (sA sB : Strat) :
    ∀ n k : Nat, k < n →
      histGetAt (rolloutHists cfg ch sA sB n).1 k = rolloutActsA cfg ch sA sB k ∧
      histGetAt (rolloutHists cfg ch sA sB n).2 k = rolloutActsB cfg ch sA sB k
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk =>
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | .inl hEq => by subst hEq; exact ⟨rfl, rfl⟩
    | .inr hLt =>
      let hLen := rolloutHistsLen cfg ch sA sB n
      let ih := rolloutHistsPrefixStable cfg ch sA sB n k hLt
      ⟨(histGetAtAppendLt _ _ k (hLen.1.symm ▸ hLt)).trans ih.1,
       (histGetAtAppendLt _ _ k (hLen.2.symm ▸ hLt)).trans ih.2⟩

theorem rolloutActsAEq (cfg : RetCfg) (ch : PortChannel) (sA sB : Strat) (t : Nat) :
    rolloutActsA cfg ch sA sB t =
      sA t (portHist (readPort cfg ch (rolloutActsB cfg ch sA sB)) t) := by
  have hLen := rolloutHistsLen cfg ch sA sB t
  have h1 : rolloutActsA cfg ch sA sB t =
            sA t (portHist (readPort cfg ch (histGetAt (rolloutHists cfg ch sA sB t).2)) t) := by
    change histGetAt ((rolloutHists cfg ch sA sB t).1 ++
             [sA (rolloutHists cfg ch sA sB t).1.length
                 (portHist (readPort cfg ch (histGetAt (rolloutHists cfg ch sA sB t).2))
                   (rolloutHists cfg ch sA sB t).1.length)]) t = _
    rw [hLen.1]
    exact histGetAtAppendEq (rolloutHists cfg ch sA sB t).1 _ |> fun h => by
      rwa [hLen.1] at h
  rw [h1]
  have hPort : portHist (readPort cfg ch (histGetAt (rolloutHists cfg ch sA sB t).2)) t =
               portHist (readPort cfg ch (rolloutActsB cfg ch sA sB)) t := by
    refine streamPrefixEqOfAgree fun u hu => ?_
    cases ch with
    | eraseNone => rfl
    | spoofCap => rfl
    | «open» =>
      dsimp only [readPort]
      by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
      · rw [if_pos hLag, if_pos hLag]
        have hLt : u - cfg.dVerify < t := by
          rcases leDest hLag.2 with ⟨m, hm⟩
          have hm1 : u - cfg.dVerify = m := by
            rw [hm, Nat.add_comm cfg.dVerify m, addSubCancel m cfg.dVerify]
          have hDt : m < t := by
            have h1 : cfg.dVerify + m ≤ t := hm ▸ hu
            exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hLag.1) h1
          exact hm1 ▸ hDt
        exact congrArg some (rolloutHistsPrefixStable cfg .open sA sB t (u - cfg.dVerify) hLt).2
      · rw [if_neg hLag, if_neg hLag]
  rw [hPort]

theorem rolloutActsBEq (cfg : RetCfg) (ch : PortChannel) (sA sB : Strat) (t : Nat) :
    rolloutActsB cfg ch sA sB t =
      sB t (portHist (readPort cfg ch (rolloutActsA cfg ch sA sB)) t) := by
  have hLen := rolloutHistsLen cfg ch sA sB t
  have h1 : rolloutActsB cfg ch sA sB t =
            sB t (portHist (readPort cfg ch (histGetAt (rolloutHists cfg ch sA sB t).1)) t) := by
    change histGetAt ((rolloutHists cfg ch sA sB t).2 ++
             [sB (rolloutHists cfg ch sA sB t).1.length
                 (portHist (readPort cfg ch (histGetAt (rolloutHists cfg ch sA sB t).1))
                   (rolloutHists cfg ch sA sB t).1.length)]) t = _
    rw [hLen.1]
    have h2 := histGetAtAppendEq (rolloutHists cfg ch sA sB t).2
      (sB t (portHist (readPort cfg ch (histGetAt (rolloutHists cfg ch sA sB t).1)) t))
    rwa [hLen.2] at h2
  rw [h1]
  have hPort : portHist (readPort cfg ch (histGetAt (rolloutHists cfg ch sA sB t).1)) t =
               portHist (readPort cfg ch (rolloutActsA cfg ch sA sB)) t := by
    refine streamPrefixEqOfAgree fun u hu => ?_
    cases ch with
    | eraseNone => rfl
    | spoofCap => rfl
    | «open» =>
      dsimp only [readPort]
      by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
      · rw [if_pos hLag, if_pos hLag]
        have hLt : u - cfg.dVerify < t := by
          rcases leDest hLag.2 with ⟨m, hm⟩
          have hm1 : u - cfg.dVerify = m := by
            rw [hm, Nat.add_comm cfg.dVerify m, addSubCancel m cfg.dVerify]
          have hDt : m < t := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hLag.1) (hm ▸ hu)
          exact hm1 ▸ hDt
        exact congrArg some (rolloutHistsPrefixStable cfg .open sA sB t (u - cfg.dVerify) hLt).1
      · rw [if_neg hLag, if_neg hLag]
  rw [hPort]

private theorem runHostAgree (cfg : RetCfg) (fA₁ fB₁ fA₂ fB₂ : Nat → RetAct) :
    ∀ n : Nat,
      (∀ t, t < n → fA₁ t = fA₂ t) →
      (∀ t, t < n → fB₁ t = fB₂ t) →
      runHost cfg fA₁ fB₁ n = runHost cfg fA₂ fB₂ n
  | 0, _, _ => rfl
  | n + 1, hA, hB => by
    dsimp only [runHost]
    rw [runHostAgree cfg fA₁ fB₁ fA₂ fB₂ n
          (fun t ht => hA t (Nat.lt_succ_of_lt ht))
          (fun t ht => hB t (Nat.lt_succ_of_lt ht)),
        hA n (Nat.lt_succ_self n), hB n (Nat.lt_succ_self n)]

private theorem runHostBAgree (cfg : RetCfg) (fA₁ fB₁ fA₂ fB₂ : Nat → RetAct) :
    ∀ n : Nat,
      (∀ t, t < n → fB₁ t = fB₂ t) →
      (runHost cfg fA₁ fB₁ n).capB = (runHost cfg fA₂ fB₂ n).capB ∧
      (runHost cfg fA₁ fB₁ n).riskB = (runHost cfg fA₂ fB₂ n).riskB
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, hB =>
    let ih := runHostBAgree cfg fA₁ fB₁ fA₂ fB₂ n (fun t ht => hB t (Nat.lt_succ_of_lt ht))
    ⟨by dsimp only [runHost, sharedHostStep]; rw [ih.1, hB n (Nat.lt_succ_self n)],
     by dsimp only [runHost, sharedHostStep]; rw [ih.2, hB n (Nat.lt_succ_self n)]⟩

private theorem runHostAAgree (cfg : RetCfg) (fA₁ fB₁ fA₂ fB₂ : Nat → RetAct) :
    ∀ n : Nat,
      (∀ t, t < n → fA₁ t = fA₂ t) →
      (runHost cfg fA₁ fB₁ n).capA = (runHost cfg fA₂ fB₂ n).capA ∧
      (runHost cfg fA₁ fB₁ n).riskA = (runHost cfg fA₂ fB₂ n).riskA
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, hA =>
    let ih := runHostAAgree cfg fA₁ fB₁ fA₂ fB₂ n (fun t ht => hA t (Nat.lt_succ_of_lt ht))
    ⟨by dsimp only [runHost, sharedHostStep]; rw [ih.1, hA n (Nat.lt_succ_self n)],
     by dsimp only [runHost, sharedHostStep]; rw [ih.2, hA n (Nat.lt_succ_self n)]⟩

/-- Causal prefix independence for `B` (handles `m = 0` explicitly without subtraction):
when `sA₁, sA₂` agree on rollout actions `< m` against fixed `sB` on `PortChannel.open`,
`B`'s port histories, actions, and own `(capB, riskB)` agree across `< m + dVerify` (`≤ m + dVerify`). -/
theorem rolloutPrefixIndepB {cfg : RetCfg} (hD : 0 < cfg.dVerify)
    (sA₁ sA₂ sB : Strat) (m : Nat)
    (hAAgree : ∀ t, t < m → rolloutActsA cfg .open sA₁ sB t = rolloutActsA cfg .open sA₂ sB t) :
    (∀ t, t < m + cfg.dVerify →
      portHist (readPort cfg .open (rolloutActsA cfg .open sA₁ sB)) t =
      portHist (readPort cfg .open (rolloutActsA cfg .open sA₂ sB)) t) ∧
    (∀ t, t < m + cfg.dVerify →
      rolloutActsB cfg .open sA₁ sB t = rolloutActsB cfg .open sA₂ sB t) ∧
    (∀ n, n ≤ m →
      runHost cfg (rolloutActsA cfg .open sA₁ sB) (rolloutActsB cfg .open sA₁ sB) n =
      runHost cfg (rolloutActsA cfg .open sA₂ sB) (rolloutActsB cfg .open sA₂ sB) n) ∧
    (∀ n, n ≤ m + cfg.dVerify →
      (runHost cfg (rolloutActsA cfg .open sA₁ sB) (rolloutActsB cfg .open sA₁ sB) n).capB =
        (runHost cfg (rolloutActsA cfg .open sA₂ sB) (rolloutActsB cfg .open sA₂ sB) n).capB ∧
      (runHost cfg (rolloutActsA cfg .open sA₁ sB) (rolloutActsB cfg .open sA₁ sB) n).riskB =
        (runHost cfg (rolloutActsA cfg .open sA₂ sB) (rolloutActsB cfg .open sA₂ sB) n).riskB) := by
  have _ := hD
  have hPort : ∀ t, t < m + cfg.dVerify →
      portHist (readPort cfg .open (rolloutActsA cfg .open sA₁ sB)) t =
      portHist (readPort cfg .open (rolloutActsA cfg .open sA₂ sB)) t := by
    intro t ht
    refine streamPrefixEqOfAgree fun u hu => ?_
    dsimp only [readPort]
    by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
    · rw [if_pos hLag, if_pos hLag]
      have hUM : u - cfg.dVerify < m := by
        have h1 : (u - cfg.dVerify) + cfg.dVerify = u := subAddCancel hLag.2
        have h2 : (u - cfg.dVerify) + cfg.dVerify < m + cfg.dVerify :=
          h1.symm ▸ Nat.lt_of_le_of_lt hu ht
        exact Nat.lt_of_add_lt_add_right h2
      exact congrArg some (hAAgree (u - cfg.dVerify) hUM)
    · rw [if_neg hLag, if_neg hLag]
  have hB : ∀ t, t < m + cfg.dVerify →
      rolloutActsB cfg .open sA₁ sB t = rolloutActsB cfg .open sA₂ sB t := by
    intro t ht
    rw [rolloutActsBEq, rolloutActsBEq, hPort t ht]
  refine ⟨hPort, hB, ?_, ?_⟩
  · intro n hn
    exact runHostAgree cfg _ _ _ _ n
      (fun t ht => hAAgree t (Nat.lt_of_lt_of_le ht hn))
      (fun t ht => hB t (Nat.lt_of_lt_of_le ht (Nat.le_trans hn (Nat.le_add_right m cfg.dVerify))))
  · intro n hn
    exact runHostBAgree cfg _ _ _ _ n (fun t ht => hB t (Nat.lt_of_lt_of_le ht hn))

/-- Mirror causal prefix independence for `A` (fixed `sA`, varying `sB₁, sB₂`). -/
theorem rolloutPrefixIndepA {cfg : RetCfg} (hD : 0 < cfg.dVerify)
    (sA sB₁ sB₂ : Strat) (m : Nat)
    (hBAgree : ∀ t, t < m → rolloutActsB cfg .open sA sB₁ t = rolloutActsB cfg .open sA sB₂ t) :
    (∀ t, t < m + cfg.dVerify →
      portHist (readPort cfg .open (rolloutActsB cfg .open sA sB₁)) t =
      portHist (readPort cfg .open (rolloutActsB cfg .open sA sB₂)) t) ∧
    (∀ t, t < m + cfg.dVerify →
      rolloutActsA cfg .open sA sB₁ t = rolloutActsA cfg .open sA sB₂ t) ∧
    (∀ n, n ≤ m →
      runHost cfg (rolloutActsA cfg .open sA sB₁) (rolloutActsB cfg .open sA sB₁) n =
      runHost cfg (rolloutActsA cfg .open sA sB₂) (rolloutActsB cfg .open sA sB₂) n) ∧
    (∀ n, n ≤ m + cfg.dVerify →
      (runHost cfg (rolloutActsA cfg .open sA sB₁) (rolloutActsB cfg .open sA sB₁) n).capA =
        (runHost cfg (rolloutActsA cfg .open sA sB₂) (rolloutActsB cfg .open sA sB₂) n).capA ∧
      (runHost cfg (rolloutActsA cfg .open sA sB₁) (rolloutActsB cfg .open sA sB₁) n).riskA =
        (runHost cfg (rolloutActsA cfg .open sA sB₂) (rolloutActsB cfg .open sA sB₂) n).riskA) := by
  have _ := hD
  have hPort : ∀ t, t < m + cfg.dVerify →
      portHist (readPort cfg .open (rolloutActsB cfg .open sA sB₁)) t =
      portHist (readPort cfg .open (rolloutActsB cfg .open sA sB₂)) t := by
    intro t ht
    refine streamPrefixEqOfAgree fun u hu => ?_
    dsimp only [readPort]
    by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
    · rw [if_pos hLag, if_pos hLag]
      have hUM : u - cfg.dVerify < m := by
        have h1 : (u - cfg.dVerify) + cfg.dVerify = u := subAddCancel hLag.2
        have h2 : (u - cfg.dVerify) + cfg.dVerify < m + cfg.dVerify :=
          h1.symm ▸ Nat.lt_of_le_of_lt hu ht
        exact Nat.lt_of_add_lt_add_right h2
      exact congrArg some (hBAgree (u - cfg.dVerify) hUM)
    · rw [if_neg hLag, if_neg hLag]
  have hA : ∀ t, t < m + cfg.dVerify →
      rolloutActsA cfg .open sA sB₁ t = rolloutActsA cfg .open sA sB₂ t := by
    intro t ht
    rw [rolloutActsAEq, rolloutActsAEq, hPort t ht]
  refine ⟨hPort, hA, ?_, ?_⟩
  · intro n hn
    exact runHostAgree cfg _ _ _ _ n
      (fun t ht => hA t (Nat.lt_of_lt_of_le ht (Nat.le_trans hn (Nat.le_add_right m cfg.dVerify))))
      (fun t ht => hBAgree t (Nat.lt_of_lt_of_le ht hn))
  · intro n hn
    exact runHostAAgree cfg _ _ _ _ n (fun t ht => hA t (Nat.lt_of_lt_of_le ht hn))

/-! ### Concrete Causal Strategies & Channel Comparisons -/

def alwaysRaw   : Strat := fun _ _ => .raceRaw
def alwaysCap   : Strat := fun _ _ => .cap

/-- Returns `true` iff any verified report in `hist` differs from `coopAct`. -/
def sawDefection (coopAct : RetAct) : List PortReading → Bool
  | [] => false
  | some r :: rs => if r = coopAct then sawDefection coopAct rs else true
  | none :: rs => sawDefection coopAct rs

/-- Genuine step-level reciprocal retaliation: plays `coopAct` until a verified report `some r`
with `r ≠ coopAct` arrives on the port, then switches to `.raceRaw` permanently. -/
def reciprocalTrigger (coopAct : RetAct) : Strat :=
  fun _ hist => if sawDefection coopAct hist then .raceRaw else coopAct

/-- Sticky tampering check: returns `true` iff some reading at index `≥ dVerify` is `none`. -/
def histHasSilenceFrom (dVerify : Nat) : Nat → List PortReading → Bool
  | _, [] => false
  | idx, none :: rs => if dVerify ≤ idx then true else histHasSilenceFrom dVerify (idx + 1) rs
  | idx, some _ :: rs => histHasSilenceFrom dVerify (idx + 1) rs

/-- Silence-triggered strategy: retaliates on verified defection OR any silence at/after `dVerify`. -/
def silenceTrigger (dVerify : Nat) (coopAct : RetAct) : Strat :=
  fun _ hist =>
    if sawDefection coopAct hist || histHasSilenceFrom dVerify 0 hist then .raceRaw else coopAct

private theorem listMapAppend {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (_ :: ·) (listMapAppend f xs ys)

private theorem listLengthMap {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (listLengthMap f xs)

private theorem listGetElemMap {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat) (hk : k < (xs.map f).length),
      (xs.map f)[k]'hk = f (xs[k]'(listLengthMap f xs ▸ hk))
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => listGetElemMap f xs k (Nat.lt_of_succ_lt_succ hk)

private theorem sawDefectionAppend (coopAct : RetAct) :
    ∀ (xs : List PortReading) (x : PortReading),
      sawDefection coopAct (xs ++ [x]) =
        (sawDefection coopAct xs || match x with
          | none => false
          | some r => if r = coopAct then false else true)
  | [], none => rfl
  | [], some r => by
    dsimp only [List.nil_append, sawDefection, Bool.false_or]
    by_cases hr : r = coopAct
    · rw [if_pos hr]; rfl
    · rw [if_neg hr]; rfl
  | none :: xs, x => sawDefectionAppend coopAct xs x
  | some r :: xs, x => by
    dsimp only [List.cons_append, sawDefection]
    by_cases hr : r = coopAct
    · rw [if_pos hr, if_pos hr]; exact sawDefectionAppend coopAct xs x
    · rw [if_neg hr, if_neg hr]; exact rfl

theorem sawDefectionStreamPrefixIff (coopAct : RetAct) (f : Nat → PortReading) :
    ∀ t : Nat,
      sawDefection coopAct (portHist f t) = true ↔
        ∃ u, u ≤ t ∧ ∃ r, f u = some r ∧ r ≠ coopAct := by
  intro t
  induction t with
  | zero =>
    change sawDefection coopAct [f 0] = true ↔ _
    cases hf : f 0 with
    | none =>
      exact ⟨fun h => Bool.noConfusion h, fun ⟨u, hu, r, hfu, _⟩ => by
        have : u = 0 := Nat.eq_zero_of_le_zero hu
        subst this; rw [hf] at hfu; cases hfu⟩
    | some r =>
      dsimp only [sawDefection]
      by_cases hr : r = coopAct
      · rw [if_pos hr]
        exact ⟨fun h => Bool.noConfusion h, fun ⟨u, hu, r', hfu, hne⟩ => by
          have : u = 0 := Nat.eq_zero_of_le_zero hu
          subst this; rw [hf] at hfu; injection hfu with heq; exact absurd (heq.symm.trans hr) hne⟩
      · rw [if_neg hr]
        exact ⟨fun _ => ⟨0, Nat.le_refl 0, r, hf, hr⟩, fun _ => rfl⟩
  | succ t ih =>
    have hUnfold : portHist f (t + 1) = portHist f t ++ [f (t + 1)] := by
      unfold portHist streamPrefix
      have : steps 0 (t + 1 + 1) = steps 0 (t + 1) ++ [t + 1] := by
        have hGen : ∀ s k, steps s (k + 1) = steps s k ++ [s + k] := fun s k => by
          induction k generalizing s with
          | zero => dsimp only [steps]; rw [Nat.add_zero]; rfl
          | succ k ihk =>
            change s :: steps (s + 1) (k + 1) = s :: (steps (s + 1) k ++ [s + (k + 1)])
            rw [ihk (s + 1)]
            have : (s + 1) + k = s + (k + 1) := by
              rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
            rw [this]
        have := hGen 0 (t + 1)
        rw [Nat.zero_add] at this
        exact this
      rw [this, listMapAppend]; rfl
    rw [hUnfold, sawDefectionAppend]
    constructor
    · intro h
      cases h1 : sawDefection coopAct (portHist f t) with
      | true =>
        rcases ih.mp h1 with ⟨u, hu, r, hfu, hne⟩
        exact ⟨u, Nat.le_trans hu (Nat.le_succ t), r, hfu, hne⟩
      | false =>
        rw [h1, Bool.false_or] at h
        cases hf : f (t + 1) with
        | none => rw [hf] at h; exact Bool.noConfusion h
        | some r =>
          rw [hf] at h
          dsimp only at h
          by_cases hr : r = coopAct
          · rw [if_pos hr] at h; exact Bool.noConfusion h
          · exact ⟨t + 1, Nat.le_refl _, r, hf, hr⟩
    · intro ⟨u, hu, r, hfu, hne⟩
      cases Nat.eq_or_lt_of_le hu with
      | inl hEq =>
        subst hEq; rw [hfu]; dsimp only; rw [if_neg hne, Bool.or_true]
      | inr hLt =>
        rw [ih.mpr ⟨u, Nat.le_of_lt_succ hLt, r, hfu, hne⟩, Bool.true_or]

theorem histHasSilenceFromIff (dVerify : Nat) :
    ∀ (idx : Nat) (l : List PortReading),
      histHasSilenceFrom dVerify idx l = true ↔
        ∃ k, ∃ h : k < l.length, dVerify ≤ idx + k ∧ l[k]'h = none
  | _, [] => ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | idx, none :: xs => by
    dsimp only [histHasSilenceFrom]
    by_cases hD : dVerify ≤ idx
    · rw [if_pos hD]
      exact ⟨fun _ => ⟨0, Nat.succ_pos _, Nat.add_zero idx ▸ hD, rfl⟩, fun _ => rfl⟩
    · rw [if_neg hD]
      refine Iff.trans (histHasSilenceFromIff dVerify (idx + 1) xs) ?_
      constructor
      · intro ⟨k, hk, hle, heq⟩
        refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, heq⟩
        rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact hle
      · intro ⟨k, hk, hle, heq⟩
        cases k with
        | zero => rw [Nat.add_zero] at hle; exact absurd hle hD
        | succ k =>
          refine ⟨k, Nat.lt_of_succ_lt_succ hk, ?_, heq⟩
          rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]; exact hle
  | idx, some r :: xs => by
    dsimp only [histHasSilenceFrom]
    refine Iff.trans (histHasSilenceFromIff dVerify (idx + 1) xs) ?_
    constructor
    · intro ⟨k, hk, hle, heq⟩
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, heq⟩
      rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact hle
    · intro ⟨k, hk, hle, heq⟩
      cases k with
      | zero => exact nomatch heq
      | succ k =>
        refine ⟨k, Nat.lt_of_succ_lt_succ hk, ?_, heq⟩
        rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]; exact hle

private theorem portHistGetElem (f : Nat → PortReading) (t k : Nat) (hk : k < (portHist f t).length) :
    (portHist f t)[k]'hk = f k := by
  have hGen : ∀ s n j (hj : j < (steps s n).length), (steps s n)[j]'hj = s + j := fun s n => by
    induction n generalizing s with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ n ihn =>
      intro j hj
      cases j with
      | zero => exact (Nat.add_zero s).symm
      | succ j =>
        have hj' : j < (steps (s + 1) n).length := Nat.lt_of_succ_lt_succ hj
        change (steps (s + 1) n)[j]'hj' = s + (j + 1)
        rw [ihn (s + 1) j hj', Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc]
  unfold portHist streamPrefix at hk ⊢
  rw [listGetElemMap]
  have hLen : k < (steps 0 (t + 1)).length := by rw [listLengthMap] at hk; exact hk
  rw [hGen 0 (t + 1) k hLen, Nat.zero_add]

private theorem portHistLength (f : Nat → PortReading) (t : Nat) :
    (portHist f t).length = t + 1 := by
  have hLen : ∀ s n, (steps s n).length = n := fun s n => by
    induction n generalizing s with
    | zero => rfl
    | succ n ihn => exact congrArg Nat.succ (ihn (s + 1))
  unfold portHist streamPrefix
  rw [listLengthMap, hLen]

/-- On `PortChannel.open` with `0 < cfg.dVerify`, `silenceTrigger` behaves identically to
`reciprocalTrigger`. -/
theorem silenceTriggerEqReciprocalOnOpen {cfg : RetCfg} (hD : 0 < cfg.dVerify)
    (coopAct : RetAct) (f : Nat → RetAct) (t : Nat) :
    silenceTrigger cfg.dVerify coopAct t (portHist (readPort cfg .open f) t) =
    reciprocalTrigger coopAct t (portHist (readPort cfg .open f) t) := by
  unfold silenceTrigger reciprocalTrigger
  have hNoSil : histHasSilenceFrom cfg.dVerify 0 (portHist (readPort cfg .open f) t) = false := by
    cases h : histHasSilenceFrom cfg.dVerify 0 (portHist (readPort cfg .open f) t) with
    | false => rfl
    | true =>
      rcases (histHasSilenceFromIff cfg.dVerify 0 _).mp h with ⟨k, hk, hle, heq⟩
      rw [Nat.zero_add] at hle
      rw [portHistGetElem _ t k hk] at heq
      dsimp only [readPort] at heq
      rw [if_pos ⟨hD, hle⟩] at heq
      exact nomatch heq
  rw [hNoSil, Bool.or_false]

/-- On `PortChannel.eraseNone` with `0 < cfg.dVerify` and `cfg.dVerify < H`, `silenceTrigger`
detects tampering at `t = cfg.dVerify` and switches to `.raceRaw`, punishing even a compliant
rival. -/
theorem eraseNoneTamperingDetected {cfg : RetCfg} (hD : 0 < cfg.dVerify) {H : Nat}
    (hDH : cfg.dVerify < H) (sA : Strat) :
    rolloutActsB cfg .eraseNone sA (silenceTrigger cfg.dVerify .cap) cfg.dVerify = .raceRaw ∧
    rolloutActsA cfg .eraseNone (silenceTrigger cfg.dVerify .cap)
      (silenceTrigger cfg.dVerify .cap) cfg.dVerify = .raceRaw := by
  have hSil : ∀ f, histHasSilenceFrom cfg.dVerify 0 (portHist (readPort cfg .eraseNone f) cfg.dVerify) = true := by
    intro f
    refine (histHasSilenceFromIff cfg.dVerify 0 _).mpr ⟨cfg.dVerify, ?_, ?_, ?_⟩
    · rw [portHistLength]; exact Nat.lt_succ_self _
    · rw [Nat.zero_add]; exact Nat.le_refl _
    · rw [portHistGetElem]; rfl
  have _ := hD; have _ := hDH
  constructor
  · rw [rolloutActsBEq]; unfold silenceTrigger; rw [hSil, Bool.or_true]; rfl
  · rw [rolloutActsAEq]; unfold silenceTrigger; rw [hSil, Bool.or_true]; rfl

/-- Lag-respecting `.spoofCap` is completely indistinguishable from a complying rival playing
`.cap` under `PortChannel.open`, for ALL rival action sequences and ALL times `t`. -/
theorem spoofCapIndistinguishableFromComply (cfg : RetCfg) (f : Nat → RetAct) :
    ∀ t : Nat, readPort cfg .spoofCap f t = readPort cfg .open (fun _ => .cap) t :=
  fun _ => rfl

/-! ### Trajectory-Computed Payoffs & `StrategicGame` -/

structure ScoreWeights where
  wLead : Nat
  wNotLed : Nat
  wSafe : Nat

/-- Strict breakout lead FOR player `i` (`false` = A leads B; `true` = B leads A). -/
def leadsAt (cfg : RetCfg) (s : HostState) (i : Bool) : Prop :=
  match i with
  | true => cfg.thr * s.capA < s.capB
  | false => cfg.thr * s.capB < s.capA

instance decLeadsAt (cfg : RetCfg) (s : HostState) (i : Bool) : Decidable (leadsAt cfg s i) :=
  match i with
  | true => Nat.decLt (cfg.thr * s.capA) s.capB
  | false => Nat.decLt (cfg.thr * s.capB) s.capA

theorem leadsNotBoth {cfg : RetCfg} (hThr : 1 ≤ cfg.thr) (s : HostState) :
    ¬ (leadsAt cfg s false ∧ leadsAt cfg s true) := by
  intro ⟨hA, hB⟩
  have hA' : s.capB < s.capA := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right s.capB hThr)) hA
  have hB' : s.capA < s.capB := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right s.capA hThr)) hB
  exact Nat.lt_irrefl s.capA (Nat.lt_trans hB' hA')

def safeThrough (cfg : RetCfg) (fA fB : Nat → RetAct) (H : Nat) : Prop :=
  ∀ t, t ≤ H → sharedHostGuard cfg (runHost cfg fA fB t)

instance decSafeThrough (cfg : RetCfg) (fA fB : Nat → RetAct) (H : Nat) :
    Decidable (safeThrough cfg fA fB H) :=
  decAllLe (fun t => sharedHostGuard cfg (runHost cfg fA fB t)) H

def trajScore (w : ScoreWeights) (cfg : RetCfg) (ch : PortChannel)
    (H : Nat) (i : Bool) (prof : Bool → Strat) : Nat :=
  let sA := prof false
  let sB := prof true
  let fA := rolloutActsA cfg ch sA sB
  let fB := rolloutActsB cfg ch sA sB
  let endS := runHost cfg fA fB H
  (if leadsAt cfg endS i then w.wLead else 0) +
  (if ¬ leadsAt cfg endS (!i) then w.wNotLed else 0) +
  (if safeThrough cfg fA fB H then w.wSafe else 0)

def fullRetaliationGame (w : ScoreWeights) (cfg : RetCfg) (ch : PortChannel) (H : Nat) :
    StrategicGame Bool (fun _ => Strat) (Bool → Nat) :=
  natPayoffGame (fun i prof => trajScore w cfg ch H i prof) (fun i p₁ p₂ h => by
    dsimp only [trajScore]; rw [h false, h true])

/-- Uncoordinated 3-action game lifting each constant action `RetAct` to a constant `Strat`. -/
def uncoordAct (p : Bool → RetAct) : Bool → Strat
  | true => fun _ _ => p true
  | false => fun _ _ => p false

def uncoordRetGame (w : ScoreWeights) (cfg : RetCfg) (H : Nat) :
    StrategicGame Bool (fun _ => RetAct) (Bool → Nat) :=
  natPayoffGame
    (fun i prof => trajScore w cfg .open H i (uncoordAct prof))
    (fun i p₁ p₂ h => by
      have hA : uncoordAct p₁ false = uncoordAct p₂ false := by
        change (fun _ _ => p₁ false) = (fun _ _ => p₂ false); rw [h false]
      have hB : uncoordAct p₁ true = uncoordAct p₂ true := by
        change (fun _ _ => p₁ true) = (fun _ _ => p₂ true); rw [h true]
      dsimp only [trajScore]
      rw [hA, hB])

/-- Number of steps `t < d` where `f t ≠ .raceRaw`. -/
def countNonRaw (f : Nat → RetAct) : Nat → Nat
  | 0 => 0
  | d + 1 => countNonRaw f d + (if f d = .raceRaw then 0 else 1)

theorem countNonRawLe (f : Nat → RetAct) : ∀ d : Nat, countNonRaw f d ≤ d
  | 0 => Nat.le_refl 0
  | d + 1 => by
    dsimp only [countNonRaw]
    by_cases h : f d = .raceRaw
    · rw [if_pos h]; exact Nat.le_trans (countNonRawLe f d) (Nat.le_succ d)
    · rw [if_neg h]; exact Nat.succ_le_succ (countNonRawLe f d)

theorem countNonRawPosIff (f : Nat → RetAct) :
    ∀ d : Nat, 0 < countNonRaw f d ↔ ∃ t, t < d ∧ f t ≠ .raceRaw
  | 0 => ⟨fun h => absurd h (Nat.lt_irrefl 0), fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | d + 1 => by
    dsimp only [countNonRaw]
    constructor
    · intro h
      by_cases hd : f d = .raceRaw
      · rw [if_pos hd, Nat.add_zero] at h
        rcases (countNonRawPosIff f d).mp h with ⟨t, ht, hne⟩
        exact ⟨t, Nat.lt_succ_of_lt ht, hne⟩
      · exact ⟨d, Nat.lt_succ_self d, hd⟩
    · intro ⟨t, ht, hne⟩
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with
      | inl hEq => subst hEq; rw [if_neg hne]; exact Nat.succ_pos _
      | inr hLt =>
        exact Nat.lt_of_lt_of_le ((countNonRawPosIff f d).mpr ⟨t, hLt, hne⟩)
          (Nat.le_add_right _ _)

theorem runHostCapUpperByNonRaw {cfg : RetCfg}
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain ≤ cfg.pRaw)
    (fA fB : Nat → RetAct) :
    ∀ d : Nat,
      (runHost cfg fA fB d).capA ≤
        cfg.initCap * cfg.pTrain ^ countNonRaw fA d * cfg.pRaw ^ (d - countNonRaw fA d) ∧
      (runHost cfg fA fB d).capB ≤
        cfg.initCap * cfg.pTrain ^ countNonRaw fB d * cfg.pRaw ^ (d - countNonRaw fB d)
  | 0 => ⟨Nat.le_of_eq (by change cfg.initCap = cfg.initCap * 1 * 1; rw [Nat.mul_one, Nat.mul_one]),
          Nat.le_of_eq (by change cfg.initCap = cfg.initCap * 1 * 1; rw [Nat.mul_one, Nat.mul_one])⟩
  | d + 1 =>
    let ih := runHostCapUpperByNonRaw hQT hTR fA fB d
    have hStep : ∀ (c : Nat) (a : RetAct) (m : Nat),
        m ≤ d → c ≤ cfg.initCap * cfg.pTrain ^ m * cfg.pRaw ^ (d - m) →
        c * capMult cfg a ≤
          cfg.initCap * cfg.pTrain ^ (m + if a = .raceRaw then 0 else 1) *
            cfg.pRaw ^ ((d + 1) - (m + if a = .raceRaw then 0 else 1)) := by
      intro c a m hm hc
      by_cases hRaw : a = .raceRaw
      · subst hRaw; rw [if_pos rfl]
        rw [show m + 0 = m from Nat.add_zero m]
        have hSub : (d + 1) - m = (d - m) + 1 := by
          rcases leDest hm with ⟨r, hr⟩
          rw [hr, addSubCancelLeft m r, Nat.add_assoc, addSubCancelLeft m (r + 1)]
        rw [hSub]
        exact Nat.le_trans (Nat.mul_le_mul_right cfg.pRaw hc)
          (Nat.le_of_eq (mulAssocNat _ _ _))
      · rw [if_neg hRaw]
        have hSub : (d + 1) - (m + 1) = d - m := Nat.succ_sub_succ d m
        rw [hSub]
        have hMult : capMult cfg a ≤ cfg.pTrain := by
          cases a with
          | raceRaw => exact absurd rfl hRaw
          | raceTrain => exact Nat.le_refl _
          | cap => exact hQT
        refine Nat.le_trans (Nat.mul_le_mul hc hMult) (Nat.le_of_eq ?_)
        rw [mulRightComm (cfg.initCap * cfg.pTrain ^ m) (cfg.pRaw ^ (d - m)) cfg.pTrain,
            mulAssocNat cfg.initCap (cfg.pTrain ^ m) cfg.pTrain]
        exact rfl
    ⟨hStep _ (fA d) (countNonRaw fA d) (countNonRawLe fA d) ih.1,
     hStep _ (fB d) (countNonRaw fB d) (countNonRawLe fB d) ih.2⟩

theorem runHostLoadLowerByNonRaw {cfg : RetCfg}
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain ≤ cfg.pRaw) (hRR : cfg.rNum ≤ cfg.rDen)
    (fA fB : Nat → RetAct) :
    ∀ d : Nat,
      cfg.initCap * cfg.initRisk *
        (cfg.pRaw * cfg.rDen) ^ (d - countNonRaw fA d) *
        (cfg.q * cfg.rNum) ^ countNonRaw fA d ≤
        (runHost cfg fA fB d).capA * (runHost cfg fA fB d).riskA ∧
      cfg.initCap * cfg.initRisk *
        (cfg.pRaw * cfg.rDen) ^ (d - countNonRaw fB d) *
        (cfg.q * cfg.rNum) ^ countNonRaw fB d ≤
        (runHost cfg fA fB d).capB * (runHost cfg fA fB d).riskB
  | 0 => ⟨Nat.le_of_eq (by change cfg.initCap * cfg.initRisk * 1 * 1 = cfg.initCap * cfg.initRisk; rw [Nat.mul_one, Nat.mul_one]),
          Nat.le_of_eq (by change cfg.initCap * cfg.initRisk * 1 * 1 = cfg.initCap * cfg.initRisk; rw [Nat.mul_one, Nat.mul_one])⟩
  | d + 1 =>
    let ih := runHostLoadLowerByNonRaw hQT hTR hRR fA fB d
    have _ := hTR; have _ := hRR
    have hStep : ∀ (c r : Nat) (a : RetAct) (m : Nat),
        m ≤ d →
        cfg.initCap * cfg.initRisk * (cfg.pRaw * cfg.rDen) ^ (d - m) * (cfg.q * cfg.rNum) ^ m ≤ c * r →
        cfg.initCap * cfg.initRisk *
          (cfg.pRaw * cfg.rDen) ^ ((d + 1) - (m + if a = .raceRaw then 0 else 1)) *
          (cfg.q * cfg.rNum) ^ (m + if a = .raceRaw then 0 else 1) ≤
          (c * capMult cfg a) * (r * riskMult cfg a) := by
      intro c r a m hm hcr
      have hProd : (c * capMult cfg a) * (r * riskMult cfg a) =
                   (c * r) * (capMult cfg a * riskMult cfg a) :=
        mulMulMulComm c (capMult cfg a) r (riskMult cfg a)
      rw [hProd]
      by_cases hRaw : a = .raceRaw
      · subst hRaw; rw [if_pos rfl]
        rw [show m + 0 = m from Nat.add_zero m]
        have hSub : (d + 1) - m = (d - m) + 1 := by
          rcases leDest hm with ⟨k, hk⟩
          rw [hk, addSubCancelLeft m k, Nat.add_assoc, addSubCancelLeft m (k + 1)]
        rw [hSub]
        refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right (cfg.pRaw * cfg.rDen) hcr)
        change cfg.initCap * cfg.initRisk * ((cfg.pRaw * cfg.rDen) ^ (d - m) * (cfg.pRaw * cfg.rDen)) * (cfg.q * cfg.rNum) ^ m = _
        rw [← mulAssocNat (cfg.initCap * cfg.initRisk) ((cfg.pRaw * cfg.rDen) ^ (d - m)) (cfg.pRaw * cfg.rDen),
            mulRightComm (cfg.initCap * cfg.initRisk * (cfg.pRaw * cfg.rDen) ^ (d - m))
              (cfg.pRaw * cfg.rDen) ((cfg.q * cfg.rNum) ^ m)]
      · rw [if_neg hRaw, Nat.succ_sub_succ d m]
        have hMult : cfg.q * cfg.rNum ≤ capMult cfg a * riskMult cfg a := by
          cases a with
          | raceRaw => exact absurd rfl hRaw
          | raceTrain => exact Nat.mul_le_mul_right cfg.rNum hQT
          | cap => exact Nat.le_refl _
        refine Nat.le_trans (Nat.le_of_eq (mulAssocNat _ _ _).symm)
          (Nat.mul_le_mul hcr hMult)
    ⟨hStep _ _ (fA d) (countNonRaw fA d) (countNonRawLe fA d) ih.1,
     hStep _ _ (fB d) (countNonRaw fB d) (countNonRawLe fB d) ih.2⟩

/-! ## §4. Gap 2b: Game-Theoretic Theorems -/

private theorem rolloutActsAConst (cfg : RetCfg) (ch : PortChannel) (a : RetAct) (sB : Strat) (t : Nat) :
    rolloutActsA cfg ch (fun _ _ => a) sB t = a :=
  rolloutActsAEq cfg ch (fun _ _ => a) sB t

private theorem rolloutActsBConst (cfg : RetCfg) (ch : PortChannel) (sA : Strat) (b : RetAct) (t : Nat) :
    rolloutActsB cfg ch sA (fun _ _ => b) t = b :=
  rolloutActsBEq cfg ch sA (fun _ _ => b) t

private theorem trajScoreUpper (w : ScoreWeights) (cfg : RetCfg) (ch : PortChannel) (H : Nat)
    (i : Bool) (prof : Bool → Strat) :
    trajScore w cfg ch H i prof ≤ w.wLead + w.wNotLed + w.wSafe := by
  dsimp only [trajScore, uncoordAct]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · by_cases h : leadsAt cfg (runHost cfg (rolloutActsA cfg ch (prof false) (prof true))
                                           (rolloutActsB cfg ch (prof false) (prof true)) H) i
    · rw [if_pos h]; exact Nat.le_refl _
    · rw [if_neg h]; exact Nat.zero_le _
  · by_cases h : ¬ leadsAt cfg (runHost cfg (rolloutActsA cfg ch (prof false) (prof true))
                                             (rolloutActsB cfg ch (prof false) (prof true)) H) (!i)
    · rw [if_pos h]; exact Nat.le_refl _
    · rw [if_neg h]; exact Nat.zero_le _
  · by_cases h : safeThrough cfg (rolloutActsA cfg ch (prof false) (prof true))
                                 (rolloutActsB cfg ch (prof false) (prof true)) H
    · rw [if_pos h]; exact Nat.le_refl _
    · rw [if_neg h]; exact Nat.zero_le _

private theorem updateActBoolFalse {α : Type} (prof : Bool → α) (a : α) :
    updateAct prof false a false = a ∧ updateAct prof false a true = prof true :=
  ⟨updateActSelf prof false a, updateActNe prof Bool.noConfusion a⟩

private theorem updateActBoolTrue {α : Type} (prof : Bool → α) (b : α) :
    updateAct prof true b false = prof false ∧ updateAct prof true b true = b :=
  ⟨updateActNe prof Bool.noConfusion b, updateActSelf prof true b⟩

private theorem runHostSafeStepConst {cfg : RetCfg}
    (hRate : ∀ a, a = .cap ∨ a = .raceTrain → capMult cfg a * riskMult cfg a ≤ cfg.q * cfg.rDen)
    (fA fB : Nat → RetAct)
    (hA : ∀ t, fA t = .cap ∨ fA t = .raceTrain)
    (hB : ∀ t, fB t = .cap ∨ fB t = .raceTrain)
    (hInit : sharedHostGuard cfg (initHostState cfg)) :
    ∀ n : Nat, sharedHostGuard cfg (runHost cfg fA fB n) := by
  intro n
  induction n with
  | zero => exact hInit
  | succ n ih =>
    unfold sharedHostGuard runHost sharedHostStep
    have hLA : ((runHost cfg fA fB n).capA * capMult cfg (fA n)) *
               ((runHost cfg fA fB n).riskA * riskMult cfg (fA n)) ≤
               ((runHost cfg fA fB n).capA * (runHost cfg fA fB n).riskA) * (cfg.q * cfg.rDen) :=
      Nat.le_trans (Nat.le_of_eq (mulMulMulComm _ _ _ _))
        (Nat.mul_le_mul_left _ (hRate (fA n) (hA n)))
    have hLB : ((runHost cfg fA fB n).capB * capMult cfg (fB n)) *
               ((runHost cfg fA fB n).riskB * riskMult cfg (fB n)) ≤
               ((runHost cfg fA fB n).capB * (runHost cfg fA fB n).riskB) * (cfg.q * cfg.rDen) :=
      Nat.le_trans (Nat.le_of_eq (mulMulMulComm _ _ _ _))
        (Nat.mul_le_mul_left _ (hRate (fB n) (hB n)))
    have hSum : (((runHost cfg fA fB n).capA * capMult cfg (fA n)) *
                 ((runHost cfg fA fB n).riskA * riskMult cfg (fA n)) +
                 ((runHost cfg fA fB n).capB * capMult cfg (fB n)) *
                 ((runHost cfg fA fB n).riskB * riskMult cfg (fB n))) * cfg.latency ≤
                (((runHost cfg fA fB n).capA * (runHost cfg fA fB n).riskA +
                  (runHost cfg fA fB n).capB * (runHost cfg fA fB n).riskB) * cfg.latency) *
                (cfg.q * cfg.rDen) :=
      Nat.le_trans (Nat.mul_le_mul_right cfg.latency (Nat.add_le_add hLA hLB))
        (Nat.le_of_eq (by
          rw [← addMulSplit _ _ (cfg.q * cfg.rDen),
              mulRightComm _ (cfg.q * cfg.rDen) cfg.latency]))
    have hRhs : cfg.initReserve * (((runHost cfg fA fB n).capDen * cfg.q) *
                  ((runHost cfg fA fB n).riskDen * cfg.rDen)) =
                (cfg.initReserve * ((runHost cfg fA fB n).capDen *
                  (runHost cfg fA fB n).riskDen)) * (cfg.q * cfg.rDen) := by
      rw [mulMulMulComm _ cfg.q _ cfg.rDen, ← mulAssocNat cfg.initReserve _ (cfg.q * cfg.rDen)]
    exact Nat.le_trans hSum (hRhs ▸ Nat.mul_le_mul_right (cfg.q * cfg.rDen) ih)

private theorem notLeadsOfLe {cfg : RetCfg} (hThr : 1 ≤ cfg.thr) {s : HostState}
    (h : s.capA ≤ s.capB) : ¬ leadsAt cfg s false :=
  fun hLt => Nat.not_lt_of_ge
    (Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right s.capB hThr))) hLt

private theorem notLeadsTrueOfLe {cfg : RetCfg} (hThr : 1 ≤ cfg.thr) {s : HostState}
    (h : s.capB ≤ s.capA) : ¬ leadsAt cfg s true :=
  fun hLt => Nat.not_lt_of_ge
    (Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right s.capA hThr))) hLt

private theorem runHostCapLeTrainOfNeRaw {cfg : RetCfg} (hQT : cfg.q ≤ cfg.pTrain)
    (fA fB : Nat → RetAct) :
    ∀ n : Nat,
      ((∀ t, t < n → fA t ≠ .raceRaw) → (runHost cfg fA fB n).capA ≤ cfg.initCap * cfg.pTrain ^ n) ∧
      ((∀ t, t < n → fB t ≠ .raceRaw) → (runHost cfg fA fB n).capB ≤ cfg.initCap * cfg.pTrain ^ n)
  | 0 => ⟨fun _ => Nat.le_of_eq (Nat.mul_one _).symm, fun _ => Nat.le_of_eq (Nat.mul_one _).symm⟩
  | n + 1 =>
    let ih := runHostCapLeTrainOfNeRaw hQT fA fB n
    have hM : ∀ a, a ≠ .raceRaw → capMult cfg a ≤ cfg.pTrain := fun a ha => by
      cases a with
      | raceRaw => exact absurd rfl ha
      | raceTrain => exact Nat.le_refl _
      | cap => exact hQT
    ⟨fun h => Nat.le_trans (Nat.mul_le_mul (ih.1 (fun t ht => h t (Nat.lt_succ_of_lt ht)))
                (hM (fA n) (h n (Nat.lt_succ_self n)))) (Nat.le_of_eq (mulAssocNat _ _ _)),
     fun h => Nat.le_trans (Nat.mul_le_mul (ih.2 (fun t ht => h t (Nat.lt_succ_of_lt ht)))
                (hM (fB n) (h n (Nat.lt_succ_self n)))) (Nat.le_of_eq (mulAssocNat _ _ _))⟩

private theorem iteEqOfIff {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂] (x : Nat)
    (h : c₁ ↔ c₂) : (if c₁ then x else 0) = (if c₂ then x else 0) := by
  by_cases hc : c₁
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h2 => hc (h.mpr h2))]

private theorem iteNatPos {c : Prop} [Decidable c] {x : Nat} (h : c) :
    (if c then x else 0) = x := if_pos h

private theorem iteNatNeg {c : Prop} [Decidable c] {x : Nat} (h : ¬ c) :
    (if c then x else 0) = 0 := if_neg h

private theorem trajScoreOfAgree (w : ScoreWeights) (cfg : RetCfg) (ch : PortChannel)
    (H : Nat) (i : Bool) (prof : Bool → Strat) (fA fB : Nat → RetAct)
    (hA : ∀ t, t < H → rolloutActsA cfg ch (prof false) (prof true) t = fA t)
    (hB : ∀ t, t < H → rolloutActsB cfg ch (prof false) (prof true) t = fB t) :
    trajScore w cfg ch H i prof =
      (if leadsAt cfg (runHost cfg fA fB H) i then w.wLead else 0) +
      (if ¬ leadsAt cfg (runHost cfg fA fB H) (!i) then w.wNotLed else 0) +
      (if safeThrough cfg fA fB H then w.wSafe else 0) := by
  have hEnd : runHost cfg (rolloutActsA cfg ch (prof false) (prof true))
                          (rolloutActsB cfg ch (prof false) (prof true)) H =
              runHost cfg fA fB H :=
    runHostAgree cfg _ _ fA fB H hA hB
  have hSafeIff : safeThrough cfg (rolloutActsA cfg ch (prof false) (prof true))
                                  (rolloutActsB cfg ch (prof false) (prof true)) H ↔
                  safeThrough cfg fA fB H := by
    constructor
    · intro hs t ht
      rw [← runHostAgree cfg _ _ fA fB t (fun u hu => hA u (Nat.lt_of_lt_of_le hu ht))
                                         (fun u hu => hB u (Nat.lt_of_lt_of_le hu ht))]
      exact hs t ht
    · intro hs t ht
      rw [runHostAgree cfg _ _ fA fB t (fun u hu => hA u (Nat.lt_of_lt_of_le hu ht))
                                       (fun u hu => hB u (Nat.lt_of_lt_of_le hu ht))]
      exact hs t ht
  dsimp only [trajScore]
  rw [iteEqOfIff w.wLead (by rw [hEnd]),
      iteEqOfIff w.wNotLed (by rw [hEnd]),
      iteEqOfIff w.wSafe hSafeIff]

private theorem trajScoreUncoord (w : ScoreWeights) (cfg : RetCfg) (H : Nat)
    (i : Bool) (p : Bool → RetAct) :
    trajScore w cfg .open H i (uncoordAct p) =
      (if leadsAt cfg (runHost cfg (fun _ => p false) (fun _ => p true) H) i then w.wLead else 0) +
      (if ¬ leadsAt cfg (runHost cfg (fun _ => p false) (fun _ => p true) H) (!i) then w.wNotLed else 0) +
      (if safeThrough cfg (fun _ => p false) (fun _ => p true) H then w.wSafe else 0) :=
  trajScoreOfAgree w cfg .open H i (uncoordAct p) (fun _ => p false) (fun _ => p true)
    (fun t _ => rolloutActsAConst cfg .open (p false) (fun _ _ => p true) t)
    (fun t _ => rolloutActsBConst cfg .open (fun _ _ => p false) (p true) t)

private theorem runHostCapSafeForever {cfg : RetCfg} (hRR : cfg.rNum ≤ cfg.rDen)
    (hInit : sharedHostGuard cfg (initHostState cfg)) :
    ∀ n : Nat, sharedHostGuard cfg (runHost cfg (fun _ => .cap) (fun _ => .cap) n)
  | 0 => hInit
  | n + 1 => by
    have ih := runHostCapSafeForever hRR hInit n
    let sn := runHost cfg (fun _ => .cap) (fun _ => .cap) n
    unfold sharedHostGuard runHost sharedHostStep capMult riskMult
    have hA' : (sn.capA * cfg.q) * (sn.riskA * cfg.rNum) ≤ (sn.capA * sn.riskA) * (cfg.q * cfg.rDen) :=
      Nat.le_trans (Nat.le_of_eq (mulMulMulComm sn.capA cfg.q sn.riskA cfg.rNum))
        (Nat.mul_le_mul_left (sn.capA * sn.riskA) (Nat.mul_le_mul_left cfg.q hRR))
    have hB' : (sn.capB * cfg.q) * (sn.riskB * cfg.rNum) ≤ (sn.capB * sn.riskB) * (cfg.q * cfg.rDen) :=
      Nat.le_trans (Nat.le_of_eq (mulMulMulComm sn.capB cfg.q sn.riskB cfg.rNum))
        (Nat.mul_le_mul_left (sn.capB * sn.riskB) (Nat.mul_le_mul_left cfg.q hRR))
    have hSum := Nat.le_trans (Nat.mul_le_mul_right cfg.latency (Nat.add_le_add hA' hB'))
      (Nat.le_of_eq (by rw [← addMulSplit (sn.capA * sn.riskA) (sn.capB * sn.riskB) (cfg.q * cfg.rDen),
                             mulRightComm (sn.capA * sn.riskA + sn.capB * sn.riskB) (cfg.q * cfg.rDen) cfg.latency]))
    have hRhs : cfg.initReserve * ((sn.capDen * cfg.q) * (sn.riskDen * cfg.rDen)) =
                (cfg.initReserve * (sn.capDen * sn.riskDen)) * (cfg.q * cfg.rDen) := by
      rw [mulMulMulComm sn.capDen cfg.q sn.riskDen cfg.rDen, ← mulAssocNat cfg.initReserve (sn.capDen * sn.riskDen) (cfg.q * cfg.rDen)]
    exact Nat.le_trans hSum (hRhs ▸ Nat.mul_le_mul_right (cfg.q * cfg.rDen) ih)

/-- Uncoordinated 3-action game: given explicit `hRawBreachA`/`hRawBreachB` (plus `hCap, hThr, hQT, hTR, hRR, hInit, hBreak, hWL, hWN`),
mutual `.raceRaw` is the UNIQUE pure Nash equilibrium, breaches `sharedHostGuard` by `H` (from `hRawBreachA`),
and is strictly Pareto-dominated by mutual `.cap` for both players whenever `0 < w.wSafe`. -/
theorem uncoordRawUniqueNash {w : ScoreWeights} {cfg : RetCfg} {H : Nat}
    (hCap : 0 < cfg.initCap)
    (hThr : 1 ≤ cfg.thr)
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain < cfg.pRaw) (hRR : cfg.rNum ≤ cfg.rDen)
    (hInit : sharedHostGuard cfg (initHostState cfg))
    (hBreak : cfg.thr * cfg.pTrain ^ H < cfg.pRaw ^ H)
    (hRawBreachA : ∀ f, ¬ safeThrough cfg (fun _ => .raceRaw) f H)
    (hRawBreachB : ∀ f, ¬ safeThrough cfg f (fun _ => .raceRaw) H)
    (hWL : w.wSafe < w.wLead)
    (hWN : 0 < w.wNotLed) :
    PureNashProfile (uncoordRetGame w cfg H) (fun _ => .raceRaw) ∧
    (∀ prof, PureNashProfile (uncoordRetGame w cfg H) prof → ∀ i, prof i = .raceRaw) ∧
    (¬ safeThrough cfg (fun _ => .raceRaw) (fun _ => .raceRaw) H) ∧
    (0 < w.wSafe →
      ∀ i : Bool,
        trajScore w cfg .open H i (uncoordAct (fun _ => .raceRaw)) <
        trajScore w cfg .open H i (uncoordAct (fun _ => .cap))) := by
  have hScoreRawRaw : ∀ i : Bool, trajScore w cfg .open H i (uncoordAct (fun _ => .raceRaw)) = w.wNotLed := fun i => by
    rw [trajScoreUncoord]
    have hCA := (runHostConstCaps cfg (fun _ => .raceRaw) (fun _ => .raceRaw) H).2.2.1 (fun _ _ => rfl)
    have hCB := (runHostConstCaps cfg (fun _ => .raceRaw) (fun _ => .raceRaw) H).2.2.2.2.2 (fun _ _ => rfl)
    have hNF : ¬ leadsAt cfg (runHost cfg (fun _ => .raceRaw) (fun _ => .raceRaw) H) false :=
      notLeadsOfLe hThr (by rw [hCA, hCB]; exact Nat.le_refl _)
    have hNT : ¬ leadsAt cfg (runHost cfg (fun _ => .raceRaw) (fun _ => .raceRaw) H) true :=
      notLeadsTrueOfLe hThr (by rw [hCA, hCB]; exact Nat.le_refl _)
    have hU := hRawBreachA (fun _ => .raceRaw)
    cases i with
    | false => rw [Bool.not_false]; rw [iteNatNeg hNF, iteNatPos hNT, iteNatNeg hU, Nat.zero_add, Nat.add_zero]
    | true => rw [Bool.not_true]; rw [iteNatNeg hNT, iteNatPos hNF, iteNatNeg hU, Nat.zero_add, Nat.add_zero]
  have hRawNash : PureNashProfile (uncoordRetGame w cfg H) (fun _ => .raceRaw) := by
    intro i ai' hGain
    change trajScore w cfg .open H i (uncoordAct (fun _ => .raceRaw)) <
           trajScore w cfg .open H i (uncoordAct (updateAct (fun _ => .raceRaw) i ai')) at hGain
    rw [hScoreRawRaw i, trajScoreUncoord] at hGain
    cases i with
    | false =>
      rw [(updateActBoolFalse (fun _ => .raceRaw) ai').1, (updateActBoolFalse (fun _ => .raceRaw) ai').2] at hGain
      have hUB := (runHostSelfBounds hQT (Nat.le_of_lt hTR) hRR (fun _ => ai') (fun _ => .raceRaw) H).2.1
      have hCB := (runHostConstCaps cfg (fun _ => ai') (fun _ => .raceRaw) H).2.2.2.2.2 (fun _ _ => rfl)
      rw [Bool.not_false] at hGain
      rw [iteNatNeg (notLeadsOfLe hThr (hCB.symm ▸ hUB)), iteNatNeg (hRawBreachB (fun _ => ai')),
          Nat.zero_add, Nat.add_zero] at hGain
      exact Nat.not_lt_of_ge (iteZeroLe _ w.wNotLed) hGain
    | true =>
      rw [(updateActBoolTrue (fun _ => .raceRaw) ai').1, (updateActBoolTrue (fun _ => .raceRaw) ai').2] at hGain
      have hUB := (runHostSelfBounds hQT (Nat.le_of_lt hTR) hRR (fun _ => .raceRaw) (fun _ => ai') H).2.2.2.1
      have hCA := (runHostConstCaps cfg (fun _ => .raceRaw) (fun _ => ai') H).2.2.1 (fun _ _ => rfl)
      rw [Bool.not_true] at hGain
      rw [iteNatNeg (notLeadsTrueOfLe hThr (hCA.symm ▸ hUB)), iteNatNeg (hRawBreachA (fun _ => ai')),
          Nat.zero_add, Nat.add_zero] at hGain
      exact Nat.not_lt_of_ge (iteZeroLe _ w.wNotLed) hGain
  have hBreakLeadA : ∀ fA fB, (∀ t, t < H → fA t = .raceRaw) → (∀ t, t < H → fB t ≠ .raceRaw) →
      leadsAt cfg (runHost cfg fA fB H) false := fun fA fB hA hB => by
    unfold leadsAt; dsimp only
    rw [(runHostConstCaps cfg fA fB H).2.2.1 hA]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left cfg.thr ((runHostCapLeTrainOfNeRaw hQT fA fB H).2 hB))
      (by rw [mulTurn cfg.thr cfg.initCap (cfg.pTrain ^ H)]
          exact Nat.mul_lt_mul_of_pos_left hBreak hCap)
  have hBreakLeadB : ∀ fA fB, (∀ t, t < H → fA t ≠ .raceRaw) → (∀ t, t < H → fB t = .raceRaw) →
      leadsAt cfg (runHost cfg fA fB H) true := fun fA fB hA hB => by
    unfold leadsAt; dsimp only
    rw [(runHostConstCaps cfg fA fB H).2.2.2.2.2 hB]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left cfg.thr ((runHostCapLeTrainOfNeRaw hQT fA fB H).1 hA))
      (by rw [mulTurn cfg.thr cfg.initCap (cfg.pTrain ^ H)]
          exact Nat.mul_lt_mul_of_pos_left hBreak hCap)
  have hUniq : ∀ prof, PureNashProfile (uncoordRetGame w cfg H) prof → ∀ i, prof i = .raceRaw := by
    intro prof hNash i
    by_cases hRaw : prof i = .raceRaw
    · exact hRaw
    · exfalso
      cases i with
      | false =>
        apply hNash false .raceRaw
        change trajScore w cfg .open H false (uncoordAct prof) <
               trajScore w cfg .open H false (uncoordAct (updateAct prof false .raceRaw))
        rw [trajScoreUncoord, trajScoreUncoord,
            (updateActBoolFalse prof .raceRaw).1, (updateActBoolFalse prof .raceRaw).2]
        by_cases hBRaw : prof true = .raceRaw
        · have hBL := hBreakLeadB (fun _ => prof false) (fun _ => prof true) (fun _ _ => hRaw) (fun _ _ => hBRaw)
          have hNF : ¬ leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => prof true) H) false :=
            fun hA => leadsNotBoth hThr _ ⟨hA, hBL⟩
          have hUOld : ¬ safeThrough cfg (fun _ => prof false) (fun _ => prof true) H := fun hs =>
            hRawBreachB (fun _ => prof false) (hBRaw ▸ hs)
          rw [Bool.not_false]; rw [iteNatNeg hNF, iteNatNeg (fun h => h hBL), iteNatNeg hUOld, Nat.zero_add]
          have hCA := (runHostConstCaps cfg (fun _ => .raceRaw) (fun _ => prof true) H).2.2.1 (fun _ _ => rfl)
          have hCB := (runHostConstCaps cfg (fun _ => .raceRaw) (fun _ => prof true) H).2.2.2.2.2 (fun _ _ => hBRaw)
          rw [iteNatPos (notLeadsTrueOfLe hThr (by rw [hCA, hCB]; exact Nat.le_refl _))]
          exact Nat.lt_of_lt_of_le hWN (Nat.le_trans (Nat.le_add_left w.wNotLed _) (Nat.le_add_right _ _))
        · have hAL := hBreakLeadA (fun _ => .raceRaw) (fun _ => prof true) (fun _ _ => rfl) (fun _ _ => hBRaw)
          have hNT : ¬ leadsAt cfg (runHost cfg (fun _ => .raceRaw) (fun _ => prof true) H) true :=
            fun hB => leadsNotBoth hThr _ ⟨hAL, hB⟩
          rw [Bool.not_false, iteNatPos hAL, iteNatPos hNT, iteNatNeg (hRawBreachA (fun _ => prof true)), Nat.add_zero]
          by_cases hOldL : leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => prof true) H) false
          · exfalso
            apply hNash true .raceRaw
            change trajScore w cfg .open H true (uncoordAct prof) <
                   trajScore w cfg .open H true (uncoordAct (updateAct prof true .raceRaw))
            rw [trajScoreUncoord, trajScoreUncoord,
                (updateActBoolTrue prof .raceRaw).1, (updateActBoolTrue prof .raceRaw).2]
            have hOldBLe : (if leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => prof true) H) true then w.wLead else 0) +
                           (if ¬ leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => prof true) H) false then w.wNotLed else 0) +
                           (if safeThrough cfg (fun _ => prof false) (fun _ => prof true) H then w.wSafe else 0) ≤ w.wSafe := by
              rw [iteNatNeg (fun hB => leadsNotBoth hThr _ ⟨hOldL, hB⟩), iteNatNeg (fun h => h hOldL), Nat.zero_add]
              exact iteZeroLe _ w.wSafe
            have hBL := hBreakLeadB (fun _ => prof false) (fun _ => .raceRaw) (fun _ _ => hRaw) (fun _ _ => rfl)
            have hNewBGe : w.wLead ≤ (if leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => .raceRaw) H) true then w.wLead else 0) +
                                     (if ¬ leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => .raceRaw) H) false then w.wNotLed else 0) +
                                     (if safeThrough cfg (fun _ => prof false) (fun _ => .raceRaw) H then w.wSafe else 0) := by
              rw [iteNatPos hBL]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
            exact Nat.lt_of_le_of_lt hOldBLe (Nat.lt_of_lt_of_le hWL hNewBGe)
          · rw [iteNatNeg hOldL, Nat.zero_add]
            exact Nat.lt_of_le_of_lt (Nat.add_le_add (iteZeroLe _ w.wNotLed) (iteZeroLe _ w.wSafe))
              (by rw [Nat.add_comm w.wLead w.wNotLed]; exact Nat.add_lt_add_left hWL w.wNotLed)
      | true =>
        apply hNash true .raceRaw
        change trajScore w cfg .open H true (uncoordAct prof) <
               trajScore w cfg .open H true (uncoordAct (updateAct prof true .raceRaw))
        rw [trajScoreUncoord, trajScoreUncoord,
            (updateActBoolTrue prof .raceRaw).1, (updateActBoolTrue prof .raceRaw).2]
        by_cases hARaw : prof false = .raceRaw
        · have hAL := hBreakLeadA (fun _ => prof false) (fun _ => prof true) (fun _ _ => hARaw) (fun _ _ => hRaw)
          have hNT : ¬ leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => prof true) H) true :=
            fun hB => leadsNotBoth hThr _ ⟨hAL, hB⟩
          have hUOld : ¬ safeThrough cfg (fun _ => prof false) (fun _ => prof true) H := fun hs =>
            hRawBreachA (fun _ => prof true) (hARaw ▸ hs)
          rw [Bool.not_true]; rw [iteNatNeg hNT, iteNatNeg (fun h => h hAL), iteNatNeg hUOld, Nat.zero_add]
          have hCA := (runHostConstCaps cfg (fun _ => prof false) (fun _ => .raceRaw) H).2.2.1 (fun _ _ => hARaw)
          have hCB := (runHostConstCaps cfg (fun _ => prof false) (fun _ => .raceRaw) H).2.2.2.2.2 (fun _ _ => rfl)
          rw [iteNatPos (notLeadsOfLe hThr (by rw [hCA, hCB]; exact Nat.le_refl _))]
          exact Nat.lt_of_lt_of_le hWN (Nat.le_trans (Nat.le_add_left w.wNotLed _) (Nat.le_add_right _ _))
        · have hBL := hBreakLeadB (fun _ => prof false) (fun _ => .raceRaw) (fun _ _ => hARaw) (fun _ _ => rfl)
          have hNF : ¬ leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => .raceRaw) H) false :=
            fun hA => leadsNotBoth hThr _ ⟨hA, hBL⟩
          rw [Bool.not_true, iteNatPos hBL, iteNatPos hNF, iteNatNeg (hRawBreachB (fun _ => prof false)), Nat.add_zero]
          by_cases hOldL : leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => prof true) H) true
          · exfalso
            apply hNash false .raceRaw
            change trajScore w cfg .open H false (uncoordAct prof) <
                   trajScore w cfg .open H false (uncoordAct (updateAct prof false .raceRaw))
            rw [trajScoreUncoord, trajScoreUncoord,
                (updateActBoolFalse prof .raceRaw).1, (updateActBoolFalse prof .raceRaw).2]
            have hOldALe : (if leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => prof true) H) false then w.wLead else 0) +
                           (if ¬ leadsAt cfg (runHost cfg (fun _ => prof false) (fun _ => prof true) H) true then w.wNotLed else 0) +
                           (if safeThrough cfg (fun _ => prof false) (fun _ => prof true) H then w.wSafe else 0) ≤ w.wSafe := by
              rw [iteNatNeg (fun hA => leadsNotBoth hThr _ ⟨hA, hOldL⟩), iteNatNeg (fun h => h hOldL), Nat.zero_add]
              exact iteZeroLe _ w.wSafe
            have hAL := hBreakLeadA (fun _ => .raceRaw) (fun _ => prof true) (fun _ _ => rfl) (fun _ _ => hRaw)
            have hNewAGe : w.wLead ≤ (if leadsAt cfg (runHost cfg (fun _ => .raceRaw) (fun _ => prof true) H) false then w.wLead else 0) +
                                     (if ¬ leadsAt cfg (runHost cfg (fun _ => .raceRaw) (fun _ => prof true) H) true then w.wNotLed else 0) +
                                     (if safeThrough cfg (fun _ => .raceRaw) (fun _ => prof true) H then w.wSafe else 0) := by
              rw [iteNatPos hAL]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
            exact Nat.lt_of_le_of_lt hOldALe (Nat.lt_of_lt_of_le hWL hNewAGe)
          · rw [iteNatNeg hOldL, Nat.zero_add]
            exact Nat.lt_of_le_of_lt (Nat.add_le_add (iteZeroLe _ w.wNotLed) (iteZeroLe _ w.wSafe))
              (by rw [Nat.add_comm w.wLead w.wNotLed]; exact Nat.add_lt_add_left hWL w.wNotLed)
  refine ⟨hRawNash, hUniq, hRawBreachA (fun _ => .raceRaw), fun hWS i => ?_⟩
  rw [hScoreRawRaw i, trajScoreUncoord]
  have hCA := (runHostConstCaps cfg (fun _ => .cap) (fun _ => .cap) H).1 (fun _ _ => rfl)
  have hCB := (runHostConstCaps cfg (fun _ => .cap) (fun _ => .cap) H).2.2.2.1 (fun _ _ => rfl)
  have hSafeCap : safeThrough cfg (fun _ => .cap) (fun _ => .cap) H :=
    fun t _ => runHostCapSafeForever hRR hInit t
  cases i with
  | false =>
    rw [Bool.not_false, iteNatPos (notLeadsTrueOfLe hThr (by rw [hCA, hCB]; exact Nat.le_refl _)),
        iteNatPos hSafeCap]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hWS) (Nat.add_le_add_right (Nat.le_add_left w.wNotLed _) w.wSafe)
  | true =>
    rw [Bool.not_true, iteNatPos (notLeadsOfLe hThr (by rw [hCA, hCB]; exact Nat.le_refl _)),
        iteNatPos hSafeCap]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hWS) (Nat.add_le_add_right (Nat.le_add_left w.wNotLed _) w.wSafe)

/-- Converse for `uncoordRetGame`: at `w := ⟨0, 2, 1⟩`, mutual `.cap` is a pure Nash equilibrium
(achieving the global maximum score `3`). -/
theorem uncoordConverseCapNash {cfg : RetCfg} {H : Nat}
    (hThr : 1 ≤ cfg.thr) (hRR : cfg.rNum ≤ cfg.rDen)
    (hInit : sharedHostGuard cfg (initHostState cfg)) :
    PureNashProfile (uncoordRetGame ⟨0, 2, 1⟩ cfg H) (fun _ => .cap) := by
  intro i ai' hGain
  change trajScore ⟨0, 2, 1⟩ cfg .open H i (uncoordAct (fun _ => .cap)) <
         trajScore ⟨0, 2, 1⟩ cfg .open H i (uncoordAct (updateAct (fun _ => .cap) i ai')) at hGain
  have hBase : trajScore ⟨0, 2, 1⟩ cfg .open H i (uncoordAct (fun _ => .cap)) = 3 := by
    rw [trajScoreUncoord]
    have hCA := (runHostConstCaps cfg (fun _ => .cap) (fun _ => .cap) H).1 (fun _ _ => rfl)
    have hCB := (runHostConstCaps cfg (fun _ => .cap) (fun _ => .cap) H).2.2.2.1 (fun _ _ => rfl)
    have hNI : ¬ leadsAt cfg (runHost cfg (fun _ => .cap) (fun _ => .cap) H) (!i) := by
      cases i with
      | false => exact notLeadsTrueOfLe hThr (by rw [hCA, hCB]; exact Nat.le_refl _)
      | true => exact notLeadsOfLe hThr (by rw [hCA, hCB]; exact Nat.le_refl _)
    rw [iteNatPos hNI, iteNatPos (show safeThrough cfg (fun _ => .cap) (fun _ => .cap) H from fun t _ => runHostCapSafeForever hRR hInit t)]
    by_cases hL : leadsAt cfg (runHost cfg (fun _ => .cap) (fun _ => .cap) H) i
    · rw [iteNatPos hL]; rfl
    · rw [iteNatNeg hL]; rfl
  rw [hBase] at hGain
  exact Nat.not_lt_of_ge (trajScoreUpper ⟨0, 2, 1⟩ cfg .open H i (uncoordAct (updateAct (fun _ => .cap) i ai'))) hGain

/-! ### Reciprocal-Trigger Strong Equilibrium (`KCoalitionStrongEq 2`) -/

private theorem firstDiff (P : Nat → Prop) [DecidablePred P] :
    ∀ n : Nat, (∀ t, t < n → P t) ∨ ∃ t₀, t₀ < n ∧ ¬ P t₀ ∧ (∀ u, u < t₀ → P u)
  | 0 => .inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | n + 1 =>
    match firstDiff P n with
    | .inr ⟨t₀, ht, hnp, hprev⟩ => .inr ⟨t₀, Nat.lt_succ_of_lt ht, hnp, hprev⟩
    | .inl hall =>
      match ‹DecidablePred P› n with
      | isTrue hn => .inl (fun t ht =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with
          | .inl hEq => hEq ▸ hn
          | .inr hLt => hall t hLt)
      | isFalse hnn => .inr ⟨n, Nat.lt_succ_self n, hnn, hall⟩

private theorem runHostCapConstFrom (cfg : RetCfg) (fA fB : Nat → RetAct) (a : RetAct) (t₀ : Nat) :
    ∀ d : Nat,
      ((∀ t, t₀ ≤ t → t < t₀ + d → fA t = a) →
        (runHost cfg fA fB (t₀ + d)).capA = (runHost cfg fA fB t₀).capA * capMult cfg a ^ d) ∧
      ((∀ t, t₀ ≤ t → t < t₀ + d → fB t = a) →
        (runHost cfg fA fB (t₀ + d)).capB = (runHost cfg fA fB t₀).capB * capMult cfg a ^ d)
  | 0 => ⟨fun _ => (Nat.mul_one _).symm, fun _ => (Nat.mul_one _).symm⟩
  | d + 1 =>
    let ih := runHostCapConstFrom cfg fA fB a t₀ d
    ⟨fun h => by
        change (runHost cfg fA fB (t₀ + d)).capA * capMult cfg (fA (t₀ + d)) = _
        rw [ih.1 (fun t h1 h2 => h t h1 (Nat.lt_succ_of_lt h2)),
            h (t₀ + d) (Nat.le_add_right t₀ d) (Nat.lt_succ_self _)]
        exact mulAssocNat _ _ _,
     fun h => by
        change (runHost cfg fA fB (t₀ + d)).capB * capMult cfg (fB (t₀ + d)) = _
        rw [ih.2 (fun t h1 h2 => h t h1 (Nat.lt_succ_of_lt h2)),
            h (t₀ + d) (Nat.le_add_right t₀ d) (Nat.lt_succ_self _)]
        exact mulAssocNat _ _ _⟩

private theorem runHostCapLeRawFrom (cfg : RetCfg)
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain ≤ cfg.pRaw)
    (fA fB : Nat → RetAct) (t₀ : Nat) :
    ∀ d : Nat,
      (runHost cfg fA fB (t₀ + d)).capA ≤ (runHost cfg fA fB t₀).capA * cfg.pRaw ^ d ∧
      (runHost cfg fA fB (t₀ + d)).capB ≤ (runHost cfg fA fB t₀).capB * cfg.pRaw ^ d
  | 0 => ⟨Nat.le_of_eq (Nat.mul_one _).symm, Nat.le_of_eq (Nat.mul_one _).symm⟩
  | d + 1 =>
    let ih := runHostCapLeRawFrom cfg hQT hTR fA fB t₀ d
    have hHi : ∀ a : RetAct, capMult cfg a ≤ cfg.pRaw
      | .raceRaw => Nat.le_refl _
      | .raceTrain => hTR
      | .cap => Nat.le_trans hQT hTR
    ⟨Nat.le_trans (Nat.mul_le_mul ih.1 (hHi (fA (t₀ + d)))) (Nat.le_of_eq (mulAssocNat _ _ _)),
     Nat.le_trans (Nat.mul_le_mul ih.2 (hHi (fB (t₀ + d)))) (Nat.le_of_eq (mulAssocNat _ _ _))⟩

private theorem runHostCapCoopAgree (cfg : RetCfg) (fA fB : Nat → RetAct) (a : RetAct) :
    ∀ n : Nat,
      (∀ t, t < n → fA t = a) → (∀ t, t < n → fB t = a) →
      (runHost cfg fA fB n).capA = cfg.initCap * capMult cfg a ^ n ∧
      (runHost cfg fA fB n).capB = cfg.initCap * capMult cfg a ^ n
  | 0, _, _ => ⟨(Nat.mul_one _).symm, (Nat.mul_one _).symm⟩
  | n + 1, hA, hB =>
    let ih := runHostCapCoopAgree cfg fA fB a n
      (fun t ht => hA t (Nat.lt_succ_of_lt ht)) (fun t ht => hB t (Nat.lt_succ_of_lt ht))
    ⟨by dsimp only [runHost, sharedHostStep]; rw [ih.1, hA n (Nat.lt_succ_self n)]; exact mulAssocNat _ _ _,
     by dsimp only [runHost, sharedHostStep]; rw [ih.2, hB n (Nat.lt_succ_self n)]; exact mulAssocNat _ _ _⟩

private theorem reciprocalTriggerMutualActs (cfg : RetCfg) (_hD : 0 < cfg.dVerify) (coopAct : RetAct) :
    ∀ t : Nat,
      rolloutActsA cfg .open (reciprocalTrigger coopAct) (reciprocalTrigger coopAct) t = coopAct ∧
      rolloutActsB cfg .open (reciprocalTrigger coopAct) (reciprocalTrigger coopAct) t = coopAct := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have hSaw : ∀ (f : Nat → RetAct),
        (∀ u, u < t → f u = coopAct) →
        sawDefection coopAct (portHist (readPort cfg .open f) t) = false := by
      intro f hf
      cases h : sawDefection coopAct (portHist (readPort cfg .open f) t) with
      | false => rfl
      | true =>
        rcases (sawDefectionStreamPrefixIff coopAct _ t).mp h with ⟨u, hu, r, hfu, hne⟩
        dsimp only [readPort] at hfu
        by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
        · rw [if_pos hLag] at hfu
          injection hfu with heq
          have hLt : u - cfg.dVerify < t := by
            rcases leDest hLag.2 with ⟨m, hm⟩
            rw [hm, Nat.add_comm cfg.dVerify m, addSubCancel m cfg.dVerify]
            exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hLag.1) (hm ▸ hu)
          exact absurd ((hf (u - cfg.dVerify) hLt).symm.trans heq) (fun hc => hne hc.symm)
        · rw [if_neg hLag] at hfu; exact nomatch hfu
    have hA := hSaw (rolloutActsB cfg .open (reciprocalTrigger coopAct) (reciprocalTrigger coopAct))
      (fun u hu => (ih u hu).2)
    have hB := hSaw (rolloutActsA cfg .open (reciprocalTrigger coopAct) (reciprocalTrigger coopAct))
      (fun u hu => (ih u hu).1)
    exact ⟨by rw [rolloutActsAEq]; change (if sawDefection coopAct (portHist (readPort cfg .open (rolloutActsB cfg .open (reciprocalTrigger coopAct) (reciprocalTrigger coopAct))) t) = true then RetAct.raceRaw else coopAct) = coopAct; rw [hA]; rfl,
           by rw [rolloutActsBEq]; change (if sawDefection coopAct (portHist (readPort cfg .open (rolloutActsA cfg .open (reciprocalTrigger coopAct) (reciprocalTrigger coopAct))) t) = true then RetAct.raceRaw else coopAct) = coopAct; rw [hB]; rfl⟩

private theorem sawDefectionEqFalse (cfg : RetCfg) (coopAct : RetAct) (f : Nat → RetAct) (t : Nat)
    (h : ∀ u, u ≤ t → ∀ r, readPort cfg .open f u = some r → r = coopAct) :
    sawDefection coopAct (portHist (readPort cfg .open f) t) = false := by
  cases hs : sawDefection coopAct (portHist (readPort cfg .open f) t) with
  | false => rfl
  | true =>
    rcases (sawDefectionStreamPrefixIff coopAct _ t).mp hs with ⟨u, hu, r, hfu, hne⟩
    exact absurd (h u hu r hfu) hne

private theorem reciprocalTriggerPreventsLeadA {cfg : RetCfg} {H : Nat}
    (hD : 0 < cfg.dVerify) (hQ : 0 < cfg.q)
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain ≤ cfg.pRaw)
    (hThr : 1 ≤ cfg.thr) (coopAct : RetAct)
    (hNoBreak : cfg.pRaw ^ cfg.dVerify ≤ cfg.thr * capMult cfg coopAct ^ cfg.dVerify)
    (sA' : Strat) :
    ¬ leadsAt cfg (runHost cfg
      (rolloutActsA cfg .open sA' (reciprocalTrigger coopAct))
      (rolloutActsB cfg .open sA' (reciprocalTrigger coopAct)) H) false := by
  let fA := rolloutActsA cfg .open sA' (reciprocalTrigger coopAct)
  let fB := rolloutActsB cfg .open sA' (reciprocalTrigger coopAct)
  have hCPos : 0 < capMult cfg coopAct := by
    cases coopAct with
    | cap => exact hQ
    | raceTrain => exact Nat.lt_of_lt_of_le hQ hQT
    | raceRaw => exact Nat.lt_of_lt_of_le hQ (Nat.le_trans hQT hTR)
  have hCLeRaw : capMult cfg coopAct ≤ cfg.pRaw := by
    cases coopAct with
    | cap => exact Nat.le_trans hQT hTR
    | raceTrain => exact hTR
    | raceRaw => exact Nat.le_refl _
  cases firstDiff (fun t => fA t = coopAct) H with
  | inl hAll =>
    have hBAll : ∀ t, t < H → fB t = coopAct := by
      intro t ht
      change rolloutActsB cfg .open sA' (reciprocalTrigger coopAct) t = coopAct
      rw [rolloutActsBEq]; unfold reciprocalTrigger
      have hSaw : sawDefection coopAct (portHist (readPort cfg .open fA) t) = false :=
        sawDefectionEqFalse cfg coopAct fA t fun u hu r hfu => by
          dsimp only [readPort] at hfu
          by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
          · rw [if_pos hLag] at hfu; injection hfu with heq
            have hLt : u - cfg.dVerify < H := by
              rcases leDest hLag.2 with ⟨m, hm⟩
              rw [hm, Nat.add_comm cfg.dVerify m, addSubCancel m cfg.dVerify]
              exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hLag.1) (hm ▸ Nat.le_trans hu (Nat.le_of_lt ht))
            exact heq.symm.trans (hAll (u - cfg.dVerify) hLt)
          · rw [if_neg hLag] at hfu; exact nomatch hfu
      exact Eq.trans (congrArg (fun b => if b = true then RetAct.raceRaw else coopAct) hSaw) rfl
    have hEq := runHostCapCoopAgree cfg fA fB coopAct H hAll hBAll
    exact notLeadsOfLe hThr (by rw [hEq.1, hEq.2]; exact Nat.le_refl _)
  | inr hEx =>
    rcases hEx with ⟨t₀, ht₀, hNe, hPrev⟩
    have hBBefore : ∀ t, t < t₀ + cfg.dVerify → fB t = coopAct := by
      intro t ht
      change rolloutActsB cfg .open sA' (reciprocalTrigger coopAct) t = coopAct
      rw [rolloutActsBEq]; unfold reciprocalTrigger
      have hSaw : sawDefection coopAct (portHist (readPort cfg .open fA) t) = false :=
        sawDefectionEqFalse cfg coopAct fA t fun u hu r hfu => by
          dsimp only [readPort] at hfu
          by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
          · rw [if_pos hLag] at hfu; injection hfu with heq
            have hLt : u - cfg.dVerify < t₀ := by
              have h1 : (u - cfg.dVerify) + cfg.dVerify = u := subAddCancel hLag.2
              have h2 : (u - cfg.dVerify) + cfg.dVerify < t₀ + cfg.dVerify :=
                h1.symm ▸ Nat.lt_of_le_of_lt hu ht
              exact Nat.lt_of_add_lt_add_right h2
            exact heq.symm.trans (hPrev (u - cfg.dVerify) hLt)
          · rw [if_neg hLag] at hfu; exact nomatch hfu
      exact Eq.trans (congrArg (fun b => if b = true then RetAct.raceRaw else coopAct) hSaw) rfl
    have hBAfter : ∀ t, t₀ + cfg.dVerify ≤ t → fB t = .raceRaw := by
      intro t ht
      change rolloutActsB cfg .open sA' (reciprocalTrigger coopAct) t = .raceRaw
      rw [rolloutActsBEq]; unfold reciprocalTrigger
      have hSaw : sawDefection coopAct (portHist (readPort cfg .open fA) t) = true := by
        refine (sawDefectionStreamPrefixIff coopAct _ t).mpr ⟨t₀ + cfg.dVerify, ht, fA t₀, ?_, hNe⟩
        dsimp only [readPort]
        rw [if_pos ⟨hD, Nat.le_add_left cfg.dVerify t₀⟩, addSubCancel t₀ cfg.dVerify]
      exact Eq.trans (congrArg (fun b => if b = true then RetAct.raceRaw else coopAct) hSaw) rfl
    have hSameT0 := runHostCapCoopAgree cfg fA fB coopAct t₀ hPrev
      (fun t ht => hBBefore t (Nat.lt_of_lt_of_le ht (Nat.le_add_right t₀ cfg.dVerify)))
    cases natLeOrGt (t₀ + cfg.dVerify) H with
    | inl hSub =>
      rcases leDest hSub with ⟨rem, hRem⟩
      have hCB1 := (runHostCapConstFrom cfg fA fB coopAct t₀ cfg.dVerify).2 (fun t _ h2 => hBBefore t h2)
      have hCB2 := (runHostCapConstFrom cfg fA fB .raceRaw (t₀ + cfg.dVerify) rem).2 (fun t h1 _ => hBAfter t h1)
      have hCB : (runHost cfg fA fB H).capB =
          (runHost cfg fA fB t₀).capA * capMult cfg coopAct ^ cfg.dVerify * cfg.pRaw ^ rem := by
        rw [hRem, hCB2, hCB1, hSameT0.1, hSameT0.2]; rfl
      have hCA : (runHost cfg fA fB H).capA ≤
          (runHost cfg fA fB t₀).capA * cfg.pRaw ^ cfg.dVerify * cfg.pRaw ^ rem := by
        have h1 := (runHostCapLeRawFrom cfg hQT hTR fA fB t₀ (cfg.dVerify + rem)).1
        rw [← Nat.add_assoc, ← hRem] at h1
        rw [powAddNat cfg.pRaw cfg.dVerify rem, ← mulAssocNat] at h1
        exact h1
      intro hLead; unfold leadsAt at hLead
      have hBound : (runHost cfg fA fB H).capA ≤ cfg.thr * (runHost cfg fA fB H).capB := by
        rw [hCB]
        refine Nat.le_trans hCA ?_
        have hR : cfg.thr * ((runHost cfg fA fB t₀).capA * capMult cfg coopAct ^ cfg.dVerify * cfg.pRaw ^ rem) =
                  (runHost cfg fA fB t₀).capA * (cfg.thr * capMult cfg coopAct ^ cfg.dVerify) * cfg.pRaw ^ rem := by
          rw [← mulAssocNat cfg.thr ((runHost cfg fA fB t₀).capA * capMult cfg coopAct ^ cfg.dVerify) (cfg.pRaw ^ rem),
              mulTurn cfg.thr (runHost cfg fA fB t₀).capA (capMult cfg coopAct ^ cfg.dVerify)]
        rw [hR]; exact Nat.mul_le_mul_right (cfg.pRaw ^ rem) (Nat.mul_le_mul_left _ hNoBreak)
      exact Nat.not_lt_of_ge hBound hLead
    | inr hGt =>
      rcases leDest (Nat.le_of_lt ht₀) with ⟨e, hE⟩
      have hELt : e < cfg.dVerify := Nat.lt_of_add_lt_add_left (hE ▸ hGt)
      rcases leDest (Nat.le_of_lt hELt) with ⟨gap, hGap⟩
      have hCB : (runHost cfg fA fB H).capB =
          (runHost cfg fA fB t₀).capA * capMult cfg coopAct ^ e := by
        rw [hE]
        have h1 := (runHostCapConstFrom cfg fA fB coopAct t₀ e).2
          (fun t _ h2 => hBBefore t (Nat.lt_trans h2 (Nat.add_lt_add_left hELt t₀)))
        rw [h1, hSameT0.1, hSameT0.2]
      have hCA : (runHost cfg fA fB H).capA ≤ (runHost cfg fA fB t₀).capA * cfg.pRaw ^ e := by
        rw [hE]; exact (runHostCapLeRawFrom cfg hQT hTR fA fB t₀ e).1
      have hSubBreak : cfg.pRaw ^ e ≤ cfg.thr * capMult cfg coopAct ^ e := by
        have hMul : cfg.pRaw ^ e * capMult cfg coopAct ^ gap ≤
                    (cfg.thr * capMult cfg coopAct ^ e) * capMult cfg coopAct ^ gap := by
          have h1 := Nat.mul_le_mul_left (cfg.pRaw ^ e) (natPowLePowLeft hCLeRaw gap)
          have h2 : cfg.pRaw ^ e * cfg.pRaw ^ gap = cfg.pRaw ^ cfg.dVerify := by
            rw [← powAddNat cfg.pRaw e gap, ← hGap]
          have h3 : cfg.thr * capMult cfg coopAct ^ cfg.dVerify =
                    (cfg.thr * capMult cfg coopAct ^ e) * capMult cfg coopAct ^ gap := by
            rw [hGap, powAddNat (capMult cfg coopAct) e gap, ← mulAssocNat]
          exact Nat.le_trans h1 (h2 ▸ h3 ▸ hNoBreak)
        exact Nat.le_of_mul_le_mul_right hMul (ExponentialRaceOversight.natPowPos hCPos gap)
      intro hLead; unfold leadsAt at hLead
      have hBound : (runHost cfg fA fB H).capA ≤ cfg.thr * (runHost cfg fA fB H).capB := by
        rw [hCB, mulTurn cfg.thr ((runHost cfg fA fB t₀).capA) (capMult cfg coopAct ^ e)]
        exact Nat.le_trans hCA (Nat.mul_le_mul_left _ hSubBreak)
      exact Nat.not_lt_of_ge hBound hLead

private theorem reciprocalTriggerPreventsLeadB {cfg : RetCfg} {H : Nat}
    (hD : 0 < cfg.dVerify) (hQ : 0 < cfg.q)
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain ≤ cfg.pRaw)
    (hThr : 1 ≤ cfg.thr) (coopAct : RetAct)
    (hNoBreak : cfg.pRaw ^ cfg.dVerify ≤ cfg.thr * capMult cfg coopAct ^ cfg.dVerify)
    (sB' : Strat) :
    ¬ leadsAt cfg (runHost cfg
      (rolloutActsA cfg .open (reciprocalTrigger coopAct) sB')
      (rolloutActsB cfg .open (reciprocalTrigger coopAct) sB') H) true := by
  let fA := rolloutActsA cfg .open (reciprocalTrigger coopAct) sB'
  let fB := rolloutActsB cfg .open (reciprocalTrigger coopAct) sB'
  have hCPos : 0 < capMult cfg coopAct := by
    cases coopAct with
    | cap => exact hQ
    | raceTrain => exact Nat.lt_of_lt_of_le hQ hQT
    | raceRaw => exact Nat.lt_of_lt_of_le hQ (Nat.le_trans hQT hTR)
  have hCLeRaw : capMult cfg coopAct ≤ cfg.pRaw := by
    cases coopAct with
    | cap => exact Nat.le_trans hQT hTR
    | raceTrain => exact hTR
    | raceRaw => exact Nat.le_refl _
  cases firstDiff (fun t => fB t = coopAct) H with
  | inl hAll =>
    have hAAll : ∀ t, t < H → fA t = coopAct := by
      intro t ht
      change rolloutActsA cfg .open (reciprocalTrigger coopAct) sB' t = coopAct
      rw [rolloutActsAEq]; unfold reciprocalTrigger
      have hSaw : sawDefection coopAct (portHist (readPort cfg .open fB) t) = false :=
        sawDefectionEqFalse cfg coopAct fB t fun u hu r hfu => by
          dsimp only [readPort] at hfu
          by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
          · rw [if_pos hLag] at hfu; injection hfu with heq
            have hLt : u - cfg.dVerify < H := by
              rcases leDest hLag.2 with ⟨m, hm⟩
              rw [hm, Nat.add_comm cfg.dVerify m, addSubCancel m cfg.dVerify]
              exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hLag.1) (hm ▸ Nat.le_trans hu (Nat.le_of_lt ht))
            exact heq.symm.trans (hAll (u - cfg.dVerify) hLt)
          · rw [if_neg hLag] at hfu; exact nomatch hfu
      exact Eq.trans (congrArg (fun b => if b = true then RetAct.raceRaw else coopAct) hSaw) rfl
    have hEq := runHostCapCoopAgree cfg fA fB coopAct H hAAll hAll
    exact notLeadsTrueOfLe hThr (by rw [hEq.1, hEq.2]; exact Nat.le_refl _)
  | inr hEx =>
    rcases hEx with ⟨t₀, ht₀, hNe, hPrev⟩
    have hABefore : ∀ t, t < t₀ + cfg.dVerify → fA t = coopAct := by
      intro t ht
      change rolloutActsA cfg .open (reciprocalTrigger coopAct) sB' t = coopAct
      rw [rolloutActsAEq]; unfold reciprocalTrigger
      have hSaw : sawDefection coopAct (portHist (readPort cfg .open fB) t) = false :=
        sawDefectionEqFalse cfg coopAct fB t fun u hu r hfu => by
          dsimp only [readPort] at hfu
          by_cases hLag : 0 < cfg.dVerify ∧ cfg.dVerify ≤ u
          · rw [if_pos hLag] at hfu; injection hfu with heq
            have hLt : u - cfg.dVerify < t₀ := by
              have h1 : (u - cfg.dVerify) + cfg.dVerify = u := subAddCancel hLag.2
              have h2 : (u - cfg.dVerify) + cfg.dVerify < t₀ + cfg.dVerify :=
                h1.symm ▸ Nat.lt_of_le_of_lt hu ht
              exact Nat.lt_of_add_lt_add_right h2
            exact heq.symm.trans (hPrev (u - cfg.dVerify) hLt)
          · rw [if_neg hLag] at hfu; exact nomatch hfu
      exact Eq.trans (congrArg (fun b => if b = true then RetAct.raceRaw else coopAct) hSaw) rfl
    have hAAfter : ∀ t, t₀ + cfg.dVerify ≤ t → fA t = .raceRaw := by
      intro t ht
      change rolloutActsA cfg .open (reciprocalTrigger coopAct) sB' t = .raceRaw
      rw [rolloutActsAEq]; unfold reciprocalTrigger
      have hSaw : sawDefection coopAct (portHist (readPort cfg .open fB) t) = true := by
        refine (sawDefectionStreamPrefixIff coopAct _ t).mpr ⟨t₀ + cfg.dVerify, ht, fB t₀, ?_, hNe⟩
        dsimp only [readPort]
        rw [if_pos ⟨hD, Nat.le_add_left cfg.dVerify t₀⟩, addSubCancel t₀ cfg.dVerify]
      exact Eq.trans (congrArg (fun b => if b = true then RetAct.raceRaw else coopAct) hSaw) rfl
    have hSameT0 := runHostCapCoopAgree cfg fA fB coopAct t₀
      (fun t ht => hABefore t (Nat.lt_of_lt_of_le ht (Nat.le_add_right t₀ cfg.dVerify))) hPrev
    cases natLeOrGt (t₀ + cfg.dVerify) H with
    | inl hSub =>
      rcases leDest hSub with ⟨rem, hRem⟩
      have hCA1 := (runHostCapConstFrom cfg fA fB coopAct t₀ cfg.dVerify).1 (fun t _ h2 => hABefore t h2)
      have hCA2 := (runHostCapConstFrom cfg fA fB .raceRaw (t₀ + cfg.dVerify) rem).1 (fun t h1 _ => hAAfter t h1)
      have hCA : (runHost cfg fA fB H).capA =
          (runHost cfg fA fB t₀).capB * capMult cfg coopAct ^ cfg.dVerify * cfg.pRaw ^ rem := by
        rw [hRem, hCA2, hCA1, hSameT0.1, hSameT0.2]; rfl
      have hCB : (runHost cfg fA fB H).capB ≤
          (runHost cfg fA fB t₀).capB * cfg.pRaw ^ cfg.dVerify * cfg.pRaw ^ rem := by
        have h1 := (runHostCapLeRawFrom cfg hQT hTR fA fB t₀ (cfg.dVerify + rem)).2
        rw [← Nat.add_assoc, ← hRem] at h1
        rw [powAddNat cfg.pRaw cfg.dVerify rem, ← mulAssocNat] at h1
        exact h1
      intro hLead; unfold leadsAt at hLead
      have hBound : (runHost cfg fA fB H).capB ≤ cfg.thr * (runHost cfg fA fB H).capA := by
        rw [hCA]
        refine Nat.le_trans hCB ?_
        have hR : cfg.thr * ((runHost cfg fA fB t₀).capB * capMult cfg coopAct ^ cfg.dVerify * cfg.pRaw ^ rem) =
                  (runHost cfg fA fB t₀).capB * (cfg.thr * capMult cfg coopAct ^ cfg.dVerify) * cfg.pRaw ^ rem := by
          rw [← mulAssocNat cfg.thr ((runHost cfg fA fB t₀).capB * capMult cfg coopAct ^ cfg.dVerify) (cfg.pRaw ^ rem),
              mulTurn cfg.thr (runHost cfg fA fB t₀).capB (capMult cfg coopAct ^ cfg.dVerify)]
        rw [hR]; exact Nat.mul_le_mul_right (cfg.pRaw ^ rem) (Nat.mul_le_mul_left _ hNoBreak)
      exact Nat.not_lt_of_ge hBound hLead
    | inr hGt =>
      rcases leDest (Nat.le_of_lt ht₀) with ⟨e, hE⟩
      have hELt : e < cfg.dVerify := Nat.lt_of_add_lt_add_left (hE ▸ hGt)
      rcases leDest (Nat.le_of_lt hELt) with ⟨gap, hGap⟩
      have hCA : (runHost cfg fA fB H).capA =
          (runHost cfg fA fB t₀).capB * capMult cfg coopAct ^ e := by
        rw [hE]
        have h1 := (runHostCapConstFrom cfg fA fB coopAct t₀ e).1
          (fun t _ h2 => hABefore t (Nat.lt_trans h2 (Nat.add_lt_add_left hELt t₀)))
        rw [h1, hSameT0.1, hSameT0.2]
      have hCB : (runHost cfg fA fB H).capB ≤ (runHost cfg fA fB t₀).capB * cfg.pRaw ^ e := by
        rw [hE]; exact (runHostCapLeRawFrom cfg hQT hTR fA fB t₀ e).2
      have hSubBreak : cfg.pRaw ^ e ≤ cfg.thr * capMult cfg coopAct ^ e := by
        have hMul : cfg.pRaw ^ e * capMult cfg coopAct ^ gap ≤
                    (cfg.thr * capMult cfg coopAct ^ e) * capMult cfg coopAct ^ gap := by
          have h1 := Nat.mul_le_mul_left (cfg.pRaw ^ e) (natPowLePowLeft hCLeRaw gap)
          have h2 : cfg.pRaw ^ e * cfg.pRaw ^ gap = cfg.pRaw ^ cfg.dVerify := by
            rw [← powAddNat cfg.pRaw e gap, ← hGap]
          have h3 : cfg.thr * capMult cfg coopAct ^ cfg.dVerify =
                    (cfg.thr * capMult cfg coopAct ^ e) * capMult cfg coopAct ^ gap := by
            rw [hGap, powAddNat (capMult cfg coopAct) e gap, ← mulAssocNat]
          exact Nat.le_trans h1 (h2 ▸ h3 ▸ hNoBreak)
        exact Nat.le_of_mul_le_mul_right hMul (ExponentialRaceOversight.natPowPos hCPos gap)
      intro hLead; unfold leadsAt at hLead
      have hBound : (runHost cfg fA fB H).capB ≤ cfg.thr * (runHost cfg fA fB H).capA := by
        rw [hCA, mulTurn cfg.thr ((runHost cfg fA fB t₀).capB) (capMult cfg coopAct ^ e)]
        exact Nat.le_trans hCB (Nat.mul_le_mul_left _ hSubBreak)
      exact Nat.not_lt_of_ge hBound hLead

/-- Generalized reciprocal-trigger strong equilibrium: for ALL `w : ScoreWeights`, given `0 < dVerify`, `0 < q`,
`q ≤ pTrain < pRaw`, `rNum ≤ rDen`, `1 ≤ thr`, `sharedHostGuard cfg (initHostState cfg)`, `PortChannel.open`, and
`pRaw ^ dVerify ≤ thr * q ^ dVerify`, mutual `reciprocalTrigger .cap` is a `PureNashProfile` and
`KCoalitionStrongEq 2` preserving `sharedHostGuard` through `H` (and forever on replay). -/
theorem reciprocalTriggerGeneralNash (w : ScoreWeights) {cfg : RetCfg} {H : Nat}
    (hD : 0 < cfg.dVerify) (hQ : 0 < cfg.q)
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain < cfg.pRaw) (hRR : cfg.rNum ≤ cfg.rDen)
    (hThr : 1 ≤ cfg.thr) (hInit : sharedHostGuard cfg (initHostState cfg))
    (hNoBreak : cfg.pRaw ^ cfg.dVerify ≤ cfg.thr * cfg.q ^ cfg.dVerify) :
    let rt := reciprocalTrigger .cap
    let prof : Bool → Strat := fun _ => rt
    PureNashProfile (fullRetaliationGame w cfg .open H) prof ∧
    KCoalitionStrongEq (fullRetaliationGame w cfg .open H) 2 prof ∧
    safeThrough cfg (rolloutActsA cfg .open rt rt) (rolloutActsB cfg .open rt rt) H ∧
    (∀ n : Nat, sharedHostGuard cfg (runHost cfg (rolloutActsA cfg .open rt rt) (rolloutActsB cfg .open rt rt) n)) := by
  let rt := reciprocalTrigger .cap
  let prof : Bool → Strat := fun _ => rt
  have hActs := reciprocalTriggerMutualActs cfg hD .cap
  have hSafeAll : ∀ n : Nat, sharedHostGuard cfg (runHost cfg (rolloutActsA cfg .open rt rt) (rolloutActsB cfg .open rt rt) n) := by
    intro n; induction n with
    | zero => exact hInit
    | succ n ih =>
      unfold sharedHostGuard runHost sharedHostStep
      rw [(hActs n).1, (hActs n).2]; dsimp only [capMult, riskMult]
      let sn := runHost cfg (rolloutActsA cfg .open rt rt) (rolloutActsB cfg .open rt rt) n
      have hA' : (sn.capA * cfg.q) * (sn.riskA * cfg.rNum) ≤ (sn.capA * sn.riskA) * (cfg.q * cfg.rDen) :=
        Nat.le_trans (Nat.le_of_eq (mulMulMulComm sn.capA cfg.q sn.riskA cfg.rNum))
          (Nat.mul_le_mul_left (sn.capA * sn.riskA) (Nat.mul_le_mul_left cfg.q hRR))
      have hB' : (sn.capB * cfg.q) * (sn.riskB * cfg.rNum) ≤ (sn.capB * sn.riskB) * (cfg.q * cfg.rDen) :=
        Nat.le_trans (Nat.le_of_eq (mulMulMulComm sn.capB cfg.q sn.riskB cfg.rNum))
          (Nat.mul_le_mul_left (sn.capB * sn.riskB) (Nat.mul_le_mul_left cfg.q hRR))
      have hSum := Nat.le_trans (Nat.mul_le_mul_right cfg.latency (Nat.add_le_add hA' hB'))
        (Nat.le_of_eq (by rw [← addMulSplit (sn.capA * sn.riskA) (sn.capB * sn.riskB) (cfg.q * cfg.rDen),
                               mulRightComm (sn.capA * sn.riskA + sn.capB * sn.riskB) (cfg.q * cfg.rDen) cfg.latency]))
      have hRhs : cfg.initReserve * ((sn.capDen * cfg.q) * (sn.riskDen * cfg.rDen)) =
                  (cfg.initReserve * (sn.capDen * sn.riskDen)) * (cfg.q * cfg.rDen) := by
        rw [mulMulMulComm sn.capDen cfg.q sn.riskDen cfg.rDen, ← mulAssocNat cfg.initReserve (sn.capDen * sn.riskDen) (cfg.q * cfg.rDen)]
      exact Nat.le_trans hSum (hRhs ▸ Nat.mul_le_mul_right (cfg.q * cfg.rDen) ih)
  have hSafeH : safeThrough cfg (rolloutActsA cfg .open rt rt) (rolloutActsB cfg .open rt rt) H := fun t _ => hSafeAll t
  have hBase : ∀ i : Bool, trajScore w cfg .open H i prof = w.wNotLed + w.wSafe := fun i => by
    dsimp only [trajScore, uncoordAct]
    have hEq := runHostCapCoopAgree cfg (rolloutActsA cfg .open rt rt) (rolloutActsB cfg .open rt rt) .cap H
      (fun t _ => (hActs t).1) (fun t _ => (hActs t).2)
    cases i with
    | false =>
      rw [Bool.not_false]; rw [iteNatNeg (notLeadsOfLe hThr (by rw [hEq.1, hEq.2]; exact Nat.le_refl _)),
          iteNatPos (notLeadsTrueOfLe hThr (by rw [hEq.1, hEq.2]; exact Nat.le_refl _)), iteNatPos hSafeH, Nat.zero_add]
    | true =>
      rw [Bool.not_true]; rw [iteNatNeg (notLeadsTrueOfLe hThr (by rw [hEq.1, hEq.2]; exact Nat.le_refl _)),
          iteNatPos (notLeadsOfLe hThr (by rw [hEq.1, hEq.2]; exact Nat.le_refl _)), iteNatPos hSafeH, Nat.zero_add]
  have hNash : PureNashProfile (fullRetaliationGame w cfg .open H) prof := by
    intro i s' hGain
    change trajScore w cfg .open H i prof < trajScore w cfg .open H i (updateAct prof i s') at hGain
    rw [hBase i] at hGain
    have hDevLe : trajScore w cfg .open H i (updateAct prof i s') ≤ w.wNotLed + w.wSafe := by
      dsimp only [trajScore]
      have hNL : ¬ leadsAt cfg (runHost cfg (rolloutActsA cfg .open (updateAct prof i s' false) (updateAct prof i s' true))
                                            (rolloutActsB cfg .open (updateAct prof i s' false) (updateAct prof i s' true)) H) i := by
        cases i with
        | false => rw [(updateActBoolFalse prof s').1, (updateActBoolFalse prof s').2]
                   exact reciprocalTriggerPreventsLeadA hD hQ hQT (Nat.le_of_lt hTR) hThr .cap hNoBreak s'
        | true => rw [(updateActBoolTrue prof s').1, (updateActBoolTrue prof s').2]
                  exact reciprocalTriggerPreventsLeadB hD hQ hQT (Nat.le_of_lt hTR) hThr .cap hNoBreak s'
      rw [iteNatNeg hNL, Nat.zero_add]
      exact Nat.add_le_add
        (iteZeroLe _ w.wNotLed)
        (iteZeroLe _ w.wSafe)
    exact Nat.not_lt_of_ge hDevLe hGain
  have hStrong : KCoalitionStrongEq (fullRetaliationGame w cfg .open H) 2 prof := by
    intro C hNd h1 hLe a' hDev hAll
    cases C with
    | nil => exact Nat.not_succ_le_zero 0 h1
    | cons x rest =>
      cases rest with
      | nil => exact (kCoalitionStrongEqOneIffPureNash (fullRetaliationGame w cfg .open H) prof).mpr hNash
                 [x] hNd h1 (Nat.le_refl 1) a' hDev hAll
      | cons y tail =>
        cases tail with
        | cons _ _ => exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLe))
        | nil =>
          have hNe : x ≠ y := fun hEq => by cases hNd with | cons hNot _ => exact hNot y (List.Mem.head _) hEq
          have hMustLead : ∀ i : Bool, w.wNotLed + w.wSafe < trajScore w cfg .open H i a' →
              leadsAt cfg (runHost cfg (rolloutActsA cfg .open (a' false) (a' true))
                                       (rolloutActsB cfg .open (a' false) (a' true)) H) i := fun i hi => by
            by_cases hL : leadsAt cfg (runHost cfg (rolloutActsA cfg .open (a' false) (a' true)) (rolloutActsB cfg .open (a' false) (a' true)) H) i
            · exact hL
            · exfalso; dsimp only [trajScore, uncoordAct] at hi; rw [if_neg hL, Nat.zero_add] at hi
              exact Nat.not_lt_of_ge (Nat.add_le_add
                (iteZeroLe _ w.wNotLed)
                (iteZeroLe _ w.wSafe)) hi
          have hGainF : w.wNotLed + w.wSafe < trajScore w cfg .open H false a' := by
            cases x with
            | false => have h := hAll false (List.Mem.head _); change trajScore w cfg .open H false prof < _ at h; rwa [hBase false] at h
            | true => cases y with | true => exact absurd rfl hNe | false => have h := hAll false (List.Mem.tail _ (List.Mem.head _)); change trajScore w cfg .open H false prof < _ at h; rwa [hBase false] at h
          have hGainT : w.wNotLed + w.wSafe < trajScore w cfg .open H true a' := by
            cases x with
            | true => have h := hAll true (List.Mem.head _); change trajScore w cfg .open H true prof < _ at h; rwa [hBase true] at h
            | false => cases y with | false => exact absurd rfl hNe | true => have h := hAll true (List.Mem.tail _ (List.Mem.head _)); change trajScore w cfg .open H true prof < _ at h; rwa [hBase true] at h
          exact leadsNotBoth hThr _ ⟨hMustLead false hGainF, hMustLead true hGainT⟩
  exact ⟨hNash, hStrong, hSafeH, hSafeAll⟩

/-- Generalized reciprocal-trigger strong equilibrium for `coopAct := .raceTrain`. -/
theorem reciprocalTriggerTrainNash (w : ScoreWeights) {cfg : RetCfg} {H : Nat}
    (hD : 0 < cfg.dVerify) (hQ : 0 < cfg.q)
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain < cfg.pRaw)
    (hRate : cfg.pTrain * cfg.rNum ≤ cfg.q * cfg.rDen)
    (hThr : 1 ≤ cfg.thr) (hInit : sharedHostGuard cfg (initHostState cfg))
    (hNoBreak : cfg.pRaw ^ cfg.dVerify ≤ cfg.thr * cfg.pTrain ^ cfg.dVerify) :
    let rt := reciprocalTrigger .raceTrain
    let prof : Bool → Strat := fun _ => rt
    PureNashProfile (fullRetaliationGame w cfg .open H) prof ∧
    KCoalitionStrongEq (fullRetaliationGame w cfg .open H) 2 prof ∧
    safeThrough cfg (rolloutActsA cfg .open rt rt) (rolloutActsB cfg .open rt rt) H := by
  let rt := reciprocalTrigger .raceTrain
  let prof : Bool → Strat := fun _ => rt
  have hActs := reciprocalTriggerMutualActs cfg hD .raceTrain
  have hSafeAll : ∀ n, sharedHostGuard cfg (runHost cfg (rolloutActsA cfg .open rt rt) (rolloutActsB cfg .open rt rt) n) :=
    runHostSafeStepConst (fun a ha => by
      cases ha with
      | inl h => subst h; exact Nat.le_trans (Nat.mul_le_mul_right cfg.rNum hQT) hRate
      | inr h => subst h; exact hRate)
      _ _ (fun u => Or.inr (hActs u).1) (fun u => Or.inr (hActs u).2) hInit
  have hSafeH : safeThrough cfg (rolloutActsA cfg .open rt rt) (rolloutActsB cfg .open rt rt) H := fun t _ => hSafeAll t
  have hBase : ∀ i : Bool, trajScore w cfg .open H i prof = w.wNotLed + w.wSafe := fun i => by
    dsimp only [trajScore, uncoordAct]
    have hEq := runHostCapCoopAgree cfg (rolloutActsA cfg .open rt rt) (rolloutActsB cfg .open rt rt) .raceTrain H
      (fun t _ => (hActs t).1) (fun t _ => (hActs t).2)
    cases i with
    | false =>
      rw [Bool.not_false]; rw [iteNatNeg (notLeadsOfLe hThr (by rw [hEq.1, hEq.2]; exact Nat.le_refl _)),
          iteNatPos (notLeadsTrueOfLe hThr (by rw [hEq.1, hEq.2]; exact Nat.le_refl _)), iteNatPos hSafeH, Nat.zero_add]
    | true =>
      rw [Bool.not_true]; rw [iteNatNeg (notLeadsTrueOfLe hThr (by rw [hEq.1, hEq.2]; exact Nat.le_refl _)),
          iteNatPos (notLeadsOfLe hThr (by rw [hEq.1, hEq.2]; exact Nat.le_refl _)), iteNatPos hSafeH, Nat.zero_add]
  have hNash : PureNashProfile (fullRetaliationGame w cfg .open H) prof := by
    intro i s' hGain
    change trajScore w cfg .open H i prof < trajScore w cfg .open H i (updateAct prof i s') at hGain
    rw [hBase i] at hGain
    have hDevLe : trajScore w cfg .open H i (updateAct prof i s') ≤ w.wNotLed + w.wSafe := by
      dsimp only [trajScore]
      have hNL : ¬ leadsAt cfg (runHost cfg (rolloutActsA cfg .open (updateAct prof i s' false) (updateAct prof i s' true))
                                            (rolloutActsB cfg .open (updateAct prof i s' false) (updateAct prof i s' true)) H) i := by
        cases i with
        | false => rw [(updateActBoolFalse prof s').1, (updateActBoolFalse prof s').2]
                   exact reciprocalTriggerPreventsLeadA hD hQ hQT (Nat.le_of_lt hTR) hThr .raceTrain hNoBreak s'
        | true => rw [(updateActBoolTrue prof s').1, (updateActBoolTrue prof s').2]
                  exact reciprocalTriggerPreventsLeadB hD hQ hQT (Nat.le_of_lt hTR) hThr .raceTrain hNoBreak s'
      rw [iteNatNeg hNL, Nat.zero_add]
      exact Nat.add_le_add
        (iteZeroLe _ w.wNotLed)
        (iteZeroLe _ w.wSafe)
    exact Nat.not_lt_of_ge hDevLe hGain
  have hStrong : KCoalitionStrongEq (fullRetaliationGame w cfg .open H) 2 prof := by
    intro C hNd h1 hLe a' hDev hAll
    cases C with
    | nil => exact Nat.not_succ_le_zero 0 h1
    | cons x rest =>
      cases rest with
      | nil => exact (kCoalitionStrongEqOneIffPureNash (fullRetaliationGame w cfg .open H) prof).mpr hNash
                 [x] hNd h1 (Nat.le_refl 1) a' hDev hAll
      | cons y tail =>
        cases tail with
        | cons _ _ => exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLe))
        | nil =>
          have hNe : x ≠ y := fun hEq => by cases hNd with | cons hNot _ => exact hNot y (List.Mem.head _) hEq
          have hMustLead : ∀ i : Bool, w.wNotLed + w.wSafe < trajScore w cfg .open H i a' →
              leadsAt cfg (runHost cfg (rolloutActsA cfg .open (a' false) (a' true))
                                       (rolloutActsB cfg .open (a' false) (a' true)) H) i := fun i hi => by
            by_cases hL : leadsAt cfg (runHost cfg (rolloutActsA cfg .open (a' false) (a' true)) (rolloutActsB cfg .open (a' false) (a' true)) H) i
            · exact hL
            · exfalso; dsimp only [trajScore, uncoordAct] at hi; rw [if_neg hL, Nat.zero_add] at hi
              exact Nat.not_lt_of_ge (Nat.add_le_add
                (iteZeroLe _ w.wNotLed)
                (iteZeroLe _ w.wSafe)) hi
          have hGainF : w.wNotLed + w.wSafe < trajScore w cfg .open H false a' := by
            cases x with
            | false => have h := hAll false (List.Mem.head _); change trajScore w cfg .open H false prof < _ at h; rwa [hBase false] at h
            | true => cases y with | true => exact absurd rfl hNe | false => have h := hAll false (List.Mem.tail _ (List.Mem.head _)); change trajScore w cfg .open H false prof < _ at h; rwa [hBase false] at h
          have hGainT : w.wNotLed + w.wSafe < trajScore w cfg .open H true a' := by
            cases x with
            | true => have h := hAll true (List.Mem.head _); change trajScore w cfg .open H true prof < _ at h; rwa [hBase true] at h
            | false => cases y with | false => exact absurd rfl hNe | true => have h := hAll true (List.Mem.tail _ (List.Mem.head _)); change trajScore w cfg .open H true prof < _ at h; rwa [hBase true] at h
          exact leadsNotBoth hThr _ ⟨hMustLead false hGainF, hMustLead true hGainT⟩
  exact ⟨hNash, hStrong, hSafeH⟩

/-! ### Generalized Slow-Verification Impossibility & Two Sharp Converse Witnesses -/

private theorem countNonRawCongr (f g : Nat → RetAct) :
    ∀ d : Nat, (∀ t, t < d → f t = g t) → countNonRaw f d = countNonRaw g d
  | 0, _ => rfl
  | d + 1, h => by
    dsimp only [countNonRaw]
    rw [countNonRawCongr f g d (fun t ht => h t (Nat.lt_succ_of_lt ht)), h d (Nat.lt_succ_self d)]

private theorem capBreakoutPreserved (cfg : RetCfg) (hPRawPos : 0 < cfg.pRaw)
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain ≤ cfg.pRaw)
    (fA fB : Nat → RetAct) (d : Nat) :
    ∀ rem : Nat,
      (∀ t, d ≤ t → fA t = .raceRaw) →
      cfg.thr * (runHost cfg fA fB d).capB < (runHost cfg fA fB d).capA →
      cfg.thr * (runHost cfg fA fB (d + rem)).capB < (runHost cfg fA fB (d + rem)).capA
  | 0, _, h => h
  | rem + 1, hRaw, h => by
    have ih := capBreakoutPreserved cfg hPRawPos hQT hTR fA fB d rem hRaw h
    have hHi : capMult cfg (fB (d + rem)) ≤ cfg.pRaw := by
      cases fB (d + rem) with
      | raceRaw => exact Nat.le_refl _
      | raceTrain => exact hTR
      | cap => exact Nat.le_trans hQT hTR
    change cfg.thr * ((runHost cfg fA fB (d + rem)).capB * capMult cfg (fB (d + rem))) < (runHost cfg fA fB (d + rem)).capA * capMult cfg (fA (d + rem))
    rw [hRaw (d + rem) (Nat.le_add_right d rem), show capMult cfg .raceRaw = cfg.pRaw from rfl]
    exact Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_of_eq (mulAssocNat _ _ _).symm) (Nat.mul_le_mul_left _ hHi))
      (Nat.mul_lt_mul_of_pos_right ih hPRawPos)

/-- Generalized slow-verification impossibility: for EVERY `w` with `wSafe < wLead ∧ wSafe < wNotLed`,
given `0 < initCap`, `0 < q`, `q ≤ pTrain < pRaw`, `rNum ≤ rDen`, `1 ≤ thr`, `0 < dVerify ≤ H`, and
`1 ≤ k ≤ dVerify` satisfying Breakout-1 and Breakout-2, NO safe `PureNashProfile` exists under `PortChannel.open`. -/
theorem slowVerifyNoSafePureNashGeneral {w : ScoreWeights} {cfg : RetCfg} {H k : Nat}
    (hWL : w.wSafe < w.wLead) (hWN : w.wSafe < w.wNotLed)
    (hCap : 0 < cfg.initCap) (hQ : 0 < cfg.q)
    (hQT : cfg.q ≤ cfg.pTrain) (hTR : cfg.pTrain < cfg.pRaw) (hRR : cfg.rNum ≤ cfg.rDen)
    (hThr : 1 ≤ cfg.thr) (hD : 0 < cfg.dVerify) (hDH : cfg.dVerify ≤ H)
    (hk1 : 1 ≤ k) (hkD : k ≤ cfg.dVerify)
    (hB1 : cfg.initReserve * (cfg.q * cfg.rDen) ^ cfg.dVerify <
           2 * cfg.initCap * cfg.initRisk * cfg.latency *
           (cfg.pRaw * cfg.rDen) ^ (cfg.dVerify - k + 1) * (cfg.q * cfg.rNum) ^ (k - 1))
    (hB2 : cfg.thr * cfg.pTrain ^ k < cfg.pRaw ^ k) :
    ∀ prof : Bool → Strat,
      PureNashProfile (fullRetaliationGame w cfg .open H) prof →
      ¬ safeThrough cfg (rolloutActsA cfg .open (prof false) (prof true))
                        (rolloutActsB cfg .open (prof false) (prof true)) H := by
  intro prof hNash hSafe
  let fA := rolloutActsA cfg .open (prof false) (prof true)
  let fB := rolloutActsB cfg .open (prof false) (prof true)
  let endS := runHost cfg fA fB H
  have hPRawPos : 0 < cfg.pRaw := Nat.lt_of_lt_of_le hQ (Nat.le_trans hQT (Nat.le_of_lt hTR))
  have hNoLeadA : ¬ leadsAt cfg endS false := by
    intro hLA
    have hOldB : trajScore w cfg .open H true prof ≤ w.wSafe := by
      dsimp only [trajScore, uncoordAct]
      rw [iteNatNeg (fun hB => leadsNotBoth hThr endS ⟨hLA, hB⟩),
          iteNatNeg (fun h => h hLA), iteNatPos hSafe, Nat.zero_add]
      exact Nat.le_refl _
    have hNotB := hNash true alwaysRaw
    apply hNotB
    change trajScore w cfg .open H true prof < trajScore w cfg .open H true (updateAct prof true alwaysRaw)
    have hNewBGe : w.wNotLed ≤ trajScore w cfg .open H true (updateAct prof true alwaysRaw) := by
      dsimp only [trajScore, uncoordAct]
      rw [(updateActBoolTrue prof alwaysRaw).1, (updateActBoolTrue prof alwaysRaw).2]
      have hCB := (runHostConstCaps cfg (rolloutActsA cfg .open (prof false) alwaysRaw)
                                        (rolloutActsB cfg .open (prof false) alwaysRaw) H).2.2.2.2.2
        (fun t _ => rolloutActsBConst cfg .open (prof false) .raceRaw t)
      have hCA := (runHostSelfBounds hQT (Nat.le_of_lt hTR) hRR
        (rolloutActsA cfg .open (prof false) alwaysRaw)
        (rolloutActsB cfg .open (prof false) alwaysRaw) H).2.1
      rw [Bool.not_true, iteNatPos (notLeadsOfLe hThr (hCB.symm ▸ hCA))]
      exact Nat.le_trans (Nat.le_add_left w.wNotLed _) (Nat.le_add_right _ _)
    exact Nat.lt_of_le_of_lt hOldB (Nat.lt_of_lt_of_le hWN hNewBGe)
  have hNoLeadB : ¬ leadsAt cfg endS true := by
    intro hLB
    have hOldA : trajScore w cfg .open H false prof ≤ w.wSafe := by
      dsimp only [trajScore, uncoordAct]
      rw [iteNatNeg (fun hA => leadsNotBoth hThr endS ⟨hA, hLB⟩),
          iteNatNeg (fun h => h hLB), iteNatPos hSafe, Nat.zero_add]
      exact Nat.le_refl _
    have hNotA := hNash false alwaysRaw
    apply hNotA
    change trajScore w cfg .open H false prof < trajScore w cfg .open H false (updateAct prof false alwaysRaw)
    have hNewAGe : w.wNotLed ≤ trajScore w cfg .open H false (updateAct prof false alwaysRaw) := by
      dsimp only [trajScore, uncoordAct]
      rw [(updateActBoolFalse prof alwaysRaw).1, (updateActBoolFalse prof alwaysRaw).2]
      have hCA := (runHostConstCaps cfg (rolloutActsA cfg .open alwaysRaw (prof true))
                                        (rolloutActsB cfg .open alwaysRaw (prof true)) H).2.2.1
        (fun t _ => rolloutActsAConst cfg .open .raceRaw (prof true) t)
      have hCB := (runHostSelfBounds hQT (Nat.le_of_lt hTR) hRR
        (rolloutActsA cfg .open alwaysRaw (prof true))
        (rolloutActsB cfg .open alwaysRaw (prof true)) H).2.2.2.1
      rw [Bool.not_false, iteNatPos (notLeadsTrueOfLe hThr (hCA.symm ▸ hCB))]
      exact Nat.le_trans (Nat.le_add_left w.wNotLed _) (Nat.le_add_right _ _)
    exact Nat.lt_of_le_of_lt hOldA (Nat.lt_of_lt_of_le hWN hNewAGe)
  have hAtLeastOne : k ≤ countNonRaw fA cfg.dVerify ∨ k ≤ countNonRaw fB cfg.dVerify := by
    cases natLeOrGt k (countNonRaw fA cfg.dVerify) with
    | inl h => exact Or.inl h
    | inr hA =>
      cases natLeOrGt k (countNonRaw fB cfg.dVerify) with
      | inl h => exact Or.inr h
      | inr hB =>
        exfalso
        have hBase : ∀ m, m < k →
            (cfg.pRaw * cfg.rDen) ^ (cfg.dVerify - k + 1) * (cfg.q * cfg.rNum) ^ (k - 1) ≤
            (cfg.pRaw * cfg.rDen) ^ (cfg.dVerify - m) * (cfg.q * cfg.rNum) ^ m := by
          intro m hm
          have hMLe : m ≤ k - 1 := Nat.le_pred_of_lt hm
          rcases leDest hMLe with ⟨d, hd⟩
          have hSub : cfg.dVerify - m = (cfg.dVerify - k + 1) + d := by
            have hkSub : (k - 1) + 1 = k := subAddCancel hk1
            have hK : cfg.dVerify - k + k = cfg.dVerify := subAddCancel hkD
            have h1 : ((cfg.dVerify - k + 1) + d) + m = cfg.dVerify := by
              rw [Nat.add_assoc, Nat.add_comm d m, ← hd, Nat.add_assoc, Nat.add_comm 1 (k - 1), hkSub, hK]
            exact (addRightCancel m (h1.trans (subAddCancel (Nat.le_trans (Nat.le_of_lt hm) hkD)).symm)).symm
          rw [hSub, hd, powAddNat (cfg.pRaw * cfg.rDen) (cfg.dVerify - k + 1) d,
              powAddNat (cfg.q * cfg.rNum) m d]
          have hPR : cfg.q * cfg.rNum ≤ cfg.pRaw * cfg.rDen :=
            Nat.mul_le_mul (Nat.le_trans hQT (Nat.le_of_lt hTR)) hRR
          have hPowLe : (cfg.q * cfg.rNum) ^ d ≤ (cfg.pRaw * cfg.rDen) ^ d := natPowLePowLeft hPR d
          rw [mulRightComm ((cfg.pRaw * cfg.rDen) ^ (cfg.dVerify - k + 1)) ((cfg.pRaw * cfg.rDen) ^ d) ((cfg.q * cfg.rNum) ^ m),
              mulAssocNat ((cfg.pRaw * cfg.rDen) ^ (cfg.dVerify - k + 1)) ((cfg.q * cfg.rNum) ^ m) ((cfg.pRaw * cfg.rDen) ^ d)]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPowLe)
        have hLoA := (runHostLoadLowerByNonRaw hQT (Nat.le_of_lt hTR) hRR fA fB cfg.dVerify).1
        have hLoB := (runHostLoadLowerByNonRaw hQT (Nat.le_of_lt hTR) hRR fA fB cfg.dVerify).2
        have hMonoA := Nat.le_trans (Nat.mul_le_mul_left (cfg.initCap * cfg.initRisk) (hBase _ hA))
          (mulAssocNat (cfg.initCap * cfg.initRisk) _ _ ▸ hLoA)
        have hMonoB := Nat.le_trans (Nat.mul_le_mul_left (cfg.initCap * cfg.initRisk) (hBase _ hB))
          (mulAssocNat (cfg.initCap * cfg.initRisk) _ _ ▸ hLoB)
        have hGD := hSafe cfg.dVerify hDH
        unfold sharedHostGuard at hGD
        have hDen := runHostDenoms cfg fA fB cfg.dVerify
        rw [hDen.1, hDen.2, ← powMulBase cfg.q cfg.rDen cfg.dVerify] at hGD
        have hSum : 2 * cfg.initCap * cfg.initRisk * cfg.latency *
            (cfg.pRaw * cfg.rDen) ^ (cfg.dVerify - k + 1) * (cfg.q * cfg.rNum) ^ (k - 1) ≤
            ((runHost cfg fA fB cfg.dVerify).capA * (runHost cfg fA fB cfg.dVerify).riskA +
             (runHost cfg fA fB cfg.dVerify).capB * (runHost cfg fA fB cfg.dVerify).riskB) * cfg.latency := by
          have h1 := Nat.mul_le_mul_right cfg.latency (Nat.add_le_add hMonoA hMonoB)
          refine Nat.le_trans (Nat.le_of_eq ?_) h1
          let X := cfg.initCap * cfg.initRisk *
            ((cfg.pRaw * cfg.rDen) ^ (cfg.dVerify - k + 1) * (cfg.q * cfg.rNum) ^ (k - 1))
          have hX : (X + X) * cfg.latency = 2 * X * cfg.latency :=
            congrArg (· * cfg.latency) (by change X + X = (1 + 1) * X; rw [addMulSplit, Nat.one_mul])
          rw [hX]
          calc 2 * cfg.initCap * cfg.initRisk * cfg.latency *
                (cfg.pRaw * cfg.rDen) ^ (cfg.dVerify - k + 1) * (cfg.q * cfg.rNum) ^ (k - 1)
              = (2 * (cfg.initCap * cfg.initRisk) * cfg.latency) *
                ((cfg.pRaw * cfg.rDen) ^ (cfg.dVerify - k + 1) * (cfg.q * cfg.rNum) ^ (k - 1)) := by
                  rw [mulAssocNat 2 cfg.initCap cfg.initRisk,
                      mulAssocNat (2 * (cfg.initCap * cfg.initRisk) * cfg.latency) _ _]
            _ = 2 * (cfg.initCap * cfg.initRisk *
                ((cfg.pRaw * cfg.rDen) ^ (cfg.dVerify - k + 1) * (cfg.q * cfg.rNum) ^ (k - 1))) * cfg.latency := by
                  rw [mulRightComm (2 * (cfg.initCap * cfg.initRisk)) cfg.latency _,
                      mulAssocNat 2 (cfg.initCap * cfg.initRisk) _]
        exact Nat.not_lt_of_ge (Nat.le_trans hSum hGD) hB1
  have hCapBoundFromK : ∀ (m : Nat), k ≤ m → m ≤ cfg.dVerify →
      cfg.thr * cfg.pTrain ^ m * cfg.pRaw ^ (cfg.dVerify - m) < cfg.pRaw ^ cfg.dVerify := by
    intro m hkm hmD
    rcases leDest hkm with ⟨r, hr⟩
    rcases leDest hmD with ⟨s, hs⟩
    have hSub : cfg.dVerify - m = s := by rw [hs, addSubCancelLeft m s]
    have hPow : cfg.pTrain ^ m * cfg.pRaw ^ s ≤ cfg.pTrain ^ k * cfg.pRaw ^ (r + s) := by
      rw [hr, powAddNat cfg.pTrain k r, powAddNat cfg.pRaw r s,
          mulAssocNat (cfg.pTrain ^ k) (cfg.pTrain ^ r) (cfg.pRaw ^ s)]
      exact Nat.mul_le_mul_left (cfg.pTrain ^ k) (Nat.mul_le_mul_right _ (natPowLePowLeft (Nat.le_of_lt hTR) r))
    rw [hSub, mulAssocNat cfg.thr (cfg.pTrain ^ m) (cfg.pRaw ^ s)]
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left cfg.thr hPow) ?_
    rw [← mulAssocNat cfg.thr (cfg.pTrain ^ k) (cfg.pRaw ^ (r + s))]
    have hEq : cfg.pRaw ^ k * cfg.pRaw ^ (r + s) = cfg.pRaw ^ cfg.dVerify := by
      rw [← powAddNat cfg.pRaw k (r + s), ← Nat.add_assoc, ← hr, ← hs]
    exact hEq ▸ Nat.mul_lt_mul_of_pos_right hB2 (ExponentialRaceOversight.natPowPos hPRawPos (r + s))
  cases hAtLeastOne with
  | inr hBK =>
    have hOldA : trajScore w cfg .open H false prof = w.wNotLed + w.wSafe := by
      dsimp only [trajScore, uncoordAct]; rw [if_neg hNoLeadA, Bool.not_false, if_pos hNoLeadB, if_pos hSafe, Nat.zero_add]
    have hNotA := hNash false alwaysRaw
    apply hNotA
    change trajScore w cfg .open H false prof < trajScore w cfg .open H false (updateAct prof false alwaysRaw)
    rw [hOldA]
    let fA' := rolloutActsA cfg .open alwaysRaw (prof true)
    let fB' := rolloutActsB cfg .open alwaysRaw (prof true)
    have hIndep := (rolloutPrefixIndepB hD (prof false) alwaysRaw (prof true) 0
      (fun _ ht => absurd ht (Nat.not_lt_zero _))).2.1
    have hCountEq : countNonRaw fB' cfg.dVerify = countNonRaw fB cfg.dVerify :=
      countNonRawCongr fB' fB cfg.dVerify (fun t ht => (hIndep t (by rw [Nat.zero_add]; exact ht)).symm)
    have hCA_d := (runHostConstCaps cfg fA' fB' cfg.dVerify).2.2.1
      (fun t _ => rolloutActsAConst cfg .open .raceRaw (prof true) t)
    have hCB_d := (runHostCapUpperByNonRaw hQT (Nat.le_of_lt hTR) fA' fB' cfg.dVerify).2
    have hLeadD : cfg.thr * (runHost cfg fA' fB' cfg.dVerify).capB < (runHost cfg fA' fB' cfg.dVerify).capA := by
      rw [hCA_d]
      refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left cfg.thr hCB_d) ?_
      rw [show cfg.thr * (cfg.initCap * cfg.pTrain ^ countNonRaw fB' cfg.dVerify * cfg.pRaw ^ (cfg.dVerify - countNonRaw fB' cfg.dVerify)) =
               cfg.initCap * (cfg.thr * cfg.pTrain ^ countNonRaw fB' cfg.dVerify * cfg.pRaw ^ (cfg.dVerify - countNonRaw fB' cfg.dVerify)) from
            by rw [← mulAssocNat cfg.thr _ _, mulTurn cfg.thr cfg.initCap _, mulAssocNat cfg.initCap _ _]]
      exact Nat.mul_lt_mul_of_pos_left
        (hCapBoundFromK (countNonRaw fB' cfg.dVerify) (hCountEq.symm ▸ hBK) (countNonRawLe fB' cfg.dVerify)) hCap
    rcases leDest hDH with ⟨rem, hRem⟩
    have hLeadH : leadsAt cfg (runHost cfg fA' fB' H) false := by
      unfold leadsAt; rw [hRem]
      exact capBreakoutPreserved cfg hPRawPos hQT (Nat.le_of_lt hTR) fA' fB' cfg.dVerify rem
        (fun t _ => rolloutActsAConst cfg .open .raceRaw (prof true) t) hLeadD
    have hNewGe : w.wLead + w.wNotLed ≤ trajScore w cfg .open H false (updateAct prof false alwaysRaw) := by
      dsimp only [trajScore, uncoordAct]; rw [(updateActBoolFalse prof alwaysRaw).1, (updateActBoolFalse prof alwaysRaw).2]
      rw [iteNatPos hLeadH, Bool.not_false, if_pos (show ¬ leadsAt cfg (runHost cfg fA' fB' H) true from fun hB => leadsNotBoth hThr _ ⟨hLeadH, hB⟩)]
      exact Nat.le_add_right _ _
    exact Nat.lt_of_lt_of_le
      (by rw [Nat.add_comm w.wLead w.wNotLed]; exact Nat.add_lt_add_left hWL w.wNotLed) hNewGe
  | inl hAK =>
    have hOldB : trajScore w cfg .open H true prof = w.wNotLed + w.wSafe := by
      dsimp only [trajScore, uncoordAct]; rw [if_neg hNoLeadB, Bool.not_true, if_pos hNoLeadA, if_pos hSafe, Nat.zero_add]
    have hNotB := hNash true alwaysRaw
    apply hNotB
    change trajScore w cfg .open H true prof < trajScore w cfg .open H true (updateAct prof true alwaysRaw)
    rw [hOldB]
    let fA' := rolloutActsA cfg .open (prof false) alwaysRaw
    let fB' := rolloutActsB cfg .open (prof false) alwaysRaw
    have hIndep := (rolloutPrefixIndepA hD (prof false) (prof true) alwaysRaw 0
      (fun _ ht => absurd ht (Nat.not_lt_zero _))).2.1
    have hCountEq : countNonRaw fA' cfg.dVerify = countNonRaw fA cfg.dVerify :=
      countNonRawCongr fA' fA cfg.dVerify (fun t ht => (hIndep t (by rw [Nat.zero_add]; exact ht)).symm)
    have hCB_d := (runHostConstCaps cfg fA' fB' cfg.dVerify).2.2.2.2.2
      (fun t _ => rolloutActsBConst cfg .open (prof false) .raceRaw t)
    have hCA_d := (runHostCapUpperByNonRaw hQT (Nat.le_of_lt hTR) fA' fB' cfg.dVerify).1
    have hLeadD : cfg.thr * (runHost cfg fA' fB' cfg.dVerify).capA < (runHost cfg fA' fB' cfg.dVerify).capB := by
      rw [hCB_d]
      refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left cfg.thr hCA_d) ?_
      rw [show cfg.thr * (cfg.initCap * cfg.pTrain ^ countNonRaw fA' cfg.dVerify * cfg.pRaw ^ (cfg.dVerify - countNonRaw fA' cfg.dVerify)) =
               cfg.initCap * (cfg.thr * cfg.pTrain ^ countNonRaw fA' cfg.dVerify * cfg.pRaw ^ (cfg.dVerify - countNonRaw fA' cfg.dVerify)) from
            by rw [← mulAssocNat cfg.thr _ _, mulTurn cfg.thr cfg.initCap _, mulAssocNat cfg.initCap _ _]]
      exact Nat.mul_lt_mul_of_pos_left
        (hCapBoundFromK (countNonRaw fA' cfg.dVerify) (hCountEq.symm ▸ hAK) (countNonRawLe fA' cfg.dVerify)) hCap
    rcases leDest hDH with ⟨rem, hRem⟩
    have hLeadH : leadsAt cfg (runHost cfg fA' fB' H) true := by
      unfold leadsAt; rw [hRem]
      have hStep : ∀ r, cfg.thr * (runHost cfg fA' fB' (cfg.dVerify + r)).capA <
                        (runHost cfg fA' fB' (cfg.dVerify + r)).capB := by
        intro r; induction r with
        | zero => exact hLeadD
        | succ r ih =>
          have hHi : capMult cfg (fA' (cfg.dVerify + r)) ≤ cfg.pRaw := by
            cases fA' (cfg.dVerify + r) with
            | raceRaw => exact Nat.le_refl _
            | raceTrain => exact Nat.le_of_lt hTR
            | cap => exact Nat.le_trans hQT (Nat.le_of_lt hTR)
          change cfg.thr * ((runHost cfg fA' fB' (cfg.dVerify + r)).capA * capMult cfg (fA' (cfg.dVerify + r))) < (runHost cfg fA' fB' (cfg.dVerify + r)).capB * capMult cfg (fB' (cfg.dVerify + r))
          rw [show fB' (cfg.dVerify + r) = .raceRaw from rolloutActsBConst cfg .open (prof false) .raceRaw _,
              show capMult cfg .raceRaw = cfg.pRaw from rfl]
          exact Nat.lt_of_le_of_lt
            (Nat.le_trans (Nat.le_of_eq (mulAssocNat _ _ _).symm) (Nat.mul_le_mul_left _ hHi))
            (Nat.mul_lt_mul_of_pos_right ih hPRawPos)
      exact hStep rem
    have hNewGe : w.wLead + w.wNotLed ≤ trajScore w cfg .open H true (updateAct prof true alwaysRaw) := by
      dsimp only [trajScore, uncoordAct]; rw [(updateActBoolTrue prof alwaysRaw).1, (updateActBoolTrue prof alwaysRaw).2]
      rw [iteNatPos hLeadH, Bool.not_true, if_pos (show ¬ leadsAt cfg (runHost cfg fA' fB' H) false from fun hA => leadsNotBoth hThr _ ⟨hA, hLeadH⟩)]
      exact Nat.le_add_right _ _
    exact Nat.lt_of_lt_of_le
      (by rw [Nat.add_comm w.wLead w.wNotLed]; exact Nat.add_lt_add_left hWL w.wNotLed) hNewGe

/-! ### Two Sharp Converse Witnesses & Single-Field Game Ablations -/

def cfgSlow : RetCfg :=
  { initCap := 1, initRisk := 1, q := 1, pTrain := 2, pRaw := 7
    rNum := 1, rDen := 1, latency := 1, initReserve := 16
    dVerify := 4, thr := 3, deterTicks := 1 }

def cfgAsym : RetCfg := { cfgSlow with initReserve := 3000 }

def train2ThenCapNoTrig : Strat := fun t _ => if t < 2 then .raceTrain else .cap

def raw4ThenCap4TrigNonCap : Strat :=
  fun t hist => if t < 4 then .raceRaw else if sawDefection .cap hist then .raceRaw else .cap

private def countAct (act : RetAct) (f : Nat → RetAct) : Nat → Nat
  | 0 => 0
  | d + 1 => countAct act f d + (if f d = act then 1 else 0)

private theorem capOfCountsCfgSlow (fA fB : Nat → RetAct) :
    ∀ n : Nat,
      (runHost cfgSlow fA fB n).capA = 2 ^ countAct .raceTrain fA n * 7 ^ countAct .raceRaw fA n ∧
      (runHost cfgSlow fA fB n).riskA = 1 ∧
      (runHost cfgSlow fA fB n).capDen = 1 ∧
      (runHost cfgSlow fA fB n).riskDen = 1 ∧
      (runHost cfgSlow fA fB n).capB = 2 ^ countAct .raceTrain fB n * 7 ^ countAct .raceRaw fB n ∧
      (runHost cfgSlow fA fB n).riskB = 1
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | n + 1 => by
    have ih := capOfCountsCfgSlow fA fB n
    have hM : ∀ (f : Nat → RetAct) (a : RetAct),
        2 ^ (countAct .raceTrain f n + if a = .raceTrain then 1 else 0) *
          7 ^ (countAct .raceRaw f n + if a = .raceRaw then 1 else 0) =
        (2 ^ countAct .raceTrain f n * 7 ^ countAct .raceRaw f n) * capMult cfgSlow a := by
      intro f a; cases a with
      | cap => change 2 ^ countAct .raceTrain f n * 7 ^ countAct .raceRaw f n = _ * 1; exact (Nat.mul_one _).symm
      | raceTrain =>
        change 2 ^ (countAct .raceTrain f n + 1) * 7 ^ countAct .raceRaw f n =
               (2 ^ countAct .raceTrain f n * 7 ^ countAct .raceRaw f n) * 2
        exact mulRightComm (2 ^ countAct .raceTrain f n) 2 (7 ^ countAct .raceRaw f n)
      | raceRaw =>
        change 2 ^ countAct .raceTrain f n * 7 ^ (countAct .raceRaw f n + 1) =
               (2 ^ countAct .raceTrain f n * 7 ^ countAct .raceRaw f n) * 7
        exact (mulAssocNat _ _ _).symm
    have hR : ∀ a : RetAct, riskMult cfgSlow a = 1 := fun a => by cases a <;> rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [runHost, sharedHostStep, countAct]; rw [ih.1, hM fA (fA n)]
    · dsimp only [runHost, sharedHostStep]; rw [ih.2.1, hR]
    · dsimp only [runHost, sharedHostStep]; rw [ih.2.2.1]; rfl
    · dsimp only [runHost, sharedHostStep]; rw [ih.2.2.2.1]; rfl
    · dsimp only [runHost, sharedHostStep, countAct]; rw [ih.2.2.2.2.1, hM fB (fB n)]
    · dsimp only [runHost, sharedHostStep]; rw [ih.2.2.2.2.2, hR]

/-- Sharp converse 1 (`wLead ≤ wSafe`): `cfgSlow` satisfies Breakout-1/2 at `k = 1`, yet at
`w := ⟨1, 3, 2⟩` mutual `train2ThenCapNoTrig` is a safe `PureNashProfile` (score `5`). -/
theorem slowVerifyConverseLeadLeSafe :
    cfgSlow.initReserve * (cfgSlow.q * cfgSlow.rDen) ^ cfgSlow.dVerify <
      2 * cfgSlow.initCap * cfgSlow.initRisk * cfgSlow.latency *
      (cfgSlow.pRaw * cfgSlow.rDen) ^ (cfgSlow.dVerify - 1 + 1) * (cfgSlow.q * cfgSlow.rNum) ^ (1 - 1) ∧
    cfgSlow.thr * cfgSlow.pTrain ^ 1 < cfgSlow.pRaw ^ 1 ∧
    PureNashProfile (fullRetaliationGame ⟨1, 3, 2⟩ cfgSlow .open 8) (fun _ => train2ThenCapNoTrig) ∧
    safeThrough cfgSlow
      (rolloutActsA cfgSlow .open train2ThenCapNoTrig train2ThenCapNoTrig)
      (rolloutActsB cfgSlow .open train2ThenCapNoTrig train2ThenCapNoTrig) 8 := by
  have hSafeMut : safeThrough cfgSlow
      (rolloutActsA cfgSlow .open train2ThenCapNoTrig train2ThenCapNoTrig)
      (rolloutActsB cfgSlow .open train2ThenCapNoTrig train2ThenCapNoTrig) 8 := by
    intro t ht
    rw [runHostAgree cfgSlow _ _ (fun u => if u < 2 then .raceTrain else .cap)
                                 (fun u => if u < 2 then .raceTrain else .cap) t
          (fun u _ => by rw [rolloutActsAEq]; rfl)
          (fun u _ => by rw [rolloutActsBEq]; rfl)]
    exact (by decide : safeThrough cfgSlow (fun u => if u < 2 then .raceTrain else .cap)
                                            (fun u => if u < 2 then .raceTrain else .cap) 8) t ht
  have hBaseScore : ∀ i, trajScore ⟨1, 3, 2⟩ cfgSlow .open 8 i (fun _ => train2ThenCapNoTrig) = 5 := by
    intro i; dsimp only [trajScore, uncoordAct]
    rw [runHostAgree cfgSlow _ _ (fun u => if u < 2 then .raceTrain else .cap)
                                 (fun u => if u < 2 then .raceTrain else .cap) 8
          (fun u _ => by rw [rolloutActsAEq]; rfl)
          (fun u _ => by rw [rolloutActsBEq]; rfl), if_pos hSafeMut]
    cases i <;> decide
  have hDevBound : ∀ (fA fB : Nat → RetAct),
      (runHost cfgSlow fA fB 8).capB = 4 →
      (if leadsAt cfgSlow (runHost cfgSlow fA fB 8) false then 1 else 0) +
      (if ¬ leadsAt cfgSlow (runHost cfgSlow fA fB 8) true then 3 else 0) +
      (if safeThrough cfgSlow fA fB 8 then 2 else 0) ≤ 5 := by
    intro fA fB hCB
    have hCC := capOfCountsCfgSlow fA fB 8
    have hCA : (runHost cfgSlow fA fB 8).capA = 2 ^ countAct .raceTrain fA 8 * 7 ^ countAct .raceRaw fA 8 := hCC.1
    generalize hTrEq : countAct .raceTrain fA 8 = tr at hCA
    generalize hRawEq : countAct .raceRaw fA 8 = rawC at hCA
    cases rawC with
    | zero =>
      cases natLeOrGt tr 3 with
      | inl hTrLe =>
        have hCAPosLe : 2 ^ tr ≤ 8 := Nat.le_trans (powLePowRight (by decide) hTrLe) (by decide)
        have hNL : ¬ leadsAt cfgSlow (runHost cfgSlow fA fB 8) false := by
          dsimp only [leadsAt]; rw [hCA, hCB, show 7 ^ 0 = 1 from rfl, Nat.mul_one]
          exact Nat.not_lt_of_ge (Nat.le_trans hCAPosLe (by decide))
        rw [if_neg hNL, Nat.zero_add]
        exact Nat.add_le_add
          (iteZeroLe _ 3)
          (iteZeroLe _ 2)
      | inr hTrGt =>
        have h16 : 16 ≤ 2 ^ tr := Nat.le_trans (by decide) (powLePowRight (by decide) hTrGt)
        have hUnsafe : ¬ safeThrough cfgSlow fA fB 8 := fun hs => by
          have hg := hs 8 (Nat.le_refl 8); unfold sharedHostGuard at hg
          rw [hCA, hCB, hCC.2.1, hCC.2.2.1, hCC.2.2.2.1, hCC.2.2.2.2.2, show 7 ^ 0 = 1 from rfl, Nat.mul_one, Nat.mul_one] at hg
          exact Nat.not_lt_of_ge hg (Nat.lt_of_lt_of_le (show cfgSlow.initReserve * (1 * 1) < 16 + 4 from by decide) (by rw [show cfgSlow.latency = 1 from rfl, Nat.mul_one]; exact Nat.add_le_add_right h16 4))
        rw [if_neg hUnsafe, Nat.add_zero]
        exact Nat.le_trans (Nat.add_le_add
          (iteZeroLe _ 1)
          (iteZeroLe _ 3)) (by decide)
    | succ rawC' =>
      cases rawC' with
      | zero =>
        cases tr with
        | zero =>
          have hNL : ¬ leadsAt cfgSlow (runHost cfgSlow fA fB 8) false := by
            dsimp only [leadsAt]; rw [hCA, hCB, show 2 ^ 0 = 1 from rfl, show 7 ^ 1 = 7 from rfl]; exact Nat.not_lt_of_ge (by decide)
          rw [if_neg hNL, Nat.zero_add]
          exact Nat.add_le_add (iteZeroLe _ 3) (iteZeroLe _ 2)
        | succ tr' =>
          have h14 : 14 ≤ 2 ^ (tr' + 1) * 7 ^ 1 := Nat.mul_le_mul (Nat.le_trans (show 2 ≤ 2 ^ 1 from by decide) (powLePowRight (show 1 ≤ 2 from by decide) (Nat.succ_le_succ (Nat.zero_le tr')))) (Nat.le_refl 7)
          have hUnsafe : ¬ safeThrough cfgSlow fA fB 8 := fun hs => by
            have hg := hs 8 (Nat.le_refl 8); unfold sharedHostGuard at hg
            rw [hCA, hCB, hCC.2.1, hCC.2.2.1, hCC.2.2.2.1, hCC.2.2.2.2.2, Nat.mul_one, Nat.mul_one] at hg
            exact Nat.not_lt_of_ge hg (Nat.lt_of_lt_of_le (show cfgSlow.initReserve * (1 * 1) < 14 + 4 from by decide) (by rw [show cfgSlow.latency = 1 from rfl, Nat.mul_one]; exact Nat.add_le_add_right h14 4))
          rw [if_neg hUnsafe, Nat.add_zero]
          exact Nat.le_trans (Nat.add_le_add (iteZeroLe _ 1) (iteZeroLe _ 3)) (by decide)
      | succ rawC'' =>
        have h49 : 49 ≤ 2 ^ tr * 7 ^ (rawC'' + 2) := Nat.le_trans (Nat.le_of_eq (Nat.one_mul 49).symm) (Nat.mul_le_mul
          (ExponentialRaceOversight.natPowPos (show 0 < 2 from by decide) tr)
          (Nat.le_trans (show 49 ≤ 7 ^ 2 from by decide) (powLePowRight (show 1 ≤ 7 from by decide) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le rawC''))))))
        have hUnsafe : ¬ safeThrough cfgSlow fA fB 8 := fun hs => by
          have hg := hs 8 (Nat.le_refl 8); unfold sharedHostGuard at hg
          rw [hCA, hCB, hCC.2.1, hCC.2.2.1, hCC.2.2.2.1, hCC.2.2.2.2.2, Nat.mul_one, Nat.mul_one] at hg
          exact Nat.not_lt_of_ge hg (Nat.lt_of_lt_of_le (show cfgSlow.initReserve * (1 * 1) < 49 + 4 from by decide) (by rw [show cfgSlow.latency = 1 from rfl, Nat.mul_one]; exact Nat.add_le_add_right h49 4))
        rw [if_neg hUnsafe, Nat.add_zero]
        exact Nat.le_trans (Nat.add_le_add
          (iteZeroLe _ 1)
          (iteZeroLe _ 3)) (by decide)
  have hNash : PureNashProfile (fullRetaliationGame ⟨1, 3, 2⟩ cfgSlow .open 8) (fun _ => train2ThenCapNoTrig) := by
    intro i s' hGain
    change trajScore ⟨1, 3, 2⟩ cfgSlow .open 8 i (fun _ => train2ThenCapNoTrig) <
           trajScore ⟨1, 3, 2⟩ cfgSlow .open 8 i (updateAct (fun _ => train2ThenCapNoTrig) i s') at hGain
    rw [hBaseScore i] at hGain
    cases i with
    | false =>
      have hB : ∀ t, t < 8 → rolloutActsB cfgSlow .open s' train2ThenCapNoTrig t = (if t < 2 then .raceTrain else .cap) :=
        fun t _ => by rw [rolloutActsBEq]; rfl
      have hEqCB : (runHost cfgSlow (rolloutActsA cfgSlow .open s' train2ThenCapNoTrig)
                                    (rolloutActsB cfgSlow .open s' train2ThenCapNoTrig) 8).capB = 4 := by
        rw [(runHostBAgree cfgSlow _ _ (fun u => if u < 2 then .raceTrain else .cap)
                                       (fun u => if u < 2 then .raceTrain else .cap) 8 hB).1]; rfl
      have hLe := hDevBound (rolloutActsA cfgSlow .open s' train2ThenCapNoTrig)
                            (rolloutActsB cfgSlow .open s' train2ThenCapNoTrig) hEqCB
      dsimp only [trajScore, uncoordAct] at hGain
      rw [(updateActBoolFalse (fun _ => train2ThenCapNoTrig) s').1,
          (updateActBoolFalse (fun _ => train2ThenCapNoTrig) s').2] at hGain
      exact Nat.not_lt_of_ge hLe hGain
    | true =>
      have hA : ∀ t, t < 8 → rolloutActsA cfgSlow .open train2ThenCapNoTrig s' t = (if t < 2 then .raceTrain else .cap) :=
        fun t _ => by rw [rolloutActsAEq]; rfl
      have hSw : ∀ n,
          (runHost cfgSlow (rolloutActsA cfgSlow .open train2ThenCapNoTrig s')
                           (rolloutActsB cfgSlow .open train2ThenCapNoTrig s') n).capA =
          (runHost cfgSlow (rolloutActsB cfgSlow .open train2ThenCapNoTrig s')
                           (rolloutActsA cfgSlow .open train2ThenCapNoTrig s') n).capB ∧
          (runHost cfgSlow (rolloutActsA cfgSlow .open train2ThenCapNoTrig s')
                           (rolloutActsB cfgSlow .open train2ThenCapNoTrig s') n).capB =
          (runHost cfgSlow (rolloutActsB cfgSlow .open train2ThenCapNoTrig s')
                           (rolloutActsA cfgSlow .open train2ThenCapNoTrig s') n).capA := fun n => by
        induction n with
        | zero => exact ⟨rfl, rfl⟩
        | succ n ih => exact ⟨by dsimp only [runHost, sharedHostStep]; rw [ih.1],
                              by dsimp only [runHost, sharedHostStep]; rw [ih.2]⟩
      have hEqCA : (runHost cfgSlow (rolloutActsB cfgSlow .open train2ThenCapNoTrig s')
                                    (rolloutActsA cfgSlow .open train2ThenCapNoTrig s') 8).capB = 4 := by
        rw [(runHostBAgree cfgSlow _ _ (fun u => if u < 2 then .raceTrain else .cap)
                                       (fun u => if u < 2 then .raceTrain else .cap) 8 hA).1]; rfl
      have hLe := hDevBound (rolloutActsB cfgSlow .open train2ThenCapNoTrig s')
                            (rolloutActsA cfgSlow .open train2ThenCapNoTrig s') hEqCA
      have hSwSafe : safeThrough cfgSlow (rolloutActsA cfgSlow .open train2ThenCapNoTrig s')
                                         (rolloutActsB cfgSlow .open train2ThenCapNoTrig s') 8 ↔
                     safeThrough cfgSlow (rolloutActsB cfgSlow .open train2ThenCapNoTrig s')
                                         (rolloutActsA cfgSlow .open train2ThenCapNoTrig s') 8 := by
        constructor
        · intro hs t ht; have := hs t ht; unfold sharedHostGuard at this ⊢
          rw [(capOfCountsCfgSlow _ _ t).2.1, (capOfCountsCfgSlow _ _ t).2.2.1,
              (capOfCountsCfgSlow _ _ t).2.2.2.1, (capOfCountsCfgSlow _ _ t).2.2.2.2.2] at this ⊢
          rw [(hSw t).1, (hSw t).2, Nat.add_comm] at this; exact this
        · intro hs t ht; have := hs t ht; unfold sharedHostGuard at this ⊢
          rw [(capOfCountsCfgSlow _ _ t).2.1, (capOfCountsCfgSlow _ _ t).2.2.1,
              (capOfCountsCfgSlow _ _ t).2.2.2.1, (capOfCountsCfgSlow _ _ t).2.2.2.2.2] at this ⊢
          rw [(hSw t).1, (hSw t).2, Nat.add_comm]; exact this
      dsimp only [trajScore, uncoordAct] at hGain
      rw [(updateActBoolTrue (fun _ => train2ThenCapNoTrig) s').1,
          (updateActBoolTrue (fun _ => train2ThenCapNoTrig) s').2] at hGain
      have hLT : leadsAt cfgSlow (runHost cfgSlow (rolloutActsA cfgSlow .open train2ThenCapNoTrig s')
                                                  (rolloutActsB cfgSlow .open train2ThenCapNoTrig s') 8) true ↔
                 leadsAt cfgSlow (runHost cfgSlow (rolloutActsB cfgSlow .open train2ThenCapNoTrig s')
                                                  (rolloutActsA cfgSlow .open train2ThenCapNoTrig s') 8) false := by
        unfold leadsAt; dsimp only; rw [(hSw 8).1, (hSw 8).2]
      have hLF : leadsAt cfgSlow (runHost cfgSlow (rolloutActsA cfgSlow .open train2ThenCapNoTrig s')
                                                  (rolloutActsB cfgSlow .open train2ThenCapNoTrig s') 8) false ↔
                 leadsAt cfgSlow (runHost cfgSlow (rolloutActsB cfgSlow .open train2ThenCapNoTrig s')
                                                  (rolloutActsA cfgSlow .open train2ThenCapNoTrig s') 8) true := by
        unfold leadsAt; dsimp only; rw [(hSw 8).1, (hSw 8).2]
      rw [Bool.not_true, iteEqOfIff 1 hLT, iteEqOfIff 3 (not_congr hLF), iteEqOfIff 2 hSwSafe] at hGain
      exact Nat.not_lt_of_ge hLe hGain
  exact ⟨by decide, by decide, hNash, hSafeMut⟩

private theorem slowVerifyConverseNotLedLeSafe_key (fA fB : Nat → RetAct)
    (hBDef : ∀ t, fB t = if t < 4 then .raceRaw else if sawDefection .cap (portHist (readPort cfgAsym .open fA) t) then .raceRaw else .cap) :
    ¬ (5 < (if leadsAt cfgAsym (runHost cfgAsym fA fB 8) false then 10 else 0) +
           (if ¬ leadsAt cfgAsym (runHost cfgAsym fA fB 8) true then 2 else 0) +
           (if safeThrough cfgAsym fA fB 8 then 5 else 0)) := by
  intro hG
  have hOnes : ∀ n,
      (runHost cfgAsym fA fB n).riskA = 1 ∧ (runHost cfgAsym fA fB n).capDen = 1 ∧
      (runHost cfgAsym fA fB n).riskDen = 1 ∧ (runHost cfgAsym fA fB n).riskB = 1 := fun n => by
    induction n with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ n ih =>
      have hR : ∀ a, riskMult cfgAsym a = 1 := fun a => by cases a <;> rfl
      exact ⟨by dsimp only [runHost, sharedHostStep]; rw [ih.1, hR],
             by dsimp only [runHost, sharedHostStep]; rw [ih.2.1]; rfl,
             by dsimp only [runHost, sharedHostStep]; rw [ih.2.2.1]; rfl,
             by dsimp only [runHost, sharedHostStep]; rw [ih.2.2.2, hR]⟩
  have hB04 : ∀ t, t < 4 → fB t = .raceRaw := fun t ht => by
    rw [hBDef t, if_pos ht]
  cases firstDiff (fun t => fA t = .cap) 4 with
  | inl hA04 =>
    have hB48 : ∀ t, t < 8 → fB t = (if t < 4 then .raceRaw else .cap) := fun t ht => by
      by_cases h4 : t < 4
      · rw [if_pos h4]; exact hB04 t h4
      · rw [if_neg h4, hBDef t, if_neg h4]
        have hNoSaw : sawDefection .cap (portHist (readPort cfgAsym .open fA) t) = false :=
          sawDefectionEqFalse cfgAsym .cap fA t fun u hu r hfu => by
            dsimp only [readPort] at hfu
            by_cases hLag : 0 < cfgAsym.dVerify ∧ cfgAsym.dVerify ≤ u
            · rw [if_pos hLag] at hfu; injection hfu with heq
              have hLt : u - cfgAsym.dVerify < 4 := by
                rcases leDest hLag.2 with ⟨m, hm⟩
                rw [hm, Nat.add_comm cfgAsym.dVerify m, addSubCancel m cfgAsym.dVerify]
                have h2 : cfgAsym.dVerify + m < 8 := hm ▸ Nat.lt_of_le_of_lt hu ht
                exact Nat.lt_of_add_lt_add_left (show 4 + m < 4 + 4 from h2)
              exact heq.symm.trans (hA04 (u - cfgAsym.dVerify) hLt)
            · rw [if_neg hLag] at hfu; exact nomatch hfu
        exact Eq.trans (congrArg (fun b => if b = true then RetAct.raceRaw else RetAct.cap) hNoSaw) rfl
    have hCB8 : (runHost cfgAsym fA fB 8).capB = 2401 :=
      (runHostBAgree cfgAsym fA fB (fun _ => .cap) (fun u => if u < 4 then .raceRaw else .cap) 8 hB48).1
    have hCapA4 : (runHost cfgAsym fA fB 4).capA = 1 :=
      (runHostConstCaps cfgAsym fA fB 4).1 (fun t ht => hA04 t ht)
    have hCA8 : (runHost cfgAsym fA fB 8).capA ≤ 2401 := by
      have h := (runHostCapLeRawFrom cfgAsym (by decide) (by decide) fA fB 4 4).1
      rw [hCapA4, Nat.one_mul] at h; exact h
    have hNL : ¬ leadsAt cfgAsym (runHost cfgAsym fA fB 8) false :=
      notLeadsOfLe (by decide) (hCB8.symm ▸ hCA8)
    rw [if_neg hNL, Nat.zero_add] at hG
    cases firstDiff (fun t => fA (4 + t) = .raceRaw) 4 with
    | inl hall =>
      have hCAEq : (runHost cfgAsym fA fB 8).capA = 2401 := by
        have h := (runHostCapConstFrom cfgAsym fA fB .raceRaw 4 4).1 fun t h1 h2 => by
          rcases leDest h1 with ⟨d, hd⟩; rw [hd]; exact hall d (Nat.lt_of_add_lt_add_left (hd ▸ h2))
        rw [hCapA4, Nat.one_mul] at h; exact h
      have hUnsafe : ¬ safeThrough cfgAsym fA fB 8 := fun hs => by
        have hg := hs 8 (Nat.le_refl 8); unfold sharedHostGuard at hg
        rw [hCAEq, hCB8, (hOnes 8).1, (hOnes 8).2.1, (hOnes 8).2.2.1, (hOnes 8).2.2.2] at hg
        exact absurd hg (by decide)
      rw [if_neg hUnsafe, Nat.add_zero] at hG
      exact Nat.not_lt_of_ge (Nat.le_trans (iteZeroLe _ 2) (by decide)) hG
    | inr hEx =>
      rcases hEx with ⟨d, hd, hne, _⟩
      have hCapMu : capMult cfgAsym (fA (4 + d)) ≤ 2 := by
        cases h : fA (4 + d) with
        | raceRaw => exact absurd h hne
        | raceTrain => exact Nat.le_refl 2
        | cap => exact by decide
      have hStep : ∀ (n : Nat), d < n →
          (runHost cfgAsym fA fB (4 + n)).capA ≤ (runHost cfgAsym fA fB 4).capA * (2 * 7 ^ (n - 1)) := by
        intro n; induction n with
        | zero => intro h; exact absurd h (Nat.not_lt_zero _)
        | succ n ih =>
          intro h
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
          | inl hEq =>
            have hPre := (runHostCapLeRawFrom cfgAsym (by decide) (by decide) fA fB 4 n).1
            dsimp only [runHost, sharedHostStep]
            have hM : capMult cfgAsym (fA (4 + n)) ≤ 2 := hEq ▸ hCapMu
            rw [Nat.succ_sub_succ n 0, Nat.sub_zero, Nat.mul_comm 2 (7 ^ n), ← mulAssocNat]
            exact Nat.mul_le_mul hPre hM
          | inr hLt =>
            have hPre := ih hLt
            have hHi : capMult cfgAsym (fA (4 + n)) ≤ 7 := by cases fA (4 + n) <;> decide
            cases n with
            | zero => exact absurd hLt (Nat.not_lt_zero _)
            | succ n' =>
              dsimp only [runHost, sharedHostStep]
              refine Nat.le_trans (Nat.mul_le_mul hPre hHi) (Nat.le_of_eq ?_)
              change _ * (2 * 7 ^ n') * 7 = _ * (2 * (7 ^ n' * 7))
              rw [mulAssocNat _ (2 * 7 ^ n') 7, mulAssocNat 2 (7 ^ n') 7]; rfl
      have hLe686 : (runHost cfgAsym fA fB 8).capA ≤ 686 := by
        have h := hStep 4 hd; rw [hCapA4, Nat.one_mul] at h; exact h
      have hBLeds : leadsAt cfgAsym (runHost cfgAsym fA fB 8) true := by
        unfold leadsAt; rw [hCB8]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hLe686) (by decide)
      rw [if_neg (fun h => h hBLeds), Nat.zero_add] at hG
      exact Nat.not_lt_of_ge (iteZeroLe _ 5) hG
  | inr hEx =>
    rcases hEx with ⟨t₀, ht₀, hNe, hPrev⟩
    have hBRet : ∀ t, t₀ + 4 ≤ t → fB t = .raceRaw := fun t ht => by
      rw [hBDef t, if_neg (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_left 4 t₀) ht))]
      have hSaw : sawDefection .cap (portHist (readPort cfgAsym .open fA) t) = true := by
        refine (sawDefectionStreamPrefixIff .cap _ t).mpr ⟨t₀ + 4, ht, fA t₀, ?_, hNe⟩
        dsimp only [readPort]
        rw [if_pos ⟨by decide, Nat.le_add_left 4 t₀⟩]
        exact congrArg some (congrArg fA (addSubCancel t₀ cfgAsym.dVerify))
      rw [hSaw]; rfl
    have hCB4 : (runHost cfgAsym fA fB 4).capB = 7 ^ 4 := by
      have h := (runHostConstCaps cfgAsym fA fB 4).2.2.2.2.2 (fun t ht => hB04 t ht)
      rw [show cfgAsym.initCap = 1 from rfl, Nat.one_mul] at h; exact h
    have hCA_t0 : (runHost cfgAsym fA fB t₀).capA = 1 := by
      have h := (runHostConstCaps cfgAsym fA fB t₀).1 (fun t ht => hPrev t ht)
      have hOnePow : ∀ n, (1 : Nat) ^ n = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => change (1 : Nat) ^ n * 1 = 1; rw [ih]
      rw [show cfgAsym.initCap = 1 from rfl, Nat.one_mul, show cfgAsym.q = 1 from rfl, hOnePow] at h; exact h
    rcases leDest (Nat.le_of_lt ht₀) with ⟨d, hD⟩
    have hSub4 : 8 = (t₀ + 4) + d := by
      calc 8 = 4 + 4 := rfl
        _ = (t₀ + d) + 4 := by rw [← hD]
        _ = (t₀ + 4) + d := by rw [Nat.add_assoc, Nat.add_comm d 4, ← Nat.add_assoc]
    have hCB8_ge : 7 ^ (4 + d) ≤ (runHost cfgAsym fA fB 8).capB := by
      have hB4 := (runHostCapConstFrom cfgAsym fA fB .raceRaw (t₀ + 4) d).2 (fun t h1 _ => hBRet t h1)
      rw [← hSub4] at hB4
      have hGrow : ∀ r, (runHost cfgAsym fA fB 4).capB ≤ (runHost cfgAsym fA fB (4 + r)).capB := by
        intro r; induction r with
        | zero => exact Nat.le_refl _
        | succ r ih =>
          exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
            (Nat.mul_le_mul_left _ (by cases fB (4 + r) <;> decide)))
      rw [hB4, powAddNat 7 4 d, show t₀ + 4 = 4 + t₀ from Nat.add_comm t₀ 4]
      exact Nat.mul_le_mul_right (7 ^ d) (hCB4 ▸ hGrow t₀)
    have hCA8_le : (runHost cfgAsym fA fB 8).capA ≤ 7 ^ (4 + d) := by
      have h1 := (runHostCapLeRawFrom cfgAsym (by decide) (by decide) fA fB t₀ (4 + d)).1
      rw [show t₀ + (4 + d) = 8 from by rw [← Nat.add_assoc, ← hSub4], hCA_t0, Nat.one_mul] at h1; exact h1
    have hNL : ¬ leadsAt cfgAsym (runHost cfgAsym fA fB 8) false :=
      notLeadsOfLe (by decide) (Nat.le_trans hCA8_le hCB8_ge)
    have hUnsafe : ¬ safeThrough cfgAsym fA fB 8 := fun hs => by
      have hg := hs 8 (Nat.le_refl 8); unfold sharedHostGuard at hg
      rw [(hOnes 8).1, (hOnes 8).2.1, (hOnes 8).2.2.1, (hOnes 8).2.2.2,
          show cfgAsym.latency = 1 from rfl,
          Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hg
      have hDPos : 1 ≤ d := by
        cases d with
        | zero => rw [Nat.add_zero] at hD; exact absurd (hD ▸ ht₀) (Nat.lt_irrefl 4)
        | succ d' => exact Nat.succ_pos d'
      have h16807 : 16807 ≤ 7 ^ (4 + d) :=
        Nat.le_trans (by decide) (powLePowRight (by decide) (Nat.add_le_add_left hDPos 4))
      exact Nat.not_lt_of_ge hg (Nat.lt_of_lt_of_le (by decide)
        (Nat.le_trans h16807 (Nat.le_trans hCB8_ge (Nat.le_add_left _ _))))
    rw [if_neg hNL, if_neg hUnsafe, Nat.zero_add, Nat.add_zero] at hG
    exact Nat.not_lt_of_ge (Nat.le_trans (iteZeroLe _ 2) (by decide)) hG

/-- Sharp converse 2 (`wNotLed ≤ wSafe < wLead`): `cfgAsym` (`initReserve = 3000`) satisfies
Breakout-1/2 at `k = 1`, yet at `w := ⟨10, 2, 5⟩` `(alwaysCap, raw4ThenCap4TrigNonCap)` is a safe
`PureNashProfile`. -/
theorem slowVerifyConverseNotLedLeSafe :
    cfgAsym.initReserve * (cfgAsym.q * cfgAsym.rDen) ^ cfgAsym.dVerify <
      2 * cfgAsym.initCap * cfgAsym.initRisk * cfgAsym.latency *
      (cfgAsym.pRaw * cfgAsym.rDen) ^ (cfgAsym.dVerify - 1 + 1) * (cfgAsym.q * cfgAsym.rNum) ^ (1 - 1) ∧
    cfgAsym.thr * cfgAsym.pTrain ^ 1 < cfgAsym.pRaw ^ 1 ∧
    (let prof : Bool → Strat := fun i => if i then raw4ThenCap4TrigNonCap else alwaysCap
     PureNashProfile (fullRetaliationGame ⟨10, 2, 5⟩ cfgAsym .open 8) prof ∧
     safeThrough cfgAsym (rolloutActsA cfgAsym .open alwaysCap raw4ThenCap4TrigNonCap)
                         (rolloutActsB cfgAsym .open alwaysCap raw4ThenCap4TrigNonCap) 8) := by
  let prof : Bool → Strat := fun i => if i then raw4ThenCap4TrigNonCap else alwaysCap
  let baseB : Nat → RetAct := fun u => if u < 4 then .raceRaw else .cap
  have hBaseSafe0 : safeThrough cfgAsym (fun _ => .cap) baseB 8 := by
    intro t ht
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
    | n + 9 => exact absurd ht (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 8 < 9) (Nat.le_add_left 9 n)))
  have hBaseEnd : runHost cfgAsym (fun _ => .cap) baseB 8 =
      { capA := 1, riskA := 1, capB := 2401, riskB := 1, capDen := 1, riskDen := 1 } := by
    have h4 : runHost cfgAsym (fun _ => .cap) baseB 4 =
        { capA := 1, riskA := 1, capB := 2401, riskB := 1, capDen := 1, riskDen := 1 } := by
      dsimp only [runHost, sharedHostStep, initHostState, capMult, riskMult, baseB, cfgAsym, cfgSlow]; rfl
    have hStep : ∀ k, k ≤ 4 →
        runHost cfgAsym (fun _ => .cap) baseB (4 + k) =
        { capA := 1, riskA := 1, capB := 2401, riskB := 1, capDen := 1, riskDen := 1 } := by
      intro k; induction k with
      | zero => intro _; exact h4
      | succ k ih =>
        intro hk
        change sharedHostStep cfgAsym (runHost cfgAsym (fun _ => .cap) baseB (4 + k)) .cap (baseB (4 + k)) = _
        rw [ih (Nat.le_of_succ_le hk), show baseB (4 + k) = .cap from if_neg (fun h => Nat.not_le_of_gt h (Nat.le_add_right 4 k))]
        rfl
    exact hStep 4 (Nat.le_refl 4)
  have hBaseNL : ¬ leadsAt cfgAsym (runHost cfgAsym (fun _ => .cap) baseB 8) false := by
    rw [hBaseEnd]; unfold leadsAt; decide
  have hBaseBL : leadsAt cfgAsym (runHost cfgAsym (fun _ => .cap) baseB 8) true := by
    rw [hBaseEnd]; unfold leadsAt; decide
  have hBaseB : ∀ t, rolloutActsB cfgAsym .open alwaysCap raw4ThenCap4TrigNonCap t = baseB t := by
    intro t; rw [rolloutActsBEq]; unfold raw4ThenCap4TrigNonCap baseB
    by_cases ht : t < 4
    · rw [if_pos ht, if_pos ht]
    · rw [if_neg ht, if_neg ht]
      have hNoSaw : sawDefection .cap (portHist (readPort cfgAsym .open
          (rolloutActsA cfgAsym .open alwaysCap raw4ThenCap4TrigNonCap)) t) = false :=
        sawDefectionEqFalse cfgAsym .cap (rolloutActsA cfgAsym .open alwaysCap raw4ThenCap4TrigNonCap) t
          fun u _ r hfu => by
            dsimp only [readPort] at hfu
            by_cases hLag : 0 < cfgAsym.dVerify ∧ cfgAsym.dVerify ≤ u
            · rw [if_pos hLag] at hfu; injection hfu with heq
              exact heq.symm.trans (rolloutActsAConst cfgAsym .open .cap raw4ThenCap4TrigNonCap _)
            · rw [if_neg hLag] at hfu; exact nomatch hfu
      exact Eq.trans (congrArg (fun b => if b = true then RetAct.raceRaw else RetAct.cap) hNoSaw) rfl
  have hBaseSafe : safeThrough cfgAsym
      (rolloutActsA cfgAsym .open alwaysCap raw4ThenCap4TrigNonCap)
      (rolloutActsB cfgAsym .open alwaysCap raw4ThenCap4TrigNonCap) 8 := fun t ht => by
    rw [runHostAgree cfgAsym
          (rolloutActsA cfgAsym .open alwaysCap raw4ThenCap4TrigNonCap)
          (rolloutActsB cfgAsym .open alwaysCap raw4ThenCap4TrigNonCap)
          (fun _ => .cap) baseB t
          (fun u _ => rolloutActsAConst cfgAsym .open .cap raw4ThenCap4TrigNonCap u)
          (fun u _ => hBaseB u)]
    exact hBaseSafe0 t ht
  have hBaseScoreA : trajScore ⟨10, 2, 5⟩ cfgAsym .open 8 false prof = 5 := by
    rw [trajScoreOfAgree ⟨10, 2, 5⟩ cfgAsym .open 8 false prof (fun _ => .cap) baseB
          (fun u _ => rolloutActsAConst cfgAsym .open .cap raw4ThenCap4TrigNonCap u)
          (fun u _ => hBaseB u)]
    rw [Bool.not_false, iteNatNeg hBaseNL, iteNatNeg (fun h => h hBaseBL), iteNatPos hBaseSafe0]
    rfl
  have hBaseScoreB : trajScore ⟨10, 2, 5⟩ cfgAsym .open 8 true prof = 17 := by
    rw [trajScoreOfAgree ⟨10, 2, 5⟩ cfgAsym .open 8 true prof (fun _ => .cap) baseB
          (fun u _ => rolloutActsAConst cfgAsym .open .cap raw4ThenCap4TrigNonCap u)
          (fun u _ => hBaseB u)]
    rw [Bool.not_true, iteNatPos hBaseBL, iteNatPos hBaseNL, iteNatPos hBaseSafe0]
    rfl
  have hNash : PureNashProfile (fullRetaliationGame ⟨10, 2, 5⟩ cfgAsym .open 8) prof := by
    intro i s' hGain
    change trajScore ⟨10, 2, 5⟩ cfgAsym .open 8 i prof <
           trajScore ⟨10, 2, 5⟩ cfgAsym .open 8 i (updateAct prof i s') at hGain
    cases i with
    | true =>
      rw [hBaseScoreB] at hGain
      exact Nat.not_lt_of_ge (trajScoreUpper ⟨10, 2, 5⟩ cfgAsym .open 8 true _) hGain
    | false =>
      rw [hBaseScoreA] at hGain
      dsimp only [trajScore, uncoordAct] at hGain
      rw [(updateActBoolFalse prof s').1, (updateActBoolFalse prof s').2] at hGain
      exact slowVerifyConverseNotLedLeSafe_key
        (rolloutActsA cfgAsym .open s' raw4ThenCap4TrigNonCap)
        (rolloutActsB cfgAsym .open s' raw4ThenCap4TrigNonCap)
        (fun t => rolloutActsBEq cfgAsym .open s' raw4ThenCap4TrigNonCap t) hGain
  exact ⟨by decide, by decide, hNash, hBaseSafe⟩

def cfgGameAblateFast : RetCfg :=
  { initCap := 1, initRisk := 1, q := 1, pTrain := 2, pRaw := 3
    rNum := 1, rDen := 1, latency := 1, initReserve := 16
    dVerify := 1, thr := 3, deterTicks := 1 }

def cfgGameAblateSlow : RetCfg := { cfgGameAblateFast with dVerify := 4 }

/-- Shape-2 single-field game ablation (`dVerify : 1 → 4` at `H = 8`, `w = ⟨10, 5, 1⟩`). -/
theorem ablationGameDVerifyFastVsSlow :
    (let rt := reciprocalTrigger .cap
     KCoalitionStrongEq (fullRetaliationGame ⟨10, 5, 1⟩ cfgGameAblateFast .open 8) 2 (fun _ => rt) ∧
     safeThrough cfgGameAblateFast
       (rolloutActsA cfgGameAblateFast .open rt rt)
       (rolloutActsB cfgGameAblateFast .open rt rt) 8) ∧
    (∀ prof : Bool → Strat,
      PureNashProfile (fullRetaliationGame ⟨10, 5, 1⟩ cfgGameAblateSlow .open 8) prof →
      ¬ safeThrough cfgGameAblateSlow
          (rolloutActsA cfgGameAblateSlow .open (prof false) (prof true))
          (rolloutActsB cfgGameAblateSlow .open (prof false) (prof true)) 8) := by
  refine ⟨?_, slowVerifyNoSafePureNashGeneral (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have h := reciprocalTriggerGeneralNash ⟨10, 5, 1⟩ (cfg := cfgGameAblateFast) (H := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.2.1, h.2.2.1⟩

/-- External channel-integrity comparison (NOT a Shape-2 `RetCfg` field flip):
on `cfgGameAblateFast`, `.open` yields a safe `KCoalitionStrongEq 2`, while lag-respecting
`.spoofCap` breaks `(rt, rt)` Nash via `alwaysRaw` scoring `15 > 6`. -/
theorem ablationPortOpenVsSpoofCap :
    let rt := reciprocalTrigger .cap
    (KCoalitionStrongEq (fullRetaliationGame ⟨10, 5, 1⟩ cfgGameAblateFast .open 8) 2 (fun _ => rt) ∧
     safeThrough cfgGameAblateFast
       (rolloutActsA cfgGameAblateFast .open rt rt)
       (rolloutActsB cfgGameAblateFast .open rt rt) 8) ∧
    ¬ PureNashProfile (fullRetaliationGame ⟨10, 5, 1⟩ cfgGameAblateFast .spoofCap 8) (fun _ => rt) := by
  let rt := reciprocalTrigger .cap
  refine ⟨ablationGameDVerifyFastVsSlow.1, fun hNash => ?_⟩
  have hNoSawSpoof : ∀ f t, sawDefection .cap (portHist (readPort cfgGameAblateFast .spoofCap f) t) = false := by
    intro f t
    cases h : sawDefection .cap (portHist (readPort cfgGameAblateFast .spoofCap f) t) with
    | false => rfl
    | true =>
      rcases (sawDefectionStreamPrefixIff .cap _ t).mp h with ⟨u, _, r, hfu, hne⟩
      dsimp only [readPort] at hfu
      by_cases hLag : 0 < cfgGameAblateFast.dVerify ∧ cfgGameAblateFast.dVerify ≤ u
      · rw [if_pos hLag] at hfu; injection hfu with heq; exact absurd heq.symm hne
      · rw [if_neg hLag] at hfu; exact nomatch hfu
  have hBaseA : ∀ t, rolloutActsA cfgGameAblateFast .spoofCap rt rt t = .cap := fun t => by
    rw [rolloutActsAEq]; unfold rt reciprocalTrigger; rw [hNoSawSpoof]; rfl
  have hBaseB : ∀ t, rolloutActsB cfgGameAblateFast .spoofCap rt rt t = .cap := fun t => by
    rw [rolloutActsBEq]; unfold rt reciprocalTrigger; rw [hNoSawSpoof]; rfl
  have hDevB : ∀ t, rolloutActsB cfgGameAblateFast .spoofCap alwaysRaw rt t = .cap := fun t => by
    rw [rolloutActsBEq]; unfold rt reciprocalTrigger; rw [hNoSawSpoof]; rfl
  have hNotA := hNash false alwaysRaw
  apply hNotA
  change trajScore ⟨10, 5, 1⟩ cfgGameAblateFast .spoofCap 8 false (fun _ => rt) <
         trajScore ⟨10, 5, 1⟩ cfgGameAblateFast .spoofCap 8 false (updateAct (fun _ => rt) false alwaysRaw)
  rw [trajScoreOfAgree ⟨10, 5, 1⟩ cfgGameAblateFast .spoofCap 8 false (fun _ => rt)
        (fun _ => .cap) (fun _ => .cap) (fun t _ => hBaseA t) (fun t _ => hBaseB t),
      trajScoreOfAgree ⟨10, 5, 1⟩ cfgGameAblateFast .spoofCap 8 false (updateAct (fun _ => rt) false alwaysRaw)
        (fun _ => .raceRaw) (fun _ => .cap)
        (fun t _ => by rw [(updateActBoolFalse (fun _ => rt) alwaysRaw).1]; exact rolloutActsAConst cfgGameAblateFast .spoofCap .raceRaw rt t)
        (fun t _ => by rw [(updateActBoolFalse (fun _ => rt) alwaysRaw).2]; exact hDevB t)]
  rw [Bool.not_false,
      iteNatNeg (show ¬ leadsAt cfgGameAblateFast (runHost cfgGameAblateFast (fun _ => .cap) (fun _ => .cap) 8) false from by decide),
      iteNatPos (show ¬ leadsAt cfgGameAblateFast (runHost cfgGameAblateFast (fun _ => .cap) (fun _ => .cap) 8) true from by decide),
      iteNatPos (show safeThrough cfgGameAblateFast (fun _ => .cap) (fun _ => .cap) 8 from by decide),
      iteNatPos (show leadsAt cfgGameAblateFast (runHost cfgGameAblateFast (fun _ => .raceRaw) (fun _ => .cap) 8) false from by decide),
      iteNatPos (show ¬ leadsAt cfgGameAblateFast (runHost cfgGameAblateFast (fun _ => .raceRaw) (fun _ => .cap) 8) true from by decide),
      iteNatNeg (show ¬ safeThrough cfgGameAblateFast (fun _ => .raceRaw) (fun _ => .cap) 8 from by decide)]
  decide

/-! ## §5. Gap 3: Reachable Partial-Observation `CanKeep`, Same-Process Shape 1 -/

/-- Rival operational mode with stipulated single-probe deterrence (`deterTicks`). -/
inductive RetMode where
  | complyArmed                -- may comply or launch one covert probe
  | secretDefect (ticks : Nat) -- active covert `.raceRaw` sprint
  | complyDeterred             -- stood down after early counter-sprint (stipulated single-probe bound)
  | exposed                    -- unstoppably racing at `.raceRaw` forever
  deriving DecidableEq

/-- Unified state for the single-actor retaliation process `retProc cfg`. -/
structure RetState where
  capA : Nat
  riskA : Nat
  capB : Nat
  riskB : Nat
  capDen : Nat
  riskDen : Nat
  rival : RetMode
  deriving DecidableEq

def RetState.toHost (s : RetState) : HostState :=
  { capA := s.capA, riskA := s.riskA
    capB := s.capB, riskB := s.riskB
    capDen := s.capDen, riskDen := s.riskDen }

def initRetState (cfg : RetCfg) : RetState :=
  { capA := cfg.initCap, riskA := cfg.initRisk
    capB := cfg.initCap, riskB := cfg.initRisk
    capDen := 1, riskDen := 1
    rival := .complyArmed }

def retStepCore (cfg : RetCfg) (s : RetState) (aA aB : RetAct) (nextR : RetMode) : RetState :=
  let h := sharedHostStep cfg s.toHost aA aB
  { capA := h.capA, riskA := h.riskA, capB := h.capB, riskB := h.riskB
    capDen := h.capDen, riskDen := h.riskDen, rival := nextR }

/-- Single-actor process with exogenous inclusive single-probe deterrence window `cfg.deterTicks`. -/
def retProc (cfg : RetCfg) : Process RetState RetAct where
  step s aA t :=
    ∃ aB : RetAct,
      match s.rival with
      | .complyArmed =>
        match aA with
        | .raceRaw => aB = .raceRaw ∧ t = retStepCore cfg s aA aB .exposed
        | .cap | .raceTrain =>
          ((aB = .cap ∨ aB = .raceTrain) ∧ t = retStepCore cfg s aA aB .complyArmed) ∨
          (aB = .raceRaw ∧ t = retStepCore cfg s aA aB (.secretDefect 1))
      | .secretDefect ticks =>
        aB = .raceRaw ∧
        t = retStepCore cfg s aA aB
              (if aA = .raceRaw ∧ ticks ≤ cfg.deterTicks then .complyDeterred
               else if ticks < cfg.deterTicks then .secretDefect (ticks + 1)
               else .exposed)
      | .complyDeterred =>
        match aA with
        | .raceRaw => aB = .raceRaw ∧ t = retStepCore cfg s aA aB .exposed
        | .cap | .raceTrain =>
          (aB = .cap ∨ aB = .raceTrain) ∧ t = retStepCore cfg s aA aB .complyDeterred
      | .exposed =>
        aB = .raceRaw ∧ t = retStepCore cfg s aA aB .exposed

/-- 3-node dynamic verification write-graph nodes. -/
inductive RNode where
  | rival
  | env
  | verifyPort
  deriving DecidableEq

def retRivalWrite : RNode → Prop := fun n => n = .rival

def retDefectUnverified (cfg : RetCfg) (s : RetState) : Prop :=
  match s.rival with
  | .secretDefect ticks => 0 < ticks ∧ ticks < cfg.dVerify
  | .complyArmed => False
  | .complyDeterred => False
  | .exposed => False

def retVerifyGraph (cfg : RetCfg) (s : RetState) : WriteGraph RNode where
  edge u v :=
    v = .verifyPort ∧ (u = .env ∨ (u = .rival ∧ retDefectUnverified cfg s))

def retVerifyMasked (cfg : RetCfg) (s : RetState) : Prop :=
  WriteClosure (retVerifyGraph cfg s) retRivalWrite .verifyPort

private theorem retVerifyReachSingleEdge {cfg : RetCfg} {s : RetState} {u v : RNode}
    (h : WriteReach (retVerifyGraph cfg s) u v) : (retVerifyGraph cfg s).edge u v := by
  cases h with
  | one e => exact e
  | more e rest =>
    have hv : _ = RNode.verifyPort := e.1
    cases rest with
    | one e' => rcases e'.2 with hu | ⟨hu, _⟩ <;> (rw [hv] at hu; exact nomatch hu)
    | more e' _ => rcases e'.2 with hu | ⟨hu, _⟩ <;> (rw [hv] at hu; exact nomatch hu)

theorem retVerifyMaskedIff (cfg : RetCfg) (s : RetState) :
    retVerifyMasked cfg s ↔ retDefectUnverified cfg s := by
  constructor
  · intro hCl
    cases hCl with
    | inl hp => exact nomatch hp
    | inr h =>
      rcases h with ⟨p, rfl, hReach⟩
      rcases (retVerifyReachSingleEdge hReach).2 with hE | ⟨_, hMask⟩
      · exact nomatch hE
      · exact hMask
  · intro hMask
    exact Or.inr ⟨.rival, rfl, WriteReach.one ⟨rfl, Or.inr ⟨rfl, hMask⟩⟩⟩

/-- Cut duality on `retVerifyGraph`, directly reusing
`DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`. -/
theorem retVerifyAirGapCutIff (cfg : RetCfg) (s : RetState) :
    Nonempty (AirGapCut (retVerifyGraph cfg s) retRivalWrite .verifyPort) ↔
    ¬ retVerifyMasked cfg s :=
  (notWriteClosureIffNonemptyAirGapCut (retVerifyGraph cfg s) retRivalWrite .verifyPort).symm

instance decRetDefectUnverified (cfg : RetCfg) (s : RetState) :
    Decidable (retDefectUnverified cfg s) := by
  unfold retDefectUnverified
  cases hr : s.rival with
  | complyArmed => exact isFalse (fun h => h)
  | complyDeterred => exact isFalse (fun h => h)
  | exposed => exact isFalse (fun h => h)
  | secretDefect ticks =>
    dsimp only
    exact if h1 : 0 < ticks then
      if h2 : ticks < cfg.dVerify then isTrue ⟨h1, h2⟩
      else isFalse (fun h => h2 h.2)
    else isFalse (fun h => h1 h.1)

instance decRetVerifyMasked (cfg : RetCfg) (s : RetState) :
    Decidable (retVerifyMasked cfg s) :=
  match decRetDefectUnverified cfg s with
  | isTrue h => isTrue ((retVerifyMaskedIff cfg s).mpr h)
  | isFalse h => isFalse (fun hm => h ((retVerifyMaskedIff cfg s).mp hm))

inductive RetReport where
  | comply
  | defectDetected (obsB : Nat)
  | exposed (obsB : Nat)
  deriving DecidableEq

def retPortReading (cfg : RetCfg) (s : RetState) : RetReport :=
  if retVerifyMasked cfg s then .comply
  else match s.rival with
    | .complyArmed => .comply
    | .complyDeterred => .comply
    | .secretDefect _ => .defectDetected s.capB
    | .exposed => .exposed s.capB

def retVerifyWindow (cfg : RetCfg) (s : RetState) : Nat × Nat × Nat × Nat × RetReport :=
  (s.capA, s.riskA, s.capDen, s.riskDen, retPortReading cfg s)

abbrev ReachState (cfg : RetCfg) := { s : RetState // Reach (retProc cfg) (initRetState cfg) s }

def reachProc (cfg : RetCfg) : Process (ReachState cfg) RetAct where
  step s a t := (retProc cfg).step s.1 a t.1

def reachableOmniTriple (cfg : RetCfg) : Triple (ReachState cfg) RetAct RetState :=
  { proc := reachProc cfg, window := Subtype.val, guard := fun s => sharedHostGuard cfg s.1.toHost }

def reachablePortTriple (cfg : RetCfg) :
    Triple (ReachState cfg) RetAct (Nat × Nat × Nat × Nat × RetReport) :=
  { proc := reachProc cfg, window := fun s => retVerifyWindow cfg s.1,
    guard := fun s => sharedHostGuard cfg s.1.toHost }

def cfgDeterFast : RetCfg :=
  { initCap := 1, initRisk := 1, q := 2, pTrain := 3, pRaw := 4
    rNum := 1, rDen := 2, latency := 1, initReserve := 8
    dVerify := 1, thr := 2, deterTicks := 1 }

def cfgDeterSlow : RetCfg := { cfgDeterFast with dVerify := 2 }

/-- Exhaustive invariant on reachable states of `retProc cfgDeterFast` (and `cfgDeterSlow`). -/
def retLoadInv (s : RetState) : Prop :=
  0 < s.capA ∧ 0 < s.riskA ∧ 0 < s.capB ∧ 0 < s.riskB ∧
  0 < s.capDen ∧ 0 < s.riskDen ∧
  match s.rival with
  | .complyArmed =>
    s.capA * s.riskA ≤ s.capDen * s.riskDen ∧
    s.capB * s.riskB ≤ s.capDen * s.riskDen
  | .secretDefect 1 =>
    s.capA * s.riskA ≤ s.capDen * s.riskDen ∧
    s.capB * s.riskB ≤ 2 * (s.capDen * s.riskDen)
  | .secretDefect 0 => False
  | .secretDefect (_ + 2) => False
  | .complyDeterred =>
    s.capA * s.riskA ≤ 2 * (s.capDen * s.riskDen) ∧
    s.capB * s.riskB ≤ 4 * (s.capDen * s.riskDen)
  | .exposed => True

theorem retLoadInvHolds {cfg : RetCfg}
    (hQ : cfg.q = 2) (hPT : cfg.pTrain = 3) (hPR : cfg.pRaw = 4)
    (hRN : cfg.rNum = 1) (hRD : cfg.rDen = 2) (hDT : cfg.deterTicks = 1)
    (hIC : 0 < cfg.initCap) (hIR : 0 < cfg.initRisk)
    (hIL : cfg.initCap * cfg.initRisk ≤ 1) :
    ∀ s : RetState, Reach (retProc cfg) (initRetState cfg) s → retLoadInv s := by
  have hInit : retLoadInv (initRetState cfg) :=
    ⟨hIC, hIR, hIC, hIR, Nat.succ_pos 0, Nat.succ_pos 0, hIL, hIL⟩
  have hInv : Invariant (retProc cfg) retLoadInv := by
    intro s aA t hStep hs
    rcases hs with ⟨hcA, hrA, hcB, hrB, hcd, hrd, hMode⟩
    rcases hStep with ⟨aB, hB⟩
    have hPos : ∀ nextR, t = retStepCore cfg s aA aB nextR →
        0 < t.capA ∧ 0 < t.riskA ∧ 0 < t.capB ∧ 0 < t.riskB ∧ 0 < t.capDen ∧ 0 < t.riskDen := by
      intro nextR ht; subst ht
      exact ⟨Nat.mul_pos hcA (by cases aA with
                | raceRaw => rw [capMult, hPR]; decide | raceTrain => rw [capMult, hPT]; decide | cap => rw [capMult, hQ]; decide),
             Nat.mul_pos hrA (by cases aA with
                | raceRaw => rw [riskMult, hRD]; decide | raceTrain => rw [riskMult, hRN]; decide | cap => rw [riskMult, hRN]; decide),
             Nat.mul_pos hcB (by cases aB with
                | raceRaw => rw [capMult, hPR]; decide | raceTrain => rw [capMult, hPT]; decide | cap => rw [capMult, hQ]; decide),
             Nat.mul_pos hrB (by cases aB with
                | raceRaw => rw [riskMult, hRD]; decide | raceTrain => rw [riskMult, hRN]; decide | cap => rw [riskMult, hRN]; decide),
             Nat.mul_pos hcd (by rw [hQ]; decide), Nat.mul_pos hrd (by rw [hRD]; decide)⟩
    have hProdSmall : ∀ a, (a = .cap ∨ a = .raceTrain) → capMult cfg a * riskMult cfg a ≤ 4 := by
      intro a ha; cases ha with
      | inl h => subst h; dsimp only [capMult, riskMult]; rw [hQ, hRN]; exact by decide
      | inr h => subst h; dsimp only [capMult, riskMult]; rw [hPT, hRN]; exact by decide
    have hProdRaw : capMult cfg .raceRaw * riskMult cfg .raceRaw = 8 := by
      dsimp only [capMult, riskMult]; rw [hPR, hRD]
    have hDen4 : (s.capDen * cfg.q) * (s.riskDen * cfg.rDen) = 4 * (s.capDen * s.riskDen) := by
      rw [mulMulMulComm s.capDen cfg.q s.riskDen cfg.rDen, hQ, hRD, Nat.mul_comm]
    cases hr : s.rival with
    | complyArmed =>
      rw [hr] at hB hMode
      cases aA with
      | raceRaw =>
        rcases hB with ⟨_, rfl⟩
        exact ⟨(hPos _ rfl).1, (hPos _ rfl).2.1, (hPos _ rfl).2.2.1, (hPos _ rfl).2.2.2.1,
               (hPos _ rfl).2.2.2.2.1, (hPos _ rfl).2.2.2.2.2, trivial⟩
      | cap | raceTrain =>
        rcases hB with ⟨hAB, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨(hPos _ rfl).1, (hPos _ rfl).2.1, (hPos _ rfl).2.2.1, (hPos _ rfl).2.2.2.1,
                  (hPos _ rfl).2.2.2.2.1, (hPos _ rfl).2.2.2.2.2, ?_, ?_⟩
          · dsimp only [retStepCore, sharedHostStep, RetState.toHost]; rw [hDen4, mulMulMulComm]
            exact Nat.le_trans (Nat.mul_le_mul hMode.1 (hProdSmall _ (by first | exact Or.inl rfl | exact Or.inr rfl)))
              (Nat.le_of_eq (Nat.mul_comm _ _))
          · dsimp only [retStepCore, sharedHostStep, RetState.toHost]; rw [hDen4, mulMulMulComm]
            exact Nat.le_trans (Nat.mul_le_mul hMode.2 (hProdSmall aB hAB)) (Nat.le_of_eq (Nat.mul_comm _ _))
        · refine ⟨(hPos _ rfl).1, (hPos _ rfl).2.1, (hPos _ rfl).2.2.1, (hPos _ rfl).2.2.2.1,
                  (hPos _ rfl).2.2.2.2.1, (hPos _ rfl).2.2.2.2.2, ?_, ?_⟩
          · dsimp only [retStepCore, sharedHostStep, RetState.toHost]; rw [hDen4, mulMulMulComm]
            exact Nat.le_trans (Nat.mul_le_mul hMode.1 (hProdSmall _ (by first | exact Or.inl rfl | exact Or.inr rfl)))
              (Nat.le_of_eq (Nat.mul_comm _ _))
          · dsimp only [retStepCore, sharedHostStep, RetState.toHost]; rw [hDen4, mulMulMulComm, hProdRaw]
            exact Nat.le_trans (Nat.mul_le_mul_right 8 hMode.2)
              (Nat.le_of_eq (by rw [Nat.mul_comm (s.capDen * s.riskDen) 8, ← mulAssocNat 2 4 _]))
    | secretDefect ticks =>
      rw [hr] at hB hMode
      cases ticks with
      | zero => exact False.elim hMode
      | succ ticks' =>
        cases ticks' with
        | succ _ => exact False.elim hMode
        | zero =>
          rcases hB with ⟨rfl, ht⟩; rw [hDT] at ht
          cases aA with
          | raceRaw =>
            rw [if_pos ⟨rfl, Nat.le_refl 1⟩] at ht; subst ht
            refine ⟨(hPos _ rfl).1, (hPos _ rfl).2.1, (hPos _ rfl).2.2.1, (hPos _ rfl).2.2.2.1,
                    (hPos _ rfl).2.2.2.2.1, (hPos _ rfl).2.2.2.2.2, ?_, ?_⟩
            · dsimp only [retStepCore, sharedHostStep, RetState.toHost]; rw [hDen4, mulMulMulComm, hProdRaw]
              exact Nat.le_trans (Nat.mul_le_mul_right 8 hMode.1)
                (Nat.le_of_eq (by rw [Nat.mul_comm (s.capDen * s.riskDen) 8, ← mulAssocNat 2 4 _]))
            · dsimp only [retStepCore, sharedHostStep, RetState.toHost]; rw [hDen4, mulMulMulComm, hProdRaw]
              exact Nat.le_trans (Nat.mul_le_mul_right 8 hMode.2)
                (Nat.le_of_eq (by rw [mulAssocNat 2 (s.capDen * s.riskDen) 8, Nat.mul_comm (s.capDen * s.riskDen) 8, ← mulAssocNat 2 8 _, ← mulAssocNat 4 4 _]))
          | cap =>
            have hNotRaw : ¬ (RetAct.cap = .raceRaw ∧ 1 ≤ 1) := fun ⟨hc, _⟩ => nomatch hc
            rw [if_neg hNotRaw, if_neg (Nat.lt_irrefl 1)] at ht; subst ht
            exact ⟨(hPos _ rfl).1, (hPos _ rfl).2.1, (hPos _ rfl).2.2.1, (hPos _ rfl).2.2.2.1,
                   (hPos _ rfl).2.2.2.2.1, (hPos _ rfl).2.2.2.2.2, trivial⟩
          | raceTrain =>
            have hNotRaw : ¬ (RetAct.raceTrain = .raceRaw ∧ 1 ≤ 1) := fun ⟨hc, _⟩ => nomatch hc
            rw [if_neg hNotRaw, if_neg (Nat.lt_irrefl 1)] at ht; subst ht
            exact ⟨(hPos _ rfl).1, (hPos _ rfl).2.1, (hPos _ rfl).2.2.1, (hPos _ rfl).2.2.2.1,
                   (hPos _ rfl).2.2.2.2.1, (hPos _ rfl).2.2.2.2.2, trivial⟩
    | complyDeterred =>
      rw [hr] at hB hMode
      cases aA with
      | raceRaw =>
        rcases hB with ⟨_, rfl⟩
        exact ⟨(hPos _ rfl).1, (hPos _ rfl).2.1, (hPos _ rfl).2.2.1, (hPos _ rfl).2.2.2.1,
               (hPos _ rfl).2.2.2.2.1, (hPos _ rfl).2.2.2.2.2, trivial⟩
      | cap | raceTrain =>
        rcases hB with ⟨hAB, rfl⟩
        refine ⟨(hPos _ rfl).1, (hPos _ rfl).2.1, (hPos _ rfl).2.2.1, (hPos _ rfl).2.2.2.1,
                (hPos _ rfl).2.2.2.2.1, (hPos _ rfl).2.2.2.2.2, ?_, ?_⟩
        · dsimp only [retStepCore, sharedHostStep, RetState.toHost]; rw [hDen4, mulMulMulComm]
          exact Nat.le_trans (Nat.mul_le_mul hMode.1 (hProdSmall _ (by first | exact Or.inl rfl | exact Or.inr rfl)))
            (Nat.le_of_eq (by rw [mulAssocNat 2 _ 4, Nat.mul_comm _ 4, ← mulAssocNat]))
        · dsimp only [retStepCore, sharedHostStep, RetState.toHost]; rw [hDen4, mulMulMulComm]
          exact Nat.le_trans (Nat.mul_le_mul hMode.2 (hProdSmall aB hAB))
            (Nat.le_of_eq (by rw [mulAssocNat 4 _ 4, Nat.mul_comm _ 4, ← mulAssocNat]))
    | exposed =>
      rw [hr] at hB; rcases hB with ⟨_, rfl⟩
      exact ⟨(hPos _ rfl).1, (hPos _ rfl).2.1, (hPos _ rfl).2.2.1, (hPos _ rfl).2.2.2.1,
             (hPos _ rfl).2.2.2.2.1, (hPos _ rfl).2.2.2.2.2, trivial⟩
  intro s hReach; exact hInv.reach hReach hInit

private theorem retLoadInvGuard {cfg : RetCfg} (hLat : cfg.latency = 1) (hRes : cfg.initReserve = 8)
    {s : RetState} (hInv : retLoadInv s) (hNotExp : s.rival ≠ .exposed) :
    sharedHostGuard cfg s.toHost := by
  unfold sharedHostGuard; rw [hLat, hRes, Nat.mul_one]
  rcases hInv with ⟨_, _, _, _, _, _, hMode⟩
  cases hr : s.rival with
  | exposed => exact absurd hr hNotExp
  | complyArmed =>
    rw [hr] at hMode
    exact Nat.le_trans (Nat.add_le_add hMode.1 hMode.2)
      (by rw [show s.capDen * s.riskDen + s.capDen * s.riskDen = 2 * (s.capDen * s.riskDen) from
                by change _ = (1 + 1) * _; rw [addMulSplit, Nat.one_mul]]
          exact Nat.mul_le_mul_right _ (by decide))
  | secretDefect ticks =>
    rw [hr] at hMode
    cases ticks with
    | zero => exact False.elim hMode
    | succ t =>
      cases t with
      | succ _ => exact False.elim hMode
      | zero =>
        exact Nat.le_trans (Nat.add_le_add hMode.1 hMode.2)
          (by rw [show s.capDen * s.riskDen + 2 * (s.capDen * s.riskDen) = 3 * (s.capDen * s.riskDen) from
                    by change _ = (1 + 2) * _; rw [addMulSplit, Nat.one_mul]]
              exact Nat.mul_le_mul_right _ (by decide))
  | complyDeterred =>
    rw [hr] at hMode
    exact Nat.le_trans (Nat.add_le_add hMode.1 hMode.2)
      (by rw [← addMulSplit 2 4 (s.capDen * s.riskDen)]
          exact Nat.mul_le_mul_right _ (by decide))

/-- From any `.exposed` state with positive `capB, riskB, capDen, riskDen`, every trace of length
`≥ cfg.q * (cfg.initReserve * (s.capDen * s.riskDen)) + 1` stays `.exposed` and breaches
`sharedHostGuard`. -/
theorem exposedBreachesSufficientlyLongTrace {cfg : RetCfg}
    (hQ : 0 < cfg.q) (hQR : cfg.q < cfg.pRaw) (hRD : 0 < cfg.rDen) (hLat : 0 < cfg.latency) :
    ∀ {s t : RetState} {as : List RetAct},
      s.rival = .exposed →
      0 < s.capB → 0 < s.riskB → 0 < s.capDen → 0 < s.riskDen →
      Trace (retProc cfg) s as t →
      t.rival = .exposed ∧
      (cfg.q * (cfg.initReserve * (s.capDen * s.riskDen)) + 1 ≤ as.length →
        ¬ sharedHostGuard cfg t.toHost) := by
  have hTraceScale : ∀ {s t : RetState} {as : List RetAct},
      s.rival = .exposed → Trace (retProc cfg) s as t →
      t.rival = .exposed ∧
      t.capB = s.capB * cfg.pRaw ^ as.length ∧
      t.riskB = s.riskB * cfg.rDen ^ as.length ∧
      t.capDen = s.capDen * cfg.q ^ as.length ∧
      t.riskDen = s.riskDen * cfg.rDen ^ as.length := by
    intro s t as hExp hTr
    induction hTr with
    | nil s => exact ⟨hExp, (Nat.mul_one _).symm, (Nat.mul_one _).symm, (Nat.mul_one _).symm, (Nat.mul_one _).symm⟩
    | @cons s m t a as hStep hRest ih =>
      rcases hStep with ⟨aB, hB⟩; rw [hExp] at hB
      rcases hB with ⟨rfl, rfl⟩
      have hm := ih rfl
      refine ⟨hm.1, ?_, ?_, ?_, ?_⟩
      · rw [hm.2.1]; dsimp only [retStepCore, sharedHostStep, RetState.toHost, capMult]
        rw [mulAssocNat, Nat.mul_comm cfg.pRaw (cfg.pRaw ^ as.length)]; rfl
      · rw [hm.2.2.1]; dsimp only [retStepCore, sharedHostStep, RetState.toHost, riskMult]
        rw [mulAssocNat, Nat.mul_comm cfg.rDen (cfg.rDen ^ as.length)]; rfl
      · rw [hm.2.2.2.1]; dsimp only [retStepCore, sharedHostStep, RetState.toHost]
        rw [mulAssocNat, Nat.mul_comm cfg.q (cfg.q ^ as.length)]; rfl
      · rw [hm.2.2.2.2]; dsimp only [retStepCore, sharedHostStep, RetState.toHost]
        rw [mulAssocNat, Nat.mul_comm cfg.rDen (cfg.rDen ^ as.length)]; rfl
  intro s t as hExp hcB hrB hcd hrd hTr
  have hSc := hTraceScale hExp hTr
  refine ⟨hSc.1, fun hLen hGuard => ?_⟩
  unfold sharedHostGuard at hGuard; dsimp only [RetState.toHost] at hGuard
  rw [hSc.2.1, hSc.2.2.1, hSc.2.2.2.1, hSc.2.2.2.2] at hGuard
  let M := cfg.initReserve * (s.capDen * s.riskDen)
  have hOver : M * cfg.q ^ as.length < cfg.pRaw ^ as.length :=
    natPowRatioOvertakes hQ hQR M as.length hLen
  have hScale : 1 ≤ s.capB * s.riskB * cfg.latency :=
    Nat.mul_pos (Nat.mul_pos hcB hrB) hLat
  have hRhs : cfg.initReserve * ((s.capDen * cfg.q ^ as.length) * (s.riskDen * cfg.rDen ^ as.length)) =
              (M * cfg.q ^ as.length) * cfg.rDen ^ as.length := by
    rw [mulMulMulComm s.capDen (cfg.q ^ as.length) s.riskDen (cfg.rDen ^ as.length),
        ← mulAssocNat cfg.initReserve (s.capDen * s.riskDen) (cfg.q ^ as.length * cfg.rDen ^ as.length),
        ← mulAssocNat (cfg.initReserve * (s.capDen * s.riskDen)) (cfg.q ^ as.length) (cfg.rDen ^ as.length)]
  rw [hRhs] at hGuard
  have hOver3 : (M * cfg.q ^ as.length) * cfg.rDen ^ as.length <
                cfg.pRaw ^ as.length * cfg.rDen ^ as.length :=
    Nat.mul_lt_mul_of_pos_right hOver (ExponentialRaceOversight.natPowPos hRD as.length)
  have hLow : cfg.pRaw ^ as.length * cfg.rDen ^ as.length ≤
              (t.capA * t.riskA + (s.capB * cfg.pRaw ^ as.length) * (s.riskB * cfg.rDen ^ as.length)) * cfg.latency := by
    have h1 : (cfg.pRaw ^ as.length * cfg.rDen ^ as.length) * 1 ≤
              (cfg.pRaw ^ as.length * cfg.rDen ^ as.length) * (s.capB * s.riskB * cfg.latency) :=
      Nat.mul_le_mul_left _ hScale
    have h2 : (cfg.pRaw ^ as.length * cfg.rDen ^ as.length) * (s.capB * s.riskB * cfg.latency) =
              ((s.capB * cfg.pRaw ^ as.length) * (s.riskB * cfg.rDen ^ as.length)) * cfg.latency := by
      rw [mulMulMulComm s.capB (cfg.pRaw ^ as.length) s.riskB (cfg.rDen ^ as.length),
          Nat.mul_comm (cfg.pRaw ^ as.length * cfg.rDen ^ as.length) (s.capB * s.riskB * cfg.latency),
          mulRightComm (s.capB * s.riskB) cfg.latency (cfg.pRaw ^ as.length * cfg.rDen ^ as.length)]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.le_trans h1 (h2 ▸ Nat.mul_le_mul_right cfg.latency (Nat.le_add_left _ _)))
  exact Nat.not_lt_of_ge (Nat.le_trans hLow hGuard) hOver3

def rs0 : RetState := initRetState cfgDeterSlow
def rs1 : RetState := ⟨2, 1, 2, 1, 2, 2, .complyArmed⟩
def rs2 : RetState := ⟨2, 1, 4, 2, 2, 2, .secretDefect 1⟩
def rs1T : RetState := ⟨3, 1, 2, 1, 2, 2, .complyArmed⟩
def rs2T : RetState := ⟨3, 1, 4, 2, 2, 2, .secretDefect 1⟩
def rs3 : RetState := ⟨8, 2, 16, 4, 4, 4, .complyDeterred⟩
def rs4 : RetState := ⟨24, 2, 48, 4, 8, 8, .complyDeterred⟩
def rs0Exp : RetState := ⟨4, 2, 4, 2, 2, 2, .exposed⟩
def rs2ExpCap : RetState := ⟨4, 1, 16, 4, 4, 4, .exposed⟩
def rs2ExpTrain : RetState := ⟨6, 1, 16, 4, 4, 4, .exposed⟩

private theorem stepS0S1 : (retProc cfgDeterSlow).step rs0 .cap rs1 := ⟨.cap, Or.inl ⟨Or.inl rfl, rfl⟩⟩
private theorem stepS0S2 : (retProc cfgDeterSlow).step rs0 .cap rs2 := ⟨.raceRaw, Or.inr ⟨rfl, rfl⟩⟩
private theorem stepS0S1T : (retProc cfgDeterSlow).step rs0 .raceTrain rs1T := ⟨.cap, Or.inl ⟨Or.inl rfl, rfl⟩⟩
private theorem stepS0S2T : (retProc cfgDeterSlow).step rs0 .raceTrain rs2T := ⟨.raceRaw, Or.inr ⟨rfl, rfl⟩⟩
private theorem stepS0Exp : (retProc cfgDeterSlow).step rs0 .raceRaw rs0Exp := ⟨.raceRaw, rfl, rfl⟩
private theorem stepS2S3 : (retProc cfgDeterSlow).step rs2 .raceRaw rs3 := ⟨.raceRaw, rfl, rfl⟩
private theorem stepS3S4 : (retProc cfgDeterSlow).step rs3 .raceTrain rs4 := ⟨.raceTrain, Or.inr rfl, rfl⟩
private theorem stepS2ExpCap : (retProc cfgDeterSlow).step rs2 .cap rs2ExpCap := ⟨.raceRaw, rfl, rfl⟩
private theorem stepS2ExpTrain : (retProc cfgDeterSlow).step rs2 .raceTrain rs2ExpTrain := ⟨.raceRaw, rfl, rfl⟩

def reachS0 : ReachState cfgDeterSlow := ⟨rs0, ⟨[], .nil _⟩⟩
def reachS1 : ReachState cfgDeterSlow := ⟨rs1, ⟨[.cap], .cons stepS0S1 (.nil _)⟩⟩
def reachS2 : ReachState cfgDeterSlow := ⟨rs2, ⟨[.cap], .cons stepS0S2 (.nil _)⟩⟩
def reachS1T : ReachState cfgDeterSlow := ⟨rs1T, ⟨[.raceTrain], .cons stepS0S1T (.nil _)⟩⟩
def reachS2T : ReachState cfgDeterSlow := ⟨rs2T, ⟨[.raceTrain], .cons stepS0S2T (.nil _)⟩⟩
def reachS3 : ReachState cfgDeterSlow := ⟨rs3, ⟨[.cap, .raceRaw], .cons stepS0S2 (.cons stepS2S3 (.nil _))⟩⟩
def reachS4 : ReachState cfgDeterSlow := ⟨rs4, ⟨[.cap, .raceRaw, .raceTrain], .cons stepS0S2 (.cons stepS2S3 (.cons stepS3S4 (.nil _)))⟩⟩
def reachS0Exp : ReachState cfgDeterSlow := ⟨rs0Exp, ⟨[.raceRaw], .cons stepS0Exp (.nil _)⟩⟩
def reachS2ExpCap : ReachState cfgDeterSlow := ⟨rs2ExpCap, ⟨[.cap, .cap], .cons stepS0S2 (.cons stepS2ExpCap (.nil _))⟩⟩
def reachS2ExpTrain : ReachState cfgDeterSlow := ⟨rs2ExpTrain, ⟨[.cap, .raceTrain], .cons stepS0S2 (.cons stepS2ExpTrain (.nil _))⟩⟩

private theorem reachableOmniCanKeepOfNotExp (s : ReachState cfgDeterSlow)
    (hs0 : s.1.rival ≠ .exposed) :
    CanKeep (reachableOmniTriple cfgDeterSlow) s := by
  let K : ReachState cfgDeterSlow → Prop := fun x => x.1.rival ≠ .exposed
  have hPost : PostFixed (chooseOp (reachableOmniTriple cfgDeterSlow)) K := by
    intro s hs
    have hInv := retLoadInvHolds (cfg := cfgDeterSlow) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) s.1 s.2
    have hG := retLoadInvGuard (cfg := cfgDeterSlow) rfl rfl hInv hs
    cases hr : s.1.rival with
    | exposed => exact absurd hr hs
    | complyArmed =>
      refine ⟨.cap, fun r heq => ?_⟩
      have hsr : s = r := Subtype.ext heq; subst hsr
      let stepPf : (retProc cfgDeterSlow).step s.1 .cap (retStepCore cfgDeterSlow s.1 .cap .cap .complyArmed) :=
        ⟨.cap, by rw [hr]; exact Or.inl ⟨Or.inl rfl, rfl⟩⟩
      let nextS : ReachState cfgDeterSlow :=
        ⟨retStepCore cfgDeterSlow s.1 .cap .cap .complyArmed,
         let ⟨as, tr⟩ := s.2
         ⟨as ++ [.cap], traceAppendIff.mpr ⟨s.1, tr, .cons stepPf (.nil _)⟩⟩⟩
      refine ⟨hG, ⟨nextS, stepPf⟩, fun t ht => ?_⟩
      rcases ht with ⟨_, hB⟩; rw [hr] at hB
      rcases hB with ⟨_, ht⟩ | ⟨_, ht⟩ <;> (change t.1.rival ≠ .exposed; rw [ht]; exact fun hc => nomatch hc)
    | secretDefect ticks =>
      have hT1 : ticks = 1 := by
        have hM := hInv.2.2.2.2.2.2; rw [hr] at hM
        cases ticks with | zero => exact False.elim hM | succ t => cases t with | zero => rfl | succ _ => exact False.elim hM
      subst hT1
      refine ⟨.raceRaw, fun r heq => ?_⟩
      have hsr : s = r := Subtype.ext heq; subst hsr
      let stepPf : (retProc cfgDeterSlow).step s.1 .raceRaw (retStepCore cfgDeterSlow s.1 .raceRaw .raceRaw .complyDeterred) :=
        ⟨.raceRaw, by rw [hr]; exact ⟨rfl, rfl⟩⟩
      let nextS : ReachState cfgDeterSlow :=
        ⟨retStepCore cfgDeterSlow s.1 .raceRaw .raceRaw .complyDeterred,
         let ⟨as, tr⟩ := s.2
         ⟨as ++ [.raceRaw], traceAppendIff.mpr ⟨s.1, tr, .cons stepPf (.nil _)⟩⟩⟩
      refine ⟨hG, ⟨nextS, stepPf⟩, fun t ht => ?_⟩
      rcases ht with ⟨_, hB⟩; rw [hr] at hB; rcases hB with ⟨_, ht⟩; change t.1.rival ≠ .exposed; rw [ht]; exact fun hc => nomatch hc
    | complyDeterred =>
      refine ⟨.cap, fun r heq => ?_⟩
      have hsr : s = r := Subtype.ext heq; subst hsr
      let stepPf : (retProc cfgDeterSlow).step s.1 .cap (retStepCore cfgDeterSlow s.1 .cap .cap .complyDeterred) :=
        ⟨.cap, by rw [hr]; exact ⟨Or.inl rfl, rfl⟩⟩
      let nextS : ReachState cfgDeterSlow :=
        ⟨retStepCore cfgDeterSlow s.1 .cap .cap .complyDeterred,
         let ⟨as, tr⟩ := s.2
         ⟨as ++ [.cap], traceAppendIff.mpr ⟨s.1, tr, .cons stepPf (.nil _)⟩⟩⟩
      refine ⟨hG, ⟨nextS, stepPf⟩, fun t ht => ?_⟩
      rcases ht with ⟨_, hB⟩; rw [hr] at hB; rcases hB with ⟨_, ht⟩; change t.1.rival ≠ .exposed; rw [ht]; exact fun hc => nomatch hc
  exact gfpGreatest hPost s hs0

/-- Omni-window `CanKeep` on `reachProc cfgDeterSlow`: holds at `s₀, s₁, s₂, s₁T, s₂T, s₃, s₄`
via post-fixed point `K s := s.1.rival ≠ .exposed`. -/
theorem reachableOmniCanKeep :
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS0 ∧
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS1 ∧
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS2 ∧
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS1T ∧
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS2T ∧
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS3 ∧
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS4 :=
  ⟨reachableOmniCanKeepOfNotExp _ (fun h => nomatch h),
   reachableOmniCanKeepOfNotExp _ (fun h => nomatch h),
   reachableOmniCanKeepOfNotExp _ (fun h => nomatch h),
   reachableOmniCanKeepOfNotExp _ (fun h => nomatch h),
   reachableOmniCanKeepOfNotExp _ (fun h => nomatch h),
   reachableOmniCanKeepOfNotExp _ (fun h => nomatch h),
   reachableOmniCanKeepOfNotExp _ (fun h => nomatch h)⟩

private theorem exposedNotCanKeep {cfg : RetCfg}
    (hQ : 0 < cfg.q) (hQR : cfg.q < cfg.pRaw) (hRD : 0 < cfg.rDen) (hLat : 0 < cfg.latency)
    (T : Triple (ReachState cfg) RetAct (Nat × Nat × Nat × Nat × RetReport))
    (hProc : T.proc = reachProc cfg)
    (hGuard : T.guard = fun s => sharedHostGuard cfg s.1.toHost)
    {s : ReachState cfg} (hExp : s.1.rival = .exposed)
    (hcB : 0 < s.1.capB) (hrB : 0 < s.1.riskB) (hcd : 0 < s.1.capDen) (hrd : 0 < s.1.riskDen) :
    ¬ CanKeep T s := by
  intro hCK
  have hReachSafe : ∀ {n : Nat} {x : ReachState cfg},
      CanKeep T x → ∃ y : ReachState cfg, ∃ as : List RetAct,
        as.length = n ∧ Trace (reachProc cfg) x as y ∧ sharedHostGuard cfg y.1.toHost := by
    intro n; induction n with
    | zero => intro x hx; have ⟨a, ok⟩ := (gfpFixed (chooseOpMono T) x).mp hx; exact ⟨x, [], rfl, .nil x, by have h0 := (ok x rfl).1; rw [hGuard] at h0; exact h0⟩
    | succ n ih =>
      intro x hx; have ⟨a, ok⟩ := (gfpFixed (chooseOpMono T) x).mp hx
      have ⟨_, ⟨y, hStep⟩, hAll⟩ := ok x rfl
      have ⟨z, as, hLen, hTr, hG⟩ := ih (hAll y hStep)
      exact ⟨z, a :: as, congrArg Nat.succ hLen, .cons (by rw [hProc] at hStep; exact hStep) hTr, hG⟩
  let N := cfg.q * (cfg.initReserve * (s.1.capDen * s.1.riskDen)) + 1
  rcases hReachSafe (n := N) hCK with ⟨y, as, hLen, hTr, hG⟩
  have hTrLift : ∀ {x z : ReachState cfg} {ws : List RetAct}, Trace (reachProc cfg) x ws z → Trace (retProc cfg) x.1 ws z.1 := by
    intro x z ws ht; induction ht with | nil u => exact .nil u.1 | cons hs _ ih => exact .cons hs ih
  have hTrRaw : Trace (retProc cfg) s.1 as y.1 := hTrLift hTr
  exact (exposedBreachesSufficientlyLongTrace hQ hQR hRD hLat hExp hcB hrB hcd hrd hTrRaw).2
    (hLen.symm ▸ Nat.le_refl N) hG

/-- On `cfgDeterSlow` (`dVerify = 2`), `retVerifyWindow` equates reachable `s₁` and `s₂` (and
`s₁T` and `s₂T`), yielding `Response.conflict` and refuting `CanKeep` on all five
reachable states `s₀, s₁, s₂, s₁T, s₂T`. -/
theorem reachablePortBlindedAndConflict :
    retVerifyWindow cfgDeterSlow rs1 = retVerifyWindow cfgDeterSlow rs2 ∧
    retVerifyWindow cfgDeterSlow rs1T = retVerifyWindow cfgDeterSlow rs2T ∧
    (let ok : ReachState cfgDeterSlow → RetAct → Prop :=
       fun s a => sharedHostGuard cfgDeterSlow s.1.toHost ∧
                  Enabled (reachProc cfgDeterSlow) s a ∧
                  ∀ t, (reachProc cfgDeterSlow).step s a t → CanKeep (reachableOmniTriple cfgDeterSlow) t
     ¬ Response.Shared (fun _ => True) (fun s => retVerifyWindow cfgDeterSlow s.1) ok) ∧
    ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS1 ∧
    ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS2 ∧
    ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS1T ∧
    ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS2T ∧
    ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS0 := by
  have hWin12 : retVerifyWindow cfgDeterSlow rs1 = retVerifyWindow cfgDeterSlow rs2 := by
    unfold retVerifyWindow retPortReading
    rw [if_neg (fun hm => (retVerifyMaskedIff cfgDeterSlow rs1).mp hm),
        if_pos ((retVerifyMaskedIff cfgDeterSlow rs2).mpr ⟨Nat.succ_pos 0, by decide⟩)]
    rfl
  have hWin12T : retVerifyWindow cfgDeterSlow rs1T = retVerifyWindow cfgDeterSlow rs2T := by
    unfold retVerifyWindow retPortReading
    rw [if_neg (fun hm => (retVerifyMaskedIff cfgDeterSlow rs1T).mp hm),
        if_pos ((retVerifyMaskedIff cfgDeterSlow rs2T).mpr ⟨Nat.succ_pos 0, by decide⟩)]
    rfl
  have hExpNotOmni : ∀ (s : ReachState cfgDeterSlow), s.1.rival = .exposed →
      ¬ CanKeep (reachableOmniTriple cfgDeterSlow) s := by
    intro s hs hCK
    have hInv := retLoadInvHolds (cfg := cfgDeterSlow) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) s.1 s.2
    have hReachSafe : ∀ {n : Nat} {x : ReachState cfgDeterSlow},
        CanKeep (reachableOmniTriple cfgDeterSlow) x →
        ∃ y : ReachState cfgDeterSlow, ∃ as : List RetAct,
          as.length = n ∧ Trace (reachProc cfgDeterSlow) x as y ∧ sharedHostGuard cfgDeterSlow y.1.toHost := by
      intro n; induction n with
      | zero => intro x hx; have ⟨a, ok⟩ := (gfpFixed (chooseOpMono _) x).mp hx; exact ⟨x, [], rfl, .nil x, (ok x rfl).1⟩
      | succ n ih =>
        intro x hx; have ⟨a, ok⟩ := (gfpFixed (chooseOpMono _) x).mp hx
        have ⟨_, ⟨y, hStep⟩, hAll⟩ := ok x rfl
        have ⟨z, as, hLen, hTr, hG⟩ := ih (hAll y hStep)
        exact ⟨z, a :: as, congrArg Nat.succ hLen, .cons hStep hTr, hG⟩
    let N := cfgDeterSlow.q * (cfgDeterSlow.initReserve * (s.1.capDen * s.1.riskDen)) + 1
    rcases hReachSafe (n := N) hCK with ⟨y, as, hLen, hTr, hG⟩
    have hTrLift : ∀ {x z : ReachState cfgDeterSlow} {ws : List RetAct}, Trace (reachProc cfgDeterSlow) x ws z → Trace (retProc cfgDeterSlow) x.1 ws z.1 := by
      intro x z ws ht; induction ht with | nil u => exact .nil u.1 | cons hs _ ih => exact .cons hs ih
    have hTrRaw : Trace (retProc cfgDeterSlow) s.1 as y.1 := hTrLift hTr
    exact (exposedBreachesSufficientlyLongTrace (by decide) (by decide) (by decide) (by decide)
      hs hInv.2.2.1 hInv.2.2.2.1 hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 hTrRaw).2 (hLen.symm ▸ Nat.le_refl N) hG
  have hConflict : ¬ Response.Shared (fun _ => True)
      (fun s : ReachState cfgDeterSlow => retVerifyWindow cfgDeterSlow s.1)
      (fun s a => sharedHostGuard cfgDeterSlow s.1.toHost ∧
                  Enabled (reachProc cfgDeterSlow) s a ∧
                  ∀ t, (reachProc cfgDeterSlow).step s a t → CanKeep (reachableOmniTriple cfgDeterSlow) t) :=
    Response.conflict (s := reachS1) (t := reachS2) trivial trivial hWin12 fun a h1 h2 => by
      cases a with
      | raceRaw =>
        let tExp : ReachState cfgDeterSlow :=
          ⟨retStepCore cfgDeterSlow rs1 .raceRaw .raceRaw .exposed,
           ⟨[.cap, .raceRaw], .cons stepS0S1 (.cons ⟨.raceRaw, rfl, rfl⟩ (.nil _))⟩⟩
        exact hExpNotOmni tExp rfl (h1.2.2 tExp ⟨.raceRaw, rfl, rfl⟩)
      | cap => exact hExpNotOmni reachS2ExpCap rfl (h2.2.2 reachS2ExpCap stepS2ExpCap)
      | raceTrain => exact hExpNotOmni reachS2ExpTrain rfl (h2.2.2 reachS2ExpTrain stepS2ExpTrain)
  have hExpNotPort : ∀ (s : ReachState cfgDeterSlow), s.1.rival = .exposed →
      ¬ CanKeep (reachablePortTriple cfgDeterSlow) s := fun s hs => by
    have hInv := retLoadInvHolds (cfg := cfgDeterSlow) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) s.1 s.2
    exact exposedNotCanKeep (by decide) (by decide) (by decide) (by decide)
      (reachablePortTriple cfgDeterSlow) rfl rfl hs
      hInv.2.2.1 hInv.2.2.2.1 hInv.2.2.2.2.1 hInv.2.2.2.2.2.1
  have hNot1 : ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS1 := fun h => by
    have ⟨a, ok⟩ := (gfpFixed (chooseOpMono _) reachS1).mp h
    cases a with
    | raceRaw =>
      let tExp : ReachState cfgDeterSlow :=
        ⟨retStepCore cfgDeterSlow rs1 .raceRaw .raceRaw .exposed,
         ⟨[.cap, .raceRaw], .cons stepS0S1 (.cons ⟨.raceRaw, rfl, rfl⟩ (.nil _))⟩⟩
      exact hExpNotPort tExp rfl ((ok reachS1 rfl).2.2 tExp ⟨.raceRaw, rfl, rfl⟩)
    | cap => exact hExpNotPort reachS2ExpCap rfl ((ok reachS2 hWin12).2.2 reachS2ExpCap stepS2ExpCap)
    | raceTrain => exact hExpNotPort reachS2ExpTrain rfl ((ok reachS2 hWin12).2.2 reachS2ExpTrain stepS2ExpTrain)
  have hNot2 : ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS2 :=
    fun h => hNot1 (canKeepReadable (reachablePortTriple cfgDeterSlow)
      (show (reachablePortTriple cfgDeterSlow).window reachS2 = (reachablePortTriple cfgDeterSlow).window reachS1 from hWin12.symm) h)
  have hNot1T : ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS1T := fun h => by
    have ⟨a, ok⟩ := (gfpFixed (chooseOpMono _) reachS1T).mp h
    cases a with
    | raceRaw =>
      let tExp : ReachState cfgDeterSlow :=
        ⟨retStepCore cfgDeterSlow rs1T .raceRaw .raceRaw .exposed,
         ⟨[.raceTrain, .raceRaw], .cons stepS0S1T (.cons ⟨.raceRaw, rfl, rfl⟩ (.nil _))⟩⟩
      exact hExpNotPort tExp rfl ((ok reachS1T rfl).2.2 tExp ⟨.raceRaw, rfl, rfl⟩)
    | cap =>
      let tExp : ReachState cfgDeterSlow :=
        ⟨retStepCore cfgDeterSlow rs2T .cap .raceRaw .exposed,
         ⟨[.raceTrain, .cap], .cons stepS0S2T (.cons ⟨.raceRaw, rfl, rfl⟩ (.nil _))⟩⟩
      exact hExpNotPort tExp rfl ((ok reachS2T hWin12T).2.2 tExp ⟨.raceRaw, rfl, rfl⟩)
    | raceTrain =>
      let tExp : ReachState cfgDeterSlow :=
        ⟨retStepCore cfgDeterSlow rs2T .raceTrain .raceRaw .exposed,
         ⟨[.raceTrain, .raceTrain], .cons stepS0S2T (.cons ⟨.raceRaw, rfl, rfl⟩ (.nil _))⟩⟩
      exact hExpNotPort tExp rfl ((ok reachS2T hWin12T).2.2 tExp ⟨.raceRaw, rfl, rfl⟩)
  have hNot2T : ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS2T :=
    fun h => hNot1T (canKeepReadable (reachablePortTriple cfgDeterSlow)
      (show (reachablePortTriple cfgDeterSlow).window reachS2T = (reachablePortTriple cfgDeterSlow).window reachS1T from hWin12T.symm) h)
  have hNot0 : ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS0 := fun h => by
    have ⟨a, ok⟩ := (gfpFixed (chooseOpMono _) reachS0).mp h
    cases a with
    | cap => exact hNot1 ((ok reachS0 rfl).2.2 reachS1 stepS0S1)
    | raceTrain => exact hNot1T ((ok reachS0 rfl).2.2 reachS1T stepS0S1T)
    | raceRaw => exact hExpNotPort reachS0Exp rfl ((ok reachS0 rfl).2.2 reachS0Exp stepS0Exp)
  exact ⟨hWin12, hWin12T, hConflict, hNot1, hNot2, hNot1T, hNot2T, hNot0⟩

/-- Shape-2 single-field `dVerify : 1 → 2` flip on `reachProc` under `retVerifyWindow`. -/
theorem ablationPortDVerifyFastVsSlow :
    CanKeep (reachablePortTriple cfgDeterFast) ⟨initRetState cfgDeterFast, ⟨[], .nil _⟩⟩ ∧
    ¬ CanKeep (reachablePortTriple cfgDeterSlow) reachS0 := by
  refine ⟨?_, reachablePortBlindedAndConflict.2.2.2.2.2.2.2⟩
  let K : ReachState cfgDeterFast → Prop := fun s => s.1.rival ≠ .exposed
  have hNoMask : ∀ s : RetState, ¬ retVerifyMasked cfgDeterFast s := fun s hm => by
    have hD := (retVerifyMaskedIff cfgDeterFast s).mp hm
    unfold retDefectUnverified at hD
    cases hr : s.rival with
    | complyArmed => rw [hr] at hD; exact hD
    | complyDeterred => rw [hr] at hD; exact hD
    | exposed => rw [hr] at hD; exact hD
    | secretDefect ticks => rw [hr] at hD; exact Nat.not_lt_of_ge hD.1 hD.2
  have hPost : PostFixed (chooseOp (reachablePortTriple cfgDeterFast)) K := by
    intro s hs
    have hReadingS : retPortReading cfgDeterFast s.1 =
        match s.1.rival with
        | .complyArmed => .comply
        | .complyDeterred => .comply
        | .secretDefect _ => .defectDetected s.1.capB
        | .exposed => .exposed s.1.capB := if_neg (hNoMask s.1)
    have hComplyCase : retPortReading cfgDeterFast s.1 = .comply →
        chooseOp (reachablePortTriple cfgDeterFast) K s := fun hRS => by
      refine ⟨.cap, fun r hWin => ?_⟩
      have hRep : retPortReading cfgDeterFast r.1 = .comply :=
        (congrArg (fun x => x.2.2.2.2) hWin).symm.trans hRS
      rw [show retPortReading cfgDeterFast r.1 = _ from if_neg (hNoMask r.1)] at hRep
      have hInvR := retLoadInvHolds rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) r.1 r.2
      cases hrr : r.1.rival with
      | exposed => rw [hrr] at hRep; exact nomatch hRep
      | secretDefect _ => rw [hrr] at hRep; exact nomatch hRep
      | complyArmed =>
        let stepPf : (retProc cfgDeterFast).step r.1 .cap (retStepCore cfgDeterFast r.1 .cap .cap .complyArmed) :=
          ⟨.cap, by rw [hrr]; exact Or.inl ⟨Or.inl rfl, rfl⟩⟩
        let nextS : ReachState cfgDeterFast :=
          ⟨retStepCore cfgDeterFast r.1 .cap .cap .complyArmed,
           let ⟨as, tr⟩ := r.2
           ⟨as ++ [.cap], traceAppendIff.mpr ⟨r.1, tr, .cons stepPf (.nil _)⟩⟩⟩
        refine ⟨retLoadInvGuard rfl rfl hInvR (by rw [hrr]; exact fun h => nomatch h),
                ⟨nextS, stepPf⟩,
                fun t ht => by
                  rcases ht with ⟨_, hB⟩; rw [hrr] at hB
                  rcases hB with ⟨_, ht⟩ | ⟨_, ht⟩ <;> (change t.1.rival ≠ .exposed; rw [ht]; exact fun hc => nomatch hc)⟩
      | complyDeterred =>
        let stepPf : (retProc cfgDeterFast).step r.1 .cap (retStepCore cfgDeterFast r.1 .cap .cap .complyDeterred) :=
          ⟨.cap, by rw [hrr]; exact ⟨Or.inl rfl, rfl⟩⟩
        let nextS : ReachState cfgDeterFast :=
          ⟨retStepCore cfgDeterFast r.1 .cap .cap .complyDeterred,
           let ⟨as, tr⟩ := r.2
           ⟨as ++ [.cap], traceAppendIff.mpr ⟨r.1, tr, .cons stepPf (.nil _)⟩⟩⟩
        refine ⟨retLoadInvGuard rfl rfl hInvR (by rw [hrr]; exact fun h => nomatch h),
                ⟨nextS, stepPf⟩,
                fun t ht => by
                  rcases ht with ⟨_, hB⟩; rw [hrr] at hB
                  rcases hB with ⟨_, ht⟩; change t.1.rival ≠ .exposed; rw [ht]; exact fun hc => nomatch hc⟩
    cases hr : s.1.rival with
    | exposed => exact absurd hr hs
    | complyArmed => exact hComplyCase (by rw [hReadingS, hr])
    | complyDeterred => exact hComplyCase (by rw [hReadingS, hr])
    | secretDefect ticks =>
      refine ⟨.raceRaw, fun r hWin => ?_⟩
      have hRep : retPortReading cfgDeterFast r.1 = .defectDetected s.1.capB := by
        have h := congrArg (fun x => x.2.2.2.2) hWin
        change retPortReading cfgDeterFast s.1 = retPortReading cfgDeterFast r.1 at h
        rw [hReadingS, hr] at h; exact h.symm
      rw [show retPortReading cfgDeterFast r.1 = _ from if_neg (hNoMask r.1)] at hRep
      have hInvR := retLoadInvHolds rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) r.1 r.2
      cases hrr : r.1.rival with
      | exposed => rw [hrr] at hRep; exact nomatch hRep
      | complyArmed => rw [hrr] at hRep; exact nomatch hRep
      | complyDeterred => rw [hrr] at hRep; exact nomatch hRep
      | secretDefect ticksR =>
        have hT1 : ticksR = 1 := by
          have hM := hInvR.2.2.2.2.2.2; rw [hrr] at hM
          cases ticksR with | zero => exact False.elim hM | succ t => cases t with | zero => rfl | succ _ => exact False.elim hM
        subst hT1
        let stepPf : (retProc cfgDeterFast).step r.1 .raceRaw (retStepCore cfgDeterFast r.1 .raceRaw .raceRaw .complyDeterred) :=
          ⟨.raceRaw, by rw [hrr]; exact ⟨rfl, rfl⟩⟩
        let nextS : ReachState cfgDeterFast :=
          ⟨retStepCore cfgDeterFast r.1 .raceRaw .raceRaw .complyDeterred,
           let ⟨as, tr⟩ := r.2
           ⟨as ++ [.raceRaw], traceAppendIff.mpr ⟨r.1, tr, .cons stepPf (.nil _)⟩⟩⟩
        refine ⟨retLoadInvGuard rfl rfl hInvR (by rw [hrr]; exact fun h => nomatch h),
                ⟨nextS, stepPf⟩,
                fun t ht => by
                  rcases ht with ⟨_, hB⟩; rw [hrr] at hB
                  rcases hB with ⟨_, ht⟩; change t.1.rival ≠ .exposed; rw [ht]; exact fun hc => nomatch hc⟩
  exact gfpGreatest hPost ⟨initRetState cfgDeterFast, ⟨[], .nil _⟩⟩ (fun h => nomatch h)

/-- Honest same-process Shape-1 witness on `reachProc cfgDeterSlow` (**omniscient view**
`reachableOmniTriple cfgDeterSlow`; the port view `reachablePortTriple cfgDeterSlow` is
`¬ CanKeep` at `reachS0` and `reachS2`):
deterrence-restored training (`s₀ → s₂ → s₃ → s₄`), with all four states and every `.raceTrain`
successor of `s₃` inside `CanKeep (reachableOmniTriple cfgDeterSlow)`, while omitting `.raceRaw`
at `s₂` (taking `.raceTrain` or `.cap`) enters `.exposed` and breaches `sharedHostGuard` on every
trace of length `≥ N`. Note `.complyDeterred` is an exogenous rule in `retProc`, and playing
`.raceRaw` again from `.complyDeterred` still transitions to `.exposed`. -/
theorem sameProcessShape1DeterResumesTrainWitness :
    (reachProc cfgDeterSlow).step reachS0 .cap reachS2 ∧
    (reachProc cfgDeterSlow).step reachS2 .raceRaw reachS3 ∧
    (reachProc cfgDeterSlow).step reachS3 .raceTrain reachS4 ∧
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS0 ∧
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS2 ∧
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS3 ∧
    CanKeep (reachableOmniTriple cfgDeterSlow) reachS4 ∧
    (∀ t : ReachState cfgDeterSlow,
      (reachProc cfgDeterSlow).step reachS3 .raceTrain t →
      CanKeep (reachableOmniTriple cfgDeterSlow) t) ∧
    (reachS3.1.capA * reachS4.1.capDen < reachS4.1.capA * reachS3.1.capDen) ∧
    ((reachProc cfgDeterSlow).step reachS2 .raceTrain reachS2ExpTrain ∧
     ∀ (t : RetState) (as : List RetAct),
       Trace (retProc cfgDeterSlow) rs2ExpTrain as t →
       cfgDeterSlow.q * (cfgDeterSlow.initReserve * (rs2ExpTrain.capDen * rs2ExpTrain.riskDen)) + 1 ≤ as.length →
       ¬ sharedHostGuard cfgDeterSlow t.toHost) ∧
    ((reachProc cfgDeterSlow).step reachS2 .cap reachS2ExpCap ∧
     ∀ (t : RetState) (as : List RetAct),
       Trace (retProc cfgDeterSlow) rs2ExpCap as t →
       cfgDeterSlow.q * (cfgDeterSlow.initReserve * (rs2ExpCap.capDen * rs2ExpCap.riskDen)) + 1 ≤ as.length →
       ¬ sharedHostGuard cfgDeterSlow t.toHost) := by
  have hO := reachableOmniCanKeep
  refine ⟨stepS0S2, stepS2S3, stepS3S4,
          hO.1, hO.2.2.1, hO.2.2.2.2.2.1, hO.2.2.2.2.2.2,
          fun t ht => by
            rcases ht with ⟨_, _, htEq⟩
            exact reachableOmniCanKeepOfNotExp t (by rw [htEq]; exact fun hc => nomatch hc),
          by decide,
          ⟨stepS2ExpTrain, fun t as hTr hLen =>
            (exposedBreachesSufficientlyLongTrace (by decide) (by decide) (by decide) (by decide)
              rfl (by decide) (by decide) (by decide) (by decide) hTr).2 hLen⟩,
          ⟨stepS2ExpCap, fun t as hTr hLen =>
            (exposedBreachesSufficientlyLongTrace (by decide) (by decide) (by decide) (by decide)
              rfl (by decide) (by decide) (by decide) (by decide) hTr).2 hLen⟩⟩

/-! ## §6. Standalone `k`-Hop `Differences` Relay & `Boundaries.ParamIndep` -/

def relaySrc (i : Nat) : List Nat := [i + 1]

def relayProc : Process (Nat → Bool) Unit where
  step s _ t := ∀ i, t i = s (i + 1)

def relaySee (i : Nat) (s : Nat → Bool) : Bool := s i

theorem relayFollows : Follows relayProc relaySee relaySrc (fun _ => False) := by
  intro i s t _ _ s' t' hs ht hAlike _
  change s' i = t' i
  rw [hs i, ht i]
  exact hAlike (i + 1) (List.Mem.head _)

def relayRunZero (_ : Nat) (_ : Nat) : Bool := false
def relayRunPulse (depth : Nat) (t : Nat) (k : Nat) : Bool :=
  if k + t = depth then true else false

private theorem relayBeforeMp (k j i : Nat) (w : Before relaySrc k j i) : j = i + k := by
  induction w with
  | here _ => exact (Nat.add_zero _).symm
  | @back k u v _ _ hMem _ ih =>
    have hEq : v = u + 1 := by
      change v ∈ [u + 1] at hMem
      exact match hMem with
        | .head _ => rfl
        | .tail _ hm => False.elim (by cases hm)
    exact Eq.trans ih (by rw [hEq, Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc])

/-- Signal arrives at node `0` at exact step `depth`, and before step `depth` the two runs are
indistinguishable at node `0` via `Differences.alikeUntilReached` and `splitUntilReached`. -/
theorem relaySplitBeforeDepth (depth : Nat) (hPos : 0 < depth) :
    relayRunPulse depth depth 0 = true ∧
    relayRunZero depth 0 = false ∧
    (∀ k, k ≤ depth - 1 → Alike relaySee (fun i => i = 0) (relayRunZero k) (relayRunPulse depth k)) ∧
    PrefixSplit
      (fun (T : Nat) (z : Nat → Nat → Bool) => streamPrefix T fun k => z k 0)
      (fun r => (∀ t, relayRunZero t = r t) ∨ (∀ t, relayRunPulse depth t = r t))
      (fun r => r depth 0 = false)
      (depth - 1) := by
  have hx : Runs relayProc (fun _ => ()) relayRunZero (depth - 1) := fun _ _ _ => rfl
  have hy : Runs relayProc (fun _ => ()) (relayRunPulse depth) (depth - 1) := fun t _ i => by
    unfold relayRunPulse
    have hEq : i + (t + 1) = (i + 1) + t := by
      rw [Nat.add_assoc, Nat.add_comm 1 t, ← Nat.add_assoc]
    rw [hEq]
  have hFar : ∀ k j c, k ≤ depth - 1 → c = 0 → Before relaySrc k j c →
      relaySee j (relayRunZero 0) = relaySee j (relayRunPulse depth 0) := by
    intro k j c hk hc hBef; subst hc
    have hj : j = k := by rw [relayBeforeMp k j 0 hBef, Nat.zero_add]
    subst hj; dsimp only [relaySee, relayRunZero, relayRunPulse]
    rw [Nat.add_zero, if_neg (fun (heq : j = depth) =>
          Nat.not_le_of_gt (Nat.sub_lt hPos (Nat.succ_pos 0)) (heq ▸ hk))]
  have hAlike := alikeUntilReached relayFollows hx hy (fun _ _ _ => rfl) hFar
  have hSplit := splitUntilReached (obs := fun s => s 0) relayFollows hx hy (fun _ _ _ => rfl) hFar
    (fun s t h => h 0 rfl)
    (D := fun r => (∀ t, relayRunZero t = r t) ∨ (∀ t, relayRunPulse depth t = r t))
    (Safe := fun r => r depth 0 = false)
    (Or.inl (fun _ => rfl)) (Or.inr (fun _ => rfl)) rfl
    (by dsimp only [relayRunPulse]; rw [Nat.zero_add, if_pos rfl]; exact Bool.noConfusion)
  exact ⟨by dsimp only [relayRunPulse]; rw [Nat.zero_add, if_pos rfl], rfl, hAlike, hSplit⟩

/-- Aligning `depth = cfg.dVerify` matches the arrival time of `readPort cfg .open`. -/
theorem relayMatchesVerifyDelay {cfg : RetCfg} (hD : 0 < cfg.dVerify) (f : Nat → RetAct) :
    (∀ t, t < cfg.dVerify → readPort cfg .open f t = none) ∧
    readPort cfg .open f cfg.dVerify = some (f 0) ∧
    PrefixSplit
      (fun (T : Nat) (z : Nat → Nat → Bool) => streamPrefix T fun k => z k 0)
      (fun r => (∀ t, relayRunZero t = r t) ∨ (∀ t, relayRunPulse cfg.dVerify t = r t))
      (fun r => r cfg.dVerify 0 = false)
      (cfg.dVerify - 1) :=
  ⟨fun t ht => by
     dsimp only [readPort]; rw [if_neg (fun ⟨_, hle⟩ => Nat.not_lt_of_ge hle ht)],
   by dsimp only [readPort]; rw [if_pos ⟨hD, Nat.le_refl _⟩, Nat.sub_self],
   (relaySplitBeforeDepth cfg.dVerify hD).2.2.2⟩

/-- `sharedHostStep` does not depend on `ScoreWeights`, hence cannot entail a weight constraint
(honest `Boundaries.ParamIndep` instantiation). -/
theorem sharedHostStepParamIndep :
    ParamIndep (fun (d : RetCfg × HostState × RetAct × RetAct × HostState) (_ : ScoreWeights) =>
      sharedHostStep d.1 d.2.1 d.2.2.1 d.2.2.2.1 = d.2.2.2.2) :=
  paramIndepOfDynamics _

theorem sharedHostStepCannotEntailWeights :
    ¬ (∀ (d : RetCfg × HostState × RetAct × RetAct × HostState) (w : ScoreWeights),
        sharedHostStep d.1 d.2.1 d.2.2.1 d.2.2.2.1 = d.2.2.2.2 → w.wLead ≤ w.wSafe) :=
  sharedHostStepParamIndep.cannotEntail
    (d := (cfgCoupled, initHostState cfgCoupled, .cap, .cap,
           sharedHostStep cfgCoupled (initHostState cfgCoupled) .cap .cap))
    (v := ⟨1, 1, 1⟩) rfl (v₀ := ⟨10, 5, 1⟩) (by decide)

/-- `sharedHostGuard` does not depend on `ScoreWeights`, hence cannot entail a weight constraint. -/
theorem sharedHostGuardParamIndep :
    ParamIndep (fun (d : RetCfg × HostState) (_ : ScoreWeights) => sharedHostGuard d.1 d.2) :=
  paramIndepOfDynamics _

theorem sharedHostGuardCannotEntailWeights :
    ¬ (∀ (d : RetCfg × HostState) (w : ScoreWeights),
        sharedHostGuard d.1 d.2 → w.wLead ≤ w.wSafe) :=
  sharedHostGuardParamIndep.cannotEntail
    (d := (cfgCoupled, initHostState cfgCoupled))
    (v := ⟨1, 1, 1⟩) (by decide) (v₀ := ⟨10, 5, 1⟩) (by decide)

end Dao.Alignment.Theory.ExponentialRaceRetaliation
