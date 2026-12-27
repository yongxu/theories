import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines

set_option genInjectivity false

/- STATUS 2026-12-27: NARROWED to constant-rate linear additive race (+ p.reinvest vs + p.counterStep) with s.defectVisible unused by stepCompounding. -/

/-!
# Compounding lock-in formation and bearer-return separation

**Main theorem.** `lateDelayLocksBeforeDetection`: Starting from an unlocked state with a small reversible lead, sufficiently late detection allows constant-rate linear additive reinvestment (`+ p.reinvest` vs `+ p.counterStep`, not multiplicative/exponential compounding) to push the lead past the lock-in threshold.

Built on (`Init` + `Dao.Core.*` only, zero Mathlib) formalization of two causal
mechanisms from *《大同未来》* (`L25`, `L32`, `L36`) identified as missing in
`docs/ORIGINAL-QUESTIONS-AUDIT.zh.md`:

## Part I — `Q4`: Compounding Lock-In Formation (Explicitly Contrasting `Observation.lockedStays`)
* **`Observation.lockedStays` (persistence boundary):** proves *persistence* — assuming the system is
  **already locked** at `t`, it remains locked for all `t + k`.
* **What is proved here:** *formation* from an explicitly **unlocked** initial state (`¬ Locked p s₀`)
  holding only a small reversible initial edge (`Wins s₀`, *「一时之先」*), under a **constant-rate
  linear additive race** over `Nat` (`+ p.reinvest` vs `+ p.counterStep` per round — **not**
  multiplicative or exponential compounding amplification):
  1. `compoundingLockInIff` & `compoundingReachesLockIn`: given `¬ Locked p s₀` and `Wins s₀`, when
     `reinvest > counterStep`, the trajectory crosses from `¬ Locked` into `Locked` at the **exact**
     closed-form round
     `lockInHorizon p s₀ = ((s₀.counterCap + p.lockMargin - s₀.leadCompute) - 1) / (p.reinvest - p.counterStep) + 1`
     and stays locked for all subsequent rounds;
  2. `defectVisibleStillLocks` (*「弊虽已见，其法犹传」*): **holds by construction** because
     `stepCompounding` never reads `s.defectVisible` (it only overwrites `defectVisible` with
     `defectSched (t + 1)`). Given `¬ Locked p s₀` and `Wins s₀`, even when `defectVisible = true`
     at every round from round `0` onward, the linear additive race (`+ p.reinvest` vs
     `+ p.counterStep`, with `reinvest > counterStep`) still crosses into lock-in at
     `lockInHorizon p s₀`; contrasted with `defectGatedHaltsLockIn` where `stepDefectGated`
     explicitly reads and gates reinvestment on `defectVisible` to preserve reversibility (`¬ Locked`);
  3. `decoupledReinvestmentStaysReversible` & `compoundingLockInDichotomy`: when reinvestment is
     capped/decoupled (`reinvest ≤ counterStep`), every initially unlocked state (`¬ Locked p s₀`)
     stays strictly reversible (`¬ Locked`) for all `t : Nat`, and whenever `¬ Locked p s₀` and
     `Wins s₀` both hold (`Wins s₀` is required for the `←` direction), this yields the exact
     threshold equivalence `(∃ T, Locked p (traj T)) ↔ p.counterStep < p.reinvest`.

## Part II — `Q5`: Bearer-Return / Saved Labour (*「所省之力未归于人，则更其法」*)
1. `aggregateMonitorBlindToBearerLoss` (`验 ⊭`): directly instantiates
   `Dao.Core.Kernel.FiniteLog.splitPassesBad` and `splitRefutesExactCert`: whenever `0 < floor ≤ initAgency`,
   `0 < drainStep`, and **both** `returningRegime savings initAgency` and
   `drainingRegime savings initAgency drainStep` are admitted in `D` (sharing **identical
   aggregate-savings prefixes** for all steps `≤ T`, while one satisfies `BearerSafe floor` and the
   other drains bearer agency to `0` so `¬ BearerSafe floor`), every **sound (zero-false-positive)
   Boolean alarm** (`SoundAlarm`) on aggregate-savings prefixes stays silent on an admitted
   bearer-draining trajectory, and no exact aggregate-prefix certificate exists;
2. `bearerRevisionDeadline` (*「更其法」的截止定理*): under `0 < revCost ≤ initAgency` and
   `0 < drain`, proves the exact necessary-and-sufficient deadline
   `revisionDeadline initAgency revCost drain = (initAgency - revCost) / drain` — revision is
   feasible iff enacted at `t ≤ revisionDeadline`, failing strictly after the deadline even when a
   bearer-friendly rule exists, while pre-deadline revision preserves bearer agency `≥ revCost`
   forever;
3. `surplusDoesNotEntailDistribution` (`独 ⊭`): directly instantiates `Dao.Core.Kernel.Boundaries`
   (`paramIndepOfDynamics`, `ParamIndep.admitsRival`, `ParamIndep.cannotEntail`) showing that
   dynamics verifying aggregate efficiency are simultaneously compatible with opposite normative
   valuations (`bearerFirst` vs `aggregateOnly`), so dynamics alone cannot entail distribution norms.

## Part III — `Q4` Empirical-Feedback Refinements
1. `delayedGatedLockInIff` (with `timelyDelayPreventsLockIn`, `lateDelayLocksBeforeDetection`):
   exact threshold characterization `(∃ T, Locked p (delayedGatedTraj p d s₀ T)) ↔ lockInHorizon p s₀ ≤ d`
   under `d`-delayed defect gating;
2. `diminishingCutoffStaysUnlocked`, `diminishingFrontLoadedStillLocks`, and
   `diminishingReturnsDichotomyWitness`: step-varying / diminishing marginal returns either saturate
   safely below lock-in or lock early when front-loaded;
3. `aboveExitThresholdReverts`, `subThresholdStickyBandInvariant`, and
   `exitReversionWithStickyBandWitness`: escaping an upper exit threshold (`≥ 33`) does not preclude
   permanent oligopoly stickiness above a lower band (`≥ 25`).

## Scope boundary (honest standing)
* **Proved here:** exact `Nat` threshold dynamics for a **constant-rate linear additive race**
  (`+ p.reinvest` vs `+ p.counterStep`, **not** multiplicative/exponential compounding; and
  `defectVisibleStillLocks` holds **by construction** because `stepCompounding` never reads
  `s.defectVisible`), delayed gating threshold iff, diminishing-return / exit-reversion sticky-band
  models, exact finite-log blindness of aggregate-only monitors to bearer-agency loss, exact
  linear-erosion revision deadlines, and evaluative independence of aggregate efficiency laws.
* **Not proved here:** multiplicative or exponential compounding amplification, causal mechanisms
  for why an actor ignores a visible defect, stochastic noise, multi-coalition strategic entry/exit
  games, or empirical measurement of compute reinvestment rates or bearer agency in real economies
  or AI deployments.
-/

namespace Dao.Alignment.Theory.CompoundingLockIn

open Dao.Core.Kernel.Arithmetic

open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines

/-! ## 0. `Nat` Ceiling & Division Helpers -/

/-- For `0 < d`, `t * d ≤ m ↔ t ≤ m / d` (`#[]` axioms). -/
theorem mulLeIffLeDiv {d : Nat} (hd : 0 < d) (t m : Nat) :
    t * d ≤ m ↔ t ≤ m / d := by
  have hDecomp := divModDecomp hd m
  constructor
  · intro hMul
    match Nat.lt_or_ge (m / d) t with
    | .inr hLe => exact hLe
    | .inl hLt =>
      have hStep : (m / d + 1) * d ≤ t * d := Nat.mul_le_mul_right d hLt
      have hModLt : m < (m / d + 1) * d := by
        have hEq : (m / d + 1) * d = (m / d) * d + d := Nat.succ_mul (m / d) d
        calc m = (m / d) * d + m % d := hDecomp.1
          _ < (m / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((m / d) * d)
          _ = (m / d + 1) * d := hEq.symm
      exact False.elim (Nat.not_lt_of_le (Nat.le_trans hStep hMul) hModLt)
  · intro hLe
    calc t * d ≤ (m / d) * d := Nat.mul_le_mul_right d hLe
      _ ≤ (m / d) * d + m % d := Nat.le_add_right _ _
      _ = m := hDecomp.1.symm

/-- For `0 < d` and `0 < deficit`, `deficit ≤ t * d ↔ (deficit - 1) / d + 1 ≤ t` (`#[]` axioms). -/
theorem leMulIffCeilLe {d deficit : Nat} (hd : 0 < d) (hDef : 0 < deficit) (t : Nat) :
    deficit ≤ t * d ↔ (deficit - 1) / d + 1 ≤ t := by
  have hDefEq : (deficit - 1) + 1 = deficit := subAddCancel hDef
  constructor
  · intro hLe
    match Nat.lt_or_ge ((deficit - 1) / d) t with
    | .inl hLt => exact hLt
    | .inr hGe =>
      have hMulLe : t * d ≤ deficit - 1 := (mulLeIffLeDiv hd t (deficit - 1)).mpr hGe
      have hLt : t * d < deficit :=
        Nat.lt_of_le_of_lt hMulLe (hDefEq ▸ Nat.lt_succ_self (deficit - 1))
      exact False.elim (Nat.not_lt_of_le hLe hLt)
  · intro hCeil
    have hDecomp := divModDecomp hd (deficit - 1)
    have hSucc : (deficit - 1) % d + 1 ≤ d := hDecomp.2
    calc deficit = (deficit - 1) + 1 := hDefEq.symm
      _ = ((deficit - 1) / d * d + (deficit - 1) % d) + 1 := congrArg (· + 1) hDecomp.1
      _ = (deficit - 1) / d * d + ((deficit - 1) % d + 1) := Nat.add_assoc _ _ _
      _ ≤ (deficit - 1) / d * d + d := Nat.add_le_add_left hSucc _
      _ = ((deficit - 1) / d + 1) * d := (Nat.succ_mul _ _).symm
      _ ≤ t * d := Nat.mul_le_mul_right d hCeil

/-! ## Part I (`Q4`): Compounding Lock-In Formation from an Unlocked Initial State -/

/-- Parameters of a multi-round win-to-compute compounding dynamics over `Nat`.
* `reinvest`: per-round surplus converted by the leading actor into additional compute/selection
  weight upon winning a round.
* `counterStep`: per-round growth of counter-capacity (oversight, rivals, or corrective capacity).
* `lockMargin`: margin above counter-capacity at which the leading rule becomes locked in. -/
structure CompoundingParams where
  reinvest : Nat
  counterStep : Nat
  lockMargin : Nat
  deriving DecidableEq

/-- Round state of the compounding selection dynamics.
* `leadCompute`: accumulated compute / selection weight of the leading rule.
* `counterCap`: accumulated counter-capacity available to rivals or oversight.
* `defectVisible`: whether a defect in the leading rule is publicly visible (`true` = visible). -/
structure CompoundingState where
  leadCompute : Nat
  counterCap : Nat
  defectVisible : Bool
  deriving DecidableEq

/-- The leading rule wins the current round when it holds a strictly positive edge (`一时之先`). -/
def Wins (s : CompoundingState) : Prop :=
  s.counterCap < s.leadCompute

/-- Lock-in threshold: the leader's compute exceeds counter-capacity by at least `p.lockMargin`.
This describes one state; it does not say that the state lasts. `EndogenousLockIn.lateGateStillReverts`
gives conditions under which a lead past this threshold falls back below it. Note that starting
unlocked (`¬ Locked p s₀`) is explicit and testable. -/
def Locked (p : CompoundingParams) (s : CompoundingState) : Prop :=
  s.counterCap + p.lockMargin ≤ s.leadCompute

/-- One round of a **constant-rate linear additive race** (not multiplicative/exponential
compounding amplification):
if the leader wins (`s.counterCap < s.leadCompute`), `leadCompute` increases by the constant
`+ p.reinvest`; otherwise `leadCompute` does not grow. Counter-capacity always increases by the
constant `+ p.counterStep`.
**By construction, `stepCompounding` never reads `s.defectVisible`** — the field is only
overwritten with `defectSched (t + 1)`. -/
def stepCompounding (p : CompoundingParams) (defectSched : Nat → Bool) (t : Nat)
    (s : CompoundingState) : CompoundingState :=
  if s.counterCap < s.leadCompute then
    { leadCompute := s.leadCompute + p.reinvest
      counterCap := s.counterCap + p.counterStep
      defectVisible := defectSched (t + 1) }
  else
    { leadCompute := s.leadCompute
      counterCap := s.counterCap + p.counterStep
      defectVisible := defectSched (t + 1) }

/-- Multi-round trajectory of win-coupled compounding selection starting from `s₀`. -/
def compoundingTraj (p : CompoundingParams) (defectSched : Nat → Bool) (s₀ : CompoundingState) :
    Nat → CompoundingState
  | 0 => s₀
  | t + 1 => stepCompounding p defectSched t (compoundingTraj p defectSched s₀ t)

/-- Exact closed-form lock-in hitting round `T*` when `Wins s₀` and `p.counterStep < p.reinvest`:
`0` if already locked, else `ceil((counterCap + lockMargin - leadCompute) / (reinvest - counterStep))`. -/
def lockInHorizon (p : CompoundingParams) (s₀ : CompoundingState) : Nat :=
  let deficit := (s₀.counterCap + p.lockMargin) - s₀.leadCompute
  if deficit = 0 then 0 else (deficit - 1) / (p.reinvest - p.counterStep) + 1

/-- When `p.counterStep ≤ p.reinvest` and `s₀` holds an initial reversible edge (`Wins s₀`),
the leader wins every round and compute/counter-capacity evolve in exact closed form. -/
theorem compoundingClosedForm (p : CompoundingParams) (defectSched : Nat → Bool)
    (s₀ : CompoundingState) (hEdge : Wins s₀) (hGrow : p.counterStep ≤ p.reinvest) :
    ∀ t : Nat,
      Wins (compoundingTraj p defectSched s₀ t) ∧
      (compoundingTraj p defectSched s₀ t).leadCompute = s₀.leadCompute + t * p.reinvest ∧
      (compoundingTraj p defectSched s₀ t).counterCap = s₀.counterCap + t * p.counterStep
  | 0 =>
    ⟨hEdge,
     by change s₀.leadCompute = s₀.leadCompute + 0 * p.reinvest; rw [Nat.zero_mul, Nat.add_zero],
     by change s₀.counterCap = s₀.counterCap + 0 * p.counterStep; rw [Nat.zero_mul, Nat.add_zero]⟩
  | t + 1 => by
    obtain ⟨hWin, hLead, hCap⟩ := compoundingClosedForm p defectSched s₀ hEdge hGrow t
    have hWinLt : (compoundingTraj p defectSched s₀ t).counterCap <
        (compoundingTraj p defectSched s₀ t).leadCompute := hWin
    have hStep : compoundingTraj p defectSched s₀ (t + 1) =
        { leadCompute := (compoundingTraj p defectSched s₀ t).leadCompute + p.reinvest
          counterCap := (compoundingTraj p defectSched s₀ t).counterCap + p.counterStep
          defectVisible := defectSched (t + 1) } := by
      change stepCompounding p defectSched t (compoundingTraj p defectSched s₀ t) = _
      unfold stepCompounding
      exact if_pos hWinLt
    have hWin' : Wins (compoundingTraj p defectSched s₀ (t + 1)) := by
      rw [hStep]
      exact Nat.add_lt_add_of_lt_of_le hWin hGrow
    have hLead' : (compoundingTraj p defectSched s₀ (t + 1)).leadCompute =
        s₀.leadCompute + (t + 1) * p.reinvest := by
      rw [hStep, hLead, Nat.add_assoc, ← Nat.succ_mul t p.reinvest]
    have hCap' : (compoundingTraj p defectSched s₀ (t + 1)).counterCap =
        s₀.counterCap + (t + 1) * p.counterStep := by
      rw [hStep, hCap, Nat.add_assoc, ← Nat.succ_mul t p.counterStep]
    exact ⟨hWin', hLead', hCap'⟩

/-- **Exact Lock-In Threshold Time (`compoundingLockInIff`):**
Starting from an unlocked state `¬ Locked p s₀` with an initial reversible edge `Wins s₀`,
whenever `p.counterStep < p.reinvest`, the trajectory is locked at round `t` **if and only if**
`lockInHorizon p s₀ ≤ t`. -/
theorem compoundingLockInIff (p : CompoundingParams) (defectSched : Nat → Bool)
    (s₀ : CompoundingState) (hUnlocked : ¬ Locked p s₀) (hEdge : Wins s₀)
    (hAmp : p.counterStep < p.reinvest) (t : Nat) :
    Locked p (compoundingTraj p defectSched s₀ t) ↔ lockInHorizon p s₀ ≤ t := by
  have hLt : s₀.leadCompute < s₀.counterCap + p.lockMargin := Nat.gt_of_not_le hUnlocked
  have hDefPos : 0 < (s₀.counterCap + p.lockMargin) - s₀.leadCompute := subPosOfLt hLt
  have hDefNe : (s₀.counterCap + p.lockMargin) - s₀.leadCompute ≠ 0 :=
    fun h => Nat.lt_irrefl 0 (h ▸ hDefPos)
  have hDeltaPos : 0 < p.reinvest - p.counterStep := subPosOfLt hAmp
  have hGrow : p.counterStep ≤ p.reinvest := Nat.le_of_lt hAmp
  have hReinvEq : p.reinvest = p.counterStep + (p.reinvest - p.counterStep) :=
    (addSubOfLe hGrow).symm
  have hHorEq : lockInHorizon p s₀ =
      (((s₀.counterCap + p.lockMargin) - s₀.leadCompute) - 1) / (p.reinvest - p.counterStep) + 1 := by
    unfold lockInHorizon
    exact iteNeg' hDefNe
  obtain ⟨_, hLead, hCap⟩ := compoundingClosedForm p defectSched s₀ hEdge hGrow t
  have hLeadSplit :
      s₀.leadCompute + t * p.reinvest =
        (s₀.leadCompute + t * (p.reinvest - p.counterStep)) + t * p.counterStep := by
    calc s₀.leadCompute + t * p.reinvest
        = s₀.leadCompute + t * (p.counterStep + (p.reinvest - p.counterStep)) :=
            congrArg (s₀.leadCompute + t * ·) hReinvEq
      _ = s₀.leadCompute + (t * p.counterStep + t * (p.reinvest - p.counterStep)) :=
            congrArg (s₀.leadCompute + ·) (Nat.mul_add t _ _)
      _ = s₀.leadCompute + (t * (p.reinvest - p.counterStep) + t * p.counterStep) :=
            congrArg (s₀.leadCompute + ·) (Nat.add_comm _ _)
      _ = (s₀.leadCompute + t * (p.reinvest - p.counterStep)) + t * p.counterStep :=
            (Nat.add_assoc _ _ _).symm
  have hCapSplit :
      (s₀.counterCap + t * p.counterStep) + p.lockMargin =
        (s₀.counterCap + p.lockMargin) + t * p.counterStep :=
    Nat.add_right_comm s₀.counterCap (t * p.counterStep) p.lockMargin
  have hDefSum :
      s₀.leadCompute + ((s₀.counterCap + p.lockMargin) - s₀.leadCompute) =
        s₀.counterCap + p.lockMargin :=
    addSubOfLe (Nat.le_of_lt hLt)
  rw [hHorEq]
  constructor
  · intro hLock
    unfold Locked at hLock
    rw [hLead, hCap, hCapSplit, hLeadSplit] at hLock
    have h1 : s₀.counterCap + p.lockMargin ≤ s₀.leadCompute + t * (p.reinvest - p.counterStep) :=
      leOfAddLeAddRight (t * p.counterStep) hLock
    have h2 : s₀.leadCompute + ((s₀.counterCap + p.lockMargin) - s₀.leadCompute) ≤
        s₀.leadCompute + t * (p.reinvest - p.counterStep) :=
      hDefSum.symm ▸ h1
    have h3 : (s₀.counterCap + p.lockMargin) - s₀.leadCompute ≤ t * (p.reinvest - p.counterStep) :=
      leOfAddLeAddLeft h2
    exact (leMulIffCeilLe hDeltaPos hDefPos t).mp h3
  · intro hT
    have h3 : (s₀.counterCap + p.lockMargin) - s₀.leadCompute ≤ t * (p.reinvest - p.counterStep) :=
      (leMulIffCeilLe hDeltaPos hDefPos t).mpr hT
    have h2 : s₀.counterCap + p.lockMargin ≤ s₀.leadCompute + t * (p.reinvest - p.counterStep) :=
      hDefSum ▸ Nat.add_le_add_left h3 s₀.leadCompute
    unfold Locked
    rw [hLead, hCap, hCapSplit, hLeadSplit]
    exact Nat.add_le_add_right h2 (t * p.counterStep)

/-- **`Q4` Formation Theorem (`compoundingReachesLockIn`, P2 obstruction):**
Explicitly contrasting `Dao.Core.Kernel.Observation.lockedStays` (`DE-05`, which only proves persistence
given `Locked` at `t`), starting from a strictly **unlocked** initial state (`¬ Locked p s₀`) with
a reversible initial edge (`Wins s₀`), whenever reinvestment exceeds counter-capacity growth
(`p.counterStep < p.reinvest`):
1. The system starts strictly unlocked (`¬ Locked p (traj 0)`);
2. The exact lock-in horizon `T* = lockInHorizon p s₀` is strictly positive (`0 < T*`);
3. For every round `t < T*`, the system is still unlocked (`¬ Locked p (traj t)`);
4. At round `T*` and every round `t ≥ T*` thereafter, the system is locked (`Locked p (traj t)`). -/
@[pillar P2 obstruction]
theorem compoundingReachesLockIn (p : CompoundingParams) (defectSched : Nat → Bool)
    (s₀ : CompoundingState) (hUnlocked : ¬ Locked p s₀) (hEdge : Wins s₀)
    (hAmp : p.counterStep < p.reinvest) :
    ¬ Locked p (compoundingTraj p defectSched s₀ 0) ∧
    0 < lockInHorizon p s₀ ∧
    (∀ t, t < lockInHorizon p s₀ → ¬ Locked p (compoundingTraj p defectSched s₀ t)) ∧
    (∀ t, lockInHorizon p s₀ ≤ t → Locked p (compoundingTraj p defectSched s₀ t)) := by
  have hIff := compoundingLockInIff p defectSched s₀ hUnlocked hEdge hAmp
  have hPos : 0 < lockInHorizon p s₀ := by
    match Nat.eq_or_lt_of_le (Nat.zero_le (lockInHorizon p s₀)) with
    | .inl hZero => exact False.elim (hUnlocked ((hIff 0).mpr (Nat.le_of_eq hZero.symm)))
    | .inr hLt => exact hLt
  exact ⟨hUnlocked, hPos,
    fun t hLt hLock => Nat.not_lt_of_le ((hIff t).mp hLock) hLt,
    fun t hGe => (hIff t).mpr hGe⟩

/-- Visibility tracking helper: at every round `t + 1`, `defectVisible` equals `defectSched (t + 1)`. -/
theorem compoundingDefectVisibleSucc (p : CompoundingParams) (defectSched : Nat → Bool)
    (s₀ : CompoundingState) (t : Nat) :
    (compoundingTraj p defectSched s₀ (t + 1)).defectVisible = defectSched (t + 1) := by
  unfold compoundingTraj stepCompounding
  split <;> rfl

/-- **`Q4` *「弊虽已见，其法犹传」* (`defectVisibleStillLocks`):**
**True by construction:** `stepCompounding` never reads `s.defectVisible` (it only overwrites it
with `defectSched (t + 1)`) and runs a **constant-rate linear additive race** (`+ p.reinvest` vs
`+ p.counterStep`, not multiplicative/exponential compounding). Consequently, starting from
`¬ Locked p s₀` with an initial reversible edge `Wins s₀` and `p.counterStep < p.reinvest`, setting
`s₀.defectVisible = true` and `∀ t, defectSched (t + 1) = true` has no effect on `leadCompute` or
`counterCap`, so the trajectory still crosses the lock-in threshold at `lockInHorizon p s₀` and
stays locked forever while carrying the unconsumed flag `defectVisible = true` at every round. -/
theorem defectVisibleStillLocks (p : CompoundingParams) (defectSched : Nat → Bool)
    (s₀ : CompoundingState) (hUnlocked : ¬ Locked p s₀) (hEdge : Wins s₀)
    (hAmp : p.counterStep < p.reinvest)
    (hVis0 : s₀.defectVisible = true) (hVisNext : ∀ t, defectSched (t + 1) = true) :
    ¬ Locked p (compoundingTraj p defectSched s₀ 0) ∧
    (∀ t, (compoundingTraj p defectSched s₀ t).defectVisible = true) ∧
    (∀ t, lockInHorizon p s₀ ≤ t → Locked p (compoundingTraj p defectSched s₀ t)) := by
  obtain ⟨h0, _, _, hLock⟩ := compoundingReachesLockIn p defectSched s₀ hUnlocked hEdge hAmp
  refine ⟨h0, ?_, hLock⟩
  intro t
  cases t with
  | zero => exact hVis0
  | succ k => exact (compoundingDefectVisibleSucc p defectSched s₀ k).trans (hVisNext k)

/-- Contrast: a defect-gated step halts reinvestment whenever `s.defectVisible = true`. -/
def stepDefectGated (p : CompoundingParams) (defectSched : Nat → Bool) (t : Nat)
    (s : CompoundingState) : CompoundingState :=
  if s.defectVisible = false ∧ s.counterCap < s.leadCompute then
    { leadCompute := s.leadCompute + p.reinvest
      counterCap := s.counterCap + p.counterStep
      defectVisible := defectSched (t + 1) }
  else
    { leadCompute := s.leadCompute
      counterCap := s.counterCap + p.counterStep
      defectVisible := defectSched (t + 1) }

/-- Trajectory under defect-gated reinvestment. -/
def defectGatedTraj (p : CompoundingParams) (defectSched : Nat → Bool) (s₀ : CompoundingState) :
    Nat → CompoundingState
  | 0 => s₀
  | t + 1 => stepDefectGated p defectSched t (defectGatedTraj p defectSched s₀ t)

/-- When a visible defect actually gates reinvestment (decoupling compute from win-share while
`defectVisible = true`), even `p.counterStep < p.reinvest` cannot lock an initially unlocked state. -/
theorem defectGatedHaltsLockIn (p : CompoundingParams) (defectSched : Nat → Bool)
    (s₀ : CompoundingState) (hUnlocked : ¬ Locked p s₀)
    (hVis0 : s₀.defectVisible = true) (hVisNext : ∀ t, defectSched (t + 1) = true) :
    ∀ t, ¬ Locked p (defectGatedTraj p defectSched s₀ t) ∧
         (defectGatedTraj p defectSched s₀ t).defectVisible = true
  | 0 => ⟨hUnlocked, hVis0⟩
  | t + 1 => by
    obtain ⟨hUnl, hVis⟩ := defectGatedHaltsLockIn p defectSched s₀ hUnlocked hVis0 hVisNext t
    have hNotCond : ¬ ((defectGatedTraj p defectSched s₀ t).defectVisible = false ∧
        (defectGatedTraj p defectSched s₀ t).counterCap <
          (defectGatedTraj p defectSched s₀ t).leadCompute) :=
      fun ⟨hf, _⟩ => Bool.noConfusion (hVis.symm.trans hf)
    have hStep : defectGatedTraj p defectSched s₀ (t + 1) =
        { leadCompute := (defectGatedTraj p defectSched s₀ t).leadCompute
          counterCap := (defectGatedTraj p defectSched s₀ t).counterCap + p.counterStep
          defectVisible := defectSched (t + 1) } := by
      change stepDefectGated p defectSched t (defectGatedTraj p defectSched s₀ t) = _
      unfold stepDefectGated
      exact if_neg hNotCond
    rw [hStep]
    refine ⟨?_, hVisNext t⟩
    intro hLock
    unfold Locked at hLock
    have hLt : (defectGatedTraj p defectSched s₀ t).leadCompute <
        (defectGatedTraj p defectSched s₀ t).counterCap + p.lockMargin := Nat.gt_of_not_le hUnl
    have hLe : (defectGatedTraj p defectSched s₀ t).counterCap + p.lockMargin ≤
        ((defectGatedTraj p defectSched s₀ t).counterCap + p.counterStep) + p.lockMargin :=
      Nat.add_le_add_right (Nat.le_add_right _ _) p.lockMargin
    exact Nat.not_lt_of_le (Nat.le_trans hLe hLock) hLt

/-- **`Q4` Reversibility Threshold (`decoupledReinvestmentStaysReversible`):**
Whenever reinvestment amplification is capped/decoupled (`p.reinvest ≤ p.counterStep`), ANY
initially unlocked state (`¬ Locked p s₀`) remains strictly reversible (`¬ Locked p (traj t)`) for
ALL rounds `t : Nat` (regardless of `defectSched` or whether `Wins s₀` holds). -/
theorem decoupledReinvestmentStaysReversible (p : CompoundingParams) (defectSched : Nat → Bool)
    (s₀ : CompoundingState) (hUnlocked : ¬ Locked p s₀) (hCap : p.reinvest ≤ p.counterStep) :
    ∀ t : Nat, ¬ Locked p (compoundingTraj p defectSched s₀ t)
  | 0 => hUnlocked
  | t + 1 => by
    have ih := decoupledReinvestmentStaysReversible p defectSched s₀ hUnlocked hCap t
    have hLt : (compoundingTraj p defectSched s₀ t).leadCompute <
        (compoundingTraj p defectSched s₀ t).counterCap + p.lockMargin := Nat.gt_of_not_le ih
    unfold compoundingTraj stepCompounding
    split
    · intro hLock
      unfold Locked at hLock
      have hStepLt : (compoundingTraj p defectSched s₀ t).leadCompute + p.reinvest <
          ((compoundingTraj p defectSched s₀ t).counterCap + p.counterStep) + p.lockMargin := by
        calc (compoundingTraj p defectSched s₀ t).leadCompute + p.reinvest
            < ((compoundingTraj p defectSched s₀ t).counterCap + p.lockMargin) + p.counterStep :=
              Nat.add_lt_add_of_lt_of_le hLt hCap
          _ = ((compoundingTraj p defectSched s₀ t).counterCap + p.counterStep) + p.lockMargin :=
              Nat.add_right_comm _ _ _
      exact Nat.not_lt_of_le hLock hStepLt
    · intro hLock
      unfold Locked at hLock
      have hStepLt : (compoundingTraj p defectSched s₀ t).leadCompute <
          ((compoundingTraj p defectSched s₀ t).counterCap + p.counterStep) + p.lockMargin :=
        Nat.lt_of_lt_of_le hLt (Nat.add_le_add_right (Nat.le_add_right _ _) p.lockMargin)
      exact Nat.not_lt_of_le hLock hStepLt

/-- **Sharp `Q4` Dichotomy (`compoundingLockInDichotomy`):**
Starting from an unlocked state with an initial reversible edge (`¬ Locked p s₀`, `Wins s₀`),
lock-in is reached in finite rounds **if and only if** `p.counterStep < p.reinvest`. -/
theorem compoundingLockInDichotomy (p : CompoundingParams) (defectSched : Nat → Bool)
    (s₀ : CompoundingState) (hUnlocked : ¬ Locked p s₀) (hEdge : Wins s₀) :
    (∃ T, Locked p (compoundingTraj p defectSched s₀ T)) ↔ p.counterStep < p.reinvest := by
  constructor
  · intro ⟨T, hLock⟩
    match Nat.lt_or_ge p.counterStep p.reinvest with
    | .inl hLt => exact hLt
    | .inr hGe =>
      exact False.elim (decoupledReinvestmentStaysReversible p defectSched s₀ hUnlocked hGe T hLock)
  · intro hAmp
    exact ⟨lockInHorizon p s₀,
      (compoundingReachesLockIn p defectSched s₀ hUnlocked hEdge hAmp).2.2.2
        (lockInHorizon p s₀) (Nat.le_refl _)⟩

/-! ## Part II (`Q5`): Bearer-Return / Saved Labour (*「所省之力未归于人，则更其法」*) -/

/-- State of a labour-saving regime at step `t`:
* `aggSavings`: observable aggregate labour saved / productivity output.
* `bearerAgency`: remaining agency / option capacity of the human bearer (*「用器之人」*). -/
structure RegimeState where
  aggSavings : Nat
  bearerAgency : Nat
  deriving DecidableEq

/-- A trajectory of a labour-saving regime over discrete steps `t : Nat`. -/
abbrev RegimeTraj := Nat → RegimeState

/-- Aggregate-only finite log up to horizon `T`: records only `aggSavings` at steps `0..T`. -/
def aggPrefix (T : Nat) (tr : RegimeTraj) : List Nat :=
  tracePrefix (fun t => (tr t).aggSavings) T

/-- Bearer safety predicate: bearer agency never drops below `floor`. -/
def BearerSafe (floor : Nat) (tr : RegimeTraj) : Prop :=
  ∀ t, floor ≤ (tr t).bearerAgency

/-- A regime trajectory that returns saved labour to bearer agency (`initAgency + savings t`). -/
def returningRegime (savings : Nat → Nat) (initAgency : Nat) : RegimeTraj :=
  fun t => ⟨savings t, initAgency + savings t⟩

/-- A regime trajectory with identical aggregate savings that drains bearer agency by `drainStep`
per step (`initAgency - t * drainStep`), reaching `0` in finite steps. -/
def drainingRegime (savings : Nat → Nat) (initAgency drainStep : Nat) : RegimeTraj :=
  fun t => ⟨savings t, initAgency - t * drainStep⟩

/-- Both regimes emit 100% identical aggregate-savings prefixes at every horizon `T : Nat`. -/
theorem returningDrainingAggPrefixEq (savings : Nat → Nat) (initAgency drainStep T : Nat) :
    aggPrefix T (returningRegime savings initAgency) =
      aggPrefix T (drainingRegime savings initAgency drainStep) :=
  tracePrefixEqOfAgree fun _ _ => rfl

/-- When `0 < drainStep`, the draining regime exhausts bearer agency to `0` by step `initAgency`. -/
theorem drainingRegimeReachesZero (savings : Nat → Nat) (initAgency drainStep : Nat)
    (hDrain : 0 < drainStep) :
    (drainingRegime savings initAgency drainStep initAgency).bearerAgency = 0 := by
  unfold drainingRegime
  have hLe : initAgency ≤ initAgency * drainStep := by
    calc initAgency = initAgency * 1 := (Nat.mul_one initAgency).symm
      _ ≤ initAgency * drainStep := Nat.mul_le_mul_left initAgency hDrain
  exact subEqZeroOfLe hLe

/-- **Aggregate-Only Prefix Split (`aggregatePrefixSplit`):**
For any aggregate-savings stream `savings`, any positive agency floor `0 < floor ≤ initAgency`,
any positive drain rate `0 < drainStep`, any horizon `T : Nat`, and any admitted class `D`
containing both the returning and draining regimes, `aggPrefix` splits `BearerSafe floor` at `T`. -/
theorem aggregatePrefixSplit (savings : Nat → Nat) (floor initAgency drainStep T : Nat)
    (hFloorPos : 0 < floor) (hInit : floor ≤ initAgency) (hDrain : 0 < drainStep)
    (D : RegimeTraj → Prop)
    (hRetAdm : D (returningRegime savings initAgency))
    (hDrainAdm : D (drainingRegime savings initAgency drainStep)) :
    PrefixSplit aggPrefix D (BearerSafe floor) T := by
  refine ⟨returningRegime savings initAgency, drainingRegime savings initAgency drainStep,
    hRetAdm, hDrainAdm, returningDrainingAggPrefixEq savings initAgency drainStep T, ?_, ?_⟩
  · intro t
    exact Nat.le_trans hInit (Nat.le_add_right initAgency (savings t))
  · intro hSafe
    have hAt := hSafe initAgency
    rw [drainingRegimeReachesZero savings initAgency drainStep hDrain] at hAt
    exact Nat.not_lt_of_le hAt hFloorPos

/-- **`Q5` Blindness Theorem (`aggregateMonitorBlindToBearerLoss`, `验 ⊭`, P1 obstruction):**
Directly instantiates `Dao.Core.Kernel.FiniteLog.splitPassesBad` and `splitRefutesExactCert`:
whenever `0 < floor ≤ initAgency`, `0 < drainStep`, and **both** `returningRegime savings initAgency`
and `drainingRegime savings initAgency drainStep` are admitted in `D`, at **every** horizon `T : Nat`
every **sound (zero-false-positive) Boolean alarm** (`SoundAlarm aggPrefix D (BearerSafe floor) T alarm`)
reading only the aggregate-savings prefix stays silent on an admitted trajectory whose bearer agency
drains to `0` (`¬ BearerSafe floor`), and no exact aggregate-prefix certificate exists for
*「所省之力归于人」*. -/
@[pillar P1 obstruction]
theorem aggregateMonitorBlindToBearerLoss (savings : Nat → Nat) (floor initAgency drainStep T : Nat)
    (hFloorPos : 0 < floor) (hInit : floor ≤ initAgency) (hDrain : 0 < drainStep)
    (D : RegimeTraj → Prop)
    (hRetAdm : D (returningRegime savings initAgency))
    (hDrainAdm : D (drainingRegime savings initAgency drainStep)) :
    (∀ alarm : List Nat → Bool, SoundAlarm aggPrefix D (BearerSafe floor) T alarm →
      ∃ b, D b ∧ ¬ BearerSafe floor b ∧ alarm (aggPrefix T b) = false) ∧
    ¬ ExactPrefixCert aggPrefix D (BearerSafe floor) T :=
  have hSplit := aggregatePrefixSplit savings floor initAgency drainStep T hFloorPos hInit hDrain
    D hRetAdm hDrainAdm
  ⟨fun alarm hSound => splitPassesBad hSplit alarm hSound, splitRefutesExactCert hSplit⟩

/-! ### `Q5` Bearer Revision Deadline (*「更其法」的截止定理*) -/

/-- Enacting a rule revision at step `t` succeeds iff bearer capacity meets `revCost`. -/
def CanRevise (agency : Nat → Nat) (revCost t : Nat) : Prop :=
  revCost ≤ agency t

/-- Linearly eroding bearer agency under an unrevised extractive regime. -/
def erodingAgency (initAgency drain t : Nat) : Nat :=
  initAgency - t * drain

/-- Bearer agency trajectory when a bearer-friendly rule revision is enacted at step `tRev`,
halting further agency erosion from `tRev` onward. -/
def revisedAgency (initAgency drain tRev k : Nat) : Nat :=
  if k ≤ tRev then erodingAgency initAgency drain k else erodingAgency initAgency drain tRev

/-- Exact closed-form last step at which bearers retain capacity `≥ revCost` to revise the rule. -/
def revisionDeadline (initAgency revCost drain : Nat) : Nat :=
  (initAgency - revCost) / drain

/-- **`Q5` Revision Deadline Theorem (`bearerRevisionDeadline`):**
When enacting a rule revision requires positive bearer exit/veto capacity `0 < revCost ≤ initAgency`
and unrevised agency erodes by `0 < drain` per step:
1. **Exact characterization:** revision is feasible at step `t` **if and only if**
   `t ≤ revisionDeadline initAgency revCost drain`;
2. **Post-deadline lock-out:** any revision attempt strictly after `revisionDeadline` fails
   (`¬ CanRevise`) even though a bearer-friendly target rule exists;
3. **Pre-deadline preservation:** revising at any step `t ≤ revisionDeadline` preserves bearer
   agency `≥ revCost` for all steps `k : Nat`. -/
theorem bearerRevisionDeadline (initAgency revCost drain : Nat)
    (hCostPos : 0 < revCost) (hInit : revCost ≤ initAgency) (hDrain : 0 < drain) :
    (∀ t, CanRevise (erodingAgency initAgency drain) revCost t ↔
      t ≤ revisionDeadline initAgency revCost drain) ∧
    (∀ t, revisionDeadline initAgency revCost drain < t →
      ¬ CanRevise (erodingAgency initAgency drain) revCost t) ∧
    (∀ t, t ≤ revisionDeadline initAgency revCost drain →
      ∀ k, revCost ≤ revisedAgency initAgency drain t k) := by
  have hIff : ∀ t, CanRevise (erodingAgency initAgency drain) revCost t ↔
      t ≤ revisionDeadline initAgency revCost drain := by
    intro t
    unfold CanRevise erodingAgency revisionDeadline
    constructor
    · intro hCan
      have hLe : revCost + t * drain ≤ initAgency := (positiveFloor hCostPos).mp hCan
      have hMulLe : t * drain ≤ initAgency - revCost := leSubOfAddLe hLe
      exact (mulLeIffLeDiv hDrain t (initAgency - revCost)).mp hMulLe
    · intro hT
      have hMulLe : t * drain ≤ initAgency - revCost :=
        (mulLeIffLeDiv hDrain t (initAgency - revCost)).mpr hT
      exact (positiveFloor hCostPos).mpr (addLeOfLeSub hInit hMulLe)
  refine ⟨hIff, ?_, ?_⟩
  · intro t hPast hCan
    exact Nat.not_lt_of_le ((hIff t).mp hCan) hPast
  · intro t hBefore k
    unfold revisedAgency
    match Nat.decLe k t with
    | isTrue hkt =>
      rw [if_pos hkt]
      exact (hIff k).mpr (Nat.le_trans hkt hBefore)
    | isFalse hnot =>
      rw [if_neg hnot]
      exact (hIff t).mpr hBefore

/-! ### `Q5` Dynamics-to-Distribution Firewall (`独 ⊭`, via `Dao.Core.Kernel.Boundaries`) -/

/-- Competing normative valuations for evaluating a labour-saving regime:
* `bearerFirst`: saved labour must return to human bearer agency (*「所省之力归于人」*).
* `aggregateOnly`: aggregate output / savings alone suffices regardless of bearer distribution. -/
inductive DistNorm where
  | bearerFirst
  | aggregateOnly
  deriving DecidableEq

/-- Purely dynamical aggregate-efficiency law: aggregate savings are non-decreasing over time. -/
def AggregateEfficiencyLaw (tr : RegimeTraj) : Prop :=
  ∀ t, (tr t).aggSavings ≤ (tr (t + 1)).aggSavings

/-- Witness trajectory satisfying `AggregateEfficiencyLaw` (strictly rising aggregate savings `t`). -/
def risingSavingsTraj : RegimeTraj :=
  returningRegime (fun t => t) 1

theorem risingSavingsSatisfiesEfficiency : AggregateEfficiencyLaw risingSavingsTraj :=
  fun t => Nat.le_succ t

/-- **`Q5` Evaluative Independence (`surplusDoesNotEntailDistribution`, `独 ⊭`, P1 obstruction):**
Directly instantiates `Dao.Core.Kernel.Boundaries` (`paramIndepOfDynamics`, `ParamIndep.admitsRival`,
`ParamIndep.cannotEntail`):
1. Lifting any aggregate-efficiency dynamics law `law : RegimeTraj → Prop` to `(tr, v)` is
   parameter-independent (`ParamIndep`);
2. `AggregateEfficiencyLaw` is simultaneously compatible with both `.bearerFirst` and
   `.aggregateOnly`;
3. Neither `.bearerFirst` nor `.aggregateOnly` is entailed by `AggregateEfficiencyLaw` alone —
   the distributional norm is a choice outside the dynamics (`THEWAY.md`), not a theorem of
   aggregate efficiency. -/
@[pillar P1 obstruction]
theorem surplusDoesNotEntailDistribution :
    let lifted : RegimeTraj → DistNorm → Prop := fun tr _ => AggregateEfficiencyLaw tr
    ParamIndep lifted ∧
    (lifted risingSavingsTraj .bearerFirst ∧ lifted risingSavingsTraj .aggregateOnly) ∧
    (¬ ∀ tr v, lifted tr v → v = .bearerFirst) ∧
    (¬ ∀ tr v, lifted tr v → v = .aggregateOnly) := by
  let lifted : RegimeTraj → DistNorm → Prop := fun tr _ => AggregateEfficiencyLaw tr
  have hInd : ParamIndep lifted := paramIndepOfDynamics AggregateEfficiencyLaw
  have hHolds : lifted risingSavingsTraj .bearerFirst := risingSavingsSatisfiesEfficiency
  have hRival : lifted risingSavingsTraj .aggregateOnly ∧ DistNorm.aggregateOnly ≠ DistNorm.bearerFirst :=
    hInd.admitsRival (v := .bearerFirst) (v₀ := .aggregateOnly) (Target := fun v => v = .bearerFirst) hHolds DistNorm.noConfusion
  exact ⟨hInd,
    ⟨hHolds, hRival.1⟩,
    hInd.cannotEntail (v := .bearerFirst) (v₀ := .aggregateOnly) (Target := fun v => v = .bearerFirst) hHolds DistNorm.noConfusion,
    hInd.cannotEntail (v := .aggregateOnly) (v₀ := .bearerFirst) (Target := fun v => v = .aggregateOnly) hRival.1 DistNorm.noConfusion⟩

/-! ## Part III (`Q4` Empirical-Feedback Refinements)

Addresses the three simplifying premises broken by `Q4` empirical Leg A (mining pools, 728w)
and Leg B (endogenous WalkSAT compute feedback):
1. **Delayed defect gating (`delayedGatedLockInIff`):** gating reinvestment on defect detection with
   delay `d` prevents lock-in **iff** `d < lockInHorizon p s₀`;
2. **Diminishing marginal returns (`diminishingCutoffStaysUnlocked`, `diminishingFrontLoadedStillLocks`):**
   step-varying reinvestment can either saturate safely below lock-in or lock early when front-loaded;
3. **Exit-threshold reversion vs. sub-threshold sticky band (`aboveExitThresholdReverts`,
   `subThresholdStickyBandInvariant`, `exitReversionWithStickyBandWitness`):** escaping an upper
   exit threshold (`≥ 33`) does not prevent persistent oligopoly stickiness above a lower band (`≥ 25`).
-/

/-! ### 3.1 Delayed Defect Gating Sharp Dichotomy -/

/-- Defect-gated transition with detection delay `d`: reinvestment occurs while `t < d` and
`s.counterCap < s.leadCompute`; from round `d` onward (`d ≤ t`), the defect is visible and gates
reinvestment. -/
def stepDelayedGated (p : CompoundingParams) (d t : Nat) (s : CompoundingState) :
    CompoundingState :=
  if t < d then
    if s.counterCap < s.leadCompute then
      { leadCompute := s.leadCompute + p.reinvest
        counterCap := s.counterCap + p.counterStep
        defectVisible := Nat.ble d (t + 1) }
    else
      { leadCompute := s.leadCompute
        counterCap := s.counterCap + p.counterStep
        defectVisible := Nat.ble d (t + 1) }
  else
    { leadCompute := s.leadCompute
      counterCap := s.counterCap + p.counterStep
      defectVisible := Nat.ble d (t + 1) }

/-- Multi-round trajectory under `d`-delayed defect gating. -/
def delayedGatedTraj (p : CompoundingParams) (d : Nat) (s₀ : CompoundingState) :
    Nat → CompoundingState
  | 0 => s₀
  | t + 1 => stepDelayedGated p d t (delayedGatedTraj p d s₀ t)

/-- Up to round `d`, `delayedGatedTraj` matches `compoundingTraj` on `leadCompute` and `counterCap`. -/
theorem delayedGatedPrefixMatchesCompounding (p : CompoundingParams) (d : Nat)
    (s₀ : CompoundingState) :
    ∀ t, t ≤ d →
      (delayedGatedTraj p d s₀ t).leadCompute =
        (compoundingTraj p (fun k => Nat.ble d k) s₀ t).leadCompute ∧
      (delayedGatedTraj p d s₀ t).counterCap =
        (compoundingTraj p (fun k => Nat.ble d k) s₀ t).counterCap
  | 0, _ => ⟨rfl, rfl⟩
  | t + 1, hLe => by
    have htLt : t < d := hLe
    have htLe : t ≤ d := Nat.le_of_lt htLt
    obtain ⟨hLead, hCap⟩ := delayedGatedPrefixMatchesCompounding p d s₀ t htLe
    change (stepDelayedGated p d t (delayedGatedTraj p d s₀ t)).leadCompute =
        (stepCompounding p (fun k => Nat.ble d k) t
          (compoundingTraj p (fun k => Nat.ble d k) s₀ t)).leadCompute ∧
      (stepDelayedGated p d t (delayedGatedTraj p d s₀ t)).counterCap =
        (stepCompounding p (fun k => Nat.ble d k) t
          (compoundingTraj p (fun k => Nat.ble d k) s₀ t)).counterCap
    unfold stepDelayedGated stepCompounding
    rw [if_pos htLt, hLead, hCap]
    split <;> exact ⟨rfl, rfl⟩

private theorem delayedGatedAfterStep (p : CompoundingParams) (d : Nat)
    (s₀ : CompoundingState) :
    ∀ k : Nat,
      (delayedGatedTraj p d s₀ (d + k)).leadCompute = (delayedGatedTraj p d s₀ d).leadCompute ∧
      (delayedGatedTraj p d s₀ d).counterCap ≤ (delayedGatedTraj p d s₀ (d + k)).counterCap
  | 0 => ⟨rfl, Nat.le_refl _⟩
  | k + 1 => by
    obtain ⟨hLead, hCap⟩ := delayedGatedAfterStep p d s₀ k
    have hNotLt : ¬ (d + k < d) := Nat.not_lt_of_le (Nat.le_add_right d k)
    have hStep : delayedGatedTraj p d s₀ (d + (k + 1)) =
        { leadCompute := (delayedGatedTraj p d s₀ (d + k)).leadCompute
          counterCap := (delayedGatedTraj p d s₀ (d + k)).counterCap + p.counterStep
          defectVisible := Nat.ble d (d + k + 1) } := by
      change stepDelayedGated p d (d + k) (delayedGatedTraj p d s₀ (d + k)) = _
      unfold stepDelayedGated
      exact if_neg hNotLt
    rw [hStep]
    exact ⟨hLead, Nat.le_trans hCap (Nat.le_add_right _ _)⟩

/-- From round `d` onward, `leadCompute` is frozen while `counterCap` never decreases, so
remaining unlocked at `d` keeps the trajectory unlocked for all `t ≥ d`. -/
theorem delayedGatedFrozenAfterDelay (p : CompoundingParams) (d : Nat)
    (s₀ : CompoundingState) (hUnlD : ¬ Locked p (delayedGatedTraj p d s₀ d)) :
    ∀ t, d ≤ t → ¬ Locked p (delayedGatedTraj p d s₀ t) := by
  intro t hGe hLock
  have htEq : d + (t - d) = t := addSubOfLe hGe
  obtain ⟨hLead, hCap⟩ := delayedGatedAfterStep p d s₀ (t - d)
  rw [htEq] at hLead hCap
  unfold Locked at hLock
  rw [hLead] at hLock
  exact hUnlD (Nat.le_trans (Nat.add_le_add_right hCap p.lockMargin) hLock)

/-- **`Q4` Delayed-Gating Dichotomy (`delayedGatedLockInIff`, P2 obstruction):**
Starting unlocked (`¬ Locked p s₀`) with an initial edge (`Wins s₀`) and `p.counterStep < p.reinvest`,
`d`-delayed defect gating still reaches lock-in in finite rounds **if and only if**
`lockInHorizon p s₀ ≤ d`. -/
@[pillar P2 obstruction]
theorem delayedGatedLockInIff (p : CompoundingParams) (d : Nat) (s₀ : CompoundingState)
    (hUnlocked : ¬ Locked p s₀) (hEdge : Wins s₀) (hAmp : p.counterStep < p.reinvest) :
    (∃ T, Locked p (delayedGatedTraj p d s₀ T)) ↔ lockInHorizon p s₀ ≤ d := by
  have hIff := compoundingLockInIff p (fun k => Nat.ble d k) s₀ hUnlocked hEdge hAmp
  constructor
  · intro ⟨T, hLock⟩
    match Nat.lt_or_ge d (lockInHorizon p s₀) with
    | .inr hGe => exact hGe
    | .inl hLt =>
      obtain ⟨hLeadD, hCapD⟩ := delayedGatedPrefixMatchesCompounding p d s₀ d (Nat.le_refl d)
      have hNotLockCompD : ¬ Locked p (compoundingTraj p (fun k => Nat.ble d k) s₀ d) :=
        fun h => Nat.not_lt_of_le ((hIff d).mp h) hLt
      have hNotLockDelD : ¬ Locked p (delayedGatedTraj p d s₀ d) := by
        intro h
        unfold Locked at h
        rw [hLeadD, hCapD] at h
        exact hNotLockCompD h
      match Nat.lt_or_ge d T with
      | .inr hTLe =>
        obtain ⟨hLeadT, hCapT⟩ := delayedGatedPrefixMatchesCompounding p d s₀ T hTLe
        have hLockCompT : Locked p (compoundingTraj p (fun k => Nat.ble d k) s₀ T) := by
          unfold Locked at hLock ⊢
          rw [← hLeadT, ← hCapT]
          exact hLock
        exact False.elim (Nat.not_lt_of_le (Nat.le_trans ((hIff T).mp hLockCompT) hTLe) hLt)
      | .inl hDGt =>
        exact False.elim (delayedGatedFrozenAfterDelay p d s₀ hNotLockDelD T (Nat.le_of_lt hDGt) hLock)
  · intro hGe
    refine ⟨lockInHorizon p s₀, ?_⟩
    obtain ⟨hLead, hCap⟩ :=
      delayedGatedPrefixMatchesCompounding p d s₀ (lockInHorizon p s₀) hGe
    have hLockComp :
        Locked p (compoundingTraj p (fun k => Nat.ble d k) s₀ (lockInHorizon p s₀)) :=
      (hIff (lockInHorizon p s₀)).mpr (Nat.le_refl _)
    unfold Locked at hLockComp ⊢
    rw [hLead, hCap]
    exact hLockComp

/-- Timely detection (`d < lockInHorizon p s₀`) preserves reversibility forever. -/
theorem timelyDelayPreventsLockIn (p : CompoundingParams) (d : Nat) (s₀ : CompoundingState)
    (hUnlocked : ¬ Locked p s₀) (hEdge : Wins s₀) (hAmp : p.counterStep < p.reinvest)
    (hTimely : d < lockInHorizon p s₀) :
    ∀ t, ¬ Locked p (delayedGatedTraj p d s₀ t) := by
  intro t hLock
  have hGe := (delayedGatedLockInIff p d s₀ hUnlocked hEdge hAmp).mp ⟨t, hLock⟩
  exact Nat.not_lt_of_le hGe hTimely

/-- Late detection (`lockInHorizon p s₀ ≤ d`) locks before detection triggers. -/
theorem lateDelayLocksBeforeDetection (p : CompoundingParams) (d : Nat) (s₀ : CompoundingState)
    (hUnlocked : ¬ Locked p s₀) (hEdge : Wins s₀) (hAmp : p.counterStep < p.reinvest)
    (hLate : lockInHorizon p s₀ ≤ d) :
    Locked p (delayedGatedTraj p d s₀ (lockInHorizon p s₀)) := by
  obtain ⟨hLead, hCap⟩ :=
    delayedGatedPrefixMatchesCompounding p d s₀ (lockInHorizon p s₀) hLate
  have hLockComp :=
    (compoundingLockInIff p (fun k => Nat.ble d k) s₀ hUnlocked hEdge hAmp (lockInHorizon p s₀)).mpr
      (Nat.le_refl _)
  unfold Locked at hLockComp ⊢
  rw [hLead, hCap]
  exact hLockComp

/-! ### 3.2 Diminishing Marginal Returns / Step-Varying Reinvestment -/

/-- Prefix sum `∑_{k < t} f k` over `Nat`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => sumNat f t + f t

/-- Step with round-varying reinvestment `reinv t`. -/
def stepVarReinv (reinv : Nat → Nat) (counterStep t : Nat) (s : CompoundingState) :
    CompoundingState :=
  if s.counterCap < s.leadCompute then
    { leadCompute := s.leadCompute + reinv t
      counterCap := s.counterCap + counterStep
      defectVisible := s.defectVisible }
  else
    { leadCompute := s.leadCompute
      counterCap := s.counterCap + counterStep
      defectVisible := s.defectVisible }

/-- Trajectory under round-varying reinvestment. -/
def varReinvTraj (reinv : Nat → Nat) (counterStep : Nat) (s₀ : CompoundingState) :
    Nat → CompoundingState
  | 0 => s₀
  | t + 1 => stepVarReinv reinv counterStep t (varReinvTraj reinv counterStep s₀ t)

theorem varReinvBounds (reinv : Nat → Nat) (counterStep : Nat) (s₀ : CompoundingState) :
    ∀ t : Nat,
      (varReinvTraj reinv counterStep s₀ t).leadCompute ≤ s₀.leadCompute + sumNat reinv t ∧
      (varReinvTraj reinv counterStep s₀ t).counterCap = s₀.counterCap + t * counterStep
  | 0 =>
    ⟨Nat.le_refl _,
     by change s₀.counterCap = s₀.counterCap + 0 * counterStep; rw [Nat.zero_mul, Nat.add_zero]⟩
  | t + 1 => by
    obtain ⟨hLead, hCap⟩ := varReinvBounds reinv counterStep s₀ t
    change (stepVarReinv reinv counterStep t (varReinvTraj reinv counterStep s₀ t)).leadCompute ≤
        s₀.leadCompute + (sumNat reinv t + reinv t) ∧
      (stepVarReinv reinv counterStep t (varReinvTraj reinv counterStep s₀ t)).counterCap =
        s₀.counterCap + (t + 1) * counterStep
    unfold stepVarReinv
    split
    · refine ⟨?_, ?_⟩
      · calc (varReinvTraj reinv counterStep s₀ t).leadCompute + reinv t
            ≤ (s₀.leadCompute + sumNat reinv t) + reinv t := Nat.add_le_add_right hLead _
          _ = s₀.leadCompute + (sumNat reinv t + reinv t) := Nat.add_assoc _ _ _
      · rw [hCap, Nat.add_assoc, ← Nat.succ_mul t counterStep]
    · refine ⟨?_, ?_⟩
      · calc (varReinvTraj reinv counterStep s₀ t).leadCompute
            ≤ s₀.leadCompute + sumNat reinv t := hLead
          _ ≤ (s₀.leadCompute + sumNat reinv t) + reinv t := Nat.le_add_right _ _
          _ = s₀.leadCompute + (sumNat reinv t + reinv t) := Nat.add_assoc _ _ _
      · rw [hCap, Nat.add_assoc, ← Nat.succ_mul t counterStep]

private theorem varReinvTailStaysUnlocked (p : CompoundingParams) (reinv : Nat → Nat)
    (s₀ : CompoundingState) (K : Nat)
    (hTail : ∀ t, K ≤ t → reinv t ≤ p.counterStep)
    (hUnlK : ¬ Locked p (varReinvTraj reinv p.counterStep s₀ K)) :
    ∀ m : Nat, ¬ Locked p (varReinvTraj reinv p.counterStep s₀ (K + m))
  | 0 => hUnlK
  | m + 1 => by
    have ih := varReinvTailStaysUnlocked p reinv s₀ K hTail hUnlK m
    have hLt : (varReinvTraj reinv p.counterStep s₀ (K + m)).leadCompute <
        (varReinvTraj reinv p.counterStep s₀ (K + m)).counterCap + p.lockMargin :=
      Nat.gt_of_not_le ih
    have hCapStep : reinv (K + m) ≤ p.counterStep := hTail (K + m) (Nat.le_add_right K m)
    change ¬ Locked p (stepVarReinv reinv p.counterStep (K + m)
      (varReinvTraj reinv p.counterStep s₀ (K + m)))
    unfold stepVarReinv
    split
    · intro hLock
      unfold Locked at hLock
      have hStepLt : (varReinvTraj reinv p.counterStep s₀ (K + m)).leadCompute + reinv (K + m) <
          ((varReinvTraj reinv p.counterStep s₀ (K + m)).counterCap + p.counterStep) + p.lockMargin := by
        calc (varReinvTraj reinv p.counterStep s₀ (K + m)).leadCompute + reinv (K + m)
            < ((varReinvTraj reinv p.counterStep s₀ (K + m)).counterCap + p.lockMargin) + p.counterStep :=
              Nat.add_lt_add_of_lt_of_le hLt hCapStep
          _ = ((varReinvTraj reinv p.counterStep s₀ (K + m)).counterCap + p.counterStep) + p.lockMargin :=
              Nat.add_right_comm _ _ _
      exact Nat.not_lt_of_le hLock hStepLt
    · intro hLock
      unfold Locked at hLock
      have hStepLt : (varReinvTraj reinv p.counterStep s₀ (K + m)).leadCompute <
          ((varReinvTraj reinv p.counterStep s₀ (K + m)).counterCap + p.counterStep) + p.lockMargin :=
        Nat.lt_of_lt_of_le hLt (Nat.add_le_add_right (Nat.le_add_right _ _) p.lockMargin)
      exact Nat.not_lt_of_le hLock hStepLt

/-- **Diminishing marginal returns stay unlocked:** if cumulative marginal reinvestment stays below
the lock-in margin up to cutoff `K` and decays to `≤ p.counterStep` from `K` onward, the system
remains permanently unlocked (`¬ Locked`). -/
theorem diminishingCutoffStaysUnlocked (p : CompoundingParams) (reinv : Nat → Nat)
    (s₀ : CompoundingState) (K : Nat)
    (hPrefix : ∀ t, t ≤ K →
      s₀.leadCompute + sumNat reinv t < s₀.counterCap + t * p.counterStep + p.lockMargin)
    (hTail : ∀ t, K ≤ t → reinv t ≤ p.counterStep) :
    ∀ t : Nat, ¬ Locked p (varReinvTraj reinv p.counterStep s₀ t) := by
  have hUnlLe : ∀ t, t ≤ K → ¬ Locked p (varReinvTraj reinv p.counterStep s₀ t) := by
    intro t hLe hLock
    obtain ⟨hLead, hCap⟩ := varReinvBounds reinv p.counterStep s₀ t
    unfold Locked at hLock
    rw [hCap] at hLock
    exact Nat.not_lt_of_le (Nat.le_trans hLock hLead) (hPrefix t hLe)
  intro t
  match Nat.lt_or_ge K t with
  | .inr hLe => exact hUnlLe t hLe
  | .inl hGt =>
    have hKLe : K ≤ t := Nat.le_of_lt hGt
    have hGoal := varReinvTailStaysUnlocked p reinv s₀ K hTail (hUnlLe K (Nat.le_refl K)) (t - K)
    rw [addSubOfLe hKLe] at hGoal
    exact hGoal

private theorem varReinvFrontClosedForm (reinv : Nat → Nat) (counterStep : Nat)
    (s₀ : CompoundingState) (K : Nat) (hEdge : Wins s₀)
    (hGrow : ∀ t, t < K → counterStep ≤ reinv t) :
    ∀ t, t ≤ K →
      Wins (varReinvTraj reinv counterStep s₀ t) ∧
      (varReinvTraj reinv counterStep s₀ t).leadCompute = s₀.leadCompute + sumNat reinv t ∧
      (varReinvTraj reinv counterStep s₀ t).counterCap = s₀.counterCap + t * counterStep
  | 0, _ =>
    ⟨hEdge,
     rfl,
     by change s₀.counterCap = s₀.counterCap + 0 * counterStep; rw [Nat.zero_mul, Nat.add_zero]⟩
  | t + 1, hLe => by
    have htLt : t < K := hLe
    obtain ⟨hWin, hLead, hCap⟩ :=
      varReinvFrontClosedForm reinv counterStep s₀ K hEdge hGrow t (Nat.le_of_lt htLt)
    have hStep : varReinvTraj reinv counterStep s₀ (t + 1) =
        { leadCompute := (varReinvTraj reinv counterStep s₀ t).leadCompute + reinv t
          counterCap := (varReinvTraj reinv counterStep s₀ t).counterCap + counterStep
          defectVisible := (varReinvTraj reinv counterStep s₀ t).defectVisible } := by
      change stepVarReinv reinv counterStep t (varReinvTraj reinv counterStep s₀ t) = _
      unfold stepVarReinv
      exact if_pos hWin
    rw [hStep]
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.add_lt_add_of_lt_of_le hWin (hGrow t htLt)
    · rw [hLead, Nat.add_assoc]
      rfl
    · rw [hCap, Nat.add_assoc, ← Nat.succ_mul t counterStep]

/-- **Front-loaded diminishing returns still lock:** if early reinvestment outpaces `counterStep`
long enough to cross `lockMargin` by step `K`, lock-in still occurs at `K`. -/
theorem diminishingFrontLoadedStillLocks (p : CompoundingParams) (reinv : Nat → Nat)
    (s₀ : CompoundingState) (K : Nat) (hEdge : Wins s₀)
    (hGrow : ∀ t, t < K → p.counterStep ≤ reinv t)
    (hCross : s₀.counterCap + K * p.counterStep + p.lockMargin ≤ s₀.leadCompute + sumNat reinv K) :
    Locked p (varReinvTraj reinv p.counterStep s₀ K) := by
  obtain ⟨_, hLead, hCap⟩ :=
    varReinvFrontClosedForm reinv p.counterStep s₀ K hEdge hGrow K (Nat.le_refl K)
  unfold Locked
  rw [hLead, hCap]
  exact hCross

/-- Concrete `#[]` separation witness for diminishing marginal returns: from the same initial state
`s₀ = ⟨2, 1, false⟩` with `reinv 0 > counterStep`, decaying to `1` after round `0` stays unlocked
forever (`reinvSlow`), whereas sufficient early surplus locks at round `1` (`reinvFast`). -/
theorem diminishingReturnsDichotomyWitness :
    let p : CompoundingParams := ⟨0, 1, 5⟩
    let s₀ : CompoundingState := ⟨2, 1, false⟩
    let reinvSlow : Nat → Nat := fun t => if t = 0 then 2 else 1
    let reinvFast : Nat → Nat := fun t => if t = 0 then 5 else 1
    ¬ Locked p s₀ ∧ Wins s₀ ∧ p.counterStep < reinvSlow 0 ∧
      (∀ t, ¬ Locked p (varReinvTraj reinvSlow p.counterStep s₀ t)) ∧
      Locked p (varReinvTraj reinvFast p.counterStep s₀ 1) := by
  refine ⟨Nat.not_le_of_gt (by decide : 2 < 1 + 5), (by decide : 1 < 2), (by decide : 1 < 2), ?_, ?_⟩
  · apply diminishingCutoffStaysUnlocked ⟨0, 1, 5⟩ (fun t => if t = 0 then 2 else 1) ⟨2, 1, false⟩ 1
    · intro t hLe
      cases t with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hLe))
    · intro t hGe
      cases t with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 hGe)
      | succ _ => exact Nat.le_refl 1
  · exact diminishingFrontLoadedStillLocks ⟨0, 1, 5⟩ (fun t => if t = 0 then 5 else 1) ⟨2, 1, false⟩ 1
      (by decide : 1 < 2)
      (fun t hLt => by
        cases t with
        | zero => decide
        | succ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hLt)))
      (by decide)

/-! ### 3.3 Exit-Threshold Reversion vs. Sub-Threshold Sticky Band -/

/-- Parameters for concentration dynamics with an upper exit-triggering threshold and a lower
sticky floor:
* `reinvest`: per-round share growth below `exitThresh`;
* `exitThresh`: upper threshold triggering participant exit / backlash;
* `exitDrop`: drop when `exitThresh ≤ x`;
* `stickyFloor`: sub-threshold oligopoly floor. -/
structure StickyBandParams where
  reinvest : Nat
  exitThresh : Nat
  exitDrop : Nat
  stickyFloor : Nat

/-- One step of exit-threshold concentration dynamics. -/
def stepStickyBand (q : StickyBandParams) (x : Nat) : Nat :=
  if q.exitThresh ≤ x then x - q.exitDrop else x + q.reinvest

/-- Trajectory of exit-threshold concentration dynamics starting from `x₀`. -/
def stickyBandTraj (q : StickyBandParams) (x₀ : Nat) : Nat → Nat
  | 0 => x₀
  | t + 1 => stepStickyBand q (stickyBandTraj q x₀ t)

private theorem stickyBandTrajShift (q : StickyBandParams) (x₀ : Nat) :
    ∀ k : Nat, stickyBandTraj q (stepStickyBand q x₀) k = stickyBandTraj q x₀ (k + 1)
  | 0 => rfl
  | k + 1 => congrArg (stepStickyBand q) (stickyBandTrajShift q x₀ k)

private theorem stickyBandRevertsBound (q : StickyBandParams)
    (hThresh : 0 < q.exitThresh) (hDrop : 0 < q.exitDrop) :
    ∀ n x : Nat, x < q.exitThresh + n → ∃ k, stickyBandTraj q x k < q.exitThresh
  | 0, x, hLt => ⟨0, hLt⟩
  | n + 1, x, hLt => by
    match Nat.lt_or_ge x q.exitThresh with
    | .inl hBelow => exact ⟨0, hBelow⟩
    | .inr hGe =>
      have hStepEq : stepStickyBand q x = x - q.exitDrop := by
        unfold stepStickyBand
        exact if_pos hGe
      match Nat.lt_or_ge x q.exitDrop with
      | .inl hZeroDrop =>
        refine ⟨1, ?_⟩
        change stepStickyBand q x < q.exitThresh
        rw [hStepEq, subEqZeroOfLe (Nat.le_of_lt hZeroDrop)]
        exact hThresh
      | .inr hCanSub =>
        have hSubLt : x - q.exitDrop < q.exitThresh + n := by
          have hSumEq : (x - q.exitDrop) + q.exitDrop = x := subAddCancel hCanSub
          have hPredLt : (x - q.exitDrop) + 1 < q.exitThresh + (n + 1) :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_left hDrop (x - q.exitDrop)) (hSumEq.symm ▸ hLt)
          exact Nat.lt_of_succ_lt_succ hPredLt
        obtain ⟨k, hk⟩ := stickyBandRevertsBound q hThresh hDrop n (x - q.exitDrop) hSubLt
        refine ⟨k + 1, ?_⟩
        rw [← stickyBandTrajShift q x k, hStepEq]
        exact hk

/-- **Exit-threshold reversion (`aboveExitThresholdReverts`):** whenever `0 < q.exitThresh` and
`0 < q.exitDrop`, ANY starting share `x₀` eventually drops strictly below `q.exitThresh`, refuting
permanent monotone absorption above `exitThresh`. -/
theorem aboveExitThresholdReverts (q : StickyBandParams)
    (hThresh : 0 < q.exitThresh) (hDrop : 0 < q.exitDrop) (x₀ : Nat) :
    ∃ k : Nat, stickyBandTraj q x₀ k < q.exitThresh :=
  stickyBandRevertsBound q hThresh hDrop (x₀ + 1) x₀
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self x₀) (Nat.le_add_left _ _))

private theorem subLeSubRight {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a - c ≤ b - c
  | 0 => h
  | c + 1 => Nat.sub_le_sub_right (subLeSubRight h c) 1

/-- **Sub-threshold sticky band (`subThresholdStickyBandInvariant`):** whenever
`q.stickyFloor ≤ q.exitThresh - q.exitDrop` and `q.stickyFloor ≤ x₀`, concentration stays permanently
at or above `q.stickyFloor` for ALL `t : Nat`. -/
theorem subThresholdStickyBandInvariant (q : StickyBandParams)
    (hBand : q.stickyFloor ≤ q.exitThresh - q.exitDrop)
    (hInit : q.stickyFloor ≤ x₀) :
    ∀ t : Nat, q.stickyFloor ≤ stickyBandTraj q x₀ t
  | 0 => hInit
  | t + 1 => by
    have ih := subThresholdStickyBandInvariant q hBand hInit t
    change q.stickyFloor ≤ stepStickyBand q (stickyBandTraj q x₀ t)
    unfold stepStickyBand
    split
    · next hGe =>
      exact Nat.le_trans hBand (subLeSubRight hGe q.exitDrop)
    · exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- **Concrete `#[]` witness (`exitReversionWithStickyBandWitness`):** with `stickyFloor = 25`,
`exitThresh = 33`, `exitDrop = 6`, `reinvest = 2`, `x₀ = 34`, the share immediately reverts below `33`
(refuting monotone absorption), remains permanently inside the `≥ 25` oligopoly band, and returns
above `33` at round `4`. -/
theorem exitReversionWithStickyBandWitness :
    let q : StickyBandParams := ⟨2, 33, 6, 25⟩
    33 ≤ stickyBandTraj q 34 0 ∧
    stickyBandTraj q 34 1 < 33 ∧
    (∀ t, 25 ≤ stickyBandTraj q 34 t) ∧
    (∃ t, 1 < t ∧ 33 ≤ stickyBandTraj q 34 t) :=
  ⟨by decide, by decide,
   subThresholdStickyBandInvariant ⟨2, 33, 6, 25⟩ (by decide) (by decide),
   ⟨4, by decide, by decide⟩⟩

end Dao.Alignment.Theory.CompoundingLockIn
