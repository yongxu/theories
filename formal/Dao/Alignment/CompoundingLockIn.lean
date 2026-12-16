import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.FiniteLog
import Dao.Core.Boundaries

/-!
# Compounding Lock-In Formation (`Q4`) & Bearer-Return Separation (`Q5`) (`Dao.Alignment.CompoundingLockIn`)

Strictly zero-axiom (`#[]`, `Init` + `Dao.Core.*` ONLY, zero Mathlib) formalization of two causal
mechanisms from *《大同未来》* (`L25`, `L32`, `L36`) identified as missing in
`docs/ORIGINAL-QUESTIONS-AUDIT.zh.md`:

## Part I — `Q4`: Compounding Lock-In Formation (Explicitly Contrasting `Observation.lockedStays` / `DE-05`)
* **`Observation.lockedStays` (`DE-05` boundary):** proves *persistence* — assuming the system is
  **already locked** at `t`, it remains locked for all `t + k`.
* **What is proved here:** *formation* from an explicitly **unlocked** initial state (`¬ Locked p s₀`)
  holding only a small reversible initial edge (`Wins s₀`, *「一时之先」*), under general `Nat`
  multi-round selection & reinvestment dynamics (`reinvest`, `counterStep`, `lockMargin`):
  1. `compoundingLockInIff` & `compoundingReachesLockIn`: given `¬ Locked p s₀` and `Wins s₀`, when
     `reinvest > counterStep`, the trajectory crosses from `¬ Locked` into `Locked` at the **exact**
     closed-form round
     `lockInHorizon p s₀ = ((s₀.counterCap + p.lockMargin - s₀.leadCompute) - 1) / (p.reinvest - p.counterStep) + 1`
     and stays locked for all subsequent rounds;
  2. `defectVisibleStillLocks` (*「弊虽已见，其法犹传」*): given `¬ Locked p s₀` and `Wins s₀`, even
     when a defect signal `defectVisible = true` is visible at every round from round `0` onward, if
     reinvestment remains coupled to win-share (`reinvest > counterStep`), the unlocked state still
     crosses into lock-in at `lockInHorizon p s₀`; contrasted with `defectGatedHaltsLockIn` where
     gating reinvestment on `defectVisible` preserves reversibility (`¬ Locked`);
  3. `decoupledReinvestmentStaysReversible` & `compoundingLockInDichotomy`: when reinvestment is
     capped/decoupled (`reinvest ≤ counterStep`), every initially unlocked state (`¬ Locked p s₀`)
     stays strictly reversible (`¬ Locked`) for all `t : Nat`, and whenever `¬ Locked p s₀` and
     `Wins s₀` both hold (`Wins s₀` is required for the `←` direction), this yields the exact
     threshold equivalence `(∃ T, Locked p (traj T)) ↔ p.counterStep < p.reinvest`.

## Part II — `Q5`: Bearer-Return / Saved Labour (*「所省之力未归于人，则更其法」*)
1. `aggregateMonitorBlindToBearerLoss` (`验 ⊭`): directly instantiates
   `Dao.Core.FiniteLog.splitPassesBad` and `splitRefutesExactCert`: whenever `0 < floor ≤ initAgency`,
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
3. `surplusDoesNotEntailDistribution` (`独 ⊭`): directly instantiates `Dao.Core.Boundaries`
   (`paramIndepOfDynamics`, `ParamIndep.admitsRival`, `ParamIndep.cannotEntail`) showing that
   dynamics verifying aggregate efficiency are simultaneously compatible with opposite normative
   valuations (`bearerFirst` vs `aggregateOnly`), so dynamics alone cannot entail distribution norms.

## Scope boundary (honest standing)
* **Proved here:** exact `Nat` threshold dynamics for additive win-to-compute compounding, exact
  finite-log blindness of aggregate-only monitors to bearer-agency loss, exact linear-erosion
  revision deadlines, and evaluative independence of aggregate efficiency laws.
* **Not proved here:** stochastic noise, multi-coalition strategic entry/exit games, or empirical
  measurement of compute reinvestment rates or bearer agency in real economies or AI deployments.
-/

namespace Dao.Alignment.CompoundingLockIn

open Dao.Core.Arithmetic
open Dao.Core.Persistence
open Dao.Core.FiniteLog
open Dao.Core.Boundaries

/-! ## 0. Zero-Axiom `Nat` Ceiling & Division Helpers -/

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

/-- Irreversibility lock-in threshold: the leader's compute exceeds counter-capacity by at least
`p.lockMargin`. Note that starting unlocked (`¬ Locked p s₀`) is explicit and testable. -/
def Locked (p : CompoundingParams) (s : CompoundingState) : Prop :=
  s.counterCap + p.lockMargin ≤ s.leadCompute

/-- One round of win-coupled compounding selection:
if the leader wins (`s.counterCap < s.leadCompute`), its win-share surplus adds `p.reinvest` to
`leadCompute` regardless of `s.defectVisible`; otherwise `leadCompute` does not grow.
Counter-capacity grows by `p.counterStep` each round, and visibility updates via `defectSched`. -/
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
Explicitly contrasting `Dao.Core.Observation.lockedStays` (`DE-05`, which only proves persistence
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
Starting from `¬ Locked p s₀` with an initial reversible edge `Wins s₀`, even when a defect is
publicly visible from round `0` onward (`s₀.defectVisible = true` and
`∀ t, defectSched (t + 1) = true`), as long as reinvestment stays coupled to win-share with
`p.counterStep < p.reinvest`, the trajectory STILL crosses into irreversible lock-in at
`lockInHorizon p s₀` and remains locked forever while displaying the defect at every round. -/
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
Directly instantiates `Dao.Core.FiniteLog.splitPassesBad` and `splitRefutesExactCert`:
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

/-! ### `Q5` Dynamics-to-Distribution Firewall (`独 ⊭`, via `Dao.Core.Boundaries`) -/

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
Directly instantiates `Dao.Core.Boundaries` (`paramIndepOfDynamics`, `ParamIndep.admitsRival`,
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

end Dao.Alignment.CompoundingLockIn
