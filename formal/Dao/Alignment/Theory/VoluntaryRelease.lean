import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Dissipation.Deadlines

set_option genInjectivity false

/-!
# Three-clock voluntary release phase boundary

**Main theorem.** `causalVoluntaryReleaseIff`: Exact necessary and sufficient condition for a causal policy with delayed detection to avoid both lock-in and premature abandonment.

**Proved inside this model:** Exact constructive characterization of when a causal policy
observing a delayed binary signal (`detectLag`) can simultaneously avoid holding-on lock-in (`同`)
in `.shifted` (where the shifted regime holds from `t = 0`) and avoid premature abandonment (`乱`)
in `.unshifted`:

1. `releaseFeasibleIff`: Under `0 < p.floor ≤ p.initReserve`, holding `k` steps in `.shifted`
   and releasing at step `k` preserves `floor` if and only if
   `k * holdDrain + shiftCost ≤ initReserve - floor`.
2. `holdForeverCollapsesShifted`: Under `0 < p.floor ≤ p.initReserve` and `0 < p.holdDrain`,
   never releasing preserves `floor` in `.unshifted` (`SafeRun`) but breaches `floor` in `.shifted`
   within finite steps (`¬ SafeRun`, `同` lock-in).
3. `prematureReleaseCollapsesUnshifted`: Under `0 < p.floor` and `0 < p.prematureDrain`, any
   release in `.unshifted` enters the assumed uncoordinated-drain phase and breaches `floor` in
   finite steps (`¬ SafeRun`, `乱` premature abandonment).
4. `timelyReleaseSucceedsBothRegimes`: Under `0 < p.floor ≤ p.initReserve`, whenever headroom
   covers `detectLag * holdDrain + shiftCost ≤ initReserve - floor`, waiting until observation
   flips and releasing at `detectLag` preserves `floor` forever in both regimes and reaches the
   stabilized `.released` phase in `.shifted` (`和` / `松开`).
5. `threeClockCausalReleaseImpossibility` & `causalVoluntaryReleaseIff`: Under the four positive
   guard/drain preconditions (`0 < p.floor`, `p.floor ≤ p.initReserve`, `0 < p.holdDrain`,
   `0 < p.prematureDrain` — note the `iff` can fail when `p.floor = 0`), whenever
   `initReserve - floor < detectLag * holdDrain + shiftCost`, NO causal policy `π : List Bool →
   ReleaseAction` can stay viable in both regimes, yielding the sharp necessary and sufficient
   existence boundary:
   `(∃ π : CausalPolicy, SafeRun p .unshifted π ∧ SafeRun p .shifted π) ↔
      p.detectLag * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor`.

**External assumptions & scope:**
- Deterministic discrete-time two-regime model where `.shifted` holds from `t = 0` (no mid-run
  unknown shift time), with linear per-step drains (`holdDrain`, `prematureDrain`), one-time
  transition cost (`shiftCost`), and fixed detection lag (`detectLag`). "Three-clock" is shorthand
  for the three interacting quantities (`detectLag` time, per-step drain rates, and turning cost)
  competing against reserve headroom `initReserve - floor`.
- **Irreversibility & assumed `乱` drain:** `.released` is absorbing (irreversible), and per-step
  drain `prematureDrain` in `.unshifted` + `.released` is built into `stepState`; thus premature-
  release (`乱`) collapse is an assumed consequence of the model's transition law rather than an
  independently derived dynamical discovery.
- **Related existing modules:** Complements `Dao.Alignment.Theory.CompoundingLockIn`
  (`bearerRevisionDeadline`), `Dao.Alignment.Theory.GenerationalHandoff` (`lagCost + revCost ≤ slack`),
  and `Dao.Core.Dissipation.Deadlines` (`monitorPlantEarlySavesVsBlindCollapse`) by coupling the
  two-regime causal prefix constraint (`FiniteLog.streamPrefixEqOfAgree`) with an irreversible
  voluntary-release choice into a single `iff` boundary. `releaseProcess` / `policyRun` are
  thin `Unfolding.Process` / `Unfolding.Run` adapters (the main theorems quantify over `runState`
  and `SafeRun` directly).

**Contract:** `Init`-only
-/

namespace Dao.Alignment.Theory.VoluntaryRelease

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Dissipation.Deadlines

/-- Two hidden environmental regimes: sustaining current commitment vs shifted. -/
inductive Regime where
  | unshifted : Regime
  | shifted : Regime

/-- Agent commitment phase: still holding the ongoing line vs voluntarily released (`松开`). -/
inductive ReleasePhase where
  | holding : ReleasePhase
  | released : ReleasePhase

/-- Action chosen at each discrete step. -/
inductive ReleaseAction where
  | hold : ReleaseAction
  | release : ReleaseAction

/-- Parameters coupling the three clocks:
- Blindness clock: `detectLag` (steps during which `.shifted` and `.unshifted` share identical observations)
- Exhaustion clock: `holdDrain` (drain per step while holding after shift) & `prematureDrain` (`乱` drain)
- Turning clock: `shiftCost` (one-time transition cost of voluntary release `松开`)
against available headroom `initReserve - floor`. -/
structure ReleaseParams where
  initReserve : Nat
  floor : Nat
  holdDrain : Nat
  prematureDrain : Nat
  shiftCost : Nat
  detectLag : Nat

/-- Dynamical state of the commitment-and-release process. -/
structure ReleaseState where
  reserve : Nat
  phase : ReleasePhase
  time : Nat

/-- Initial state at `t = 0`: holding with full initial reserve. -/
def initState (p : ReleaseParams) : ReleaseState :=
  { reserve := p.initReserve, phase := .holding, time := 0 }

/-- Single-step state transition under regime `reg` and action `a`. -/
def stepState (p : ReleaseParams) (reg : Regime) (s : ReleaseState) (a : ReleaseAction) :
    ReleaseState :=
  match s.phase with
  | .holding =>
      match a with
      | .hold =>
          match reg with
          | .unshifted => { reserve := s.reserve, phase := .holding, time := s.time + 1 }
          | .shifted => { reserve := s.reserve - p.holdDrain, phase := .holding, time := s.time + 1 }
      | .release =>
          match reg with
          | .unshifted => { reserve := s.reserve - p.prematureDrain, phase := .released, time := s.time + 1 }
          | .shifted => { reserve := s.reserve - p.shiftCost, phase := .released, time := s.time + 1 }
  | .released =>
      match reg with
      | .unshifted => { reserve := s.reserve - p.prematureDrain, phase := .released, time := s.time + 1 }
      | .shifted => { reserve := s.reserve, phase := .released, time := s.time + 1 }

/-- `Process` instance for `VoluntaryRelease` dynamics under a fixed regime `reg`. -/
def releaseProcess (p : ReleaseParams) (reg : Regime) : Process ReleaseState ReleaseAction where
  step s a t := t = stepState p reg s a

/-- Viability floor guard. -/
def floorSafe (p : ReleaseParams) (s : ReleaseState) : Prop :=
  p.floor ≤ s.reserve

/-- Primitive Boolean `a ≤ b` comparison (strict `#[]` zero-axiom, avoiding `decide`/`propext`). -/
def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private theorem natLeBoolRefl : ∀ n : Nat, natLeBool n n = true
  | 0 => rfl
  | n + 1 => natLeBoolRefl n

private theorem natLeBoolOfGt : ∀ {a b : Nat}, b < a → natLeBool a b = false
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natLeBoolOfGt (a := a) (b := b) (Nat.lt_of_succ_lt_succ h)

/-- Delayed binary observation stream: silent (`false`) before `detectLag`, signaling shift (`true`)
from `t = detectLag` onward in `.shifted`, and permanently `false` in `.unshifted`. -/
def obsStream (p : ReleaseParams) (reg : Regime) (t : Nat) : Bool :=
  match reg with
  | .unshifted => false
  | .shifted => natLeBool p.detectLag t

/-- A causal policy decides the step-`t` action solely from the finite observation prefix
`streamPrefix (obsStream p reg) t`. -/
abbrev CausalPolicy := List Bool → ReleaseAction

/-- Action chosen by causal policy `π` at step `t` in regime `reg`. -/
def policyAction (p : ReleaseParams) (reg : Regime) (π : CausalPolicy) (t : Nat) : ReleaseAction :=
  π (streamPrefix t (obsStream p reg))

/-- Closed-loop state trajectory induced by causal policy `π` starting from `initState p`. -/
def runState (p : ReleaseParams) (reg : Regime) (π : CausalPolicy) : Nat → ReleaseState
  | 0 => initState p
  | t + 1 => stepState p reg (runState p reg π t) (policyAction p reg π t)

/-- Bundled `Unfolding.Run` for `releaseProcess p reg` driven by causal policy `π`. -/
def policyRun (p : ReleaseParams) (reg : Regime) (π : CausalPolicy) :
    Run (releaseProcess p reg) where
  state := runState p reg π
  act := policyAction p reg π
  step _ := rfl

/-- A causal policy `π` is safe in regime `reg` when its closed-loop run never breaches `p.floor`. -/
def SafeRun (p : ReleaseParams) (reg : Regime) (π : CausalPolicy) : Prop :=
  ∀ t : Nat, floorSafe p (runState p reg π t)

/-- Never-release policy (`同` lock-in). -/
def holdForeverPolicy : CausalPolicy :=
  fun _ => .hold

/-- Tail-recursive last-observation reader (flat structural recursion, `#[]` zero-axiom). -/
def lastObsGo (acc : Bool) : List Bool → Bool
  | [] => acc
  | b :: rest => lastObsGo b rest

/-- Helper checking whether the latest observation in a non-empty prefix is `true`. -/
def lastObsTrue : List Bool → Bool :=
  lastObsGo false

/-- Timely voluntary-release policy (`和` / `松开`): hold while signal is quiet, release once
the shift observation arrives. -/
def timelyReleasePolicy : CausalPolicy :=
  fun pref =>
    match lastObsTrue pref with
    | true => .release
    | false => .hold

/-! ## Arithmetic & Prefix Lemmas -/

private theorem lastObsGoMapSteps (f : Nat → Bool) :
    ∀ (k a : Nat) (acc : Bool), lastObsGo acc ((steps a (k + 1)).map f) = f (a + k)
  | 0, a, _ => by
    change f a = f (a + 0)
    rw [Nat.add_zero]
  | k + 1, a, _ => by
    have ih := lastObsGoMapSteps f k (a + 1) (f a)
    change lastObsGo (f a) ((steps (a + 1) (k + 1)).map f) = f (a + (k + 1))
    rw [ih, Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]

private theorem lastObsTrueStreamPrefix (f : Nat → Bool) (t : Nat) :
    lastObsTrue (streamPrefix t f) = f t := by
  unfold lastObsTrue streamPrefix
  rw [lastObsGoMapSteps f t 0 false, Nat.zero_add]

private theorem obsStreamAgreeBeforeLag (p : ReleaseParams) {t : Nat} (ht : t < p.detectLag) :
    obsStream p .unshifted t = obsStream p .shifted t := by
  unfold obsStream
  rw [natLeBoolOfGt ht]

theorem policyActionAgreeBeforeLag (p : ReleaseParams) (π : CausalPolicy)
    {t : Nat} (ht : t < p.detectLag) :
    policyAction p .unshifted π t = policyAction p .shifted π t := by
  unfold policyAction
  have hPref : streamPrefix t (obsStream p .unshifted) = streamPrefix t (obsStream p .shifted) :=
    streamPrefixEqOfAgree (fun k hk => obsStreamAgreeBeforeLag p (Nat.lt_of_le_of_lt hk ht))
  exact congrArg π hPref

private theorem mulLeMulRight {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  induction c with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact Nat.add_le_add ih h

private theorem subMulSucc (r d k : Nat) :
    r - k * d - d = r - (k + 1) * d := by
  rw [subSub, Nat.succ_mul]

private theorem subReachZero (r d : Nat) (hPos : 0 < d) :
    r - r * d = 0 := by
  have hLe : r ≤ r * d := by
    cases d with
    | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
    | succ d' =>
      rw [Nat.mul_succ]
      exact Nat.le_add_left r (r * d')
  exact subEqZeroOfLe hLe

/-! ## Core State Evolution Lemmas -/

/-- Holding for the first `t` steps in `.unshifted` keeps full initial reserve and `.holding`. -/
theorem holdPrefixUnshifted (p : ReleaseParams) (π : CausalPolicy) :
    ∀ t : Nat,
      (∀ i, i < t → policyAction p .unshifted π i = .hold) →
      runState p .unshifted π t = { reserve := p.initReserve, phase := .holding, time := t }
  | 0, _ => rfl
  | t + 1, hAll => by
    have hPrev := holdPrefixUnshifted p π t (fun i hi => hAll i (Nat.lt_trans hi (Nat.lt_succ_self t)))
    have hAct : policyAction p .unshifted π t = .hold := hAll t (Nat.lt_succ_self t)
    change stepState p .unshifted (runState p .unshifted π t) (policyAction p .unshifted π t) = _
    rw [hPrev, hAct]
    rfl

/-- Holding for the first `t` steps in `.shifted` drains `t * holdDrain` and stays in `.holding`. -/
theorem holdPrefixShifted (p : ReleaseParams) (π : CausalPolicy) :
    ∀ t : Nat,
      (∀ i, i < t → policyAction p .shifted π i = .hold) →
      runState p .shifted π t = { reserve := p.initReserve - t * p.holdDrain, phase := .holding, time := t }
  | 0, _ => by
    change initState p = { reserve := p.initReserve - 0 * p.holdDrain, phase := .holding, time := 0 }
    rw [Nat.zero_mul, Nat.sub_zero]
    rfl
  | t + 1, hAll => by
    have hPrev := holdPrefixShifted p π t (fun i hi => hAll i (Nat.lt_trans hi (Nat.lt_succ_self t)))
    have hAct : policyAction p .shifted π t = .hold := hAll t (Nat.lt_succ_self t)
    change stepState p .shifted (runState p .shifted π t) (policyAction p .shifted π t) = _
    rw [hPrev, hAct]
    unfold stepState
    simp only
    rw [subMulSucc]

/-- Once `.released` in `.shifted`, reserve and phase remain frozen forever. -/
theorem releasedStaysShifted (p : ReleaseParams) (π : CausalPolicy) (k : Nat)
    (hRel : (runState p .shifted π k).phase = .released) :
    ∀ m : Nat,
      (runState p .shifted π (k + m)).reserve = (runState p .shifted π k).reserve ∧
      (runState p .shifted π (k + m)).phase = .released
  | 0 => ⟨rfl, hRel⟩
  | m + 1 => by
    have ih := releasedStaysShifted p π k hRel m
    have hIdx : k + (m + 1) = (k + m) + 1 := (Nat.add_assoc k m 1).symm
    rw [hIdx]
    change (stepState p .shifted (runState p .shifted π (k + m)) (policyAction p .shifted π (k + m))).reserve = _ ∧
      (stepState p .shifted (runState p .shifted π (k + m)) (policyAction p .shifted π (k + m))).phase = _
    unfold stepState
    rw [ih.2]
    exact ⟨ih.1, rfl⟩

/-- Once `.released` in `.unshifted` (`乱`), reserve drains by `prematureDrain` every subsequent step. -/
theorem releasedDrainsUnshifted (p : ReleaseParams) (π : CausalPolicy) (k : Nat)
    (hRel : (runState p .unshifted π k).phase = .released) :
    ∀ m : Nat,
      (runState p .unshifted π (k + m)).reserve = (runState p .unshifted π k).reserve - m * p.prematureDrain ∧
      (runState p .unshifted π (k + m)).phase = .released
  | 0 => by
    rw [Nat.zero_mul, Nat.sub_zero]
    exact ⟨rfl, hRel⟩
  | m + 1 => by
    have ih := releasedDrainsUnshifted p π k hRel m
    have hIdx : k + (m + 1) = (k + m) + 1 := (Nat.add_assoc k m 1).symm
    rw [hIdx]
    change (stepState p .unshifted (runState p .unshifted π (k + m)) (policyAction p .unshifted π (k + m))).reserve = _ ∧
      (stepState p .unshifted (runState p .unshifted π (k + m)) (policyAction p .unshifted π (k + m))).phase = _
    unfold stepState
    rw [ih.2]
    refine ⟨?_, rfl⟩
    rw [ih.1, subMulSucc]

/-! ## Theorem 1: Exact Turning-Clock Feasibility (`releaseFeasibleIff`) -/

/-- **Exact Turning-Clock Feasibility (`releaseFeasibleIff`):**
Holding `k` steps after a shift and releasing at step `k` leaves post-release reserve at or above
`floor` if and only if cumulative holding drain plus turning cost fits within initial headroom. -/
theorem releaseFeasibleIff (p : ReleaseParams)
    (hFloor : 0 < p.floor) (hInit : p.floor ≤ p.initReserve) (k : Nat) :
    p.floor ≤ (p.initReserve - k * p.holdDrain) - p.shiftCost ↔
      k * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor := by
  rw [subSub]
  exact reserveMarginViableIff hFloor hInit

/-! ## Theorem 2: Holding-On Lock-In (`同`) Collapses Under Shift -/

/-- **Holding-On Lock-In (`holdForeverCollapsesShifted`):**
Under `0 < p.floor ≤ p.initReserve` and `0 < p.holdDrain`, never releasing preserves `floor`
forever in `.unshifted` (`SafeRun`), but in `.shifted` inevitably breaches `floor` (`¬ SafeRun`). -/
theorem holdForeverCollapsesShifted (p : ReleaseParams)
    (hFloor : 0 < p.floor) (hInit : p.floor ≤ p.initReserve) (hHold : 0 < p.holdDrain) :
    SafeRun p .unshifted holdForeverPolicy ∧
    ¬ SafeRun p .shifted holdForeverPolicy := by
  refine ⟨?_, ?_⟩
  · intro t
    have hSt := holdPrefixUnshifted p holdForeverPolicy t (fun _ _ => rfl)
    unfold floorSafe
    rw [hSt]
    exact hInit
  · intro hSafe
    have hSt := holdPrefixShifted p holdForeverPolicy p.initReserve (fun _ _ => rfl)
    have hRes := hSafe p.initReserve
    unfold floorSafe at hRes
    rw [hSt] at hRes
    change p.floor ≤ p.initReserve - p.initReserve * p.holdDrain at hRes
    rw [subReachZero p.initReserve p.holdDrain hHold] at hRes
    exact Nat.not_lt_of_ge hRes hFloor

/-! ## Theorem 3: Premature Release (`乱`) Collapses Unshifted Regime -/

/-- **Premature Release Collapse (`prematureReleaseCollapsesUnshifted`):**
If a policy releases at any step `k` while the regime is `.unshifted` (when the existing commitment
is still sustaining the base), the resulting uncoordinated abandonment (`乱`) drains reserve to `0`
and breaches `p.floor` in finite steps. -/
theorem prematureReleaseCollapsesUnshifted (p : ReleaseParams) (π : CausalPolicy)
    (hFloor : 0 < p.floor) (hPrem : 0 < p.prematureDrain)
    {k : Nat} (hRelAct : policyAction p .unshifted π k = .release) :
    ¬ SafeRun p .unshifted π := by
  intro hSafe
  have hRelPhase : (runState p .unshifted π (k + 1)).phase = .released := by
    change (stepState p .unshifted (runState p .unshifted π k) (policyAction p .unshifted π k)).phase = .released
    rw [hRelAct]
    unfold stepState
    cases (runState p .unshifted π k).phase <;> rfl
  let r1 := (runState p .unshifted π (k + 1)).reserve
  have hDrain := (releasedDrainsUnshifted p π (k + 1) hRelPhase r1).1
  have hSafeAt := hSafe ((k + 1) + r1)
  unfold floorSafe at hSafeAt
  rw [hDrain, subReachZero r1 p.prematureDrain hPrem] at hSafeAt
  exact Nat.not_lt_of_ge hSafeAt hFloor

/-! ## Theorem 4: Positive Boundary of Timely Voluntary Release (`和` / `松开`) -/

private theorem timelyActionUnshifted (p : ReleaseParams) (t : Nat) :
    policyAction p .unshifted timelyReleasePolicy t = .hold := by
  unfold policyAction timelyReleasePolicy
  rw [lastObsTrueStreamPrefix]
  rfl

private theorem timelyActionShiftedBefore (p : ReleaseParams) {t : Nat} (ht : t < p.detectLag) :
    policyAction p .shifted timelyReleasePolicy t = .hold := by
  rw [← policyActionAgreeBeforeLag p timelyReleasePolicy ht]
  exact timelyActionUnshifted p t

private theorem timelyActionShiftedAt (p : ReleaseParams) :
    policyAction p .shifted timelyReleasePolicy p.detectLag = .release := by
  unfold policyAction timelyReleasePolicy
  rw [lastObsTrueStreamPrefix]
  unfold obsStream
  rw [natLeBoolRefl]

/-- **Positive Boundary of Timely Release (`timelyReleaseSucceedsBothRegimes`):**
Whenever available headroom covers the three coupled clocks (`detectLag * holdDrain + shiftCost
≤ initReserve - floor`), the causal `timelyReleasePolicy` preserves `floor` at every step in
BOTH `.unshifted` and `.shifted`, holds without abandoning in `.unshifted`, and enters the
stabilized `.released` phase at step `detectLag + 1` in `.shifted`. -/
theorem timelyReleaseSucceedsBothRegimes (p : ReleaseParams)
    (hFloor : 0 < p.floor) (hInit : p.floor ≤ p.initReserve)
    (hSlack : p.detectLag * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor) :
    SafeRun p .unshifted timelyReleasePolicy ∧
    SafeRun p .shifted timelyReleasePolicy ∧
    (∀ t, (runState p .unshifted timelyReleasePolicy t).phase = .holding) ∧
    (∀ t, p.detectLag + 1 ≤ t → (runState p .shifted timelyReleasePolicy t).phase = .released) := by
  have hPostSafe : p.floor ≤ (p.initReserve - p.detectLag * p.holdDrain) - p.shiftCost :=
    (releaseFeasibleIff p hFloor hInit p.detectLag).mpr hSlack
  have hAtLag : runState p .shifted timelyReleasePolicy p.detectLag =
      { reserve := p.initReserve - p.detectLag * p.holdDrain, phase := .holding, time := p.detectLag } :=
    holdPrefixShifted p timelyReleasePolicy p.detectLag (fun i hi => timelyActionShiftedBefore p hi)
  have hAfterLag : runState p .shifted timelyReleasePolicy (p.detectLag + 1) =
      { reserve := (p.initReserve - p.detectLag * p.holdDrain) - p.shiftCost,
        phase := .released,
        time := p.detectLag + 1 } := by
    change stepState p .shifted (runState p .shifted timelyReleasePolicy p.detectLag)
        (policyAction p .shifted timelyReleasePolicy p.detectLag) = _
    rw [hAtLag, timelyActionShiftedAt p]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have hSt := holdPrefixUnshifted p timelyReleasePolicy t (fun i _ => timelyActionUnshifted p i)
    unfold floorSafe
    rw [hSt]
    exact hInit
  · intro t
    cases Nat.lt_or_ge t (p.detectLag + 1) with
    | inl hLt =>
      have hLe : t ≤ p.detectLag := Nat.le_of_lt_succ hLt
      have hSt := holdPrefixShifted p timelyReleasePolicy t
        (fun i hi => timelyActionShiftedBefore p (Nat.lt_of_lt_of_le hi hLe))
      unfold floorSafe
      rw [hSt]
      change p.floor ≤ p.initReserve - t * p.holdDrain
      have hDrainLe : t * p.holdDrain ≤ p.initReserve - p.floor :=
        Nat.le_trans (mulLeMulRight p.holdDrain hLe)
          (Nat.le_trans (Nat.le_add_right _ p.shiftCost) hSlack)
      exact (reserveMarginViableIff hFloor hInit).mpr hDrainLe
    | inr hGe =>
      have hEq : t = (p.detectLag + 1) + (t - (p.detectLag + 1)) := (addSubOfLe hGe).symm
      rw [hEq]
      have hRel : (runState p .shifted timelyReleasePolicy (p.detectLag + 1)).phase = .released :=
        congrArg ReleaseState.phase hAfterLag
      have hStay := (releasedStaysShifted p timelyReleasePolicy (p.detectLag + 1) hRel
        (t - (p.detectLag + 1))).1
      unfold floorSafe
      rw [hStay, congrArg ReleaseState.reserve hAfterLag]
      exact hPostSafe
  · intro t
    have hSt := holdPrefixUnshifted p timelyReleasePolicy t (fun i _ => timelyActionUnshifted p i)
    exact congrArg ReleaseState.phase hSt
  · intro t hGe
    have hEq : t = (p.detectLag + 1) + (t - (p.detectLag + 1)) := (addSubOfLe hGe).symm
    rw [hEq]
    have hRel : (runState p .shifted timelyReleasePolicy (p.detectLag + 1)).phase = .released :=
      congrArg ReleaseState.phase hAfterLag
    exact (releasedStaysShifted p timelyReleasePolicy (p.detectLag + 1) hRel
      (t - (p.detectLag + 1))).2

/-! ## Theorem 5: Sharp Three-Clock Impossibility Wall & `causalVoluntaryReleaseIff` -/

private theorem actionDecided (a : ReleaseAction) : a = .hold ∨ a = .release := by
  cases a with
  | hold => exact Or.inl rfl
  | release => exact Or.inr rfl

/-- **Three-Clock Causal Release Impossibility (`threeClockCausalReleaseImpossibility`):**
Whenever detection lag plus holding drain plus turning cost exceeds available headroom
(`initReserve - floor < detectLag * holdDrain + shiftCost`), NO causal policy can preserve
`floor` in both `.unshifted` and `.shifted`. Any policy either releases too early (collapsing
`.unshifted` into `乱`), holds forever (collapsing `.shifted` into `同` lock-in), or releases
at or after `detectLag` (missing the turning-clock deadline in `.shifted`). -/
theorem threeClockCausalReleaseImpossibility (p : ReleaseParams)
    (hFloor : 0 < p.floor) (hInit : p.floor ≤ p.initReserve)
    (hHold : 0 < p.holdDrain) (hPrem : 0 < p.prematureDrain)
    (hNoSlack : p.initReserve - p.floor < p.detectLag * p.holdDrain + p.shiftCost) :
    ∀ π : CausalPolicy, ¬ (SafeRun p .unshifted π ∧ SafeRun p .shifted π) := by
  intro π ⟨hSafeU, hSafeS⟩
  -- Decide whether π releases at any step t ≤ initReserve in `.shifted`
  have hDec : ∀ t, policyAction p .shifted π t = .hold ∨ policyAction p .shifted π t = .release :=
    fun t => actionDecided (policyAction p .shifted π t)
  cases firstOfDecided hDec p.initReserve with
  | inl hHoldAll =>
    -- π holds through step initReserve in `.shifted`, draining reserve to 0 < floor
    have hSt := holdPrefixShifted p π p.initReserve
      (fun i hi => hHoldAll i (Nat.le_of_lt hi))
    have hRes := hSafeS p.initReserve
    unfold floorSafe at hRes
    rw [hSt] at hRes
    change p.floor ≤ p.initReserve - p.initReserve * p.holdDrain at hRes
    rw [subReachZero p.initReserve p.holdDrain hHold] at hRes
    exact Nat.not_lt_of_ge hRes hFloor
  | inr hFirstRel =>
    rcases hFirstRel with ⟨k, _, hRelS, hBeforeS⟩
    cases Nat.lt_or_ge k p.detectLag with
    | inl hEarly =>
      -- Releasing before detectLag forces identical premature release in `.unshifted` (`乱`)
      have hRelU : policyAction p .unshifted π k = .release :=
        (policyActionAgreeBeforeLag p π hEarly).trans hRelS
      exact prematureReleaseCollapsesUnshifted p π hFloor hPrem hRelU hSafeU
    | inr hLate =>
      -- Releasing at k ≥ detectLag hits the turning-clock deadline wall in `.shifted`
      have hStK := holdPrefixShifted p π k hBeforeS
      have hNext : runState p .shifted π (k + 1) =
          { reserve := (p.initReserve - k * p.holdDrain) - p.shiftCost,
            phase := .released,
            time := k + 1 } := by
        change stepState p .shifted (runState p .shifted π k) (policyAction p .shifted π k) = _
        rw [hStK, hRelS]
        rfl
      have hSafeNext := hSafeS (k + 1)
      unfold floorSafe at hSafeNext
      rw [hNext] at hSafeNext
      have hFit : k * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor :=
        (releaseFeasibleIff p hFloor hInit k).mp hSafeNext
      have hAtLeast : p.detectLag * p.holdDrain + p.shiftCost ≤ k * p.holdDrain + p.shiftCost :=
        Nat.add_le_add_right (mulLeMulRight p.holdDrain hLate) p.shiftCost
      exact Nat.not_lt_of_ge (Nat.le_trans hAtLeast hFit) hNoSlack

/-- **Sharp Three-Clock Voluntary-Release Phase Boundary (`causalVoluntaryReleaseIff`):**
Under the four preconditions `0 < p.floor`, `p.floor ≤ p.initReserve`, `0 < p.holdDrain`, and
`0 < p.prematureDrain`, a causal policy preserving `floor` across both `.unshifted` (avoiding
premature `乱`) and `.shifted` (avoiding holding-on `同` lock-in) exists **if and only if**
`p.detectLag * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor`. -/
theorem causalVoluntaryReleaseIff (p : ReleaseParams)
    (hFloor : 0 < p.floor) (hInit : p.floor ≤ p.initReserve)
    (hHold : 0 < p.holdDrain) (hPrem : 0 < p.prematureDrain) :
    (∃ π : CausalPolicy, SafeRun p .unshifted π ∧ SafeRun p .shifted π) ↔
      p.detectLag * p.holdDrain + p.shiftCost ≤ p.initReserve - p.floor := by
  constructor
  · rintro ⟨π, hU, hS⟩
    cases Nat.lt_or_ge (p.initReserve - p.floor) (p.detectLag * p.holdDrain + p.shiftCost) with
    | inl hNoSlack =>
      exact False.elim (threeClockCausalReleaseImpossibility p hFloor hInit hHold hPrem hNoSlack π ⟨hU, hS⟩)
    | inr hSlack => exact hSlack
  · intro hSlack
    have hOk := timelyReleaseSucceedsBothRegimes p hFloor hInit hSlack
    exact ⟨timelyReleasePolicy, hOk.1, hOk.2.1⟩

end Dao.Alignment.Theory.VoluntaryRelease
