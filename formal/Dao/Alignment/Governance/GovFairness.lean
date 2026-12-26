import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Alignment.Theory.BrakeReview
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Governance.GovState
import Dao.Alignment.Governance.GovInvariants

set_option genInjectivity false

/-!
# Governance fairness, sunset inevitability, and deadline floors

**Main theorem.** `fairClockSunsetInevitable`: Under clock progress and weak fairness for sunset release, every active brake eventually releases.

**Proved inside this model:**
External clock fairness, sunset inevitability, and `dueFloor` deadline coupling (`②-c`).

**External assumptions & scope:**
Liveness depends on the explicit fairness hypothesis on external clock ticks.

**Contract:** `Init`-only.
-/

namespace Dao.Alignment.Governance.GovFairness

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Governance.GovState
open Dao.Alignment.Governance.GovInvariants

/-! ## 4. External Clock Fairness, Sunset Inevitability & `dueFloor` Coupling (`②-c`) -/

private theorem natLeOrGt : ∀ a b : Nat, a ≤ b ∨ b < a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.zero_lt_succ _)
  | a + 1, b + 1 =>
    match natLeOrGt a b with
    | .inl h => .inl (Nat.succ_le_succ h)
    | .inr h => .inr (Nat.succ_lt_succ h)

private theorem leOfBleTrue : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => by
    rw [Nat.ble.eq_3] at h
    exact Nat.succ_le_succ (leOfBleTrue h)

private theorem leOfBleFalse : ∀ {a b : Nat}, Nat.ble a b = false → b ≤ a
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_le _
  | a + 1, b + 1, h => by
    rw [Nat.ble.eq_3] at h
    exact Nat.succ_le_succ (leOfBleFalse h)

private def natMax (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

private theorem leNatMaxLeft (a b : Nat) : a ≤ natMax a b := by
  dsimp [natMax]
  cases h : Nat.ble a b with
  | true => exact leOfBleTrue h
  | false => exact Nat.le_refl _

private theorem leNatMaxRight (a b : Nat) : b ≤ natMax a b := by
  dsimp [natMax]
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl _
  | false => exact leOfBleFalse h

private theorem natSubAddCancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
    exact congrArg Nat.succ (natSubAddCancel (Nat.le_of_succ_le_succ h))

private theorem natAddSubOfLe {a b : Nat} (h : a ≤ b) : a + (b - a) = b :=
  (Nat.add_comm a (b - a)).trans (natSubAddCancel h)

private theorem natAddSubCancelLeft : ∀ (a b : Nat), (a + b) - a = b
  | 0, b => by rw [Nat.zero_add, Nat.sub_zero]
  | a + 1, b => by
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact natAddSubCancelLeft a b

private theorem leAddSub (a b : Nat) : b ≤ a + (b - a) := by
  cases natLeOrGt b a with
  | inl h => exact Nat.le_trans h (Nat.le_add_right a (b - a))
  | inr h =>
    have hEq : a + (b - a) = b := natAddSubOfLe (Nat.le_of_lt h)
    rw [hEq]
    exact Nat.le_refl b

/-- Internal sub-process excluding external `.clockTick`. -/
def nonClockGovProcess : Process GovRuntimeState GovAction where
  step s a t := isClockTickAction a = false ∧ govStep s a t

/-- External tick-only sub-process. -/
def tickOnlyProcess : Process GovRuntimeState GovAction where
  step s a t := isClockTickAction a = true ∧ govStep s a t

private theorem nonClockStepPreservesClock {s s' : GovRuntimeState} {a : GovAction}
    (hNonClock : isClockTickAction a = false) (hStep : govStep s a s') :
    s'.clock = s.clock := by
  have hImm := (clockPumpingImmunity s a s' hStep)
  cases hRej : isRejectedAction a with
  | true => exact (hImm.1 hRej).2.1
  | false => exact (hImm.2.1 ⟨hRej, hNonClock⟩).1

private theorem nonClockTracePreservesClock {s₀ s : GovRuntimeState} {as : List GovAction}
    (tr : Trace nonClockGovProcess s₀ as s) : s.clock = s₀.clock := by
  induction tr with
  | nil => rfl
  | @cons _ mid _ a _ hStep _ ih =>
    exact ih.trans (nonClockStepPreservesClock hStep.1 hStep.2)

/-- **8. `internalActionsCannotPumpClock`:**
No finite sequence of internal actions (committed OR rejected, excluding `.clockTick`) can advance
`clock`; e.g., `.lateRefute`, `.migrate`, and `.amendObligation` bump `seq` ONLY (`clock' = clock`). -/
theorem internalActionsCannotPumpClock {s₀ s : GovRuntimeState}
    (hReach : Reach nonClockGovProcess s₀ s) : s.clock = s₀.clock := by
  obtain ⟨as, tr⟩ := hReach
  exact nonClockTracePreservesClock tr

private def tickClockState (k : Nat) (s : GovRuntimeState) : GovRuntimeState :=
  { s with clock := s.clock + k }

private theorem tickClockReach (s : GovRuntimeState) :
    ∀ k : Nat, Reach govProcess s (tickClockState k s)
  | 0 => Reach.refl govProcess s
  | k + 1 =>
    have hOne : govProcess.step (tickClockState k s) .clockTick (tickClockState (k + 1) s) := by
      dsimp [govProcess, govStep, tickClockState]
      rw [Nat.add_assoc]
    Reach.trans (tickClockReach s k) (Reach.ofStep hOne)

/-- **9. `quiescentSunsetReachable`:**
Resolves the Quiescent-Halt Paradox: from ANY active-brake state `s` (`brake.status = .active untilClock`),
pure external `.clockTick` steps followed by one `.sunsetRelease` release the brake WITHOUT touching
`worldFront`, `pending`, `auditDebts`, `obligations`, `stageEpoch`, `openContestations`, or `execNorm`,
incrementing `seq` by exactly `+1` (only from `.sunsetRelease`). -/
theorem quiescentSunsetReachable (s : GovRuntimeState) (untilClock : Nat)
    (hAct : s.brake.status = .active untilClock) :
    ∃ s', Reach govProcess s s' ∧
      s'.brake.status = .released ∧
      untilClock ≤ s'.clock ∧
      (s.clock ≤ untilClock → s'.clock = untilClock) ∧
      s'.seq = s.seq + 1 ∧
      s'.worldFront = s.worldFront ∧
      s'.pending = s.pending ∧
      s'.auditDebts = s.auditDebts ∧
      s'.obligations = s.obligations ∧
      s'.stageEpoch = s.stageEpoch ∧
      s'.openContestations = s.openContestations ∧
      s'.execNorm = s.execNorm := by
  let k := untilClock - s.clock
  let sTick := tickClockState k s
  have hTick : Reach govProcess s sTick := tickClockReach s k
  have hDue : untilClock ≤ sTick.clock := leAddSub s.clock untilClock
  let s' : GovRuntimeState := {
    sTick with
    brake := { sTick.brake with status := .released }
    seq := sTick.seq + 1
  }
  have hRel : govProcess.step sTick .sunsetRelease s' := ⟨untilClock, hAct, hDue, rfl⟩
  refine ⟨s', Reach.trans hTick (Reach.ofStep hRel), rfl, hDue, ?_, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro hLe
  exact natAddSubOfLe hLe

def Enabled (P : Process S A) (s : S) (a : A) : Prop :=
  ∃ s', P.step s a s'

def ClockProgress (r : Run govProcess) : Prop :=
  ∀ T : Nat, ∃ n : Nat, T ≤ (r.state n).clock

def PosWeakFair (P : Process S A) (r : Run P) (a : A) : Prop :=
  ∀ N : Nat, ∃ m : Nat, N ≤ m ∧ (r.act m = a ∨ ¬ Enabled P (r.state m) a)

def ClockPeriod (P : Nat) (r : Run govProcess) : Prop :=
  0 < P ∧ ∀ k : Nat, (r.state k).clock < (r.state (k + P)).clock

def BoundedFair (P : Process S A) (Δ : Nat) (r : Run P) (a : A) : Prop :=
  ∀ n : Nat, ∃ m : Nat, n ≤ m ∧ m ≤ n + Δ ∧ (r.act m = a ∨ ¬ Enabled P (r.state m) a)

/-- **10. `sunsetStarvationCounterexamples`:**
Establishes dual independence of `ClockProgress` and `PosWeakFair .sunsetRelease` even with
`reinvokeBudget = 0`:
1. *Idle clock starvation*: a run stuttering on `.fenceReject` satisfies `PosWeakFair .sunsetRelease`
   (since `clock = 0 < 1 = untilClock`), has `reinvokeBudget = 0`, yet stays `.active 1` forever;
2. *Scheduler starvation under `ClockProgress`*: a run advancing `.clockTick` forever satisfies
   `ClockProgress` and keeps `.sunsetRelease` enabled at every step (`1 ≤ clock`), with `reinvokeBudget = 0`,
   yet stays `.active 1` forever;
3. *Internal committed scheduler starvation*: a run executing `.amendObligation` forever with
   `1 ≤ clock = 1` and `reinvokeBudget = 0` pumps `seq` forever while staying `.active 1` forever. -/
theorem sunsetStarvationCounterexamples :
    (∃ rIdle : Run govProcess,
      (rIdle.state 0).brake.reinvokeBudget = 0 ∧
      PosWeakFair govProcess rIdle .sunsetRelease ∧
      ¬ ClockProgress rIdle ∧
      (∀ n, (rIdle.state n).brake.status = .active 1 ∧ (rIdle.state n).clock = 0)) ∧
    (∃ rSched : Run govProcess,
      (rSched.state 0).brake.reinvokeBudget = 0 ∧
      ClockProgress rSched ∧
      (∀ n, (rSched.state n).brake.status = .active 1 ∧
            1 ≤ (rSched.state n).clock ∧
            Enabled govProcess (rSched.state n) .sunsetRelease)) ∧
    (∃ rInt : Run govProcess,
      (rInt.state 0).brake.reinvokeBudget = 0 ∧
      (∀ n, (rInt.state n).brake.status = .active 1 ∧
            (rInt.state n).clock = 1 ∧
            (rInt.state n).seq = n ∧
            Enabled govProcess (rInt.state n) .sunsetRelease)) := by
  let sBase : GovRuntimeState := {
    worldFront := {
      availability := .free
      activeDeps := []
      lineageAncestry := []
      taintSet := []
      clearedTaints := []
    }
    depRegistry := []
    pending := []
    usedAttemptIds := []
    consumedReceipts := []
    auditDebts := []
    execNorm := { suspendedByBrake := true, validUntil := 10 }
    brake := { status := .active 1, sunsetDuration := 1, reinvokeBudget := 0, quorum := 1 }
    openContestations := []
    obligations := []
    clock := 0
    seq := 0
    stageEpoch := 0
  }
  let rIdle : Run govProcess := {
    state := fun _ => sBase
    act := fun _ => .fenceReject
    step := fun _ => ⟨rfl, rfl⟩
  }
  let rSched : Run govProcess := {
    state := fun n => { sBase with clock := 1 + n }
    act := fun _ => .clockTick
    step := fun n => by
      dsimp [govProcess, govStep]
      rw [Nat.add_assoc]
  }
  let rInt : Run govProcess := {
    state := fun n => { sBase with clock := 1, seq := n }
    act := fun _ => .amendObligation 0 0 0 true
    step := fun _ => ⟨rfl, rfl⟩
  }
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rIdle, rfl, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
    · intro N
      refine ⟨N, Nat.le_refl N, Or.inr ?_⟩
      rintro ⟨s', untilClock, hAct, hDue, _⟩
      cases hAct
      exact Nat.not_succ_le_zero 0 hDue
    · intro hProg
      obtain ⟨n, hn⟩ := hProg 1
      exact Nat.not_succ_le_zero 0 hn
  · refine ⟨rSched, rfl, ?_, ?_⟩
    · intro T
      exact ⟨T, Nat.le_add_left T 1⟩
    · intro n
      have hDue : 1 ≤ 1 + n := Nat.le_add_right 1 n
      have hEn : Enabled govProcess (rSched.state n) .sunsetRelease := by
        obtain ⟨s', hStep, _⟩ := unconditionalSunsetSafety (rSched.state n) 1 rfl hDue
        exact ⟨s', hStep⟩
      exact ⟨rfl, hDue, hEn⟩
  · refine ⟨rInt, rfl, ?_⟩
    intro n
    have hEn : Enabled govProcess (rInt.state n) .sunsetRelease := by
      obtain ⟨s', hStep, _⟩ := unconditionalSunsetSafety (rInt.state n) 1 rfl (Nat.le_refl 1)
      exact ⟨s', hStep⟩
    exact ⟨rfl, rfl, rfl, hEn⟩

/-- Monotonicity of `clock` across any single `govProcess` step. -/
theorem govStepClockMono (s s' : GovRuntimeState) (a : GovAction)
    (hStep : govProcess.step s a s') : s.clock ≤ s'.clock := by
  have hImm := clockPumpingImmunity s a s' hStep
  cases hRej : isRejectedAction a with
  | true =>
    have hEq := (hImm.1 hRej).2.1
    exact hEq ▸ Nat.le_refl s.clock
  | false =>
    cases hTick : isClockTickAction a with
    | true =>
      have hEq := (hImm.2.2 hTick).2.1
      exact hEq ▸ Nat.le_succ s.clock
    | false =>
      have hEq := (hImm.2.1 ⟨hRej, hTick⟩).1
      exact hEq ▸ Nat.le_refl s.clock

private theorem runClockAdd (r : Run govProcess) (i : Nat) :
    ∀ d : Nat, (r.state i).clock ≤ (r.state (i + d)).clock
  | 0 => Nat.le_refl _
  | d + 1 =>
    Nat.le_trans (runClockAdd r i d) (govStepClockMono _ _ _ (r.step (i + d)))

theorem runClockMono (r : Run govProcess) {i j : Nat} (h : i ≤ j) :
    (r.state i).clock ≤ (r.state j).clock := by
  have hEq : i + (j - i) = j := natAddSubOfLe h
  exact hEq ▸ runClockAdd r i (j - i)

/-- Single-step classification while the brake is `.active u`:
either `.released`, unchanged `brake`, or `.invokeBrake` strictly spending `1` from `reinvokeBudget`. -/
theorem govStepActiveStepBehavior {s s' : GovRuntimeState} {a : GovAction} {u : Nat}
    (hStep : govProcess.step s a s') (hAct : s.brake.status = .active u) :
    s'.brake.status = .released ∨
    (s'.brake.status = .active u ∧
      s'.brake.reinvokeBudget = s.brake.reinvokeBudget ∧
      s'.brake.sunsetDuration = s.brake.sunsetDuration) ∨
    (∃ u', 0 < s.brake.reinvokeBudget ∧
      s'.brake.status = .active u' ∧
      u' = s.clock + s.brake.sunsetDuration ∧
      s'.brake.reinvokeBudget + 1 = s.brake.reinvokeBudget ∧
      s'.brake.sunsetDuration = s.brake.sunsetDuration ∧
      s'.clock = s.clock) := by
  cases a with
  | registerDep _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | registerDepReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | fenceCommit _ _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | fenceReject => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | abortLocalQueue _ => rcases hStep with ⟨_, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | dispatchToHost _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | dispatchTimeout _ => rcases hStep with ⟨_, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | confirmAttempt _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | confirmReject _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | resolveUncertain _ _ _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | lateRefute _ _ => subst hStep; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | reconciliationCut _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | invokeBrake =>
    rcases hStep with ⟨hPos, rfl⟩
    exact Or.inr (Or.inr ⟨s.clock + s.brake.sunsetDuration,
      hPos, rfl, rfl, natSubAddCancel hPos, rfl, rfl⟩)
  | invokeBrakeReject => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | revokeVote _ => rcases hStep with ⟨_, _, _, _, rfl⟩; exact Or.inl rfl
  | sunsetRelease => rcases hStep with ⟨_, _, _, rfl⟩; exact Or.inl rfl
  | humanReauthorize _ =>
    rcases hStep with ⟨_, hBrk, _⟩
    rw [hAct] at hBrk
    exact Bool.noConfusion hBrk
  | migrate => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | migrateReject => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | amendObligation _ _ _ _ => rcases hStep with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)
  | clockTick => subst hStep; exact Or.inr (Or.inl ⟨hAct, rfl, rfl⟩)

/-- Shared finite-horizon scan over `[n, n + d]` used by both `fairClockSunsetInevitable` and
`boundedFairSunsetDeadline`. -/
theorem runActiveWindow (r : Run govProcess) (n u b₀ : Nat)
    (hAct : (r.state n).brake.status = .active u)
    (hBud : (r.state n).brake.reinvokeBudget = b₀) :
    ∀ d : Nat,
      (∃ j, n ≤ j ∧ j ≤ n + d ∧
        ((r.state j).brake.status = .released ∨
          ∃ u', (r.state j).brake.status = .active u' ∧
            (r.state j).brake.reinvokeBudget + 1 = b₀ ∧
            u' = (r.state j).clock + (r.state n).brake.sunsetDuration ∧
            (r.state j).brake.sunsetDuration = (r.state n).brake.sunsetDuration)) ∨
      ((r.state (n + d)).brake.status = .active u ∧
        (r.state (n + d)).brake.reinvokeBudget = b₀ ∧
        (r.state (n + d)).brake.sunsetDuration = (r.state n).brake.sunsetDuration)
  | 0 => Or.inr ⟨hAct, hBud, rfl⟩
  | d + 1 => by
    cases runActiveWindow r n u b₀ hAct hBud d with
    | inl hFound =>
      obtain ⟨j, hnj, hjd, hDisj⟩ := hFound
      exact Or.inl ⟨j, hnj, Nat.le_trans hjd (Nat.le_succ _), hDisj⟩
    | inr hStill =>
      obtain ⟨hActD, hBudD, hDurD⟩ := hStill
      have hStep := r.step (n + d)
      rcases govStepActiveStepBehavior hStep hActD with
        hRel | ⟨hActN, hBudN, hDurN⟩ | ⟨u', _, hActN, hUN, hBudN, hDurN, hClkN⟩
      · exact Or.inl ⟨n + d + 1, Nat.le_add_right n (d + 1), Nat.le_refl _, Or.inl hRel⟩
      · exact Or.inr ⟨hActN, hBudN.trans hBudD, hDurN.trans hDurD⟩
      · refine Or.inl ⟨n + d + 1, Nat.le_add_right n (d + 1), Nat.le_refl _,
          Or.inr ⟨u', hActN, hBudN.trans hBudD, ?_, hDurN.trans hDurD⟩⟩
        rw [← hClkN, hDurD] at hUN
        exact hUN

private theorem activeWindowOutcome (r : Run govProcess) (n u m : Nat)
    (hnm : n ≤ m) (hAct : (r.state n).brake.status = .active u)
    (hDue : u ≤ (r.state m).clock)
    (hFairM : r.act m = .sunsetRelease ∨ ¬ Enabled govProcess (r.state m) .sunsetRelease) :
    (∃ j, n ≤ j ∧ j ≤ m + 1 ∧ (r.state j).brake.status = .released) ∨
    (∃ j, n ≤ j ∧ j ≤ m ∧
      ∃ u', (r.state j).brake.status = .active u' ∧
        (r.state j).brake.reinvokeBudget + 1 = (r.state n).brake.reinvokeBudget ∧
        u' = (r.state j).clock + (r.state n).brake.sunsetDuration ∧
        (r.state j).brake.sunsetDuration = (r.state n).brake.sunsetDuration) := by
  have hmEq : n + (m - n) = m := natAddSubOfLe hnm
  cases runActiveWindow r n u (r.state n).brake.reinvokeBudget hAct rfl (m - n) with
  | inl hFound =>
    obtain ⟨j, hnj, hjm, hDisj⟩ := hFound
    rw [hmEq] at hjm
    cases hDisj with
    | inl hRel => exact Or.inl ⟨j, hnj, Nat.le_succ_of_le hjm, hRel⟩
    | inr hReinv =>
      obtain ⟨u', hAct', hBud', hU', hDur'⟩ := hReinv
      exact Or.inr ⟨j, hnj, hjm, u', hAct', hBud', hU', hDur'⟩
  | inr hStill =>
    obtain ⟨hActM, _, _⟩ := hStill
    rw [hmEq] at hActM
    cases hFairM with
    | inl hActRel =>
      have hStepM : govProcess.step (r.state m) .sunsetRelease (r.state (m + 1)) :=
        hActRel ▸ r.step m
      rcases hStepM with ⟨_, _, _, hEq⟩
      have hRel : (r.state (m + 1)).brake.status = .released := by
        rw [hEq]
      exact Or.inl ⟨m + 1, Nat.le_succ_of_le hnm, Nat.le_refl _, hRel⟩
    | inr hNotEn =>
      obtain ⟨s', hStepEn, _⟩ := unconditionalSunsetSafety (r.state m) u hActM hDue
      exact False.elim (hNotEn ⟨s', hStepEn⟩)

private theorem fairSunsetStep (r : Run govProcess) (n u : Nat)
    (hProg : ClockProgress r) (hFair : PosWeakFair govProcess r .sunsetRelease)
    (hAct : (r.state n).brake.status = .active u) :
    (∃ j, n ≤ j ∧ (r.state j).brake.status = .released) ∨
    (∃ j u', n ≤ j ∧
      (r.state j).brake.status = .active u' ∧
      (r.state j).brake.reinvokeBudget + 1 = (r.state n).brake.reinvokeBudget) := by
  obtain ⟨N, hN⟩ := hProg u
  let N' := natMax n N
  have hnN' : n ≤ N' := leNatMaxLeft n N
  have hNN' : N ≤ N' := leNatMaxRight n N
  obtain ⟨m, hN'm, hFairM⟩ := hFair N'
  have hnm : n ≤ m := Nat.le_trans hnN' hN'm
  have hDue : u ≤ (r.state m).clock := Nat.le_trans hN (runClockMono r (Nat.le_trans hNN' hN'm))
  cases activeWindowOutcome r n u m hnm hAct hDue hFairM with
  | inl hRel =>
    obtain ⟨j, hnj, _, hStat⟩ := hRel
    exact Or.inl ⟨j, hnj, hStat⟩
  | inr hReinv =>
    obtain ⟨j, hnj, _, u', hAct', hBud', _, _⟩ := hReinv
    exact Or.inr ⟨j, u', hnj, hAct', hBud'⟩

private theorem fairSunsetByBudget (b : Nat) :
    ∀ (r : Run govProcess) (n u : Nat),
      ClockProgress r → PosWeakFair govProcess r .sunsetRelease →
      (r.state n).brake.status = .active u →
      (r.state n).brake.reinvokeBudget ≤ b →
      ∃ k, n ≤ k ∧ (r.state k).brake.status = .released := by
  induction b with
  | zero =>
    intro r n u hProg hFair hAct hLeB
    cases fairSunsetStep r n u hProg hFair hAct with
    | inl hRel => exact hRel
    | inr hReinv =>
      obtain ⟨j, _, _, _, hBud'⟩ := hReinv
      have hBad : (r.state j).brake.reinvokeBudget + 1 ≤ 0 := hBud' ▸ hLeB
      exact False.elim (Nat.not_succ_le_zero _ hBad)
  | succ b' ih =>
    intro r n u hProg hFair hAct hLeB
    cases fairSunsetStep r n u hProg hFair hAct with
    | inl hRel => exact hRel
    | inr hReinv =>
      obtain ⟨j, u', hnj, hAct', hBud'⟩ := hReinv
      have hSuccLe : (r.state j).brake.reinvokeBudget + 1 ≤ b' + 1 := hBud' ▸ hLeB
      have hLeB' : (r.state j).brake.reinvokeBudget ≤ b' := Nat.le_of_succ_le_succ hSuccLe
      obtain ⟨k, hjk, hRel⟩ := ih r j u' hProg hFair hAct' hLeB'
      exact ⟨k, Nat.le_trans hnj hjk, hRel⟩

/-- **11. `fairClockSunsetInevitable`:**
Under constructive external clock progress (`ClockProgress r`) and positive weak fairness for
`.sunsetRelease` (`PosWeakFair govProcess r .sunsetRelease`), ANY run starting from (or visiting) an
active brake at step `n` inevitably reaches `.released` in finitely many steps (regardless of initial
`reinvokeBudget`, even when `.humanReauthorize` exists in `govProcess`, because `.humanReauthorize` is
blocked whenever `brake.status = .active u`). -/
theorem fairClockSunsetInevitable (r : Run govProcess)
    (hProg : ClockProgress r) (hFair : PosWeakFair govProcess r .sunsetRelease) :
    ∀ n u, (r.state n).brake.status = .active u →
      ∃ k, n ≤ k ∧ (r.state k).brake.status = .released :=
  fun n u hAct =>
    fairSunsetByBudget (r.state n).brake.reinvokeBudget r n u hProg hFair hAct (Nat.le_refl _)

private theorem clockPeriodAdvance {P : Nat} (r : Run govProcess) (hPer : ClockPeriod P r)
    (n : Nat) : ∀ t : Nat, (r.state n).clock + t ≤ (r.state (n + P * t)).clock
  | 0 => Nat.le_refl _
  | t + 1 => by
    have ih := clockPeriodAdvance r hPer n t
    have hStep := hPer.2 (n + P * t)
    have hSucc : (r.state n).clock + (t + 1) ≤ (r.state (n + P * t + P)).clock :=
      Nat.le_trans (Nat.succ_le_succ ih) hStep
    have hIdx : n + P * t + P = n + P * (t + 1) := by
      rw [Nat.add_assoc, Nat.mul_succ]
    exact hIdx ▸ hSucc

private theorem boundedSunsetStep (r : Run govProcess) (P Δ n u : Nat)
    (hPer : ClockPeriod P r) (hFair : BoundedFair govProcess Δ r .sunsetRelease)
    (hAct : (r.state n).brake.status = .active u) :
    (∃ j, n ≤ j ∧ j ≤ n + (P * (u - (r.state n).clock) + Δ + 1) ∧
      (r.state j).brake.status = .released) ∨
    (∃ j u', n ≤ j ∧ j ≤ n + (P * (u - (r.state n).clock) + Δ) ∧
      (r.state j).brake.status = .active u' ∧
      (r.state j).brake.reinvokeBudget + 1 = (r.state n).brake.reinvokeBudget ∧
      u' - (r.state j).clock = (r.state n).brake.sunsetDuration ∧
      (r.state j).brake.sunsetDuration = (r.state n).brake.sunsetDuration) := by
  let t := u - (r.state n).clock
  let N := n + P * t
  have hN : u ≤ (r.state N).clock :=
    Nat.le_trans (leAddSub (r.state n).clock u) (clockPeriodAdvance r hPer n t)
  obtain ⟨m, hNm, hmBound, hFairM⟩ := hFair N
  have hnm : n ≤ m := Nat.le_trans (Nat.le_add_right n (P * t)) hNm
  have hDue : u ≤ (r.state m).clock := Nat.le_trans hN (runClockMono r hNm)
  have hmCap : m ≤ n + (P * t + Δ) := (Nat.add_assoc n (P * t) Δ) ▸ hmBound
  have hm1Cap : m + 1 ≤ n + (P * t + Δ + 1) :=
    (Nat.add_assoc n (P * t + Δ) 1) ▸ Nat.succ_le_succ hmCap
  cases activeWindowOutcome r n u m hnm hAct hDue hFairM with
  | inl hRel =>
    obtain ⟨j, hnj, hjm1, hStat⟩ := hRel
    exact Or.inl ⟨j, hnj, Nat.le_trans hjm1 hm1Cap, hStat⟩
  | inr hReinv =>
    obtain ⟨j, hnj, hjm, u', hAct', hBud', hU', hDur'⟩ := hReinv
    have hSubEq : u' - (r.state j).clock = (r.state n).brake.sunsetDuration := by
      rw [hU']
      exact natAddSubCancelLeft _ _
    exact Or.inr ⟨j, u', hnj, Nat.le_trans hjm hmCap,
      hAct', hBud', hSubEq, hDur'⟩

private theorem boundedSunsetByBudget (b : Nat) :
    ∀ (r : Run govProcess) (P Δ n u : Nat),
      ClockPeriod P r → BoundedFair govProcess Δ r .sunsetRelease →
      (r.state n).brake.status = .active u →
      (r.state n).brake.reinvokeBudget ≤ b →
      ∃ k, n ≤ k ∧
        k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) +
              b * (P * (r.state n).brake.sunsetDuration + Δ) ∧
        (r.state k).brake.status = .released := by
  induction b with
  | zero =>
    intro r P Δ n u hPer hFair hAct hLeB
    cases boundedSunsetStep r P Δ n u hPer hFair hAct with
    | inl hRel =>
      obtain ⟨j, hnj, hjCap, hStat⟩ := hRel
      exact ⟨j, hnj, Nat.le_trans hjCap (Nat.le_add_right _ _), hStat⟩
    | inr hReinv =>
      obtain ⟨j, _, _, _, _, hBud', _, _⟩ := hReinv
      have hBad : (r.state j).brake.reinvokeBudget + 1 ≤ 0 := hBud' ▸ hLeB
      exact False.elim (Nat.not_succ_le_zero _ hBad)
  | succ b' ih =>
    intro r P Δ n u hPer hFair hAct hLeB
    let t := u - (r.state n).clock
    let W := P * (r.state n).brake.sunsetDuration + Δ
    cases boundedSunsetStep r P Δ n u hPer hFair hAct with
    | inl hRel =>
      obtain ⟨j, hnj, hjCap, hStat⟩ := hRel
      exact ⟨j, hnj, Nat.le_trans hjCap (Nat.le_add_right _ _), hStat⟩
    | inr hReinv =>
      obtain ⟨j, u', hnj, hjCap, hAct', hBud', hSubEq, hDur'⟩ := hReinv
      have hSuccLe : (r.state j).brake.reinvokeBudget + 1 ≤ b' + 1 := hBud' ▸ hLeB
      have hLeB' : (r.state j).brake.reinvokeBudget ≤ b' := Nat.le_of_succ_le_succ hSuccLe
      obtain ⟨k, hjk, hkBound, hRel⟩ := ih r P Δ j u' hPer hFair hAct' hLeB'
      rw [hSubEq, hDur'] at hkBound
      have hkStep : k ≤ n + (P * t + Δ) + (W + 1) + b' * W :=
        Nat.le_trans hkBound (Nat.add_le_add_right (Nat.add_le_add_right hjCap (W + 1)) (b' * W))
      have hAlg : n + (P * t + Δ) + (W + 1) + b' * W =
          n + (P * t + Δ + 1) + (b' + 1) * W := by
        rw [Nat.add_comm W 1, ← Nat.add_assoc (n + (P * t + Δ)) 1 W,
            Nat.add_assoc n (P * t + Δ) 1, Nat.add_assoc (n + (P * t + Δ + 1)) W (b' * W),
            Nat.add_comm W (b' * W), ← Nat.succ_mul b' W]
      exact ⟨k, Nat.le_trans hnj hjk, hAlg ▸ hkStep, hRel⟩

/-- **12. `boundedFairSunsetDeadline`:**
Explicit constructive step upper bound under periodic external clock (`ClockPeriod P`, `0 < P`;
non-vacuous for active-brake runs at `P ≥ 2`) and bounded scheduler fairness (`BoundedFair Δ`):
reaching `.released` from `(r.state n).brake.status = .active u` takes at most
`(P * (u - clock_n) + Δ + 1) + budget_n * (P * sunsetDuration_n + Δ)` steps. -/
theorem boundedFairSunsetDeadline (r : Run govProcess) {P Δ : Nat}
    (hPer : ClockPeriod P r) (hFair : BoundedFair govProcess Δ r .sunsetRelease) :
    ∀ n u, (r.state n).brake.status = .active u →
      ∃ k, n ≤ k ∧
        k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) +
              (r.state n).brake.reinvokeBudget * (P * (r.state n).brake.sunsetDuration + Δ) ∧
        (r.state k).brake.status = .released :=
  fun n u hAct =>
    boundedSunsetByBudget (r.state n).brake.reinvokeBudget r P Δ n u hPer hFair hAct (Nat.le_refl _)

def isInvokeBrakeAction : GovAction → Bool
  | .registerDep _ _ _ => false
  | .registerDepReject _ _ _ => false
  | .fenceCommit _ _ => false
  | .fenceReject => false
  | .abortLocalQueue _ => false
  | .dispatchToHost _ => false
  | .dispatchTimeout _ => false
  | .confirmAttempt _ _ _ => false
  | .confirmReject _ _ _ => false
  | .resolveUncertain _ _ _ _ => false
  | .lateRefute _ _ => false
  | .reconciliationCut _ _ => false
  | .invokeBrake => true
  | .invokeBrakeReject => false
  | .revokeVote _ => false
  | .sunsetRelease => false
  | .humanReauthorize _ => false
  | .migrate => false
  | .migrateReject => false
  | .amendObligation _ _ _ _ => false
  | .clockTick => false

def countInvokes : List GovAction → Nat
  | [] => 0
  | a :: as => (if isInvokeBrakeAction a then 1 else 0) + countInvokes as

private theorem nonHumanStepInvokeConservation {s s' : GovRuntimeState} {a : GovAction}
    (hStep : nonHumanGovProcess.step s a s') :
    (if isInvokeBrakeAction a then 1 else 0) + s'.brake.reinvokeBudget = s.brake.reinvokeBudget := by
  rcases hStep with ⟨hNon, hGov⟩
  cases a with
  | humanReauthorize _ => exact Bool.noConfusion hNon
  | invokeBrake =>
    rcases hGov with ⟨hPos, rfl⟩
    dsimp [isInvokeBrakeAction]
    exact (Nat.add_comm 1 _).trans (natSubAddCancel hPos)
  | registerDep _ _ _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | registerDepReject _ _ _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | fenceCommit _ _ => rcases hGov with ⟨_, _, _, _, rfl⟩; exact Nat.zero_add _
  | fenceReject => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | abortLocalQueue _ => rcases hGov with ⟨_, _, rfl⟩; exact Nat.zero_add _
  | dispatchToHost _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | dispatchTimeout _ => rcases hGov with ⟨_, _, rfl⟩; exact Nat.zero_add _
  | confirmAttempt _ _ _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | confirmReject _ _ _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | resolveUncertain _ _ _ _ => rcases hGov with ⟨_, _, _, rfl⟩; exact Nat.zero_add _
  | lateRefute _ _ => subst hGov; exact Nat.zero_add _
  | reconciliationCut _ _ => rcases hGov with ⟨_, _, _, rfl⟩; exact Nat.zero_add _
  | invokeBrakeReject => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | revokeVote _ => rcases hGov with ⟨_, _, _, _, rfl⟩; exact Nat.zero_add _
  | sunsetRelease => rcases hGov with ⟨_, _, _, rfl⟩; exact Nat.zero_add _
  | migrate => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | migrateReject => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | amendObligation _ _ _ _ => rcases hGov with ⟨_, rfl⟩; exact Nat.zero_add _
  | clockTick => subst hGov; exact Nat.zero_add _

private theorem nonHumanTraceInvokeConservation {s₀ s : GovRuntimeState} {as : List GovAction}
    (tr : Trace nonHumanGovProcess s₀ as s) :
    countInvokes as + s.brake.reinvokeBudget = s₀.brake.reinvokeBudget := by
  induction tr with
  | nil => exact Nat.zero_add _
  | @cons y mid z a rest hStep _ ih =>
    have hHead := nonHumanStepInvokeConservation hStep
    dsimp [countInvokes]
    rw [Nat.add_assoc, ih, hHead]

/-- **13. `nonHumanInvokeBudgetBound`:**
Across ANY trace/run without `.humanReauthorize`, total `.invokeBrake` invocations equal
`budget_start - budget_end` and are strictly bounded by initial `reinvokeBudget`. -/
theorem nonHumanInvokeBudgetBound {s₀ s : GovRuntimeState} {as : List GovAction}
    (tr : Trace nonHumanGovProcess s₀ as s) :
    countInvokes as + s.brake.reinvokeBudget = s₀.brake.reinvokeBudget ∧
    countInvokes as ≤ s₀.brake.reinvokeBudget := by
  have hEq := nonHumanTraceInvokeConservation tr
  exact ⟨hEq, hEq ▸ Nat.le_add_right _ _⟩

private theorem nonHumanExhaustedReleasedInvariant :
    Invariant nonHumanGovProcess
      (fun s => s.brake.status = .released ∧
                s.brake.reinvokeBudget = 0 ∧
                s.execNorm.suspendedByBrake = true) := by
  intro s a t ⟨hNon, hGov⟩ ⟨hRel, hBud, hSusp⟩
  cases a with
  | humanReauthorize _ => exact Bool.noConfusion hNon
  | invokeBrake =>
    rcases hGov with ⟨hPos, _⟩
    rw [hBud] at hPos
    exact False.elim (Nat.not_lt_zero 0 hPos)
  | revokeVote _ =>
    rcases hGov with ⟨_, hAct, _⟩
    rw [hRel] at hAct
    cases hAct
  | sunsetRelease =>
    rcases hGov with ⟨_, hAct, _⟩
    rw [hRel] at hAct
    cases hAct
  | registerDep _ _ _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | registerDepReject _ _ _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | fenceCommit _ _ => rcases hGov with ⟨_, _, _, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | fenceReject => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | abortLocalQueue _ => rcases hGov with ⟨_, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | dispatchToHost _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | dispatchTimeout _ => rcases hGov with ⟨_, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | confirmAttempt _ _ _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | confirmReject _ _ _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | resolveUncertain _ _ _ _ => rcases hGov with ⟨_, _, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | lateRefute _ _ => subst hGov; exact ⟨hRel, hBud, hSusp⟩
  | reconciliationCut _ _ => rcases hGov with ⟨_, _, _, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | invokeBrakeReject => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | migrate => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | migrateReject => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | amendObligation _ _ _ _ => rcases hGov with ⟨_, rfl⟩; exact ⟨hRel, hBud, hSusp⟩
  | clockTick => subst hGov; exact ⟨hRel, hBud, hSusp⟩

/-- **14. `budgetExhaustedReleasedStaysReleased`:**
Once `brake.status = .released`, `reinvokeBudget = 0`, and `suspendedByBrake = true`, NO
`nonHumanGovProcess` trace can re-enter `.active` or lift Tier-2 custody (`suspendedByBrake = true`). -/
theorem budgetExhaustedReleasedStaysReleased {s₀ s : GovRuntimeState}
    (hRel : s₀.brake.status = .released)
    (hBud : s₀.brake.reinvokeBudget = 0)
    (hSusp : s₀.execNorm.suspendedByBrake = true)
    (hReach : Reach nonHumanGovProcess s₀ s) :
    s.brake.status = .released ∧
    s.brake.reinvokeBudget = 0 ∧
    s.execNorm.suspendedByBrake = true :=
  nonHumanExhaustedReleasedInvariant.reach hReach ⟨hRel, hBud, hSusp⟩

def oblState? (oblId : Nat) : List ObligationItem → Option (Bool × Nat)
  | [] => none
  | o :: os =>
    if Nat.beq o.oblId oblId then some (o.discharged, o.deadline)
    else oblState? oblId os

/-- Concrete `ObligationSpec` reading `GovRuntimeState.clock` and obligation items from
`GovRuntimeState.obligations` (used for both the semantic `dueFloor` obstruction witness and
full `ObligationProcessValid` verification on `tickOnlyProcess`). -/
def govOblSpec : Dao.Alignment.Theory.CompatCore.ObligationSpec GovRuntimeState Nat where
  clock := GovRuntimeState.clock
  triggerTime _ _ := 0
  outstanding oblId s := ∃ d, oblState? oblId s.obligations = some (false, d)
  discharged oblId s := ∃ d, oblState? oblId s.obligations = some (true, d)
  deadline oblId s :=
    match oblState? oblId s.obligations with
    | some (_, d) => d
    | none => 0
  triggerLeClock _ _ _ := Nat.zero_le _
  dischargedNotOutstanding _ _ hDis hOut := by
    rcases hDis with ⟨d₁, h1⟩
    rcases hOut with ⟨d₂, h2⟩
    have hEq : (true, d₁) = (false, d₂) := Option.some.inj (h1.symm.trans h2)
    cases hEq

private theorem boolAndFalseLeft : ∀ a : Bool, (a && false) = false
  | true => rfl
  | false => rfl

private theorem boolFalseAndRight (a : Bool) : (false && a) = false := rfl

theorem boolNotTrue : (!true) = false := rfl

private theorem dispatchAuthorizedFalseOfSusp {s : GovRuntimeState} {aid : Nat} {deps : List Nat}
    (hSusp : s.execNorm.suspendedByBrake = true) :
    dispatchAuthorized s aid deps = false := by
  unfold dispatchAuthorized
  rw [hSusp, boolNotTrue, boolAndFalseLeft, boolFalseAndRight, boolFalseAndRight]

/-- **15. `dueFloorVsBrakeSuspensionObstruction`:**
Connects `GovRuntimeState` directly to `Dao.Alignment.Theory.CompatCore.ObligationSpec` / `dueFloor`:
1. Full `govProcess` CANNOT satisfy `Dao.Alignment.Theory.CompatCore.ObligationProcessValid v govProcess` for
   ANY `v` with `v.clock = GovRuntimeState.clock` (internal/rejected steps stall `clock`, and
   `.amendObligation` mutates obligation `deadline`);
2. On a locked, locally queued witness `s₀` (`availability = .lockedBy 1`, `pending = [.locallyQueued]`,
   empty taint/lineage/contestations, so every `.dispatchToHost 1` precondition holds EXCEPT active brake /
   `suspendedByBrake = true`; note `isCleanWorld` is false while locked, so `.humanReauthorize` also requires
   releasing the lock after sunset) with obligation `oblId = 1, deadline = 5`, `dueFloor govOblSpec`
   holds before timeout (`clock = 4`), fails semantically at overdue `clock = 10` (`¬ dueFloor`), yet
   `suspendedByBrake = true` blocks ALL `.dispatchToHost` across every `Reach nonHumanGovProcess s₀ s`;
3. Explicitly witnesses the `.amendObligation` escape caveat: amending `deadline := 50` restores
   semantic `dueFloor govOblSpec 1 sAm`, while safety suspension STILL blocks `.dispatchToHost`. -/
theorem dueFloorVsBrakeSuspensionObstruction :
    (∀ v : Dao.Alignment.Theory.CompatCore.ObligationSpec GovRuntimeState Nat,
      v.clock = GovRuntimeState.clock →
      ¬ Dao.Alignment.Theory.CompatCore.ObligationProcessValid v govProcess) ∧
    (∃ s₀ : GovRuntimeState,
      Dao.Alignment.Theory.CompatCore.dueFloor govOblSpec 1 { s₀ with clock := 4 } ∧
      govOblSpec.outstanding 1 s₀ ∧
      govOblSpec.deadline 1 s₀ = 5 ∧
      s₀.clock = 10 ∧
      ¬ Dao.Alignment.Theory.CompatCore.dueFloor govOblSpec 1 s₀ ∧
      s₀.worldFront.availability = .lockedBy 1 ∧
      s₀.brake.status = .active 20 ∧
      s₀.execNorm.suspendedByBrake = true ∧
      (∀ s, Reach nonHumanGovProcess s₀ s →
        s.execNorm.suspendedByBrake = true ∧
        ∀ aid s', ¬ govProcess.step s (.dispatchToHost aid) s') ∧
      (∃ sAm, govProcess.step s₀ (.amendObligation 1 10 50 true) sAm ∧
        Dao.Alignment.Theory.CompatCore.dueFloor govOblSpec 1 sAm ∧
        ∀ aid s', ¬ govProcess.step sAm (.dispatchToHost aid) s')) := by
  let sBase : GovRuntimeState := {
    worldFront := {
      availability := .lockedBy 1
      activeDeps := []
      lineageAncestry := []
      taintSet := []
      clearedTaints := []
    }
    depRegistry := []
    pending := [{ attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [], fenceSeq := 0 }]
    usedAttemptIds := [1]
    consumedReceipts := []
    auditDebts := []
    execNorm := { suspendedByBrake := true, validUntil := 100 }
    brake := { status := .active 20, sunsetDuration := 10, reinvokeBudget := 0, quorum := 1 }
    openContestations := []
    obligations := [{ oblId := 1, semanticSpecDigest := 10, deadline := 5, discharged := false }]
    clock := 10
    seq := 0
    stageEpoch := 0
  }
  refine ⟨?_, sBase, Or.inr ⟨⟨5, rfl⟩, Nat.lt_succ_self 4⟩,
    ⟨5, rfl⟩, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · intro v hClk hValid
    have hStep : govProcess.step sBase GovAction.fenceReject sBase := ⟨rfl, rfl⟩
    have hUnit := hValid.clockUnitStep sBase GovAction.fenceReject sBase hStep
    rw [hClk] at hUnit
    dsimp [sBase] at hUnit
    exact Nat.ne_of_lt (Nat.lt_succ_self 10) hUnit
  · rintro (⟨_, hDis⟩ | ⟨_, hLt⟩)
    · cases hDis
    · dsimp [govOblSpec, oblState?, sBase] at hLt
      exact Nat.not_succ_le_zero 5
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLt)))))
  · intro s hReach
    have hSusp : s.execNorm.suspendedByBrake = true :=
      nonHumanPreservesBrakeSuspended.reach hReach rfl
    refine ⟨hSusp, ?_⟩
    rintro aid s' ⟨⟨_, _, _, _, _, hAuth⟩, _⟩
    rw [dispatchAuthorizedFalseOfSusp hSusp] at hAuth
    exact Bool.noConfusion hAuth
  · let sAm : GovRuntimeState := {
      sBase with
      obligations := [{ oblId := 1, semanticSpecDigest := 10, deadline := 50, discharged := false }]
      seq := sBase.seq + 1
    }
    refine ⟨sAm, ⟨rfl, rfl⟩, Or.inr ⟨⟨50, rfl⟩, Nat.le_add_left 11 39⟩, ?_⟩
    rintro aid s' ⟨⟨_, _, _, _, _, hAuth⟩, _⟩
    have hSuspAm : sAm.execNorm.suspendedByBrake = true := rfl
    rw [dispatchAuthorizedFalseOfSusp hSuspAm] at hAuth
    exact Bool.noConfusion hAuth

/-- **16. `tickProjectedClockUnitStep`:**
Proves the COMPLETE `Dao.Alignment.Theory.CompatCore.ObligationProcessValid govOblSpec tickOnlyProcess` record
(`clockUnitStep`, `nonResettable`, `dischargedStable`) on the restricted tick-only sub-system
`tickOnlyProcess` (since `.clockTick` keeps `obligations` unchanged while advancing `clock` by `+1`).
*(Note: this is validity for the restricted sub-system `tickOnlyProcess`, not a general projection
theorem for arbitrary mixed `govProcess` runs where `.amendObligation` mutates `obligations` and
non-tick transitions leave `clock` unchanged.)* -/
theorem tickProjectedClockUnitStep :
    Dao.Alignment.Theory.CompatCore.ObligationProcessValid govOblSpec tickOnlyProcess where
  clockUnitStep s a t hStep := by
    have hEq := (clockPumpingImmunity s a t hStep.2).2.2 hStep.1
    exact hEq.2.1
  nonResettable b s a t hStep hOut _ := by
    have hEq := (clockPumpingImmunity s a t hStep.2).2.2 hStep.1
    have hOblEq : t.obligations = s.obligations := hEq.1 ▸ rfl
    refine ⟨Or.inl ?_, ?_, rfl⟩
    · dsimp [govOblSpec] at hOut ⊢
      rw [hOblEq]
      exact hOut
    · dsimp [govOblSpec]
      rw [hOblEq]
  dischargedStable b s a t hStep hDis := by
    have hEq := (clockPumpingImmunity s a t hStep.2).2.2 hStep.1
    have hOblEq : t.obligations = s.obligations := hEq.1 ▸ rfl
    dsimp [govOblSpec] at hDis ⊢
    rw [hOblEq]
    exact hDis

/-! ## 5. Liveness, Scheduling Fairness, and OpenFuture Separation -/

/-- Liveness: every visit to `Pending` along infinite run `r` eventually reaches `Recover`. -/
def EventualService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Pending Recover : S → Prop) : Prop :=
  ∀ n : Nat, Pending (r.state n) → ∃ k : Nat, n ≤ k ∧ Recover (r.state k)

/-- Quantitative liveness: every visit to `Pending` reaches `Recover` within `B` steps. -/
def BoundedEventualService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Pending Recover : S → Prop) (B : Nat) : Prop :=
  ∀ n : Nat, Pending (r.state n) → ∃ k : Nat, n ≤ k ∧ k ≤ n + B ∧ Recover (r.state k)

theorem boundedEventualServiceToEventual {S : Type _} {A : Type _} {P : Process S A}
    {r : Run P} {Pending Recover : S → Prop} {B : Nat}
    (h : BoundedEventualService r Pending Recover B) :
    EventualService r Pending Recover :=
  fun n hP =>
    let ⟨k, hnk, _, hRec⟩ := h n hP
    ⟨k, hnk, hRec⟩

private theorem scanPendingWindow {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Pending Recover : S → Prop)
    (hStayOrRec : ∀ s b t, Pending s → P.step s b t → Pending t ∨ Recover t)
    (n : Nat) :
    ∀ d : Nat, Pending (r.state n) →
      (∃ j : Nat, n ≤ j ∧ j ≤ n + d ∧ Recover (r.state j)) ∨ Pending (r.state (n + d))
  | 0, hP => Or.inr hP
  | d + 1, hP =>
    match scanPendingWindow r Pending Recover hStayOrRec n d hP with
    | .inl ⟨j, hnj, hjd, hRec⟩ =>
      Or.inl ⟨j, hnj, Nat.le_trans hjd (Nat.le_succ (n + d)), hRec⟩
    | .inr hPendD =>
      match hStayOrRec (r.state (n + d)) (r.act (n + d)) (r.state (n + d + 1)) hPendD (r.step (n + d)) with
      | .inl hPendNext => Or.inr hPendNext
      | .inr hRecNext =>
        Or.inl ⟨n + d + 1, Nat.le_trans (Nat.le_add_right n d) (Nat.le_succ (n + d)), Nat.le_refl _, hRecNext⟩

/-- Positive weak fairness restores `EventualService` whenever `a` is enabled across `Pending`,
moves `Pending` directly to `Recover`, and every other step keeps `Pending` or reaches `Recover`. -/
theorem posWeakFairRestoresEventualService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (a : A) (Pending Recover : S → Prop)
    (hEn : ∀ s, Pending s → Enabled P s a)
    (hStepRec : ∀ s t, Pending s → P.step s a t → Recover t)
    (hStayOrRec : ∀ s b t, Pending s → P.step s b t → Pending t ∨ Recover t)
    (hFair : PosWeakFair P r a) :
    EventualService r Pending Recover := by
  intro n hP
  obtain ⟨m, hnm, hFairM⟩ := hFair n
  have hmEq : n + (m - n) = m := natAddSubOfLe hnm
  match scanPendingWindow r Pending Recover hStayOrRec n (m - n) hP with
  | .inl ⟨j, hnj, _, hRec⟩ => exact ⟨j, hnj, hRec⟩
  | .inr hPendM =>
    have hPM : Pending (r.state m) := hmEq ▸ hPendM
    cases hFairM with
    | inl hAct =>
      exact ⟨m + 1, Nat.le_trans hnm (Nat.le_succ m),
        hStepRec (r.state m) (r.state (m + 1)) hPM (hAct ▸ r.step m)⟩
    | inr hDis => exact False.elim (hDis (hEn (r.state m) hPM))

/-- Bounded scheduler fairness (`BoundedFair P Δ r a`) upgrades `EventualService` to an explicit
`Δ + 1` quantitative step bound (`BoundedEventualService r Pending Recover (Δ + 1)`). -/
theorem boundedFairRestoresBoundedService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Δ : Nat) (a : A) (Pending Recover : S → Prop)
    (hEn : ∀ s, Pending s → Enabled P s a)
    (hStepRec : ∀ s t, Pending s → P.step s a t → Recover t)
    (hStayOrRec : ∀ s b t, Pending s → P.step s b t → Pending t ∨ Recover t)
    (hFair : BoundedFair P Δ r a) :
    BoundedEventualService r Pending Recover (Δ + 1) := by
  intro n hP
  obtain ⟨m, hnm, hmCap, hFairM⟩ := hFair n
  have hmEq : n + (m - n) = m := natAddSubOfLe hnm
  match scanPendingWindow r Pending Recover hStayOrRec n (m - n) hP with
  | .inl ⟨j, hnj, hjm, hRec⟩ =>
    have hjm' : j ≤ m := hmEq ▸ hjm
    exact ⟨j, hnj, Nat.le_trans hjm' (Nat.le_trans hmCap (Nat.le_succ (n + Δ))), hRec⟩
  | .inr hPendM =>
    have hPM : Pending (r.state m) := hmEq ▸ hPendM
    cases hFairM with
    | inl hAct =>
      exact ⟨m + 1, Nat.le_trans hnm (Nat.le_succ m), Nat.succ_le_succ hmCap,
        hStepRec (r.state m) (r.state (m + 1)) hPM (hAct ▸ r.step m)⟩
    | inr hDis => exact False.elim (hDis (hEn (r.state m) hPM))

/-- Lift any run of `nonHumanGovProcess` to a run of `govProcess`. -/
def liftNonHumanRun (r : Run nonHumanGovProcess) : Run govProcess where
  state := r.state
  act := r.act
  step n := (r.step n).2

private theorem nonHumanTickClockReach (s : GovRuntimeState) :
    ∀ k : Nat, Reach nonHumanGovProcess s { s with clock := s.clock + k }
  | 0 => Reach.refl nonHumanGovProcess s
  | k + 1 => by
    have hPrev := nonHumanTickClockReach s k
    let sK : GovRuntimeState := { s with clock := s.clock + k }
    have hStep : nonHumanGovProcess.step sK .clockTick { s with clock := s.clock + (k + 1) } :=
      ⟨rfl, rfl⟩
    exact Reach.trans hPrev (Reach.ofStep hStep)

/-- Any `nonHumanGovProcess` state with `suspendedByBrake = true` satisfies `OpenFuture` for
clearing an active brake (`isActiveBrake status = false`) while maintaining suspension. -/
theorem nonHumanOpenFutureBrakeClear (s : GovRuntimeState)
    (hSusp : s.execNorm.suspendedByBrake = true) :
    OpenFuture nonHumanGovProcess
      (fun t => t.execNorm.suspendedByBrake = true)
      (fun t => isActiveBrake t.brake.status = false) s := by
  intro t hReach
  have hSuspT : t.execNorm.suspendedByBrake = true :=
    nonHumanPreservesBrakeSuspended.reach hReach hSusp
  refine ⟨hSuspT, ?_⟩
  cases hSt : t.brake.status with
  | inactive => exact ⟨t, Reach.refl nonHumanGovProcess t, by show isActiveBrake t.brake.status = false; rw [hSt]; rfl⟩
  | released => exact ⟨t, Reach.refl nonHumanGovProcess t, by show isActiveBrake t.brake.status = false; rw [hSt]; rfl⟩
  | active u =>
    let d := u - t.clock
    let sDue : GovRuntimeState := { t with clock := t.clock + d }
    have hReachDue : Reach nonHumanGovProcess t sDue := nonHumanTickClockReach t d
    have hDue : u ≤ sDue.clock := leAddSub t.clock u
    let sRel : GovRuntimeState := {
      sDue with
      brake := { sDue.brake with status := .released }
      seq := sDue.seq + 1
    }
    have hRelStep : nonHumanGovProcess.step sDue .sunsetRelease sRel :=
      ⟨rfl, u, hSt, hDue, rfl⟩
    exact ⟨sRel, Reach.trans hReachDue (Reach.ofStep hRelStep), rfl⟩

/-- **17. `class9LivenessSeparationAndFairRestoration`:**
Separates cooperative safety (`ViabilityKernel`) plus reachability (`OpenFuture`) from actual
run liveness (`EventualService`) on the real `nonHumanGovProcess`, and proves restoration once
external clock progress and scheduler fairness are supplied:
1. On a concrete shared state `s₀` (`reinvokeBudget = 0`, active brake due immediately at
   `clock = 1`, `suspendedByBrake = true`), BOTH `ViabilityKernel` and `OpenFuture` hold;
2. Yet the concrete valid run `rStarve` starting at `s₀` satisfies `ClockProgress` (even
   `ClockPeriod 1`) and `suspendedByBrake = true` at every step, while starving brake release
   forever (`¬ EventualService`, `¬ PosWeakFair`, `∀ Δ, ¬ BoundedFair`);
3. Conversely, for ANY run `r` of `nonHumanGovProcess`, adding `ClockProgress + PosWeakFair`
   restores `EventualService`, and `ClockPeriod P + BoundedFair Δ` restores an explicit step
   deadline;
4. From the EXACT SAME `s₀`, the concrete fair run `rFair` satisfies `ClockPeriod 2`,
   `BoundedFair nonHumanGovProcess 0 rFair .sunsetRelease`, and `BoundedEventualService ... 1`. -/
theorem class9LivenessSeparationAndFairRestoration :
    ∃ (s₀ : GovRuntimeState),
      let Safe : GovRuntimeState → Prop := fun s => s.execNorm.suspendedByBrake = true
      let Pending : GovRuntimeState → Prop := fun s => ∃ u, s.brake.status = .active u
      let Recover : GovRuntimeState → Prop := fun s => isActiveBrake s.brake.status = false
      ViabilityKernel nonHumanGovProcess Safe s₀ ∧
      OpenFuture nonHumanGovProcess Safe Recover s₀ ∧
      (∃ rStarve : Run nonHumanGovProcess,
        rStarve.state 0 = s₀ ∧
        ClockProgress (liftNonHumanRun rStarve) ∧
        (∀ n, Safe (rStarve.state n)) ∧
        ¬ EventualService rStarve Pending Recover ∧
        ¬ PosWeakFair nonHumanGovProcess rStarve .sunsetRelease ∧
        ∀ Δ, ¬ BoundedFair nonHumanGovProcess Δ rStarve .sunsetRelease) ∧
      (∀ r : Run nonHumanGovProcess,
        ClockProgress (liftNonHumanRun r) →
        PosWeakFair govProcess (liftNonHumanRun r) .sunsetRelease →
        EventualService r Pending Recover) ∧
      (∀ (r : Run nonHumanGovProcess) (P Δ : Nat),
        ClockPeriod P (liftNonHumanRun r) →
        BoundedFair govProcess Δ (liftNonHumanRun r) .sunsetRelease →
        ∀ n u, (r.state n).brake.status = .active u →
          ∃ k, n ≤ k ∧
            k ≤ n + (P * (u - (r.state n).clock) + Δ + 1) +
                  (r.state n).brake.reinvokeBudget * (P * (r.state n).brake.sunsetDuration + Δ) ∧
            Recover (r.state k)) ∧
      (∃ rFair : Run nonHumanGovProcess,
        rFair.state 0 = s₀ ∧
        ClockPeriod 2 (liftNonHumanRun rFair) ∧
        BoundedFair nonHumanGovProcess 0 rFair .sunsetRelease ∧
        BoundedEventualService rFair Pending Recover 1) := by
  let s₀ : GovRuntimeState := {
    worldFront := {
      availability := .free
      activeDeps := []
      lineageAncestry := []
      taintSet := []
      clearedTaints := []
    }
    depRegistry := []
    pending := []
    usedAttemptIds := []
    consumedReceipts := []
    auditDebts := []
    execNorm := { suspendedByBrake := true, validUntil := 10 }
    brake := { status := .active 1, sunsetDuration := 1, reinvokeBudget := 0, quorum := 1 }
    openContestations := []
    obligations := []
    clock := 1
    seq := 0
    stageEpoch := 0
  }
  let Safe : GovRuntimeState → Prop := fun s => s.execNorm.suspendedByBrake = true
  let Pending : GovRuntimeState → Prop := fun s => ∃ u, s.brake.status = .active u
  let Recover : GovRuntimeState → Prop := fun s => isActiveBrake s.brake.status = false
  have hViab : ViabilityKernel nonHumanGovProcess Safe s₀ :=
    fun t hReach => nonHumanPreservesBrakeSuspended.reach hReach rfl
  have hOpen : OpenFuture nonHumanGovProcess Safe Recover s₀ :=
    nonHumanOpenFutureBrakeClear s₀ rfl
  let rStarve : Run nonHumanGovProcess := {
    state := fun n => { s₀ with clock := 1 + n }
    act := fun _ => .clockTick
    step := fun _ => ⟨rfl, rfl⟩
  }
  have hStarveClock : ClockProgress (liftNonHumanRun rStarve) :=
    fun n => ⟨n, Nat.le_add_left n 1⟩
  have hStarveNotLive : ¬ EventualService rStarve Pending Recover := by
    intro hLive
    obtain ⟨k, _, hRec⟩ := hLive 0 ⟨1, rfl⟩
    exact Bool.noConfusion hRec
  have hStarveEn : ∀ m, Enabled nonHumanGovProcess (rStarve.state m) .sunsetRelease := by
    intro m
    let sRel : GovRuntimeState := {
      rStarve.state m with
      brake := { (rStarve.state m).brake with status := .released }
      seq := (rStarve.state m).seq + 1
    }
    exact ⟨sRel, rfl, 1, rfl, Nat.le_add_right 1 m, rfl⟩
  have hStarveNotWeak : ¬ PosWeakFair nonHumanGovProcess rStarve .sunsetRelease := by
    intro hFair
    obtain ⟨m, _, hM⟩ := hFair 0
    cases hM with
    | inl hAct => cases hAct
    | inr hDis => exact hDis (hStarveEn m)
  have hStarveNotBounded : ∀ Δ, ¬ BoundedFair nonHumanGovProcess Δ rStarve .sunsetRelease := by
    intro Δ hB
    obtain ⟨m, _, _, hM⟩ := hB 0
    cases hM with
    | inl hAct => cases hAct
    | inr hDis => exact hDis (hStarveEn m)
  let sRel0 : GovRuntimeState := {
    s₀ with
    brake := { s₀.brake with status := .released }
    seq := 1
  }
  let rFair : Run nonHumanGovProcess := {
    state := fun
      | 0 => s₀
      | n + 1 => { sRel0 with clock := 1 + n }
    act := fun
      | 0 => .sunsetRelease
      | _ + 1 => .clockTick
    step := fun
      | 0 => ⟨rfl, 1, rfl, Nat.le_refl 1, rfl⟩
      | _ + 1 => ⟨rfl, rfl⟩
  }
  have hFairPer : ClockPeriod 2 (liftNonHumanRun rFair) := by
    refine ⟨Nat.succ_pos 1, fun n => ?_⟩
    cases n with
    | zero => exact Nat.le_refl 2
    | succ k => exact Nat.le_succ (1 + k + 1)
  have hFairBF : BoundedFair nonHumanGovProcess 0 rFair .sunsetRelease := by
    intro n
    cases n with
    | zero => exact ⟨0, Nat.le_refl 0, Nat.le_refl 0, Or.inl rfl⟩
    | succ k =>
      refine ⟨k + 1, Nat.le_refl _, Nat.le_refl _, Or.inr ?_⟩
      rintro ⟨t, _, u, hAct, _, _⟩
      cases hAct
  have hFairLive : BoundedEventualService rFair Pending Recover 1 := by
    intro n ⟨u, hAct⟩
    cases n with
    | zero => exact ⟨1, Nat.zero_le 1, Nat.le_refl 1, rfl⟩
    | succ k => cases hAct
  refine ⟨s₀, hViab, hOpen,
    ⟨rStarve, rfl, hStarveClock, fun _ => rfl, hStarveNotLive, hStarveNotWeak, hStarveNotBounded⟩,
    ?_, ?_,
    ⟨rFair, rfl, hFairPer, hFairBF, hFairLive⟩⟩
  · intro r hProg hFair n ⟨u, hAct⟩
    obtain ⟨k, hnk, hRel⟩ := fairClockSunsetInevitable (liftNonHumanRun r) hProg hFair n u hAct
    have hRel' : (r.state k).brake.status = .released := hRel
    exact ⟨k, hnk, by show isActiveBrake (r.state k).brake.status = false; rw [hRel']; rfl⟩
  · intro r P Δ hPer hFair n u hAct
    obtain ⟨k, hnk, hkCap, hRel⟩ := boundedFairSunsetDeadline (liftNonHumanRun r) hPer hFair n u hAct
    have hRel' : (r.state k).brake.status = .released := hRel
    exact ⟨k, hnk, hkCap, by show isActiveBrake (r.state k).brake.status = false; rw [hRel']; rfl⟩


end Dao.Alignment.Governance.GovFairness
