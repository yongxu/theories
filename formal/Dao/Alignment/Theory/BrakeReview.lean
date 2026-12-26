import Dao.Core.Meta
import Dao.Core.Dissipation.Deadlines
import Dao.Alignment.Theory.CoAlignment

/-!
# Formal scope boundaries of the constitutional brake model

**Main theorem.** `constitutionalBrakeBoundarySummary`: After invocation under a positive quorum threshold, quorum revocation is unreachable and release requires a sunset tick; recovery remains open from every safe state.

Core boundary audit (`Init` + `Dao.Core.*` + `Dao.Alignment.Theory.CoAlignment` only,
zero `Mathlib`, zero `deriving Repr`, zero `Classical.propDecidable`).

Promoted from `docs/design/direction-review/rework/BrakeReview.lean` to make the exact scope
of `Dao.Alignment.Theory.CoAlignment.constitutionalBrakeProcess` and `constitutionalBrakePreservation`
machine-checked inside `Dao.Alignment`:
1. `belowQuorumStays` & `noQuorumAfterInvocation`: once `.invokeBrake` fires under any
   positive `quorumThreshold`, `quorumVotes` is reset to `0` and no action in the 4-action
   process ever increments `quorumVotes`, so `.quorumRevoke` is unreachable (`¬ Enabled`)
   from every subsequent reachable state;
2. `releaseStepMustBeSunsetTick`, `traceAfterInvocationNoQuorum`, & `releaseTraceRequiresTick`:
   after a positive-threshold invocation, any transition releasing `brakeActive` from `true`
   to `false` must be `.tick` with `ticksRemaining ≤ 1`, and any releasing finite trace uses
   `.tick` without `.quorumRevoke`;
3. `recoveryExists` & `possibleVersusInevitable`: `OpenFuture` follows from `brakeSafe` alone
   via `.tick` sunset expiry (without needing `AirGapCut` or `.quorumRevoke`), yet coexists
   at the very same post-invocation state with an admissible infinite run (`repeated`) that
   keeps `brakeActive = true` forever via repeated `.invokeBrake`.
-/

namespace Dao.Alignment.Theory.BrakeReview

open Dao.Core.Kernel.Unfolding
open Dao.Core.Dissipation.Deadlines
open Dao.Alignment.Theory.CoAlignment

/-- Whenever votes are strictly below threshold, none of the four actions in
`constitutionalBrakeProcess` can raise votes to meet the threshold. -/
theorem belowQuorumStays :
    Invariant constitutionalBrakeProcess (fun s => s.quorumVotes < s.quorumThreshold) := by
  intro s a t hStep hShort
  have hPos : 0 < s.quorumThreshold := Nat.lt_of_le_of_lt (Nat.zero_le _) hShort
  cases a with
  | invokeBrake =>
    rcases hStep with ⟨_, _, rfl⟩
    exact hPos
  | steadyOperate =>
    rcases hStep with ⟨_, _, rfl⟩
    exact hPos
  | quorumRevoke =>
    exact False.elim ((Nat.not_le_of_lt hShort) hStep.2.1)
  | tick =>
    rcases hStep with ⟨_, hEq⟩
    cases h : s.ticksRemaining with
    | zero =>
      rw [h] at hEq
      dsimp only at hEq
      subst hEq
      exact hPos
    | succ k =>
      rw [h] at hEq
      dsimp only at hEq
      subst hEq
      exact hShort

/-- Whenever `quorumThreshold > 0`, invoking the brake zeroes `quorumVotes`, making
`.quorumRevoke` permanently disabled across all subsequently reachable states. -/
theorem noQuorumAfterInvocation {s t : ConstitutionalBrakeState}
    (hPos : 0 < s.quorumThreshold)
    (hInvoke : constitutionalBrakeProcess.step s .invokeBrake t) :
    ∀ u, Reach constitutionalBrakeProcess t u →
      ¬ Enabled constitutionalBrakeProcess u .quorumRevoke := by
  have hShort : t.quorumVotes < t.quorumThreshold := by
    rcases hInvoke with ⟨_, _, rfl⟩
    exact hPos
  rintro u hPath ⟨v, hRevoke⟩
  exact (Nat.not_le_of_lt (belowQuorumStays.reach hPath hShort)) hRevoke.2.1

/-- After a positive-threshold invocation, any single transition releasing an active brake
(`u.brakeActive = true` to `v.brakeActive = false`) must be a sunset `.tick` with
`u.ticksRemaining ≤ 1`. -/
theorem releaseStepMustBeSunsetTick {s t u v : ConstitutionalBrakeState} {a : BrakeAction}
    (hPos : 0 < s.quorumThreshold)
    (hInvoke : constitutionalBrakeProcess.step s .invokeBrake t)
    (hReach : Reach constitutionalBrakeProcess t u)
    (hActive : u.brakeActive = true)
    (hStep : constitutionalBrakeProcess.step u a v)
    (hReleased : v.brakeActive = false) :
    a = .tick ∧ u.ticksRemaining ≤ 1 := by
  cases a with
  | invokeBrake =>
    rcases hStep with ⟨_, _, rfl⟩
    exact Bool.noConfusion hReleased
  | steadyOperate =>
    rcases hStep with ⟨hOff, _, _⟩
    exact Bool.noConfusion (hActive.symm.trans hOff)
  | quorumRevoke =>
    exact False.elim (noQuorumAfterInvocation hPos hInvoke u hReach ⟨v, hStep⟩)
  | tick =>
    refine ⟨rfl, ?_⟩
    rcases hStep with ⟨_, hEq⟩
    cases hk : u.ticksRemaining with
    | zero => exact Nat.zero_le 1
    | succ k =>
      cases k with
      | zero => exact Nat.le_refl 1
      | succ k' =>
        rw [hk] at hEq
        dsimp only at hEq
        subst hEq
        exact Bool.noConfusion hReleased

/-- Helper: no finite trace starting below quorum ever executes `.quorumRevoke`. -/
theorem traceBelowQuorumNoRevoke {t u : ConstitutionalBrakeState} {w : List BrakeAction}
    (hShort : t.quorumVotes < t.quorumThreshold)
    (hTr : Trace constitutionalBrakeProcess t w u) :
    BrakeAction.quorumRevoke ∉ w := by
  induction hTr with
  | nil _ =>
    intro hMem
    cases hMem
  | @cons s m v a as hStep _ ih =>
    intro hMem
    cases hMem with
    | head =>
      exact Nat.not_le_of_lt hShort hStep.2.1
    | tail _ hTail =>
      exact ih (belowQuorumStays s a m hStep hShort) hTail

/-- No finite trace following a positive-threshold `.invokeBrake` ever contains `.quorumRevoke`. -/
theorem traceAfterInvocationNoQuorum {s t u : ConstitutionalBrakeState} {w : List BrakeAction}
    (hPos : 0 < s.quorumThreshold)
    (hInvoke : constitutionalBrakeProcess.step s .invokeBrake t)
    (hTr : Trace constitutionalBrakeProcess t w u) :
    BrakeAction.quorumRevoke ∉ w := by
  have hShort : t.quorumVotes < t.quorumThreshold := by
    rcases hInvoke with ⟨_, _, rfl⟩
    exact hPos
  exact traceBelowQuorumNoRevoke hShort hTr

/-- Helper: any finite trace from a below-quorum active state to a released state must contain
at least one `.tick` transition. -/
theorem traceActiveReleaseRequiresTick {t u : ConstitutionalBrakeState} {w : List BrakeAction}
    (hShort : t.quorumVotes < t.quorumThreshold)
    (hActive : t.brakeActive = true)
    (hTr : Trace constitutionalBrakeProcess t w u)
    (hReleased : u.brakeActive = false) :
    BrakeAction.tick ∈ w := by
  induction hTr with
  | nil _ =>
    exact Bool.noConfusion (hActive.symm.trans hReleased)
  | @cons s m v a as hStep _ ih =>
    cases a with
    | tick => exact List.Mem.head _
    | invokeBrake =>
      have hmShort : m.quorumVotes < m.quorumThreshold :=
        belowQuorumStays s .invokeBrake m hStep hShort
      have hmActive : m.brakeActive = true := by
        rcases hStep with ⟨_, _, rfl⟩
        rfl
      exact List.Mem.tail _ (ih hmShort hmActive hReleased)
    | steadyOperate =>
      exact Bool.noConfusion (hActive.symm.trans hStep.1)
    | quorumRevoke =>
      exact False.elim (Nat.not_le_of_lt hShort hStep.2.1)

/-- Any finite trace from a positive-threshold post-invocation state to a released state
(`u.brakeActive = false`) must use `.tick` and can never use `.quorumRevoke`. -/
theorem releaseTraceRequiresTick {s t u : ConstitutionalBrakeState} {w : List BrakeAction}
    (hPos : 0 < s.quorumThreshold)
    (hInvoke : constitutionalBrakeProcess.step s .invokeBrake t)
    (hTr : Trace constitutionalBrakeProcess t w u)
    (hReleased : u.brakeActive = false) :
    BrakeAction.tick ∈ w ∧ BrakeAction.quorumRevoke ∉ w := by
  have hShort : t.quorumVotes < t.quorumThreshold := by
    rcases hInvoke with ⟨_, _, rfl⟩
    exact hPos
  have hActive : t.brakeActive = true := by
    rcases hInvoke with ⟨_, _, rfl⟩
    rfl
  exact ⟨traceActiveReleaseRequiresTick hShort hActive hTr hReleased,
    traceBelowQuorumNoRevoke hShort hTr⟩

/-- `OpenFuture` recovery follows directly from the state-machine invariant `brakeSafe` and
sunset countdown `brakeCanSunsetReachZero`, without requiring `AirGapCut` or `.quorumRevoke`. -/
theorem recoveryExists {s : ConstitutionalBrakeState} (hSafe : brakeSafe s) :
    OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s := by
  intro t hPath
  have ht := brakeSafeInvariant.reach hPath hSafe
  exact ⟨ht, brakeCanSunsetReachZero t ht⟩

/-- Concrete off-state witness with `sunsetMax = 1` and positive `quorumThreshold = 1`. -/
def off : ConstitutionalBrakeState := {
  brakeActive := false, sunsetMax := 1, ticksRemaining := 0,
  quorumVotes := 0, quorumThreshold := 1,
  keyOutsideAiWriteClosure := true, humanAgencyPreserved := true
}

/-- Concrete post-invocation active state reached from `off` via `.invokeBrake`. -/
def active : ConstitutionalBrakeState := { off with brakeActive := true, ticksRemaining := 1 }

/-- Admissible infinite run that re-invokes `.invokeBrake` at every step, keeping
`brakeActive = true` indefinitely without violating any transition guard. -/
def repeated : Run constitutionalBrakeProcess where
  state _ := active
  act _ := .invokeBrake
  step _ := ⟨rfl, Nat.le_refl 1, rfl⟩

/-- **Possibility vs. Inevitability Witness (`possibleVersusInevitable`):**
From the same safe post-invocation state `active` (reached in one step from `off`):
1. `OpenFuture` holds and a single `.tick` step releases the brake to `brakeRecover off`;
2. An admissible infinite run (`repeated`) keeps `brakeActive = true` at every step `n`. -/
theorem possibleVersusInevitable :
    constitutionalBrakeProcess.step off .invokeBrake active ∧
    OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover active ∧
    constitutionalBrakeProcess.step active .tick off ∧ brakeRecover off ∧
    (∃ r : Run constitutionalBrakeProcess, r.state 0 = active ∧
      ∀ n, (r.state n).brakeActive = true) :=
  ⟨⟨rfl, Nat.le_refl 1, rfl⟩, recoveryExists ⟨rfl, rfl, Nat.le_refl 1⟩,
   ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, Nat.zero_le 1⟩, repeated, rfl, fun _ => rfl⟩

/-- **Constitutional Brake Boundary Summary (`constitutionalBrakeBoundarySummary`, P2 obstruction):**
Bundles the exact formal limits of `Dao.Alignment.Theory.CoAlignment.constitutionalBrakeProcess`:
1. Positive-threshold `.invokeBrake` permanently disables `.quorumRevoke` across all reachable states;
2. Every post-invocation releasing trace must contain `.tick` and never contains `.quorumRevoke`;
3. `OpenFuture` follows from `brakeSafe` alone via sunset expiry, yet coexists with an infinite
   admissible run keeping `brakeActive = true` forever via repeated `.invokeBrake`. -/
@[pillar P2 obstruction]
theorem constitutionalBrakeBoundarySummary :
    (∀ s t, 0 < s.quorumThreshold → constitutionalBrakeProcess.step s .invokeBrake t →
      ∀ u, Reach constitutionalBrakeProcess t u →
        ¬ Enabled constitutionalBrakeProcess u .quorumRevoke) ∧
    (∀ s t u w, 0 < s.quorumThreshold → constitutionalBrakeProcess.step s .invokeBrake t →
      Trace constitutionalBrakeProcess t w u → u.brakeActive = false →
      BrakeAction.tick ∈ w ∧ BrakeAction.quorumRevoke ∉ w) ∧
    (∀ s, brakeSafe s → OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s) ∧
    (constitutionalBrakeProcess.step off .invokeBrake active ∧
     OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover active ∧
     constitutionalBrakeProcess.step active .tick off ∧ brakeRecover off ∧
     (∃ r : Run constitutionalBrakeProcess, r.state 0 = active ∧
       ∀ n, (r.state n).brakeActive = true)) :=
  ⟨fun _ _ hPos hInv => noQuorumAfterInvocation hPos hInv,
   fun _ _ _ _ hPos hInv hTr hRel => releaseTraceRequiresTick hPos hInv hTr hRel,
   fun _ hSafe => recoveryExists hSafe,
   possibleVersusInevitable⟩

end Dao.Alignment.Theory.BrakeReview
