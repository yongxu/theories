import Dao.Alignment.CoAlignment

/-!
独立复核，基于 theories 的本地 main fbc4e68b7f。
从仓库根目录用 ./formal/lakew env lean 加本文件的绝对路径复核。

只使用原有的过程和动作。这里没有假定时钟必然推进，
也没有添加外界可以改变票数的转移。
-/
namespace BrakeReview

open Dao.Core.Unfolding Dao.Core.Persistence Dao.Alignment.CoAlignment

/-- 门槛还差票时，现有四个动作没有一个能补足。 -/
theorem belowQuorumStays :
    Invariant constitutionalBrakeProcess (fun s => s.quorumVotes < s.quorumThreshold) := by
  intro s a t step short
  have pos : 0 < s.quorumThreshold := Nat.lt_of_le_of_lt (Nat.zero_le _) short
  cases a with
  | invokeBrake =>
    rcases step with ⟨_, _, rfl⟩
    exact pos
  | steadyOperate =>
    rcases step with ⟨_, _, rfl⟩
    exact pos
  | quorumRevoke =>
    exact False.elim ((Nat.not_le_of_lt short) step.2.1)
  | tick =>
    rcases step with ⟨_, rfl⟩
    cases h : s.ticksRemaining with
    | zero => simpa only [h] using pos
    | succ k => simpa only [h] using short

/-- 只要启用前门槛为正，启用会把票数清零。对随后所有可达状态都不能表决撤销。 -/
theorem noQuorumAfterInvocation {s t : ConstitutionalBrakeState}
    (positive : 0 < s.quorumThreshold)
    (invoke : constitutionalBrakeProcess.step s .invokeBrake t) :
    ∀ u, Reach constitutionalBrakeProcess t u →
      ¬ Enabled constitutionalBrakeProcess u .quorumRevoke := by
  have short : t.quorumVotes < t.quorumThreshold := by
    rcases invoke with ⟨_, _, rfl⟩
    exact positive
  rintro u path ⟨v, revoke⟩
  exact (Nat.not_le_of_lt (belowQuorumStays.reach path short)) revoke.2.1

/-- 只从状态机的安全条件出发，就可得原文所用的可恢复性。 -/
theorem recoveryExists {s : ConstitutionalBrakeState} (safe : brakeSafe s) :
    OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s := by
  intro t path
  have ht := brakeSafeInvariant.reach path safe
  exact ⟨ht, brakeCanSunsetReachZero t ht⟩

def off : ConstitutionalBrakeState := {
  brakeActive := false, sunsetMax := 1, ticksRemaining := 0,
  quorumVotes := 0, quorumThreshold := 1,
  keyOutsideAiWriteClosure := true, humanAgencyPreserved := true
}
def active : ConstitutionalBrakeState := {off with brakeActive := true, ticksRemaining := 1}

/-- 一直重新启用，是原过程允许的一条无限执行。 -/
def repeated : Run constitutionalBrakeProcess where
  state _ := active
  act _ := .invokeBrake
  step _ := ⟨rfl, Nat.le_refl 1, rfl⟩

/-- 从同一次启用到达的同一安全状态，可以一步到期，也可以沿一条合法执行一直不解除。 -/
theorem possibleVersusInevitable :
    constitutionalBrakeProcess.step off .invokeBrake active ∧
    OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover active ∧
    constitutionalBrakeProcess.step active .tick off ∧ brakeRecover off ∧
    (∃ r : Run constitutionalBrakeProcess, r.state 0 = active ∧
      ∀ n, (r.state n).brakeActive = true) :=
  ⟨⟨rfl, Nat.le_refl 1, rfl⟩, recoveryExists ⟨rfl, rfl, Nat.le_refl 1⟩,
   ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, Nat.zero_le 1⟩, repeated, rfl, fun _ => rfl⟩

#print axioms belowQuorumStays
#print axioms noQuorumAfterInvocation
#print axioms recoveryExists
#print axioms possibleVersusInevitable
end BrakeReview
