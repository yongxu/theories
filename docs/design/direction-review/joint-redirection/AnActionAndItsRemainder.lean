import TheSameSixSuccesses
import ActionOrOutcome
import ConcernTransfer

/-! Use the actual question as an intervention. Then resume precisely the rest of the original schedule. There is no new instruction between the intervention and its remaining effects. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Pending

def after (spent act : Bool) :=
  let t := now spent
  run (if act then finish t 2 (talk false (key 4)) else t) (remaining spent)

def met (spent act : Bool) := u ∈ after spent act

theorem used (spent : Bool) :
    (∃! x, active (now spent) (marks spent) x) ∧
    ∀ x, active (now spent) (marks spent) x →
      x = key 4 ∧ path (now spent) 2 (talk false x) = [(x,u),(b,g)] ∧
      endsAt (now spent) (now spent) (insert u (now spent)) 2 (talk false x) := by
  refine ⟨chosen (readyHere spent),fun x yes => ?_⟩
  have eq := actualName (readyHere spent) yes
  subst x
  have action := receives (readyHere spent).1 false
  refine ⟨rfl,?_,action.2.2⟩
  rw [action.2.1,if_neg (show goal false ∉ now spent from (stillMissing spent).1)]
  rfl

theorem sameCut (j : Bool) : now j = Concern.Pending.now := by
  cases j
  · rfl
  exact identical.1

theorem inTheSameTrial (spent act : Bool) :
    after spent act = Concern.Pending.outcome (spent,act) := by
  cases spent <;>
    simp only [after,sameCut,Concern.Pending.outcome,order.2.2.1,order.2.2.2.1,
      run,Bool.false_eq_true,if_false,if_true]

theorem exactEnd (spent act : Bool) :
    after spent act = if act = spent then insert u (now spent) else now spent := by
  rw [inTheSameTrial,Concern.Pending.material,sameCut]
  rfl

theorem mustAct (spent act : Bool) : met spent act ↔ act = spent := by
  unfold met
  rw [exactEnd]
  split
  · exact iff_of_true (mem_insert_self ..) (by assumption)
  exact iff_of_false (stillMissing spent).1 (by assumption)

/-- The opportunity is computed from both alternatives. The word
'spent' is not an input to the action rule. -/
def needed (spent : Bool) := ¬met spent false

theorem needIff (spent : Bool) : needed spent ↔ spent = true := by
  rw [needed,mustAct];cases spent <;> simp

end Pending

end JointDecision.Attempts.Futures.Handoff.Shared
