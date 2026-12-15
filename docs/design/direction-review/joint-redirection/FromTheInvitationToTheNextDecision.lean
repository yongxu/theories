import WaitingThroughTheRest
import ChangingWhileStillOwed
import ResponseConditions

/-! Allow one more attempt from the outset. Its success is only assumed on the branch where the earlier invitation has not yet been redeemed. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Standing

open Pending

open AfterChoice

def extra (i j : M) := firstPlace (Pending.before true ++ [(i,j)])
def early (i j : M) := firstInvite (now true) (marks true) b g i j
def late (i j : M) := firstAgenda (now true) (marks true) b g i j

variable {i j : M}

theorem trailing (ready : enabled (now true) i j) (P : Place M → Prop) :
    ensures (extra i j) P ↔ P (early i j) ∧ P (late i j) := by
  obtain ⟨pre,y,no,eq,on,act,dis,valid⟩ := opportunity
  have prep : Pending.before true =
      firstCalls ++ ((b,g)::(f,key 4)::leftover) := by decide
  refine Iff.trans ?_ (bothOrders (μ := marks true) stillAvailable ready P)
  rw [extra,firstPlace,prep,List.append_assoc,scheduled (ofLive pre),now,marks,bare,prep,
      Composite.append,sequence]
  rw [now,prep,Composite.append,run,show step (run source firstCalls) b g =
    run source firstCalls from if_neg fun t => no t.1,run] at ready
  exact untilTheLast y no eq on act dis valid ready P

theorem atBothEnds (ready : enabled (now true) i j) {A : Type*} (read : Place M → A) :
    finalAt (process (extra i j)) read (extra i j) ↔ read (early i j) = read (late i j) :=
  pairOfEnds (trailing ready) read

theorem forTheStock (ready : enabled (now true) i j) :
    finalAt (process (extra i j)) Place.stock (extra i j) ↔ coexist b g i j :=
  (atBothEnds ready Place.stock).trans (sameMaterial stillAvailable ready _)

theorem bothHappen (ready : enabled (now true) i j) :
    finishes (extra i j) (early i j) ∧ finishes (extra i j) (late i j) :=
  (trailing ready _).mp fun _ h => h

end Standing

end JointDecision.Attempts.Futures.Handoff.Shared
