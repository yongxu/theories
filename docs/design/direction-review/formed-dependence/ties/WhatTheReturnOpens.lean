import DifferentParents
import WhoStillKnows

/-! What happens to others as a consequence of U's return? Also
compare two mechanisms that agree on the initial experiment but
disagree on a change to the origins of the other participants. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

/-- An intervention distinguishing port arithmetic from a structural
response. Before changing the parents, the actions agree on both
inputs. After changing them the two choices are reversed. -/
theorem how_to_tell (u b : Bool) :
    forward (variant u b) ∅ (T,X) = {(J,M)} ∧
    forward (variant u b) ∅ (T,W) = ∅ ∧
    ((forward (variant u b) ∅ (T,X) = respond (variant u b) ∅ (T,X) ∧
      forward (variant u b) ∅ (T,W) = respond (variant u b) ∅ (T,W)) ↔
      u = true ∧ b = false) := by
  have p : forward (variant u b) ∅ (T,X) = {(J,M)} := by
    rw [(at_withdrawal (show Withdrawal (variant u b) (T,X) by
      cases u <;> cases b <;> decide)).2.1,show child (T,X) = U by decide]
    have h : selective (variant u b) U = selective shared U := rfl
    exact h.trans preserved.1
  have q : forward (variant u b) ∅ (T,W) = ∅ := by
    rw [(at_withdrawal (show Withdrawal (variant u b) (T,W) by
      cases u <;> cases b <;> decide)).2.1,show child (T,W) = B by decide]
    have h : selective (variant u b) B = selective shared B := rfl
    exact h.trans preserved.2.1
  refine ⟨p,q,?_⟩
  rw [p,q,(opening u b).1,(opening u b).2]
  cases u <;> cases b <;> decide

def nextFour : Marks G := {(T,U),(U,P),(U,A),(U,K)}
def backHere : Site := ⟨shared.here,{(J,M),(K,A),(T,W)},{(B,P),(T,X)},nextFour,∅⟩

theorem back_again :
    Ties.act afterLoss (J,M) = backHere ∧
    responded true false (T,X) = backHere ∧
    respond afterLoss pulse (J,M) = nextFour ∧
    forward afterLoss pulse (J,M) = nextFour ∧
    options backHere = nextFour := by
  have a : Ties.act afterLoss (J,M) = backHere := by rw [scene_eq]; decide
  refine ⟨a,?_,by decide⟩
  rw [responded,(only_one true false).1,if_pos (rfl : true = true),if_pos (mem_singleton_self _)]
  change Ties.act (struck (T,X)) (J,M) = _
  rw [after_loss.1,a]

/-- Reconstructing the complete inventory did not recreate A's
original birth or its ability to notify on another loss of U. -/
theorem no_return_of_the_route :
    U ∈ backHere.here ∧ backHere.here = shared.here ∧
    (U,A) ∈ parentChild shared ∧ (U,A) ∉ parentChild backHere ∧
    kinPorts shared U = {(M,true,A)} ∧ kinPorts backHere U = ∅ ∧
    selective shared U = {(J,M)} ∧ selective backHere U = ∅ ∧
    options shared ∩ options backHere = ∅ := by
  refine ⟨by decide,rfl,by decide,by decide,(support true false).2.2.1,by decide,
    preserved.1,?_,by decide⟩
  simp [selective,listen,routes,backHere]

theorem opportunities :
    V ∉ backHere.here ∧ C ∉ backHere.here ∧ U*A ∉ backHere.here ∧ X ∈ backHere.here ∧
    V ∈ (Ties.act backHere (T,U)).here ∧ C ∈ (Ties.act backHere (U,P)).here ∧
    U*A ∈ (Ties.act backHere (U,A)).here ∧ X ∉ (Ties.act backHere (U,K)).here ∧
    ¬ Visible backHere (U,K) ∧ X ∈ two backHere (U,K) := by
  decide

/-- The destructive consequence in the structural comparison also
uses the global product-membership rule. One more layer could see
U in each of these cases. -/
theorem before_the_mistake (u b : Bool) :
    let s := Ties.act (variant u b) (T,W)
    U ∉ one s (J,M) ∧ U ∈ two s (J,M) ∧ ¬Visible s (J,M) := by
  cases u <;> cases b <;> decide

end Composite.Possibility.Four.Echo.Linked.Crossing
