import AtEveryAttempt
import TheThirdWay

/-! Read what is available along the supplied history. No pair or outcome is singled out by the update rule. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def oldNotes : Notes G := {(K,J),(K,L)}
def bothNotes : Notes G := {(K,X),(K,W)}
def onHand : Notes G := oldNotes ∪ bothNotes

theorem lastBreak :
    breakAt K U (Ties.view expanded {K}) (Ties.view twoOpen {K}) ∧
    X ∉ Ties.near twoOpen {K} ∧ W ∉ Ties.near twoOpen {K} ∧
    learn K expanded twoOpen = {X,W} ∧
    revise oldNotes expanded (T,X) twoOpen = onHand := by decide

theorem whyBelieveThem :
    U ∉ twoOpen.here ∧ X ∈ twoOpen.here ∧ W ∈ twoOpen.here := by
  have sound : Sound expanded := by
    rw [← actual_competition.2]
    exact live_path (empty_links _) _
  have seen := lastBreak.1
  rw [← two_replies.2.1] at seen
  obtain ⟨_,_,lost,left,right⟩ := onlyOneLoss sound seen
  rw [two_replies.2.1] at lost left right
  rw [show U*K = X by decide] at left
  rw [show K*U = W by decide] at right
  exact ⟨lost,left,right⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 850000 in
theorem beforePreparation : traceNotes ∅ root past = ∅ := by decide

set_option maxRecDepth 8500 in
set_option maxHeartbeats 850000 in
theorem beforeLoss : traceNotes ∅ prepared supplement = oldNotes := by decide

theorem earlierNotices :
    traceNotes ∅ root (past ++ supplement ++ [(T,X)]) = onHand := by
  rw [notesAppend,notesAppend,beforePreparation,from_sensing.2,beforeLoss,
    actual_competition.2,traceNotes,traceNotes,two_replies.2.1]
  exact lastBreak.2.2.2.2

theorem stillHere (u : Bool) :
    revise onHand twoOpen (firstAction u) (leftAfter u) = onHand ∧
    revise onHand twoOpen (firstAction u) (retained u) = onHand ∧
    revise onHand twoOpen (firstAction u) (selectiveAt u) = onHand ∧
    ¬readPair onHand (firstAction u) ∧ child (firstAction u) ∉ twoOpen.here := by
  cases u <;> decide

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
