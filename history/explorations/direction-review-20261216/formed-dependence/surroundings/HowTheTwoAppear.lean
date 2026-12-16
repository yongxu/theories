import WhatEachBirthOffers
import WithTheEarlierMeeting

/-! Start the same rule for both parties as soon as U and L make T.
All options before either P or Q appears and after the first one.
The cut records are not inputs to the rule. -/
namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval Generative

def withP := bare (insert P met.here) {attach,other}
def viaP : Call G := (P,T)
def viaU : Call G := (U,P)
def viaQ : Call G := (Q,T)

theorem three_products :
    child attach = P ∧ child makeQ = Q ∧ child viaP = Q ∧ child viaU = Q ∧
    child viaQ = P ∧ child undoU = U := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem starts_at_T (i : Bool) : proposals i (net met) = {attach,makeQ} := by
  cases i <;> decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem after_P :
    proposals false (net withP) = {makeQ,viaP,viaU} ∧
    proposals true (net withP) = {makeQ} := by
  exact ⟨by decide,by decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem after_Q :
    proposals false (net middle) = {attach,viaQ} ∧
    proposals true (net middle) = {attach} := by
  exact ⟨by decide,by decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem with_both :
    proposals true (net watching) = ∅ ∧ proposals false (net watching) = {viaU} := by
  exact ⟨by decide,by decide⟩

theorem making_both :
    change (net met) attach = net withP ∧ change (net withP) makeQ = net watching ∧
    change (net met) makeQ = net middle ∧ change (net middle) attach = net watching := by
  repeat' first | apply And.intro | decide

theorem material_path :
    Planted met [attach,makeQ] watching ∧ Planted met [makeQ,attach] watching := by
  have d : record met attach (born met attach) := by
    rw [record,act,if_pos (show enabled met.here attach.1 attach.2 by decide),
      if_neg (show child attach ∉ met.here by decide)]
    exact ⟨by decide,by decide,rfl⟩
  have k : act (born met attach) makeQ = watching := by
    rw [scene_eq]; repeat' first | apply And.intro | decide
  refine ⟨⟨⟨d.1,by decide,?_⟩,?_⟩,⟨⟨unfolded.1.1,by decide,?_⟩,?_⟩⟩
  · rw [d.2.2]; exact ⟨by decide,by decide,trivial⟩
  · rw [sceneAfter,sceneAfter,sceneAfter,d.2.2,k]
  · rw [unfolded.1.2.2];exact ⟨came_from_inside.2.2.2.2.1,by decide,trivial⟩
  · rw [sceneAfter,sceneAfter,sceneAfter,unfolded.1.2.2,came_from_inside.2.2.2.2.2.2]

end Composite.Ties.Return.Gap
