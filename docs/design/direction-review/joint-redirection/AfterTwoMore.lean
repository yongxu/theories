import InOneTick

/-! A prefix can satisfy every local test so far and also remove the last short path to a required withdrawal. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def cutBack : Script G := [(T,U),(D,P)]
def missingLink : Site := sceneAfter together cutBack

theorem madeAndLost :
    Returns.checked together 2 cutBack = true ∧ (T,U) ∈ together.calls ∧
    (T,U) ∈ (afterOne true).parents ∧ V ∈ (afterOne true).here ∧
    V ∉ missingLink.here ∧ (T,U) ∉ missingLink.parents ∧ (T,U) ∉ missingLink.calls ∧
    X ∈ two together (U,K) ∧ blocked missingLink 2 X := by decide

theorem beyondRecovery :
    usesAt together 2 cutBack ∧
    (∃ l, Complete together (cutBack ++ l)) ∧ ¬ canFinish missingLink 2 := by
  obtain ⟨h,u⟩ := checkedIff.mp madeAndLost.1
  obtain ⟨_,l,v,_⟩ := joint_outcome.2.2 _ h
  refine ⟨u,⟨l,v⟩,?_⟩
  rintro ⟨k,c,r⟩
  exact cannotFinish (beyond_both.1.along h).1
    (live_path (soundHere true).2.1 _) madeAndLost.2.2.2.2.2.2.2.2 c r


def otherWay : Script G := [(D,P),(T,U)]
def stillClose : Site := sceneAfter together otherWay

theorem sameLoss :
    Returns.checked together 2 otherWay = true ∧ stillClose.here = missingLink.here ∧
    stillClose.parents = missingLink.parents ∧ stillClose.later = missingLink.later ∧
    (T,U) ∈ stillClose.calls ∧ X ∈ two stillClose (U,K) ∧
    V ∉ stillClose.here := by decide

set_option maxHeartbeats 1600000 in
theorem afterAnotherOrder :
    usesAt together 2 otherWay ∧ canFinish stillClose 2 ∧
    harvest stillClose = harvest missingLink ∧
    untilLast stillClose = untilLast missingLink := by
  obtain ⟨h,u⟩ := checkedIff.mp sameLoss.1
  have b := beyond_both.1.along h
  have c := beyond_both.1.along (checkedIff.mp madeAndLost.1).1
  have eq : harvest stillClose = harvest missingLink := b.2.1.trans c.2.1.symm
  refine ⟨u,exhibits (restoreBoth ++ [(T,U),(U,P),(T,D),(U,A)]) (by decide),eq,?_⟩
  rw [untilLast,untilLast,eq]
  have z := b.2.2.trans c.2.2.symm
  change weight stillClose + 2 = weight missingLink + 2 at z
  rw [Nat.add_right_cancel z]


theorem viaT :
    T ∈ one together (U,K) ∧ X ∈ Ties.near together {T} ∧
    T ∉ one missingLink (U,K) ∧ T ∈ one stillClose (U,K) ∧
    X ∈ Ties.near stillClose {T} ∧ (T,U) ∉ (afterOne true).calls := by decide

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
