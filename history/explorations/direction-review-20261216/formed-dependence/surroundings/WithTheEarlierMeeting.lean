import WhatWasStillOffered

/-! The first question and a complete response. Use the actual
address from the first withdrawal, use the surviving cut when
allowed to do so, then inspect the bit returned at that contact.
No global material predicate is tested by this policy. -/
namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval

theorem what_the_peer_reports :
    peerBit (change (net backL) extra) U ask = true ∧
    peerBit (change (net stillL) extra) U ask = false := by
  have x : Visible (asScene (net backL)) extra := by decide
  have y : Visible (asScene (net stillL)) extra := by decide
  have z : Made backL := to_the_question.1 ▸ losing_made.path _
  have t : Made stillL := to_the_question.2.1 ▸ losing_made.path _
  rw [z.same_change x,t.same_change y]
  exact ⟨by decide,by decide⟩

theorem preserve_A_and_T :
    twoActions backL extra ask = net (act backL extra) ∧
    twoActions stillL extra ask = net (act (act stillL extra) ask) ∧
    (A ∈ (twoActions backL extra ask).1 ∧ T ∈ (twoActions backL extra ask).1) ∧
    (A ∈ (twoActions stillL extra ask).1 ∧ T ∈ (twoActions stillL extra ask).1) := by
  have z : Made backL := to_the_question.1 ▸ losing_made.path _
  have t : Made stillL := to_the_question.2.1 ▸ losing_made.path _
  have q : child ask = T := by decide
  obtain ⟨_,_,_,x,y⟩ := the_earlier_offer
  have a := after_one_contact (g := extra) (f := ask) z
    (by rw [show extra.1 = X from rfl,x];exact mem_singleton_self _)
    (by decide) (by decide) (by decide) (by decide)
    (fun _ => by decide)
  have b := after_one_contact (g := extra) (f := ask) t
    (by rw [show extra.1 = X from rfl,y];exact mem_singleton_self _)
    (by decide) (by decide) (by decide) (by decide)
    (fun p => (show child ask ∉ (act stillL extra).here by decide) p |>.elim)
  dsimp only at a b
  rw [q,show extra.2 = U from rfl,what_the_peer_reports.1,if_pos rfl] at a
  rw [q,show extra.2 = U from rfl,what_the_peer_reports.2,if_neg Bool.false_ne_true] at b
  exact ⟨a.2.1,b.2.1,a.2.2,b.2.2⟩

def finalL := act backL extra
def finalT := act (act stillL extra) ask

theorem same_matter_again :
    finalL.here = finalT.here ∧ L ∈ finalL.here ∧ Q ∈ finalL.here ∧
    P ∈ finalL.here ∧ extra ∈ finalL.parents ∧ extra ∈ finalT.parents ∧
    attach ∈ finalL.parents ∧ attach ∉ finalT.parents ∧
    ask ∉ finalL.parents ∧ ask ∈ finalT.parents := by
  repeat' first | apply And.intro | decide

theorem different_again :
    enabled finalL.here P Q ∧ enabled finalT.here P Q ∧
    Visible (asScene (net finalL)) undoU ∧ ¬Visible (asScene (net finalT)) undoU ∧
    U ∉ (act finalL undoU).here ∧ U ∉ (act finalT undoU).here ∧
    U ∉ (change (net finalL) undoU).1 ∧ U ∈ (change (net finalT) undoU).1 := by
  repeat' first | apply And.intro | decide

end Composite.Ties.Return.Gap
