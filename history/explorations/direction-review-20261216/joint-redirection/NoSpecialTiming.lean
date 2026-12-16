import RequestInContext
import FromTheSameFour

/-! The proposed response is on from the start. Its first possible use is after all four invitations have formed. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

namespace FromOneDeparture

open Repair

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem firstSilence : noneYet root past = true := by decide

private theorem join (s : Site) (l r : Script G) :
    noneYet s (l ++ r) = (noneYet s l && noneYet (sceneAfter s l) r) := by
  induction l generalizing s with
  | nil => simp [noneYet,sceneAfter]
  | cons f l ih =>
    simp only [List.cons_append,noneYet,sceneAfter,ih,Bool.and_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem beforeAnyRequest : noneYet root prelude = true := by
  have a : noneYet root (past ++ supplement) = true := by
    rw [join,firstSilence,from_sensing.2]
    decide
  have b : noneYet root incoming = true := by
    rw [incoming,join,a,actual_competition.2]
    decide
  have c : sceneAfter root incoming = twoOpen := by
    rw [incoming,after_append,actual_competition.2]
    exact two_replies.2.1
  have t : noneYet root previous = true := by
    rw [previous,join,b,c]
    decide
  rw [prelude,join,t,firstSeventyTwo.2]
  decide

theorem nobodyBefore (i : G) (u v : Script G) (e : Call G)
    (k : prelude = u ++ e :: v) :
    atEnd (sceneAfter root u) (Ties.act (sceneAfter root u) e) i = ∅ :=
  nobody (empty_links _) beforeAnyRequest i u v k

end FromOneDeparture

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
