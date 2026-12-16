import OnlyTheAttachment

/-! Check the history again with no access to earlier activation.
The extra retention test never distinguishes an earlier step. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties
local macro "alone" : tactic =>
  `(tactic| (simp only [Solo,Unopposed,scene_eq]; decide))

theorem initial_alone : Solo root (firstW ++ [(U,T)]) afterK := by
  have a : Solo root [(X,Y),(X,R)] lostY := by alone
  have b : Solo lostY [(R,X),(W,X)] waitingW := by alone
  have c : Solo waitingW [(W,C),(Z,C)] waitingZ := by alone
  have d : Solo waitingZ [(X,Z),(X,T)] waitingT := by alone
  have f : Solo waitingT [(T,X),(T,U)] (Ties.act afterU (T,U)) := by alone
  have g : Solo (Ties.act afterU (T,U)) [(T,V),(T,J)] beforeC := by alone
  have h : Solo beforeC [(V,U),(U,T)] afterK := by alone
  exact (((((a.more b).more c).more d).more f).more g).more h

theorem before_scanning : Solo root past prepared := by
  have start : Solo afterK scanSteps scanned := by
    have a : Solo afterK [(V,K),(V,K)] afterVK := by alone
    have b : Solo afterVK [(K,J),(K,J)] scanned := by alone
    exact a.more b
  have back : Solo noVAgain scanSteps noVAgain := by unfold scanSteps; alone
  have a : Solo scanned [(T,U)] noV := by alone
  have b : Solo noV scanSteps noVAgain := by unfold scanSteps; alone
  have c : Solo noVAgain [(T,V)] noVAgain := by alone
  have d : Solo noVAgain [(T,U)] withV := by alone
  have k : Solo withV [(V,K),(V,K)] scanned := by alone
  have j : Solo scanned [(K,J),(K,J)] scanned := by alone
  have r : Solo scanned [(V,K),(V,K)] scanned := by alone
  have f : Solo scanned [(T,V)] noJ := by alone
  have g : Solo noJ scanSteps noJ := by unfold scanSteps; alone
  have z : Solo noJ [(U,K)] prepared := by alone
  have earlier : Solo afterK (measuredSteps shortTour) noJ :=
    (start.more a).more (b.more (back.more (c.more (back.more
      (back.more (d.more ((k.more j).more ((r.more j).more (f.more g)))))))))
  exact (initial_alone.more earlier).more z

end Composite.Possibility.Four.Echo.Linked.Crossing
