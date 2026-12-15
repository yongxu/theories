import FormationAtTheFork

/-! One shared beginning, one transposition. All three contacts occur, leaving exactly one different invitation. The more restrictive signal process cannot initiate any of the four. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

namespace FromOneDeparture

private theorem follow (s : Site) (b : Marks G) (l r : Script G) :
    kinAfter s b (l ++ r) = kinAfter (sceneAfter s l) (kinAfter s b l) r := by
  induction l generalizing s b with
  | nil => rfl
  | cons f l ih => exact ih _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem noFreshMarks :
    kinAfter root ∅ prelude = leftOver ∧
    ∀ f ∈ four, ¬Lit arrived (kinAfter root ∅ prelude) f := by
  have a : kinAfter root ∅ previous = (afterTwo false).calls := by
    rw [previous,follow root ∅ incoming (replies false),incoming,
      follow root ∅ (past ++ supplement) [(T,X)],after_append root (past ++ supplement) [(T,X)],
      actual_competition.2,both_offers.2.2.1]
    simp only [sceneAfter,kinAfter,two_replies.2.1]
    exact (reached false).2
  have b : kinAfter (afterTwo false) (afterTwo false).calls opening = leftOver := by decide
  rw [prelude,follow root ∅ previous supply,a,firstSeventyTwo.2,supply,
    follow (afterTwo false) _ opening [leave],toTheEdge.2.2,b]
  have v : kinAfter before leftOver [leave] = leftOver := howTheyForm.2.2.2.2.2.2.2.2
  rw [v]
  exact ⟨rfl,fun f p z => Finset.disjoint_left.mp howTheyForm.2.2.2.2.2.1 z.2 p⟩

def cross := Ties.act arrived (T,J)
def sequenceOf (cFirst : Bool) : Script G :=
  if cFirst then [(T,L),(L,T)] else [(L,T),(T,L)]
def orderOf (cFirst : Bool) := (T,J) :: sequenceOf cFirst
def link (cFirst : Bool) := if cFirst then C else X
def sameOffers : Finset (Call G) := leftOver ∪ {(T,J),(B,T)}
def nowHere (cFirst : Bool) : Site :=
  ⟨insert C actors,insert (T,L) relations,{(T,J),leave,(B,P)},
    insert (D,link cFirst) sameOffers,∅⟩

theorem offeredTogether :
    Withdrawal arrived (T,J) ∧ X ∉ cross.here ∧ C ∉ cross.here ∧
    Ready cross (T,L) ∧ Ready cross (L,T) ∧ cross.later = {(T,false,D)} ∧
    child (T,L) = C ∧ child (L,T) = X ∧ C ≠ X := by decide

theorem firstBirth (c : Bool) :
    let f := if c then (T,L) else (L,T)
    let t := Ties.act cross f
    child f = link c ∧ t.later = ∅ ∧
    t.calls = insert (D,link c) (cross.calls.erase f) ∧
    (D,link c) ∉ cross.calls := by cases c <;> decide

theorem eitherWay (c : Bool) :
    Ties.Local arrived (orderOf c) ∧ VisiblePath arrived (orderOf c) ∧
    sceneAfter arrived (orderOf c) = nowHere c := by
  cases c <;> simp only [orderOf,sequenceOf,if_true,Bool.false_eq_true,if_false,
    Ties.Local,VisiblePath,scene_eq] <;> decide

theorem oneDifference :
    (nowHere true).here = (nowHere false).here ∧
    (nowHere true).parents = (nowHere false).parents ∧
    (nowHere true).cuts = (nowHere false).cuts ∧
    (nowHere true).later = (nowHere false).later ∧
    (nowHere true).calls \ (nowHere false).calls = {(D,C)} ∧
    (nowHere false).calls \ (nowHere true).calls = {(D,X)} := by decide

end FromOneDeparture

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
