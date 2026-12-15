import WhoCouldSee
import VisibleReplay

/-! Four continuing invitations arise at one loss. Every step from the original three names uses the same contact law. The fifteen extra encounters leading to that loss are explicitly supplied. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

namespace FromOneDeparture

def h := W*D
def q := P*A
def leave : Call G := (D,q)
def previous := incoming ++ replies false
def opening : Script G := [(W,D),(P,A),(T,J),(h,L),(h,L),(L,h),(h,J),(h,J),
  (B,h),(B,h),(D,h),(D,h),(L,T),(B,T)]
def supply := opening ++ [leave]
def prelude := previous ++ supply

def leftOver : Finset (Call G) := {(D,A),(D,P),(U,K),(D,K)}
def four : Finset (Call G) := {(T,J),(L,T),(T,L),(B,T)}
def partners : Finset (Call G) := {(h,J),(L,h),(h,L),(B,h)}
def relations : Finset (Call G) := {(K,A),(P,A),(J,M),(L,M),(L,T),(B,T)}
def actors := insert q (afterTwo false).here

def before : Site := ⟨insert h actors,insert (D,h) relations,insert (B,P) partners,leftOver,∅⟩
def arrived : Site := ⟨actors,relations,{leave,(B,P)},leftOver ∪ four,{(T,false,D)}⟩

theorem firstSeventyTwo :
    VisiblePath root previous ∧ sceneAfter root previous = afterTwo false := by
  have a : sceneAfter root incoming = twoOpen := by
    rw [incoming,after_append,actual_competition.2]
    exact two_replies.2.1
  rw [previous,visible_append,a,after_append root incoming (replies false),a]
  refine ⟨⟨?_,(order false).2.1⟩,(order false).2.2.1⟩
  rw [incoming,visible_append,actual_competition.2]
  exact ⟨actual_competition.1.1,two_replies.1.2.2,trivial⟩

/-- All these extra steps are outside the local menu. -/
def supplied (s : Site) : Script G → Bool
  | [] => true
  | f::l => decide (enabled s.here f.1 f.2 ∧ f ∉ s.calls) && supplied (Ties.act s f) l

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
theorem toTheEdge :
    supplied (afterTwo false) supply = true ∧
    VisiblePath (afterTwo false) opening ∧
    sceneAfter (afterTwo false) opening = before := by
  simp only [opening,VisiblePath,scene_eq]
  exact ⟨by decide,by decide,by decide⟩

theorem howTheyForm :
    Withdrawal before leave ∧ child leave = h ∧
    joins before leave = {(D,h)} ×ˢ partners ∧
    (joins before leave).image (now h) = four ∧
    (joins before leave).image (next leave) = {(T,false,D)} ∧
    Disjoint before.calls four ∧ Ties.act before leave = arrived ∧
    (∀ f ∈ four, Ready arrived f) ∧
    respond before leftOver leave = leftOver := by
  simp only [scene_eq,Finset.disjoint_left]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (∀ f ∈ before.calls, f ∉ four) ∧ _
  decide

theorem reach :
    VisiblePath root prelude ∧ sceneAfter root prelude = arrived ∧
    throughLinks root prelude = arrived := by
  have w : VisiblePath root prelude := by
    rw [prelude,visible_append,firstSeventyTwo.2,supply,visible_append,toTheEdge.2.2]
    exact ⟨firstSeventyTwo.1,toTheEdge.2.1,howTheyForm.1.2.2,trivial⟩
  have b : sceneAfter root prelude = arrived := by
    rw [prelude,after_append,firstSeventyTwo.2,supply,after_append,toTheEdge.2.2]
    exact howTheyForm.2.2.2.2.2.2.1
  exact ⟨w,b,(same_path (empty_links _) w).trans b⟩

end FromOneDeparture

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
