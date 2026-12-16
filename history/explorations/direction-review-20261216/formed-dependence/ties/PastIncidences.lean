import AnEarlyOpening

/-! Restore all of the previous sensing pulses, including misses.
Calls may be available, but no mark can yet be issued. -/
namespace Composite.Possibility.Four.Echo.Linked
open Composite.Ties

def beforeX : Site := ⟨{U,X,T,C,V,J},{(T,U),(T,X),(T,V)},{(X,T)},{(U,C)},∅⟩
def beforeC : Site := ⟨{U,T,C,V,J},{(T,U),(T,V)},{(T,J)},{(U,T),(U,C)},{(U,false,T)}⟩
def beforeK : Site := ⟨{U,T,V,J},{(T,U),(T,V)},{(T,J),(V,U)},{(U,T)},{(U,false,T)}⟩
def afterK : Site := ⟨{U,T,V,K,J},{(U,T),(T,U),(T,V)},{(T,J),(V,U)},{(T,K)},∅⟩
def afterVK : Site := ⟨{U,T,V,K,J},{(T,V),(V,K)},{(T,J)},{(T,K)},∅⟩
def scanned : Site := ⟨{U,T,V,K,J},{(K,J),(V,K)},∅,∅,∅⟩
def noV : Site := ⟨{U,T,K,J},{(K,J)},{(T,U)},∅,∅⟩
def noVAgain : Site := ⟨{U,T,K,J},{(K,J)},∅,∅,∅⟩
def withV : Site := ⟨{U,T,K,J,V},{(K,J),(T,U)},∅,∅,∅⟩
def noJ : Site := ⟨{U,T,K,V},{(V,K)},{(T,V)},∅,∅⟩
def prepared : Site := ⟨{U,X,K,T,V},{(V,K),(U,K)},{(T,V)},∅,∅⟩

local macro "small" : tactic => `(tactic| (simp only [Ties.Follows,VisiblePath,Cold,scene_eq]; decide))

theorem from_three : Ties.Follows root (firstW ++ [(U,T)]) afterK := by
  have a : Ties.Follows afterU [(T,U),(T,V)] beforeX := by small
  have b : Ties.Follows beforeX [(T,J)] beforeC := by small
  have c : Ties.Follows beforeC [(V,U)] beforeK := by small
  have d : Ties.Follows beforeK [(U,T)] afterK := by small
  exact ((((((((first_four.more fifth).more sixth).more seventh).more eighth).more ninth).more a
    ).more b).more c).more d

theorem prior_offers : options beforeK = {(U,T)} ∧ options afterK = {(T,K)} := by decide

theorem first_scan : Ties.Follows afterK scanSteps scanned := by
  have a : Ties.Follows afterK [(V,K),(V,K)] afterVK := by small
  have b : Ties.Follows afterVK [(K,J),(K,J)] scanned := by small
  exact a.more b

theorem scan_lost : Ties.Follows noVAgain scanSteps noVAgain := by
  unfold scanSteps
  small

theorem scan_present : Ties.Follows scanned scanSteps scanned := by
  have a : Ties.Follows scanned [(V,K),(V,K)] scanned := by small
  have b : Ties.Follows scanned [(K,J),(K,J)] scanned := by small
  exact a.more b

theorem earlier : Ties.Follows afterK (measuredSteps shortTour) noJ := by
  have a : Ties.Follows scanned [(T,U)] noV := by small
  have b : Ties.Follows noV scanSteps noVAgain := by unfold scanSteps; small
  have c : Ties.Follows noVAgain [(T,V)] noVAgain := by small
  have d : Ties.Follows noVAgain [(T,U)] withV := by small
  have k : Ties.Follows withV [(V,K),(V,K)] scanned := by small
  have j : Ties.Follows scanned [(K,J),(K,J)] scanned := by small
  have f : Ties.Follows scanned [(T,V)] noJ := by small
  have g : Ties.Follows noJ scanSteps noJ := by unfold scanSteps; small
  exact (first_scan.more a).more (b.more (scan_lost.more (c.more (scan_lost.more
    (scan_lost.more (d.more ((k.more j).more (scan_present.more (f.more g)))))))))

theorem from_sensing : Ties.Follows root past prepared := by
  have a : Ties.Follows noJ [(U,K)] prepared := by small
  exact (from_three.more earlier).more a

theorem previous : throughLinks root past = prepared ∧ Quiet prepared :=
  ⟨from_sensing.implemented (empty_links _),rfl⟩

end Composite.Possibility.Four.Echo.Linked
