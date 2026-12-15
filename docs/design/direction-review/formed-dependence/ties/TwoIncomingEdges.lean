import TwoOrders
import ActOnTheReport

/-! Two alternative losses after the same history each send one
message to M. They arrive in the same role through different links. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties

def B : G := T*W
def A : G := U*B
def P : G := K*A

def bornA (u : Bool) : Call G := if u then (U,B) else (K,W)
def bornP (b : Bool) : Call G := if b then (W,B) else (K,A)

def common : Script G := [(X,V),(X,K),(K,U),(T,W)]
def rest : Script G :=
  [(V,P),(V,P),(V,A),(V,A),(X,M),(U,K),(U,A),(U,A),(B,P),(B,P),(U,K)]
def alternative (u b : Bool) := common ++ [bornA u,bornP b] ++ rest
def additions := alternative true false

def smallB : Site := ⟨{U,X,B,K,W,J,T,V,M},
  {(T,W),(K,U),(X,K),(X,V),(V,K),(U,K)},{(T,V)},∅,∅⟩
def wider (u b : Bool) : Site := ⟨{U,X,B,P,K,W,J,T,A,V,M},
  {bornP b,bornA u,(T,W),(K,U),(X,K),(X,V),(V,K),(U,K)},{(T,V)},∅,∅⟩
def paidP (u b : Bool) : Site := {(wider u b) with cuts := {(V,P),(T,V)}}
def paidA (u b : Bool) : Site := {(wider u b) with cuts := {(V,A),(V,P),(T,V)}}
def three (u b : Bool) : Site := ⟨{U,X,B,P,K,W,J,T,A,M},
  {bornP b,bornA u,(T,W),(K,U),(X,K),(U,K)},{(X,M)},∅,
  {(M,true,P),(M,true,A),(M,false,T)}⟩
def four (u b : Bool) : Site := ⟨{U,B,P,K,W,J,T,A,M},
  {bornP b,bornA u,(T,W),(K,U)},{(U,K)},{(J,M)},insert (J,true,K) (three u b).later⟩
def withA (u b : Bool) : Site := {(four u b) with cuts := {(U,A),(U,K)}}
def withB (u b : Bool) : Site := {(four u b) with cuts := {(B,P),(U,A),(U,K)}}
def variant (u b : Bool) : Site := ⟨{U,X,B,P,K,W,J,T,A,M},
  insert (U,K) (four u b).parents,{(B,P),(U,A)},(four u b).calls,(four u b).later⟩

def shared := variant true false

local macro "shortStep" : tactic =>
  `(tactic| (simp only [Ties.Follows,VisiblePath,Cold,scene_eq]; decide))

theorem grow : Ties.Follows prepared common smallB := by
  have a : Ties.Follows (formed true) [(X,K)] (both true) := by shortStep
  have b : Ties.Follows (both true) [(K,U),(T,W)] smallB := by shortStep
  exact ((formation true).more a).more b

theorem chosen (u b : Bool) :
    Ties.Follows smallB [bornA u,bornP b] (wider u b) := by
  cases u <;> cases b <;> shortStep

theorem throughV (u i : Bool) :
    Ties.Follows (wider u i) [(V,P),(V,P),(V,A),(V,A),(X,M),(U,K)] (four u i) := by
  have a : Ties.Follows (wider u i) [(V,P),(V,P)] (paidP u i) := by
    cases u <;> cases i <;> shortStep
  have b : Ties.Follows (paidP u i) [(V,A),(V,A)] (paidA u i) := by
    cases u <;> cases i <;> shortStep
  have c : Ties.Follows (paidA u i) [(X,M)] (three u i) := by
    cases u <;> cases i <;> shortStep
  have f : Ties.Follows (three u i) [(U,K)] (four u i) := by
    cases u <;> cases i <;> shortStep
  exact ((a.more b).more c).more f

theorem two_ports (u i : Bool) :
    Ties.Follows (four u i) [(U,A),(U,A),(B,P),(B,P),(U,K)] (variant u i) := by
  have a : Ties.Follows (four u i) [(U,A),(U,A)] (withA u i) := by
    cases u <;> cases i <;> shortStep
  have b : Ties.Follows (withA u i) [(B,P),(B,P)] (withB u i) := by
    cases u <;> cases i <;> shortStep
  have c : Ties.Follows (withB u i) [(U,K)] (variant u i) := by
    cases u <;> cases i <;> shortStep
  exact (a.more b).more c

theorem all_four (u b : Bool) : Ties.Follows root (past ++ alternative u b) (variant u b) :=
  from_sensing.more ((grow.more (chosen u b)).more ((throughV u b).more (two_ports u b)))

theorem before_loss : Ties.Follows root (past ++ additions) shared := all_four true false

theorem at_rest :
    throughLinks root (past ++ additions) = shared ∧
    marksAfter root ∅ (past ++ additions) = ∅ ∧
    options shared = {(J,M)} ∧ U ∈ shared.here ∧ B ∈ shared.here ∧ U ≠ B :=
  ⟨before_loss.implemented (empty_links _),dormant before_loss.1.2,by decide⟩

end Composite.Possibility.Four.Echo.Linked.Crossing
