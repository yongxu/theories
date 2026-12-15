import WhatTheReturnOpens
import AllRemainingOrders

/-! Add a single actual contact K,X while X is still present. Do
not add a call to the state by hand. At the later withdrawal of X,
two distinct products can now use X's old position with M. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

def L : G := K*X
def more (s : Site) : Site :=
  {s with
    here := insert L s.here
    calls := insert (L,M) s.calls
    later := insert (L,true,K) s.later}

def expanded : Site := more shared
def supplement : Script G :=
  common ++ [(U,B),(K,A)] ++ [(V,P),(V,P),(V,A),(V,A),(X,M)] ++
    [(K,X),(U,K)] ++ [(U,A),(U,A),(B,P),(B,P),(U,K)]

def extraBirth : Site :=
  let q := three true false
  {q with here := insert L q.here, parents := insert (K,X) q.parents}

local macro "checkScene" : tactic =>
  `(tactic| (simp only [Ties.Follows,VisiblePath,Cold,scene_eq]; decide))

theorem actual_competition : Ties.Follows root (past ++ supplement) expanded := by
  have a : Ties.Follows (wider true false) [(V,P),(V,P)] (paidP true false) := by checkScene
  have b : Ties.Follows (paidP true false) [(V,A),(V,A)] (paidA true false) := by checkScene
  have c : Ties.Follows (paidA true false) [(X,M)] (three true false) := by checkScene
  have d : Ties.Follows (three true false) [(K,X)] extraBirth := by checkScene
  have k : Ties.Follows extraBirth [(U,K)] (more (four true false)) := by checkScene
  have r : Ties.Follows (more (four true false)) [(U,A),(U,A)] (more (withA true false)) := by
    checkScene
  have t : Ties.Follows (more (withA true false)) [(B,P),(B,P)] (more (withB true false)) := by
    checkScene
  have u : Ties.Follows (more (withB true false)) [(U,K)] expanded := by checkScene
  exact from_sensing.more ((((grow.more (chosen true false)).more ((a.more b).more c)).more
    (d.more k)).more ((r.more t).more u))

theorem both_offers :
    joins extraBirth (U,K) = {((X,K),(X,M)),((K,X),(X,M))} ∧
    throughLinks root (past ++ supplement) = expanded ∧
    kinAfter root ∅ (past ++ supplement) = ∅ ∧ marksAfter root ∅ (past ++ supplement) = ∅ :=
  ⟨by decide,actual_competition.implemented (empty_links _),no_earlier actual_competition.1.2,
    dormant actual_competition.1.2⟩

def twoOpen := more afterLoss
def chooseU : Call G := (J,M)
def chooseD : Call G := (L,M)

set_option maxRecDepth 2000 in
theorem two_replies :
    Withdrawal expanded (T,X) ∧ Ties.act expanded (T,X) = twoOpen ∧
    kinPorts expanded U = {(M,true,A)} ∧ routes expanded U = {(M,true,A)} ∧
    options twoOpen = {chooseU,chooseD} ∧ twoOpen.calls = {chooseU,chooseD} ∧
    respond expanded ∅ (T,X) = twoOpen.calls ∧
    forward expanded ∅ (T,X) = {chooseU} ∧
    child chooseU = U ∧ child chooseD = D ∧ D ≠ U := by
  simp only [scene_eq]; decide

def spent (w x : G) : Site :=
  ⟨insert w twoOpen.here,insert (x,M) twoOpen.parents,twoOpen.cuts,
    {(if x = J then L else J,M),(w,A),(w,P),(T,w),(w,K)},
    {(if x = J then L else J,true,K)}⟩

theorem different_first :
    Ties.act twoOpen chooseU = spent U J ∧ Ties.act twoOpen chooseD = spent D L ∧
    U ∈ (spent U J).here ∧ U ∉ (spent D L).here ∧
    Visible twoOpen chooseU ∧ Visible twoOpen chooseD ∧
    Visible (spent U J) chooseD ∧ Visible (spent D L) chooseU := by
  simp only [scene_eq]; decide

def replies (u : Bool) := if u then [chooseU,chooseD] else [chooseD,chooseU]
def afterTwo (u : Bool) : Site :=
  let w := if u then U else D
  ⟨insert U (insert D twoOpen.here),insert chooseD (insert chooseU twoOpen.parents),
    twoOpen.cuts,{(w,A),(w,P),(T,w),(U,K),(D,K)},∅⟩

theorem order (u : Bool) :
    Ties.Local twoOpen (replies u) ∧ VisiblePath twoOpen (replies u) ∧
    sceneAfter twoOpen (replies u) = afterTwo u ∧ Settling (afterTwo u) := by
  cases u <;> simp only [replies,if_true,Bool.false_eq_true,if_false,Ties.Local,VisiblePath,
    sceneAfter,different_first.1,different_first.2.1,scene_eq] <;> decide

set_option maxRecDepth 2000 in
theorem which_starts :
    Lit twoOpen (respond expanded ∅ (T,X)) chooseU ∧
    Lit twoOpen (respond expanded ∅ (T,X)) chooseD ∧
    Lit twoOpen (forward expanded ∅ (T,X)) chooseU ∧
    ¬ Lit twoOpen (forward expanded ∅ (T,X)) chooseD := by
  unfold Lit; decide

theorem reached (u : Bool) :
    Responding twoOpen (respond expanded ∅ (T,X)) (replies u) ∧
    kinAfter twoOpen (respond expanded ∅ (T,X)) (replies u) = (afterTwo u).calls := by
  have k : respond expanded ∅ (T,X) = twoOpen.calls := by decide
  rw [k]
  have h := all_respond (s := twoOpen) (l := replies u) (order u).1
  exact ⟨h,((every_response twoOpen (replies u)).mp h).2.trans (congrArg Scene.calls (order u).2.2.1)⟩

end Composite.Possibility.Four.Echo.Linked.Crossing
