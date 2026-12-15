import OnlyTheNamesTheySee
import TheThirdWay

/-! After the same two replies, how far must each selected pair look to implement every membership test of some complete script? -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def restoreBoth : Script G := [(U,K),(U,K),(D,K),(D,K)]
def earlierPath (u : Bool) : Script G :=
  restoreBoth ++ if u then [(T,U),(U,P),(U,A)] else [(D,P),(T,D)]
def togetherPath : Script G :=
  restoreBoth ++ [(D,P),(T,U),(T,U),(U,P),(T,D),(U,A)]
def onceMore (u : Bool) : Script G :=
  [(U,P),(T,D),if u then (T,U) else (D,P)]
def afterSelection (u : Bool) : Script G :=
  restoreBoth ++ onceMore u ++ [(U,A)]

theorem soundHere (u : Bool) :
    Sound (afterTwo u) ∧ Sound together ∧ Sound (selected u) := by
  cases u <;> simp only [Sound,Has] <;> decide

theorem selectionSettles (u : Bool) : Settling (selected u) := by
  rw [← (waiting u).2]
  exact (waiting u).1.2.2.2.2.2

theorem whyTheThirdLayer (u : Bool) :
    blocked (afterTwo u) 2 (if u then W else X) ∧
    blocked together 1 X ∧ blocked together 1 W ∧
    blocked (selected u) (if u then 1 else 2) X := by
  cases u <;> decide

set_option maxHeartbeats 1600000 in
theorem earlierRadius (u : Bool) (n : ℕ) : canFinish (afterTwo u) n ↔ 3 ≤ n := by
  apply exactRadius (soundHere u).1 (order u).2.2.2 (whyTheThirdLayer u).1
  exact exhibits (earlierPath u) (by cases u <;> decide)

set_option maxHeartbeats 1600000 in
theorem sharedRadius (n : ℕ) : canFinish together n ↔ 2 ≤ n := by
  apply exactRadius (soundHere true).2.1 beyond_both.1 (whyTheThirdLayer true).2.1
  exact exhibits togetherPath (by decide)

set_option maxHeartbeats 1600000 in
theorem selectionRadius (u : Bool) (n : ℕ) :
    canFinish (selected u) n ↔ (if u then 2 else 3) ≤ n := by
  rw [show (if u then 2 else 3 : ℕ) = (if u then 1 else 2) + 1 by cases u <;> decide]
  apply exactRadius (soundHere u).2.2 (selectionSettles u) (whyTheThirdLayer u).2.2.2
  exact exhibits (afterSelection u) (by cases u <;> decide)

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
