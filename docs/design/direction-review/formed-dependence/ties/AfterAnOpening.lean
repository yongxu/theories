import TwoOrders
import EveryChoice

/-! The first contact releases two independent opportunities. Each must
be taken to reach quiescence. In the intact scene the same first contact
would withdraw U, and is not decidable by the first neighborhood. -/
namespace Composite.Possibility.Four.Echo.Linked
open Composite.Ties Finset

def mistaken (d : Bool) : Site := {(absent d) with cuts := {firstPair d}}
def forked (d : Bool) : Site :=
  ⟨(linked d).here,{firstPair d},∅,{(T,U),(U,K)},∅⟩
def madeV (d : Bool) : Site :=
  ⟨insert V (linked d).here,{firstPair d,(T,U)},∅,{(U,K)},∅⟩
def madeX (d : Bool) : Site :=
  ⟨insert X (linked d).here,{firstPair d,(U,K)},∅,{(T,U)},∅⟩
def result (d : Bool) : Site :=
  ⟨insert (traceItem d) (house full),{firstPair d,(U,K),(T,U)},∅,∅,∅⟩

local macro "eqs" : tactic => `(tactic| (simp only [scene_eq]; decide))

theorem new_pair (d : Bool) :
    child (firstPair d) = U ∧
    Ties.act (absent d) (firstPair d) = forked d ∧
    options (forked d) = {(T,U),(U,K)} ∧
    Ties.act (linked d) (firstPair d) = mistaken d ∧
    U ∉ (mistaken d).here ∧ Ties.act (mistaken d) (firstPair d) = forked d := by
  cases d <;> eqs

end Composite.Possibility.Four.Echo.Linked
