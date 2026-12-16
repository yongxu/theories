import TwoIncomingEdges
import LostParent

/-! Use either of two real pairs to generate A, and either of two
to generate P. The identities of the products and the complete list
of successive inventories are exactly preserved. -/
namespace Composite.Ties
variable {H : Type*} [Group H] [DecidableEq H]

def inventories (m : State H) : Script H → List (State H)
  | [] => []
  | (x,y)::l => step m x y :: inventories (step m x y) l

theorem list_append (m : State H) (l r : Script H) :
    inventories m (l ++ r) = inventories m l ++ inventories (run m l) r := by
  induction l generalizing m with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨x,y⟩
    simp only [List.cons_append,inventories,run,ih]

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

theorem both_births (u b : Bool) :
    child (bornA u) = A ∧ child (bornP b) = P ∧
    inventories smallB.here [bornA u,bornP b] =
      [insert A smallB.here,insert P (insert A smallB.here)] ∧
    run smallB.here [bornA u,bornP b] = (wider true false).here := by
  cases u <;> cases b <;> decide

theorem same_every_time (u b : Bool) :
    inventories old (past ++ alternative u b) = inventories old (past ++ additions) ∧
    kinAfter root ∅ (past ++ alternative u b) = ∅ := by
  have m : run old past = prepared.here := by
    change run root.here past = _
    rw [← Ties.same_matter,from_sensing.2]
  have h : run prepared.here common = smallB.here := by
    rw [← Ties.same_matter,grow.2]
  refine ⟨?_,no_earlier (all_four u b).1.2⟩
  simp only [additions,alternative,list_append,append,m,h,(both_births u b).2.2.1,
    (both_births true false).2.2.1,(both_births u b).2.2.2,(both_births true false).2.2.2]

/-- Both losses bring a single raw opportunity to send, in either
case to M. Changing the real parents changes which one gets through. -/
theorem support (u b : Bool) :
    raw (variant u b) U = {(M,true,A)} ∧ raw (variant u b) B = {(M,true,P)} ∧
    kinPorts (variant u b) U = (if u then {(M,true,A)} else ∅) ∧
    kinPorts (variant u b) B = (if b then {(M,true,P)} else ∅) := by
  cases u <;> cases b <;> decide

theorem opening (u b : Bool) :
    respond (variant u b) ∅ (T,X) = (if u then {(J,M)} else ∅) ∧
    respond (variant u b) ∅ (T,W) = (if b then {(J,M)} else ∅) := by
  obtain ⟨_,_,k,n⟩ := support u b
  have p : enabled (variant u b).here T X ∧ child (T,X) ∈ (variant u b).here ∧
      enabled (variant u b).here T W ∧ child (T,W) ∈ (variant u b).here :=
    by cases u <;> cases b <;> decide
  rw [on_withdrawal (e := (T,X)) p.1 p.2.1,on_withdrawal (e := (T,W)) p.2.2.1 p.2.2.2,
    show child (T,X) = U by decide,show child (T,W) = B by decide]
  simp only [kinLoss,k,n]
  cases u <;> cases b <;> decide

def attempt (u b : Bool) (e : Call G) :=
  let s := variant u b
  let now := Ties.act s e
  (options now) ∩ respond s ∅ e

theorem only_one (u b : Bool) :
    attempt u b (T,X) = (if u then {(J,M)} else ∅) ∧
    attempt u b (T,W) = (if b then {(J,M)} else ∅) := by
  simp only [attempt,(opening u b).1,(opening u b).2]
  cases u <;> cases b <;> decide

/-- One step if triggered. J,M is the unique effective marked pair
in both cases in which the response occurs. -/
def responded (u b : Bool) (e : Call G) :=
  let now := Ties.act (variant u b) e
  if (J,M) ∈ attempt u b e then Ties.act now (J,M) else now

theorem benefit_and_cost (u b : Bool) :
    (U ∈ (responded u b (T,X)).here ↔ u = true) ∧
    (U ∈ (responded u b (T,W)).here ↔ b = false) ∧
    B ∉ (responded u b (T,W)).here := by
  simp only [responded,(only_one u b).1,(only_one u b).2]
  cases u <;> cases b <;> decide

theorem both_safe (u b : Bool) :
    U ∈ (responded u b (T,X)).here ∧ U ∈ (responded u b (T,W)).here ↔
      u = true ∧ b = false :=
  and_congr (benefit_and_cost u b).1 (benefit_and_cost u b).2.1

end Composite.Possibility.Four.Echo.Linked.Crossing
