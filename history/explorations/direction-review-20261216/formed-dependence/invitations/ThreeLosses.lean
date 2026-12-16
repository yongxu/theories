import WhenOrderMatters

/-! The same U is lost in three ways. One loss cannot start anything.
The second prompts U's return at the expense of its former memory.
The third prompts something to form that was not there before. -/
namespace Composite.Possibility.Four.Echo
open Composite.Invitation Finset

def withdrawU (d b : Bool) : Local :=
  let p := firstPair d
  meet (complete d b) p.1 p.2

def returnedU (d b : Bool) : Local :=
  let p := firstPair d
  meet (withdrawU d b) p.1 p.2

theorem both_remember (d b : Bool) :
    let p := firstPair d
    Remember (complete d b) p.1 p.2 ∧ p.1*p.2 = U := by
  dsimp only
  have eq : (firstPair d).1 * (firstPair d).2 = U := by cases d <;> decide
  refine ⟨?_,eq⟩
  unfold Remember
  rw [eq]
  cases d <;> cases b <;> decide

theorem wake_and_return (d b : Bool) :
    let q := withdrawU d b
    let r := returnedU d b
    q.here = (Invitation.drop (complete d b) U).here ∧
    Open q J ∧ Open q (traceItem d) ∧
    r.here = (complete d b).here ∧ r.note U = Mark.blank ∧
    (∀ i, i ≠ U → r.note i = (complete d b).note i) ∧
    ∀ l, Follows q l → Stopped (follow q l) → l.length = 1 ∧ follow q l = r := by
  obtain ⟨m,p⟩ := both_remember d b
  obtain ⟨a,_,_,o,_⟩ := reply_ready m
  obtain ⟨_,r,v,k⟩ := Invitation.renewed m
  rw [p] at a v k
  refine ⟨a,(o _).mpr ?_,(o _).mpr ?_,r,v,k,?_⟩
  · cases d <;> decide
  · cases d <;> decide
  · intro l h t
    obtain ⟨u,e⟩ := returns_once m h t
    exact ⟨by rcases u with rfl|rfl <;> rfl,e⟩

def anotherLoss (d b x : Bool) : Local :=
  let p := put d U (traceItem d)
  Invitation.drop (meet (returnedU d b) p.1 p.2) (missing x)

/-- Restoring U leaves identical matter both now and after a later test.
Without the memory, neither of the two opportunities from U survives. -/
theorem lost_in_restoration (d b : Bool) :
    (returnedU d b).here = (complete d b).here ∧
    (anotherLoss d b b).here = (testLoss d b b).here ∧
    Open (testLoss d b b) (traceItem d) ∧ Stopped (anotherLoss d b b) := by
  have z := (wake_and_return d b).2.2.2.1
  refine ⟨z,?_,(alter d b).1.1,?_⟩
  · simp only [anotherLoss,testLoss,relay,Invitation.drop,meet,z]
  · have e : ∀ i ∈ (anotherLoss d b b).here, ¬Open (anotherLoss d b b) i := by
      unfold anotherLoss returnedU withdrawU
      dsimp only
      rw [two_made (both_remember d b).1.1 (both_remember d b).1.2.1]
      cases d <;> cases b <;> decide
    exact fun i h => e _ (pending_iff.mp h.1).1 h

/-- T and the restored X can withdraw U too. In the M history,
X now gets a route to V, which lets N come into existence. -/
def turned (b : Bool) : Local := meet (complete true b) T X

theorem other_pair (b : Bool) :
    enabled (complete true b).here T X ∧ T*X = U ∧
    (turned b).here = (withdrawU true b).here ∧
    CanAdd (turned b) X V N ∧
    (∀ j ∈ (turned b).here, Open (turned b) j → j = X) ∧
    Stopped (advance (turned b) X) := by
  have o : CanAdd (turned b) X V N := by cases b <;> decide
  refine ⟨?_,by decide,?_,o,?_,?_⟩
  · cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide
  · rw [adds o]
    apply no_requests
    cases b <;> decide

theorem three_ways (b : Bool) :
    let a := Invitation.drop (complete true b) U
    let c := withdrawU true b
    let e := turned b
    a.here = c.here ∧ e.here = c.here ∧ Stopped a ∧
    U ∉ c.here ∧ N ∉ c.here ∧
    (∀ l, Follows c l → Stopped (follow c l) → (follow c l).here = insert U c.here) ∧
    ∀ l, Follows e l → Stopped (follow e l) → (follow e l).here = insert N c.here := by
  obtain ⟨a,_,_,r,_,_,w⟩ := wake_and_return true b
  obtain ⟨_,_,e,o,u,v⟩ := other_pair b
  refine ⟨a.symm,e,silent_rest (complete_stop true b) _,?_,?_,?_,?_⟩
  · rw [a]; simp [Invitation.drop]
  · rw [← e]; exact o.2.2.2
  · intro l h t
    rw [(w l h t).2,r,a]
    exact (insert_erase (by cases b <;> decide : U ∈ (complete true b).here)).symm
  · intro l h t
    rw [(only_one o.1 u v h t).2,adds o,← e]
    rfl

end Composite.Possibility.Four.Echo
