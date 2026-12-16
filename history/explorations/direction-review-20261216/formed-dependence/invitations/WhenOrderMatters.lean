import AWithdrawal

/-! Read the distinction between the two endings by its consequences.
The same new contact removes J and lets a partner act on U's memory.
Which loss can the offer now remedy? -/
namespace Composite.Possibility.Four.Echo
open Composite.Invitation Finset

/-- Bool d gives the old orientation. Bool b says V was born last.
Bool x says X has been removed, otherwise V has been removed.
No flags are inputs to the activation or update law. -/
def relay (d b : Bool) : Local :=
  let p := put d U (traceItem d)
  meet (complete d b) p.1 p.2

def missing (x : Bool) : G := if x then X else V
def testLoss (d b x : Bool) : Local := Invitation.drop (relay d b) (missing x)

theorem recontact (d b : Bool) :
    let s := complete d b
    let z := traceItem d
    let p := put d U z
    enabled s.here p.1 p.2 ∧ p.1*p.2 = J ∧ J ∈ s.here ∧
    (relay d b).here = s.here.erase J ∧
    (relay d b).note z = Mark.ask (!d) (if b then V else X) ∧
    (relay d b).out z = missing b := by
  cases d <;> cases b <;> decide

theorem alter (d b : Bool) :
    let s := testLoss d b b
    let z := traceItem d
    CanAdd s z (if b then V else X) (missing b) ∧
    (∀ j ∈ s.here, Open s j → j = z) ∧
    (advance s z).here = (relay d b).here := by
  dsimp only
  have h : CanAdd (testLoss d b b) (traceItem d) (if b then V else X) (missing b) := by
    cases d <;> cases b <;> decide
  refine ⟨h,?_,?_⟩
  · cases d <;> cases b <;> decide
  · rw [adds h]
    change insert (missing b) ((relay d b).here.erase (missing b)) = _
    exact insert_erase (by cases d <;> cases b <;> decide)

theorem after_fix (d b : Bool) : Stopped (advance (testLoss d b b) (traceItem d)) := by
  rw [adds (alter d b).1]
  suffices ∀ i ∈ (addOne (testLoss d b b) (traceItem d)
      (if b then V else X) (missing b)).here,
      ¬Open (addOne (testLoss d b b) (traceItem d) (if b then V else X) (missing b)) i from
    fun i h => this i (pending_iff.mp h.1).1 h
  cases d <;> cases b <;> decide

theorem other_loss (d b : Bool) : Stopped (testLoss d (!b) b) := by
  have h : ∀ i ∈ (testLoss d (!b) b).here, ¬Open (testLoss d (!b) b) i := by
    cases d <;> cases b <;> decide
  exact fun i o => h _ (pending_iff.mp o.1).1 o

/-- Same matter before the two disturbances and after them. After one
order every complete local response restores the lost item. After the
other order no one can even start, including if time is unlimited. -/
theorem different_futures (d x : Bool) :
    (complete d x).here = (complete d (!x)).here ∧
    (testLoss d x x).here = (testLoss d (!x) x).here ∧
    Stopped (testLoss d (!x) x) ∧
    (∀ l, Follows (testLoss d x x) l → Stopped (follow (testLoss d x x) l) →
      l = [traceItem d] ∧ (follow (testLoss d x x) l).here = (relay d x).here) ∧
    ∀ l, Follows (testLoss d (!x) x) l → missing x ∉ (follow (testLoss d (!x) x) l).here := by
  have e := (settled d x).1.trans (settled d (!x)).1.symm
  obtain ⟨a,u,v⟩ := alter d x
  refine ⟨e,?_,other_loss d x,?_,?_⟩
  · simp only [testLoss,Invitation.drop,(recontact d x).2.2.2.1,
      (recontact d (!x)).2.2.2.1,e]
  · intro l h t
    obtain ⟨p,q⟩ := only_one a.1 u (after_fix d x) h t
    exact ⟨p,by rw [q,v]⟩
  · intro l h
    rw [idle_end (other_loss d x) h]
    simp [follow,testLoss,Invitation.drop]

end Composite.Possibility.Four.Echo
