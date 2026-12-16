import InUse

/-! The first outgoing sign tests the line. The second completes
the pair through the unchanged line. Two local changes can take
effect before the third sign, even after an apparent success. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse

def unitAt (e : Bool) : Int := if e then 1 else -1

theorem first_readout (h : H) (e b cross : Bool) (unit : outside h = unitAt e) :
    port (hit h (via cross b)) =
      if via (decide (b=e)) cross then some (!e) else none := by
  rw [read_outside,hit_outside,unit]
  cases e <;> cases b <;> cases cross <;> rfl

theorem start_step (s : InUse) (e b fault : Bool) (unit : outside s.ear = unitAt e)
    (live : port s.scene.work = some b) :
    step (some e) fault s =
      ⟨advance false s.scene,hit s.ear (via (via (wire s.wires.2) fault) b),
        turnAt (decide (b=e)) b s.wires.1,s.wires.2⟩ := by
  have ear : port s.ear = some e := by rw [read_outside,unit]; cases e <;> rfl
  simp [step,live,ear,turnAt]

theorem midpoint (s : InUse) (e b fault : Bool)
    (live : port s.scene.work = some b)
    (ear : port s.ear = if via (decide (b=e)) (via (wire s.wires.2) fault) then some (!e) else none) :
    let c := via (wire s.wires.2) fault
    step (some e) fault s =
      ⟨advance (decide (b=e)) s.scene,hit s.ear (via c b),
        s.wires.1,turnAt c b s.wires.2⟩ := by
  rw [step,live]
  dsimp only
  rw [ear]
  cases e <;> cases b <;> cases via (wire s.wires.2) fault <;> rfl

theorem pair (s : InUse) (e b fault : Bool) (unit : outside s.ear = unitAt e)
    (live : port s.scene.work = some b) (time : 1 < size s.scene.work)
    (prev : size s.scene.pages.previous = size s.scene.work) :
    let c := via (wire s.wires.2) fault
    let a := decide (b=e)
    run (some e) fault s 2 =
      ⟨advance a (advance false s.scene),twice s.ear (some (via c b)),
        turnAt a b s.wires.1,turnAt c b s.wires.2⟩ := by
  have first := start_step s e b fault unit live
  have good : port (step (some e) fault s).scene.work = some b := by
    rw [first]
    exact (active_step _ b false live prev).2.2.2.2 time
  have mid : port (step (some e) fault s).ear =
      if via (decide (b=e)) (via (wire (step (some e) fault s).wires.2) fault)
      then some (!e) else none := by
    rw [first]; exact first_readout _ _ _ _ unit
  rw [run,run,run,midpoint _ _ _ _ good mid,first]
  rfl

theorem choose (s : Scene) (b a : Bool) (live : port s.work = some b)
    (time : 3 ≤ size s.work) (prev : size s.pages.previous = size s.work) :
    let u := advance a (advance false s)
    size u.work = size s.work - 2 ∧
    size u.pages.previous = size u.work ∧
    size u.pages.next = size s.pages.next + 2 ∧
    u.work.length + a.toNat = s.work.length + 4 ∧
    port u.work = some (via a b) := by
  obtain ⟨x,y,z,n,m⟩ := active_step _ b false live prev
  have active : port (advance false s).work = some b := m (by omega)
  obtain ⟨k,l,r,g,q⟩ := active_step _ _ a active y
  dsimp only
  refine ⟨by rw [k,x]; omega,l,by rw [r,z],by rw [g]; simp at n; omega,?_⟩
  exact q (by omega)

/-- The second beat can leave the ear as it was and a new
direction for the entire unspent part of the same work. -/
theorem changed (s : Scene) (e b : Bool) (live : port s.work = some b)
    (time : 3 ≤ size s.work) (prev : size s.pages.previous = size s.work) :
    let a := decide (b=e)
    let u := advance a (advance false s)
    size u.work = size s.work - 2 ∧
    size u.pages.previous = size u.work ∧
    size u.pages.next = size s.pages.next + 2 ∧
    u.work.length + a.toNat = s.work.length + 4 ∧
    port u.work = some (!e) := by
  have act := choose s b (decide (b=e)) live time prev
  have signed : via (decide (b=e)) b = !e := by cases b <;> cases e <;> rfl
  dsimp only at act ⊢
  rwa [signed] at act

end Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse
