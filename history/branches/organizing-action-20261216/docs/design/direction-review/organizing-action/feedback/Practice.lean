import Training

/-! Make both experiences from the same desks and the same visitor.
The writer can join before recovery or after one old correction.
Every writer gets fresh private supplies. The shared wires persist. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

structure Field (w : Work) where
  desk : Desk
  ready : Ready desk (size w.u)
  wires : Wires

variable {w : Work}

def initial (w : Work) : Field w :=
  ⟨openDesk w.u,(opening w.positive).1,[],[]⟩

namespace Field

variable (s : Field w)

def vacant : Window w := ⟨s.desk,s.ready.1,s.ready.2.1⟩

def beforeWriter (late : Bool) : Window w :=
  let q := unserved s.vacant true false
  if late then ⟨{q.desk with ear := spend q.desk.ear},q.prev,q.next⟩ else q

theorem prior_balance (late : Bool) :
    outside (s.beforeWriter late).desk.ear = if late then 1 else -2 := by
  have z : outside (unserved s.vacant true false).desk.ear = -2 := by
    rw [pending,show outside s.vacant.desk.ear = 0 from s.ready.2.2]; rfl
  cases late
  · exact z
  · change outside (spend (unserved s.vacant true false).desk.ear) = 1
    rw [spend,inject_outside,read_outside,z]
    rfl

def visitor : H := [quiet]

def lesson (late change : Bool) : Encounter w :=
  ⟨s.beforeWriter late,1,visitor,if change then inject visitor quiet else visitor⟩

theorem when_attached (late change : Bool) : (s.lesson late change).initial = late := by
  rw [Encounter.initial,phase,lesson]
  dsimp only
  rw [size,prior_balance]
  cases late <;> rfl

theorem previous (late : Bool) :
    lastOld (s.beforeWriter late).desk.ear = some true := by
  rw [lastOld,size,prior_balance]
  cases late with
  | false =>
    change port (drain _ 1) = _
    rw [drain_succ,show ∀ h : H, drain h 0 = h from fun _ => rfl,
      spend,read_outside,inject_outside,read_outside,prior_balance]
    rfl
  | true =>
    change port (s.beforeWriter true).desk.ear = _
    rw [read_outside,prior_balance]; rfl

theorem when_changed (late change : Bool) :
    (s.lesson late change).probes = change := by
  rw [Bool.eq_iff_iff,Encounter.tests,exposes]
  dsimp only [lesson]
  rw [size,prior_balance,previous]
  cases late <;> cases change <;> decide

theorem expense (late : Bool) :
    let q := s.beforeWriter late
    late.toNat + q.early 1 + size (visit visitor (q.begin 1)).ear = 2 := by
  let q := s.beforeWriter late
  have total : late.toNat + size q.desk.ear = 2 := by
    rw [size,prior_balance]; cases late <;> rfl
  change late.toNat + q.early 1 + size (visit visitor (q.begin 1)).ear = 2
  rw [Nat.add_assoc,q.same_cost]
  exact total

def learn (late fault change : Bool) (m : Bits) : Field w where
  desk := (resume (s.lesson late change) fault s.wires m).1
  ready := (reuse _ _ _ _).1
  wires := (resume (s.lesson late change) fault s.wires m).2

def state (late fault : Bool) := mismatch s.wires late fault

def due (late fault change : Bool) :=
  size (deliver (s.lesson late change) fault s.wires).ear

theorem after (late fault change : Bool) (m : Bits) (wide : 2 ≤ count w) :
    let u := s.learn late fault change m
    let z := s.state late fault
    u.state late fault = adjust change m z ∧
    charge u.wires = charge s.wires + (if loss change z then weight m else 0) ∧
    s.due late fault change = if loss change z then 2 else 0 := by
  simp only [state,learn,due]
  have first := learns (s.lesson late change) fault s.wires m wide
  have second := bill (s.lesson late change) fault s.wires wide
  simp only [s.when_attached,s.when_changed] at first second
  exact ⟨first.1,first.2,second⟩

def pairUp (late fault first : Bool) (m n : Bits) :=
  (s.learn late fault first m).learn late fault (!first) n

theorem paired (late fault first : Bool) (m n : Bits) (wide : 2 ≤ count w) :
    (s.pairUp late fault first m n).state late fault =
      sweep first m n (s.state late fault) := by
  rw [pairUp,(after _ _ _ _ _ wide).1,(after _ _ _ _ _ wide).1]
  rfl

/-- Test on any subsequent encounter in the same setting, including
other visitors, service times and either type of change. -/
theorem use_later (x : Encounter w) (fault : Bool) (wide : 2 ≤ count w)
    (calibrated : s.state x.initial fault = clear) :
    size (deliver x fault s.wires).ear = 0 := by
  rw [bill _ _ _ wide,show mismatch s.wires x.initial fault = clear from calibrated]
  cases x.probes <;> rfl

theorem later_iff (late fault : Bool) (wide : 2 ≤ count w) :
    (∀ b, s.due late fault b = 0) ↔ s.state late fault = clear := by
  have e (b : Bool) := (s.after late fault b clear wide).2.2
  simp only [e]
  cases s.state late fault with
  | mk a b => cases a <;> cases b <;> decide

end Field

/-- Lift both directions of the mask test to a single continuing
desk. Just the two later encounters already detect a residual fault. -/
theorem from_blank (w : Work) (first : Bool) (m n : Bits) (wide : 2 ≤ count w) :
    (∀ late fault b,
      ((initial w).pairUp late fault first m n).due late fault b = 0) ↔
      Universal first m n := by
  simp only [Field.later_iff _ _ _ wide,Field.paired _ _ _ _ _ _ wide]
  rfl

end Organizing.Ports.Drafts.Feedback.Arrival.Repair
