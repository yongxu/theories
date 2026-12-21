import Dao.Alignment.Theory.SwitchCapacity

set_option genInjectivity false
set_option autoImplicit false

/-!
# Which local histories can a receiver actually encounter?

Both workers run the same one-bit rule. A miss sets the used cell to 1.
The bench can select the job and wiring afresh on each round. A receiver
sees only the tray delivered and the common result. Under these conditions
every finite list of such reports occurs, even after a fixed first success.
-/

namespace Dao.Alignment.Theory.ReceiverStream

open SwitchCapacity (Rule State)

def rule : Rule Bool where
  initial := false
  out := id
  update s used ok := if ok then s else if used then true else s
  blank := rfl
  idle _ ok := by cases ok <;> rfl
  success _ _ := rfl

def table (s : State Bool) : Bool × Bool := (s.2 false, s.2 true)

def change (p : Bool × Bool) (cmd : Bool × Bool) : Bool × Bool :=
  if cmd.2 then p else if cmd.1 then (p.1, true) else (true, p.2)

/-- An event is (wiring, job). The full state advances by the original rule. -/
def step (s : State Bool) (e : Bool × Bool) : State Bool := rule.step e.1 s e.2

/-- A report is (actual tray, success). -/
def report (s : State Bool) (e : Bool × Bool) : Bool × Bool :=
  let y := s.1 e.2 ^^ e.1
  (y, s.2 y == e.2)

def reports : State Bool → List (Bool × Bool) → List (Bool × Bool)
  | _, [] => []
  | s, e :: es => report s e :: reports (step s e) es

private theorem settleTable (s : State Bool) (x y ok : Bool) :
    table (rule.settle s x y ok) = change (table s) (y, ok) := by
  cases y <;> cases ok <;> rfl

theorem tableStep (s : State Bool) (e : Bool × Bool) :
    table (step s e) = change (table s) (report s e) :=
  settleTable s e.2 (report s e).1 (report s e).2

theorem tableOfRun (s : State Bool) (events : List (Bool × Bool)) :
    table (events.foldl step s) = (reports s events).foldl change (table s) := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, reports, List.foldl_cons, ih, tableStep]

/-- Choose the job from the tool on the desired tray and the desired
result. Then choose the wiring from the tray the sender will send. -/
def event (s : State Bool) (cmd : Bool × Bool) : Bool × Bool :=
  let x := s.2 cmd.1 ^^ !cmd.2
  (s.1 x ^^ cmd.1, x)

theorem reportEvent (s : State Bool) (cmd : Bool × Bool) :
    report s (event s cmd) = cmd := by
  have route (sent y : Bool) : (sent ^^ (sent ^^ y)) = y := by
    cases sent <;> cases y <;> rfl
  have score (tool ok : Bool) : (tool == (tool ^^ !ok)) = ok := by
    cases tool <;> cases ok <;> rfl
  unfold report event
  dsimp only
  rw [route, score]

/-- The next event is computed from the actual successor state, retaining
the sender's private states as well as the receiver's. -/
def realize : State Bool → List (Bool × Bool) → List (Bool × Bool)
  | _, [] => []
  | s, c :: cs => event s c :: realize (step s (event s c)) cs

theorem realizes (s : State Bool) (cmds : List (Bool × Bool)) :
    reports s (realize s cmds) = cmds := by
  induction cmds generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [realize, reports, reportEvent, ih]

theorem anchor :
    report rule.start (false, false) = (false, true) ∧
    step rule.start (false, false) = rule.start := ⟨rfl, rfl⟩

theorem anchoredRun (cmds : List (Bool × Bool)) :
    let es := (false, false) :: realize rule.start cmds
    reports rule.start es = (false, true) :: cmds ∧
    table (es.foldl step rule.start) = cmds.foldl change (false, false) := by
  dsimp only
  constructor
  · rw [reports, anchor.1, anchor.2, realizes]
  · rw [List.foldl_cons, anchor.2, tableOfRun, realizes]
    rfl

/-- Correct recovery is demanded only on actual runs from blank tables. -/
def Faithful (observe : List (Bool × Bool) → Bool × Bool) : Prop :=
  ∀ events, observe (reports rule.start events) = table (events.foldl step rule.start)

theorem faithfulIff (observe : List (Bool × Bool) → Bool × Bool) :
    Faithful observe ↔ ∀ cmds, observe cmds = cmds.foldl change (false, false) := by
  constructor
  · intro good cmds
    have h := good (realize rule.start cmds)
    rw [tableOfRun, realizes] at h
    exact h
  · intro good events
    rw [good, tableOfRun]
    rfl

end Dao.Alignment.Theory.ReceiverStream
