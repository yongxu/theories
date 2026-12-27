/- STATUS 2026-12-21: RETRACTED as evidence; kept as a checked helper.
What is proved: when the bench may choose job and wiring afresh on every round, every
finite list of (tray, score) reports occurs for the 1-bit "miss sets the used cell"
receiver (`realizes`, `faithfulIff`).
Role: only a reachability helper for LocalOverwrite and LastReading. It relies on
per-job adversarial rewiring. Those two modules are retracted as evidence of role
formation, and this helper carries no claim of its own.
See docs/design/REDISCOVERING-CONCEPTS.zh.md#roles.
-/
import Dao.Alignment.Quarantined.PhasedStream

set_option genInjectivity false
set_option autoImplicit false

/-!
# Which local histories can a receiver actually encounter?

**Main theorem.** `faithfulIff`: An observation map reproduces the one-bit receiver table on every report stream if and only if it matches folding `change` from `(false, false)`.

Both workers run the same one-bit rule. A miss sets the used cell to 1.
The bench can select the job and wiring afresh on each round. A receiver
sees only the tray delivered and the common result. Under these conditions
every finite list of such reports occurs, even after a fixed first success.
-/

namespace Dao.Alignment.Theory.ReceiverStream

open Dao.Alignment.Quarantined.SwitchCapacity (Rule State)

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

/-- Specialize the construction for an arbitrary rule, keeping the
short two-field observation used by the fixed-wire tests. -/
def realize := PhasedStream.realize rule

private theorem records (s : State Bool) (es : List (Bool × Bool)) :
    reports s es = PhasedStream.record rule s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [reports, ih]
    rfl

theorem realizes (s : State Bool) (cmds : List (Bool × Bool)) :
    reports s (realize s cmds) = cmds :=
  (records s (realize s cmds)).trans (PhasedStream.realizes rule s cmds)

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
