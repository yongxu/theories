/- STATUS 2026-12-21: RETRACTED as evidence; kept as a checked helper.
What is proved: with per-job rewiring, all 16 joint states of the phased receiver are
reachable at times 6 and 7 (`prepared`, `size`). The next miss on either tray reveals the
preparation bit (`same`). Real two-worker runs realize every command list (`realizes`,
`faithfulIff`).
Role: only the reachability step behind PhasedCopy's zero-slack bijection on a 4 x 4
board. It relies on adversarial rewiring at every job and makes no claim of its own.
See docs/design/REDISCOVERING-CONCEPTS.zh.md#roles.
-/
import Dao.Alignment.Quarantined.SwitchCapacity
import Dao.Alignment.Quarantined.FormedSwitch

set_option genInjectivity false
set_option autoImplicit false

/-!
# What a copy of the phased receiver has to retain

**Main theorem.** `faithfulIff`: An observation map reproduces the visible outputs of the phased receiver on every command stream if and only if it equals `view (run cs)`.

Every one of the sixteen states occurs at each of two consecutive times.
Even a copy asked only for the two visible outputs must distinguish these
states. One more failure on either tray exposes its preparation bit.

The local histories used here come from whole runs of both workers. The
bench may choose a new wiring on every job. The receiver sees only the
delivered tray and the common result.
-/

namespace Dao.Alignment.Theory.PhasedStream

open Dao.Alignment.Quarantined.SwitchCapacity (Rule State phased)
open FormedSwitch (Event original originalStep reports)

abbrev Cell := Bool × Bool
abbrev Board := Cell × Cell
abbrev Command := Bool × Bool

def start : Board := ((false, true), (false, true))

def view (p : Board) : Bool × Bool := (p.1.1, p.2.1)

def next (p : Board) (c : Command) : Board :=
  (phased.update p.1 (false == c.1) c.2, phased.update p.2 (true == c.1) c.2)

def run (cs : List Command) : Board := cs.foldl next start

/-! ## Distinguishing the two private bits -/

private theorem cellEq (p q : Cell) (now : p.1 = q.1)
    (miss : (phased.update p true false).1 = (phased.update q true false).1) : p = q := by
  have recover (s : Cell) : (s.1, s.1 ^^ (phased.update s true false).1) = s := by
    obtain ⟨x, y⟩ := s
    cases x <;> cases y <;> rfl
  have left := recover p
  rw [now, miss] at left
  exact left.symm.trans (recover q)

theorem same (p q : Board) (now : view p = view q)
    (miss : ∀ i : Bool, view (next p (i, false)) = view (next q (i, false))) : p = q := by
  have l := congrArg Prod.fst now
  have r := congrArg Prod.snd now
  have lm := congrArg Prod.fst (miss false)
  have rm := congrArg Prod.snd (miss true)
  exact Prod.ext (cellEq p.1 q.1 l lm) (cellEq p.2 q.2 r rm)

/-! ## Reaching both time slices -/

/-- With both cells prepared, flip the requested output by missing twice
on that tray. To retain it, first succeed on the opposite tray. In either
case an extra success there before the last miss makes no difference. -/
private def write (i bit late : Bool) : List Command :=
  let first := if bit then (i, false) else (!i, true)
  if late then [first, (!i, true), (i, false)] else [first, (i, false)]

private theorem outputs (late x y : Bool) :
    (write false x late ++ write true y false).foldl next start = ((x, true), (y, true)) := by
  cases late <;> cases x <;> cases y <;> rfl

/-- Set the preparation bits without changing either output. -/
private def arm (a b : Bool) : List Command :=
  if a then
    if b then [(true, true), (false, false)] else [(false, true), (false, true)]
  else
    if b then [(true, true), (true, true)] else [(false, true), (true, true)]

def prepare (late : Bool) (p : Board) : List Command :=
  (write false p.1.1 late ++ write true p.2.1 false) ++ arm p.1.2 p.2.2

private theorem executeAppend (xs ys : List Command) (p : Board) :
    (xs ++ ys).foldl next p = ys.foldl next (xs.foldl next p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons c cs ih => exact ih (next p c)

theorem prepared (late : Bool) (p : Board) : run (prepare late p) = p := by
  obtain ⟨⟨x, a⟩, ⟨y, b⟩⟩ := p
  unfold run prepare
  rw [executeAppend, outputs]
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem size (late : Bool) (p : Board) : (prepare late p).length = if late then 7 else 6 := by
  obtain ⟨⟨x, a⟩, ⟨y, b⟩⟩ := p
  cases late <;> cases a <;> cases b <;> rfl

/-! ## Real jobs generating local histories -/

variable {S : Type}

def record (r : Rule S) (s : State S) (es : List Event) : List Command :=
  (reports (originalStep r) (original r) s es).map fun t => (t.tray, t.ok)

/-- Choose the job from the desired result and the tool on the desired
tray, then the wire from the tray that the sender will send. -/
def event (r : Rule S) (s : State S) (c : Command) : Event :=
  let x := r.out (s.2 c.1) ^^ !c.2
  (r.out (s.1 x) ^^ c.1, x)

private theorem eventRecord (r : Rule S) (s : State S) (c : Command) :
    let t := original r s (event r s c)
    (t.tray, t.ok) = c := by
  have route (sent y : Bool) : (sent ^^ (sent ^^ y)) = y := by
    cases sent <;> cases y <;> rfl
  have score (tool ok : Bool) : (tool == (tool ^^ !ok)) = ok := by
    cases tool <;> cases ok <;> rfl
  unfold original event
  dsimp only
  rw [route, score]

def realize (r : Rule S) : State S → List Command → List Event
  | _, [] => []
  | s, c :: cs => event r s c :: realize r (originalStep r s (event r s c)) cs

theorem realizes (r : Rule S) (s : State S) (cs : List Command) :
    record r s (realize r s cs) = cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    let t := original r s (event r s c)
    change (t.tray, t.ok) :: record r _ (realize r _ cs) = c :: cs
    rw [ih, eventRecord]

def receiver (s : State Cell) : Board := (s.2 false, s.2 true)

/-- The next board is definitionally the receiver in the original
two-worker transition, including the updates of the unused cell. -/
theorem receiverOfRun (s : State Cell) (es : List Event) :
    receiver (es.foldl (originalStep phased) s) =
      (record phased s es).foldl next (receiver s) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (originalStep phased s e)

def Faithful (observe : List Command → Bool × Bool) : Prop :=
  ∀ es, observe (record phased phased.start es) =
    view (receiver (es.foldl (originalStep phased) phased.start))

theorem faithfulIff (observe : List Command → Bool × Bool) :
    Faithful observe ↔ ∀ cs, observe cs = view (run cs) := by
  constructor
  · intro good cs
    have h := good (realize phased phased.start cs)
    rw [receiverOfRun, realizes] at h
    exact h
  · intro good es
    rw [good, receiverOfRun]
    rfl

end Dao.Alignment.Theory.PhasedStream
