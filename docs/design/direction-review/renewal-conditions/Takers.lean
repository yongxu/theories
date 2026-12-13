import AtTheEdge
import CarrierLedger

/-!
# What takes the two lights?

At tick 15 three other junctions are connected at the moving reader.
Two alternate at 9. They use the simple automatic relay. The third
takes at 10 and uses the earlier remembered-direction controller.
At neither site can a light be removed merely because it is available.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch.Crew

open Dao.Core.LocalRegeneration
open ReturnPass (Piece)
open Relay (Stage)
open ReturnMeeting (see)

structure Group where
  field : State
  due : Device
  next : Device
  client : Bool × Device

structure Input where
  first : Piece
  second : Piece
  third : Piece
  widths : Stream
  clientWidth : Stream

def beginAt (p : Input) (here : Bool) : Group :=
  ⟨(openAt here 0).field,warm p.first 5,warm p.second 5,(false,warm p.third 5)⟩

def attend (z : Device) (power wide : Bool) :=
  advance (supply z power) wide (Relay.route true z) z

def serve (z : Bool × Device) (power wide : Bool) :=
  let cmd := remember z.1 (see z.2.live)
  (cmd.1,advance power wide cmd.2 z.2)

def before (p : Input) (n : Nat) (g : Group) : Group :=
  ⟨idle g.field,attend g.due false (p.widths (2*n)),attend g.next false (p.widths (2*n)),
    serve g.client false (p.clientWidth (2*n))⟩

def take9 (g : Group) := used g.due (g.field 9)
def take10 (g : Group) := draws (g.field 10) g.client.2

/-- Exchange the roles at 9 after both have taken their two actual steps. -/
def after (p : Input) (n : Nat) (g : Group) : Group :=
  ⟨retire g.field (take9 g) (take10 g),
    attend g.next false (p.widths (2*n+1)),attend g.due (g.field 9) (p.widths (2*n+1)),
    serve g.client (g.field 10) (p.clientWidth (2*n+1))⟩

def run (p : Input) (here : Bool) : Nat → Group
  | 0 => beginAt p here
  | n+1 => after p n (before p n (run p here n))

def mid (p : Input) (here : Bool) (n : Nat) := before p n (run p here n)

theorem charged (g : Group) :
    let t := drawAt g.field (take9 g) (take10 g)
    (take9 g = true ↔ g.field 9 = true ∧ t 9 = false) ∧
    (take10 g = true ↔ g.field 10 = true ∧ t 10 = false) ∧
    (∀ j, j ≠ 9 → j ≠ 10 → t j = g.field j) := by
  intro t
  have yes (a b : Bool) (l : b = true → a = true) :
      b = true ↔ a = true ∧ (a && !b) = false := by
    cases a <;> cases b <;> first | decide | exact False.elim (Bool.noConfusion (l rfl))
  refine ⟨yes (g.field 9) (take9 g) ?_,yes (g.field 10) (take10 g) ?_,?_⟩
  · simp only [take9,used,draws,supply,Bool.and_eq_true]
    exact fun h => h.1.1.1.1
  · simp only [take10,draws,Bool.and_eq_true]
    exact fun h => h.1.1.1
  · intro j l r
    simp [t,drawAt,l,r]

/-- On this same line, independently of how the new users behave,
the incumbent pair really advances on each of the two votes. -/
theorem originalPair (u z : Piece) (here : Bool) (p : Input) (n : Nat) :
    let t := 15+2*n
    let scene := fun i s => { machines u z false here i with line := s }
    let first := (run p here n).field
    let h := mid p here n
    let second := drawAt h.field (take9 h) (take10 h)
    applyOrder (scene t first) (order false t first) (width t) (width t) =
      scene (t+1) h.field ∧
    applyOrder (scene (t+1) second) (order false (t+1) second) (width (t+1)) (width (t+1)) =
      scene (t+2) (run p here (n+1)).field := by
  intro t scene first h second
  exact ⟨fixed u z here t (by dsimp [t]; omega) first,
    fixed u z here (t+1) (by dsimp [t]; omega) second⟩

def dueAt (p : Input) (n : Nat) : Stage :=
  if n < 2 then .rest else land (p.widths (2*n-1))

def nextAt (n : Nat) : Stage := if n = 0 then .rest else .ready

def requested (p : Input) (n : Nat) : Bool :=
  if n < 2 then true else !p.widths (2*n-1)

def InPlace (p : Input) (here : Bool) (n : Nat) : Prop :=
  Stores here (run p here n).field ∧
    view (run p here n).due = (dueAt p n).frame ∧
    view (run p here n).next = (nextAt n).frame

theorem initial (p : Input) (here : Bool) : InPlace p here 0 := by
  rw [InPlace,run,beginAt,reached,reached]
  exact ⟨already here,rfl,rfl⟩

#print axioms charged
#print axioms originalPair
#print axioms initial

end ReturnFuel.Rebuild.Fault.Front.Touch.Crew
