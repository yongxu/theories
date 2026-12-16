import Duration

/-! The draft is already being spent when evidence comes back.
The ordinary two-page mechanism maintains the outgoing sign using
a quiet event. It can decline that event on a particular beat. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

structure InUse where
  scene : Scene
  ear : H
  wires : Wires

namespace InUse

def turnAt (on b : Bool) (h : H) := if on then inject h (single b) else h

theorem turning (on b : Bool) (h : H) :
    wire (turnAt on b h) = via on (wire h) ∧
    (turnAt on b h).length = h.length + on.toNat := by
  cases on
  · exact ⟨rfl,rfl⟩
  · simp only [turnAt,if_true]
    exact ⟨wire_append _ h 1 rfl,rfl⟩

def advance (skipMark : Bool) (s : Scene) : Scene :=
  if skipMark && (port s.work).isSome then {tick s with work := spend s.work} else tick s

theorem unchanged_pages (skipMark : Bool) (s : Scene) :
    (advance skipMark s).pages = (tick s).pages ∧
    size (advance skipMark s).work = size (tick s).work := by
  rw [advance]
  split
  next h =>
    have active : port s.work ≠ none := by intro e; simp [e] at h
    rw [tick,if_neg active]
    dsimp only
    split <;> simp [(turn _).1]
  next => exact ⟨rfl,rfl⟩

/-- A packet carries the current draft sign. At most one of the
two sites receives it. The outlet in use on this beat still has
its old setting. The control sees the last live port from writing,
the work port, and the receiver immediately before the beat. -/
def step (last : Option Bool) (fault : Bool) (s : InUse) : InUse :=
  match port s.scene.work with
  | none => s
  | some b =>
    let wrong := decide (some b = last)
    let mid := decide (port s.ear ≠ last)
    let outlet := via wrong (port s.ear).isSome
    ⟨advance (mid && wrong) s.scene,
      hit s.ear (via (via (wire s.wires.2) fault) b),
      turnAt (!mid && wrong) b s.wires.1,turnAt (mid && outlet) b s.wires.2⟩

def run (last : Option Bool) (fault : Bool) (s : InUse) : Nat → InUse
  | 0 => s
  | n+1 => run last fault (step last fault s) n

theorem at_most_one (last : Option Bool) (fault : Bool) (s : InUse) :
    charge (step last fault s).wires ≤ charge s.wires + 1 := by
  rw [step]
  split
  · omega
  · simp only [charge,(turning ..).2]
    have small (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    generalize decide (port s.ear ≠ last) = c
    generalize decide (some _ = last) = d
    have := small d
    have := small (via d (port s.ear).isSome)
    cases c <;> simp <;> omega

theorem active_step (s : Scene) (b skipMark : Bool) (active : port s.work = some b)
    (prev : size s.pages.previous = size s.work) :
    let t := advance skipMark s
    size t.work = size s.work - 1 ∧
    size t.pages.previous = size t.work ∧
    size t.pages.next = size s.pages.next + 1 ∧
    t.work.length + skipMark.toNat = s.work.length + 2 ∧
    (1 < size s.work → port t.work = some (via skipMark b)) := by
  have live : port s.work ≠ none := by simp [active]
  have held : port s.pages.previous ≠ none := by rwa [Ne,silent,prev,← silent]
  have holds (more : 1 < size s.work) : port (inject (spend s.work) quiet) = some b := by
    rw [turn_port,spend_port _ more,active]
    cases b <;> rfl
  cases skipMark <;> simp [advance,tick,held,active,(turn _).1,spend_size,write_size,prev]
  · exact ⟨rfl,holds⟩
  · exact ⟨rfl,fun more => by rw [spend_port _ more,active]; rfl⟩

theorem no_clock (last : Option Bool) (fault : Bool) (s : InUse) (n : Nat) :
    size (run last fault s n).scene.work = size s.scene.work - n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run,ih,step]
    split
    next off => rw [(silent _).mp off]; omega
    next b act =>
      rw [show ∀ o : Bool, size (advance o s.scene).work = size s.scene.work-1 by
        intro o
        rw [(unchanged_pages ..).2,tick,if_neg (by simp [act])]
        dsimp only
        split <;> simp [(turn _).1,spend_size]]
      omega

end InUse
end Organizing.Ports.Drafts.Feedback.Arrival.Repair
