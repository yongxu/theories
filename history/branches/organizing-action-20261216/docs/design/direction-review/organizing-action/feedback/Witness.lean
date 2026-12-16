import Eligibility
import Training

/-! Retain which pairs have actually arrived. At most one event
per live sign, using three local traces. No labelled pauses. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

structure Witness where
  previous : H
  pair : Bool → H

namespace Witness

def blank : Witness := ⟨[],fun _ => []⟩

def tick (s : Witness) (b : Bool) : Witness :=
  if port s.previous = some b then
    if port (s.pair b) = none then
      {s with pair := fun c => if c = b then inject (s.pair c) (single b) else s.pair c}
    else s
  else {s with previous := put s.previous b}

def spent (s : Witness) := s.previous.length + (s.pair true).length + (s.pair false).length
def has (s : Witness) (b : Bool) := (port (s.pair b)).isSome

def active (s : Witness) := s.has false && s.has true
def mask (s : Witness) := if s.active then ruleOnly else both

theorem local_cost (s : Witness) (b : Bool) :
    spent (tick s b) ≤ spent s+1 := by
  rw [tick]
  split
  · split
    · cases b <;> simp [spent,inject,add] <;> omega
    · omega
  · simp only [spent,put,inject,add,List.length_cons]; omega

theorem previous_sign (s : Witness) (b : Bool) :
    port (tick s b).previous = some b := by
  rw [tick]
  split
  next e => split <;> exact e
  next ne => exact put_mark _ _ ne

theorem flag (s : Witness) (b c : Bool) :
    (tick s b).has c = if c = b ∧ port s.previous = some b then true else s.has c := by
  rw [tick]
  split
  next same =>
    split
    next off =>
      by_cases eq : c = b
      · subst c; simp [has,same,(first_mark _ _ off).1]
      · simp [has,eq]
    next on =>
      obtain ⟨x,a⟩ := Option.ne_none_iff_exists'.mp on
      by_cases eq : c = b
      · subst c; simp [has,same,a]
      · simp [eq]
  next diff => simp [diff,has]

theorem remembers (s : Witness) (xs : List Bool) (b : Bool) :
    (xs.foldl tick s).has (!b) =
      (s.has (!b) || (contrary b (port s.previous) xs).isSome) := by
  induction xs generalizing s with
  | nil => simp [contrary]
  | cons a xs ih =>
    have eq : (!b) = a ↔ a ≠ b := by cases a <;> cases b <;> decide
    rw [List.foldl_cons,ih,previous_sign,flag,contrary]
    simp only [eq]
    split <;> simp

def run (xs : Log) := xs.foldl (PulsesOnly.listen tick) blank

theorem signals (s : Witness) (xs : Log) :
    xs.foldl (PulsesOnly.listen tick) s = (xs.filterMap id).foldl tick s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [PulsesOnly.listen,ih]

theorem reads (xs : Log) : (run xs).active = bothRepeated (xs.filterMap id) := by
  rw [run,signals,active]
  have a := remembers blank (xs.filterMap id) true
  have b := remembers blank (xs.filterMap id) false
  simp only [Bool.not_true,Bool.not_false] at a b
  rw [a,b]
  rfl

theorem budget (xs : Log) : (run xs).spent ≤ (xs.filterMap id).length := by
  rw [run,signals]
  suffices e : ∀ (ys : List Bool) (s : Witness), spent (ys.foldl tick s) ≤ s.spent + ys.length from
    by simpa [show blank.spent = 0 by rfl] using e (xs.filterMap id) blank
  intro ys
  induction ys with
  | nil => intro s; simp
  | cons b ys ih =>
    intro s
    rw [List.foldl_cons,List.length_cons]
    have a := ih (s.tick b)
    have u := local_cost s b
    omega

variable {w : Work}

/-- Let this observer take part continuously. No action is made on
the basis of the analyst's classification of the encounter. -/
def connect (x : Encounter w) :=
  let f := PulsesOnly.listen tick
  let u := liveRun f x.q.desk (x.q.early x.i) x.d blank
  (start f w (wire x.e) u).2

theorem connected (x : Encounter w) :
    connect x = run (stream x.q x.i x.d x.e) := by
  dsimp only [connect]
  rw [runs_online,start_eq,run,stream,List.foldl_append]

theorem chooses (x : Encounter w) (wide : 2 ≤ count w) :
    (connect x).mask = if x.probes then ruleOnly else both := by
  rw [connected,mask,reads]
  exact congrArg (fun b : Bool => if b then ruleOnly else both) (detected x wide)

end Witness
end Organizing.Ports.Drafts.Feedback.Arrival.Repair
