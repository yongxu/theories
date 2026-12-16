import Pen

/-! One program listens and writes concurrently. In a provisional
draft the first pulse starts growth. A writer who waits instead
starts on the first repeat. Both use a separate work and stock trace. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

structure Author where
  marks : Marks
  pen : Pen

namespace Author

def begin (w : Work) : Author := ⟨empty,Pen.blank w⟩

def revise (early : Bool) (m : Marks) := if early then result m else none

structure Mode where
  early : Bool
  seed : Bool → Bool
  accept : H → Bool → Bool

def simple (go : Bool) (seed : Bool → Bool) : Mode := ⟨go,seed,fun _ _ => true⟩
def waitFor := simple false id

/-- Suppress only a repeat. All new signs reach the first trace. -/
def gate (r : Mode) (s : Author) (b : Bool) :=
  if r.accept s.pen.text b then some b
  else if port s.marks.1 = some b then none else some b

def receiveSign (r : Mode) (s : Author) (o : Option Bool) :=
  readPulse s.marks (o.bind (gate r s))

def step (r : Mode) (s : Author) (o : Option Bool) : Author :=
  let m := receiveSign r s o
  ⟨m,s.pen.tick (if r.early then o.map r.seed else result m) (revise r.early m)⟩

def run (r : Mode) (w : Work) (xs : Log) : Author :=
  xs.foldl (step r) (begin w)

theorem read_fixed (p : Marks) (o : Option Bool) (b : Bool) (e : result p = some b) :
    result (readPulse p o) = some b := by
  have nz : port p.2 ≠ none := by intro eq; simp [result,eq] at e
  cases o with
  | none => exact e
  | some a => simp only [readPulse,PulsesOnly.listen,catchPulse,if_neg nz]; exact e

theorem continuous (early : Bool) (seed : Bool → Bool) (s : Author) (xs : Log) :
    (xs.foldl (step (simple early seed)) s).marks = xs.foldl readPulse s.marks := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,List.foldl_cons,ih]; cases a <;> rfl

theorem detected (early : Bool) (seed : Bool → Bool) (w : Work) (xs : Log) :
    result (run (simple early seed) w xs).marks = listen none (xs.filterMap id) := by
  rw [run,continuous,no_clock]
  exact (scan_marks _ empty rfl).1

theorem per_beat (r : Mode) (s : Author) (o : Option Bool) :
    (step r s o).pen.text.length ≤ s.pen.text.length+1 :=
  (Pen.accounting ..).2.2.2

def Intact (r : Mode) (w : Work) (s : Author) :=
  size s.pen.text + size s.pen.stock = size w.u ∧
  s.pen.stock.length + size s.pen.stock = w.u.length + size w.u ∧
  s.pen.Billed (revise r.early s.marks)

theorem advance {r : Mode} {w : Work} {s : Author} (fit : Intact r w s)
    (o : Option Bool) : Intact r w (step r s o) := by
  let m := receiveSign r s o
  have bill := Pen.accounting s.pen (if r.early then o.map r.seed else result m) (revise r.early m)
  refine ⟨bill.1.trans fit.1,bill.2.1.trans fit.2.1,?_⟩
  apply Pen.bill _ _ _ _ fit.2.2
  by_cases go : r.early = true
  · simp only [revise,go,if_true]
    exact read_fixed s.marks (o.bind (gate r s))
  · simp [revise,go]

theorem intact (r : Mode) (w : Work) (xs : Log) : Intact r w (run r w xs) := by
  suffices e : ∀ s : Author, Intact r w s → Intact r w (xs.foldl (step r) s) from
    e (begin w) ⟨Nat.zero_add _,rfl,.inl rfl⟩
  intro s start
  induction xs generalizing s with
  | nil => exact start
  | cons a xs ih => exact ih _ (advance start _)

theorem active (r : Mode) (s : Author) (o : Option Bool)
    (busy : port s.pen.text ≠ none ∨
      (if r.early then o.map r.seed else result (receiveSign r s o)) ≠ none)
    (ok : port s.pen.stock = none → port s.pen.text ≠ none) :
    port (step r s o).pen.text ≠ none ∧
    size (step r s o).pen.stock = size s.pen.stock - 1 := by
  dsimp only [step]
  refine ⟨?_,Pen.depletion _ _ _ busy⟩
  by_cases full : port s.pen.stock = none
  · rw [Pen.when_full _ _ _ full]
    -- A zero job and an empty stock cannot occur in a nonempty task.
    rw [Pen.fix]
    split
    · dsimp only
      rw [Ne,silent,(turn _).1,← silent]; exact ok full
    · exact ok full
  · rw [Pen.tick,if_pos (show Pen.adding _ _ from ⟨full,busy⟩),Ne,silent,(Pen.grows ..).1]
    omega

theorem flow (r : Mode) (s : Author) (xs : Log) (busy : port s.pen.text ≠ none) :
    port (xs.foldl (step r) s).pen.text ≠ none ∧
    size (xs.foldl (step r) s).pen.stock = size s.pen.stock - xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨busy,rfl⟩
  | cons o xs ih =>
    have h := active r s o (.inl busy) (fun _ => busy)
    rw [List.foldl_cons,List.length_cons]
    obtain ⟨a,b⟩ := ih _ h.1
    exact ⟨a,by rw [b,h.2]; omega⟩

end Author
end Organizing.Ports.Drafts.Feedback.Arrival
