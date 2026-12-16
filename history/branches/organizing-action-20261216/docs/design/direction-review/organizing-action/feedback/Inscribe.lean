import During

/-! A first repeated sign starts a second trace. That very trace can
grow into the last job. No stored list, count, clock or visitor label. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

abbrev Marks := H × H
def empty : Marks := ([],[])

def put (m : H) (b : Bool) : H :=
  inject m (if port m = none then single (!b) else quiet)

/-- While the second port is blank, use the first one for the last
sign. On a match the pulse goes to the second port instead. -/
def catchPulse (p : Marks) (b : Bool) : Marks :=
  if port p.2 = none then
    if port p.1 = some b then (p.1,inject p.2 (single b))
    else (put p.1 b,p.2)
  else p

def result (p : Marks) := (port p.2).map (!·)
def readPulse := PulsesOnly.listen catchPulse

theorem put_mark (m : H) (b : Bool) (ne : port m ≠ some b) :
    port (put m b) = some b := by
  rw [put]
  split
  next blank =>
    rw [read_outside,sign_none] at blank
    rw [read_outside,inject_outside,blank]; cases b <;> rfl
  next active =>
    rw [turn_port]
    rcases e : port m with _|(_|_) <;> cases b <;> first | rfl | contradiction

theorem first_mark (m : H) (b : Bool) (off : port m = none) :
    port (inject m (single b)) = some (!b) ∧ size (inject m (single b)) = 1 := by
  rw [read_outside,sign_none] at off
  rw [read_outside,size,inject_outside,off]
  cases b <;> exact ⟨rfl,rfl⟩

theorem stays (p : Marks) (on : port p.2 ≠ none) (xs : List Bool) :
    xs.foldl catchPulse p = p := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.foldl_cons,catchPulse,if_neg on,ih]

theorem scan_marks (xs : List Bool) (p : Marks) (off : port p.2 = none) :
    result (xs.foldl catchPulse p) = listen (port p.1) xs ∧
      size (xs.foldl catchPulse p).2 ≤ 1 := by
  induction xs generalizing p with
  | nil => simp [result,off,listen,(silent _).mp off]
  | cons b xs ih =>
    rw [List.foldl_cons,catchPulse,if_pos off,listen]
    split
    next eq =>
      have u := first_mark p.2 b off
      rw [stays _ (by dsimp; rw [u.1]; simp)]
      exact ⟨by simp [result,u.1],by dsimp; rw [u.2]; exact Nat.le_refl _⟩
    next ne =>
      have e := ih (put p.1 b,p.2) off
      rw [← put_mark p.1 b ne]
      exact e

theorem no_clock (xs : List (Option Bool)) (p : Marks) :
    xs.foldl readPulse p = (xs.filterMap id).foldl catchPulse p := by
  induction xs generalizing p with
  | nil => rfl
  | cons o xs ih => cases o <;> rw [List.foldl_cons,ih] <;> simp [readPulse,PulsesOnly.listen]

theorem triggered (xs : List Bool) (p : Marks) (b : Bool) (off : port p.2 = none)
    (seen : listen (port p.1) xs = some b) :
    port (xs.foldl catchPulse p).2 = some (!b) ∧ size (xs.foldl catchPulse p).2 = 1 := by
  obtain ⟨a,c⟩ := scan_marks xs p off
  rw [seen,result] at a
  have e : port (xs.foldl catchPulse p).2 = some (!b) := by
    rcases z : port _ with _|(_|_) <;> rw [z] at a <;> cases b <;> first | rfl | contradiction
  have nonzero : size (xs.foldl catchPulse p).2 ≠ 0 := mt (silent _).mpr (by rw [e]; simp)
  exact ⟨e,by omega⟩

/-- At most one recorded event per live sign. After the second mark
is active, further ticks and pulses record nothing. -/
theorem charge (p : Marks) (b : Bool) :
    let q := catchPulse p b
    q.1.length + q.2.length = p.1.length + p.2.length + if port p.2 = none then 1 else 0 := by
  dsimp only [catchPulse]
  split
  · split <;> simp only [put,inject,add,List.length_cons] <;> omega
  · omega

def growLast (w : Work) (p : Marks) := buildUp p.2 (size w.u-1)

theorem work_from_mark (w : Work) (p : Marks) (b : Bool)
    (e : port p.2 = some (!b) ∧ size p.2 = 1) :
    port (growLast w p) = some (!b) ∧ size (growLast w p) = size w.u ∧
    (growLast w p).length = p.2.length + (size w.u-1) := by
  have odd := w.odd
  rw [growLast,(grows ..).1,(grows ..).2,e.2,show size w.u-1 = 2*(size w.u/2) by omega,
    even_growth _ (by rw [e.1];simp),e.1]
  exact ⟨rfl,by omega,rfl⟩

end Organizing.Ports.Drafts.Feedback.Arrival
