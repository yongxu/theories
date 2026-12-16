import Reread

/-! A still-active trace sends a quiet event after the opposing pulse,
keeping the same work port active. At the first silence of the work
trace the two auxiliary traces trade roles. Neither is erased. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts

def size (h : H) := (outside h).natAbs

theorem silent (h : H) : port h = none ↔ size h = 0 := by
  rw [read_outside, sign_none]
  unfold size
  omega

theorem sizes (n : Nat) : ∃ h, size h = n := by
  obtain ⟨h,x,w⟩ := realizable (n : Int) false
  exact ⟨h, by simp [size,outside,x,w]⟩

/-- The existing one-pulse response in each trace. -/
def spend (h : H) := inject h (Future.oppose [port h])
def write (h : H) := inject h (single ((port h).getD true))

theorem spend_size (h : H) : size (spend h) = size h - 1 := by
  exact Future.distance [] h 1

theorem write_size (h : H) : size (write h) = size h + 1 := by
  unfold size write
  rw [inject_outside, read_outside]
  unfold sign
  split
  · change (-(outside h + 1)).natAbs = _
    omega
  · split
    · change (-(outside h + -1)).natAbs = _
      omega
    · change (-(outside h + 1)).natAbs = _
      omega

theorem turn (h : H) : size (inject h quiet) = size h ∧
    (port (inject h quiet) = port h ↔ size h = 0) := by
  simp only [size, read_outside, inject_outside, show value quiet = 0 by rfl, Int.add_zero]
  constructor
  · omega
  · unfold sign
    repeat' first | omega | split | simp

structure Pages where
  previous : H
  next : H

def counts (p : Pages) := (size p.previous, size p.next)

structure Scene where
  work : H
  pages : Pages

/-- Only live work sends a signal. A beat can contain two consecutive
events on the work trace. The pages respond in parallel. -/
def tick (s : Scene) : Scene :=
  if port s.work = none then s else
    ⟨if port s.pages.previous = none then spend s.work else inject (spend s.work) quiet,
     spend s.pages.previous, write s.pages.next⟩

def atBeat (p : Pages) (h : H) : Nat → Scene
  | 0 => ⟨h,p⟩
  | k+1 => tick (atBeat p h k)

theorem progress (p : Pages) (h : H) (i : Nat) :
    size (atBeat p h i).work = size h - i ∧
    size (atBeat p h i).pages.previous = size p.previous - min (size h) i ∧
    size (atBeat p h i).pages.next = size p.next + min (size h) i := by
  induction i with
  | zero => simp [atBeat]
  | succ i ih =>
    rw [atBeat,tick]
    split
    next e =>
      rw [silent] at e
      omega
    next e =>
      rw [silent] at e
      simp only [spend_size, write_size]
      split <;> simp only [(turn _).1, spend_size] <;> omega

theorem first_silence (p : Pages) (h : H) (i : Nat) :
    port (atBeat p h i).work = none ↔ size h ≤ i := by
  rw [silent,(progress ..).1]
  omega

/-- The indexing by size in this description picks the first silent
beat. The tick uses only the port readings. -/
def pass (p : Pages) (h : H) : Pages :=
  let s := atBeat p h (size h)
  ⟨s.pages.next, s.pages.previous⟩

theorem handoff (p : Pages) (h : H) :
    counts (pass p h) = (size p.next + size h, size p.previous - size h) := by
  simp only [counts,pass,(progress ..).2.1,(progress ..).2.2, Nat.min_self]

/-- How long the same work trace is maintained under two references. -/
theorem common (p q : Pages) (h : H) (i : Nat)
    (e : size p.previous = size q.previous ∨
      (i ≤ size p.previous ∧ i ≤ size q.previous)) :
    (atBeat p h i).work = (atBeat q h i).work := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have w := ih (by omega)
    have equiv : port (atBeat p h i).pages.previous = none ↔
        port (atBeat q h i).pages.previous = none := by
      rw [silent,silent,(progress ..).2.1,(progress ..).2.1]
      omega
    rw [atBeat,atBeat,tick,tick]
    by_cases live : port (atBeat q h i).work = none
    · rw [if_pos (w.symm ▸ live : port (atBeat p h i).work = none),if_pos live]
      exact w
    · have lp : port (atBeat p h i).work ≠ none := by rw [w]; exact live
      rw [if_neg lp,if_neg live]
      simp only [w,equiv]

def view (p : Pages) (h : H) (i : Nat) := port (atBeat p h i).work

/-- A longer episode exposes a discrepancy on the actual work port,
before the work finishes. The extra event is silent in isolation. -/
theorem exposes (p q : Pages) (h : H) (i : Nat)
    (pEnd : size p.previous = i) (qLive : i < size q.previous)
    (long : i + 2 ≤ size h) : view p h (i+1) ≠ view q h (i+1) := by
  have w := common p q h i (.inr (by omega))
  have live (r : Pages) : port (atBeat r h i).work ≠ none :=
    fun e => by have := (first_silence ..).mp e; omega
  have a : port (atBeat p h i).pages.previous = none := by
    rw [silent,(progress ..).2.1]; omega
  have b : port (atBeat q h i).pages.previous ≠ none := by
    unfold Ne; rw [silent,(progress ..).2.1]; omega
  unfold view
  rw [atBeat,atBeat,tick,tick,if_neg (live p),if_neg (live q)]
  simp only [a,if_true,if_neg b,w]
  intro eq
  have z := (turn _).2.mp eq.symm
  rw [spend_size,(progress ..).1] at z
  omega

end Organizing.Ports.Drafts
