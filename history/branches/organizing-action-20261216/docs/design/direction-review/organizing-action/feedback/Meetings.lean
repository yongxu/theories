import Inherit

/-! Meetings can change the physical route used in later meetings.
A fixed return connection may reach either participant. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

structure Work where
  u : H
  v : H
  positive : port u = some true
  inner : port v = some true
  short : size v ≤ size u
  odd : size u % 2 = 1

structure Lab (w : Work) (I : Type) where
  desk : Desk
  ready : Ready desk (size w.u)
  site : I → H

structure Meeting (I : Type) where
  early : I
  late : I
  toLate : Bool
  cap : Nat

variable {I : Type} {w : Work}

def Meeting.src (e : Meeting I) := if e.toLate then e.early else e.late
def Meeting.dst (e : Meeting I) := if e.toLate then e.late else e.early
def Meeting.cost (e : Meeting I) (w : Work) := min e.cap (size w.u - size w.v)

def Lab.route (s : Lab w I) (i : I) := wire (s.site i)
def Lab.finish (s : Lab w I) (e : Meeting I) :=
  round e.cap (s.route e.early) (s.route e.late) w.u w.v s.desk

def Lab.time (s : Lab w I) (e : Meeting I) := size (s.finish e).ear

theorem Lab.charge (s : Lab w I) (e : Meeting I) :
    (s.finish e).extra = s.desk.extra + e.cost w :=
  (again s.ready w.short _ _ _).2.2

theorem Lab.elapsed (s : Lab w I) (e : Meeting I) :
    s.time e = burden (size w.u) (e.cost w) (via (s.route e.early) (s.route e.late)) :=
  time_needed s.ready w.positive w.inner w.short _ _ _

theorem Lab.elapsed' (s : Lab w I) (e : Meeting I) :
    s.time e = burden (size w.u) (e.cost w) (via (s.route e.src) (s.route e.dst)) := by
  rw [elapsed]
  have eq (x y : Bool) : via x y = via y x := by cases x <;> cases y <;> rfl
  unfold Meeting.src Meeting.dst
  split
  · rfl
  · rw [eq]

def pair (i j : I) : Meeting I := ⟨i,j,true,0⟩

theorem Lab.test (s : Lab w I) (i j : I) :
    s.time (pair i j) = if s.route i = s.route j then 0 else 2 := by
  rw [elapsed]
  simp only [Meeting.cost,pair,Nat.zero_min,ordinary _ w.odd]

theorem Lab.clear (s : Lab w I) (wide : size w.v + 2 ≤ size w.u) (i j : I) :
    s.time ⟨i,j,true,2⟩ = if s.route i = s.route j then 2 else 0 := by
  rw [elapsed]
  simp only [Meeting.cost,show min 2 (size w.u - size w.v) = 2 by omega,maintained _ w.odd]

variable [DecidableEq I]

/-- At the end the receiver is free. Its corrections have reached
only the site physically connected during the return. -/
def Lab.meet (F : Bank) (s : Lab w I) (e : Meeting I) : Lab w I where
  desk := restDesk (s.finish e)
  ready := restored s.ready w.short _ _ _
  site i := if i = e.dst then returned F (s.finish e).ear (s.site i) else s.site i

theorem Lab.updated (F : Bank) (s : Lab w I) (e : Meeting I) (i : I) :
    (s.meet F e).route i =
      if i = e.dst then inheritAt F (size w.u) (e.cost w) (s.route e.src) (s.route e.dst)
      else s.route i := by
  by_cases eq : i = e.dst
  · subst i
    rw [if_pos rfl]
    change wire (if e.dst = e.dst then _ else _ : H) = _
    rw [if_pos rfl]
    have eq := s.elapsed' e
    unfold Lab.time at eq
    rw [wire_return _ _ _ (by rw [eq]; exact even_cost ..),eq,rem,inheritAt]
    change via _ (s.route e.dst) = _
    cases asymmetric F
    · rfl
    · have cancel (x y : Bool) : via (via x y) y = x := by cases x <;> cases y <;> rfl
      simp only [Bool.true_and,if_true,← composition,w.odd,show ¬ (1:Nat) = 0 by decide,
        if_false,cancel]
  · simp only [meet,route,if_neg eq]

theorem Lab.copies (F : Bank) (turns : asymmetric F = true) (s : Lab w I) (i j x : I) :
    (s.meet F (pair i j)).route x = if x = j then s.route i else s.route x := by
  rw [updated]
  simp only [Meeting.cost,Meeting.src,Meeting.dst,pair,if_true,Nat.zero_min,
    copy F _ turns w.odd]

theorem Lab.frozen (F : Bank) (fixed : asymmetric F = false) (s : Lab w I)
    (e : Meeting I) (x : I) : (s.meet F e).route x = s.route x := by
  rw [updated]
  split
  next h => rw [h]; simp [inheritAt,fixed]
  · rfl

end Organizing.Ports.Drafts.Feedback
