import Transmission

/-! A recurring word. The same handoff rule runs at all four boundaries.
The time spent by the sender and the receiver is counted separately. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

/-- Stop the extra work as soon as the outgoing trace falls silent. -/
def paid (d : Nat) (p : Pages) (h : H) := min d (size (pass p h).next)

theorem stopping (d : Nat) (p : Pages) (h : H) (i : Nat) :
    i < paid d p h ↔ i < d ∧ port (drain (pass p h).next i) ≠ none := by
  unfold paid Ne
  rw [silent,drain_size]
  omega

theorem payment (d : Nat) (p : Pages) (h : H) :
    paid d p h = min d (size p.previous - size h) := by
  unfold paid
  rw [show size (pass p h).next = _ from congrArg Prod.snd (handoff p h)]

def release (d : Nat) (p : Pages) (h : H) := rest p h (paid d p h)

theorem fields (d : Nat) (p : Pages) (h : H) :
    size (release d p h).previous = size p.next + size h ∧
    size (release d p h).next = size p.previous - (size h + d) := by
  unfold release
  rw [payment]
  have := rest_fields p h (min d (size p.previous - size h))
  omega

structure Desk where
  pages : Pages
  ear : H
  extra : Nat

/-- All histories satisfying these equations are admitted. -/
def Ready (s : Desk) (n : Nat) :=
  size s.pages.previous = n ∧ size s.pages.next = 0 ∧ outside s.ear = 0

def episode (d : Nat) (c : Bool) (h : H) (s : Desk) : Desk :=
  ⟨release d s.pages h,send c s.pages h s.ear,s.extra + paid d s.pages h⟩

def openDesk (u : H) : Desk :=
  let r := send false blank u []
  ⟨pass blank u,drain r (size r),0⟩

theorem opening {u : H} (pos : port u = some true) :
    Ready (openDesk u) (size u) ∧ size (send false blank u []) = size u := by
  have zero : size blank.next = 0 := rfl
  have empty : size blank.previous = 0 := rfl
  have p := handoff blank u
  rw [counts,zero,empty,Nat.zero_add,Nat.zero_sub,Prod.mk.injEq] at p
  have cost : size (send false blank u []) = size u := by
    unfold size
    rw [sent _ _ pos,empty,show outside [] = 0 by rfl]
    unfold effectAt held swing via
    simp only [Bool.false_eq_true,if_false,if_true,Nat.sub_zero]
    unfold size
    split <;> omega
  have z (h : H) : outside (drain h (size h)) = 0 := by
    rw [← sign_none,← read_outside,silent,drain_size,Nat.sub_self]
  exact ⟨⟨p.1,p.2,z _⟩,cost⟩

def first (d : Nat) (a : Bool) (u v : H) (s : Desk) :=
  episode d a v (episode d a v (episode d a u s))

def round (d : Nat) (a b : Bool) (u v : H) (s : Desk) :=
  episode d b u (first d a u v s)

/-- No observation of the routes is used to allocate service. -/
theorem before {s : Desk} {u v : H} (ready : Ready s (size u))
    (short : size v ≤ size u) (d : Nat) (a : Bool) :
    let k := min d (size u - size v)
    let t := first d a u v s
    size t.pages.previous = size u - k ∧ size t.pages.next = 0 ∧
      t.extra = s.extra + k := by
  simp only [first,episode,(fields ..).1,(fields ..).2,payment,ready.1,ready.2.1]
  omega

theorem again {s : Desk} {u v : H} (ready : Ready s (size u))
    (short : size v ≤ size u) (d : Nat) (a b : Bool) :
    let t := round d a b u v s
    size t.pages.previous = size u ∧ size t.pages.next = 0 ∧
      t.extra = s.extra + min d (size u - size v) := by
  have e := before ready short d a
  simp only [round,episode,(fields ..).1,(fields ..).2,payment,e.1,e.2.1,e.2.2]
  omega

theorem first_balance {s : Desk} {u v : H} (ready : Ready s (size u))
    (hu : port u = some true) (hv : port v = some true)
    (short : size v ≤ size u) (d : Nat) (a : Bool) :
    outside (first d a u v s).ear = held (via a true) 0 (size u) := by
  simp only [first,episode,sent _ _ hu,sent _ _ hv,(fields ..).1,(fields ..).2,
    ready.1,ready.2.1,ready.2.2,Nat.zero_add]
  rw [held_when (by omega),held_when (by omega),held_when (by omega)]
  unfold held
  split <;> omega

/-- The two contributions to the final balance before any recovery. -/
def orient (c : Bool) (z : Int) : Int := if c then -z else z

def residue (n k : Nat) (a b : Bool) : Int :=
  (if n%2 = 0 then 0 else orient a 1 - orient b 1) + orient b (swing k)

theorem balance {s : Desk} {u v : H} (ready : Ready s (size u))
    (hu : port u = some true) (hv : port v = some true)
    (short : size v ≤ size u) (d : Nat) (a b : Bool) :
    outside (round d a b u v s).ear =
      residue (size u) (min d (size u - size v)) a b := by
  change outside (send b _ u _) = _
  rw [sent _ _ hu,first_balance ready hu hv short,(before ready short d a).1]
  unfold effectAt
  rw [show size u - (size u - min d (size u - size v)) = min d (size u - size v) by omega]
  unfold residue held orient via
  cases a <;> cases b <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.not_true] <;>
    split <;> omega

end Organizing.Ports.Drafts.Feedback
