import Continuous

/-! Send the work port through a fixed straight or crossed connection.
Compute every prefix while the work trace is active. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

theorem spend_port (h : H) (live : 1 < size h) :
    port (spend h) = (port h).map (!·) := by
  unfold size at live
  rw [spend,read_outside,inject_outside,read_outside]
  have pos : value (Future.oppose [some true]) = -1 := rfl
  have neg : value (Future.oppose [some false]) = 1 := rfl
  rcases show 0 < outside h ∨ outside h < 0 by omega with h'|h'
  · rw [show sign (outside h) = some true by simp [sign,h'],pos]
    unfold sign; repeat' first | omega | split | rfl
  · rw [show sign (outside h) = some false by simp [sign,h',show ¬ 0 < outside h by omega],neg]
    unfold sign; repeat' first | omega | split | rfl

theorem turn_port (h : H) : port (inject h quiet) = (port h).map (!·) := by
  rw [read_outside,inject_outside,read_outside,show value quiet = 0 by rfl,Int.add_zero]
  unfold sign
  repeat' first | omega | split | rfl

/-- The first beat on a spent reference still emits the original sign.
It is the *following* beat that changes. -/
theorem signal (p : Pages) {h : H} {b : Bool} (start : port h = some b)
    (i : Nat) (live : i < size h) :
    view p h i = some (if (i-size p.previous)%2 = 0 then b else !b) := by
  induction i with
  | zero => simpa [view,atBeat] using start
  | succ i ih =>
    have work : port (atBeat p h i).work ≠ none :=
      fun e => by have := (first_silence ..).mp e; omega
    have prev : port (atBeat p h i).pages.previous = none ↔ size p.previous ≤ i := by
      rw [silent, (progress ..).2.1]; omega
    have remains : 1 < size (atBeat p h i).work := by rw [(progress ..).1]; omega
    specialize ih (by omega)
    unfold view at ih ⊢
    rw [atBeat,tick,if_neg work]
    by_cases a : size p.previous ≤ i
    · simp only [if_pos (prev.mpr a),spend_port _ remains,ih,Option.map_some]
      split <;> split <;> first | omega | rfl | simp
    · have act := mt prev.mp a
      simp only [if_neg act,turn_port,spend_port _ remains,ih,Option.map_some]
      rw [Nat.sub_eq_zero_of_le (by omega : i ≤ size p.previous),
        Nat.sub_eq_zero_of_le (by omega : i+1 ≤ size p.previous)]
      simp

def listenVia (c : Bool) (p : Pages) (h r : H) : Nat → H
  | 0 => r
  | i+1 => contact (listenVia c p h r i) ((view p h i).map (via c))

def send (c : Bool) (p : Pages) (h r : H) := listenVia c p h r (size h)

theorem direct (p : Pages) (h r : H) : send false p h r = hear p h r := by
  suffices e : ∀ i, listenVia false p h r i = listen p h r i from e _
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [listenVia,listen,ih]
    cases view p h i <;> rfl

/-- Effect of repeating the same sign. -/
def held (s : Bool) (z : Int) (i : Nat) : Int :=
  if i%2 = 0 then z else -(z + if s then 1 else -1)

/-- Departure from the held signal after k beats on an expired reference. -/
def swing (k : Nat) : Int := if k%2 = 0 then k else 1 - (k : Int)

def effectAt (s : Bool) (z : Int) (i r : Nat) : Int :=
  held s z i + if s then swing (i-r) else -swing (i-r)

private theorem step (s : Bool) (z : Int) (i r : Nat) :
    -(effectAt s z i r + value (single (if (i-r)%2 = 0 then s else !s))) =
      effectAt s z (i+1) r := by
  have pos : value (single true) = 1 := rfl
  have neg : value (single false) = -1 := rfl
  have next : held s z (i+1) = -(held s z i + if s then 1 else -1) := by
    unfold held; split <;> split <;> omega
  have offset : swing (i+1-r) = (if (i-r)%2 = 0 then 0 else 2) - swing (i-r) := by
    unfold swing; repeat' first | omega | split
  unfold effectAt
  rw [next,offset]
  cases s <;> by_cases eq : (i-r)%2 = 0 <;> simp [eq,pos,neg] <;> omega

theorem transmitted (c : Bool) (p : Pages) {h : H} {b : Bool}
    (start : port h = some b) (r : H) (i : Nat) (le : i ≤ size h) :
    outside (listenVia c p h r i) =
      effectAt (via c b) (outside r) i (size p.previous) := by
  induction i with
  | zero => simp [listenVia,effectAt,held,swing]
  | succ i ih =>
    rw [listenVia,signal p start i (by omega),Option.map_some,contact.eq_def]
    have e : via c (if (i-size p.previous)%2 = 0 then b else !b) =
        if (i-size p.previous)%2 = 0 then via c b else !(via c b) := by
      split <;> cases c <;> rfl
    rw [e,inject_outside,ih (by omega)]
    exact step _ _ _ _

theorem sent (c : Bool) (p : Pages) {h : H} {b : Bool}
    (start : port h = some b) (r : H) :
    outside (send c p h r) =
      effectAt (via c b) (outside r) (size h) (size p.previous) :=
  transmitted c p start r _ (Nat.le_refl _)

theorem held_when {i r : Nat} (bound : i ≤ r + 1) (s : Bool) (z : Int) :
    effectAt s z i r = held s z i := by
  have e : swing (i-r) = 0 := by unfold swing; split <;> omega
  simp [effectAt,e]

end Organizing.Ports.Drafts.Feedback
