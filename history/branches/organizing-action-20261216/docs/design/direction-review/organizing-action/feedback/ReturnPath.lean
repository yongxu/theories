import Burden

/-! The last route stays connected during the listener's recovery.
Each live port may send its own fixed packet through that route.
The next job uses the resulting physical wire. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

/-- A packet from each live port before spending one beat. Silence
stops both activities. The index is a bound on the number of beats. -/
def feedback (F : Bank) (h m : H) : Nat → H
  | 0 => m
  | i+1 => match port h with
    | none => m
    | some b => feedback F (spend h) (receive m (F b)) i

def returned (F : Bank) (h m : H) := feedback F h m (size h)

def restDesk (t : Desk) : Desk := {t with ear := drain t.ear (size t.ear)}

theorem restored {s : Desk} {u v : H} (ready : Ready s (size u))
    (short : size v ≤ size u) (d : Nat) (a b : Bool) :
    Ready (restDesk (round d a b u v s)) (size u) := by
  have e := again ready short d a b
  refine ⟨e.1,e.2.1,?_⟩
  simp only [restDesk,← sign_none,← read_outside,silent,drain_size,Nat.sub_self]

theorem first_rest (h : H) (i : Nat) : port (drain h i) = none ↔ size h ≤ i := by
  rw [silent,drain_size]; omega

theorem incoming (m w : H) : (receive m w).length = m.length + w.length := by
  simp only [receive,length_after,List.length_map]

/-- Each pair of beats exposes each port exactly once in either order. -/
theorem recorded (F : Bank) (q : Nat) (h m : H) (live : 2*q ≤ size h) :
    (feedback F h m (2*q)).length = m.length + q*((F false).length + (F true).length) := by
  induction q generalizing h m with
  | zero => simp [feedback]
  | succ q ih =>
    have e : port h ≠ none := by unfold Ne; rw [silent]; omega
    obtain ⟨b,p⟩ : ∃ b, port h = some b := by
      cases g : port h with
      | none => exact False.elim (e g)
      | some b => exact ⟨b,rfl⟩
    have rest : 2*q ≤ size (spend (spend h)) := by rw [spend_size,spend_size]; omega
    rw [Nat.mul_succ,feedback,p]
    simp only [feedback,spend_port h (by omega),p,Option.map_some]
    rw [ih _ _ rest,incoming,incoming,Nat.succ_mul]
    cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega

/-- A packet can contain any events. At this interface its length
parity alone determines whether the route turns. -/
def asymmetric (F : Bank) : Bool := via (wire (F false)) (wire (F true))

theorem wire_append (h m : H) (k : Nat) (len : h.length = m.length + k) :
    wire h = via (decide (k%2 = 1)) (wire m) := by
  simp only [wire,via,decide_eq_true_eq]
  rw [Bool.eq_iff_iff]
  split <;> simp <;> omega

theorem parity (F : Bank) (q : Nat) :
    decide ((q*((F false).length + (F true).length))%2 = 1) =
      (asymmetric F && decide (q%2 = 1)) := by
  rw [Nat.mul_mod,Nat.add_mod]
  unfold asymmetric wire via
  rw [Bool.eq_iff_iff]
  rcases show q%2 = 0 ∨ q%2 = 1 by omega with x|x
  · simp [x]
  · simp [x]; split <;> omega

theorem wire_return (F : Bank) (h m : H) (e : size h % 2 = 0) :
    wire (returned F h m) =
      via (asymmetric F && decide (size h % 4 = 2)) (wire m) := by
  have eq := recorded F (size h / 2) h m (by omega)
  rw [show 2*(size h / 2) = size h by omega] at eq
  rw [returned,wire_append _ _ _ eq,parity,
    show size h / 2 % 2 = size h % 4 / 2 by omega]
  by_cases rem : size h % 4 = 2
  · simp [rem]
  · simp [show size h % 4 = 0 by omega]

/-- Minimal example. The positive port alone has a return connection. -/
def onePort (b : Bool) : H := if b then [single b] else []

theorem one_turns : asymmetric onePort = true := rfl

def bothPorts (b : Bool) : H := [single b]

theorem both_stay : asymmetric bothPorts = false := rfl

end Organizing.Ports.Drafts.Feedback
