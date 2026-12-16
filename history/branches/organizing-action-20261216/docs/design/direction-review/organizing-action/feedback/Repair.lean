import TwoCauses

/-! A common receiver can change how an encounter starts and how
its final work is delivered. It owes either zero or two corrections.
A positive return can reach the rule and a negative one the outlet. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

abbrev Wires := H × H
abbrev Bits := Bool × Bool

def packet (connected side b : Bool) : H :=
  if connected && decide (side = b) then [single b] else []

/-- Only one site can receive an event on any given beat. -/
theorem single_event (m : Bits) (b : Bool) :
    (packet m.1 true b).length + (packet m.2 false b).length ≤ 1 := by
  cases m.1 <;> cases m.2 <;> cases b <;> decide

def feed (m : Bits) (h : H) (s : Wires) : Nat → H × Wires
  | 0 => (h,s)
  | i+1 => match port h with
    | none => (h,s)
    | some b => feed m (spend h)
        (receive s.1 (packet m.1 true b),receive s.2 (packet m.2 false b)) i

theorem fed (m : Bits) (h : H) (s : Wires) (i : Nat) (le : i ≤ size h) :
    feed m h s i = (drain h i,feedback (packet m.1 true) h s.1 i,
      feedback (packet m.2 false) h s.2 i) := by
  induction i generalizing h s with
  | zero => rfl
  | succ i ih =>
    obtain ⟨b,a⟩ := start_sign h
    rw [feed,feedback,feedback,drain_succ,a (by omega)]
    exact ih _ _ (by rw [spend_size]; omega)

def charge (s : Wires) := s.1.length + s.2.length
def weight (m : Bits) := m.1.toNat + m.2.toNat

theorem received (on side : Bool) (h r : H) (loss : Bool)
    (amount : size h = if loss then 2 else 0) :
    let t := returned (packet on side) h r
    t.length = r.length+(on && loss).toNat ∧ wire t = via (on && loss) (wire r) := by
  cases loss with
  | false =>
    simp only [returned,amount]
    exact ⟨by cases on <;> rfl,by cases on <;> rfl⟩
  | true =>
    have e := recorded (packet on side) 1 h r (by simp [amount])
    have len : (returned (packet on side) h r).length = r.length+(on && true).toNat := by
      rw [returned,show size h = 2*1 from amount,e]
      cases on <;> cases side <;> simp [packet]
    refine ⟨len,?_⟩
    rw [wire_append _ _ _ len]
    cases on <;> rfl

/-- The first coordinate is a discrepancy in the proposal rule.
The second is a discrepancy between two delivery wires. -/
def mismatch (s : Wires) (phase fault : Bool) : Bits :=
  (via (wire s.1) phase,via (wire s.2) fault)

def loss (probes : Bool) (z : Bits) := via z.2 (probes && z.1)

def shift (m : Bits) (y : Bool) (z : Bits) : Bits :=
  (via (m.1 && y) z.1,via (m.2 && y) z.2)

def adjust (probes : Bool) (m z : Bits) := shift m (loss probes z) z

variable {w : Work}

def deliver (x : Encounter w) (fault : Bool) (s : Wires) :=
  x.finish s.1 (via (wire s.2) fault)

def resume (x : Encounter w) (fault : Bool) (s : Wires) (m : Bits) :=
  let t := deliver x fault s
  let p := feed m t.ear s (size t.ear)
  ({t with ear := p.1},p.2)

theorem bill (x : Encounter w) (fault : Bool) (s : Wires) (wide : 2 ≤ count w) :
    size (deliver x fault s).ear = if loss x.probes (mismatch s x.initial fault) then 2 else 0 :=
  x.cost _ _ wide

theorem reuse (x : Encounter w) (fault : Bool) (s : Wires) (m : Bits) :
    Ready (resume x fault s m).1 (size w.u) ∧
    (resume x fault s m).1.extra = x.q.desk.extra := by
  dsimp only [resume]
  rw [fed _ _ _ _ (Nat.le_refl _)]
  exact ⟨x.closed _ _,(x.pages _ _).2.2⟩

/-- An equation on the physical histories, including every return
event. The two mismatch bits are never inputs to the update. -/
theorem learns (x : Encounter w) (fault : Bool) (s : Wires) (m : Bits)
    (wide : 2 ≤ count w) :
    let t := (resume x fault s m).2
    let z := mismatch s x.initial fault
    mismatch t x.initial fault = adjust x.probes m z ∧
    charge t = charge s + if loss x.probes z then weight m else 0 := by
  let h := (deliver x fault s).ear
  let y := loss x.probes (mismatch s x.initial fault)
  have first := received m.1 true h s.1 y (bill x fault s wide)
  have second := received m.2 false h s.2 y (bill x fault s wide)
  dsimp only [resume]
  rw [fed _ _ _ _ (Nat.le_refl _)]
  let t := (returned (packet m.1 true) h s.1,returned (packet m.2 false) h s.2)
  change mismatch t x.initial fault = shift m y (mismatch s x.initial fault) ∧
    charge t = charge s + if y then weight m else 0
  constructor
  · dsimp only [mismatch,t,shift]
    rw [first.2,second.2,composition,composition]
  · dsimp only [charge,t]
    rw [first.1,second.1]
    cases y <;> simp [weight] <;> omega

end Organizing.Ports.Drafts.Feedback.Arrival.Repair
