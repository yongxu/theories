import PulseRelay

/-! Before the sender withdraws its write, let the receiver add its
own write to the same packet. A unit responder can test the remainder
without a candidate list or the identity of the earlier sender. -/
namespace Division.Return

variable {K : Type} [Fintype K] {x y z : Row K}

/-- The two tests use only the old push and sample. They ask for
a unit self-response and a positive unit increment from the packet. -/
def responds (p : Packet K) (z : Row K) :=
  inspect (push z (input K)) z = -1 ∧ inspect p z = p.y + 1

def remainder (x y : Row K) := push y (during x y)

theorem responds_iff (p : Packet K) (z : Row K) :
    responds p z ↔ size z = 1 ∧ gain p.w z = 1 := by
  have a : inspect (push z (input K)) z = gain z z :=
    congrArg Packet.y (trace z z).1
  rw [responds,a,size]
  change _ ∧ p.y + gain p.w z = _ ↔ _
  omega

theorem remaining (x y : Row K) :
    (remainder x y).w = total x y := by
  rw [remainder,(trace x y).1]
  rfl

/-- A unit row can see at most one component. If it could see the
old receiver at all, the two actual writes cancel on that component. -/
theorem silent (g : gain x y = 1) (uy : size y = 1) (uz : size z = 1)
    (linked : gain y z ≠ 0) : gain (total x y) z = 0 := by
  obtain ⟨k,m⟩ := witness linked
  have e := opposite uy g (left_ne_zero_of_mul m)
  have v : total x y k = 0 := by simpa [total,shift] using e
  unfold gain
  rw [Finset.sum_eq_zero]
  · rfl
  intro n _
  by_cases d : n = k
  · rw [d,v,zero_mul]
  rw [concentrated uz k (right_ne_zero_of_mul m) _ d,mul_zero]

theorem residual_test (g : gain x y = 1) (uy : size y = 1) :
    responds (remainder x y) z ↔ size z = 1 ∧ gain y z = 0 ∧ gain x z = 1 := by
  rw [responds_iff,remaining]
  constructor
  · rintro ⟨u,r⟩
    have o : gain y z = 0 := by
      by_contra h
      rw [silent g uy u h] at r
      contradiction
    rw [total,shift_gain,o] at r
    exact ⟨u,o,by omega⟩
  · rintro ⟨u,o,r⟩
    exact ⟨u,by rw [total,shift_gain,r,o]; decide⟩

variable {I : Type} [DecidableEq I]

def packetLeft (e : Pulse I K) := remainder (e.before e.src) (e.before e.dst)

theorem heard (e : Pulse I K) (a : I) :
    responds (packetLeft e) (e.after a) ↔ FreshRelay.Opens e a := by
  have r := e.real.1.ready
  obtain ⟨l,u,h⟩ := ends e.real
  have left : gain (total (e.before e.src) (e.before e.dst)) (e.after e.src) = 0 := by
    obtain ⟨_,⟨_,_,exit,_⟩,_⟩ := e.real.1
    rw [swap,← (payment r.on r.2.1).2]
    exact exit.transverse
  have away (d : e.src ≠ a) (b : e.dst ≠ a) : e.after a = e.before a := by
    rw [(react_iff.mp e.real.1).2.2,outside _ d.symm b.symm]
  constructor
  · intro p
    have q := (responds_iff _ _).mp p
    have b : e.dst ≠ a := by
      intro f
      rw [← f,h] at q
      exact l.ne q.1.symm
    have d : e.src ≠ a := by
      intro f
      rw [← f,packetLeft,remaining,left] at q
      exact absurd q.2 (by decide)
    rw [away d b,packetLeft,residual_test r.2.1 u] at p
    have o : (contacts I K).off e.before e.dst a := ⟨b,p.2.1⟩
    exact ⟨o,(relay_laws.carry e.real o).mp (can_iff.mpr ⟨d,l,p.1,p.2.2⟩)⟩
  · rintro ⟨o,c⟩
    have v := can_iff.mp ((relay_laws.carry e.real o).mpr c)
    rw [away v.1 o.1,packetLeft,residual_test r.2.1 u]
    exact ⟨v.2.2.1,o.2,v.2.2.2⟩

/-- Only the field matters. In particular a packet whose register
was cleared during preparation can be used with the same test. -/
theorem heard_with (e : Pulse I K) (a : I) {p : Packet K}
    (w : p.w = total (e.before e.src) (e.before e.dst)) :
    responds p (e.after a) ↔ New e.before e.after e.dst a := by
  rw [← opens_iff,← heard,responds_iff,responds_iff,packetLeft,remaining,w]

/-- The only inter-event test is a response to the physical packet.
Delivery of that packet and settlement among simultaneous responders
are separate assumptions. -/
def triggered (e f : Pulse I K) :=
  f.before = e.after ∧ f.src = e.dst ∧ responds (packetLeft e) (e.after f.dst)

theorem trigger_iff (e f : Pulse I K) : triggered e f ↔ FreshRelay.Follows e f := by
  rw [triggered,heard]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.1,h.2.1,h.opens⟩⟩

theorem triggered_forever (e : Pulse I K) :
    (∃ p : Nat → Pulse I K, p 0 = e ∧ ∀ n, triggered (p n) (p (n+1))) ↔ FreshRelay.Fork e := by
  rw [← FreshRelay.endless_iff relay_laws]
  simp only [FreshRelay.Endless,trigger_iff]

end Division.Return
