import FreshRelay

/-! A sufficient route to the three relational laws through local
readings. The operation on readings only needs a two-sided identity.
The hypotheses concern a single use, never a path or a fresh choice. -/
namespace FreshRelay

variable {S I D : Type} {C : System S I}

structure Meter (C : System S I) (D : Type) where
  zero : D
  add : D → D → D
  left : ∀ d, add zero d = d
  right : ∀ d, add d zero = d
  turn : D → D
  quiet : turn zero = zero
  read : S → I → I → D
  send : S → I → Prop
  accept : S → I → Prop
  passes : D → Prop
  apart : ∀ {s i j}, C.off s i j ↔ i ≠ j ∧ read s i j = zero
  test : ∀ {s i j}, C.can s i j ↔
    i ≠ j ∧ send s i ∧ accept s j ∧ passes (read s i j)
  pair : ∀ {s i j t}, C.act s i j t →
    send t j ∧ accept t i ∧ read t j i = read s i j
  outside : ∀ {s i j t a}, C.act s i j t → i ≠ a → j ≠ a →
    (accept s a ↔ accept t a) ∧ read t i a = turn (read s j a) ∧
    add (read t i a) (read t j a) = add (read s i a) (read s j a)

theorem Meter.laws (m : Meter C D) : Laws C := by
  have third {s i j t a} (h : C.act s i j t) (o : C.off s j a) :
      i ≠ a ∧ j ≠ a ∧ (m.accept s a ↔ m.accept t a) ∧
      m.read t i a = m.zero ∧ m.read t j a = m.read s i a := by
    have d : i ≠ a := by rintro rfl; exact C.live h (C.symm o)
    obtain ⟨ne,z⟩ := m.apart.mp o
    obtain ⟨k,v,b⟩ := m.outside h d ne
    rw [z,m.quiet] at v
    rw [z,v,m.left,m.right] at b
    exact ⟨d,ne,k,v,b⟩
  constructor
  · intro s i j t h
    obtain ⟨ne,_,_,p⟩ := m.test.mp ⟨t,h⟩
    obtain ⟨x,y,r⟩ := m.pair h
    exact m.test.mpr ⟨ne.symm,x,y,by rwa [r]⟩
  · intro s i j t a h o
    obtain ⟨ne,_,_,v,_⟩ := third h o
    exact m.apart.mpr ⟨ne,v⟩
  · intro s i j t a h o
    obtain ⟨d,n,k,_,b⟩ := third h o
    have x := (m.test.mp ⟨t,h⟩).2.1
    have y := (m.pair h).1
    rw [m.test,m.test,b,← k]
    exact ⟨fun q => ⟨n,y,q.2.2⟩,fun q => ⟨d,x,q.2.2⟩⟩

end FreshRelay
