import LocalReadings
import LastSignal

/-! The relational hypotheses are conclusions of the pulse computation.
No Hub, cardinality, initial partition or bound on the other rows. -/
namespace Division.Return

def contacts (I K : Type) [DecidableEq I] [Fintype K] :
    FreshRelay.System (Stock I K) I where
  act s i j t := React s i j t ∧ t ≠ s
  off s i j := i ≠ j ∧ gain (s i) (s j) = 0
  symm h := ⟨h.1.symm,(swap _ _).trans h.2⟩
  live h z := h.1.ready.on.2 z.2

variable {I K : Type} [DecidableEq I] [Fintype K] {s t : Stock I K} {i j a : I}

abbrev Pulse (I K : Type) [DecidableEq I] [Fintype K] := FreshRelay.Event (contacts I K)

theorem ends (h : (contacts I K).act s i j t) :
    1 < size (s i) ∧ size (s j) = 1 ∧ size (t j) = size (s i) := by
  obtain ⟨r,u,rfl⟩ := react_iff.mp h.1
  have ne : size (s i) ≠ 1 := fun z => h.2 (still r z)
  have p := positive r.on.rev.2
  have one := u.resolve_left ne
  obtain ⟨_,b,_,c⟩ := restored r
  exact ⟨by omega,one,by omega⟩

theorem can_iff : (contacts I K).can s i j ↔
    i ≠ j ∧ 1 < size (s i) ∧ size (s j) = 1 ∧ gain (s i) (s j) = 1 := by
  constructor
  · rintro ⟨t,r⟩
    exact ⟨r.1.ready.1,(ends r).1,(ends r).2.1,r.1.ready.2.1⟩
  · rintro ⟨ne,l,o,g⟩
    have r : Ready s i j := ⟨ne,g,fit o g⟩
    refine ⟨_,react_iff.mpr ⟨r,Or.inr o,rfl⟩,?_⟩
    intro e
    have a := (restored r).2.1
    rw [e] at a
    exact l.ne a.symm

theorem reverse_act (h : (contacts I K).act s i j t) : (contacts I K).act t j i s :=
  ⟨h.1.reverse h.2,Ne.symm h.2⟩

/-- For every third site, even one already coupled to both parties,
the two measured gains have the same sum after the interaction. -/
def pulseMeter (I K : Type) [DecidableEq I] [Fintype K] :
    FreshRelay.Meter (contacts I K) ℤ where
  zero := 0
  add := (· + ·)
  left := zero_add
  right := add_zero
  turn := Neg.neg
  quiet := neg_zero
  read s i j := gain (s i) (s j)
  send s i := 1 < size (s i)
  accept s i := size (s i) = 1
  passes d := d = 1
  apart := Iff.rfl
  test := can_iff
  pair := by
    intro s i j t h
    have rev := (reverse_act h).1.ready
    exact ⟨(ends (reverse_act h)).1,(ends (reverse_act h)).2.1,rev.2.1.trans h.1.ready.2.1.symm⟩
  outside := by
    intro s i j t a h d b
    obtain ⟨x,y⟩ := returns (ends h).2.1 h.1.ready.2.1
    rw [(react_iff.mp h.1).2.2,outside _ d.symm b.symm,source,target _ h.1.ready.1,
      x,y,scale_gain,shift_gain]
    exact ⟨Iff.rfl,by ring,by ring⟩

theorem relay_laws : FreshRelay.Laws (contacts I K) := (pulseMeter I K).laws

theorem opens_iff (e : Pulse I K) (a : I) :
    FreshRelay.Opens e a ↔ New e.before e.after e.dst a := by
  constructor
  · rintro ⟨o,h⟩
    exact ⟨fun p => p.2 o.2,h⟩
  · rintro ⟨off,t,r,ne⟩
    exact ⟨⟨r.ready.1,by by_contra g; exact off ⟨r.ready.1,g⟩⟩,t,r,ne⟩

/-- Before the first transfer, can the sender act on a unit site
outside the receiver's contact? Exactly this determines all lengths. -/
theorem unlimited (e : Pulse I K) :
    FreshRelay.Endless e ↔ ∃ a, e.dst ≠ a ∧ gain (e.before e.dst) (e.before a) = 0 ∧
      size (e.before a) = 1 ∧ gain (e.before e.src) (e.before a) = 1 := by
  rw [FreshRelay.endless_iff relay_laws]
  constructor
  · rintro ⟨a,o,k⟩
    exact ⟨a,o.1,o.2,(can_iff.mp k).2.2⟩
  · rintro ⟨a,ne,z,o,g⟩
    have d : e.src ≠ a := by
      rintro rfl
      exact e.real.1.ready.on.rev.2 z
    exact ⟨a,⟨ne,z⟩,can_iff.mpr ⟨d,(ends e.real).1,o,g⟩⟩

end Division.Return
