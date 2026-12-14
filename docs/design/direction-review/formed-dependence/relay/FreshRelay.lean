import Init

/-! A local test for indefinitely many successive openings. Neither
states nor sites need be finite. Steps may be nondeterministic. -/
namespace FreshRelay

structure System (S I : Type) where
  act : S → I → I → S → Prop
  off : S → I → I → Prop
  symm : ∀ {s i j}, off s i j → off s j i
  live : ∀ {s i j t}, act s i j t → ¬off s i j

variable {S I : Type} {C : System S I}

def System.can (C : System S I) (s : S) (i j : I) := ∃ t, C.act s i j t

structure Event (C : System S I) where
  before : S
  src : I
  dst : I
  after : S
  real : C.act before src dst after

/-- The third party was out of direct contact with the receiver.
The old source could have acted on that party **instead**. -/
def Fork (e : Event C) :=
  ∃ a, C.off e.before e.dst a ∧ C.can e.before e.src a

def Opens (e : Event C) (a : I) :=
  C.off e.before e.dst a ∧ C.can e.after e.dst a

def Follows (e f : Event C) :=
  f.before = e.after ∧ f.src = e.dst ∧ C.off e.before e.dst f.dst

def Endless (e : Event C) :=
  ∃ p : Nat → Event C, p 0 = e ∧ ∀ n, Follows (p n) (p (n+1))

/-- Only the ability to turn back is needed. Returning to the
original *state*, determinism and a designated third site are not. -/
structure Laws (C : System S I) : Prop where
  back : ∀ {s i j t}, C.act s i j t → C.can t j i
  lose : ∀ {s i j t a}, C.act s i j t → C.off s j a → C.off t i a
  carry : ∀ {s i j t a}, C.act s i j t → C.off s j a →
    (C.can s i a ↔ C.can t j a)

variable {e f : Event C} {a : I}

theorem Follows.opens (h : Follows e f) : Opens e f.dst :=
  ⟨h.2.2,f.after,by rw [← h.1,← h.2.1]; exact f.real⟩

theorem Opens.next (h : Opens e a) : ∃ f, Follows e f ∧ f.dst = a := by
  obtain ⟨o,t,r⟩ := h
  exact ⟨⟨_,_,_,_,r⟩,⟨rfl,rfl,o⟩,rfl⟩

theorem one_iff (L : Laws C) : (∃ f, Follows e f) ↔ Fork e := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f.dst,h.2.2,(L.carry e.real h.2.2).mpr h.opens.2⟩
  · rintro ⟨a,o,k⟩
    obtain ⟨f,h,_⟩ := Opens.next (e := e) ⟨o,(L.carry e.real o).mp k⟩
    exact ⟨f,h⟩

/-- Any actual next opening suffices. The old source witnesses a
fork for the next event, even if there were many possible receivers. -/
theorem Follows.fork (h : Follows e f) (L : Laws C) : Fork f := by
  refine ⟨e.src,?_,?_⟩
  · rw [h.1]
    exact C.symm (L.lose e.real h.2.2)
  · rw [h.1,h.2.1]
    exact L.back e.real

/-- A finite chain, including the length-zero chain at its start. -/
inductive Prefix (e : Event C) : Event C → Prop
  | start : Prefix e e
  | more {f g} : Prefix e f → Follows f g → Prefix e g

theorem Prefix.fork (h : Prefix e f) (L : Laws C) (k : Fork e) : Fork f := by
  cases h with
  | start => exact k
  | more _ a => exact a.fork L

/-- A path exists by choosing witnesses. This is not an internal
decision procedure for a physical process. -/
theorem endless_iff (L : Laws C) : Endless e ↔ Fork e := by
  constructor
  · rintro ⟨p,rfl,h⟩
    exact (one_iff L).mp ⟨_,h 0⟩
  · intro k
    let A := {z : Event C // Fork z}
    have can (x : A) : ∃ y : A, Follows x.val y.val := by
      obtain ⟨y,h⟩ := (one_iff L).mpr x.property
      exact ⟨⟨y,h.fork L⟩,h⟩
    let pick (x : A) := Classical.choose (can x)
    let p : Nat → A := Nat.rec ⟨e,k⟩ (fun _ x => pick x)
    exact ⟨fun n => (p n).val,rfl, fun n => Classical.choose_spec (can (p n))⟩

theorem extend_all (L : Laws C) :
    (∀ f, Prefix e f → Endless f) ↔ Fork e :=
  ⟨fun h => (endless_iff L).mp (h e .start),
   fun k _ h => (endless_iff L).mpr (h.fork L k)⟩

/-- Even after throwing away every history on which successful
continuation is impossible, one endpoint-only choice can still fail.
Here the exact state can be restored by reversing a step. -/
theorem blind (L : Laws C) (undo : ∀ {v i j t}, C.act v i j t → C.act t j i v)
    {s : S} {m : I} (out : ∃ e : Event C, e.before = s ∧ e.src = m ∧ Fork e) :
    ¬∃ a, ∀ (b : I) (t : S) (r : C.act s m b t),
      let rev : Event C := ⟨t,b,m,s,undo r⟩
      Endless rev → Opens rev a := by
  rintro ⟨a,h⟩
  have retrace {b t} (r : C.act s m b t) (k : ∃ c, C.off s b c ∧ C.can s m c) :
      Endless (⟨t,b,m,s,undo r⟩ : Event C) := by
    obtain ⟨c,o,d⟩ := k
    exact (endless_iff L).mpr ⟨c,L.lose r o,(L.carry r o).mp d⟩
  obtain ⟨⟨_,_,b,t,r⟩,rfl,rfl,k⟩ := out
  have ok := h b t r (retrace r k)
  obtain ⟨u,q⟩ := ok.2
  have alt := C.symm (L.lose (undo r) ok.1)
  have bad := h a u q (retrace q ⟨b,alt,t,r⟩)
  exact C.live (undo q) (C.symm bad.1)

end FreshRelay
