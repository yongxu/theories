import OneLinkAway

/-! A severed edge can deliver a pulse to a particular existing
neighbor. The comparison uses only its two old ends and the neighbor
on the deferred link. The eventual product of the recipients is not
an input. All edges to the departing party disappear. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {p : H}

def twiceAt (d : Bool) (k u : H) := child (place d (child (place d u k)) k)

omit [DecidableEq H] in
theorem separates (d : Bool) (k : H) {p q : H} :
    twiceAt d k p = twiceAt d k q ↔ p = q := by
  cases d <;> simp [twiceAt,place,child]

omit [DecidableEq H] in
/-- The relay k was on the same side in the loss of x and the birth
of j. It can select just the port to j on loss of u. -/
theorem born_twice {d : Bool} {k x j u : H}
    (a : child (place d u k) = x) (b : child (place d x k) = j) (p : H) :
    twiceAt d k p = j ↔ p = u := by
  have h : twiceAt d k u = j := by rw [twiceAt,a,b]
  rw [← h,separates]

def routes (s : Scene H) (p : H) := s.later.filter fun t =>
  t.1 ≠ p ∧ t.2.2 ≠ p ∧ place t.2.1 p t.2.2 ∈ s.cuts ∧ twiceAt t.2.1 t.2.2 p = t.1

/-- Locality at k. It is assumed that a peer can notice the severing
of its own edge, with p still identifiable at that event. -/
theorem sees_here (s : Scene H) (p : H) (t : Later H) :
    t ∈ routes s p ↔ t ∈ routes (view s {t.2.2}) p := by
  rcases t with ⟨c,d,k⟩
  cases d <;> simp [view,routes,place]

theorem concrete {t : Later H} (h : t ∈ routes s p) :
    t ∈ (remove s p).later ∧ place t.2.1 p t.2.2 ∈ s.cuts ∧
    twiceAt t.2.1 t.2.2 p = t.1 := by
  obtain ⟨k,a,b,c⟩ := mem_filter.mp h
  exact ⟨mem_filter.mpr ⟨k,a,b⟩,c⟩

theorem no_other_end {t : Later H} {s' : Scene H} {q : H}
    (a : t ∈ routes s p) (b : t ∈ routes s' q) : p = q :=
  (separates t.2.1 t.2.2).mp ((concrete a).2.2.trans (concrete b).2.2.symm)

/-- One bit is delivered per recipient. The packet contains no name.
Its route can itself be informative when the rule is known. -/
def receives (s : Scene H) (p : H) := (routes s p).image Prod.fst

def relay (s : Scene H) (bit : State H) :=
  s.calls.filter fun e => e.1 ∈ bit ∨ e.2 ∈ bit

theorem at_contact (s : Scene H) (bit : State H) (e : Call H) :
    e ∈ relay s bit ↔ e ∈ relay (view s (pair e)) (bit ∩ pair e) := by
  simp [relay,view,pair]

abbrev Marks (H : Type*) := Finset (Call H)

/-- A mark lives on an actual opportunity, not on the material name
of an absent participant. The only input to relay is delivered bits. -/
def sever (s : Scene H) (b : Marks H) (p : H) :=
  (b ∪ relay s (receives s p)).filter (fun e => ¬touches p e)

theorem arrival {e : Call H} :
    e ∈ sever s ∅ p ↔ e ∈ (remove s p).calls ∧
    ∃ t ∈ routes s p, touches t.1 e := by
  simp only [sever,empty_union,mem_filter,relay,receives,mem_image,remove,touches]
  constructor
  · rintro ⟨⟨h,⟨t,g,eq⟩|⟨t,g,eq⟩⟩,l⟩
    · exact ⟨⟨h,l⟩,t,g,.inl eq.symm⟩
    · exact ⟨⟨h,l⟩,t,g,.inr eq.symm⟩
  · rintro ⟨⟨h,l⟩,t,g,u|u⟩
    · exact ⟨⟨h,.inl ⟨t,g,u.symm⟩⟩,l⟩
    · exact ⟨⟨h,.inr ⟨t,g,u.symm⟩⟩,l⟩

end Composite.Ties
