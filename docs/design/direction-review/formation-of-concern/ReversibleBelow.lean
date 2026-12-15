import DuplicateProduction

/-! Hidden detail can change even though the same material remains
present. Both laws are permutations for each fixed pair. Only the
product can change. The other inputs and enabling condition are kept. -/
set_option autoImplicit false
namespace Concern.Arrangements.Below
open Composite Finset
variable {G : Type*} [Group G] [DecidableEq G]

abbrev Board (G : Type*) := State G × State G

def visible (s : Board G) : State G := s.1 ∪ s.2

def start (s : State G) : Board G := (∅,s)

/-- A common default two-cycle, a second two-cycle or a four-cycle.
The first bit alone distinguishes the two modes of first production. -/
def move (long special : Bool) (z : G) (s : Board G) : Board G :=
  if special then
    (Composite.flip z s.1, if long ∧ z ∈ s.1 then Composite.flip z s.2 else s.2)
  else (s.1,Composite.flip z s.2)

omit [Group G] in
theorem fourth (l k : Bool) (z : G) (s : Board G) :
    move l k z (move l k z (move l k z (move l k z s))) = s := by
  cases l <;> cases k <;> by_cases h : z ∈ s.1 <;> simp [move,h]

omit [Group G] in
theorem alters (l k : Bool) (z : G) (s : Board G) : move l k z s ≠ s := by
  have sw (t : State G) : Composite.flip z t ≠ t := by
    intro h
    have e := target t z
    rw [h] at e
    tauto
  intro same
  cases k
  · exact sw s.2 (congrArg Prod.snd same)
  · exact sw s.1 (congrArg Prod.fst same)

omit [Group G] in
theorem localOnly (l k : Bool) (z : G) (s : Board G) (x : G) (ne : x ≠ z) :
    (x ∈ (move l k z s).1 ↔ x ∈ s.1) ∧ (x ∈ (move l k z s).2 ↔ x ∈ s.2) := by
  cases k <;> by_cases h : l ∧ z ∈ s.1 <;> simp [move,h,other _ ne]

omit [Group G] in
theorem otherRead (l k : Bool) (z : G) (s : Board G) (x : G) (ne : x ≠ z) :
    x ∈ visible (move l k z s) ↔ x ∈ visible s := by
  obtain ⟨a,b⟩ := localOnly l k z s x ne
  simp only [visible,mem_union,a,b]

omit [Group G] in
theorem first (l k : Bool) (z : G) (s : Board G) (absent : z ∉ visible s) :
    visible (move l k z s) = insert z (visible s) := by
  have a : z ∉ s.1 := fun h => absent (mem_union_left _ h)
  have b : z ∉ s.2 := fun h => absent (mem_union_right _ h)
  ext x
  by_cases e : x = z
  · subst x; cases k <;> simp [move,visible,a,b]
  · simp only [mem_insert,otherRead l k z s _ e,e,false_or]

def effect (mask : Call G → Bool) (long : Bool) (p : Call G) (s : Board G) :=
  if enabled (visible s) p.1 p.2 then move long (mask p) (p.1*p.2) s else s

theorem staysEnabled (mask : Call G → Bool) (l : Bool) (p : Call G) (s : Board G)
    (yes : enabled (visible s) p.1 p.2) :
    enabled (visible (effect mask l p s)) p.1 p.2 := by
  rw [effect,if_pos yes]
  obtain ⟨a,b⟩ := different yes.2.2
  exact ⟨(otherRead _ _ _ _ _ a).mpr yes.1,(otherRead _ _ _ _ _ b).mpr yes.2.1,yes.2.2⟩

theorem four (mask : Call G → Bool) (l : Bool) (p : Call G) (s : Board G) :
    let F := effect mask l p
    F (F (F (F s))) = s := by
  by_cases yes : enabled (visible s) p.1 p.2
  · have one := staysEnabled mask l p _ yes
    have two := staysEnabled mask l p _ one
    have three := staysEnabled mask l p _ two
    dsimp only
    rw [effect, if_pos three,effect, if_pos two,effect,if_pos one,effect,if_pos yes,fourth]
  · simp [effect,yes]

theorem reversible (mask : Call G → Bool) (l : Bool) (p : Call G) :
    Function.Bijective (effect mask l p) := by
  let F := effect mask l p
  constructor
  · intro s t eq
    exact (four mask l p s).symm.trans
      ((congrArg (fun z => F (F (F z))) eq).trans (four mask l p t))
  · exact fun s => ⟨F (F (F s)), four mask l p s⟩

theorem genuineHit (mask : Call G → Bool) (l : Bool) (p : Call G) (s : Board G)
    (yes : enabled (visible s) p.1 p.2) :
    effect mask l p s ≠ s ∧
    (∀ x, x ≠ p.1*p.2 → (x ∈ visible (effect mask l p s) ↔ x ∈ visible s)) ∧
    (p.1*p.2 ∉ visible s → visible (effect mask l p s) = insert (p.1*p.2) (visible s)) := by
  rw [effect,if_pos yes]
  exact ⟨alters _ _ _ _,otherRead _ _ _ _,first _ _ _ _⟩

def scenes (mask : Call G → Bool) (l : Bool) (s : Board G) :
    Script G → List (Board G)
  | [] => []
  | p::ps => let t := effect mask l p s; t :: scenes mask l t ps

def last (mask : Call G → Bool) (l : Bool) :=
  follow (fun (s : Board G) p => effect mask l p s)

end Concern.Arrangements.Below
