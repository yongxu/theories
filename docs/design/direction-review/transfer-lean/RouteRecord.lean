import GoalLanguage

/-!
# Which records really were collected along a single route?

A move records an actual transition, the alternatives certified as
available at that step, and explicit exclusions among those alternatives.
It may record no exclusion. Calling a transition a choice is a substantive
assumption about the situation. The relation alone does not imply it.
The most recent move is at the head of the list.
-/
set_option autoImplicit false
namespace RouteRecord

open Intrinsic Intrinsic.System EvidenceClosure GoalLanguage

universe u v

structure Move (S : Type u) where
  source : S
  chosen : S
  exposed : S → Prop
  rejected : S → Prop

variable {S : Type u} {G : Type v} {D : System S}
    {ok : G → Prop} {get : S → G → Prop} {g : G} {a z x y : S}
    {l : List (Move S)} {m : Move S}

def Physical (D : System S) (m : Move S) :=
  D.step m.source m.chosen ∧ (∀ x, m.exposed x → D.step m.source x) ∧
    ∀ x, m.rejected x → m.exposed x

inductive Along (D : System S) (a : S) : List (Move S) → S → Prop where
  | start : Along D a [] a
  | next {ms : List (Move S)} {c : Move S} :
      Along D a ms c.source → Physical D c → Along D a (c :: ms) c.chosen

def yes (l : List (Move S)) (x y : S) := ∃ m ∈ l, m.chosen = x ∧ m.exposed y
def no (l : List (Move S)) (y x : S) := ∃ m ∈ l, m.chosen = x ∧ m.rejected y
def excluded (l : List (Move S)) (y : S) := ∃ x, no l y x

/-- A target attainable from a later state was already possible
from a predecessor. This is about possibility, not present ability. -/
def Earlier (D : System S) (get : S → G → Prop) :=
  ∀ ⦃x y⦄, D.Reach x y → ∀ g, get y g → get x g

def Exposes (get : S → G → Prop) (m : Move S) (g : G) :=
  get m.source g → get m.chosen g ∨ ∃ y, m.exposed y ∧ get y g

def Adequate (ok : G → Prop) (get : S → G → Prop) (l : List (Move S)) :=
  ∀ m ∈ l, ∀ g, ok g → Exposes get m g

def Admits (ok : G → Prop) (get : S → G → Prop) (l : List (Move S)) :=
  Fits ok get (yes l) (no l)

theorem reached (run : Along D a l z) : D.Reach a z := by
  induction run with
  | start => exact .refl _
  | next _ p ih => exact ih.tail p.1

theorem position (run : Along D a l z) (mem : m ∈ l) :
    Physical D m ∧ D.Reach a m.source ∧ D.Reach m.chosen z := by
  induction run with
  | start => cases mem
  | next old p ih =>
    cases mem with
    | head => exact ⟨p,reached old,.refl _⟩
    | tail _ k =>
      obtain ⟨v,b,c⟩ := ih k
      exact ⟨v,b,c.tail p.1⟩

theorem endpoints (run : Along D a l z) (n : no l x y) :
    D.Reach a x ∧ D.Reach y z := by
  obtain ⟨m,h,rfl,bad⟩ := n
  obtain ⟨p,r,s⟩ := position run h
  exact ⟨r.tail (p.2.1 _ (p.2.2 _ bad)),s⟩

theorem admitsEnd (past : Earlier D get) (run : Along D a l z) (valid : ok g)
    (keep : get a g → get z g) : Eligible ok get (yes l) g := by
  refine ⟨valid,?_⟩
  rintro x y ⟨m,h,rfl,alt⟩ hit
  obtain ⟨v,r,s⟩ := position run h
  exact past s g (keep (past (r.tail (v.2.1 y alt)) g hit))

/-- When a loss could have gone unnoticed at a single step, no earlier
or later comparison on this very route can make up for the omission. -/
theorem missed (past : Earlier D get) (run : Along D a l z) (valid : ok g)
    (mem : m ∈ l) (hidden : ¬ Exposes get m g) :
    get a g ∧ ¬ get z g ∧ Eligible ok get (yes l) g := by
  induction run with
  | start => cases mem
  | @next ms c old v ih =>
    cases mem with
    | head =>
      have hit : get m.source g := Classical.byContradiction fun n =>
        hidden fun h => (n h).elim
      refine ⟨past (reached old) g hit,fun h => hidden fun _ => .inl h,valid,?_⟩
      rintro x y ⟨d,k,rfl,alt⟩ hy
      cases k with
      | head => exact (hidden fun _ => .inr ⟨y,alt,hy⟩).elim
      | tail _ r => exact past (position old r).2.2 g hit
    | tail _ e =>
      obtain ⟨ha,miss,okOld⟩ := ih e
      refine ⟨ha,fun h => miss (past (.ofStep v.1) g h),valid,?_⟩
      rintro x y ⟨d,k,rfl,alt⟩ hy
      cases k with
      | head => exact (miss (past (.ofStep (v.2.1 y alt)) g hy)).elim
      | tail _ r => exact okOld.2 _ y ⟨d,r,rfl,alt⟩ hy

theorem carry (run : Along D a l z) (seen : Adequate ok get l)
    (good : Eligible ok get (yes l) g) : get a g → get z g := by
  induction run with
  | start => exact fun h => h
  | @next ms c _ _ ih =>
    intro start
    have here := ih (fun d k => seen d (.tail _ k))
      ⟨good.1,fun x y ⟨d,k,e,o⟩ => good.2 x y ⟨d,.tail _ k,e,o⟩⟩ start
    exact (seen c (.head _) g good.1 here).elim (fun h => h)
      fun ⟨y,o,h⟩ => good.2 _ y ⟨c,.head _,rfl,o⟩ h

theorem endpointsIff (past : Earlier D get) (run : Along D a l z) :
    Adequate ok get l ↔
      ∀ g, Eligible ok get (yes l) g ↔ ok g ∧ (get a g → get z g) := by
  constructor
  · exact fun seen _ => ⟨fun h => ⟨h.1,carry run seen h⟩,fun h => admitsEnd past run h.1 h.2⟩
  · intro all m h g v
    apply Classical.byContradiction
    intro n
    obtain ⟨hit,miss,good⟩ := missed past run v h n
    exact miss (((all g).mp good).2 hit)

/-- A fixed family explains this entire history exactly when it loses
none of its initially realizable goals and the final state still has
an advantage over each explicitly excluded alternative. -/
theorem familyIff (past : Earlier D get) (run : Along D a l z)
    (seen : Adequate ok get l) (f : G → Prop) :
    Explains ok get (yes l) (no l) f ↔
      (∀ g, f g → ok g) ∧ Preserves get f z a ∧
      ∀ u, excluded l u → ¬ Preserves get f u z := by
  constructor
  · rintro ⟨valid,pos,neg⟩
    have keep : Preserves get f z a := fun g m =>
      carry run seen ⟨valid g m,fun x y e => pos x y e g m⟩
    refine ⟨valid,keep,?_⟩
    rintro u ⟨x,n⟩ cover
    obtain ⟨c,k,rfl,refused⟩ := n
    obtain ⟨p,b,_⟩ := position run k
    exact neg u c.chosen ⟨c,k,rfl,refused⟩ fun g m hit =>
      cover g m (keep g m (past (b.tail p.1) g hit))
  · rintro ⟨valid,keep,deny⟩
    refine ⟨valid,fun x y e g m => (admitsEnd past run (valid g m) (keep g m)).2 x y e,?_⟩
    intro u x n h
    exact deny u ⟨x,n⟩ fun g m hit => h g m (past (endpoints run n).2 g hit)

theorem fitsIff (past : Earlier D get) (run : Along D a l z) (seen : Adequate ok get l) :
    Admits ok get l ↔ ∀ u, excluded l u → ∃ g, ok g ∧ get z g ∧ ¬ get u g := by
  constructor
  · rintro ⟨f,explains⟩ u ex
    obtain ⟨valid,_,deny⟩ := (familyIff past run seen f).mp explains
    exact Classical.byContradiction fun no =>
      deny u ex fun g mem hit => Classical.byContradiction fun miss =>
        no ⟨g,valid g mem,hit,miss⟩
  · intro each
    let f := fun g => ok g ∧ get z g
    refine ⟨f,(familyIff past run seen f).mpr
      ⟨fun _ h => h.1,fun _ h _ => h.2,?_⟩⟩
    intro u ex cover
    obtain ⟨g,v,hit,miss⟩ := each u ex
    exact miss (cover g ⟨v,hit⟩ hit)

#print axioms reached
#print axioms position
#print axioms endpoints
#print axioms admitsEnd
#print axioms missed
#print axioms carry
#print axioms endpointsIff
#print axioms familyIff
#print axioms fitsIff

end RouteRecord
