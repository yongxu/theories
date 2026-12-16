import PortDelivery

/-! A reversible update has two paths and perfect cancellation in every
background. Local erasures alone add no links, yet enable exact delivery. -/
namespace Relay.TwoPaths
inductive Site | a | b | c | d
open Site
abbrev State := Site → Bool
def S : Survey State Site Bool := ⟨fun x i => x i⟩

def port (i : Site) : Port S where
  site := i
  holds b r := r = b
  possible b := ⟨fun _ => b,rfl⟩
  distinct _ h g := Bool.false_ne_true (h.symm.trans g)

def step (x : State) : State
  | a => x a
  | b => x b ^^ x a
  | c => x c ^^ x b ^^ x d
  | d => x d ^^ x a

theorem undo (x : State) : step (step x) = x := by
  funext j
  cases j <;> simp only [step] <;>
    cases x a <;> cases x b <;> cases x c <;> cases x d <;> rfl

def bare : Lab State := fun f => f = id ∨ f = step
def Local (f : State → State) := ∀ x y i, x i = y i → f x i = f y i
def enabled : Lab State := fun f => bare f ∨ Local f

theorem same_links (i j : Site) : S.Direct bare i j ↔ S.Direct enabled i j := by
  constructor
  · rintro ⟨f,p,q⟩
    exact ⟨f,.inl p,q⟩
  · rintro ⟨f,p,x,y,edit,h⟩
    rcases p with t|t
    · exact ⟨f,t,x,y,edit,h⟩
    by_cases eq : j = i
    · subst j
      exact ⟨id,.inl rfl,x,y,edit,edit.1⟩
    · exact (h (t _ _ _ (edit.2 _ eq))).elim

def blank : State := fun _ => false
def source : State | a => true | _ => false
def middle : State | b => true | _ => false

theorem route : S.Via bare 2 a c := by
  have u : S.Edit a blank source := by
    refine ⟨Bool.false_ne_true,?_⟩
    intro i n; cases i <;> first | rfl | contradiction
  have v : S.Edit b blank middle := by
    refine ⟨Bool.false_ne_true,?_⟩
    intro i n; cases i <;> first | rfl | contradiction
  exact .next (j := b) (.next (.stay _) ⟨step,.inr rfl,blank,source,u,Bool.false_ne_true⟩)
    ⟨step,.inr rfl,blank,middle,v,Bool.false_ne_true⟩

theorem only_two {n : Nat} {f : State → State} (p : Run bare n f) : bare f := by
  induction p with
  | empty => exact .inl rfl
  | rest _ ih => exact ih
  | next _ op ih =>
    rcases op with rfl|rfl
    · exact ih
    rcases ih with rfl|rfl
    · exact .inr rfl
    · exact .inl (funext undo)

theorem blocked (n : Nat) : ¬ Delivers bare n (port a) (port c) := by
  rintro ⟨f,p,q⟩
  have h : f source c = true := q true source rfl
  rcases only_two p with rfl|rfl <;> exact Bool.false_ne_true h

def clear (x : State) : State | a => x a | _ => false
def mask (x : State) : State | d => false | i => x i

theorem delivers : Delivers enabled 4 (port a) (port c) := by
  have r : enabled clear := by
    right; intro x y i e
    cases i <;> first | rfl | exact e
  have m : enabled mask := by
    right; intro x y i e
    cases i <;> first | rfl | exact e
  have s : enabled step := .inl (.inr rfl)
  refine ⟨_,Run.next (Run.next (Run.next (Run.single r) s) m) s,?_⟩
  intro t x h
  change step (mask (step (clear x))) c = t
  change x a = t at h
  simp [step,mask,clear,h]

end Relay.TwoPaths
