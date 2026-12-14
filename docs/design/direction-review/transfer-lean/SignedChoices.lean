import Coverage

/-!
# From verified menus to signed comparisons

An option X can name an occurrence, e.g. (situation, action). A token
can carry a different outcome relation from another occurrence of the
same action. Only explicit exclusions count against maximality.
-/
set_option autoImplicit false
namespace SignedChoices

open EvidenceClosure

universe u v w z
variable {I : Type u} {X : Type v} {G : Type w} {Z : Type z}
  (offered picked rejected : I → X → Prop)

def positive (x y : X) := ∃ i, picked i x ∧ offered i y
def negative (x y : X) := ∃ i, rejected i x ∧ picked i y

/-- No response is required at a silent observation unless a negative
judgment there is to be used. -/
def Anchored :=
  (∀ i x, picked i x → offered i x) ∧
  (∀ i x, rejected i x → ∃ y, picked i y)

def Agrees (r : X → X → Prop) :=
  (∀ i x, picked i x → ∀ y, offered i y → r x y) ∧
  (∀ i x, rejected i x → ¬ ∀ y, offered i y → r x y)

theorem signs (known : Anchored offered picked rejected)
    {r : X → X → Prop} (chain : ∀ a b c, r a b → r b c → r a c) :
    Agrees offered picked rejected r ↔
      (∀ a b, positive offered picked a b → r a b) ∧
      (∀ a b, negative picked rejected a b → ¬ r a b) := by
  constructor
  · rintro ⟨best,notBest⟩
    exact ⟨fun a b ⟨i,p,o⟩ => best i a p b o,
      fun a b ⟨i,n,p⟩ h => notBest i a n fun c o => chain _ _ _ h (best i b p c o)⟩
  · rintro ⟨yes,no⟩
    refine ⟨fun i x p y o => yes x y ⟨i,p,o⟩,?_⟩
    intro i x n all
    obtain ⟨y,m⟩ := known.2 i x n
    exact no x y ⟨i,n,m⟩ (all y (known.1 i y m))

def ByEnds (ok : G → Prop) (get : X → G → Prop) :=
  ∃ f, (∀ g, f g → ok g) ∧ Agrees offered picked rejected (Preserves get f)

theorem byEndsIff (known : Anchored offered picked rejected)
    (ok : G → Prop) (get : X → G → Prop) :
    ByEnds offered picked rejected ok get ↔
      Fits ok get (positive offered picked) (negative picked rejected) := by
  have h (f : G → Prop) := signs offered picked rejected known
    (r := Preserves get f) (fun _ _ _ h k g m v => h g m (k g m v))
  exact ⟨fun ⟨f,a,r⟩ => ⟨f,a,(h f).mp r⟩,fun ⟨f,a,r⟩ => ⟨f,a,(h f).mpr r⟩⟩

theorem silence (none : ∀ i x, ¬ rejected i x) (ok : G → Prop) (get : X → G → Prop) :
    ByEnds offered picked rejected ok get :=
  ⟨fun _ => False,(fun _ h => h.elim),fun _ _ _ _ _ _ h => h.elim,
    fun i x n => (none i x n).elim⟩

/-- A fixed reflexive transitive comparison on any proposed description
of the options, including one that forgets the time or circumstances. -/
def Ranked (d : X → Z) :=
  ∃ r : Z → Z → Prop, (∀ z, r z z) ∧ (∀ a b c, r a b → r b c → r a c) ∧
    Agrees offered picked rejected (fun x y => r (d x) (d y))

/-- The unrestricted order case reduces exactly to goals on a single
label per option. Conversely any such order is represented by its
principal lower sets. -/
theorem rankedIff (d : X → Z) :
    Ranked offered picked rejected d ↔ ByEnds offered picked rejected
      (fun _ => True) (fun x (p : Z → Prop) => p (d x)) := by
  constructor
  · rintro ⟨r,self,chain,yes,no⟩
    let f := fun p : Z → Prop => ∃ z, p = fun w => r w z
    refine ⟨f,fun _ _ => trivial,?_,?_⟩
    · rintro i x pick y off _ ⟨z,rfl⟩ h
      exact chain _ _ _ (yes i x pick y off) h
    · intro i x bad all
      exact no i x bad fun y off => all y off _ ⟨d y,rfl⟩ (self _)
  · rintro ⟨f,_,agrees⟩
    exact ⟨fun a b => ∀ p, f p → p b → p a,(fun _ _ _ h => h),
      (fun _ _ _ h k g m v => h g m (k g m v)),agrees⟩

/-- An unrestricted ranking on *option names* need not have any
explanation by achievable ends. This direction never needs coverage. -/
theorem toNames {ok : G → Prop} {get : X → G → Prop}
    (h : ByEnds offered picked rejected ok get) : Ranked offered picked rejected id := by
  obtain ⟨f,_,agrees⟩ := h
  exact ⟨Preserves get f,(fun _ _ _ a => a),(fun _ _ _ ab bc g m v =>
    ab g m (bc g m v)),agrees⟩

#print axioms signs
#print axioms byEndsIff
#print axioms silence
#print axioms rankedIff
#print axioms toNames

end SignedChoices
