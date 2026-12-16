import GoalLanguage

/-!
# Strict gain and the direction of a verified choice

Observe x as best in the pair, and verify y is not best. Compare the
possibility of explaining this with the possibility of explaining the
opposite record. They may *both* be possible with different families.
-/
set_option autoImplicit false
namespace ChangedOptions

open EvidenceClosure GoalLanguage

universe u v w
variable {X : Type u} {G : Type v} {T : Type w} {ok : G → Prop}
    {get : X → G → Prop} {E : X → X → Prop} {M : X → T → Prop} {x y : X}

/-- Only prior positive comparisons are retained in this two-way test.
Each alternative direction may be explained by a different fixed family. -/
def Possible (ok : G → Prop) (get : X → G → Prop) (E : X → X → Prop) (x y : X) :=
  Fits ok get (fun a b => E a b ∨ (a = x ∧ b = y)) (fun a b => a = y ∧ b = x)

theorem possibleIff :
    Possible ok get E x y ↔ ∃ g, Eligible ok get E g ∧ get x g ∧ ¬ get y g := by
  constructor
  · intro yes
    obtain ⟨g,h,hit,miss⟩ := witnesses.mp yes y x ⟨rfl,rfl⟩
    exact ⟨g,⟨h.1,fun a b e => h.2 a b (.inl e)⟩,hit,miss⟩
  · rintro ⟨g,h,hit,miss⟩
    apply witnesses.mpr
    rintro a b ⟨rfl,rfl⟩
    refine ⟨g,⟨h.1,?_⟩,hit,miss⟩
    rintro s t (e | ⟨rfl,rfl⟩)
    · exact h.2 s t e
    · exact fun _ => hit

theorem notPossibleIff :
    ¬ Possible ok get E y x ↔ Preserves get (Eligible ok get E) x y := by
  rw [possibleIff]
  exact ⟨fun n g h gy => Classical.byContradiction fun bad => n ⟨g,h,gy,bad⟩,
    fun keep ⟨g,h,gy,n⟩ => n (keep g h gy)⟩

/-- For generated ends, the direction of a possible strict choice
is exactly a failed comparison in the opposite direction. -/
theorem forcedIff (basis : Generates M ok get) :
    Forced M E x y ↔ ¬ Possible ok get E y x :=
  (EvidenceClosure.forcedIff basis).trans notPossibleIff.symm

def Pick (M : X → T → Prop) (x y : X) :=
  Possible (fun _ => True) (Hits M) (fun _ _ => False) x y

theorem pickIff : Pick M x y ↔ ∃ t, M x t ∧ ¬ M y t := by
  rw [Pick,possibleIff]
  exact ⟨fun ⟨_,_,⟨t,xt,p⟩,no⟩ => ⟨t,xt,fun yt => no ⟨t,yt,p⟩⟩,
    fun ⟨t,xt,n⟩ => ⟨(fun s => s = t),⟨trivial,fun _ _ h => h.elim⟩,
      ⟨t,xt,rfl⟩,fun ⟨s,ys,e⟩ => n (e ▸ ys)⟩⟩

theorem direction :
    (Pick M x y ∧ ¬ Pick M y x) ↔
      (∀ t, M y t → M x t) ∧ ∃ t, M x t ∧ ¬ M y t := by
  rw [pickIff,pickIff]
  exact ⟨fun h => ⟨fun t yt => Classical.byContradiction fun no => h.2 ⟨t,yt,no⟩,h.1⟩,
    fun h => ⟨h.2,fun ⟨t,yt,n⟩ => n (h.1 t yt)⟩⟩

/-- This stronger conclusion holds for *each* actual explanation of
the denial. One of its own goals needs an output unobtainable before. -/
theorem needsNew {f : (T → Prop) → Prop} (denied : ¬ Preserves (Hits M) f y x) :
    ∃ p, f p ∧ ¬ Hits M y p ∧ ∃ t, M x t ∧ ¬ M y t ∧ p t := by
  apply Classical.byContradiction
  intro no
  apply denied
  rintro p mem ⟨t,xt,hit⟩
  exact Classical.byContradiction fun miss =>
    no ⟨p,mem,miss,t,xt,fun yt => miss ⟨t,yt,hit⟩,hit⟩

#print axioms possibleIff
#print axioms notPossibleIff
#print axioms forcedIff
#print axioms pickIff
#print axioms direction
#print axioms needsNew

end ChangedOptions
