import FiniteEvidence

/-!
# Comparing languages of ends without arbitrary unions

Record exactly the pattern of options from which a goal can be met.
Only nonconstant patterns matter. A single verified denial and the
positive comparisons it takes to connect each side suffice to force
a replacement for the entire pattern, even in a many-goal account.
-/
set_option autoImplicit false
namespace GoalLanguage

open EvidenceClosure

universe u v w
variable {X : Type u} {G : Type v} {H : Type w} {ok : G → Prop} {get : X → G → Prop}
    {ok' : H → Prop} {get' : X → H → Prop} {E N : X → X → Prop} {V : X → Prop}

def Within (V : X → Prop) (E : X → X → Prop) :=
  ∀ a b, E a b → V a ∧ V b

def Replaces (V : X → Prop) (ok : G → Prop) (get : X → G → Prop)
    (ok' : H → Prop) (get' : X → H → Prop) :=
  ∀ g, ok g → (∃ a, V a ∧ get a g) → (∃ b, V b ∧ ¬ get b g) →
    ∃ h, ok' h ∧ ∀ x, V x → (get' x h ↔ get x g)

theorem witnesses :
    Fits ok get E N ↔ ∀ x y, N x y →
      ∃ g, Eligible ok get E g ∧ get y g ∧ ¬ get x g := by
  constructor
  · intro fit x y n
    exact Classical.byContradiction fun no =>
      (largest fit).2.2 x y n fun g hg gy =>
        Classical.byContradiction fun ng => no ⟨g,hg,gy,ng⟩
  · intro haveOne
    refine ⟨Eligible ok get E,fun _ h => h.1,fun a b e _ h => h.2 a b e,?_⟩
    intro x y n all
    obtain ⟨g,hg,gy,ng⟩ := haveOne x y n
    exact ng (all g hg gy)

/-- On V, options achieving g beat the anchor a. The anchor b beats
all options missing g. Add the single denial that b beats a. -/
def Compare (V : X → Prop) (get : X → G → Prop) (g : G) (a b x y : X) :=
  (V x ∧ get x g ∧ y = a) ∨ (V y ∧ ¬ get y g ∧ x = b)

theorem probe {g : G} {a b : X} (ha : V a) (hb : V b)
    (pa : get a g) (nb : ¬ get b g) :
    Fits ok' get' (Compare V get g a b) (fun x y => x = b ∧ y = a) ↔
      ∃ h, ok' h ∧ ∀ x, V x → (get' x h ↔ get x g) := by
  rw [witnesses]
  constructor
  · intro fit
    obtain ⟨h,⟨valid,yes⟩,hit,miss⟩ := fit b a ⟨rfl,rfl⟩
    refine ⟨h,valid,fun x vx => ⟨?_,?_⟩⟩
    · exact fun hx => Classical.byContradiction fun n =>
        miss (yes b x (.inr ⟨vx,n,rfl⟩) hx)
    · exact fun px => yes x a (.inl ⟨vx,px,rfl⟩) hit
  · rintro ⟨h,valid,same⟩ x y ⟨ex,ey⟩
    subst x y
    refine ⟨h,⟨valid,?_⟩,(same a ha).mpr pa,fun p => nb ((same b hb).mp p)⟩
    rintro x y (⟨vx,px,_⟩ | ⟨vy,ny,_⟩) hy
    · exact (same x vx).mpr px
    · exact (ny ((same y vy).mp hy)).elim

theorem transferIff :
    (∀ E N, Within V E → Within V N → Fits ok get E N → Fits ok' get' E N) ↔
      Replaces V ok get ok' get' := by
  constructor
  · rintro all g good ⟨a,va,pa⟩ ⟨b,vb,nb⟩
    apply (probe va vb pa nb).mp
    refine all _ _ ?_ ?_ ((probe va vb pa nb).mpr ⟨g,good,fun _ _ => Iff.rfl⟩)
    · rintro x y (⟨vx,_,rfl⟩ | ⟨vy,_,rfl⟩)
      · exact ⟨vx,va⟩
      · exact ⟨vb,vy⟩
    · rintro _ _ ⟨rfl,rfl⟩
      exact ⟨vb,va⟩
  · intro sub E N pe pn fit
    apply witnesses.mpr
    intro x y n
    obtain ⟨vx,vy⟩ := pn x y n
    obtain ⟨g,⟨good,pos⟩,hit,miss⟩ := witnesses.mp fit x y n
    obtain ⟨h,okh,same⟩ := sub g good ⟨y,vy,hit⟩ ⟨x,vx,miss⟩
    refine ⟨h,⟨okh,?_⟩,(same y vy).mpr hit,fun got => miss ((same x vx).mp got)⟩
    intro a b e got
    obtain ⟨va,vb⟩ := pe a b e
    exact (same a va).mpr (pos a b e ((same b vb).mp got))

theorem globalIff :
    (∀ E N, Fits ok get E N → Fits ok' get' E N) ↔
      Replaces (fun _ => True) ok get ok' get' := by
  rw [← transferIff]
  exact ⟨fun all E N _ _ => all E N,
    fun all E N => all E N (fun _ _ _ => ⟨trivial,trivial⟩) (fun _ _ _ => ⟨trivial,trivial⟩)⟩

#print axioms witnesses
#print axioms probe
#print axioms transferIff
#print axioms globalIff

end GoalLanguage
