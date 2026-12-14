/-!
# Which comparisons can a fixed set of achievable ends explain?

An option can realize several elementary outcomes. A goal can be
satisfied by more than one outcome. A positive comparison x ≥ y requires
that every selected goal attainable from y remain attainable from x.
A negative record x ≱ y requires a counterexample, not just no pick of x.
No utility, tie breaking, completeness or common final state is assumed.
-/

set_option autoImplicit false
namespace EvidenceClosure

universe u v w
variable {X : Type u} {T : Type v} {G : Type w}

/-- E is positive evidence. N x y denies x ≥ y. -/
def Preserves (gets : X → G → Prop) (family : G → Prop) (x y : X) :=
  ∀ g, family g → gets y g → gets x g

def Explains (allowed : G → Prop) (gets : X → G → Prop)
    (E N : X → X → Prop) (family : G → Prop) :=
  (∀ g, family g → allowed g) ∧
  (∀ x y, E x y → Preserves gets family x y) ∧
  (∀ x y, N x y → ¬ Preserves gets family x y)

def Fits (allowed : G → Prop) (gets : X → G → Prop) (E N : X → X → Prop) :=
  ∃ family, Explains allowed gets E N family

/-- All individual goals still compatible with the positive comparisons. -/
def Eligible (allowed : G → Prop) (gets : X → G → Prop) (E : X → X → Prop) (g : G) :=
  allowed g ∧ ∀ x y, E x y → gets y g → gets x g

variable {M : X → T → Prop} {allowed : G → Prop} {gets : X → G → Prop}
  {E N R : X → X → Prop} {family : G → Prop} {x y z : X}

/-- Enlarging a family can only help to witness exclusions, provided all
its new goals pass every positive comparison. -/
theorem largest (fits : Fits allowed gets E N) :
    Explains allowed gets E N (Eligible allowed gets E) := by
  obtain ⟨f,ok,yes,no⟩ := fits
  refine ⟨fun _ g => g.1,fun a b ab _ g => g.2 a b ab,?_⟩
  intro a b deny all
  exact no a b deny fun g h => all g ⟨ok g h,fun s t st => yes s t st g h⟩

theorem eligibleIff (fits : Fits allowed gets E N) (g : G) :
    Eligible allowed gets E g ↔ ∃ f, Explains allowed gets E N f ∧ f g :=
  ⟨fun yes => ⟨_,largest fits,yes⟩,
    fun ⟨_,⟨ok,yes,_⟩,mem⟩ => ⟨ok _ mem,fun a b ab => yes a b ab g mem⟩⟩

/-- A representation of what is attainable, not of the observed
comparisons. Every successful goal has an elementary witness, and
any disjunction of elementary tests can be asked. -/
structure Generates (M : X → T → Prop) (allowed : G → Prop) (gets : X → G → Prop) : Prop where
  witness : ∀ g, allowed g → ∀ x, gets x g → ∃ t, M x t ∧ ∀ y, M y t → gets y g
  combine : ∀ P : T → Prop, ∃ g, allowed g ∧ ∀ x, gets x g ↔ ∃ t, M x t ∧ P t

/-- V collectively covers x. Different outcomes can use different members. -/
def Covers (M : X → T → Prop) (V : X → Prop) (x : X) :=
  ∀ t, M x t → ∃ y, V y ∧ M y t

/-- Think of V as options unable to reach a particular outcome of interest.
Only positive evidence and collective coverage occur in these rules. -/
structure Closed (M : X → T → Prop) (E : X → X → Prop) (V : X → Prop) : Prop where
  follow : ∀ a b, E a b → V a → V b
  cover : ∀ b, Covers M V b → V b

def Forced (M : X → T → Prop) (E : X → X → Prop) (x y : X) :=
  ∀ V, Closed M E V → V x → V y

theorem refl (M : X → T → Prop) (E : X → X → Prop) (x : X) : Forced M E x x :=
  fun _ _ h => h

theorem trans (a : Forced M E x y) (b : Forced M E y z) : Forced M E x z :=
  fun _ closed start => b _ closed (a _ closed start)

theorem edge (M : X → T → Prop) (h : E x y) : Forced M E x y :=
  fun _ closed => closed.follow x y h

theorem mono (incl : ∀ s t, E s t → R s t) (a : Forced M E x y) : Forced M R x y :=
  fun V c => a V ⟨fun s t h => c.follow s t (incl s t h),c.cover⟩

theorem closed (M : X → T → Prop) (E : X → X → Prop) (x : X) :
    Closed M E (Forced M E x) := by
  refine ⟨fun _ _ e h => trans h (edge M e),?_⟩
  intro b all V c start
  apply c.cover
  intro t bt
  obtain ⟨y,yes,yt⟩ := all t bt
  exact ⟨y,yes V c start,yt⟩

theorem sound (basis : Generates M allowed gets) (h : Forced M E x y) :
    Preserves gets (Eligible allowed gets E) x y := by
  intro g ok gy
  apply Classical.byContradiction
  intro no
  refine h (fun z => ¬ gets z g) ⟨?_,?_⟩ no gy
  · exact fun a b ab na yes => na (ok.2 a b ab yes)
  · intro b all yes
    obtain ⟨t,bt,enough⟩ := basis.witness g ok.1 b yes
    obtain ⟨a,na,at'⟩ := all t bt
    exact na (enough a at')

/-- For each x one *single* compatible goal separates x from all options
whose inferiority to x is not forced. It takes the union of precisely
those elementary tests that the closed set of x never meets. -/
theorem separator (basis : Generates M allowed gets) (E : X → X → Prop) (x : X) :
    ∃ g, Eligible allowed gets E g ∧ ∀ y, gets y g ↔ ¬ Forced M E x y := by
  let P := fun t => ∀ a, Forced M E x a → ¬ M a t
  obtain ⟨g,ok,realize⟩ := basis.combine P
  have exactAt : ∀ y, gets y g ↔ ¬ Forced M E x y := by
    intro y
    rw [realize]
    constructor
    · exact fun ⟨t,yt,never⟩ forced => never y forced yt
    · intro free
      apply Classical.byContradiction
      intro none
      apply free
      apply (closed M E x).cover
      intro t yt
      exact Classical.byContradiction fun no =>
        none ⟨t,yt,fun a ha at' => no ⟨a,ha,at'⟩⟩
  exact ⟨g,⟨ok,fun a b ab yes => (exactAt a).mpr fun bad =>
    (exactAt b).mp yes ((closed M E x).follow a b ab bad)⟩,exactAt⟩

theorem forcedIff (basis : Generates M allowed gets) :
    Forced M E x y ↔ Preserves gets (Eligible allowed gets E) x y := by
  refine ⟨sound basis,?_⟩
  intro keep
  obtain ⟨g,ok,sep⟩ := separator basis E x
  exact Classical.byContradiction fun no =>
    (sep x).mp (keep g ok ((sep y).mpr no)) (refl M E x)

theorem fitsIff (basis : Generates M allowed gets) :
    Fits allowed gets E N ↔ ∀ x y, N x y → ¬ Forced M E x y := by
  constructor
  · exact fun fits x y bad forced => (largest fits).2.2 x y bad (sound basis forced)
  · exact fun no => ⟨Eligible allowed gets E,fun _ h => h.1,
      fun x y e _ h => h.2 x y e,fun x y n k => no x y n ((forcedIff basis).mpr k)⟩

/-- If the record is consistent, the relation also describes exactly
what *every* successful reconstruction preserves on an unseen pair. -/
theorem allIff (basis : Generates M allowed gets) (fits : Fits allowed gets E N) :
    Forced M E x y ↔ ∀ f, Explains allowed gets E N f → Preserves gets f x y := by
  refine ⟨?_,fun all => (forcedIff basis).mpr (all _ (largest fits))⟩
  rintro yes f ⟨ok,comp,_⟩ g fg
  exact sound basis yes g ⟨ok _ fg,fun a b e => comp a b e g fg⟩

/-- The elementary case in which a goal is any set of outcomes. -/
def Hits (M : X → T → Prop) (x : X) (P : T → Prop) := ∃ t, M x t ∧ P t

theorem direct (M : X → T → Prop) : Generates M (fun _ => True) (Hits M) :=
  ⟨fun _ _ _ ⟨t,xt,p⟩ => ⟨t,xt,fun _ yt => ⟨t,yt,p⟩⟩,fun P => ⟨P,trivial,fun _ => Iff.rfl⟩⟩

#print axioms largest
#print axioms eligibleIff
#print axioms refl
#print axioms trans
#print axioms edge
#print axioms mono
#print axioms closed
#print axioms sound
#print axioms separator
#print axioms forcedIff
#print axioms fitsIff
#print axioms allIff
#print axioms direct

end EvidenceClosure
