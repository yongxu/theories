import ConcernTransfer

/-!
# What can one or two recorded menus test?

The outcome relation need not be deterministic. A record has at least one
pick. We use the same family on every record. Absence of a pick carries no
negative sign. All sets of elementary outcomes are available as goals.
-/
set_option autoImplicit false
namespace ChoiceTests

open ConcernTransfer SignedChoices EvidenceClosure
universe u v w
variable {X : Type u} {T : Type v} {K : Type w}
  {W : X → T → Prop} {Z : X → K → Prop} {H : Concern.History X}

def Accounts (W : X → T → Prop) (H : Concern.History X) :=
  ByEnds (menu H) (pick H) (reject H) (fun _ => True) (Hits W)

theorem signsIff : Accounts W H ↔ Fits (fun _ => True) (Hits W)
    (positive (menu H) (pick H)) (negative (pick H) (reject H)) :=
  byEndsIff _ _ _ (anchors H) _ _

def only (o : Concern.Record X) : Concern.History X := fun r => r = o

def Apart (W : X → T → Prop) (x y : X) := ∃ t, W x t ∧ ¬ W y t

/-- Each rejected y can use one goal containing *all* outcomes y misses.
Its different witnesses at different picks need not be the same outcome. -/
theorem one (o : Concern.Record X) :
    Accounts W (only o) ↔ ∀ x, o.picked x → ∀ y, o.rejected y → Apart W x y := by
  rw [signsIff]
  constructor
  · rintro ⟨f,_,_,no⟩ x px y ry
    apply Classical.byContradiction
    intro meet
    refine no y x ⟨⟨o,rfl⟩,ry,px⟩ ?_
    rintro g _ ⟨t,xt,gt⟩
    exact ⟨t,Classical.byContradiction fun nt => meet ⟨t,xt,nt⟩,gt⟩
  · intro sep
    refine ⟨fun g => ∃ y, o.rejected y ∧ g = fun t => ¬ W y t,fun _ _ => trivial,?_,?_⟩
    · rintro a b ⟨⟨i,hi⟩,pa,_⟩ g ⟨y,ry,rfl⟩ _
      change i = o at hi
      subst i
      exact sep a pa y ry
    · rintro a b ⟨⟨i,hi⟩,ra,pb⟩ all
      change i = o at hi
      subst i
      obtain ⟨_,hit,miss⟩ := all _ ⟨a,ra,rfl⟩ (sep b pb a ra)
      exact miss hit

def pair (x y : X) : Concern.Record X where
  offered := fun z => z = x ∨ z = y
  picked := fun z => z = x
  rejected := fun z => z = y
  somePick := ⟨_,rfl⟩
  pickOffered := .inl
  rejectOffered := .inr

theorem pairIff (x y : X) : Accounts W (only (pair x y)) ↔ Apart W x y := by
  rw [one]
  exact ⟨fun h => h x rfl y rfl,by rintro h _ rfl _ rfl; exact h⟩

theorem eachIff :
    (∀ o, Accounts Z (only o) → Accounts W (only o)) ↔
      ∀ x y, Apart Z x y → Apart W x y :=
  ⟨fun h a b sep => (pairIff a b).mp (h _ ((pairIff a b).mpr sep)),
   fun h o fit => (one o).mpr fun a pa b rb => h a b ((one _).mp fit a pa b rb)⟩

def win (U : X → Prop) {y : X} (hy : U y) : Concern.Record X where
  offered := U
  picked := fun z => z = y
  rejected := fun _ => False
  somePick := ⟨_,rfl⟩
  pickOffered := fun eq => eq.symm ▸ hy
  rejectOffered := fun h => h.elim

/-- First y over U, then x over y with y explicitly excluded. -/
def two (U : X → Prop) {y : X} (hy : U y) (x : X) : Concern.History X :=
  fun r => r = win U hy ∨ r = pair x y

theorem twoIff {U : X → Prop} {y : X} (hy : U y) (x : X) :
    Accounts W (two U hy x) ↔ ¬ Covers W U x := by
  rw [← Coverage.replayIff (direct W) hy,signsIff]
  constructor
  · rintro ⟨f,ok,yes,no⟩
    exact ⟨f,ok,fun z uz => yes y z ⟨⟨_,.inl rfl⟩,rfl,uz⟩,
      yes x y ⟨⟨_,.inr rfl⟩,rfl,.inr rfl⟩,no y x ⟨⟨_,.inr rfl⟩,rfl,rfl⟩⟩
  · rintro ⟨f,ok,best,above,strict⟩
    refine ⟨f,ok,?_,?_⟩
    · rintro a b ⟨⟨o,ho⟩,pa,mb⟩
      rcases ho with rfl | rfl
      · cases pa
        exact best b mb
      · cases pa
        rcases mb with rfl | rfl
        · exact fun _ _ h => h
        · exact above
    · rintro a b ⟨⟨o,ho⟩,ra,pb⟩
      rcases ho with rfl | rfl
      · exact False.elim ra
      · cases ra
        cases pb
        exact strict

theorem allIff :
    (∀ H, Accounts Z H → Accounts W H) ↔ Coverage.Refines W Z := by
  constructor
  · intro send
    apply Coverage.transferIff.mp
    apply Coverage.coverIff.mpr
    rintro U ⟨y,hy⟩ x cov
    exact Classical.byContradiction fun no =>
      (twoIff hy x).mp (send _ ((twoIff hy x).mpr no)) cov
  · intro h H fit
    exact signsIff.mpr ((Coverage.explanationsIff (direct W) (direct Z)).mpr h _ _
      (signsIff.mp fit))

/-- A change witnessed by any collection of records is already witnessed
by two, even if the first menu has to be infinite. -/
theorem gainIff :
    (∃ H, Accounts Z H ∧ ¬ Accounts W H) ↔
      ∃ (U : X → Prop) (x : X), (∃ y, U y) ∧ Covers W U x ∧ ¬ Covers Z U x := by
  constructor
  · rintro ⟨H,zh,wh⟩
    apply Classical.byContradiction
    intro no
    apply wh
    refine allIff.mpr (Coverage.transferIff.mp (Coverage.coverIff.mpr ?_)) H zh
    exact fun U n x c => Classical.byContradiction fun nc => no ⟨U,x,n,c,nc⟩
  · rintro ⟨U,x,⟨y,hy⟩,w,z⟩
    exact ⟨two U hy x,(twoIff hy x).mpr z,fun h => (twoIff hy x).mp h w⟩

theorem uncovered {U : X → Prop} {x : X} :
    ¬ Covers W U x ↔ ∃ t, W x t ∧ ∀ y, U y → ¬ W y t := by
  constructor
  · intro no
    exact Classical.byContradiction fun none =>
      no fun t h => Classical.byContradiction fun n =>
        none ⟨t,h,fun y m p => n ⟨y,m,p⟩⟩
  · rintro ⟨t,h,miss⟩ cov
    obtain ⟨y,m,p⟩ := cov t h
    exact miss y m p

def yes (H : Concern.History X) := positive (menu H) (pick H)
def no (H : Concern.History X) := negative (pick H) (reject H)

def Used (H : Concern.History X) (z : X) := ∃ i : Seen H, pick H i z

/-- The same observed denial is obstructed before any choice of a new family. -/
theorem obstruction :
    ¬ Accounts W H ↔ ∃ y x, no H y x ∧ Forced W (yes H) y x := by
  rw [signsIff,fitsIff (direct W)]
  exact ⟨fun h => Classical.byContradiction fun none =>
    h fun y x n f => none ⟨y,x,n,f⟩,fun ⟨y,x,n,f⟩ h => h y x n f⟩

/-- For a particular goal, start with y. Include only menus with a
pick missing the goal. Every member is a verified offer. -/
def Block (H : Concern.History X) (y : X) (hit : X → Prop) (b : X) :=
  b = y ∨ ∃ a, yes H a b ∧ ¬ hit a

theorem misses {y b : X} {hit : X → Prop}
    (respect : ∀ s t, yes H s t → hit t → hit s)
    (absent : ¬ hit y) (mem : Block H y hit b) : ¬ hit b := by
  rcases mem with rfl | ⟨a,e,m⟩
  · exact absent
  · exact fun h => m (respect a b e h)

/-- The failure of old coverage is localized at a *recorded pick*,
possibly in a different row from the denial. Auxiliary, never-offered
options cannot be indispensable. -/
theorem atPick {y x : X} {hit : X → Prop}
    (denied : no H y x) (forced : Forced W (yes H) y x)
    (hx : hit x) :
    ∃ z, Used H z ∧ hit z ∧ Covers W (Block H y hit) z := by
  let V := Block H y hit
  apply Classical.byContradiction
  intro none
  obtain ⟨i,_,px⟩ := denied
  refine none ⟨x,⟨i,px⟩,hx,forced (Covers W V) ⟨?_,?_⟩
    (Coverage.included (.inl rfl))⟩
  · intro a b e va
    apply Coverage.included
    refine .inr ⟨a,e,?_⟩
    obtain ⟨j,p,_⟩ := e
    exact fun ha => none ⟨a,⟨j,p⟩,ha,va⟩
  · exact fun _ h => Coverage.compose h fun _ c => c

/-- Includes the order of quantifiers. Each family has to separate
the same denied pair. For *each* separating goal it uses, some actual
pick needs an outcome none of the indicated old alternatives has. -/
theorem necessary (old : ¬ Accounts W H) :
    ∃ y x, no H y x ∧
      ∀ f, Explains (fun _ => True) (Hits Z) (yes H) (no H) f →
        (∃ g, f g ∧ Hits Z x g ∧ ¬ Hits Z y g) ∧
        ∀ g, f g → Hits Z x g → ¬ Hits Z y g →
          ∃ z, Used H z ∧ Covers W (Block H y (fun b => Hits Z b g)) z ∧
            ∃ t, Z z t ∧ g t ∧ ∀ b, Block H y (fun v => Hits Z v g) b → ¬ Z b t := by
  obtain ⟨y,x,n,force⟩ := obstruction.mp old
  refine ⟨y,x,n,?_⟩
  rintro f ⟨_,pos,neg⟩
  constructor
  · exact Classical.byContradiction fun none =>
      neg y x n fun g fg hx =>
        Classical.byContradiction fun hy => none ⟨g,fg,hx,hy⟩
  · intro g fg hx hy
    obtain ⟨z,p,⟨t,zt,gt⟩,cov⟩ :=
      atPick (hit := fun b => Hits Z b g) n force hx
    exact ⟨z,p,cov,t,zt,gt,fun _ m bt =>
      misses (hit := fun b => Hits Z b g)
        (fun a b e => pos a b e g fg) hy m ⟨t,bt,gt⟩⟩

/-- A candidate set of *offered* alternatives missing one goal.
If a picked option misses it, everything offered alongside misses it. -/
def Down (H : Concern.History X) (U : X → Prop) :=
  (∀ a, U a → ∃ i : Seen H, menu H i a) ∧
  ∀ a b, yes H a b → U a → U b

/-- Only picks outside U have to escape collective coverage. Other
unobserved options and unpicked offers need no successful test. -/
theorem downIff {y x : X} (n : no H y x) :
    ¬ Forced W (yes H) y x ↔
      ∃ U, U y ∧ ¬ U x ∧ Down H U ∧
        ∀ a, Used H a → ¬ U a → ¬ Covers W U a := by
  obtain ⟨i,ry,px⟩ := n
  constructor
  · intro free
    let U := fun b => Forced W (yes H) y b ∧ ∃ j : Seen H, menu H j b
    refine ⟨U,⟨refl _ _ _,i,i.val.rejectOffered ry⟩,fun v => free v.1,
      ⟨fun _ m => m.2,?_⟩,?_⟩
    · intro a b e h
      obtain ⟨j,p,m⟩ := e
      exact ⟨(closed W _ y).follow a b ⟨j,p,m⟩ h.1,j,m⟩
    · rintro a ⟨j,p⟩ out cov
      refine out ⟨(closed W _ y).cover a ?_,j,j.val.pickOffered p⟩
      intro t h
      obtain ⟨b,m,v⟩ := cov t h
      exact ⟨b,m.1,v⟩
  · rintro ⟨U,uy,nx,down,all⟩ forced
    refine all x ⟨i,px⟩ nx (forced (Covers W U) ⟨?_,?_⟩ (Coverage.included uy))
    · intro a b e va
      obtain ⟨j,p,m⟩ := e
      exact Coverage.included (down.2 a b ⟨j,p,m⟩
        (Classical.byContradiction fun out => all a ⟨j,p⟩ out va))
    · exact fun _ h => Coverage.compose h fun _ c => c

#print axioms signsIff
#print axioms one
#print axioms pairIff
#print axioms eachIff
#print axioms twoIff
#print axioms allIff
#print axioms gainIff
#print axioms uncovered
#print axioms obstruction
#print axioms misses
#print axioms atPick
#print axioms necessary
#print axioms downIff

end ChoiceTests
