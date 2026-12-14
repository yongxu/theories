import ReasonFork

/-!
# Combining records from different visits to one situation

The supply of possible goals is unrestricted except for persistence.
The observed alternatives need only cover what a physical step could
have cost. The same old opportunity can be tested on many different
walks, including arbitrarily many prefixes of one ongoing walk.
-/
set_option autoImplicit false
namespace CommonOrigin

open Intrinsic Intrinsic.System Possibility RouteRecord RouteOpportunity
open RouteExtension LastingReasons DisclosedEnds EvidenceClosure FiniteEvidence

universe u v
variable {S : Type u} {I : Type v} {D : System S} {a : S}

structure Visit (D : System S) (a : S) where
  log : List (Move S)
  last : S
  run : Along D a log last
  seen : Seen D log

def Reads (h : Visit D a) (f : (S → Prop) → Prop) :=
  Explains (Persistent D) (future D) (yes h.log) (no h.log) f

def Together (H : I → Visit D a) := ∃ f, ∀ i, Reads (H i) f
def JointGoal (H : I → Visit D a) := ∃ p, ∀ i, Reads (H i) (fun q => q = p)
def Union (H : I → Visit D a) (x : S) := ∃ i, excluded (H i).log x

variable {h k : Visit D a} {f : (S → Prop) → Prop} {x : S} {H : I → Visit D a}

theorem readIff :
    Reads h f ↔ (∀ p, f p → Persistent D p) ∧ Preserves (future D) f h.last a ∧
      ∀ u, excluded h.log u → ¬ Preserves (future D) f u h.last :=
  familyIff (RouteOpportunity.earlier D) h.run (seenIff.mp h.seen) _

/-- An exclusion at one visit must have a witness still achievable
at the endpoint of every other visit, including the visit itself. -/
theorem across (one : Reads h f) (two : Reads k f) (bad : excluded k.log x) :
    ¬ Keeps D h.last x := by
  obtain ⟨valid,keep,_⟩ := readIff.mp one
  intro possible
  apply (readIff.mp two).2.2 x bad
  intro p mem hit
  exact (keepsIff D h.last x).mp possible p (valid p mem)
    (keep p mem (RouteOpportunity.earlier D (reached k.run) p hit))

/-- One common family is reconstructed directly, without choosing
among possible explanations of individual visits. -/
theorem jointIff :
    Together H ↔ ∀ i, Open D (Union H) (H i).last := by
  constructor
  · rintro ⟨f,all⟩ i x ⟨j,m⟩
    exact across (all i) (all j) m
  · intro all
    refine ⟨Reasons D (Union H),?_⟩
    intro i
    apply readIff.mpr
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨x,_,rfl⟩
      exact persists D x
    · rintro _ ⟨x,h,rfl⟩ _
      exact available.mpr (all i x h)
    · intro x m keep
      have u : Union H x := ⟨i,m⟩
      exact absent D x (keep _ ⟨x,u,rfl⟩ (available.mpr (all i x u)))

/-- Pairwise agreement suffices, even for an infinite collection. -/
theorem pairsIff :
    Together H ↔ ∀ i j, ∃ f, Reads (H i) f ∧ Reads (H j) f := by
  refine ⟨fun ⟨f,all⟩ i j => ⟨f,all i,all j⟩,?_⟩
  intro pairs
  apply jointIff.mpr
  rintro i x ⟨j,m⟩
  obtain ⟨_,p,q⟩ := pairs i j
  exact across p q m

/-- A contradiction always has named endpoints and one historical
exclusion. These walks need not be realizable one after the other. -/
theorem conflictIff :
    ¬ Together H ↔ ∃ i j x, excluded (H j).log x ∧ Keeps D (H i).last x := by
  rw [jointIff]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    rintro i x ⟨j,m⟩ k
    exact none ⟨i,j,x,m,k⟩
  · exact fun ⟨i,j,x,m,k⟩ all => all i x ⟨j,m⟩ k

/-- Real prefixes of a running process can be continued to incorporate
each other's earlier exclusions. We state precisely what is needed. -/
def Follows (h k : Visit D a) :=
  D.Reach h.last k.last ∧ ∀ x, excluded h.log x → excluded k.log x

def Directed (H : I → Visit D a) :=
  ∀ i j, ∃ k, Follows (H i) (H k) ∧ Follows (H j) (H k)

theorem prefixes (ordered : Directed H) :
    Together H ↔ ∀ i, Consistent D (H i).log := by
  refine ⟨fun ⟨f,all⟩ i => ⟨_,all i⟩,?_⟩
  intro each
  apply jointIff.mpr
  rintro i x ⟨j,m⟩
  obtain ⟨k,p,q⟩ := ordered i j
  exact before p.1 ((consistentIff (H k).run (H k).seen).mp (each k)) x (q.2 x m)

/-- Requiring just one goal is stronger. A potentially different
future witness is allowed at each endpoint, but each such witness
must escape all the exclusions from the entire collection. -/
theorem jointGoalIff :
    JointGoal H ↔ ∀ i, ∃ t, D.Reach (H i).last t ∧ Apart D (Union H) t := by
  constructor
  · rintro ⟨p,each⟩ i
    by_cases any : ∃ x, Union H x
    · obtain ⟨x,j,m⟩ := any
      have hit : May D (H j).last p := by
        apply Classical.byContradiction
        intro no
        apply (readIff.mp (each j)).2.2 x m
        rintro _ rfl h
        exact (no h).elim
      obtain ⟨valid,keep,_⟩ := readIff.mp (each i)
      obtain ⟨t,r,h⟩ := keep p rfl (RouteOpportunity.earlier D (reached (H j).run) p hit)
      refine ⟨t,r,?_⟩
      rintro y ⟨k,n⟩
      apply RouteOpportunity.greatest (valid p rfl) _ _ h
      intro can
      apply (readIff.mp (each k)).2.2 y n
      rintro _ rfl _
      exact can
    · exact ⟨_,.refl _,fun x e => (any ⟨x,e⟩).elim⟩
  · intro all
    refine ⟨Apart D (Union H),?_⟩
    intro i
    obtain ⟨t,r,yes⟩ := all i
    apply readIff.mpr
    refine ⟨?_,?_,?_⟩
    · rintro _ rfl
      exact fun _ _ e h => apartLater h e
    · rintro _ rfl _
      exact ⟨t,r,yes⟩
    · intro x m keep
      obtain ⟨u,xu,sep⟩ := keep _ rfl ⟨t,r,yes⟩
      exact sep x ⟨i,m⟩ ⟨u,xu,.refl _⟩

private theorem gather (ordered : Directed H) (i : I) (xs : List S)
    (m : ∀ x ∈ xs, Union H x) :
    ∃ j, Follows (H i) (H j) ∧ ∀ x ∈ xs, excluded (H j).log x := by
  induction xs with
  | nil => exact ⟨i,⟨.refl _,fun _ h => h⟩,fun _ k => nomatch k⟩
  | cons x xs ih =>
    obtain ⟨j,ij,rest⟩ := ih fun _ k => m _ (.tail _ k)
    obtain ⟨k,h⟩ := m x (.head _)
    obtain ⟨r,jr,kr⟩ := ordered j k
    refine ⟨r,⟨ij.1.trans jr.1,fun _ e => jr.2 _ (ij.2 _ e)⟩,?_⟩
    intro y p
    cases p with
    | head => exact kr.2 x h
    | tail _ s => exact jr.2 y (rest y s)

/-- Unlike the many-goal result, passing from separate single-goal
fits to a common single goal can require compactness. -/
theorem singlePrefixes (ordered : Directed H) (finite : FiniteCovers D.Bounded) :
    JointGoal H ↔ ∀ i, Single D (H i).log := by
  refine ⟨fun ⟨p,each⟩ i => ⟨_,each i⟩,?_⟩
  intro each
  apply jointGoalIff.mpr
  intro i
  apply LastingReasons.coverIff.mpr
  intro all
  obtain ⟨xs,m,cov⟩ := finite _ _ all
  obtain ⟨j,later,seen⟩ := gather ordered i xs m
  obtain ⟨t,r,sep⟩ := (singleIff (H j).run (H j).seen).mp (each j)
  obtain ⟨x,mem,hit⟩ := Incompatible.dense.mp cov t (later.1.trans r)
  exact sep x (seen x mem) hit

/-- In particular the stronger failure needs an infinite incompatible
family somewhere in the physical process. -/
theorem requiresFan (ordered : Directed H) (each : ∀ i, Single D (H i).log)
    (none : ¬ JointGoal H) : Incompatible.Fan D :=
  Classical.byContradiction fun no =>
    none ((singlePrefixes ordered (Incompatible.fanIff.mpr no)).mpr each)

#print axioms readIff
#print axioms across
#print axioms jointIff
#print axioms pairsIff
#print axioms conflictIff
#print axioms prefixes
#print axioms jointGoalIff
#print axioms singlePrefixes
#print axioms requiresFan

end CommonOrigin
