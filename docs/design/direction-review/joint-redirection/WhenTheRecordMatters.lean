import KeepOrForget

/-! A forgotten record as one step in the order. Derive the lost
families and the critical tests, including the demands whose joint
failure can be missed by testing all proper subfamilies. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff
open Composite Finset Intrinsic Intrinsic.System
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s : State G}
    {W : Scene s → Prop} {d : Scene s}

def names (i : ↥s) (x : G) := i.val = x

def individual (W : Scene s → Prop) := guarantees W (names (s := s))

def active (d : Scene s) (x : ↥s) := x.val*d.goal ≠ d.goal*x.val

theorem before (W : Scene s → Prop) (q : ↥s → Prop) :
    together (order (individual W)) (ask (individual W)) (order (individual W)).root q := by
  rw [jointlyAt]
  apply (individual W).relax (individual W).informed
  rintro _ (h|⟨i,rfl,_⟩)
  · exact h.elim
  exact Option.some_ne_none _

theorem lost (W : Scene s → Prop) (q : ↥s → Prop) :
    loss (order (individual W)) (ask (individual W)) (order (individual W)).root
      (erased (individual W)) q ↔
      ∃ a, W a ∧ costly a ∧ ∀ x, active a x → q x := by
  rw [loss,and_iff_right (before W q),jointlyAt]
  unfold individual
  change ¬available W names (fun i => i = none ∨ ∃ x, i = some x ∧ q x) ↔ _
  rw [unavailable]
  constructor
  · rintro ⟨a,w,k,_,all⟩
    refine ⟨a,w,k,?_⟩
    intro x h
    obtain ⟨j,req,same⟩ := all x (mem_filter.mpr ⟨x.property,h⟩)
    have e : j = x := Subtype.ext same
    subst j
    rcases req with f|⟨i,f,p⟩
    · cases f
    exact Option.some.inj f ▸ p
  rintro ⟨a,w,k,all⟩
  refine ⟨a,w,k,.inl rfl,?_⟩
  intro x h
  obtain ⟨m,act⟩ := mem_filter.mp h
  exact ⟨⟨x,m⟩,.inr ⟨_,rfl,all ⟨x,m⟩ act⟩,rfl⟩

def separates (W : Scene s → Prop) :=
  ∀ x : ↥s, ∃ d, W d ∧ costly d ∧ x.val*d.goal = d.goal*x.val

theorem byNames (W : Scene s → Prop) :
    fixedByStructure (individual W) ↔ separates W := by
  unfold individual
  rw [recognizableByCoverage]
  constructor
  · intro all i
    obtain ⟨d,w,k,e⟩ := all i
    refine ⟨d,w,k,?_⟩
    by_contra act
    obtain ⟨j,ne,eq⟩ := e i.val (mem_filter.mpr ⟨i.property,act⟩)
    exact ne (Subtype.ext eq)
  intro all i
  obtain ⟨d,w,k,eq⟩ := all i
  refine ⟨d,w,k,fun x h => ?_⟩
  obtain ⟨m,act⟩ := mem_filter.mp h
  exact ⟨⟨x,m⟩,fun e => act (by subst i;exact eq),rfl⟩

abbrev Partner (d : Scene s) := {x : ↥s // active d x}
def one (d : Scene s) : Scene s → Prop := fun a => a = d

noncomputable def origin (d : Scene s) (x : Partner d) := ask (individual (one d)) x.val

theorem oneNotEnough {d : Scene s} (k : costly d) :
    ¬fixedByStructure (individual (one d)) := by
  intro h
  obtain ⟨x,m⟩ := someone k
  obtain ⟨mx,act⟩ := mem_filter.mp m
  obtain ⟨e,p,_,eq⟩ := (byNames _).mp h ⟨x,mx⟩
  change e = d at p
  subst e
  exact act eq

theorem affectedOnly (d : Scene s) (u : Stage (individual (one d))) (q : Partner d → Prop) :
    together (order (individual (one d))) (origin d) u q ↔
      together (order (individual (one d))) (ask (individual (one d))) u
        (fun x => ∃ h : active d x, q ⟨x,h⟩) := by
  constructor
  · rintro ⟨v,t,all⟩
    exact ⟨v,t,fun x ⟨h,m⟩ => all ⟨x,h⟩ m⟩
  rintro ⟨v,t,all⟩
  exact ⟨v,t,fun i m => all _ ⟨i.property,m⟩⟩

theorem impact (d : Scene s) (q : Partner d → Prop) :
    loss (order (individual (one d))) (origin d) (order (individual (one d))).root (erased (individual (one d))) q ↔
      costly d ∧ full q := by
  rw [loss,affectedOnly,affectedOnly,← loss,lost]
  constructor
  · rintro ⟨a,e,k,all⟩
    change a = d at e
    subst a
    refine ⟨k,fun i => ?_⟩
    obtain ⟨_,hit⟩ := all i.val i.property
    exact hit
  rintro ⟨k,all⟩
  exact ⟨d,rfl,k,fun x h => ⟨h,all _⟩⟩

theorem critical (k : costly d) :
    Critical (order (individual (one d))) (origin d) (order (individual (one d))).root (erased (individual (one d))) := by
  have bad := (impact d (fun _ => True)).mpr ⟨k,fun _ => trivial⟩
  refine ⟨bad.1,bad.2,?_⟩
  intro i
  by_contra no
  have old := (affectedOnly d _ (fun j => j ≠ i)).mpr (before (one d) _)
  exact (impact d (fun j => j ≠ i)).mp ⟨old,no⟩ |>.2 i rfl

/-- Testing all strict subrequests and then the entire request.
What is rejected is a representation that freezes the descriptions
of both actions, not every possible stable comparison. -/
theorem testAgain {Z : Type v} (k : costly d) (q : Partner d → Prop) (p : Bool → Z) :
    ¬fixedLabelEnds p (JointDecision.trials (critical k) q) ↔ full q :=
  fixedIff (critical k) q p

end JointDecision.Attempts.Futures.Handoff
