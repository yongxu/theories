import Metric

/-! A local family extracted at *any* state of the unlabeled system.
Only immediate alternatives at the cut are varied. Their common past,
and events newly enabled by them, need not be trivial. -/
open Alternatives Finset
namespace Intrinsic.System
variable {S : Type*} {D : System S} {x : S}

abbrev OptionAt (D : System S) (x : S) := {a // D.step x a}

def front (D : System S) (x : S) : Family (D.OptionAt x) where
  ok A := ∃ t, D.Reach x t ∧ ∀ a ∈ A, D.Reach a.val t
  empty := ⟨x,.refl _, by simp⟩
  single a := ⟨a.val,.ofStep a.property,by
    intro b m; rw [mem_singleton.mp m]; exact .refl _⟩
  down sub := fun ⟨t,p,q⟩ => ⟨t,p,fun a m => q a (sub m)⟩

abbrev Cut (D : System S) (x : S) := (D.front x).State

def Content (A : D.Cut x) (f : D.Event) :=
  D.Present x f ∨ ∃ a ∈ A.val, D.Present a.val f

namespace Laws
variable (h : D.Laws) {A B : D.Cut x}

include h

theorem content_realized (A : D.Cut x) : ∃ u, ∀ f, D.Present u f ↔ Content A f := by
  obtain ⟨t,p,q⟩ := A.property
  apply h.presentation.realize t (Content A)
  · intro f hf
    rcases hf with u | ⟨a,m,u⟩
    · exact (h.reach_iff_present _ _).mp p f u
    · exact (h.reach_iff_present _ _).mp (q a m) f u
  · intro f g e hg
    rcases hg with u | ⟨a,m,u⟩
    · exact .inl (h.presentation.down x e u)
    · exact .inr ⟨a,m,h.presentation.down _ e u⟩

noncomputable def place (A : D.Cut x) := Classical.choose (h.content_realized A)

theorem content (A : D.Cut x) (f : D.Event) :
    D.Present (h.place A) f ↔ Content A f := Classical.choose_spec (h.content_realized A) f

theorem least (A : D.Cut x) (u : S) : D.Reach (h.place A) u ↔
    D.Reach x u ∧ ∀ a ∈ A.val, D.Reach a.val u := by
  rw [h.reach_iff_present]
  constructor
  · intro p
    exact ⟨(h.reach_iff_present _ _).mpr (fun f m => p f ((h.content A f).mpr (.inl m))),
      fun a e => (h.reach_iff_present _ _).mpr
        (fun f m => p f ((h.content A f).mpr (.inr ⟨a,e,m⟩)))⟩
  · intro g f m
    rcases (h.content A f).mp m with b | ⟨a,i,b⟩
    · exact (h.reach_iff_present _ _).mp g.1 f b
    · exact (h.reach_iff_present _ _).mp (g.2 a i) f b

/-- Two alternatives adding the same new event are the same successor. -/
theorem same_option {a b : D.OptionAt x} {f : D.Event} (n : ¬D.Present x f)
    (p : D.Present a.val f) (q : D.Present b.val f) : a = b :=
  Subtype.ext (h.join_unique (h.join_of_new a.property p n) (h.join_of_new b.property q n))

theorem reads (A : D.Cut x) (a : D.OptionAt x) :
    D.Reach a.val (h.place A) ↔ a ∈ A.val := by
  constructor
  · intro g
    obtain ⟨f,n,p⟩ := (h.step_iff_adds _ _).mp a.property
    have atA := (h.reach_iff_present _ _).mp g f ((p f).mpr (.inr rfl))
    obtain ⟨b,m,q⟩ := ((h.content _ _).mp atA).resolve_left n
    rw [h.same_option (a := a) (b := b) n ((p f).mpr (.inr rfl)) q]
    exact m
  · exact (h.least A _).mp (.refl _) |>.2 a

theorem place_inj : Function.Injective (h.place (x := x)) := by
  intro A B e
  exact Subtype.ext (Finset.ext fun a => by rw [← h.reads,← h.reads,e])

theorem joint [DecidableEq (D.OptionAt x)] (A B : D.Cut x) :
    D.Bounded (h.place A) (h.place B) ↔ (D.front x).ok (A.val ∪ B.val) := by
  constructor
  · rintro ⟨t,p,q⟩
    have u := (h.least A t).mp p
    have v := (h.least B t).mp q
    exact ⟨t,u.1,fun a m => (mem_union.mp m).elim (u.2 a) (v.2 a)⟩
  · rintro ⟨t,p,q⟩
    exact ⟨t,(h.least A t).mpr ⟨p,fun a m => q a (mem_union_left _ m)⟩,
      (h.least B t).mpr ⟨p,fun a m => q a (mem_union_right _ m)⟩⟩

variable [DecidableEq (D.OptionAt x)]

theorem actual_step : (D.front x).system.step A B ↔ D.step (h.place A) (h.place B) := by
  constructor
  · rintro ⟨a,n,e⟩
    have sub : A.val ⊆ B.val := e.symm ▸ subset_insert _ _
    have r := (h.least B _).mp (.refl _)
    have j : D.Join a.val (h.place A) (h.place B) := by
      refine ⟨r.2 a (by rw [e]; simp),
        (h.least A _).mpr ⟨r.1,fun b m => r.2 b (sub m)⟩,?_⟩
      intro t l k
      have w := (h.least A t).mp k
      refine (h.least B t).mpr ⟨w.1,fun b m => ?_⟩
      rw [e,mem_insert] at m
      exact m.elim (fun eq => eq.symm ▸ l) (w.2 b)
    exact h.transport_step a.property ((h.least A _).mp (.refl _)).1
      (fun p => n ((h.reads A a).mp p)) j
  · intro e
    obtain ⟨f,n,p⟩ := (h.step_iff_adds _ _).mp e
    have nx : ¬D.Present x f := fun m => n ((h.content _ _).mpr (.inl m))
    obtain ⟨a,m,r⟩ := ((h.content _ _).mp ((p f).mpr (.inr rfl))).resolve_left nx
    refine ⟨a,fun l => n ((h.content A f).mpr (.inr ⟨a,l,r⟩)),Finset.ext fun b => ?_⟩
    rw [mem_insert]
    constructor
    · intro mb
      by_cases l : b ∈ A.val
      · exact .inr l
      obtain ⟨g,ng,q⟩ := (h.step_iff_adds _ _).mp b.property
      have bg := (q g).mpr (.inr rfl)
      have gb := (h.content B g).mpr (.inr ⟨b,mb,bg⟩)
      rcases (p g).mp gb with prev | rfl
      · obtain ⟨c,mc,cp⟩ := ((h.content A g).mp prev).resolve_left ng
        exact .inr ((h.same_option (a := b) (b := c) ng bg cp).symm ▸ mc)
      · exact .inl (h.same_option nx bg r)
    · rintro (rfl|l)
      · exact m
      · exact (h.reads B b).mp (((h.reads A b).mpr l).trans (.ofStep e))

/-- A common lower corner in the original process cannot leave the cut. -/
theorem corner {u : S} (p : D.step u (h.place A)) (q : D.step u (h.place B))
    (ne : h.place A ≠ h.place B) : ∃ C : D.Cut x, h.place C = u := by
  let C : D.Cut x := ⟨A.val ∩ B.val,(D.front x).down inter_subset_left A.property⟩
  have atA : D.Reach (h.place C) (h.place A) := (h.least C _).mpr
    ⟨((h.least A _).mp (.refl _)).1,fun a m => (h.reads _ _).mpr (mem_inter.mp m).1⟩
  have atB : D.Reach (h.place C) (h.place B) := (h.least C _).mpr
    ⟨((h.least B _).mp (.refl _)).1,fun a m => (h.reads _ _).mpr (mem_inter.mp m).2⟩
  have le : D.Reach u (h.place C) := by
    apply (h.reach_iff_present _ _).mpr
    intro f m
    apply (h.content C f).mpr
    by_cases n : D.Present x f
    · exact .inl n
    obtain ⟨a,ma,r⟩ := ((h.content A f).mp
      ((h.reach_iff_present _ _).mp (.ofStep p) f m)).resolve_left n
    obtain ⟨b,mb,s⟩ := ((h.content B f).mp
      ((h.reach_iff_present _ _).mp (.ofStep q) f m)).resolve_left n
    have e := h.same_option (a := a) (b := b) n r s
    exact .inr ⟨a,mem_inter.mpr ⟨ma,e.symm ▸ mb⟩,r⟩
  exact ⟨C,((h.atomic p).2.2 _ le atA).resolve_right
    (fun e => h.fork_not_reach p q ne (e ▸ atB))⟩

theorem actual_neighbor :
    (D.front x).system.Neighbor A B ↔ D.Neighbor (h.place A) (h.place B) := by
  have j := (h.joint A B).trans ((D.front x).jointly A B).symm
  constructor
  · intro e
    obtain ⟨C,p,q⟩ := e.2.1
    exact (h.exclusive (h.actual_step.mp p) (h.actual_step.mp q)).mpr
      (fun r => ((D.front x).laws.exclusive p q).mp e (j.mp r))
  · intro e
    obtain ⟨u,p,q⟩ := e.2.1
    obtain ⟨C,rfl⟩ := h.corner p q e.1
    exact ((D.front x).laws.exclusive (h.actual_step.mpr p) (h.actual_step.mpr q)).mpr
      (fun r => (h.exclusive p q).mp e (j.mpr r))

/-- An old alternative remains addable precisely when an actual next step
in the original process can first make that alternative part of the past. -/
theorem actual_test (A : D.Cut x) (a : D.OptionAt x) :
    (D.front x).Allows A.val a ↔ ¬D.Reach a.val (h.place A) ∧
      ∃ t, D.step (h.place A) t ∧ D.Reach a.val t := by
  rw [(D.front x).allowed]
  constructor
  · rintro ⟨B,p,m,n⟩
    exact ⟨fun e => n ((h.reads _ _).mp e),h.place B,h.actual_step.mp p,(h.reads _ _).mpr m⟩
  · rintro ⟨n,t,p,g⟩
    have q := (h.least A t).mp (.ofStep p)
    have ok : (D.front x).ok (insert a A.val) :=
      ⟨t,q.1,fun b m => (mem_insert.mp m).elim (fun e => e.symm ▸ g) (q.2 b)⟩
    have na : a ∉ A.val := fun e => n ((h.reads _ _).mpr e)
    exact ⟨⟨_,ok⟩,⟨a,na,rfl⟩,mem_insert_self _ _,na⟩

end Laws
end Intrinsic.System
