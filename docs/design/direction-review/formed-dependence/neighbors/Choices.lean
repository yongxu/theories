import Turns
import Mathlib.Data.Finset.Card

open Finset Intrinsic
namespace Alternatives

/-- One class of processes, with no pair relation in the input. -/
structure Family (α : Type*) where
  ok : Finset α → Prop
  empty : ok ∅
  single : ∀ a, ok {a}
  down : ∀ {s t}, s ⊆ t → ok t → ok s

namespace Family
variable {α : Type*} [DecidableEq α] (F : Family α)
abbrev State := {s // F.ok s}

def system : System F.State where
  root := ⟨∅,F.empty⟩
  step s t := ∃ e, e ∉ s.val ∧ t.val = insert e s.val

/-- This process belongs to the earlier unlabeled reconstruction theorem.
All necessary precedence among different single additions is absent. -/
def presentation : System.Presentation F.system α where
  net := ⟨fun _ _ => False, fun _ => id, fun p _ => p⟩
  seen x e := e ∈ x.val
  empty e := notMem_empty e
  finite x := ⟨x.val.toList,fun _ h => mem_toList.mpr h⟩
  ext h := Subtype.ext (Finset.ext h)
  visible e := ⟨⟨{e},F.single e⟩,mem_singleton_self e⟩
  down _ _ _ p := p.elim
  realize x U sub _ := by
    classical
    refine ⟨⟨x.val.filter U,F.down (filter_subset _ _) x.property⟩, fun e => ?_⟩
    exact mem_filter.trans ⟨And.right,fun h => ⟨sub e h,h⟩⟩
  step_iff s t := by
    change (∃ e, e ∉ s.val ∧ t.val = insert e s.val) ↔ _
    constructor
    · rintro ⟨e,h,g⟩
      refine ⟨e,h,fun f => ?_⟩
      simp only [g, mem_insert, or_comm]
    · rintro ⟨e,h,g⟩
      exact ⟨e,h,Finset.ext fun f => by rw [mem_insert,or_comm]; exact g f⟩

theorem laws : F.system.Laws := F.presentation.laws

theorem reaches (s t : F.State) : F.system.Reach s t ↔ s.val ⊆ t.val :=
  F.presentation.reach_iff s t

theorem jointly (s t : F.State) : F.system.Bounded s t ↔ F.ok (s.val ∪ t.val) := by
  constructor
  · rintro ⟨u,hs,ht⟩
    exact F.down (union_subset ((F.reaches s u).mp hs) ((F.reaches t u).mp ht)) u.property
  · intro h
    let u : F.State := ⟨_,h⟩
    exact ⟨u,(F.reaches s u).mpr subset_union_left,(F.reaches t u).mpr subset_union_right⟩

/-- The test that can be performed from s in the growth process. -/
def Allows (s : Finset α) (e : α) := e ∉ s ∧ F.ok (insert e s)

theorem allowed (x : F.State) (e : α) :
    F.Allows x.val e ↔ ∃ y, F.system.step x y ∧ e ∈ y.val ∧ e ∉ x.val := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨⟨_,h⟩,⟨e,n,rfl⟩,mem_insert_self _ _,n⟩
  · rintro ⟨y,⟨a,_,g⟩,m,n⟩
    rw [g,mem_insert] at m
    rw [m.resolve_right n]
    exact ⟨by rwa [← m.resolve_right n], g ▸ y.property⟩

/-- A direct characterization of the intrinsic unmatched corner. -/
theorem edge (s t : F.State) :
    F.system.Neighbor s t ↔
    ∃ k a b, a ∉ k ∧ b ∉ k ∧ s.val = insert a k ∧ t.val = insert b k ∧
      ¬F.ok (s.val ∪ t.val) := by
  constructor
  · intro h
    obtain ⟨u,p,q⟩ := h.2.1
    have n := (F.laws.exclusive p q).mp h
    obtain ⟨a,ha,ga⟩ := p
    obtain ⟨b,hb,gb⟩ := q
    exact ⟨u.val,a,b,ha,hb,ga,gb,fun y => n ((F.jointly s t).mpr y)⟩
  · rintro ⟨k,a,b,na,nb,ga,gb,n⟩
    let u : F.State := ⟨k,F.down (subset_insert _ _) (ga ▸ s.property : F.ok (insert a k))⟩
    exact (F.laws.exclusive (x := u) (a := s) (b := t) ⟨a,na,ga⟩ ⟨b,nb,gb⟩).mpr
      (fun y => n ((F.jointly s t).mp y))

theorem replace {k : Finset α} {a b : α} (na : a ∉ k) (nb : b ∉ k)
    (p : F.ok (insert a k)) (q : F.ok (insert b k)) (n : ¬F.ok (insert b (insert a k))) :
    F.system.Neighbor ⟨_,p⟩ ⟨_,q⟩ := by
  apply (F.edge _ _).mpr
  refine ⟨k,a,b,na,nb,rfl,rfl,?_⟩
  change ¬F.ok (insert a k ∪ insert b k)
  rwa [show insert a k ∪ insert b k = insert b (insert a k) by
    ext; simp only [mem_union,mem_insert]; grind]

theorem level {s t : F.State} (h : F.system.Neighbor s t) : s.val.card = t.val.card := by
  obtain ⟨k,a,b,na,nb,ga,gb,_⟩ := (F.edge _ _).mp h
  rw [ga,gb,card_insert_of_notMem na,card_insert_of_notMem nb]

end Family
end Alternatives
