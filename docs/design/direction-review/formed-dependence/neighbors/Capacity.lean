import Delay
import Mathlib.Data.Fintype.Powerset

open Finset Intrinsic
namespace Alternatives

/-- If relabeling has no effect even on arbitrary simultaneous choices,
either everything is allowed or a single cardinal threshold suffices. -/
def Anonymous {α : Type*} (F : Family α) :=
  ∀ s t, s.card = t.card → (F.ok s ↔ F.ok t)

theorem threshold {α : Type*} (F : Family α) (sym : Anonymous F) :
    (∀ s, F.ok s) ∨ ∃ k : Nat, ∀ s, F.ok s ↔ s.card ≤ k := by
  classical
  by_cases all : ∀ s, F.ok s
  · exact .inl all
  obtain ⟨s,ns⟩ := not_forall.mp all
  have ex : ∃ n : Nat, ∃ t, ¬F.ok t ∧ t.card = n := ⟨s.card,s,ns,rfl⟩
  let n := Nat.find ex
  obtain ⟨t,bad,eq⟩ := Nat.find_spec ex
  change t.card = n at eq
  have pos : 0 < n := by
    rw [← eq,card_pos,Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact bad F.empty
  refine .inr ⟨n-1, fun a => ⟨fun h => ?_,fun l => ?_⟩⟩
  · by_contra! lt
    obtain ⟨b,sub,card⟩ := exists_subset_card_eq (s := a) (n := n) (by omega)
    exact bad ((sym b t (card.trans eq.symm)).mp (F.down sub h))
  · by_contra no
    have lb : n ≤ a.card := Nat.find_min' ex ⟨a,no,rfl⟩
    omega

/-- k+1 instead of k so that every singleton is available. -/
def capacity (α : Type*) (k : Nat) : Family α where
  ok s := s.card ≤ k+1
  empty := by simp
  single _ := by simp
  down sub h := (card_le_card sub).trans h

namespace Capacity
variable {α : Type*} [DecidableEq α] {k : Nat}

theorem augments : (capacity α k).Augments := by
  intro s t _ ht lt
  obtain ⟨a,m,n⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨a,m,n,by change (insert a s).card ≤ k+1; rw [card_insert_of_notMem n]; exact lt.trans_le ht⟩

theorem stable : (capacity α k).Stable := (capacity α k).preserve augments

theorem full {a : (capacity α k).State} (m : a.val.card = k+1) (i : α) :
    ¬(capacity α k).Allows a.val i := by
  rintro ⟨n,h⟩
  change (insert i a.val).card ≤ k+1 at h
  rw [card_insert_of_notMem n,m] at h
  exact Nat.not_succ_le_self _ h

theorem terminal {a : (capacity α k).State} (m : a.val.card = k+1)
    (t : (capacity α k).State) : ¬(capacity α k).system.step a t := by
  rintro ⟨i,n,e⟩
  exact full m i ⟨n,e ▸ t.property⟩

/-- Below the threshold the whole level is edgeless. -/
theorem isolated {a b : (capacity α k).State} (m : a.val.card ≤ k) :
    ¬(capacity α k).system.Neighbor a b := by
  intro e
  obtain ⟨s,i,j,_,_,p,q,n⟩ := ((capacity α k).edge _ _).mp e
  apply n
  have eq : a.val ∪ b.val = insert j a.val := by rw [p,q]; ext; simp
  change (a.val ∪ b.val).card ≤ k+1
  rw [eq]
  exact (card_insert_le _ _).trans (Nat.succ_le_succ m)

theorem distance {a b : (capacity α k).State} (p : a.val.card = k+1) (q : b.val.card = k+1) :
    Family.Walk (capacity α k).system a b (b.val \ a.val).card ∧
    ∀ n, Family.Walk (capacity α k).system a b n → (b.val \ a.val).card ≤ n :=
  ⟨(capacity α k).geodesic stable (fun i => iff_of_false (full p i) (full q i)),
    fun _ path => (capacity α k).bound path⟩

private theorem stuck {s t : (capacity α k).State} (m : s.val.card ≤ k) (ne : s ≠ t) :
    ¬∃ n, Family.Walk (capacity α k).system s t n := by
  rintro ⟨n,path⟩
  cases path with
  | stop => exact ne rfl
  | next e _ => exact isolated m e

/-- One addition exposes a conflict between every two remaining
alternatives that were jointly possible one step earlier. -/
theorem switch (s : Finset α) (m : s.card + 1 = k) {a b c : α}
    (pa : a ∉ s) (pb : b ∉ s) (pc : c ∉ s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ x y z u v : (capacity α k).State,
      x.val = insert a s ∧ y.val = insert b s ∧ z.val = insert c s ∧
      (capacity α k).system.Below u v z ∧
      (capacity α k).system.step x u ∧ (capacity α k).system.step y v ∧
      (¬∃ n, Family.Walk (capacity α k).system x y n) ∧
      (capacity α k).system.Neighbor u v := by
  let F := capacity α k
  have ha : (insert a s).card = k := by rwa [card_insert_of_notMem pa]
  have hb : (insert b s).card = k := by rwa [card_insert_of_notMem pb]
  have hc : (insert c s).card = k := by rwa [card_insert_of_notMem pc]
  have na : a ∉ insert c s := by simp [pa,ac]
  have nb : b ∉ insert c s := by simp [pb,bc]
  have hu : (insert a (insert c s)).card = k+1 := by rw [card_insert_of_notMem na,hc]
  have hv : (insert b (insert c s)).card = k+1 := by rw [card_insert_of_notMem nb,hc]
  let x : F.State := ⟨insert a s,Nat.le_succ_of_le ha.le⟩
  let y : F.State := ⟨insert b s,Nat.le_succ_of_le hb.le⟩
  have ne : x ≠ y := by
    intro e
    have h : a ∈ y.val := (congrArg Subtype.val e) ▸ (mem_insert_self a s : a ∈ x.val)
    exact ab ((mem_insert.mp h).resolve_right pa)
  refine ⟨x,y,⟨insert c s,Nat.le_succ_of_le hc.le⟩,⟨_,hu.le⟩,⟨_,hv.le⟩,rfl,rfl,rfl,
    ⟨⟨a,na,rfl⟩,⟨b,nb,rfl⟩⟩,⟨c,by simp [x,pc,ac.symm],insert_comm _ _ _⟩,
    ⟨c,by simp [y,pc,bc.symm],insert_comm _ _ _⟩,?_,?_⟩
  · exact stuck ha.le ne
  · apply F.replace na nb
    intro h
    change (insert b (insert a (insert c s))).card ≤ k+1 at h
    rw [card_insert_of_notMem (by simp [ab.symm,nb]),hu] at h
    exact Nat.not_succ_le_self _ h

end Capacity
end Alternatives
