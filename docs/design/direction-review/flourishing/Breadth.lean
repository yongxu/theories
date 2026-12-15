import Meeting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Arbitrary site sets. Two visits apiece. Count sites before a loss. -/
set_option autoImplicit false
namespace Meeting
open Finset
variable {P J : Type} [Fintype P] [Nontrivial P] [DecidableEq J]
variable (v : P → Finset J) (two : ∀ i, (v i).card = 2)
include two

omit [Nontrivial P] in
theorem unrestricted :
    (univ.biUnion v).card ≤ 2 * Fintype.card P := by
  apply card_biUnion_le.trans
  simp [two, Nat.mul_comm]

theorem connectedBound (all : ∀ a b, Can (fun i j => j ∈ v i) a b) :
    (univ.biUnion v).card ≤ Fintype.card P + 1 := by
  classical
  -- Grow a set of people, paying at most one new site at each extension.
  let good (s : Finset P) := s.Nonempty ∧ (s.biUnion v).card ≤ s.card+1
  let pool := (univ : Finset P).powerset.filter good
  obtain ⟨a⟩ := (inferInstance : Nonempty P)
  have ok : {a} ∈ pool := by simp [pool,good,two]
  obtain ⟨s,hs,maximal⟩ := exists_max_image pool card ⟨_,ok⟩
  obtain ⟨⟨b,hb⟩,bound⟩ := (mem_filter.mp hs).2
  have full : ∀ k, k ∈ s := by
    intro k
    by_contra hk
    obtain ⟨j,i,l,hi,hl,ne⟩ := cuts.mp (all b k) (fun i => decide (i ∈ s))
      (by simp [hb,hk])
    have extend (p q : P) (hp : p ∈ s) (hq : q ∉ s) (x : j ∈ v p) (y : j ∈ v q) : False := by
      have pos : 0 < ((v q) ∩ s.biUnion v).card :=
        card_pos.mpr ⟨j,mem_inter.mpr ⟨y,mem_biUnion.mpr ⟨p,hp,x⟩⟩⟩
      have step := card_union_add_card_inter (v q) (s.biUnion v)
      have next : insert q s ∈ pool := by
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr (subset_univ _),insert_nonempty _ _,?_⟩
        rw [biUnion_insert,card_insert_of_notMem hq]
        have := two q
        omega
      have m := maximal _ next
      rw [card_insert_of_notMem hq] at m
      omega
    by_cases h : i ∈ s
    · exact extend i l h (by intro e; simp [h,e] at ne) hi hl
    · exact extend l i (by by_contra e; simp [h,e] at ne) h hl hi
  rw [show s = univ from eq_univ_of_forall full,card_univ] at bound
  exact bound

omit [Fintype P] in
/-- A private site makes its owner unreachable when their other site is lost. -/
theorem partners (h : Robust (fun i j => j ∈ v i)) (i : P) (j : J) (hit : j ∈ v i) :
    ∃ k, k ≠ i ∧ j ∈ v k := by
  classical
  obtain ⟨a,b,_,ab⟩ := card_eq_two.mp (two i)
  obtain ⟨lost,full⟩ : ∃ t, ∀ x ∈ v i, x ≠ t → x = j := by
    rw [ab] at hit
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with rfl|rfl
    · exact ⟨b,by simp [ab]⟩
    · exact ⟨a,by simp [ab]⟩
  obtain ⟨u,ne⟩ := exists_ne i
  obtain ⟨x,p,q,⟨hp,np⟩,⟨hq,nq⟩,dif⟩ :=
    cuts.mp (h lost i u) (fun k => decide (k = i)) (by simp [ne])
  by_cases pi : p = i
  · subst p
    exact ⟨q,fun eq => dif (by rw [eq]),full x hp np ▸ hq⟩
  · have qi : q = i := by by_contra z; simp [pi,z] at dif
    subst q
    exact ⟨p,pi,full x hq nq ▸ hp⟩

theorem lossBound (h : Robust (fun i j => j ∈ v i)) :
    (univ.biUnion v).card ≤ Fintype.card P ∧
    ((univ.biUnion v).card = Fintype.card P →
      ∀ j ∈ univ.biUnion v, (univ.filter fun i => j ∈ v i).card = 2) := by
  classical
  let sites := univ.biUnion v
  let deg (j : J) := (univ.filter fun i => j ∈ v i).card
  have lower : ∀ j ∈ sites, 2 ≤ deg j := by
    intro j hj
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp hj
    obtain ⟨k,ne,hk⟩ := partners v two h i j hit
    unfold deg
    exact (show ({k,i} : Finset P).card = 2 by simp [ne]).symm.le.trans
      (card_le_card (by simp [Finset.insert_subset_iff,hk,hit]))
  have sum : ∑ j ∈ sites, deg j = Fintype.card P * 2 := by
    simp only [deg,card_filter]
    rw [sum_comm]
    have each (i : P) : (∑ j ∈ sites, if j ∈ v i then 1 else 0 : ℕ) = 2 := by
      rw [← card_filter, show sites.filter (fun j => j ∈ v i) = v i from
        Finset.ext fun j => ⟨fun hj => (mem_filter.mp hj).2,
          fun hj => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hj⟩,hj⟩⟩,two]
    simp [each]
  have cap : ∑ _j ∈ sites, (2 : ℕ) = sites.card * 2 := by simp
  have total := sum_le_sum lower
  rw [cap,sum] at total
  change sites.card ≤ _ ∧ (sites.card = _ → ∀ j ∈ sites, deg j = 2)
  refine ⟨by omega, ?_⟩
  intro eq j hj
  have strict (lt : 2 < deg j) : False := by
    have bad := sum_lt_sum lower ⟨j,hj,lt⟩
    rw [cap,sum,eq] at bad
    exact (Nat.lt_irrefl _) bad
  exact (lower j hj).antisymm (Nat.le_of_not_gt strict) |>.symm

omit [Fintype P] [Nontrivial P] in
theorem directBound :
    (∀ lost a b, Direct (lose (fun i j => j ∈ v i) lost) a b) ↔
      ∀ a b, v a = v b := by
  constructor
  · intro h a b
    by_cases e : a = b
    · exact congrArg _ e
    apply eq_of_subset_of_card_le _ ((two b).trans (two a).symm).le
    obtain ⟨x,y,_,he⟩ := card_eq_two.mp (two a)
    have one (t : J) : ∃ j, (j = x ∨ j = y) ∧ j ≠ t ∧ j ∈ v b := by
      obtain ⟨j,⟨vj,ne⟩,wk,_⟩ := (directIff e).mp (h t a b)
      exact ⟨j,by simpa [he] using vj,ne,wk⟩
    obtain ⟨u,hu,nu,vu⟩ := one x
    obtain ⟨w,hw,nw,vw⟩ := one y
    rw [he]
    simp [Finset.insert_subset_iff,← hu.resolve_left nu,← hw.resolve_right nw,vu,vw]
  · intro same t a b
    by_cases e : a = b
    · subst b; exact viaRoute .here
    apply (directIff e).mpr
    obtain ⟨x,y,ne,he⟩ := card_eq_two.mp (two a)
    by_cases k : x = t
    · exact ⟨y,by simp [lose,← same a b,he,← k,Ne.symm ne]⟩
    · exact ⟨x,by simp [lose,← same a b,he,k]⟩

end Meeting
