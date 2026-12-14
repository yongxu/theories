import Renewal
open Finset Intrinsic
namespace Alternatives
variable {α : Type*} [DecidableEq α]

/-- Witnessed within the same system. The input s is reachable. a and b
have no exchange path at s. A competing earlier pair can give them a
contact while both are still available, or leave both jointly possible. -/
structure Change (F : Family α) (s : Finset α) (a b p q : α) : Prop where
  prior : F.ok s
  apart : ∃ u v, F.AddsFrom s a u ∧ F.AddsFrom s b v ∧
    ¬∃ n, Family.Walk F.system u v n
  rivalry : F.Conflict s p q
  afterP : F.Conflict (insert p s) a b
  afterQ : F.Can (insert q s) [a,b]

theorem Change.not_augments {F : Family α} {s : Finset α} {a b p q : α}
    (z : Change F s a b p q) : ¬F.Augments := by
  obtain ⟨u,v,⟨_,m⟩,⟨_,n⟩,h⟩ := (F.intrinsic _ _ _).mp z.rivalry
  exact F.separates h (a := a) (b := b) (m.symm ▸ z.afterP) (n.symm ▸ z.afterQ)

/-- Full response on the original state space, not a graph of only a,b.
The states before and after p differ. No signal crosses from one age to another. -/
theorem Change.signal {F : Family α} [Fintype F.State] {s : Finset α} {a b p q : α}
    (z : Change F s a b p q) :
    ∃ u v u' v' : F.State, F.AddsFrom s a u ∧ F.AddsFrom s b v ∧
      F.AddsFrom (insert p s) a u' ∧ F.AddsFrom (insert p s) b v' ∧
      F.system.step u u' ∧ F.system.step v v' ∧
      (∀ n, F.system.pulse v n u = 0) ∧ 0 < F.system.pulse v' 1 u' := by
  obtain ⟨u,v,m,n,off⟩ := z.apart
  obtain ⟨u',v',k,l,h⟩ := (F.intrinsic _ _ _).mp z.afterP
  refine ⟨u,v,u',v',m,n,k,l,⟨p,?_,?_⟩,⟨p,?_,?_⟩,?_,?_⟩
  · rw [m.2,mem_insert]
    exact fun e => e.elim (fun r => k.1 (mem_insert.mpr (.inl r.symm))) z.rivalry.1.1
  · rw [k.2,m.2,insert_comm]
  · rw [n.2,mem_insert]
    exact fun e => e.elim (fun r => l.1 (mem_insert.mpr (.inl r.symm))) z.rivalry.1.1
  · rw [l.2,n.2,insert_comm]
  · exact fun _ => System.silent F.laws (fun i _ path => off ⟨i,path⟩)
  · apply System.first F.laws (.next h (.stop _))
    intro i hi
    have eq : i = 0 := by omega
    subst i
    have same : ∀ r t : F.State, Family.Walk F.system r t 0 → r = t := by
      intro r t path
      cases path; rfl
    exact fun path => h.1 (same _ _ path)

/-- A sufficient range for genuine rewiring. The bound on *all* other
weights is what rules out hidden detours at the earlier state. -/
theorem changes (w : α → Nat) (B : Nat) (cost : ∀ i, w i ≤ B)
    (s : Finset α) {a b p q : α} (na : a ∉ s) (nb : b ∉ s) (np : p ∉ s) (nq : q ∉ s)
    (ab : a ≠ b) (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q) (pq : p ≠ q)
    (room : ∀ i, w i + (w a + ∑ j ∈ s, w j) ≤ B)
    (both : w b + (w p + ∑ j ∈ s, w j) ≤ B)
    (exclusive : B < w q + (w p + ∑ j ∈ s, w j))
    (low : w b + (w a + (w q + ∑ j ∈ s, w j)) ≤ B)
    (high : B < w b + (w a + (w p + ∑ j ∈ s, w j))) :
    Change (budget w B cost) s a b p q := by
  let F := budget w B cost
  have ra := room p
  have x : F.ok (insert a s) := by
    change (∑ j ∈ insert a s, w j) ≤ B
    rw [sum_insert na]; omega
  have y : F.ok (insert b s) := by
    change (∑ j ∈ insert b s, w j) ≤ B
    rw [sum_insert nb]; omega
  refine ⟨F.down (subset_insert _ _) x,
    ⟨⟨_,x⟩,⟨_,y⟩,⟨na,rfl⟩,⟨nb,rfl⟩,F.no_path ?_ ?_⟩,?_,?_,?_⟩
  · intro e
    have eq : insert a s = insert b s := congrArg Subtype.val e
    have m : a ∈ insert b s := by rw [← eq]; exact mem_insert_self _ _
    exact ab ((mem_insert.mp m).resolve_right na)
  · intro i
    change (∑ j ∈ insert i (insert a s), w j) ≤ B
    by_cases m : i ∈ insert a s
    · rw [insert_eq_of_mem m]; exact x
    · rw [sum_insert m,sum_insert na]; exact room i
  · apply (squeeze w B cost s np nq pq).mpr
    exact ⟨by omega,by omega,exclusive⟩
  · apply (squeeze w B cost (insert p s) (by simp [na,ap]) (by simp [nb,bp]) ab).mpr
    rw [sum_insert np]
    exact ⟨by omega,both,high⟩
  · have k : a ∉ insert q s := by simp [na,aq]
    have l : b ∉ insert a (insert q s) := by simp [nb,bq,ab.symm]
    refine ⟨⟨k,?_⟩,⟨l,?_⟩,trivial⟩
    · change (∑ j ∈ insert a (insert q s), w j) ≤ B
      rw [sum_insert k,sum_insert nq]; omega
    · change (∑ j ∈ insert b (insert a (insert q s)), w j) ≤ B
      rw [sum_insert l,sum_insert k,sum_insert nq]; exact low

/-- All pairs are initially possible. At total usage 3, the very same
budget can make the two unit alternatives exclude one another. -/
def price (i : Fin 5) : Nat := if i = 0 ∨ i = 1 then 1 else if i = 2 then 4 else 3
theorem cheap (i : Fin 5) : price i ≤ 8 := by unfold price; split_ifs <;> decide
def five := budget price 8 cheap

theorem realized :
    (∀ i j, five.ok {i,j}) ∧ Change five {4} 0 1 2 3 := by
  refine ⟨by unfold five budget; decide, ?_⟩
  exact changes price 8 cheap {4} (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Alternatives
