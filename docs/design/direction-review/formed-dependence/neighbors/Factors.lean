import Metric

/-! Separation of future possibilities, not just absence of current edges. -/
open Alternatives.Family
namespace Intrinsic.System
variable {S T : Type*} (D : System S) (E : System T)

/-- Independent composition: either factor may take its own step, without
consulting or modifying the other one. -/
def independent : System (S × T) where
  root := (D.root,E.root)
  step p q := (D.step p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ E.step p.2 q.2)

theorem factor {p q : S × T} (h : (D.independent E).Neighbor p q) :
    (D.Neighbor p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ E.Neighbor p.2 q.2) := by
  obtain ⟨ne,⟨r,(⟨a,b⟩|⟨a,b⟩),(⟨c,d⟩|⟨c,d⟩)⟩,no⟩ := h
  · have e := b.symm.trans d
    refine .inl ⟨⟨fun k => ne (Prod.ext k e),⟨r.1,a,c⟩,?_⟩,e⟩
    rintro ⟨z,m,n⟩
    exact no ⟨(z,q.2),.inl ⟨m,e⟩,.inl ⟨n,rfl⟩⟩
  · exact (no ⟨(p.1,q.2),.inr ⟨rfl,b ▸ d⟩,.inl ⟨c ▸ a,rfl⟩⟩).elim
  · exact (no ⟨(q.1,p.2),.inl ⟨a ▸ c,rfl⟩,.inr ⟨rfl,d ▸ b⟩⟩).elim
  · have e := a.symm.trans c
    refine .inr ⟨e,⟨fun k => ne (Prod.ext e k),⟨r.2,b,d⟩,?_⟩⟩
    rintro ⟨z,m,n⟩
    exact no ⟨(q.1,z),.inr ⟨e,m⟩,.inr ⟨rfl,n⟩⟩

theorem project {p q : S × T} {n : Nat} (w : Walk (D.independent E) p q n) :
    ∃ i j, i+j = n ∧ Walk D p.1 q.1 i ∧ Walk E p.2 q.2 j := by
  induction w with
  | stop => exact ⟨0,0,rfl,.stop _,.stop _⟩
  | next e _ ih =>
    obtain ⟨i,j,rfl,u,v⟩ := ih
    rcases D.factor E e with ⟨h,r⟩|⟨r,h⟩
    · exact ⟨i+1,j,by omega,.next h u,r.symm ▸ v⟩
    · exact ⟨i,j+1,rfl,r.symm ▸ u,.next h v⟩

/-- No amount of independent evolution produces an exchange between
alternatives for which either component lacks even a comparison path. -/
theorem separated {p q : S × T}
    (no : (¬∃ i, Walk D p.1 q.1 i) ∨ (¬∃ j, Walk E p.2 q.2 j)) :
    ¬∃ n, Walk (D.independent E) p q n := by
  rintro ⟨_,path⟩
  obtain ⟨i,j,_,u,v⟩ := D.project E path
  exact no.elim (fun f => f ⟨i,u⟩) (fun f => f ⟨j,v⟩)

end Intrinsic.System
