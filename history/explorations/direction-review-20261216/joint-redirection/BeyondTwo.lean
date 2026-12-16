import WhichCanAct

/-! The exact need for continued changes, on a hub of any cardinality.
Only the schedule of attempted contacts occurs on the right. -/
set_option autoImplicit false
namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I] {s : ℕ → I} {r : Relay I K} {m : I}

theorem firstChange (live : continues r s) (n : ℕ) :
    ∃ t, n ≤ t ∧ r.run s t = r.run s n ∧ r.run s (t+1) ≠ r.run s t := by
  classical
  have e := live n
  have ok := Nat.find_spec e
  refine ⟨Nat.find e,ok.1,sameUntil ok.1 ?_,ok.2⟩
  intro k nk lt
  by_contra ne
  exact Nat.find_min e lt ⟨nk,ne⟩

theorem afterChange (live : continues r s) (n : ℕ) (h : History (r.run s n) m) :
    ∃ t, n ≤ t ∧ s t ≠ (r.run s n).holder ∧ s t ≠ m ∧
      (r.run s (t+1)).holder = s t ∧ History (r.run s (t+1)) (r.run s n).holder := by
  obtain ⟨t,nt,eq,ne⟩ := firstChange live n
  rw [Relay.run,eq] at ne
  have both := (h.changes _).mp ne
  have move := h.moves ne
  refine ⟨t,nt,both.1,both.2,?_⟩
  rw [Relay.run,eq]
  exact ⟨move.2.1,move.1⟩

theorem threeAfter (h : History r m) (live : continues r s) (n : ℕ) :
    ∃ i j k, n ≤ i ∧ i < j ∧ j < k ∧ s j ≠ s i ∧ s k ≠ s i ∧ s k ≠ s j := by
  obtain ⟨_,start⟩ := h.reached s n
  obtain ⟨i,ni,_,_,first,one⟩ := afterChange live n start
  obtain ⟨j,ij,l,_,second,two⟩ := afterChange live (i+1) one
  obtain ⟨k,jk,r,q,_⟩ := afterChange live (j+1) two
  rw [first] at l q
  rw [second] at r
  exact ⟨i,j,k,ni,ij,jk,l,q,r⟩

theorem outsidePair {x y z : I} (yx : y ≠ x) (zx : z ≠ x) (zy : z ≠ y) (i j : I) :
    (x ≠ i ∧ x ≠ j) ∨ (y ≠ i ∧ y ≠ j) ∨ (z ≠ i ∧ z ≠ j) := by
  by_cases a : x = i
  · subst i
    by_cases b : y = j
    · subst j; exact .inr (.inr ⟨zx,zy⟩)
    · exact .inr (.inl ⟨yx,b⟩)
  by_cases b : x = j
  · subst j
    by_cases c : y = i
    · subst i; exact .inr (.inr ⟨zy,zx⟩)
    · exact .inr (.inl ⟨c,yx⟩)
  exact .inl ⟨a,b⟩

theorem History.exact (h : History r m) : continues r s ↔ beyondTwo s := by
  refine ⟨?_,h.uses s⟩
  intro live n a b
  obtain ⟨i,j,k,ni,ij,jk,x,y,z⟩ := threeAfter h live n
  rcases outsidePair x y z a b with e | e | e
  · exact ⟨i,ni,e⟩
  · exact ⟨j,by omega,e⟩
  · exact ⟨k,by omega,e⟩

end Division.Return
