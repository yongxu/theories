import NaturalComparison

/-! A common valence bound and failure of every linear bound in the
feedback clock on the full growth tables. -/
namespace Pulse
noncomputable section
open Return Matrix Finset
open scoped Classical

theorem Padding.degree {I J A B : Type*} [Fintype J] [Fintype B] {r : I → A} {c : J → B}
    {X : Matrix I J ℝ} {Y : Matrix A B ℝ} (p : Padding r c X Y)
    {d : ℕ} (le : ∀ i, (univ.filter fun j => X i j ≠ 0).card ≤ d) (a : A) :
    (univ.filter fun b => Y a b ≠ 0).card ≤ d := by
  by_cases h : a ∈ Set.range r
  · obtain ⟨i,rfl⟩ := h
    have sub : (univ.filter fun b => Y (r i) b ≠ 0) ⊆
        (univ.filter fun j => X i j ≠ 0).image c := by
      intro b w
      have nz := (mem_filter.mp w).2
      by_cases z : b ∈ Set.range c
      · obtain ⟨j,rfl⟩ := z
        rw [p.matched] at nz
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,nz⟩,rfl⟩
      exact (nz (p.off_col _ z _)).elim
    exact (card_le_card sub).trans (card_image_le.trans (le i))
  · simp [p.off_row _ h]

def Sparse {A : Type} [Fintype A] (B : Matrix A A ℝ) :=
  (∀ i j, B i j ≠ 0 → B i j = 1/4) ∧
  (∀ i, (univ.filter fun j => B i j ≠ 0).card ≤ 2) ∧
  (∀ j, (univ.filter fun i => B i j ≠ 0).card ≤ 5)

namespace Track
variable {V E : Type} [Fintype V] [Fintype E] (G : Track V E)
  [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem sparse_whole : Sparse (G.whole allRows) := by
  have p := G.complete_table
  refine ⟨?_,p.degree (fun i => (G.two i).le),p.flip.degree G.five⟩
  intro i j h
  simp only [whole,Growth.seed,smul_apply,of_apply,smul_eq_mul] at *
  split <;> simp_all

omit [DecidableEq E] in
theorem sparse_kept : Sparse (G.whole kept) := by
  have h := G.sparse_whole
  have emb := G.comparison
  have pull (f : (G.history allRows).State → ℝ) :
      (univ.filter fun x => f (G.includeState x) ≠ 0).card ≤
        (univ.filter fun x => f x ≠ 0).card := by
    rw [← card_image_of_injective _ G.inclusion_injective]
    apply card_le_card
    intro a p
    obtain ⟨y,b,rfl⟩ := mem_image.mp p
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b).2⟩
  have get (i j) : G.whole kept i j = G.whole allRows (G.includeState i) (G.includeState j) := by
    have z := emb.matched i j
    rw [scale,of_apply,factor,if_neg ((G.only_one _).mp (Set.mem_range_self i)),one_mul] at z
    exact z.symm
  refine ⟨fun i j => ?_,fun i => ?_,fun j => ?_⟩
  · rw [get]
    exact h.1 _ _
  · simp only [get]
    exact (pull (G.whole allRows (G.includeState i))).trans (h.2.1 _)
  · simp only [get]
    exact (pull (fun i => G.whole allRows i (G.includeState j))).trans (h.2.2 _)

theorem beyond_linear (v b : ℕ) :
    ∃ (U F : Type) (_ : Fintype U) (_ : Fintype F) (_ : DecidableEq U) (_ : DecidableEq F)
    (H : Track U F) (n : ℕ),
      let A := H.whole allRows
      let X := H.whole kept
      let i := H.finalRow allRows here
      let k := H.finalRow allRows there
      let j := H.finalRow kept here
      Sparse A ∧ Sparse X ∧ Contractive A ∧ Contractive X ∧
      Padding H.includeState H.includeState X (scale A k 0) ∧
      Beyond A (v*n+b+1) i k ∧ (∃ q, Route A q i k) ∧
      ∀ t, n ≤ t → 1/8 < strength X j t - strength A i t ∧ Requires A i k t (v*n+b+1) := by
  let m := 15*v+b+5
  have p : 4 ≤ m := by unfold m; omega
  obtain ⟨U,F,u,f,a,c,H,ca,cx,off,way,gap⟩ := full_growth m
  refine ⟨U,F,u,f,a,c,H,4*m+9,?_⟩
  intro A X i k j
  have le : v*(4*m+9)+b+1 ≤ 2^m := by
    apply le_trans _ (Path.grow p)
    have major : 15*v+b+4 < m := by unfold m; omega
    nlinarith [Nat.mul_le_mul_left v (show 4*m+9 ≤ 15*m by omega)]
  have far : Beyond A (v*(4*m+9)+b+1) i k := fun q small => off q (small.trans_le le)
  refine ⟨H.sparse_whole,H.sparse_kept,ca,cx,H.comparison,far,way,fun t time => ?_⟩
  obtain ⟨d,eq,_⟩ := gap t time
  exact ⟨d,depth_of_gap far (eq ▸ d)⟩

end Track
end
end Pulse
