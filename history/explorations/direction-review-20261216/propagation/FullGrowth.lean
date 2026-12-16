import WholeTable
import PaddedBounds

/-! Two legitimate growth systems. Iterate *all* their rows and columns
with the same gain. A passive reading suffices. An approximate local
implementation on the common padded space still needs long depth. -/
namespace Pulse
noncomputable section
open Matrix Return
open scoped Classical

/-- Half the squared length of one current row. -/
def strength {I J : Type*} [Fintype I] [Fintype J] (X : Matrix I J ℝ) (i : I) (t : ℕ) :=
  response (update^[t] X) i i

theorem strength_read {I J : Type*} [Fintype I] [Fintype J] (X : Matrix I J ℝ)
    (i : I) (t : ℕ) :
    strength X i t = (∑ j, (update^[t] X i j)^2) / 2 := by
  simp only [strength,entry,sq]

def Requires {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (X : Matrix I J ℝ) (i k : I) (t d : ℕ) :=
  ∀ (M : Type) (L : Layers X M) (read : M → ℝ) (n : ℕ),
    |read (L.mem n X i) - strength X i t| ≤ 1/16 →
    |read (L.mem n (scale X k 0) i) - strength (scale X k 0) i t| ≤ 1/16 → d ≤ n

theorem depth_of_gap {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {X : Matrix I J ℝ} {i k : I} {t d : ℕ} (off : Beyond X d i k)
    (diff : 1/8 < strength (scale X k 0) i t - strength X i t) : Requires X i k t d := by
  intro M L read n l r
  by_contra! less
  have eq := local_depth (t := n) (i := i) (k := k) L 0 (fun q z => off q (by omega))
  rw [eq] at l
  rw [abs_le] at l r
  linarith

namespace Track
variable {V E : Type} [Fintype V] [Fintype E] (G : Track V E)
  [DecidableEq V] [DecidableEq E]

abbrev kept {E : Type} (i : Row E) := i ≠ there
abbrev allRows {E : Type} (_ : Row E) := True

omit [DecidableEq E] in
theorem complete_table :
    Padding (G.finalRow allRows) (G.predecessor allRows) G.pairs (G.whole allRows) :=
  G.all_pairs ▸ G.padded allRows (by simp [allRows])

theorem smaller_table :
    Padding (G.finalRow kept) (G.predecessor kept) G.cut (G.whole kept) :=
  G.one_less ▸ G.padded kept (fun _ h => h)

theorem same_local_row (t : ℕ) (j : Col V) :
    update^[t] (G.whole kept) (G.finalRow kept here) (G.predecessor kept j) =
      update^[t] (scale (G.whole allRows) (G.finalRow allRows there) 0)
        (G.finalRow allRows here) (G.predecessor allRows j) := by
  rw [(G.smaller_table.rounds t).matched,((G.complete_table.scale_map there 0).rounds t).matched]
  rfl

theorem full_growth (m : ℕ) :
    ∃ (U F : Type) (_ : Fintype U) (_ : Fintype F) (_ : DecidableEq U) (_ : DecidableEq F)
    (H : Track U F),
      let A := H.whole allRows
      let X := H.whole kept
      let i := H.finalRow allRows here
      let k := H.finalRow allRows there
      let j := H.finalRow kept here
      Contractive A ∧ Contractive X ∧
      Beyond A (2^m) i k ∧ (∃ q, Route A q i k) ∧
      ∀ t, 4*m+9 ≤ t → 1/8 < strength X j t - strength A i t ∧
        strength X j t = strength (scale A k 0) i t ∧ Requires A i k t (2^m) := by
  obtain ⟨U,F,u,f,a,c,H,_,off,route,h⟩ := family m
  refine ⟨U,F,u,f,a,c,H,?_⟩
  intro A X i k j
  have p := H.complete_table
  have q := H.smaller_table
  have far : Beyond A (2^m) i k := fun n l path => off n l ((p.route _ _ _).mp path)
  obtain ⟨d,way⟩ := route
  refine ⟨p.bound H.contracts.1,q.bound H.contracts.2,far,⟨d,(p.route _ _ _).mpr way⟩,?_⟩
  intro t time
  have large := h t time
  have blank (v : Row F) : H.cut v none = 0 := by simp [cut,scale,empty]
  rw [reads H.empty,reads blank] at large
  have same : strength X j t = strength (scale A k 0) i t := by
    unfold strength X j A k i
    rw [(q.rounds t).response_map.matched,((p.scale_map there 0).rounds t).response_map.matched]
    rfl
  have gap : 1/8 < strength X j t - strength A i t := by
    unfold strength X j A i
    rw [(q.rounds t).response_map.matched,(p.rounds t).response_map.matched]
    linarith
  exact ⟨gap,same,depth_of_gap far (by rw [← same]; exact gap)⟩

end Track
end
end Pulse
