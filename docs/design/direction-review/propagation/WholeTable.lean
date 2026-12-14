import Padding
import PairResult

/-! Recover the entire square matrix of the growth system. All omitted
entries are actually zero. In particular no singleton becomes terminal
when the last cross-connection is removed. -/
namespace Pulse.Track
noncomputable section
open Matrix Return Alternatives Finset
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] (G : Track V E)
  [DecidableEq V] (live : Row E → Prop)

def whole := (1/4:ℝ) • Growth.seed (G.history live).system

theorem col_unique : Function.Injective (G.predecessor live) := by
  intro i j h
  have v := congrArg Subtype.val h
  cases i <;> cases j <;> simp [predecessor,Family.system] at v ⊢
  exact v

theorem row_unique (present : ∀ i, i ≠ there → live i) :
    Function.Injective (G.finalRow live) := by
  intro i k h
  have eq := congrArg Subtype.val h
  by_cases pi : live i
  · by_cases pk : live k
    · rw [finalRow,finalRow,dif_pos pi,dif_pos pk] at eq
      exact G.ends_unique eq
    · simp [finalRow,pi,pk,Family.system,ends] at eq
  · by_cases pk : live k
    · simp [finalRow,pi,pk,Family.system,ends] at eq
      exact (insert_ne_empty _ _ eq.symm).elim
    · exact (Classical.byContradiction fun p => pi (present i p) : i = there).trans
        (Classical.byContradiction fun p => pk (present k p) : k = there).symm

theorem can_extend (present : ∀ i, i ≠ there → live i) (v : Site V) :
    ¬Growth.last (G.history live).system (G.predecessor live (some v)) := by
  obtain ⟨i,h⟩ := G.incident v.2
  have l : live (.inr (v.1,i)) := present _ (by simp [there])
  intro stop
  exact stop _ ((G.enters live l v).mpr (by
    rcases v with ⟨b,x⟩
    simpa [left,right,eq_comm] using h))

theorem support (present : ∀ i, i ≠ there → live i) (x y : (G.history live).State)
    (nz : G.whole live x y ≠ 0) :
    x ∈ Set.range (G.finalRow live) ∧ y ∈ Set.range (G.predecessor live) := by
  have q : Growth.last (G.history live).system x ∧ (G.history live).system.step y x := by
    by_contra off
    exact nz (by simp [whole,Growth.seed,off])
  obtain ⟨last,e,ne,eq⟩ := q
  have card : x.val.card = y.val.card + 1 := by rw [eq,card_insert_of_notMem ne]
  rcases x.property with small|⟨i,ok,endsEq⟩
  · obtain ⟨v,hv⟩ := card_eq_one.mp (show x.val.card = 1 from by omega)
    have z : x = G.predecessor live (some v) := Subtype.ext hv
    exact (G.can_extend live present v (z ▸ last)).elim
  · have k : x.val.card = 2 := by rw [endsEq,ends,card_pair (G.separate i)]
    obtain ⟨v,hv⟩ := card_eq_one.mp (show y.val.card = 1 from by omega)
    refine ⟨⟨i,Subtype.ext ?_⟩,⟨some v,Subtype.ext hv.symm⟩⟩
    rw [finalRow,dif_pos ok,endsEq]

theorem padded (present : ∀ i, i ≠ there → live i) :
    Padding (G.finalRow live) (G.predecessor live) (G.raw live) (G.whole live) := by
  refine ⟨G.row_unique live present,G.col_unique live,fun i j => ?_,?_,?_⟩
  · simp only [whole,raw,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
    ring
  · exact fun a off b => Classical.byContradiction fun nz =>
      off (G.support live present a b nz).1
  · exact fun b off a => Classical.byContradiction fun nz =>
      off (G.support live present a b nz).2

end
end Pulse.Track
