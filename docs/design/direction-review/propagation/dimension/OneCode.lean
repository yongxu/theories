import ReadLine
import TieRule

/-! A single direction rule on the whole lattice. It is
chosen before the number of anchors or the subset is given. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts

def honored (v : E 3) :=
  v = 0 ∨ ∃ (i k : ℕ) (c : ℝ), k.testBit i = true ∧ v = c • line i k

theorem policy : Rule honored := by
  refine ⟨Or.inl rfl,?_⟩
  rintro v (rfl|⟨i,k,c,b,rfl⟩) t
  · exact Or.inl (smul_zero _)
  exact Or.inr ⟨i,k,t*c,b,smul_smul _ _ _⟩

theorem honor_iff (i k : ℕ) : honored (line i k) ↔ k.testBit i = true := by
  refine ⟨?_,fun h => Or.inr ⟨i,k,1,h,(one_smul _ _).symm⟩⟩
  rintro (e|⟨j,l,c,q,a⟩)
  · exact (no_origin i k e).elim
  obtain ⟨rfl,rfl⟩ := indices a
  exact q

def delay := policy.clock (grid 3)

theorem separate : delay.Separated := policy.separated _ (distinct_grid 3)

theorem bounded : delay.LocallyFinite := policy.finite _ (bounded_grid 3)

theorem stable (x : Grid 3) : delay.rate x = ‖grid 3 x‖ := policy.rate _ x

theorem close (x : Grid 3) :
    ‖grid 3 x‖ ≤ (delay.ticks x:ℝ) ∧ (delay.ticks x:ℝ) ≤ ‖grid 3 x‖ + 1 :=
  policy.bounds _ x

end
end Relay.Deadline
