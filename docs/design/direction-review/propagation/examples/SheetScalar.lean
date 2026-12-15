import SheetWeight

/-! Read the metric coefficient of the Ricci tensor from the
normalized pair of null directions, including in the absence of light. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {e a b : V} {p : g.Basis3 e a b} {S m} {A : (S.frame m).Units}

variable {q : (ℝ × V) → ℝ} {j Λ : ℝ}

namespace Solution
variable (d : S.Solution m q j Λ)
include d

theorem scalar_part (p : g.Basis3 e a b) (n : S.active = 2)
    (i : x ∈ S.zone) : (S.frame m).ricci p x S.l S.k = Λ := by
  have q := ((S.light_iff m n _ _ _).mp (d.source i)).2.2.1
  rw [S.match_ricci m p i,S.contracted,S.kl,S.lk,S.ll,S.kk,S.h_l,q]
  ring

end Solution
end Sheet
end
end Radar.Optics
