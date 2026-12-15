import SheetGuard

/-! Constant metric coefficient of the comparison Ricci
tensor suffices, with no darkness information. It also fixes
the scale if the cosmological term is known and nonzero. -/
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

variable (n : S.active = 2) (h : S.Aligned m p A)
include n h

variable {L : ℝ} (fixed : ∀ y ∈ S.zone, A.frame.ricci p y S.l S.k = L)
include fixed

theorem homogeneous (i : x ∈ S.zone) (lit : q x ≠ 0) (y) (r : y ∈ S.zone) (u v : W) :
    A.frame.ricci p y u v = A.rate y ^ 2 * (S.frame m).ricci p y u v := by
  have g₀ := d.fixed_gradient n h fixed i lit
  have z : A.hess p y = 0 :=
    LinearMap.ext (A.stationary p y (by
      filter_upwards [S.open_zone.mem_nhds r] with z t using g₀ z t))
  rw [A.ricci p r,z,g₀ y r]
  simp

theorem cosmological (i : x ∈ S.zone) (lit : q x ≠ 0) (y) (r : y ∈ S.zone) :
    L = A.rate y ^ 2 * Λ := by
  rw [← fixed y r,d.homogeneous n h fixed i lit y r,d.scalar_part p n r]

end Solution
end Sheet
end
end Radar.Optics
