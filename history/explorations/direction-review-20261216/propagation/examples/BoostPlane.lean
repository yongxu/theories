import SharedPlane

/-! At one event the sectional reading in the common plane of
relative motion is the same for both observers. This identity holds
for every smooth four-dimensional frame, without a source law. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Control
variable {n a b z : ℝ × V}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  (F : LocalFrame U (ℝ × V)) {e i j : V} (p : g.Basis3 e i j) {y : U}

theorem twice (y : U) (v a : W) : F.riem p y v v a = 0 := by
  linear_combination (norm := module) (1/2:ℝ) • (F.skew p y v v a)

theorem plane_turn (y : U) (v b w : W) (c s : ℝ) (one : c^2-s^2 = 1) :
    F.riem p y (c • v+s • b) (c • b+s • v) w = F.riem p y v b w := by
  simp only [F.first_add,F.first_smul,F.second_add,F.second_smul,
    twice F p,F.skew p y b v]
  linear_combination (norm := module) one • F.riem p y v b w

theorem shared (h : y ∈ F.region) (v b : W) (c s : ℝ) (one : c^2-s^2 = 1) :
    tide (F.riem p y) g (c • v+s • b) (c • b+s • v) = tide (F.riem p y) g v b := by
  rw [tide,plane_turn F p y v b _ c s one,tide,F.third_add,F.third_smul,F.third_smul]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    F.end_zero p h]
  linear_combination g.tensor (F.riem p y v b v) b * one +
    s^2 * F.skew_last p h v b v b

end Control
end
end Radar.Optics
