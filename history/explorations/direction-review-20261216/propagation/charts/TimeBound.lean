import ClockFence
import TravelTime

/-! Local speed control implies that paths with sufficiently close
endpoints cannot run out through a distant part of the chart. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

namespace TimeControl
variable {τ : U → ℝ} (h : F.TimeControl g τ)
include h

theorem bound_path {R L : ℝ} (pos : 0 < L)
    (speed : ∀ w, ‖w-x‖ < R → ∀ v, F.causal g w v → ‖v‖ ≤ L * fderiv ℝ τ w v)
    (path : F.Reaches g y z)
    (start : ‖y-x‖ ≤ L * (τ y - τ x)) (small : L * (τ z - τ x) < R) :
    ‖z-x‖ ≤ L * (τ z - τ x) := by
  have up {u v} (k : F.Reaches g u v) :
      L * (τ u - τ x) ≤ L * (τ v - τ x) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (h.ordered k) _) pos.le
  induction path with
  | join _ q a b => exact b (a start ((up q).trans_lt small)) small
  | segment c d i r g' =>
    apply fence (c := fun t => c t - x) (v := d)
      (b := fun t => L * (τ (c t) - τ x)) (d := fun t => L * fderiv ℝ τ (c t) (d t))
      (fun t j => (r _ j).sub_const _) _ start small
    · intro t j
      exact up (piece i r g' j.1 j.2 le_rfl)
    · exact fun t j a => speed _ a _ (g' t j)
    intro t j
    exact ((((h.diff _ (i t j)).hasFDerivAt.comp_hasDerivAt _ (r _ j)).sub_const
      (τ x)).const_mul L)

theorem bound {R L : ℝ} (pos : 0 < L)
    (speed : ∀ w, ‖w-x‖ < R → ∀ v, F.causal g w v → ‖v‖ ≤ L * fderiv ℝ τ w v)
    (path : F.Reaches g x y) (small : L * (τ y - τ x) < R) :
    ‖y-x‖ ≤ L * (τ y - τ x) :=
  h.bound_path pos speed path (by simp) small

end TimeControl
end
end Radar.LocalFrame
