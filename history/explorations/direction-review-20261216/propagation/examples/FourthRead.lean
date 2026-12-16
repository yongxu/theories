import FourthVerdict
import EchoExpansion

/-! Identify the fourth coefficient by two comparisons.
No echo is selected using a condition on its speed of arrival. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

variable [FiniteDimensional ℝ V]

theorem quartic_limit :
    Tendsto (Expansion.err (1+s) (arrival p d)) (𝓝[>] 0) (𝓝 (quartic s+1/3)) := by
  refine tendsto_order.mpr ⟨fun b j => ?_,fun b j => ?_⟩
  · obtain ⟨h,u,v⟩ := exists_between (show b-1/3 < quartic s by linarith)
    filter_upwards [(endpoint_limit d h).eventually (lt_mem_nhds
      (show b < h+1/3 by linarith)),later_than p d v,soon d] with t i k a
    have w : endpointError s h t < Expansion.err (1+s) (arrival p d) t := by
      unfold endpointError Expansion.err
      apply (div_lt_div_iff_of_pos_right (pow_pos a.1 4)).mpr
      unfold trialTime at k
      linarith
    exact lt_trans i w
  obtain ⟨h,u,v⟩ := exists_between (show quartic s < b-1/3 by linarith)
  filter_upwards [(endpoint_limit d h).eventually (gt_mem_nhds
    (show h+1/3 < b by linarith)),earlier_than p d u,soon d] with t i k a
  have w : Expansion.err (1+s) (arrival p d) t ≤ endpointError s h t := by
    unfold endpointError Expansion.err
    apply (div_le_div_iff_of_pos_right (pow_pos a.1 4)).mpr
    have y := k.2
    unfold trialTime at y
    linarith
  exact lt_of_le_of_lt w i

end
end Radar.Radiation.Signal
