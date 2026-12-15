import NullPatch

/-! Realize the coframe and its inverse as smooth moving frames
on a connected open chart. Constants away from that region have
no geometric role. -/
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

def inside (x : W) (h : x ∈ S.zone) : (W) ≃L[ℝ] (W) where
  toFun := S.direct m x
  invFun := S.inverse m x
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := S.inverse_direct m h
  right_inv := S.direct_inverse m h
  continuous_toFun := (S.direct m x).continuous
  continuous_invFun := (S.inverse m x).continuous

open Classical in
def chart (x : W) : (W) ≃L[ℝ] (W) :=
  if h : x ∈ S.zone then S.inside m x h else ContinuousLinearEquiv.refl ℝ (W)

theorem chart_here (h : x ∈ S.zone) :
    (S.chart m x).toContinuousLinearMap = S.direct m x := by rw [chart,dif_pos h];rfl

theorem cochart_here (h : x ∈ S.zone) :
    (S.chart m x).symm.toContinuousLinearMap = S.inverse m x := by rw [chart,dif_pos h];rfl

theorem direct_smooth (h : x ∈ S.zone) : ContDiffAt ℝ ∞ (S.direct m) x := by
  unfold direct
  exact (contDiffAt_const.sub ((S.B_smooth m h).smul contDiffAt_const)).add
    (((S.delta_smooth h).sub contDiffAt_const).smul contDiffAt_const)

theorem inverse_smooth (h : x ∈ S.zone) : ContDiffAt ℝ ∞ (S.inverse m) x := by
  unfold inverse
  exact (contDiffAt_const.add ((S.B_smooth m h).smul contDiffAt_const)).add
    ((S.beta_smooth.contDiffAt.sub contDiffAt_const).smul contDiffAt_const)

def frame : LocalFrame (W) (W) where
  region := S.zone
  opened := S.open_zone
  connected := (convex_halfSpace_gt (𝕜 := ℝ) S.β.isLinear 0).isPreconnected
  move := S.chart m
  smooth _ h := (S.direct_smooth m h).congr_of_eventuallyEq
    (by filter_upwards [S.open_zone.mem_nhds h] with _ j using S.chart_here m j)
  dual _ h := (S.inverse_smooth m h).congr_of_eventuallyEq
    (by filter_upwards [S.open_zone.mem_nhds h] with _ j using S.cochart_here m j)

theorem vec (h : x ∈ S.zone) (v : W) :
    (S.frame m).vec x v = v - (S.B m x * S.α v) • S.k + (S.δ x-1) • S.P v := by
  change (S.chart m x).toContinuousLinearMap v = _
  rw [S.chart_here m h,S.direct_apply]

theorem back (h : x ∈ S.zone) (v : W) :
    (S.frame m).back x v = v + (S.B m x * S.α v) • S.k + (S.β x-1) • S.P v := by
  change (S.chart m x).symm.toContinuousLinearMap v = _
  rw [S.cochart_here m h,S.inverse_apply]

end Sheet
end
end Radar.Optics
