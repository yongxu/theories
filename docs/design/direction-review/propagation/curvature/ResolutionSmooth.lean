import MetricResolution

/-! Control variation of a tensor by its finitely many
components. These formulas work also for redundant directions. -/
namespace Radar.Metric
noncomputable section
open scoped ContDiff
open LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Metric V} {e a b : V}
local notation "W" => ℝ × V

namespace Resolution
variable (r : Resolution g)
variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : U}

include r in
theorem linear_smooth (A : W →ₗ[ℝ] Y) {f : U → W} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => A (f y)) x := by
  haveI := r.finite
  exact A.toContinuousLinearMap.contDiff.contDiffAt.comp x h

include r in
theorem clm_smooth {A : U → W →L[ℝ] Y}
    (h : ∀ u, ContDiffAt ℝ ∞ (fun y => A y u) x) : ContDiffAt ℝ ∞ A x := by
  haveI := r.finite
  let c (i : Fin r.size) := (r.weight i • g.tensor (r.axis i)).toContinuousLinearMap
  have a : A = fun y => ∑ i, (c i).smulRight (A y (r.axis i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    conv_lhs => rw [← r.expand v]
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
    rfl
  rw [a]
  refine ContDiffAt.sum (fun i _ => ?_)
  exact ((ContinuousLinearMap.smulRightL ℝ (W) Y) (c i)).contDiff.contDiffAt.comp x
    (h (r.axis i))

theorem smooth_raise {f : U → (ℝ × V) → ℝ}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => f y v) x) :
    ContDiffAt ℝ ∞ (fun y => r.raise (f y)) x := by
  exact ContDiffAt.sum (fun i _ =>
    ((contDiffAt_const (c := r.weight i)).mul (h (r.axis i))).smul contDiffAt_const)

end Resolution
end
end Radar.Metric
