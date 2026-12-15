import SheetComponents

/-! Differentiate the transverse curvature seen by a moving
observer. The change in radius contributes a separate term. No field
equation or restriction to radial trajectories is needed. -/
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

variable {b : ℝ × V} (d : S.Second b)

def sectionValue (x : W) := (S.device d).across (S.curvature m x)
def mixedValue (x : W) := (S.device d).first (S.curvature m x)
def axisValue (x : W) := (S.device d).along (S.curvature m x)

theorem actual (i : x ∈ S.zone) : S.sectionValue m d x = 2*S.B m x*S.δ x^2 := by
  rw [sectionValue,S.across m d i,weight,c]
  ring

theorem local_actual (i : x ∈ S.zone) :
    S.sectionValue m d =ᶠ[𝓝 x] fun z => 2*S.B m z*S.δ z^2 := by
  filter_upwards [S.open_zone.mem_nhds i] with _ h using S.actual m d h

theorem smooth_readout (i : x ∈ S.zone) : ContDiffAt ℝ ∞ (S.sectionValue m d) x :=
  ((contDiffAt_const.mul (S.B_smooth m i)).mul ((S.delta_smooth i).pow 2)).congr_of_eventuallyEq
    (S.local_actual m d i)

theorem drift (i : x ∈ S.zone) (v : W) :
    (S.frame m).D v (S.sectionValue m d) x =
    2*S.δ x*S.J m x*S.α v + 2*(S.mixedValue m d x-S.sectionValue m d x)*S.R m x v := by
  have e := S.point m (((contDiffAt_const (c := (2:ℝ))).mul
    (S.B_smooth m i) |>.mul ((S.delta_smooth i).pow 2)).differentiableAt (by simp)) v
  have e' : (S.frame m).D v (S.sectionValue m d) x =
      (S.frame m).D v (fun z => 2*S.B m z*S.δ z^2) x := by
    rw [LocalFrame.D,LocalFrame.D,(S.local_actual m d i).fderiv_eq]
  have u := S.point m ((S.B_smooth m i).differentiableAt (by simp)) v
  have r := S.point m ((S.delta_smooth i).differentiableAt (by simp)) v
  rw [e',e.unique ((u.const_mul 2).mul (r.pow 2)),S.D_B m i,S.D_delta m i,S.actual m d i,mixedValue,S.first_cross m d i]
  simp only [zero_smul,add_zero,cross,J,← S.scaled]
  ring

end Sheet
end
end Radar.Optics
