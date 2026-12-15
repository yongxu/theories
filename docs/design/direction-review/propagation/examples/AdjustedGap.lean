import CurvatureGap

/-! The coefficients of the continuation equation use only the two
original curvatures and the derivative of the comparison. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace Overlap
open LocalFrame
variable {C : Overlap F H}

variable (C)
theorem smooth_diag (i : x ∈ F.region) :
    ContDiffAt ℝ ∞ (fun y => sumDiag p (C.gap p q y)) x := by
  have k (v : W) := C.smooth_gap p q i (contDiffAt_const (c := v)) (contDiffAt_const (c := v))
  exact (((k (1,0)).sub (k (0,e))).sub (k (0,a))).sub (k (0,b))

theorem smooth_adjustment (i : x ∈ F.region) {v : U → ℝ × V}
    (s : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => adjusted p (C.gap p q y) (v y)) x := by
  let J := fun (y : U) (w : W) => (1/2 : ℝ) *
    (C.gap p q y (v y) w - sumDiag p (C.gap p q y) / 6 * g.tensor (v y) w)
  have r (w : W) : ContDiffAt ℝ ∞ (fun y => J y w • w) x :=
    (contDiffAt_const.mul ((C.smooth_gap p q i s contDiffAt_const).sub
      (((C.smooth_diag p q i).div_const _).mul (smooth_tensor p s contDiffAt_const)))).smul
        contDiffAt_const
  exact (((r (1,0)).sub (r (0,e))).sub (r (0,a))).sub (r (0,b))

end Overlap
end
end Radar
