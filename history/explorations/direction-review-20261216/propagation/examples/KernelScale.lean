import CurvatureKernel
import ConeUnits
import RatePair
import RateRicci

/-! A constant change of clock and length units cannot change
the curvature-kernel condition. The map is otherwise arbitrary. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame.ImageInKernel

theorem rescaled (s : F.ImageInKernel p x) {A : F.Units} (i : x ∈ F.region)
    (h : ∀ᶠ y in 𝓝 x, A.grad p y = 0) : A.frame.ImageInKernel p x := by
  have z : A.hess p x = 0 := LinearMap.ext (A.stationary p x h)
  apply s.transfer p p (M := LinearMap.id) Function.surjective_id
    (c := A.rate x ^ 2) (d := A.rate x ^ 2) (pow_ne_zero _ (A.pos x).ne')
  · intro v w
    simp [A.ricci p i,z,h.self_of_nhds]
  intro v w u
  simp [A.curvature p i,z,h.self_of_nhds]

theorem constant_grad (A : F.Units) {r : ℝ}
    (f : ∀ y ∈ F.region, A.rate y = r) (i : x ∈ F.region) :
    ∀ᶠ y in 𝓝 x, A.grad p y = 0 := by
  filter_upwards [F.opened.mem_nhds i] with y j
  apply g.nondegenerate
  intro v
  rw [← A.gradient p,F.D_congr j (g := fun _ => r) f]
  simp [LocalFrame.D]

theorem similar (s : F.ImageInKernel p x)
    {C : Overlap F H} (c : C.SameCones g) (i : x ∈ F.region)
    {r : ℝ} (scale : ∀ y ∈ F.region, C.factor g y = r) :
    H.ImageInKernel q (C.atPoint x) := by
  let A := c.units p
  have f (y) (j : y ∈ F.region) : A.rate y = (Real.sqrt r)⁻¹ := by
    classical
    change (if y ∈ F.region then (Real.sqrt (C.factor g y))⁻¹ else 1) = _
    rw [if_pos j,scale _ j]
  have a : A.frame.ImageInKernel p x :=
    s.rescaled p (A := A) i (constant_grad p A f i)
  have b : (A.normal C).Calibrated g := c.normalized p
  exact transport p q (C := A.normal C) a b (show x ∈ A.frame.region from i)

end LocalFrame.ImageInKernel
end
end Radar
