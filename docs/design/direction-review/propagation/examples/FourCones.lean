import RegularPatch
import ScaleFrontier

/-! Recover the cones from order under a smooth map into a
four-dimensional target chart, in the same dimension.
Only the source must have shrinking intervals. No rank, inverse,
surjectivity, or matched clock direction is supplied. -/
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

namespace SameOrder
variable (o : C.SameOrder g) (short : F.Tight g)
include p o short

theorem four_positive (i : x ∈ F.region) : 0 < C.factor g x := by
  haveI := p.finite
  obtain ⟨y,j,t⟩ := o.first_clock short i
  have a := (o.local_equation p p short j t).1
  exact Radiation.stay_positive (f := C.factor g) (B := C.state p) (P := C.direct p p)
    F.opened F.connected (fun _ k => (C.smooth_factor p k).continuousAt)
    (fun _ k => C.continuous_direct p p k)
    (fun _ k z => (o.local_equation p p short k (C.time_of_scale z)).2)
    (fun _ _ z => C.state_bound p z) j a i

theorem four_cones : C.SameCones g := by
  haveI := p.finite
  exact fun _ i => o.through_clock short i (C.time_of_scale (o.four_positive p short i))

end SameOrder
end Overlap
end
end Radar
