import FirstClock
import ScaleTransport

/-! Apply the smooth comparison equation on an open ball only
where it is justified. The state and coefficients do not depend
on the chosen ball. -/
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

theorem SameOrder.local_equation (o : C.SameOrder g) (short : F.Tight g) (i : x ∈ F.region)
    (time : C.AcceptsTime x) :
    0 < C.factor g x ∧ DifferentiableAt ℝ (C.state p) x ∧
    ∀ v, fderiv ℝ (C.state p) x v = C.direct p q v x (C.state p x) := by
  haveI := p.finite
  obtain ⟨w,h⟩ := time
  have t := C.pushed_here i w
  obtain ⟨R,r,localTime⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (F.opened.mem_nhds i) (t.snd.norm.eventually_lt t.fst h))
  let F' : LocalFrame U (W) := {
    region := Metric.ball x R
    opened := Metric.isOpen_ball
    connected := (convex_ball x R).isPreconnected
    move := F.move
    smooth := fun y j => F.smooth _ (localTime j).1
    dual := fun y j => F.dual _ (localTime j).1 }
  let C' : Overlap F' H := {
    atPoint := C.atPoint
    inside := fun y j => C.inside y (localTime j).1
    smooth := fun y j => C.smooth y (localTime j).1 }
  have cones : C'.SameCones g := fun _ j =>
    o.through_clock short (localTime j).1 ⟨w,(localTime j).2⟩
  have j : x ∈ F'.region := Metric.mem_ball_self r
  exact ⟨cones.positive j,cones.transport p q j⟩

end Overlap
end
end Radar
