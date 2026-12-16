import AlongRay
import RootArea

/-! The Gram matrix uses the vectors at their current event.
No parallel identification of two different tangent spaces. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {g : Metric V} {e a b : V} {p : g.Basis3 e a b}
  {x : U} {k : ℝ × V}
open Horizon
namespace FreeFall.Variation
variable {r : F.FreeFall p x k} {u v : V} (A : r.Variation u) (B : r.Variation v)

def gram (s : ℝ) := -g.tensor (A.sep s) (B.sep s)

theorem origin : A.gram B 0 = g.dot u v := by
  simp [gram,A.atOrigin,B.atOrigin,Metric.tensor_apply]

theorem stationary : Rest (A.gram B) (-(F.tide p x k v u + F.tide p x k u v)) := by
  refine ⟨fun s => -(g.tensor (A.rel s) (B.sep s) + g.tensor (A.sep s) (B.rel s)),?_,?_,?_⟩
  · filter_upwards [A.speed.pair B.speed] with s h using h.neg
  · simp [A.atRest,B.atRest]
  · have d := ((A.force.pair B.speed).self_of_nhds.add
      (A.speed.pair B.force).self_of_nhds).neg
    simpa [A.atRest,B.atRest,A.atOrigin,B.atOrigin,r.start,r.initial,tide,
      g.tensor_symm (0,u) (F.riem p x (0,v) k k)] using d

theorem slide (s : ℝ) (l m : ℝ) (n : g.tensor (r.vel s) (r.vel s) = 0)
    (a : g.tensor (A.sep s) (r.vel s) = 0) (b : g.tensor (B.sep s) (r.vel s) = 0) :
    -g.tensor (A.sep s + l • r.vel s) (B.sep s + m • r.vel s) = A.gram B s := by
  simp [gram,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    n,a,g.tensor_symm (r.vel s) (B.sep s),b]

end FreeFall.Variation

namespace Bundle
variable (P : F.Bundle p x k)

def det (s : ℝ) := P.left.gram P.left s * P.right.gram P.right s -
  P.left.gram P.right s * P.left.gram P.right s

def area (s : ℝ) := √(P.det s)

theorem unit : P.det 0 = 1 := by
  simp [det,FreeFall.Variation.origin,P.axes.aa,P.axes.bb,P.axes.ab]

theorem initial : P.area 0 = 1 := by simp [area,P.unit]

theorem second (h : x ∈ F.region) (one : k.1 = 1) :
    Rest P.det (-2*F.ricci p x k k) := by
  have d := ((P.left.stationary P.left).mul (P.right.stationary P.right)).sub
    ((P.left.stationary P.right).mul (P.left.stationary P.right))
  rw [FreeFall.Variation.origin,FreeFall.Variation.origin,FreeFall.Variation.origin,
    P.axes.aa,P.axes.bb,P.axes.ab] at d
  rw [F.screen_trace p h one P.axes]
  convert d using 1
  ring

theorem nondegenerate (h : x ∈ F.region) (one : k.1 = 1) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < P.det s ∧ 0 < P.left.gram P.left s := by
  have d : 0 < P.det 0 := P.unit.symm ▸ zero_lt_one
  have t : 0 < P.left.gram P.left 0 := by rw [FreeFall.Variation.origin,P.axes.aa]; exact zero_lt_one
  exact ((P.second h one).at_zero.continuousAt.eventually (eventually_gt_nhds d)).and
    ((P.left.stationary P.left).at_zero.continuousAt.eventually (eventually_gt_nhds t))

theorem focus (h : x ∈ F.region) (one : k.1 = 1) :
    Rest P.area (-F.ricci p x k k * P.area 0) := by
  rw [P.initial]
  convert (P.second h one).root P.unit using 1
  ring

theorem screen (h : x ∈ F.region) (one : k.1 = 1) (n : g.tensor k k = 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < (P.ray.vel s).1 ∧ g.tensor (P.ray.vel s) (P.ray.vel s) = 0 ∧
      g.tensor (P.left.sep s) (P.ray.vel s) = 0 ∧
      g.tensor (P.right.sep s) (P.ray.vel s) = 0 ∧
      0 < P.det s ∧ 0 < P.left.gram P.left s :=
  (P.ray.future one).and ((P.ray.null n).and ((P.left.transverse h P.axes.ea).and
    ((P.right.transverse h P.axes.eb).and (P.nondegenerate h one))))

end Bundle

end
end Radar.LocalFrame
