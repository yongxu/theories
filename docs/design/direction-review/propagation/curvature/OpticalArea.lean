import Deviation
import ScreenTrace
import Pencil

/-! Obtain the area variation of an actual transverse pair from
commuting connecting fields in an affinely parametrized light bundle.
The determinant is measured in a parallel frame. -/
namespace Radar.LocalFrame.Ray
noncomputable section
open Filter Topology Horizon
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {g : Metric V} {e a b : V} {p : g.Basis3 e a b}
  {x : U} {k : ℝ × V} (r : F.Ray p x k)

structure Neighbor (v : V) where
  field : U → W
  initial : field x = (0,v)
  smooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ field y
  commutes : ∀ᶠ y in 𝓝 x, F.lie r.tangent field y = 0
  rest : F.covariant p r.tangent field x = 0

namespace Neighbor
variable {r} {v : V} (N : r.Neighbor v)

def component (u : V) (s : ℝ) := -g.tensor (0,u) (r.read N.field s)

theorem origin (u : V) : N.component u 0 = g.dot u v := by
  simp [component,r.starts,N.initial,Metric.tensor_apply]

theorem acceleration (h : x ∈ F.region) :
    HasDerivAt (r.read (F.covariant p r.tangent N.field)) (-F.riem p x (0,v) k k) 0 := by
  have s := N.smooth.self_of_nhds
  have d := r.at_origin (F.smooth_covariant p h r.smooth s |>.differentiableAt (by simp))
  rwa [F.deviation p h r.smooth s r.affine N.commutes,N.initial,r.atEvent] at d

theorem focus (h : x ∈ F.region) (u : V) :
    Rest (N.component u) (-F.tide p x k u v) := by
  haveI := p.finite
  let q := -(g.tensor (0,u)).toContinuousLinearMap
  let change := r.read (F.covariant p r.tangent N.field)
  refine ⟨fun s => q (change s),?_,?_,?_⟩
  · have near : Tendsto r.path (𝓝 0) (𝓝 x) := by
      simpa only [r.origin] using r.moves.self_of_nhds.continuousAt.tendsto
    filter_upwards [r.moves,r.parallel,near.eventually N.smooth] with s t d b
    have m := r.derivative t d (b.differentiableAt (by simp))
    exact q.hasFDerivAt.comp_hasDerivAt s m
  · simp [change,r.starts,N.rest]
  · have eq : q (-F.riem p x (0,v) k k) = -F.tide p x k u v := by
      simp [q,tide,g.tensor_symm (0,u)]
    rw [← eq]
    exact q.hasFDerivAt.comp_hasDerivAt 0 (N.acceleration h)

end Neighbor

structure PencilData where
  l : V
  m : V
  axes : g.Basis3 k.2 l m
  left : r.Neighbor l
  right : r.Neighbor m
  scale : ℝ
  positive : 0 < scale

namespace PencilData
variable {r} (P : r.PencilData)

def pencil : Pencil where
  A := P.scale
  positive := P.positive
  u := P.left.component P.l
  v := P.right.component P.l
  w := P.left.component P.m
  z := P.right.component P.m
  uu := (P.left.origin P.l).trans P.axes.aa
  vv := (P.right.origin P.l).trans P.axes.ab
  ww := (P.left.origin P.m).trans ((g.sym _ _).trans P.axes.ab)
  zz := (P.right.origin P.m).trans P.axes.bb

theorem responds (h : x ∈ F.region) :
    P.pencil.Responds (F.tide p x k P.l P.l) (F.tide p x k P.l P.m)
      (F.tide p x k P.m P.l) (F.tide p x k P.m P.m) :=
  ⟨P.left.focus h _,P.right.focus h _,P.left.focus h _,P.right.focus h _⟩

theorem focus (h : x ∈ F.region) (one : k.1 = 1) :
    Rest P.pencil.area (-F.ricci p x k k * P.pencil.area 0) := by
  rw [F.screen_trace p h one P.axes,P.pencil.initial]
  exact (P.responds h).focus

end PencilData
end
end Radar.LocalFrame.Ray
