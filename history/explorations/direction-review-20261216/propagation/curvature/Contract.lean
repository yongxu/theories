import Ricci
import CurvatureDerivative

/-! Covariant differentiation commutes with metric contraction.
The coefficient terms for both contracted slots cancel together. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
open Metric
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {P : Sort*} [Metric.Resolves g P] (p : P)
  {x : U}

theorem cov_diagonal {A : Field U V}
    (s : ∀ i, ContDiffAt ℝ ∞ (fun y => A y i i) x) (u : W) :
    (Resolves.data (g := g) p).diagonal (fun i => (F.patch p).cov A x u i i) =
      F.D u (fun y => (Resolves.data (g := g) p).diagonal (fun i => A y i i)) x := by
  have q : (Resolves.data (g := g) p).diagonal (fun i =>
      A x (F.omega p x u i) i + A x i (F.omega p x u i)) = 0 :=
    (Resolves.data (g := g) p).cancel (F.omega p x u).toLinearMap (F.metric p x u) (A x)
  have l (i : W) : (F.patch p).cov A x u i i =
      F.D u (fun y => A y i i) x - A x (F.omega p x u i) i - A x i (F.omega p x u i) := rfl
  have d := (Resolves.data (g := g) p).derivative F u (A := fun y i => A y i i) s
  rw [d]
  have r (i : W) : (F.patch p).cov A x u i i = F.D u (fun y => A y i i) x -
      (A x (F.omega p x u i) i + A x i (F.omega p x u i)) := by rw [l]; ring
  simp_rw [r]
  rw [Resolution.subtract,q,sub_zero]

theorem D_curvature_component (h : x ∈ F.region) (u v w z i : W) :
    F.D u (fun y => g.tensor (F.riem p y v w z) i) x =
      g.tensor (F.D u (fun y => F.riem p y v w z) x) i := by
  simp_rw [g.tensor_symm _ i]
  exact F.D_tensor p (F.smooth_riem p h v w z) u i

theorem cov_slot (h : x ∈ F.region) (u v w i j : W) :
    g.tensor (F.nabla p x u i v w) j =
      (F.patch p).cov (F.slot p v w) x u i j -
      F.slot p (F.omega p x u v) w x i j - F.slot p v (F.omega p x u w) x i j := by
  have eq : (F.patch p).cov (F.slot p v w) x u i j =
      F.D u (fun y => g.tensor (F.riem p y i v w) j) x -
      g.tensor (F.riem p x (F.omega p x u i) v w) j -
      g.tensor (F.riem p x i v w) (F.omega p x u j) := rfl
  rw [eq,F.D_curvature_component p h]
  simp only [slot_apply,nabla,map_add g.tensor,map_sub g.tensor,LinearMap.add_apply,
    LinearMap.sub_apply]
  linarith only [F.metric p x u (F.riem p x i v w) j]

theorem cov_ricci (h : x ∈ F.region) (u v w : W) :
    (F.patch p).cov (F.ricci p) x u v w =
      (Resolves.data (g := g) p).diagonal (fun i => g.tensor (F.nabla p x u i v w) i) := by
  have t : (fun y => F.ricci p y v w) =
      (fun y => (Resolves.data (g := g) p).diagonal (fun i => F.slot p v w y i i)) :=
    funext (fun y => F.ricci_sum p y v w)
  change F.D u (fun y => F.ricci p y v w) x - F.ricci p x (F.omega p x u v) w -
    F.ricci p x v (F.omega p x u w) = _
  rw [t,← F.cov_diagonal p (A := F.slot p v w) (fun i => F.smooth_slot p h _ _ i i),
    F.ricci_sum p,F.ricci_sum p]
  simp only [F.cov_slot p h,slot_apply,Resolution.subtract]

theorem cov_sym (h : x ∈ F.region) (u v w : W) :
    (F.patch p).cov (F.ricci p) x u v w = (F.patch p).cov (F.ricci p) x u w v := by
  have q := F.D_congr h (f := fun y => F.ricci p y v w) (g := fun y => F.ricci p y w v)
    (fun _ hy => F.ricci_sym p hy v w) u
  change (F.patch p).along (fun y => F.ricci p y v w) x u =
    (F.patch p).along (fun y => F.ricci p y w v) x u at q
  rw [Patch.cov,Patch.cov,q,F.ricci_sym p h ((F.patch p).connection x u v) w,
    F.ricci_sym p h v ((F.patch p).connection x u w)]
  ring

end
end Radar.LocalFrame
