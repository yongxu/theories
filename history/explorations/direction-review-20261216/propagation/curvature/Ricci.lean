import CurvatureSymmetry
import TraceBasis
import ResolutionRates

/-! Ricci is the operator trace, evaluated using any orthonormal
resolving frame. Its symmetry is proved before taking derivatives. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {P : Sort*} [Metric.Resolves g P] (p : P)
  {x : U}

def radial (x : U) (v w : W) : Module.End ℝ (W) where
  toFun u := F.riem p x u v w
  map_add' u t := F.first_add p x u t v w
  map_smul' r u := F.first_smul p x r u v w

def ricci : Field U V := fun x =>
  LinearMap.mk₂ ℝ (fun v w => LinearMap.trace ℝ (W) (F.radial p x v w))
    (by
      intro u v w
      rw [← map_add]
      exact congrArg _ (LinearMap.ext fun z => F.second_add p x z u v w))
    (by
      intro r u v
      rw [← map_smul]
      exact congrArg _ (LinearMap.ext fun z => F.second_smul p x r z u v))
    (by
      intro u v w
      rw [← map_add]
      exact congrArg _ (LinearMap.ext fun z => F.third_add p x z u v w))
    (by
      intro r u v
      rw [← map_smul]
      exact congrArg _ (LinearMap.ext fun z => F.third_smul p x r z u v))

theorem ricci_trace (x : U) (v w : W) :
    F.ricci p x v w = LinearMap.trace ℝ (W) (F.radial p x v w) := rfl

theorem ricci_diagonal {l m n : V} (b' : g.Basis3 l m n) (x : U) (u v : W) :
    F.ricci p x u v =
      Metric.diagonal l m n (fun w => g.tensor (F.riem p x w u v) w) :=
  b'.trace (F.radial p x u v)

theorem ricci_sum (x : U) (u v : W) :
    F.ricci p x u v =
      (Metric.Resolves.data (g := g) p).diagonal (fun w => g.tensor (F.riem p x w u v) w) :=
  (Metric.Resolves.data (g := g) p).contract (F.radial p x u v)

theorem ricci_sym (h : x ∈ F.region) (u v : W) :
    F.ricci p x u v = F.ricci p x v u := by
  rw [F.ricci_sum p,F.ricci_sum p]
  exact congrArg (Metric.Resolves.data (g := g) p).diagonal (funext (F.ricci_pair p h u v))

def slot (u v : W) : Field U V :=
  fun x => g.tensor.comp (F.radial p x u v)

theorem slot_apply (x : U) (u v i j : W) :
    F.slot p u v x i j = g.tensor (F.riem p x i u v) j := rfl

theorem smooth_slot (h : x ∈ F.region) (u v i j : W) :
    ContDiffAt ℝ ∞ (fun y => F.slot p u v y i j) x := by
  simp_rw [slot_apply,g.tensor_symm _ j]
  exact (Metric.Resolves.data (g := g) p).linear_smooth _ (F.smooth_riem p h _ _ _)

theorem smooth_ricci (h : x ∈ F.region) (u v : W) :
    ContDiffAt ℝ ∞ (fun y => F.ricci p y u v) x := by
  simp_rw [F.ricci_sum p]
  have t (i : W) := F.smooth_slot p h u v i i
  exact (Metric.Resolves.data (g := g) p).smooth (A := fun y i => F.slot p u v y i i) t

theorem ricci_differentiable : (F.patch p).Smooth (F.ricci p) :=
  fun _ h u v => (F.smooth_ricci p h u v).differentiableAt (by simp)

end
end Radar.LocalFrame
