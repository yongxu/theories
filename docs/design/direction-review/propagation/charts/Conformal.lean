import Overlap
import TensorProductRule
import ClockScale

/-! Keep only the answers about future directions. The unknown
scale is allowed to vary from point to point. -/
namespace Radar.Overlap
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  (C : Overlap F H) {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)

def SameCones (g : Metric V) :=
  ∀ x ∈ F.region, ∀ v, F.causal g x v ↔
    H.causal g (C.atPoint x) (fderiv ℝ C.atPoint x v)

def factor (g : Metric V) (x : U) := g.tensor (C.matrix x (1,0)) (C.matrix x (1,0))

include p in
theorem smooth_factor (h : x ∈ F.region) : ContDiffAt ℝ ∞ (C.factor g) x := by
  have z := (C.regular h).clm_apply (contDiffAt_const (c := ((1,0): W)))
  exact LocalFrame.smooth_tensor p z z

namespace SameCones
variable {C} (d : C.SameCones g)
include d

theorem test (h : x ∈ F.region) (v : W) :
    Future v ↔ Future (C.matrix x v) := by
  have t := d x h (F.vec x v)
  rw [F.causal_iff,H.causal_iff,F.retract] at t
  exact t

theorem scale (h : x ∈ F.region) (u v : W) :
    g.tensor (C.matrix x u) (C.matrix x v) = C.factor g x * g.tensor u v := by
  let m : Chart V := {
    act := (C.matrix x).toLinearMap.toAddMonoidHom
    moves := fun y => (d.test h y).mp }
  exact g.change_form m (fun y => (d.test h y).mpr) u v

theorem positive (h : x ∈ F.region) : 0 < C.factor g x := by
  let m : Chart V := {
    act := (C.matrix x).toLinearMap.toAddMonoidHom
    moves := fun y => (d.test h y).mp }
  exact g.positive_scale m (fun y => (d.test h y).mpr)

theorem injective (h : x ∈ F.region) : Function.Injective (C.matrix x) := by
  intro u v eq
  apply g.nondegenerate
  intro y
  apply mul_left_cancel₀ (d.positive h).ne'
  rw [← d.scale h,← d.scale h,eq]

include p in
theorem surjective (h : x ∈ F.region) : Function.Surjective (C.matrix x) := by
  haveI := p.finite
  exact (LinearMap.injective_iff_surjective (f := (C.matrix x).toLinearMap)).mp (d.injective h)

include p in
theorem derivative (h : x ∈ F.region) (u v w : W) :
    g.tensor (F.D u C.matrix x v) (C.matrix x w) +
    g.tensor (C.matrix x v) (F.D u C.matrix x w) =
      F.D u (C.factor g) x * g.tensor v w := by
  have s := C.regular h
  have a := s.clm_apply (contDiffAt_const (c := v))
  have b := s.clm_apply (contDiffAt_const (c := w))
  have eq := F.D_congr h (f := fun y => g.tensor (C.matrix y v) (C.matrix y w))
    (g := fun y => C.factor g y * g.tensor v w) (fun _ hy => d.scale hy v w) u
  rw [F.D_pair p a b,F.D_fixed s,F.D_fixed s] at eq
  refine eq.trans ?_
  rw [mul_comm (F.D u (C.factor g) x)]
  exact DFunLike.congr_fun ((((C.smooth_factor p h).differentiableAt (by simp)).hasFDerivAt.mul_const (g.tensor v w)).fderiv) (F.vec x u)

end SameCones
end
end Radar.Overlap
