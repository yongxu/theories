import RateConnection

/-! Differentiate the rescaled connection before taking its
commutator. The background derivative contributes to the mixed terms. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame.Units
variable (A : Units F)

theorem derivative (i : x ∈ F.region) (u v w : W) :
    A.frame.D u (A.frame.omega p) x v w =
    A.rate x • (A.rate x • F.D u (F.omega p) x v w +
      g.tensor (A.grad p x) u • F.omega p x v w +
      (g.tensor v w • F.D u (A.grad p) x - g.tensor (F.D u (A.grad p) x) w • v)) := by
  haveI := p.finite
  let L := LinearMap.toContinuousLinearMap (Ruler.response g v w)
  have eq (y) (h : y ∈ F.region) : A.frame.omega p y v w =
      A.rate y • F.omega p y v w + L (A.grad p y) := by
    rw [A.omega p h,← Ruler.response_apply]
    rfl
  have s : ContDiffAt ℝ ∞ (fun y => F.omega p y v w) x :=
    ((F.smooth_omega p i).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have h : ContDiffAt ℝ ∞ (fun y => L (A.grad p y)) x := L.contDiff.contDiffAt.comp x (A.regular p i)
  have t : F.D u (fun y => L (A.grad p y)) x = Ruler.response g v w (F.D u (A.grad p) x) :=
    DFunLike.congr_fun (L.hasFDerivAt.comp x
      ((A.regular p i).differentiableAt (by simp)).hasFDerivAt).fderiv (F.vec x u)
  rw [← A.frame.omega_deriv p i,A.D_scale,F.D_congr i eq,
    F.D_add (f := fun y => A.rate y • F.omega p y v w) ((A.smooth i).smul s) h,times F (A.smooth i) s,A.gradient p,
    F.omega_deriv p i,t,Ruler.response_apply]

end LocalFrame.Units
end
end Radar
