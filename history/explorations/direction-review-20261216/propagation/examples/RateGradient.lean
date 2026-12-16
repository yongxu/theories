import MovingUnits

/-! The vector dual to the rate derivative and its covariant
derivative, in the unscaled moving frame. -/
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

theorem times {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : LocalFrame U (ℝ × V)) {f : U → ℝ} {s : U → Y}
    (i : ContDiffAt ℝ ∞ f x) (j : ContDiffAt ℝ ∞ s x) (u : W) :
    F.D u (fun y => f y • s y) x = f x • F.D u s x + F.D u f x • s x :=
  DFunLike.congr_fun (fderiv_smul (i.differentiableAt (by simp))
    (j.differentiableAt (by simp))) (F.vec x u)

def grad (_ : g.Basis3 e a b) (y : U) : W :=
  Metric.raised e a b ((fderiv ℝ A.rate y).comp (F.vec y))

theorem gradient (x : U) (v : W) : F.D v A.rate x = g.tensor (A.grad p x) v :=
  (p.lower ((fderiv ℝ A.rate x).comp (F.vec x)).toLinearMap v).symm

theorem regular (i : x ∈ F.region) : ContDiffAt ℝ ∞ (A.grad p) x := by
  have r (u : W) : ContDiffAt ℝ ∞ (fun y => F.D u A.rate y • u) x :=
    (F.smooth_D i u (A.smooth i)).smul contDiffAt_const
  exact (((r (1,0)).sub (r (0,e))).sub (r (0,a))).sub (r (0,b))

def hess (p : g.Basis3 e a b) (x : U) : Module.End ℝ (W) :=
  ((fderiv ℝ (A.grad p) x).comp (F.vec x)).toLinearMap +
    ((F.omega p x).flip (A.grad p x)).toLinearMap

theorem hess_apply (x : U) (v : W) :
    A.hess p x v = F.D v (A.grad p) x + F.omega p x v (A.grad p x) := rfl

theorem smooth_hess (i : x ∈ F.region) (v : W) :
    ContDiffAt ℝ ∞ (fun y => A.hess p y v) x := by
  simp only [A.hess_apply]
  exact (F.smooth_D i v (A.regular p i)).add
    (((F.smooth_omega p i).clm_apply (contDiffAt_const (c := v))).clm_apply (A.regular p i))

end LocalFrame.Units
end
end Radar
