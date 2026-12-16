import ShapeCommutator
import RatePair

/-! Close the equation for a pure trace Hessian. The trace
coefficient is differentiated by commuting derivatives and tracing,
so no independent evolution law for it is supplied. -/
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

structure ScalarOn (p : g.Basis3 e a b) (s : U → ℝ) (Q : Set U) : Prop where
  subset : Q ⊆ F.region
  opened : IsOpen Q
  regular : ∀ y ∈ F.region, ContDiffAt ℝ ∞ s y
  value : ∀ y ∈ Q, ∀ v, A.hess p y v = s y • v

namespace ScalarOn
variable {A p} {s : U → ℝ} {Q : Set U} (d : A.ScalarOn p s Q)
include d

theorem derivative (i : x ∈ Q) (u v : W) :
    F.D u (fun y => A.hess p y v) x = F.D u s x • v := by
  have e : (fun y => A.hess p y v) =ᶠ[𝓝 x] fun y => s y • v := by
    filter_upwards [d.opened.mem_nhds i] with y t using d.value y t v
  have r : F.D u (fun y => A.hess p y v) x = F.D u (fun y => s y • v) x := by
    rw [D,D,e.fderiv_eq]
  rw [r]
  exact DFunLike.congr_fun (((d.regular _ (d.subset i)).differentiableAt
    (by simp)).hasFDerivAt.smul_const v).fderiv (F.vec x u)

theorem commute (i : x ∈ Q) (u v : W) :
    F.riem p x u v (A.grad p x) = F.D u s x • v - F.D v s x • u := by
  rw [A.exchange p (d.subset i),d.derivative i,d.derivative i,d.value x i,d.value x i,
    d.value x i,← F.torsion p]
  simp only [map_smul]
  module

open LinearMap

theorem trace (i : x ∈ Q) (v : W) :
    F.D v s x = -(F.ricci p x v (A.grad p x)) / 3 := by
  haveI := p.finite
  let t := ((fderiv ℝ s x).comp (F.vec x)).toLinearMap
  have h : F.radial p x v (A.grad p x) =
      t.smulRight v - t v • LinearMap.id := LinearMap.ext fun u => d.commute i u v
  have m : Module.finrank ℝ (W) = 4 := (show g.Three from ⟨e,a,b,p⟩).spacetime
  rw [F.ricci_trace,h,map_sub,trace_smulRight,map_smul,trace_id,m,smul_eq_mul]
  change t v = _
  push_cast
  ring

end ScalarOn
end LocalFrame.Units
end
end Radar
