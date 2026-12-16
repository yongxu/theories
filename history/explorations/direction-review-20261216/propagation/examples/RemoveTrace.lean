import RateRicci
import ConeUnits
import InvariantLaw

/-! The trace-adjusted Ricci difference determines the non-isotropic
part of the reciprocal scale Hessian. Work with a smooth input form,
without dividing by the scale of the derivative. -/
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

open LinearMap
def sumDiag (_p : g.Basis3 e a b) (Q : Form (W)) :=
  Metric.diagonal e a b (fun z => Q z z)

def adjusted (p : g.Basis3 e a b) (Q : Form (W)) (v : W) : W :=
  Metric.raised e a b ((1/2:ℝ) • (Q v - (sumDiag p Q / 6) • g.tensor v) : (W) →ₗ[ℝ] ℝ)

theorem adjusted_apply (Q : Form (W)) (v w : W) :
    g.tensor (adjusted p Q v) w =
      1/2 * (Q v w - sumDiag p Q / 6 * g.tensor v w) := by
  rw [adjusted,p.lower,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply]
  rfl

include p in
theorem dimension_trace :
    Metric.diagonal e a b (fun z => g.tensor z z) = 4 := by
  haveI := p.finite
  have f := p.trace LinearMap.id
  rw [trace_id,(show g.Three from ⟨e,a,b,p⟩).spacetime] at f
  simpa using f.symm

theorem solve_trace (Q : Form (W)) (A : Module.End ℝ (W)) (r t : ℝ)
    (h : ∀ v w, r * Q v w = 2 * g.tensor (A v) w +
      (trace ℝ (W) A - 6*t) * g.tensor v w) :
    ∀ v, A v = r • adjusted p Q v + t • v := by
  have a : r * sumDiag p Q = 6*trace ℝ (W) A - 24*t := by
    have f := p.trace A
    have j := dimension_trace p
    unfold sumDiag Metric.diagonal
    unfold Metric.diagonal at f j
    simp only [mul_sub,h]
    linear_combination -2 * f + (trace ℝ (W) A - 6*t) * j
  intro v
  apply g.nondegenerate
  intro w
  rw [map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,adjusted_apply]
  linear_combination (g.tensor v w / 12) * a - (1/2) * h v w

end Overlap
end
end Radar
