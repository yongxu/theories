import ResolutionSmooth
import Derivations

/-! Constant weights allow a derivative to pass through
one contraction and allow two contractions to commute. -/
namespace Radar.Metric
noncomputable section
open scoped ContDiff
open LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Metric V} {e a b : V}
local notation "W" => ℝ × V

namespace Resolution
variable (r : Resolution g)

theorem subtract (f k : W → ℝ) :
    r.diagonal (fun u => f u - k u) = r.diagonal f - r.diagonal k := by
  simp only [diagonal,mul_sub,Finset.sum_sub_distrib]

theorem twice (f : W → W → ℝ) :
    r.diagonal (fun j => r.diagonal (fun i => f i j + f j i)) =
      2 * r.diagonal (fun j => r.diagonal (f j)) := by
  have s : r.diagonal (fun j => r.diagonal (fun i => f i j)) =
      r.diagonal (fun j => r.diagonal (f j)) := by
    simp only [diagonal,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [two_mul]
  simp only [diagonal,mul_add,Finset.sum_add_distrib] at s ⊢
  rw [s]

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {x : U} {A : U → (ℝ × V) → ℝ}

theorem smooth (h : ∀ i, ContDiffAt ℝ ∞ (fun y => A y i) x) :
    ContDiffAt ℝ ∞ (fun y => r.diagonal (A y)) x :=
  ContDiffAt.sum (fun i _ => (contDiffAt_const (c := r.weight i)).mul (h (r.axis i)))

theorem derivative (F : LocalFrame U (ℝ × V)) (u : W)
    (h : ∀ i, ContDiffAt ℝ ∞ (fun y => A y i) x) :
    F.D u (fun y => r.diagonal (A y)) x =
      r.diagonal (fun i => F.D u (fun y => A y i) x) := by
  have d := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((h (r.axis i)).differentiableAt (by simp)).hasFDerivAt.const_mul (r.weight i))
  change (fderiv ℝ (fun y => ∑ i, r.weight i * A y (r.axis i)) x) (F.vec x u) = _
  rw [d.fderiv,ContinuousLinearMap.sum_apply]
  rfl

end Resolution
end
end Radar.Metric
