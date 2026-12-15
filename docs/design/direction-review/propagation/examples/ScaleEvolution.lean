import CurvatureGap
import SizeDerivative

/-! Use the difference of Ricci tensors to obtain the entire
Hessian of the reciprocal conformal factor. -/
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

def auxiliary (A : F.Units) (p : g.Basis3 e a b) (y : U) :=
  A.length p y / (2 * A.rate y)

theorem recover_hess (c : C.SameCones g) (i : x ∈ F.region) (v : W) :
    let A := c.units p
    A.hess p x v = A.rate x • adjusted p (C.gap p q x) v + auxiliary A p x • v := by
  let A := c.units p
  have r : 0 < A.rate x := A.pos x
  apply solve_trace
  intro u w
  have a := (c.normalized p).ricci p q (show x ∈ A.frame.region from i) u w
  rw [show ((c.units p).normal C).atPoint x = C.atPoint x from rfl,
    LocalFrame.Units.matrix,LocalFrame.Units.matrix,(c.units p).ricci p i] at a
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at a
  rw [C.gap_apply]
  have b : A.rate x * auxiliary A p x =
      g.tensor (A.grad p x) (A.grad p x)/2 := by
    rw [auxiliary,LocalFrame.Units.length]
    field_simp
  apply mul_left_cancel₀ r.ne'
  unfold A at b ⊢
  linear_combination a + 6 * g.tensor u w * b

end Overlap
end
end Radar
