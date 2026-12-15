import TraceShape

/-! Differentiate the norm of the gradient with the original
metric connection. This keeps the null component of the Hessian. -/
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

def length (p : g.Basis3 e a b) (y : U) := g.tensor (A.grad p y) (A.grad p y)

theorem length_deriv (i : x ∈ F.region) (v : W) :
    F.D v (A.length p) x = 2 * g.tensor (A.hess p x v) (A.grad p x) := by
  unfold length
  rw [F.D_pair p (A.regular p i) (A.regular p i),A.hess_apply,map_add,
    LinearMap.add_apply]
  have m := F.metric p x v (A.grad p x) (A.grad p x)
  rw [g.tensor_symm (A.grad p x)] at m
  rw [g.tensor_symm (A.grad p x)]
  linarith

theorem smooth_length (i : x ∈ F.region) : ContDiffAt ℝ ∞ (A.length p) x :=
  smooth_tensor p (A.regular p i) (A.regular p i)

variable {A p} {k l : ℝ × V} {t : ℝ}

theorem Shape.norm_rate (i : x ∈ F.region) (h : A.Shape p x k t)
    (n : g.tensor k k = 0) (u : g.tensor l k = 1) :
    F.D l (A.length p) x = 2 * (A.level p k l x * g.tensor l (A.grad p x) +
      t * g.tensor k (A.grad p x)) := by
  rw [A.length_deriv p i,h.value n u,g.tensor_symm k l,u,mul_one]
  simp only [map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]

end LocalFrame.Units
end
end Radar
