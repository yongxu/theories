import ShapeDerivative

/-! One derivative of the common eigenvalue can be read from
two curvature components. We commute the actual covariant
derivatives, including the bracket of the moving frame. -/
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

theorem exchange (i : x ∈ F.region) (u v : W) :
    F.riem p x u v (A.grad p x) =
      F.D u (fun y => A.hess p y v) x + F.omega p x u (A.hess p x v) -
      (F.D v (fun y => A.hess p y u) x + F.omega p x v (A.hess p x u)) -
      A.hess p x (F.bracket x u v) := by
  have h : F.lie (fun _ => u) (fun _ => v) x = F.bracket x u v := by
    simp [lie,D]
  rw [← F.commutator_covariant p i (contDiffAt_const (c := u))
    (contDiffAt_const (c := v)) (A.regular p i)]
  change _ - _ - (F.D (F.lie _ _ x) (A.grad p) x + F.omega p x (F.lie _ _ x) (A.grad p x)) = _
  rw [h]
  rfl

variable {A p} {k l z : ℝ × V}

theorem component (i : x ∈ F.region)
    (r : ∀ y ∈ F.region, ∃ t, A.Shape p y k t)
    (n : g.tensor k k = 0) (u : g.tensor l k = 1)
    (j : g.tensor z k = 0) (a : F.omega p x k k = 0) (v : W) :
    g.tensor z (F.riem p x k v (A.grad p x)) =
      F.D k (A.level p k l) x * g.tensor z v := by
  obtain ⟨t,d⟩ := r x i
  rw [A.exchange p i]
  simp only [map_sub,map_add,side_deriv i r n u j,d.side n u j,d.value n u v,
    d.value n u k,n,a,smul_zero,mul_zero,zero_smul,add_zero,map_smul,smul_eq_mul,j,
    ← F.torsion p x k v]
  ring

end LocalFrame.Units
end
end Radar
