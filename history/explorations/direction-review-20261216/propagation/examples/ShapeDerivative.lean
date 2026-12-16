import AlignedRicci

/-! The transverse eigenvalue and its directional derivative
are defined from the Hessian. No smooth choice of source or of
an undetermined metric coefficient is assumed. -/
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

def level (p : g.Basis3 e a b) (k l : W) (x : U) :=
  g.tensor l (A.hess p x k)

theorem smooth_level (i : x ∈ F.region) (k l : W) :
    ContDiffAt ℝ ∞ (A.level p k l) x :=
  p.linear_smooth (g.tensor l) (A.smooth_hess p i k)

variable {A p} {k l : ℝ × V} {t : ℝ}

theorem Shape.value (r : A.Shape p x k t) (n : g.tensor k k = 0)
    (u : g.tensor l k = 1) (v : W) :
    A.hess p x v = A.level p k l x • v + (t * g.tensor k v) • k := by
  obtain ⟨s,r⟩ := r
  simp only [level,r,n,mul_zero,zero_smul,add_zero,map_smul,smul_eq_mul,u,mul_one]

theorem Shape.side (r : A.Shape p x k t) (n : g.tensor k k = 0)
    (u : g.tensor l k = 1) {z : W} (j : g.tensor z k = 0) (v : W) :
    g.tensor z (A.hess p x v) = A.level p k l x * g.tensor z v := by
  rw [r.value n u,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,j,mul_zero,add_zero]

theorem side_deriv (i : x ∈ F.region)
    (r : ∀ y ∈ F.region, ∃ t, A.Shape p y k t)
    (n : g.tensor k k = 0) (u : g.tensor l k = 1) {z : W} (j : g.tensor z k = 0)
    (v w : W) :
    g.tensor z (F.D w (fun y => A.hess p y v) x) =
    F.D w (A.level p k l) x * g.tensor z v := by
  have h (y) (b : y ∈ F.region) :
      g.tensor z (A.hess p y v) = A.level p k l y * g.tensor z v :=
    (r y b).choose_spec.side n u j v
  have a := F.D_congr i h w
  rw [F.D_tensor p (A.smooth_hess p i v)] at a
  refine a.trans ?_
  rw [mul_comm]
  exact DFunLike.congr_fun ((((A.smooth_level p i k l).differentiableAt
    (by simp)).hasFDerivAt.mul_const (g.tensor z v)).fderiv) (F.vec x w)

end LocalFrame.Units
end
end Radar
