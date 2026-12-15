import ScaleEvolution

/-! Differentiating the scalar equation closes a linear system. -/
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

variable {A : F.Units}

theorem smooth_aux (i : x ∈ F.region) :
    ContDiffAt ℝ ∞ (auxiliary A p) x :=
  (A.smooth_length p i).div (contDiffAt_const.mul (A.smooth i))
    (mul_ne_zero two_ne_zero (A.pos x).ne')

theorem aux_rate (c : C.SameCones g) (i : x ∈ F.region) (v : W) :
    let A := c.units p
    F.D v (auxiliary A p) x = g.tensor (adjusted p (C.gap p q x) v) (A.grad p x) := by
  let A := c.units p
  have r : 0 < A.rate x := A.pos x
  have t : (fun y => A.rate y • auxiliary A p y) = fun y => (1/2:ℝ) • A.length p y := by
    funext y
    have h := A.pos y
    rw [auxiliary,smul_eq_mul,smul_eq_mul]
    field_simp
  have a := LocalFrame.Units.times F (A.smooth i) (smooth_aux p (A := A) i) v
  rw [t,LocalFrame.Units.times F (contDiffAt_const (c := (1/2:ℝ))) (A.smooth_length p i),
    A.length_deriv p i,A.gradient p] at a
  have z : F.D v (fun _ => (1/2:ℝ)) x = 0 := by simp [D]
  have e : A.hess p x v = A.rate x • adjusted p (C.gap p q x) v +
      auxiliary A p x • v := recover_hess p q c i v
  rw [z,zero_smul,add_zero,e,map_add,LinearMap.add_apply,map_smul,map_smul,
    LinearMap.smul_apply,LinearMap.smul_apply,g.tensor_symm v] at a
  simp only [smul_eq_mul] at a
  apply mul_left_cancel₀ r.ne'
  change A.rate x * F.D v (auxiliary A p) x = A.rate x * _
  linear_combination -a

end Overlap
end
end Radar
