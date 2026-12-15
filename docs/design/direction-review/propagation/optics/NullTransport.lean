import ScreenTraceLaw

/-! A null two-form in an orthonormal frame. Separate the equations
that transport intensity from the ones that constrain expansion.
There is no division by intensity, even at zeros of the field. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {k l a u v : ℝ × V} {L M : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {θ : ℝ}


/-- The first derivatives of the two factors are covariant derivatives.
Below they will be taken from a smooth moving frame. -/
structure Law (g : Metric V) (k a : W) (L M : Op) : Prop where
  null : g.tensor k k = 0
  side : g.tensor k a = 0
  symmetric : ∀ v w, g.tensor (L v) w = g.tensor v (L w)
  normal : ∀ v, g.tensor (L v) k = 0
  cross : ∀ v, g.tensor (L v) a + g.tensor k (M v) = 0
  closed : Closed g (Cone.change g k a L M)
  silent : Silent (Cone.change g k a L M)

namespace Law
variable (p : Law g k a L M)
include p

theorem affine : L k = 0 := by
  apply g.nondegenerate
  intro v
  rw [p.symmetric,g.tensor_symm k (L v),p.normal v,map_zero,LinearMap.zero_apply]

theorem transport (h : g.tensor k l = 1) :
    g.tensor (M k) a = -g.tensor (L a) a := by
  have q := p.closed k l a
  simp only [Cone.variation,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,p.affine,map_zero,LinearMap.zero_apply,h,
    g.tensor_symm a k,p.null,p.side,p.normal,g.tensor_symm (M a) k] at q
  linarith [p.cross a]

variable [FiniteDimensional ℝ V]

theorem balance (h : g.tensor k l = 1) :
    2*g.tensor (L a) a = trace ℝ (W) L * g.tensor a a := by
  have t := p.silent a
  rw [Cone.divergence,g.tensor_symm a (L a),g.tensor_symm a (M k),p.side,p.transport h] at t
  linarith

theorem constraint (h : g.tensor k l = 1) (w : Round g k L θ) :
    ((Module.finrank ℝ (W) : ℝ)-4)*θ*g.tensor a a = 0 := by
  have t := p.balance h
  rw [w a p.side,transverse_trace h p.symmetric p.null p.affine w] at t
  linear_combination -t

theorem still (h : g.tensor k l = 1) (w : Round g k L θ)
    (other : Module.finrank ℝ (W) ≠ 4) : g.tensor (M k) a = 0 := by
  have n : (Module.finrank ℝ (W) : ℝ)-4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast other)
  rw [p.transport h,w a p.side,neg_eq_zero]
  exact (mul_eq_zero.mp (by rw [← mul_assoc]; exact p.constraint h w :
    ((Module.finrank ℝ (W) : ℝ)-4)*(θ*g.tensor a a)=0)).resolve_left n

end Law
end
end Radar.Optics
