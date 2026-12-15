import Widening

/-! Differentiate the front and the field along actual curves.
The two terms in the field derivative come from the prefactor
and from the simultaneous turn of direction and polarization. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

open Metric
variable {l : ℝ × V} {s t : ℝ}

theorem slope_rate (pos : 0 < depth g l x) (a v : W) :
    HasDerivAt (fun t : ℝ => slope g l a (x+t • v))
      (-(depth g l x)⁻¹ * g.tensor (tangent g l a x) v) 0 := by
  have q := (phase g a x v).neg.div ((phase g l x v).const_add 1)
    (by simpa [depth] using pos.ne')
  simp only [Pi.neg_apply,zero_smul,add_zero] at q
  convert q using 1
  simp only [tangent,sliding,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,slope,depth]
  unfold depth at pos
  field_simp
  ring

theorem pivot (g : Metric V) (k l a v : W) (s : ℝ) :
    polar g (widening k l a s) (sliding l a s) v =
      polar g k a v + s • polar g k l v + (s^2/2) • polar g a l v := by
  simp only [polar_apply,widening,sliding,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  module

theorem pivot_rate (g : Metric V) (k l a v : W) (s : ℝ) :
    HasDerivAt (fun t : ℝ => polar g (widening k l a t) (sliding l a t) v)
      (polar g (widening k l a s) l v) s := by
  simp_rw [pivot]
  have q := (((hasDerivAt_const s (polar g k a v)).add
    ((hasDerivAt_id' s).smul_const (polar g k l v))).add
      ((((hasDerivAt_id' s).pow 2).div_const 2).smul_const (polar g a l v)))
  convert q using 1
  norm_num
  simp only [polar_apply,widening,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  module

def fan_derivative (g : Metric V) (k l a : W) (s : ℝ) (v : W) :=
  (-(s^2)⁻¹) • (symbol g l (polar g k a) v + symbol g a (polar g k l) v)

theorem fan_rate (pos : 0 < depth g l x) (k a : W) :
    Partial (fan g k l a) x
      (fan_derivative g (sheet g k l a x) l (tangent g l a x) (depth g l x)) := by
  intro u v
  have q := slope_rate pos a u
  have f := (pivot_rate g k l a v (slope g l a (x+(0:ℝ) • u))).scomp 0 q
  have j := (((phase g l x u).const_add 1).inv (by simpa [depth] using pos.ne')).smul f
  simp only [Pi.inv_apply,Function.comp_apply,zero_smul,add_zero] at j
  convert j using 1
  simp only [fan_derivative,symbol,smulRight_apply,LinearMap.smul_apply,LinearMap.add_apply,
    sheet,tangent,depth,div_eq_mul_inv,← inv_pow]
  module

end
end Radar.Maxwell
