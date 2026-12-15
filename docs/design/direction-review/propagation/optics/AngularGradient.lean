import RadialFront

/-! The gradient of an angular coordinate on a two-plane.
All formulas hold off the axis of that plane. There is no
global choice of angle in the construction. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

def coord (g : Metric V) (p : V) (x : W) := g.dot p x.2
def lengthSq (g : Metric V) (p q : V) (x : W) := coord g p x ^ 2 + coord g q x ^ 2

def swirl (g : Metric V) (p q : V) (x : W) : W :=
  coord g p x • ((0,q):W) - coord g q x • ((0,p):W)

def arm (g : Metric V) (p q : V) (x : W) : W :=
  coord g p x • ((0,p):W) + coord g q x • ((0,q):W)

def tangent (g : Metric V) (p q : V) (x : W) : W :=
  (lengthSq g p q x)⁻¹ • swirl g p q x

def normal (g : Metric V) (p q : V) (x : W) : W :=
  (lengthSq g p q x)⁻¹ • arm g p q x

def shear (g : Metric V) (a b : W) :=
  (g.tensor a).smulRight b + (g.tensor b).smulRight a

theorem coord_rate (g : Metric V) (p : V) (x u : W) :
    HasDerivAt (fun t : ℝ => coord g p (x+t • u)) (coord g p u) 0 := by
  simpa [coord] using ((hasDerivAt_id' (0:ℝ)).mul_const (g.dot p u.2)).const_add (g.dot p x.2)

theorem shear_value (g : Metric V) (p q : V) (x u : W) :
    shear g (tangent g p q x) (normal g p q x) u =
      (lengthSq g p q x)⁻¹ • swirl g p q u +
        (-(2 * coord g p x * coord g p u + 2 * coord g q x * coord g q u) /
          lengthSq g p q x^2) • swirl g p q x := by
  let a := lengthSq g p q x
  have rate : a⁻¹ = (a⁻¹)^2 * (coord g p x ^ 2 + coord g q x ^ 2) := by
    change a⁻¹ = (a⁻¹)^2*a
    by_cases n : a = 0
    · simp [n]
    field_simp
  conv_rhs => lhs; lhs; rw [show (lengthSq g p q x)⁻¹ = _ from rate]
  simp only [shear,tangent,normal,LinearMap.add_apply,LinearMap.smulRight_apply,arm,swirl,
    map_smul,map_add,map_sub,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    smul_eq_mul,Metric.tensor_apply,zero_mul,div_eq_mul_inv,← inv_pow,coord,a]
  module

theorem tangent_deriv (n : lengthSq g p q x ≠ 0) (u : W) :
    HasDerivAt (fun t : ℝ => tangent g p q (x+t • u))
      (shear g (tangent g p q x) (normal g p q x) u) 0 := by
  have v := coord_rate g p x u
  have w := coord_rate g q x u
  have b := ((v.pow 2).add (w.pow 2)).inv (by simpa [lengthSq] using n)
  have m := b.smul ((v.smul_const ((0,q):W)).sub (w.smul_const ((0,p):W)))
  rw [shear_value]
  convert m using 1
  simp [lengthSq,swirl]

end Cone
end
end Radar.Maxwell
