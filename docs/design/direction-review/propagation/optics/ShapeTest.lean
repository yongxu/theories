import Expansion
import LastRate

/-! A sharp threshold for one nonzero beam. Measure the
fractional transverse separation rate in the polarization
direction. Compare all perpendicular rates with that one.
No count, preferred basis or mean rate enters the test. -/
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

variable [FiniteDimensional ℝ V] {K : (ℝ × V) → ℝ × V} {L : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
local notation "O" => ((1,0) : ℝ × V)

open Metric

omit [FiniteDimensional ℝ V] in
theorem normalize_rate {U : End V} {v : V} {c : ℝ}
    (n : v ≠ 0) (q : 2*g.dot v (U v) = c*g.dot v v) :
    2*g.dot (unit v) (U (unit v)) = c := by
  have j : 2*g.dot (unit v) (U (unit v)) = c*g.dot (unit v) (unit v) := by
    simp only [unit,map_smul,LinearMap.smul_apply,smul_eq_mul]
    linear_combination (‖v‖⁻¹)^2 * q
  rwa [g.dot_unit n,mul_one] at j

def direction (F : (ℝ × V) → (Op)) (x : W) := unit (F x O).2

namespace Front
variable (t : Front g F x K L)
include t

theorem polarization_rate (m : FreeAt g r F x) (d : Gradient g r x b) :
    let U := expansion g b (K x) L
    2*g.dot (direction F x) (U (direction F x)) =
      trace ℝ V U - g.dot (K x).2 (U (K x).2) :=
  normalize_rate t.axes.2.1 (t.half m d)

theorem shape_test (m : FreeAt g r F x) (d : Gradient g r x b)
    (n : g.dot (direction F x) (expansion g b (K x) L (direction F x)) ≠ 0) :
    g.HalfBound (K x).2 (direction F x) (expansion g b (K x) L) ↔
      Module.finrank ℝ (W) = 4 := by
  rw [direction,half_test t.speed (g.dot_unit t.axes.2.1) (g.unit_right t.axes.2.2)
    _ n (t.polarization_rate m d),Module.finrank_prod,Module.finrank_self]
  omega

theorem fixed_ray (m : FreeAt g r F x) (d : Gradient g r x b)
    (unchanged : L = 0) (live : g.tensor b (K x) ≠ 0) : Module.finrank ℝ (W) = 4 := by
  subst L
  have j (v : V) (vv : g.dot v v = 1) :
      g.dot v (expansion g b (K x) 0 v) = g.tensor b (K x) := by
    simp [expansion_apply,vv]
  have q := j (direction F x) (g.dot_unit t.axes.2.1)
  apply (t.shape_test m d (q.trans_ne live)).mp
  intro v _ _ h
  rw [j v h,q,div_self live]
  norm_num

end Front

end
end Radar.Maxwell
