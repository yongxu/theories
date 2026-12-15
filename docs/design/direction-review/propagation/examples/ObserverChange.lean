import FutureUnit

/-! An explicit Lorentz change which carries one unit velocity
to the other. It preserves the oriented beam direction and acts on
transverse vectors by adding multiples of the null generator. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

namespace Shift
variable {v w z : ℝ × V} {d : ℝ}

/-- A longitudinal boost and a null rotation in a single formula. -/
def adjust (g : Metric V) (k z : W) (d : ℝ) : Module.End ℝ (W) :=
  LinearMap.id + (g.tensor k).smulRight z -
    (d⁻¹ • (g.tensor z + (g.tensor z z/2) • g.tensor k)).smulRight k

theorem apply (g : Metric V) (k z : W) (d : ℝ) (u : W) :
    adjust g k z d u = u + g.tensor k u • z -
      (d⁻¹ * (g.tensor z u + g.tensor z z/2 * g.tensor k u)) • k := rfl

variable (null : g.tensor k k = 0) (link : g.tensor k z = d-1) (live : 0 < d)
include null link

theorem phase (u : W) :
    g.tensor k (adjust g k z d u) = d * g.tensor k u := by
  simp only [apply,map_add,map_sub,map_smul,smul_eq_mul,link,null]
  ring

include live in
theorem iso (u r : W) :
    g.tensor (adjust g k z d u) (adjust g k z d r) = g.tensor u r := by
  have kz := g.tensor_symm z k
  have uk := g.tensor_symm u k
  have uz := g.tensor_symm u z
  simp only [apply,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,uk,uz,kz,null,link]
  have n := live.ne'
  field_simp
  ring

omit null link in
theorem side (a : W) (p : g.tensor a k = 0) (u : W) :
    g.tensor a (adjust g k z d u) = g.tensor a u + g.tensor k u * g.tensor a z := by
  simp only [apply,map_sub,map_add,map_smul,smul_eq_mul,p,mul_zero,sub_zero]

omit null link in
theorem sends (time : g.tensor v v = 1) (later : g.tensor w w = 1)
    (move : v + g.tensor k v • z = w) (pos : 0 < g.tensor k v) :
    adjust g k z d v = w := by
  have b := later
  rw [← move] at b
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,time,
    g.tensor_symm v z] at b
  have m : g.tensor z v + g.tensor z z/2 * g.tensor k v = 0 := by
    apply mul_left_cancel₀ (mul_pos zero_lt_two pos).ne'
    linear_combination b
  simp [apply,move,m]

end Shift
end
end Radar.Radiation
