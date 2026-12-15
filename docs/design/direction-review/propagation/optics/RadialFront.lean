import RadialDirection

/-! A radial family cannot shear. The field equations force
either a four-dimensional ambient space or zero physical transverse
expansion. Both the metric variation and the angular divergence
enter the calculation. -/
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

theorem lateral {v : W} (clock : v.1 = 0) (side : g.dot (unit x.2) v.2 = 0) :
    spread g x v = ‖x.2‖⁻¹ • v := by
  rw [spread_apply,Metric.residual,side,zero_smul,sub_zero]
  exact Prod.ext (by rw [Prod.smul_fst,clock,smul_zero]) rfl

theorem symmetric (g : Metric V) (x u v : W) :
    g.tensor (spread g x u) v = g.tensor u (spread g x v) := by
  simp only [spread_apply,Metric.tensor_apply,map_smul,smul_eq_mul,Metric.residual,
    LinearMap.smul_apply,map_sub,LinearMap.sub_apply,g.sym u.2 (unit x.2)]
  ring

variable [FiniteDimensional ℝ V]

theorem sum (g : Metric V) (h : x.2 ≠ 0) :
    trace ℝ (W) (spread g x) = ((Module.finrank ℝ (W) : ℝ) - 2) * ‖x.2‖⁻¹ := by
  rw [spread,map_smul,map_add,map_sub,trace_id,trace_smulRight,trace_smulRight,
    smul_eq_mul]
  simp only [axis,Metric.tensor_apply,g.dot_unit h,map_zero]
  ring

def Outward (g : Metric V) (r : W → ℝ) (F : W → (Op)) (x : W) :=
  ∀ᶠ z in 𝓝 x, Lit g r F z (ray z)

theorem Outward.here (w : Outward g r F x) : Lit g r F x (ray x) := by
  unfold Outward at w
  exact w.self_of_nhds

theorem right_angle (m : Front g F x ray (spread g x)) :
    spread g x (F x O) = ‖x.2‖⁻¹ • F x O := lateral m.axes.1 m.axes.2.2

theorem alternative (h : x.2 ≠ 0) (w : Outward g r F x) (z : F x ≠ 0)
    (d : Gradient g r x b) :
    Module.finrank ℝ (W) = 4 ∨ ‖x.2‖⁻¹ + g.tensor b (ray x) = 0 := by
  have m := lit_front w z (rate g h)
  have n := m.here.negative z
  have v := m.optical w.here.1 d
    ((g.tensor_symm _ _).trans (m.here.cross O))
  rw [right_angle m,sum g h,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul] at v
  have eq : ((Module.finrank ℝ (W) : ℝ) - 4) * (‖x.2‖⁻¹ + g.tensor b (ray x)) = 0 := by
    apply mul_right_cancel₀ n.ne
    linear_combination -v
  rcases mul_eq_zero.mp eq with i|i
  · left
    exact_mod_cast sub_eq_zero.mp i
  exact .inr i

end Cone
end
end Radar.Maxwell
