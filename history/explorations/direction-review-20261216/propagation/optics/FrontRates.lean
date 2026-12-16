import NullFront

/-! Differentiate the null direction and transverse amplitude.
The gradient of the field is obtained from the measured wave.
No condition on transport of the polarization was supplied. -/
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

namespace Front
variable (t : Front g F x K L)
include t

theorem here : Along g (K x) (F x) := t.rays.self_of_nhds

theorem transverse_rate (u : W) : g.tensor (L u) (K x) = 0 := by
  have d := inner_rate g (t.rate u) (t.rate u)
  have m := d.congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ)) (by
    filter_upwards [on_line t.rays u] with s p using p.2.1.symm)
  have w := m.unique (hasDerivAt_const _ _)
  simp only [zero_smul,add_zero,g.tensor_symm (K x)] at w
  linarith

theorem normal_rate (u : W) : g.tensor (L u) O = 0 := by
  have d := inner_rate g (t.rate u) (hasDerivAt_const 0 O)
  have m := d.congr_of_eventuallyEq (f₁ := fun _ => (1:ℝ)) (by
    filter_upwards [on_line t.rays u] with s p using p.1.symm)
  simpa using m.unique (hasDerivAt_const _ _)

theorem orthogonal (p : Partial F x P) (u v : W) :
    g.tensor (P v u) (K x) = -g.tensor (F x v) (L u) := by
  have d := inner_rate g (p u v) (t.rate u)
  have m := d.congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ)) (by
    filter_upwards [on_line t.rays u] with s j using (j.cross _).symm)
  simpa using eq_neg_of_add_eq_zero_left (m.unique (hasDerivAt_const _ _))

theorem skew (p : Partial F x P) (u v w : W) :
    g.tensor (P v u) w = -g.tensor (P w u) v := by
  have d := inner_rate g (p u v) (hasDerivAt_const 0 w)
  have a := (inner_rate g (p u w) (hasDerivAt_const 0 v)).neg
  have j := a.congr_of_eventuallyEq (f₁ := fun s => g.tensor (F (x+s • u) v) w) (by
    filter_upwards [on_line t.rays u] with s i using i.2.2.1.swap _ _)
  simpa using d.unique j

theorem polarization (p : Partial F x P) (u v : W) :
    P v u = (g.tensor (L u) v • F x O + g.tensor (K x) v • P O u) -
      (g.tensor (P O u) v • K x + g.tensor (F x O) v • L u) := by
  have a := (inner_rate g (t.rate u) (hasDerivAt_const 0 v)).smul (p u O)
  have b := (inner_rate g (p u O) (hasDerivAt_const 0 v)).smul (t.rate u)
  have c := (a.sub b).congr_of_eventuallyEq (f₁ := fun s => F (x+s • u) v) (by
    filter_upwards [on_line t.rays u] with s j using j.value _)
  simpa only [zero_smul,add_zero,zero_add,map_zero,add_comm] using (p u v).unique c

end Front

end
end Radar.Maxwell
