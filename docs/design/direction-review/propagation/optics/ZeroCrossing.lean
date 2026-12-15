import Redshift

/-! Work with the square of the detector rate. Its derivative vanishes
in the dark too, even if polarization is undefined there. -/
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

variable {s u : ℝ} {R C₀ M D N H : ℝ → ℝ} {v : ℝ × V}

variable [FiniteDimensional ℝ V]

theorem OpenPath.still (w : OpenPath g r F x) (n : x.2 ≠ 0)
    (other : Module.finrank ℝ (W) ≠ 4) :
    HasDerivAt (fun u : ℝ => intensity g F (x+u • ray x) / r (x+u • ray x)^2) 0 0 := by
  obtain ⟨v,b,d⟩ := w
  have pos := d.1.ne'
  have i := intensity_deriv n v d
  have h := i.div ((d.2 (ray x)).pow 2) (by simpa using pow_ne_zero 2 pos)
  convert h using 1
  simp only [zero_smul,add_zero]
  by_cases z : F x = 0
  · simp [intensity,z]
  have p := (alternative n v z d).resolve_left other
  rw [show g.tensor b (ray x) = -‖x.2‖⁻¹ from eq_neg_of_add_eq_zero_right p]
  norm_num
  ring

theorem rate_squared (one : ‖e‖ = 1) (h : 0 < t) (m : OpenPath g r F (event e s t))
    (other : Module.finrank ℝ (W) ≠ 4) :
    HasDerivAt (fun u => intensity g F (event e s u) / r (event e s u)^2) 0 t := by
  have u := event_radius e one h s
  have z := m.still (norm_ne_zero_iff.mp (u.trans_ne h.ne')) other
  rw [event_ray e one h] at z
  have k := z
  rw [← sub_self t] at k
  have q := k.comp (h := fun x : ℝ => x-t) t ((hasDerivAt_id' t).sub_const t)
  have eq (x : ℝ) : event e s t + (x-t) • ((1,e):W) = event e s x := by
    unfold event
    rw [sub_smul]
    abel
  simpa only [Function.comp_def,eq,mul_one,sub_self] using q

end Cone
end
end Radar.Maxwell
