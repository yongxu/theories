import OneJet

/-! One scalar component of the local divergence. This is a
first derivative measurement. It compares two specified fields,
not just the value of a field at an event. -/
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

open Metric
variable {e u : V} [FiniteDimensional ℝ V]

theorem divergence (flat : FreeAt g (fun _ => 1) F x) (d : Gradient g r x b)
    (read : Data g r F x Q) (v : W) :
    trace ℝ (W) (Q v) = (r x^2)⁻¹ *
      (((Module.finrank ℝ (W) : ℝ)-4) * g.tensor b (F x v)) := by
  obtain ⟨_,z,P,l,_,s⟩ := flat
  rw [read.unique d ((flat_data.mp l).revise d),source z,s v,zero_add]

theorem has_data (flat : FreeAt g (fun _ => 1) F x) (d : Gradient g r x b) :
    ∃ Q, Data g r F x Q := by
  obtain ⟨_,_,P,l,_,_⟩ := flat
  exact ⟨_,(flat_data.mp l).revise d⟩

def probe (g : Metric V) (e u : V) := beam g (1,e) (polar g (1,e) (0,u))

theorem scalar_test (ee : g.dot e e = 1) (eu : g.dot e u = 0) (uu : g.dot u u = 1) :
    let Measure := Data g (ruler g (1,0)) (probe g e u) 0
    (∃ Q, Measure Q) ∧ ∀ Q, Measure Q →
      trace ℝ (W) (Q (0,u)) = 4-(Module.finrank ℝ (W) : ℝ) := by
  have t : FreeAt g (fun _ => 1) (probe g e u) 0 :=
    screen_beam ee ((side_iff ee u).mpr eu)
  have d := ruler_at g (1,0)
  refine ⟨has_data t d,fun Q read => ?_⟩
  rw [divergence t d read,probe,at_zero,polar_apply]
  simp [ruler,tensor_apply,eu,uu]

theorem single_read (ee : g.dot e e = 1) (eu : g.dot e u = 0) (uu : g.dot u u = 1)
    (p : Data g (ruler g (1,0)) (probe g e u) 0 P) :
    trace ℝ (W) (P (0,u)) = 0 ↔ Module.finrank ℝ V = 3 := by
  rw [(scalar_test ee eu uu).2 P p,sub_eq_zero,eq_comm]
  norm_cast
  rw [Module.finrank_prod,Module.finrank_self]
  omega

end
end Radar.Maxwell
