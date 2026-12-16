import SectorValue
import StationaryAxes

/-! The two actual meters on the constructed wave. The
polarization becomes perpendicular once. Their initial energy
readings have the same sign and are nonzero. -/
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

variable [FiniteDimensional ℝ V]
variable (tri : g.Triad e p q) (m : Admissible g r) (h : 0 < t)
include tri m h

theorem angle (s : ℝ) :
    orientation r (field g e p q) e t s = unit (sweep p q s) := by
  rw [(clear tri m s h).angle h,emitted,around tri s h,smul_inv_smul₀ h.ne']

theorem crosses (s : ℝ) :
    crossing g r (field g e p q) e t s ↔ s = 1 := by
  have u := norm_ne_zero_iff.mpr (distinct tri s)
  have j : sweep p q 0 = p := by simp [sweep]
  have i : g.dot p (sweep p q s) = 1-s := by simp [sweep,tri.aa,tri.ab]
  rw [crossing,angle tri m h,angle tri m h,j]
  have n := plane_unit tri.aa
  simp only [unit,n,inv_one,one_smul,map_smul,smul_eq_mul,i,mul_eq_zero,
    inv_eq_zero,or_iff_right u,sub_eq_zero]
  exact eq_comm

theorem quarter : First g r (field g e p q) e t 1 :=
  ⟨zero_lt_one,(crosses tri m h 1).mpr rfl,
    fun _ i z => i.2.ne ((crosses tri m h _).mp z)⟩

theorem initial_power :
    signal g r (field g e p q) e t 0 = (t^2 * r (event e 0 t)^4)⁻¹ := by
  have d := (clear tri m 0 h).1.here
  have k := (lit_iff.mp d).2
  rw [signal,raised,stress_changes,power k,k.1,around tri 0 h]
  have j : sweep p q 0 = p := by simp [sweep]
  simp only [j,map_smul,LinearMap.smul_apply,smul_eq_mul,Metric.tensor_apply,tri.aa]
  have v := d.1.1.ne'
  have l := h.ne'
  field_simp
  ring

omit tri m [FiniteDimensional ℝ V] in
theorem frozen_clock (one : ‖e‖ = 1) (S : ℝ) :
    Clock frozen e t S (fun s => t⁻¹*s) := by
  intro s _
  rw [frozen,event_radius e one h]
  simpa using (hasDerivAt_id' s).const_mul t⁻¹

end Cone
end
end Radar.Maxwell
