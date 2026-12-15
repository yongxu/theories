import RadialAmplitude

/-! Two stations can use different velocities. Divide the
observed energy by the square of the local arrival rate of a
common label. Unequal answers force spacetime dimension four. -/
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

def width (r : W → ℝ) (e : V) (t : ℝ) := t * r (t • ((1,e):W))

theorem Path.width_deriv (m : Path g r F e t) (one : ‖e‖ = 1) (h : 0 < t)
    (live : F (t • ((1,e):W)) ≠ 0) (other : Module.finrank ℝ (W) ≠ 4) :
    HasDerivAt (width r e) 0 t := by
  obtain ⟨w,b,d⟩ := m
  have u := on_radius e one h
  have z := (alternative (norm_ne_zero_iff.mp (u.trans_ne h.ne')) w live d).resolve_left other
  rw [u,along e one h] at z
  convert (hasDerivAt_id' t).mul (shift (d.2 (1,e))) using 1
  rw [show g.tensor b (1,e) = -t⁻¹ from eq_neg_of_add_eq_zero_right z]
  have n := h.ne'
  field_simp
  ring

theorem Path.read {v : ℝ × V} (m : Path g r F e t) (one : ‖e‖ = 1) (h : 0 < t)
    (receive : g.tensor (1,e) v ≠ 0) (c : ℝ) :
    reading g r F (t • ((1,e):W)) v c = flow g F e t / (width r e t ^ 2 * c^2) := by
  have j := m.1.here
  have w := (actual_flux j.1.1 j.1.2.1 j.2.1 j.2.2.1).mp j.2.2.2
  rw [local_reading j.1.1 w (by rw [along e one h];exact receive),flow,width]
  have b := h.ne'
  by_cases d : c = 0
  · simp [d]
  have f := j.1.1.ne'
  field_simp

theorem width_same (one : ‖e‖ = 1) (h : 0 < t) (le : t ≤ T)
    (w : ∀ s ∈ Icc t T, Path g r F e s) (live : flow g F e t ≠ 0)
    (other : Module.finrank ℝ (W) ≠ 4) : width r e T = width r e t := by
  apply flat_on le
  intro z i
  apply (w z i).width_deriv one (h.trans_le i.1) _ other
  intro zero
  have e' := transport one h i.1 (fun y j => w y ⟨j.1,j.2.trans i.2⟩)
  exact live (e'.symm.trans (by rw [flow,intensity,zero]; simp))

theorem two_stations {v u : ℝ × V} {c : ℝ}
    (one : ‖e‖ = 1) (h : 0 < t) (le : t ≤ T)
    (w : ∀ s ∈ Icc t T, Path g r F e s)
    (first : g.tensor (1,e) v ≠ 0) (last : g.tensor (1,e) u ≠ 0)
    (split : reading g r F (t • ((1,e):W)) v c ≠ reading g r F (T • ((1,e):W)) u c) :
    Module.finrank ℝ (W) = 4 := by
  by_contra other
  apply split
  rw [(w _ (left_mem_Icc.mpr le)).read one h first c,
    (w _ (right_mem_Icc.mpr le)).read one (h.trans_le le) last c,transport one h le w]
  by_cases live : flow g F e t = 0
  · simp [live]
  rw [width_same one h le w live other]

end Cone
end
end Radar.Maxwell
