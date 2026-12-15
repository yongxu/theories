import SheetTimeRates
import SheetTimeAxis
import SheetNeed

/-! A global increasing time on the entire expanding half-space.
Neither the sign of the mass nor the choice of the cosmological
constant is restricted. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

open Maxwell.Cone
variable (M : Mass) (Λ : ℝ)

def timeFunction (x : W) :=
  S.k.1 * (totalTo (phaseWeight M Λ) (S.α x) + totalTo radiusWeight (S.β x))

theorem smooth_time : ContDiff ℝ ∞ (S.timeFunction M Λ) :=
  contDiff_const.mul (((Dark.primitive (phaseWeight_smooth M Λ)).comp S.alpha_smooth).add
    ((Dark.primitive radiusWeight_smooth).comp S.beta_smooth))

theorem time_rate (i : x ∈ S.zone) (u : W) :
    (S.frame m).D u (S.timeFunction M Λ) x = S.k.1 *
      ((phaseWeight M Λ (S.α x) - radiusWeight (S.β x)*S.B m x)*S.α u +
        radiusWeight (S.β x)*S.β u) := by
  have d := S.point m ((S.smooth_time M Λ).differentiable (by simp) x) u
  have a := S.point m (S.alpha_smooth.differentiable (by simp) x) u
  have b := S.point m (S.beta_smooth.differentiable (by simp) x) u
  rw [S.D_phase m i] at a
  rw [S.D_radius m i] at b
  have c := (total_deriv (phaseWeight_smooth M Λ).continuous
    (S.α (x+(0:ℝ) • (S.frame m).vec x u))).comp 0 a
  have e := (total_deriv radiusWeight_smooth.continuous
    (S.β (x+(0:ℝ) • (S.frame m).vec x u))).comp 0 b
  rw [d.unique ((c.add e).const_mul S.k.1)]
  simp only [zero_smul,add_zero,speed]
  ring

theorem time_control (eq : ∀ s r : ℝ, 0 < r → m.value (s,r) = (M.make Λ).value (s,r)) :
    (S.frame m).TimeControl g (S.timeFunction M Λ) := by
  apply LocalFrame.controlled (fun y _ => (S.smooth_time M Λ).differentiable (by simp) y)
    (fun y _ => ((S.smooth_time M Λ).fderiv_right (m := ∞) (by simp)).continuous.continuousAt)
  intro x i
  have a : 0 < S.β x := i
  have b : 0 < phaseWeight M Λ (S.α x) - radiusWeight (S.β x)*S.B m x := by
    rw [B,coord,eq _ _ a]
    exact safe_ratio a _ _
  obtain ⟨c,t,h⟩ := S.joint_margin b (radiusWeight_pos a)
  refine ⟨c,t,fun w j => ?_⟩
  exact (h w j).trans_eq (S.time_rate m M Λ i w).symm

end Sheet
end
end Radar.Optics
