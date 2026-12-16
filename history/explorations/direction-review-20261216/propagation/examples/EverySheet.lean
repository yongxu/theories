import PotentialTime
import SheetTimeAxis
import SheetRates
import ShortWindows

/-! Causal intervals shrink locally throughout the chart,
for any smooth potential, any number of expanding and missing
directions, and with no field equations. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open Maxwell.Cone
variable (S : Sheet g) [FiniteDimensional ℝ V] (m : Potential)

def increasing (x : W) :=
  S.k.1 * (totalTo m.cap (S.α x) + m.vertical (S.β x))

theorem regular_time (i : x ∈ S.zone) : ContDiffAt ℝ 1 (S.increasing m) x :=
  contDiffAt_const.mul
    (((Potential.primitive m.cap_continuous).contDiffAt.comp x
      (S.alpha_smooth.contDiffAt.of_le (by simp))).add
    ((m.vertical_smooth i).comp x (S.beta_smooth.contDiffAt.of_le (by simp))))

theorem increasing_rate (i : x ∈ S.zone) (v : W) :
    (S.frame m).D v (S.increasing m) x = S.k.1 *
      ((m.cap (S.α x) - (m.cap (Real.log (S.β x)))⁻¹ * S.B m x)*S.α v +
        (m.cap (Real.log (S.β x)))⁻¹*S.β v) := by
  have d := S.point m ((S.regular_time m i).differentiableAt (by simp)) v
  have a := S.point m (S.alpha_smooth.differentiable (by simp) x) v
  have b := S.point m (S.beta_smooth.differentiable (by simp) x) v
  rw [S.D_phase m i] at a
  rw [S.D_radius m i] at b
  have c := (total_deriv m.cap_continuous
    (S.α (x+(0:ℝ) • (S.frame m).vec x v))).comp 0 a
  have e := (m.vertical_rate (r := S.β (x+(0:ℝ) • (S.frame m).vec x v))
    (by simpa using (show 0 < S.β x from i))).comp 0 b
  rw [d.unique ((c.add e).const_mul S.k.1)]
  simp only [zero_smul,add_zero,speed]
  ring

theorem chronology : (S.frame m).TimeControl g (S.increasing m) := by
  apply LocalFrame.controlled (fun y h => (S.regular_time m h).differentiableAt (by simp))
    (fun y h => ((S.regular_time m h).fderiv_right (m := 0) (by simp)).continuousAt)
  intro x i
  have a : 0 < S.β x := i
  obtain ⟨c,t,h⟩ := S.joint_margin (m.margin (S.α x) a) (inv_pos.mpr (m.cap_pos _))
  exact ⟨c,t,fun w j => (h w j).trans_eq (S.increasing_rate m i w).symm⟩

theorem tight : (S.frame m).Tight g := (S.chronology m).tight

end Sheet
end
end Radar.Optics
