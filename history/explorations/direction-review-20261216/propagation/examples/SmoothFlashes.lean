import SheetPotential
import DoubleFlash
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Two smooth disjoint flashes. The antiderivative is the
signed coefficient of 1/r, with arbitrary positive coupling. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set Maxwell.Cone
open scoped ContDiff

def envelope (s : ℝ) := expNegInvGlue s * expNegInvGlue (1-s)
def flashes (s : ℝ) := envelope (3*s) - envelope (3*s-2)

theorem envelope_on (s : ℝ) : envelope s ≠ 0 ↔ s ∈ Ioo (0:ℝ) 1 := by
  simp [envelope,mul_eq_zero,not_or]

theorem flashes_on (s : ℝ) : flashes s ≠ 0 ↔ LitTime s := by
  have a : envelope (3*s) ≠ 0 ↔ s ∈ Ioo (0:ℝ) (1/3) := by
    rw [envelope_on]
    simp only [mem_Ioo]
    constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith
  have b : envelope (3*s-2) ≠ 0 ↔ s ∈ Ioo (2/3:ℝ) 1 := by
    rw [envelope_on]
    simp only [mem_Ioo]
    constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith
  unfold flashes LitTime
  rw [← a,← b]
  by_cases p : envelope (3*s) = 0
  · simp [p]
  have i := (a.mp p).2
  have z : envelope (3*s-2) = 0 := not_ne_iff.mp fun u => by linarith [(b.mp u).1]
  simp [p,z]

theorem smooth_flashes : ContDiff ℝ ∞ flashes := by
  have e : ContDiff ℝ ∞ envelope :=
    expNegInvGlue.contDiff.mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  exact (e.comp (contDiff_const.mul contDiff_id)).sub
    (e.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

namespace Mass
variable (j : ℝ) {f : ℝ → ℝ}

def load (f : ℝ → ℝ) (s : ℝ) := j*f s^2
def amount (f : ℝ → ℝ) (s : ℝ) := 1 + totalTo (load j f) s

theorem amount_rate (d : Continuous f) (s : ℝ) :
    HasDerivAt (amount j f) (j*f s^2) s :=
  (total_deriv (w := load j f) (continuous_const.mul (d.pow 2)) s).const_add 1

def fromPulse (d : ContDiff ℝ ∞ f) : Mass where
  value := amount j f
  smooth := by
    have h := amount_rate j d.continuous
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (h s).differentiableAt,?_⟩
    rw [show deriv (amount j f) = load j f from funext fun s => (h s).deriv]
    exact contDiff_const.mul (d.pow 2)

theorem amount_pos {j : ℝ} (pos : 0 < j) (f : ℝ → ℝ) {s : ℝ} (i : 0 ≤ s) :
    0 < amount j f s :=
  add_pos_of_pos_of_nonneg one_pos
    (intervalIntegral.integral_nonneg_of_forall i (fun _ => mul_nonneg pos.le (sq_nonneg _)))

end Mass
end
end Radar.Optics
