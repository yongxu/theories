import SmoothFlashes
import RadialAmplitude

/-! A source that turns on after phase zero. On the opposite
half line take two primitives of its reflected profile. Every jet
at the join matches, without analyticity. -/
namespace Radar.Optics.Dark
noncomputable section
open Filter Topology Set Maxwell.Cone
open scoped ContDiff

variable {s : ℝ} {f : ℝ → ℝ}

theorem primitive (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (totalTo f) := by
  have u := total_deriv h.continuous
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (u t).differentiableAt,?_⟩
  rw [show deriv (totalTo f) = f from funext fun t => (u t).deriv]
  exact h

theorem before (h : Continuous f) (z : ∀ t ≤ (0:ℝ), f t = 0)
    (i : s ≤ 0) : totalTo f s = 0 := by
  have u : totalTo f 0 = totalTo f s := by
    apply flat_on i
    intro x k
    simpa [z x k.2] using total_deriv h x
  rw [← u]
  simp [totalTo]

def glow := expNegInvGlue
def mass : Mass where
  value := totalTo (fun t => glow t^2)
  smooth := primitive (expNegInvGlue.contDiff.pow 2)

theorem smooth : ContDiff ℝ ∞ glow := expNegInvGlue.contDiff

theorem rate (s : ℝ) : HasDerivAt mass.value (1 * glow s^2) s := by
  rw [one_mul]
  exact total_deriv (smooth.continuous.pow 2) _

theorem zero_mass (i : s ≤ 0) : mass.value s = 0 :=
  before (smooth.continuous.pow 2) (by intro t u; simp [glow,u]) i

def first := totalTo glow
def second := totalTo first
def offset (s : ℝ) := second (-s)
def slope (s : ℝ) := -first (-s)
def change (s : ℝ) := glow (-s)

theorem first_smooth : ContDiff ℝ ∞ first := primitive smooth
theorem second_smooth : ContDiff ℝ ∞ second := primitive first_smooth
theorem offset_smooth : ContDiff ℝ ∞ offset := second_smooth.comp contDiff_neg
theorem slope_smooth : ContDiff ℝ ∞ slope := (first_smooth.comp contDiff_neg).neg
theorem change_smooth : ContDiff ℝ ∞ change := smooth.comp contDiff_neg

theorem first_zero (i : s ≤ 0) : first s = 0 :=
  before smooth.continuous (fun _ => expNegInvGlue.zero_of_nonpos) i

theorem second_zero (i : s ≤ 0) : second s = 0 :=
  before first_smooth.continuous (fun _ => first_zero) i

theorem first_pos (i : 0 < s) : 0 < first s := by
  have u := increases smooth.continuous i (fun _ t => expNegInvGlue.pos_of_pos t.1)
  change 0 < first s - first 0 at u
  rwa [first_zero le_rfl,sub_zero] at u

theorem second_pos (i : 0 < s) : 0 < second s := by
  have u := increases first_smooth.continuous i (fun _ t => first_pos t.1)
  change 0 < second s - second 0 at u
  rwa [second_zero le_rfl,sub_zero] at u

theorem offset_nonneg (s : ℝ) : 0 ≤ offset s := by
  rcases le_or_gt (-s) 0 with a|a
  · exact (second_zero a).ge
  exact (second_pos a).le

theorem d_offset (s : ℝ) : HasDerivAt offset (slope s) s := by
  simpa only [slope,mul_neg_one] using
    ((total_deriv first_smooth.continuous (-s)).comp s (hasDerivAt_id' s).neg)

theorem d_slope (s : ℝ) : HasDerivAt slope (change s) s := by
  simpa only [change,mul_neg_one,neg_neg] using
    ((total_deriv smooth.continuous (-s)).comp s (hasDerivAt_id' s).neg).neg

end
end Radar.Optics.Dark
