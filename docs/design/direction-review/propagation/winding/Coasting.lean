import MovingDevice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A symmetric acceleration of the central clock. The clock
coasts on [-d,d], then changes its null velocity quadratically.
No effect on the rate of a proper-time display is postulated. -/
namespace Radar.Gradiometer.Motion
noncomputable section
open Real Set Filter Topology
open Cylinder
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}

variable (d c : ℝ)

def power (s : ℝ) := 1+c*(max (s-d) 0)^2

def speed (s : ℝ) := power d c s / power d c (-s)

def advance (s : ℝ) := ∫ u in (0:ℝ)..s, speed d c u

variable {d c} (hd : 0 < d) (hc : 0 < c)

include hc in
theorem power_pos (d s : ℝ) : 0 < power d c s := by unfold power; positivity

include hc in
theorem regular (d : ℝ) : Continuous (speed d c) := by
  unfold speed
  have h : Continuous (power d c) := by unfold power; fun_prop
  exact h.div (h.comp continuous_neg) (fun x => (power_pos hc d _).ne')

def burn (d : ℝ) (hc : 0 < c) : Change where
  read := advance d c
  speed := speed d c
  zero := by simp [advance]
  rate s := intervalIntegral.integral_hasDerivAt_right ((regular hc d).intervalIntegrable 0 s)
    ((regular hc d).stronglyMeasurableAtFilter _ _) (regular hc d).continuousAt
  pos s := div_pos (power_pos hc d s) (power_pos hc d (-s))
  unit s := by
    rw [speed,speed,neg_neg]
    exact div_mul_div_cancel₀ (power_pos hc d (-s)).ne' |>.trans (div_self (power_pos hc d s).ne')

include hd hc

theorem coast : (burn d hc).read d = d := by
  have j (s) (h : s ∈ uIcc (0:ℝ) d) : HasDerivAt id (speed d c s) s := by
    rw [uIcc_of_le hd.le] at h
    rw [speed,power,power,max_eq_right (sub_nonpos.mpr h.2),
      max_eq_right (by linarith [h.1])]
    simpa using hasDerivAt_id s
  simpa [burn,advance] using intervalIntegral.integral_eq_sub_of_hasDerivAt j
    ((regular hc d).intervalIntegrable _ _)

theorem moving {T : ℝ} (l : d < T) : (burn d hc).read T = T+c*(T-d)^3/3 := by
  have j (s) (h : s ∈ uIcc d T) :
      HasDerivAt (fun x => x+c*(x-d)^3/3) (speed d c s) s := by
    rw [uIcc_of_le l.le] at h
    rw [speed,power,power,max_eq_left (sub_nonneg.mpr h.1),
      max_eq_right (by linarith [h.1])]
    convert (hasDerivAt_id' s).add
      (((((hasDerivAt_id' s).sub_const d).pow 3).const_mul c).div_const 3) using 1
    norm_num
    ring
  have m := intervalIntegral.integral_eq_sub_of_hasDerivAt j
    ((regular hc d).intervalIntegrable _ _)
  have i := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((regular hc d).intervalIntegrable 0 d) ((regular hc d).intervalIntegrable d T)
  have k : advance d c d = d := coast hd hc
  change advance d c T = _
  unfold advance at k ⊢
  linarith only [k,m,i]

end
end Radar.Gradiometer.Motion
