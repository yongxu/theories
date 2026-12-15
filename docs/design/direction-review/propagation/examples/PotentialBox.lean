import PotentialData
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Any continuous potential on r > 0 has a separable upper
bound. Take suprema on compact boxes in (phase, log radius).
No control of the behavior at either end is assumed. -/
namespace Radar.Optics.Potential
noncomputable section
open Set Real
variable (m : Potential)

abbrev UnitBox := Set.Icc (-1:ℝ) 1

def box : C(ℝ × (UnitBox × UnitBox), ℝ) where
  toFun z := m.value (z.2.1.val * z.1, exp (z.2.2.val * z.1))
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply ContinuousAt.comp (f := fun z : ℝ × (UnitBox × UnitBox) =>
      (z.2.1.val * z.1, exp (z.2.2.val * z.1)))
    · exact (m.smooth _ (exp_pos _)).continuousAt
    fun_prop

def cap (s : ℝ) := 1 + ‖m.box.curry s‖

theorem cap_continuous : Continuous m.cap :=
  continuous_const.add m.box.curry.continuous.norm

theorem below (s : ℝ) : 1 ≤ m.cap s :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem cap_pos (s : ℝ) : 0 < m.cap s := zero_lt_one.trans_le (m.below s)

private theorem portion {s t : ℝ} (h : |s| ≤ |t|) :
    ∃ a : UnitBox, a.val*t = s := by
  by_cases n : t = 0
  · rw [n,abs_zero,abs_nonpos_iff] at h
    exact ⟨⟨0,by norm_num⟩,by simp [h]⟩
  have b : |s/t| ≤ 1 := by
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr n)).mpr h
  exact ⟨⟨_,abs_le.mp b⟩,div_mul_cancel₀ _ n⟩

theorem controls {s t u : ℝ} (a : |s| ≤ |u|) (b : |t| ≤ |u|) :
    m.value (s,exp t) < m.cap u := by
  obtain ⟨v,rfl⟩ := portion a
  obtain ⟨w,rfl⟩ := portion b
  have e := (m.box.curry u).norm_coe_le_norm (v,w)
  exact ((Real.le_norm_self _).trans e).trans_lt (lt_one_add _)

theorem margin (s : ℝ) {r : ℝ} (h : 0 < r) :
    0 < m.cap s - (m.cap (log r))⁻¹ * m.value (s,r) := by
  rw [sub_pos,inv_mul_lt_iff₀ (m.cap_pos _)]
  have e : m.value (s,r) < m.cap (log r) ∨ m.value (s,r) < m.cap s := by
    rcases le_total |s| |log r| with a|a
    · left
      simpa only [exp_log h] using m.controls a le_rfl
    right
    simpa only [exp_log h] using m.controls le_rfl a
  rcases e with e|e
  · exact e.trans_le (le_mul_of_one_le_right (m.cap_pos _).le (m.below _))
  exact e.trans_le (le_mul_of_one_le_left (m.cap_pos _).le (m.below _))

end
end Radar.Optics.Potential
