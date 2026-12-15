import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.LinearCombination

/-! Two endpoint values fix the missing slope. Multiply the
difference of reciprocal rates by the opposite difference of
slopes. This product is nondecreasing, and vanishes at both
ends when the two final readings agree. No value in between is used as an observation. -/
namespace Radar.Radiation
open Set

structure Sample (T c j : ℝ) (f u : ℝ → ℝ) : Prop where
  positive : ∀ t ∈ Icc 0 T, 0 < f t
  stretch : ∀ t ∈ Icc 0 T, HasDerivAt (fun z => (f z)⁻¹) (-c * u t) t
  slope : ∀ t ∈ Icc 0 T, HasDerivAt u (j*c*(f t)^5) t

variable {T c j : ℝ} {f g u v : ℝ → ℝ}

theorem slope_error (time : 0 < T) (light : 0 < c) (gravity : 0 ≤ j)
    (p : Sample T c j f u) (q : Sample T c j g v)
    (start : f 0 = g 0) :
    T * c * |v 0-u 0| ≤ |(f T)⁻¹-(g T)⁻¹| := by
  let w (t : ℝ) := ((f t)⁻¹ - (g t)⁻¹)*(v t-u t)
  let d (t : ℝ) := c*(v t-u t)^2 + j*c*((f t)⁻¹-(g t)⁻¹)*(g t^5-f t^5)
  have rate (t) (h : t ∈ Icc 0 T) : HasDerivAt w (d t) t := by
    convert ((p.stretch t h).sub (q.stretch t h)).mul ((q.slope t h).sub
      (p.slope t h)) using 1
    simp only [d,Pi.sub_apply]
    ring
  have pos (t) (h : t ∈ Icc 0 T) : 0 ≤ d t := by
    have a := p.positive t h
    have b := q.positive t h
    apply add_nonneg (mul_nonneg light.le (sq_nonneg _))
    rw [mul_assoc]
    apply mul_nonneg (mul_nonneg gravity light.le)
    rcases le_total (f t) (g t) with s|s
    · exact mul_nonneg (sub_nonneg.mpr ((inv_le_inv₀ b a).mpr s))
        (sub_nonneg.mpr (pow_le_pow_left₀ a.le s 5))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((inv_le_inv₀ a b).mpr s))
      (sub_nonpos.mpr (pow_le_pow_left₀ b.le s 5))
  have mono : MonotoneOn w (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun y h => (rate y h).continuousAt.continuousWithinAt)
    (fun y h => (rate y (interior_subset h)).differentiableAt.differentiableWithinAt)
    (fun y h => (rate y (interior_subset h)).deriv.symm ▸ pos y (interior_subset h))
  have i := left_mem_Icc.mpr time.le
  have inc (t : ℝ) (h : t ∈ Icc 0 T) : 0 ≤ w t := by
    rw [show (0 : ℝ) = w 0 by simp [w,start]]
    exact mono i h h.1
  have sign (t : ℝ) (h : t ∈ Icc 0 T) : 0 ≤ (v t-u t)*(g t^5-f t^5) := by
    have a := p.positive t h
    have b := q.positive t h
    have z := inc t h
    unfold w at z
    rcases lt_trichotomy (f t) (g t) with h'|h'|h'
    · have s := sub_pos.mpr ((inv_lt_inv₀ b a).mpr h')
      exact mul_nonneg (nonneg_of_mul_nonneg_right z s)
        (sub_nonneg.mpr (pow_le_pow_left₀ a.le h'.le 5))
    · simp [h']
    · have s := sub_neg.mpr ((inv_lt_inv₀ a b).mpr h')
      have l : v t-u t ≤ 0 := le_of_not_gt fun k' =>
        z.not_gt (mul_neg_of_neg_of_pos s k')
      exact mul_nonneg_of_nonpos_of_nonpos l (sub_nonpos.mpr (pow_le_pow_left₀ b.le h'.le 5))
  let F (t : ℝ) := (v t-u t)^2
  have dF (t) (h : t ∈ Icc 0 T) :
      HasDerivAt F (2*j*c*((v t-u t)*(g t^5-f t^5))) t := by
    convert ((q.slope t h).sub (p.slope t h)).pow 2 using 1
    simp only [Pi.sub_apply]
    norm_num
    ring
  have grows : MonotoneOn F (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun y h => (dF y h).continuousAt.continuousWithinAt)
    (fun y h => (dF y (interior_subset h)).differentiableAt.differentiableWithinAt)
    (fun y h => by
      rw [(dF y (interior_subset h)).deriv]
      exact mul_nonneg (by positivity) (sign _ (interior_subset h)))
  let Y (t : ℝ) := (f t)⁻¹ - (g t)⁻¹
  have dY (t) (h : t ∈ Icc 0 T) : HasDerivAt Y (c*(v t-u t)) t := by
    convert (p.stretch t h).sub (q.stretch t h) using 1
    ring
  obtain ⟨t,h,eq⟩ := exists_hasDerivAt_eq_slope Y (fun z => c*(v z-u z)) time
    (fun z h => (dY z h).continuousAt.continuousWithinAt)
    (fun z h => dY z (Ioo_subset_Icc_self h))
  simp only [Y,start,sub_self,sub_zero] at eq
  have m : |v 0-u 0| ≤ |v t-u t| := sq_le_sq.mp (grows i (Ioo_subset_Icc_self h) h.1.le)
  rw [← (eq_div_iff time.ne').mp eq,abs_mul,abs_mul,abs_of_pos time,abs_of_pos light]
  nlinarith [mul_le_mul_of_nonneg_left m (mul_pos time light).le]

theorem same_slope (time : 0 < T) (light : 0 < c) (gravity : 0 ≤ j)
    (p : Sample T c j f u) (q : Sample T c j g v)
    (start : f 0 = g 0) (finish : f T = g T) : u 0 = v 0 := by
  have h := slope_error time light gravity p q start
  rw [finish,sub_self,abs_zero] at h
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h
    (mul_pos time light)))).symm

end Radar.Radiation
