import TwoEnds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A strict comparison principle. Hold both endpoint values
fixed and increase the coupling. Then the reciprocal ratio is
strictly larger at every interior time. -/
namespace Radar.Radiation
open Set Filter Topology

variable {T t c j d : ℝ} {f g u v : ℝ → ℝ}

theorem no_min {F D : ℝ → ℝ} {m : ℝ}
    (a : ∀ z ∈ Icc 0 T, HasDerivAt F (D z) z) (h : t ∈ Ioo 0 T)
    (b : HasDerivAt D m t) (neg : m < 0) (small : IsMinOn F (Icc 0 T) t) : False := by
  have e : IsLocalMin F t := small.isLocalMin (Icc_mem_nhds h.1 h.2)
  have z := e.hasDerivAt_eq_zero (a t (Ioo_subset_Icc_self h))
  have j := ((hasDerivAt_iff_tendsto_slope_left_right.mp b).2).eventually (gt_mem_nhds neg)
  obtain ⟨w,q,l⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp j
  let y := min T w
  have lt : t < y := lt_min h.2 q
  have incl : Icc t y ⊆ Icc 0 T := Icc_subset_Icc h.1.le (min_le_left _ _)
  obtain ⟨x,i,p⟩ := exists_hasDerivAt_eq_slope F D lt
    (fun u r => (a u (incl r)).continuousAt.continuousWithinAt)
    (fun u r => a u (incl (Ioo_subset_Icc_self r)))
  have m : slope D t x < 0 := l ⟨i.1,i.2.trans_le (min_le_right _ _)⟩
  rw [slope_def_field,z,sub_zero] at m
  have ge : 0 ≤ D x := by
    rw [p]
    exact div_nonneg (sub_nonneg.mpr (small (incl (right_mem_Icc.mpr lt.le))))
      (sub_nonneg.mpr lt.le)
  exact m.not_ge (div_nonneg ge (sub_pos.mpr i.1).le)

theorem three_times (h : t ∈ Ioo 0 T) (pos : 0 < c)
    (p : Sample T c j f u) (q : Sample T c d g v)
    (low : 0 ≤ j) (high : j < d) (first : f 0 = g 0) (last : f T = g T) :
    g t < f t := by
  let F (z : ℝ) := (g z)⁻¹ - (f z)⁻¹
  let D (z : ℝ) := c*(u z-v z)
  have a (z) (i : z ∈ Icc 0 T) : HasDerivAt F (D z) z := by
    convert (q.stretch z i).sub (p.stretch z i) using 1
    unfold D
    ring
  have bad (z) (r : z ∈ Ioo 0 T) (m : IsMinOn F (Icc 0 T) z) (l : F z ≤ 0) : False := by
    have i := Ioo_subset_Icc_self r
    have s := p.positive z i
    have w := q.positive z i
    have comp : f z ≤ g z := (inv_le_inv₀ w s).mp (sub_nonpos.mp l)
    have strict : j*c*f z^5 < d*c*g z^5 := by
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.le comp 5)
        (mul_nonneg low pos.le)) (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right high pos)
          (pow_pos w 5))
    exact no_min a r (((p.slope z i).sub (q.slope z i)).const_mul c)
      (mul_neg_of_pos_of_neg pos (sub_neg.mpr strict)) m
  by_contra! z
  have i := Ioo_subset_Icc_self h
  have b : F t ≤ 0 := sub_nonpos.mpr ((inv_le_inv₀ (q.positive t i)
    (p.positive t i)).mpr z)
  obtain ⟨x,m,r⟩ := isCompact_Icc.exists_isMinOn ⟨t,i⟩
    (show ContinuousOn F (Icc 0 T) from fun y j => (a y j).continuousAt.continuousWithinAt)
  have endRule (e : F x = 0) : False :=
    bad t h (fun _ s => (b.trans e.ge).trans (r s)) b
  rcases m.1.eq_or_lt with y|y
  · exact endRule (by simp [F,← y,first])
  rcases m.2.eq_or_lt with w|w
  · exact endRule (by simp [F,w,last])
  exact bad x ⟨y,w⟩ r ((r i).trans b)

end Radar.Radiation
