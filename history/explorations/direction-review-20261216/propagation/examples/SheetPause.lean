import SheetForecast
import LocalPause

/-! Detect the intermediate pause using only repeated readings
during a run. At the held station it is exactly the half mark. The
moving station has already counted more than half at its pause. -/
namespace Radar.Optics.Sheet
noncomputable section
open Maxwell.Cone Set

variable {s t u f : ℝ} {w : ℝ → ℝ}

theorem repeated_inside (a : Continuous w) (m : ∀ y, 0 ≤ w y)
    (p : ∀ y, LitTime y → 0 < w y) (h : 0 ≤ s) (l : s < t) (k : t ≤ 1)
    (z : totalTo w 0 < totalTo w s) (e : totalTo w s = totalTo w t) : s ∈ Gap := by
  have d : ¬ LitTime s := fun i => e.not_lt (grows a m l (left_mem_Icc.mpr l.le) (p s i))
  have x : 0 < s := h.lt_of_ne (fun q => z.ne (congrArg _ q))
  exact ⟨not_lt.mp (fun b => d (.inl ⟨x,b⟩)),not_lt.mp (fun b => d (.inr ⟨b,l.trans_le k⟩))⟩

theorem near_halt (h : 0 ≤ s) (l : s < t) (k : t ≤ 1)
    (z : nearCount 0 < nearCount s) (e : nearCount s = nearCount t) : s ∈ Gap :=
  repeated_inside (smooth_rest smooth_flashes.continuous) (fun _ => abs_nonneg _)
    (fun y i => abs_pos.mpr ((flashes_on y).mpr i)) h l k z e

theorem halt_level (p : s ∈ Gap) : 2 * nearCount s = nearCount 1 := by
  have d := (during smooth_flashes.continuous flashes_on).1
  change 2*totalTo (atRest flashes) s = _
  rw [holds d p (by norm_num [Gap] : (1/2:ℝ) ∈ Gap)]
  exact (quarters (f := fun r => |r|) abs_neg smooth_flashes.continuous.abs abs_zero).2.2

theorem near_pause : repeated nearCount (1/2) := by
  have a : 1/3 ∈ Gap := by norm_num [Gap]
  have b : 2/3 ∈ Gap := by norm_num [Gap]
  have z : nearCount 0 = 0 := by simp [nearCount,totalTo]
  have t : 0 < nearCount (1/3) := by
    rw [← z]
    exact sub_pos.mp
      (increases (smooth_rest smooth_flashes.continuous) (by norm_num : (0:ℝ) < 1/3)
      fun x i => abs_pos.mpr ((flashes_on x).mpr (.inl i)))
  have e : nearCount (1/3) = nearCount (2/3) :=
    holds (during smooth_flashes.continuous flashes_on).1 a b
  refine ⟨_,Ioo_subset_Icc_self (gap_inside a),_,Ioo_subset_Icc_self (gap_inside b),
    by norm_num,?_,?_,?_,?_⟩ <;> unfold Early <;> linarith only [z,t,e,halt_level a]

theorem far_pause (p : repeated farCount f) : 1/2 < f := by
  obtain ⟨s,i,t,h,l,k,r,z,u⟩ := p
  have a (y : ℝ) : 0 < 2+max y 0 := add_pos_of_pos_of_nonneg zero_lt_two (le_max_right _ _)
  have y := repeated_inside (smooth_aboard smooth_flashes.continuous)
    (fun y => div_nonneg (abs_nonneg _) (a y).le)
    (fun y w => div_pos (abs_pos.mpr ((flashes_on y).mpr w)) (a y))
    i.1 l h.2 (sub_pos.mp k) (sub_left_inj.mp u.symm)
  have n := contrast_during_pause y y 0 0 zero_lt_one zero_lt_one
  have o : nearCount 0 = 0 := by simp [nearCount,totalTo]
  have c : 0 < nearCount s := by
    have v : 0 < Early nearCount (1/3) := increases (smooth_rest smooth_flashes.continuous)
      (by norm_num) (fun x j => abs_pos.mpr ((flashes_on x).mpr (.inl j)))
    unfold Early at v
    linarith only [v,o,halt_level y,halt_level (by norm_num [Gap] : (1/3:ℝ) ∈ Gap)]
  have w : nearCount 1-nearCount s = nearCount s := by linarith [halt_level y]
  simp only [readGap,units,Early,Late,one_mul,add_zero,o,w,sub_zero] at n
  have g : farCount 1-farCount s < farCount s-farCount 0 := by
    apply (mul_lt_mul_iff_right₀ c).mp
    linarith only [n]
  apply (mul_lt_mul_iff_left₀ (k.trans r)).mp
  unfold Early at z ⊢
  linarith only [g,z]

end
end Radar.Optics.Sheet
