import SheetPause

/-! The protocol reads a recurrent intermediate value, looks
back to half that increase, and waits until the increase is 3/2
of that value. It does not use the final count or time. -/
namespace Radar.Optics.Sheet
noncomputable section
open Maxwell.Cone Set

variable {s u w t a c : ℝ} {C H : ℝ → ℝ}

theorem pause_split (p : StrictMonoOn C (Icc 0 1)) (q : StrictMonoOn H (Icc 0 1))
    (i : 0 < a) (j : 0 < c) (b d : ℝ) :
    (localLog C (units a b nearCount)).pauses (1/2) ∧
    ¬ (localLog H (units c d farCount)).pauses (1/2) := by
  rw [trace_units p i,trace_units q j]
  exact ⟨near_pause,fun h => (far_pause h).false⟩

def Pick (C M : ℝ → ℝ) (s u w t : ℝ) :=
  C s < C u ∧ C u < C w ∧ C w < C t ∧ M 0 < M u ∧ M u = M w ∧
    2*(M s-M 0) = M u-M 0 ∧ 2*(M t-M 0) = 3*(M u-M 0)

def InRun (s u w t : ℝ) :=
  s ∈ Icc (0:ℝ) 1 ∧ u ∈ Icc (0:ℝ) 1 ∧ w ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1

theorem picked (p : StrictMonoOn C (Icc 0 1)) (i : 0 < a) (b : ℝ)
    (h : InRun s u w t) (k : Pick C (units a b nearCount) s u w t) :
    s = 1/6 ∧ t = 5/6 ∧ u ∈ Gap := by
  obtain ⟨_,z,r,_⟩ := h
  obtain ⟨_,l,_,m,e,f,g⟩ := k
  simp only [units,add_lt_add_iff_right,add_left_inj,mul_lt_mul_iff_right₀ i,
    mul_right_inj' i.ne'] at m e
  have j := near_halt z.1 ((p.lt_iff_lt z r).mp l) r.2 m e
  have q : 2*nearCount u = nearCount 1 := halt_level j
  have x : nearCount 0 = 0 := by simp [nearCount,totalTo]
  refine ⟨(marks i b s).1.mp ?_,(marks i b t).2.mp ?_,j⟩
  · unfold markAt units
    unfold units at f
    linear_combination 2*f + a*q - a*x
  unfold markAt units
  unfold units at g
  linear_combination 2*g + 3*a*q - 3*a*x

theorem available (p : StrictMonoOn C (Icc 0 1)) (i : 0 < a) (b : ℝ) :
    InRun (1/6) (1/3) (2/3) (5/6) ∧
    Pick C (units a b nearCount) (1/6) (1/3) (2/3) (5/6) := by
  have j : 1/3 ∈ Gap := by norm_num [Gap]
  have r : 2/3 ∈ Gap := by norm_num [Gap]
  have eq : nearCount (1/3) = nearCount (2/3) :=
    holds (during smooth_flashes.continuous flashes_on).1 j r
  have l : nearCount 0 < nearCount (1/3) := sub_pos.mp
    (increases (smooth_rest smooth_flashes.continuous) (by norm_num)
      (fun x h => abs_pos.mpr ((flashes_on x).mpr (.inl h))))
  have q := halt_level j
  have z : nearCount 0 = 0 := by simp [nearCount,totalTo]
  have k := (marks zero_lt_one 0 (1/6)).1.mpr rfl
  have m := (marks zero_lt_one 0 (5/6)).2.mpr rfl
  simp only [markAt,units,one_mul,add_zero,z,sub_zero] at k m
  have h : InRun (1/6) (1/3) (2/3) (5/6) := by norm_num [InRun]
  refine ⟨h,p h.1 h.2.1 (by norm_num),p h.2.1 h.2.2.1 (by norm_num),
    p h.2.2.1 h.2.2.2 (by norm_num),add_lt_add_left (mul_lt_mul_of_pos_left l i) _,
    by simp only [units,eq],?_,?_⟩
  · unfold units
    linear_combination a/2*k - a/2*q - a*z
  unfold units
  linear_combination a/2*m - 3*a/2*q + a*z

end
end Radar.Optics.Sheet
