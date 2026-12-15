import WordLimit

/-! Compare returns in order of the first coefficient
that differs. Only a tie at the first two orders can make the
sign of the scale gradient visible. -/
namespace Radar.Radiation.Signal.Menu
noncomputable section
open Filter Topology Set Polynomial

def sooner (M : ℝ) (w v : List Bool) :=
  depth w < depth v ∨ depth w = depth v ∧ weight M w < weight M v

variable {M s : ℝ} {F : ℝ → ℝ} {w v : List Bool}

theorem apart (k : off M w v) (z : w ≠ v) :
    sooner M w v ∨ sooner M v w := by
  rcases lt_trichotomy (depth w) (depth v) with h|h|h
  · exact .inl (.inl h)
  · rcases lt_or_gt_of_ne (mt (k h) z) with l|l
    · exact .inl (.inr ⟨h,l⟩)
    exact .inr (.inr ⟨h.symm,l⟩)
  exact .inr (.inl h)

theorem word_order (i : 1 < M) (k : depth w = depth v) (t : ℝ) :
    readWord F M w t < readWord F M v t ↔ arrivalOf F M w t < arrivalOf F M v t := by
  rw [readWord,readWord,k,div_lt_div_iff_of_pos_right (pow_pos (one_pos.trans i) (depth v))]

variable (i : 1 < M) (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s)))
include i h

theorem word_quadratic (w : List Bool) :
    Tendsto (fun t => (readWord F M w t-t)/t^2) (𝓝[>] 0) (𝓝 (weight M w)) := by
  have t : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have e := (t.mul (word_limit i h w)).const_add (weight M w)
  rw [zero_mul,add_zero] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with t j
  have o : 0 < t := j
  change weight M w + t * correctionAt (readWord F M w) (weight M w) t = _
  unfold correctionAt
  field_simp
  ring

theorem earlier (k : sooner M w v) :
    ∀ᶠ t in 𝓝[>] 0, arrivalOf F M w t < arrivalOf F M v t := by
  rcases k with l|⟨a,b⟩
  · have z := pow_lt_pow_right₀ i l
    filter_upwards [self_mem_nhdsWithin,
      (word_linear i h w).eventually_lt (word_linear i h v) z] with t j r
    exact (div_lt_div_iff_of_pos_right (show 0 < t from j)).mp r
  filter_upwards [self_mem_nhdsWithin,
    (word_quadratic i h w).eventually_lt (word_quadratic i h v) b] with t j r
  apply (word_order i a _).mp
  have m := (div_lt_div_iff_of_pos_right (pow_pos (show 0 < t from j) 2)).mp r
  exact (sub_lt_sub_iff_right _).mp m

theorem third_order (a : depth w = depth v) (k : weight M w = weight M v)
    (m : s*weight (M^2) w < s*weight (M^2) v) :
    ∀ᶠ t in 𝓝[>] 0, arrivalOf F M w t < arrivalOf F M v t := by
  have n : third s M w < third s M v := by
    rw [third,third,k]
    exact add_lt_add_right m _
  filter_upwards [self_mem_nhdsWithin,
    (word_limit i h w).eventually_lt (word_limit i h v) n] with t j r
  apply (word_order i a _).mp
  unfold correctionAt at r
  rw [k] at r
  have u := (div_lt_div_iff_of_pos_right (pow_pos (show 0 < t from j) 3)).mp r
  exact (sub_lt_sub_iff_right _).mp ((sub_lt_sub_iff_right _).mp u)

end
end Radar.Radiation.Signal.Menu
