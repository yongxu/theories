import TurnCost

/-! Local inequalities valid throughout the history up to
a short deadline. A return exactly on the deadline counts. -/
namespace Radar.Radiation.Signal.Counting
noncomputable section
open Filter Topology Set Menu

variable {s M t u v a b ε : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

def error : ℝ := 1/20

def Fine (F : ℝ → ℝ) (s y : ℝ) := y ≤ 1/4 ∧
  ∀ x ∈ Ioc 0 y, x < F x ∧ F x < 2*x ∧
    level (s+error) x - level (s+error) (F x) < 1 ∧
    1 < level (s-error) x - level (s-error) (F x)

def Stops (F : ℝ → ℝ) : ℝ → ℝ → ℕ → Prop
  | t, y, 0 => 0 < t ∧ t ≤ y ∧ y < F t
  | t, y, n+1 => 0 < t ∧ t ≤ y ∧ Stops F (F t) y n

theorem Stops.start (b : Stops F t v n) : t ∈ Ioc 0 v := by
  cases n <;> exact ⟨b.1,b.2.1⟩

theorem Stops.only (b : Stops F t v n) (c : Stops F t v j) : n = j := by
  induction n generalizing t j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact False.elim (b.2.2.not_ge c.2.2.start.2)
  | succ n ih =>
    cases j with
    | zero => exact False.elim (c.2.2.not_ge b.2.2.start.2)
    | succ j => exact congrArg Nat.succ (ih b.2.2 c.2.2)

theorem fine (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s))) :
    ∀ᶠ y in 𝓝[>] 0, Fine F s y := by
  have k := (gain h (s+error)).eventually (gt_mem_nhds
    (show s-(s+error) < 0 by unfold error;linarith))
  have l := (gain h (s-error)).eventually (lt_mem_nhds
    (show 0 < s-(s-error) by unfold error;linarith))
  obtain ⟨r,i,v⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((grows_fast h).and (k.and l))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (show (0:ℝ) < 1/4 by norm_num) i)] with y u
  rcases lt_min_iff.mp u.2 with ⟨m,n⟩
  refine ⟨m.le,fun x j => ?_⟩
  obtain ⟨⟨p,q⟩,b,c⟩ := v (show x ∈ Ioo 0 r from ⟨j.1,j.2.trans_lt n⟩)
  rw [div_lt_iff₀ j.1,zero_mul,sub_neg] at b
  rw [lt_div_iff₀ j.1,zero_mul,sub_pos] at c
  exact ⟨p,q,b,c⟩

theorem level_down (i : 0 < u) (j : u ≤ v) (k : v ≤ 1/2) (z : b ≤ 2) :
    level b v ≤ level b u := by
  have l := i.trans_le j
  have m : Real.log v - Real.log u ≤ (v-u)/u := by
    rw [← Real.log_div l.ne' i.ne',sub_div,div_self i.ne']
    exact Real.log_le_sub_one_of_pos (div_pos l i)
  have a : 0 ≤ Real.log v - Real.log u := sub_nonneg.mpr (Real.log_le_log i j)
  have r : 2 ≤ v⁻¹ := (le_inv_comm₀ zero_lt_two l).mpr (by simpa only [one_div] using k)
  have w := (mul_le_mul_of_nonneg_right z a).trans
    ((mul_le_mul_of_nonneg_left m zero_le_two).trans
    (mul_le_mul_of_nonneg_right r (div_nonneg (sub_nonneg.mpr j) i.le)))
  rw [show v⁻¹*((v-u)/u) = u⁻¹-v⁻¹ by field_simp] at w
  unfold level
  linarith

theorem margins (d : s^2 = 1) : s-error ≤ 2 ∧ s+error ≤ 2 := by
  rcases sq_eq_one_iff.mp d with h|h <;> rw [h,error] <;> norm_num

end
end Radar.Radiation.Signal.Counting
