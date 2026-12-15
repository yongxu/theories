import ExactTarget

/-! Unbounded costs per unit of radar distance are witnessed by
a family of points tending to the same macroscopic position.
Use the actual minimum travel time as the magnification. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
    (M : Medium L P) {a : G →+ V} {N : ℕ → ℕ} {X : ℕ → G} {v : V} {t : ℝ}

namespace Medium
variable {M} (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)

include size in
theorem Nearby.bound (h : M.Nearby a) : M.clock.Controlled a := by
  by_contra fail
  unfold Travel.Controlled at fail
  push Not at fail
  choose X w using fun n : ℕ => fail n (Nat.cast_nonneg n)
  let N := fun n => M.clock.ticks (X n)
  have big (n : ℕ) : (n:ℝ)*(1+‖a (X n)‖) < N n := w n
  have larger (n : ℕ) : n < N n := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    linarith only [big n,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg (a (X n)))]
  have grow : Tendsto N atTop atTop := tendsto_atTop_mono
    (fun n => (larger n).le) tendsto_id
  have position : Near a N X 0 := by
    intro ε e
    obtain ⟨k,u⟩ := exists_nat_gt (1/ε)
    filter_upwards [eventually_ge_atTop k] with n p
    rw [smul_zero,sub_zero]
    have above : 1 < (n:ℝ)*ε := (div_lt_iff₀ e).mp (u.trans_le (Nat.cast_le.mpr p))
    linarith only [mul_lt_mul_of_pos_right (big n) e,
      mul_le_mul_of_nonneg_right above.le (norm_nonneg (a (X n))),above]
  obtain ⟨n,r,m⟩ := ((position (1/4) (by norm_num)).and
    ((h N grow X position).pays (1/4) (by norm_num))).exists
  rw [smul_zero,sub_zero] at r
  have q := (abs_le.mp (M.clock.drift_size size (X n))).2
  change (N n:ℝ)-_ ≤ _ at m
  linarith [Nat.cast_nonneg (α := ℝ) (N n)]

theorem AllTargets.nearby (h : M.AllTargets a) : M.Nearby a := by
  intro N grow X q
  exact (h N grow X 0 q 0).mpr (by simp)

end Medium
end
end Relay
