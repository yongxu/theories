import ExactTarget
import CommonWord

/-! The exact travel questions determine normalized minimum times
whenever every isolated demand is feasible at its cone boundary.
Here times are in the original reciprocal clocks. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : G →+ V}
    (h : Function.Surjective D.jump) {N : ℕ → ℕ} {X Y : ℕ → G} {v w : V}

theorem tick_limit (rate : ∀ x, (D.medium h).clock.rate x = ‖a x‖)
    (all : (D.medium h).AllTargets a) (large : Tendsto N atTop atTop)
    (p : Near a N X v) :
    Tendsto (fun i => ((D.medium h).clock.ticks (X i):ℝ) / N i) atTop (𝓝 ‖v‖) := by
  let M := D.medium h
  have pay := ((all N large X v p _).mpr le_rfl).pays
  have clean (x : G) : M.clock.gauge.drift x = 0 := by
    change (M.clock.rate x - M.clock.rate (-x))/2 = 0
    simp [M,rate]
  have base (x : G) : ‖a x‖ ≤ (M.clock.ticks x:ℝ) := by
    rw [← rate]
    simpa [M,Travel.bill] using M.clock.no_larger x (n := 1) (by decide)
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [large.eventually (eventually_gt_atTop 0), p ε e,
    pay (ε/2) (half_pos e)] with i l k b
  rw [clean,sub_zero] at b
  have z : (0:ℝ) < N i := Nat.cast_pos.mpr l
  have lt := abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt k)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos z] at lt
  simp only [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ z,div_lt_iff₀ z]
  constructor
  · linarith only [lt.1,base (X i)]
  · linarith only [b,mul_pos z e]

def bothTime (D : TrackPlan G) (h : Function.Surjective D.jump) (x y : G) :=
  let M := D.medium h
  min (M.clock.ticks x) (M.clock.ticks y) + M.clock.ticks (x+y)

theorem opposite_iff (x y : G) (k : ℕ) :
    Together D.controls 0 x y 0 k ↔ D.bothTime h x y ≤ k := by
  rw [together_iff h,sub_zero,zero_sub,show -y-x = -(x+y) by abel,
    D.symmetric h,D.symmetric h]
  rfl

theorem both_limit (rate : ∀ x, (D.medium h).clock.rate x = ‖a x‖)
    (all : (D.medium h).AllTargets a) (large : Tendsto N atTop atTop)
    (p : Near a N X v) (q : Near a N Y w) :
    Tendsto (fun i => (D.bothTime h (X i) (Y i):ℝ) / N i) atTop
      (𝓝 (min ‖v‖ ‖w‖ + ‖v+w‖)) := by
  have r : Near a N (fun i => X i+Y i) (v+w) := by
    intro ε e
    filter_upwards [p (ε/2) (half_pos e),q (ε/2) (half_pos e)] with i j k
    have z := norm_add_le (a (X i) - (N i:ℝ) • v) (a (Y i) - (N i:ℝ) • w)
    rw [map_add,smul_add,add_sub_add_comm]
    linarith
  have u := ((tick_limit h rate all large p).min (tick_limit h rate all large q)).add
    (tick_limit h rate all large r)
  apply u.congr'
  filter_upwards with i
  simp only [bothTime,Nat.cast_add,Nat.cast_min,add_div,min_div_div_right (Nat.cast_nonneg _)]

end
end Relay.TrackPlan
