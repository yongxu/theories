import DelayClock
import Trial
import Mathlib.Algebra.Order.Floor.Ring

/-! Integer rounding has no influence on the stable cost. Given any
normed additive realization we can build a port experiment that
reproduces it exactly in the limit. This is a class of controls. -/
namespace Relay.Travel
noncomputable section
open Filter Topology
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (a : G →+ V)

def roundUp : Travel G where
  ticks x := ⌈‖a x‖⌉₊
  idle := by simp
  join x y := by
    rw [Nat.ceil_le,map_add,Nat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add (Nat.le_ceil _) (Nat.le_ceil _))

omit [NormedSpace ℝ V] in
theorem inside {x : G} {n : ℕ} : (roundUp a).ticks x ≤ n ↔ ‖a x‖ ≤ n := Nat.ceil_le

omit [NormedSpace ℝ V] in
theorem distinct (h : Function.Injective a) : (roundUp a).Separated := by
  intro x k
  have d := (inside a).mp k.le
  rw [Nat.cast_zero] at d
  exact h ((norm_le_zero_iff.mp d).trans (map_zero a).symm)

theorem round_rate (x : G) : (roundUp a).rate x = ‖a x‖ := by
  have size (n : ℕ) (y : G) : ‖a (n • y)‖ = n * ‖a y‖ := by
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,norm_smul_of_nonneg (Nat.cast_nonneg _)]
  refine le_antisymm ?_ (((roundUp a).lower_iff (fun y => ‖a y‖) size).mpr
    (fun y => Nat.le_ceil _) x)
  by_contra! bad
  obtain ⟨n,d⟩ := exists_nat_gt (1 / ((roundUp a).rate x - ‖a x‖))
  have np := (div_pos one_pos (sub_pos.mpr bad)).trans d
  have small := (div_lt_iff₀ (sub_pos.mpr bad)).mp d
  have b := (le_div_iff₀ np).mp ((roundUp a).no_larger x (Nat.cast_pos.mp np))
  have m := Nat.ceil_lt_add_one (norm_nonneg (a (n • x)))
  rw [size] at m
  change _ ≤ (⌈‖a (n • x)‖⌉₊ : ℝ) at b
  rw [size] at b
  linarith

omit [NormedSpace ℝ V] in
theorem faithful (D : Travel G) (h : ∀ x, D.rate x = ‖a x‖) :
    D.gauge.Reciprocal ∧ (∀ x, ‖a x‖ = D.gauge.radar.time x) := by
  constructor
  · intro x y
    simp only [gauge,h,map_neg,norm_neg]
    ring
  · intro x
    simp only [Gauge.radar,gauge,h,map_neg,norm_neg]
    ring

end
end Relay.Travel
