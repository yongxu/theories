import Location
import Catalog
import Mathlib.Algebra.Order.Floor.Ring

/-! The short common part may have arbitrary padding. Beyond it,
a branch uses just the rounded cost of its displacement plus one
step and the two access journeys. The latter vanish on long repeats. -/
namespace Relay.TrackPlan.Catalog
noncomputable section
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (C : Catalog G) (a : G →+ V) (q : ℕ → ℕ) (m : ℕ)

def sizes (k : ℕ) := ⌈‖a (C.toSite k)‖⌉₊

def layout := C.lay (shared (C.sizes a) q m)

omit [NormedSpace ℝ V] in
theorem fits : (C.layout a q m).Fits a := by
  intro k
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  change C.sizes a k ≤ shared (C.sizes a) q m k + 1
  unfold shared
  split <;> omega

def lab := (C.layout a q m).medium C.all

omit [NormedSpace ℝ V] in
theorem small_bill {k : ℕ} (far : m < k) :
    ((C.lab a q m).clock.ticks (C.toSite k) : ℝ) < ‖a (C.toSite k)‖ + 2*k + 3 := by
  apply (Nat.cast_le.mpr ((C.layout a q m).upper C.all k)).trans_lt
  simp only [length,layout,lay,shared,if_neg (not_le.mpr far),sizes,Nat.cast_add,Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (norm_nonneg (a (C.toSite k)))]

theorem rate (x : G) : (C.lab a q m).clock.rate x = ‖a x‖ := by
  let D := (C.lab a q m).clock
  refine le_antisymm ?_
    ((C.layout a q m).limit_lower a C.all (C.fits a q m) x)
  change D.rate x ≤ ‖a x‖
  by_contra! bad
  obtain ⟨N,b⟩ := exists_nat_gt (4/(D.rate x-‖a x‖))
  obtain ⟨k,le,eq⟩ := C.large x (max N (m+1))
  obtain ⟨nk,mk⟩ := max_le_iff.mp le
  have bill := C.small_bill a q m (k := k) mk
  rw [eq,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ _ (a x),norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)] at bill
  have pos := (div_lt_iff₀ (sub_pos.mpr bad)).mp (b.trans_le (Nat.cast_le.mpr nk))
  have bnd : D.rate (((k+1)^2:ℕ) • x) ≤ (D.ticks (((k+1)^2:ℕ) • x) : ℝ) := by
    simpa [Travel.bill] using D.no_larger (((k+1)^2:ℕ) • x) (n := 1) (by decide)
  rw [D.hom] at bnd
  have small := bnd.trans_lt bill
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one] at small
  have kp : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have r := mul_lt_mul_of_pos_left pos (show (0:ℝ) < k+1 by linarith)
  have t := mul_nonneg kp (sub_pos.mpr bad).le
  linarith

end
end Relay.TrackPlan.Catalog
