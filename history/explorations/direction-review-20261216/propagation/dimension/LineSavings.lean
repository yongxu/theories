import InfiniteTies
import DoubleBound
import GuardClocks

/-! Honoring the same set of lines after dilation saves at most
one tick on doubling, even for the system that encodes all subsets. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts
variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup G]
  (f : V → Prop) (a : G →+ V)

variable {f} (r : Rule f)
include r

theorem Rule.half (v : V) (k : ℕ) (h : charge f ((2:ℝ) • v) ≤ 2*k) :
    charge f v ≤ k := by
  rw [charge_le,Nat.cast_mul,Nat.cast_ofNat,norm_smul_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [charge_le]
  exact ⟨by linarith [h.1],fun e => (r.rescale v (by norm_num : (2:ℝ) ≠ 0)).mp
    (h.2 (by rw [e]))⟩

theorem Rule.saves : Guard.Savings (Guard.direct (r.clock a)) 1 := by
  intro x
  change 2 * (charge f (a x):ℝ) ≤ (charge f (a ((2:ℕ) • x)):ℝ) + 1
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_ofNat]
  have k : 2 * charge f (a x) ≤ charge f ((2:ℝ) • a x) + 1 := by
    by_contra! h
    have t := r.half (a x) (charge f (a x)-1) (by omega)
    omega
  exact_mod_cast k

omit r in
theorem saves : Guard.Savings (Guard.direct system.clock) 1 := by
  rw [system_clock]
  exact policy.saves (grid 3)

omit r in
theorem symmetric : Guard.round system.clock = Guard.direct system.clock := by
  rw [system_clock]
  funext x
  change ((charge honored (grid 3 x):ℝ) + charge honored (grid 3 (-x)))/2 = _
  rw [map_neg,policy.symmetric]
  change ((charge honored (grid 3 x):ℝ) + charge honored (grid 3 x))/2 =
    charge honored (grid 3 x)
  ring

end
end Relay.Deadline
