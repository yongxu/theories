import ExactLines

/-! These integer travel times have exactly the same stable
Euclidean cost and the same separation and local finiteness bounds. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts
variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup G]
  (f : V → Prop) (a : G →+ V)

variable {f} (r : Rule f)

def Rule.clock : Travel G where
  ticks x := charge f (a x)
  idle := Nat.eq_zero_of_le_zero ((charge_le _).mpr (by simp [r.zero]))
  join x y := by rw [map_add]; exact r.join _ _

theorem Rule.bounds (x : G) :
    ‖a x‖ ≤ ((r.clock a).ticks x:ℝ) ∧ ((r.clock a).ticks x:ℝ) ≤ ‖a x‖ + 1 :=
  window f _

theorem Rule.rate (x : G) : (r.clock a).rate x = ‖a x‖ := by
  have mult (n : ℕ) (y : G) : ‖a (n • y)‖ = n * ‖a y‖ := by
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,norm_smul_of_nonneg (Nat.cast_nonneg _)]
  let D := r.clock a
  refine le_antisymm ?_ (((D.lower_iff (fun y => ‖a y‖) mult).mpr
    (fun y => (r.bounds a y).1)) x)
  by_contra! bad
  obtain ⟨n,d⟩ := exists_nat_gt (1 / (D.rate x - ‖a x‖))
  have np := (div_pos one_pos (sub_pos.mpr bad)).trans d
  have small := (div_lt_iff₀ (sub_pos.mpr bad)).mp d
  have b := (le_div_iff₀ np).mp (D.no_larger x (Nat.cast_pos.mp np))
  have m : (D.bill x n) ≤ ‖a (n • x)‖ + 1 := (r.bounds a _).2
  rw [mult] at m
  linarith

theorem Rule.separated (inj : Function.Injective a) : (r.clock a).Separated := by
  intro x e
  have h := (r.bounds a x).1
  rw [e,Nat.cast_zero] at h
  exact inj ((norm_le_zero_iff.mp h).trans (map_zero a).symm)

theorem Rule.finite (b : ∀ k : ℕ, {x | ‖a x‖ ≤ k}.Finite) :
    (r.clock a).LocallyFinite := by
  intro n
  exact (b n).subset (fun x h => (r.bounds a x).1.trans (Nat.cast_le.mpr h))

end
end Relay.Deadline
