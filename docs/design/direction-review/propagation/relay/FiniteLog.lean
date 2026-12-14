import RoundTrip

/-! Finite travel logs alone cannot certify a positive asymptotic
lower bound within the class Travel. A local advance limit (Potential)
is extra information about the rules, not another observed duration. -/
namespace Relay.Travel
noncomputable section
open Filter Topology
variable {G : Type*} [AddCommGroup G] (D : Travel G)

def cap (B : ℕ) : Travel G where
  ticks x := min (D.ticks x) B
  idle := by simp [D.idle]
  join x y := by have h := D.join x y; omega

theorem cap_zero (B : ℕ) (x : G) : (D.cap B).rate x = 0 := by
  have h := (D.cap B).no_negative x
  refine le_antisymm ?_ h
  apply ge_of_tendsto (show Tendsto (fun n : ℕ => (B:ℝ) / n) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine ((D.cap B).no_larger x hn).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact Nat.cast_le.mpr (min_le_right _ _)

theorem finite_log (F : Finset G) :
    ∃ E : Travel G, (∀ x ∈ F, E.ticks x = D.ticks x) ∧
      (∀ x, E.rate x = 0) ∧ E.gauge.Reciprocal := by
  let B := F.sup D.ticks
  refine ⟨D.cap B,fun x h => min_eq_left (Finset.le_sup h),D.cap_zero B,?_⟩
  intro x y
  simp only [gauge,D.cap_zero]

theorem torsion {x : G} {n : ℕ} (p : 0 < n) (z : n • x = 0) : D.rate x = 0 := by
  have h := D.hom n x
  rw [z,idle_rate] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr p.ne')

end
end Relay.Travel
