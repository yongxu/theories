import FlatClock

/-! A unit clock bounds the pairing of two null vectors by twice
the product of their clock readings. No angular alignment assumed. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {u z w : ℝ × V}

theorem causal_product (hu : Future u) (hz : Future z) (g : Metric V) :
    0 ≤ g.tensor u z := by
  rw [Metric.tensor_apply,sub_nonneg]
  exact (bound g u.2 z.2).trans
    (mul_le_mul hu hz (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem null_upper (hu : Future u) (unit : g.tensor u u = 1)
    (a : Future z) (b : Future w) (n : g.tensor z z = 0) (m : g.tensor w w = 0) :
    g.tensor z w ≤ 2 * g.tensor u z * g.tensor u w := by
  have ok {v : W} (h : g.tensor u v = 0) (d : v ≠ 0) : g.tensor v v < 0 :=
    g.oriented.index_one hu (show 0 < g.tensor u u by rw [unit]; exact one_pos) h d
  have i : 0 ≤ g.tensor u z := causal_product hu a g
  have j : 0 ≤ g.tensor u w := causal_product hu b g
  rcases i.eq_or_lt with k|k
  · have t : z = 0 := by
      by_contra z'
      exact (ok k.symm z').ne n
    simp [t]
  rcases j.eq_or_lt with l|l
  · have t : w = 0 := by
      by_contra w'
      exact (ok l.symm w').ne m
    simp [t]
  let v := g.tensor u w • z + g.tensor u z • w - (2*g.tensor u z*g.tensor u w) • u
  have h : g.tensor u v = 0 := by
    simp only [v,map_sub,map_add,map_smul,smul_eq_mul,unit]
    ring
  have r : g.tensor v v ≤ 0 := by
    by_cases zero : v = 0
    · simp [zero]
    · exact (ok h zero).le
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos zero_lt_two k) l)
  simp only [v,map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,unit,n,m,g.tensor_symm z u,g.tensor_symm w u,
    g.tensor_symm w z] at r
  linarith only [r]

end
end Radar.Gradiometer
