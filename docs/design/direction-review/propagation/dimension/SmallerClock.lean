import SharpSplit

/-! A fixed choice of the slower medium should work for every
finite observation horizon. Normalize the shorter stable clock once. -/
namespace Relay.TrackPlan
noncomputable section
open Filter Lattice Set Radar

def halves : Sites →+ E 3 := (2:ℝ)⁻¹ • three

theorem halves_injective : Function.Injective halves := by
  intro x y e
  exact distinct_three ((smul_right_injective _ (by norm_num : (2:ℝ)⁻¹ ≠ 0)) e)

theorem halves_full : Submodule.span ℝ (range halves) = ⊤ := by
  apply Lattice.generate
  intro i
  refine ⟨Pi.single i.castSucc 2,?_⟩
  ext j
  have n : (3:Fin 4) ≠ i.castSucc := by fin_cases i <;> decide
  by_cases d : j = i <;> simp [halves,three,Pi.single_apply,n,d]

theorem halves_le (x : Sites) : ‖halves x‖ ≤ ‖four x‖ := by
  have aux (a b c t : ℝ) :
      (a + Real.sqrt 2*t)^2 + b^2 + c^2 ≤ 4*(a^2 + b^2 + c^2 + t^2) := by
    have s := sq_nonneg (a - Real.sqrt 2*t)
    have u : (Real.sqrt 2)^2 * t^2 = 2*t^2 := by rw [Real.sq_sqrt (by norm_num)]
    linarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
  change ‖(2:ℝ)⁻¹ • three x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),inv_mul_le_iff₀
    (by norm_num : (0:ℝ) < 2)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three,Fin.sum_univ_four]
  simpa [three,four,grid,show (2:ℝ)^2 = 4 by norm_num] using
    (aux (x 0) (x 1) (x 2) (x 3))

end
end Relay.TrackPlan
