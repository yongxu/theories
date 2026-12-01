import OperationalSpace.Models.QuantumL3

/-!
# The classical model is exactly the diagonal states (`LayerJoins.DiagonalImage`)

Row LJ, lane D, 30 November 2026. `QuantumOperatorLayer.diagState` sends a finite distribution
`p : ObservationalFidelity.FinDist U` to the density state with matrix `diagonal (p.w ·)`;
`l3_commutative_recovers_l2` shows this embedding keeps the base norm and the distances. This file
proves what its image is: exactly the density states with zero off-diagonal entries, equivalently
those whose matrix commutes with every diagonal 0/1 projector; and the embedding is injective.
-/

namespace LayerJoins

open QuantumOperatorLayer

/-- The diagonal of a density state, read as a finite distribution: weight `(ρ.mat u u).re`.
Nonnegative by `IsPosSemidef.diag_nonneg`; sums to `1` by `DensityState.trace_re`. -/
noncomputable def diagDist {U : Type*} [Fintype U] [DecidableEq U] (ρ : DensityState U) :
    ObservationalFidelity.FinDist U where
  w u := (ρ.mat u u).re
  nonneg u := ρ.psd.diag_nonneg u
  sum_eq_one := by
    have h := ρ.trace_re
    rw [Matrix.trace, Complex.re_sum] at h
    simpa [Matrix.diag] using h

/-- **`diagonal_iff_classical`.** For a density state `ρ` on a finite type `U` with decidable
equality: all off-diagonal entries of `ρ.mat` vanish iff `ρ = diagState p` for some finite
distribution `p`. No further premise. -/
theorem diagonal_iff_classical {U : Type*} [Fintype U] [DecidableEq U] (ρ : DensityState U) :
    (∀ i j, i ≠ j → ρ.mat i j = 0) ↔ ∃ p : ObservationalFidelity.FinDist U, ρ = diagState p := by
  constructor
  · intro hoff
    refine ⟨diagDist ρ, DensityState.ext ?_⟩
    rw [diagState_mat]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      apply Complex.ext
      · simp [diagDist]
      · simp [diagDist, ρ.isHermitian.diag_im_zero i]
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact hoff i j hij
  · rintro ⟨p, rfl⟩ i j hij
    rw [diagState_mat, Matrix.diagonal_apply_ne _ hij]

/-- The diagonal 0/1 projector onto the basis vector `i`. -/
noncomputable def basisProj {U : Type*} [DecidableEq U] (i : U) : Matrix U U ℂ :=
  Matrix.diagonal (fun k => if k = i then 1 else 0)

/-- **`commute_basisProj_iff_offDiag_zero`.** For any square matrix `M` over `ℂ` indexed by a
finite type `U` with decidable equality: `M` commutes with every diagonal 0/1 projector
`basisProj i` iff all off-diagonal entries of `M` vanish. No further premise. -/
theorem commute_basisProj_iff_offDiag_zero {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matrix U U ℂ) :
    (∀ i, M * basisProj i = basisProj i * M) ↔ ∀ i j, i ≠ j → M i j = 0 := by
  constructor
  · intro hc j k hjk
    have h := congrFun (congrFun (hc k) j) k
    simpa [basisProj, Matrix.mul_diagonal, Matrix.diagonal_mul, hjk] using h
  · intro hoff i
    ext j k
    simp only [basisProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hjk : j = k
    · subst hjk; rw [mul_comm]
    · rw [hoff j k hjk]; simp

/-- **`commutes_with_diagonals_iff_classical`.** For a density state `ρ` on a finite type `U` with
decidable equality: `ρ.mat` commutes with every diagonal 0/1 projector `basisProj i` iff
`ρ = diagState p` for some finite distribution `p`. Its proof calls
`commute_basisProj_iff_offDiag_zero` and `diagonal_iff_classical`. -/
theorem commutes_with_diagonals_iff_classical {U : Type*} [Fintype U] [DecidableEq U]
    (ρ : DensityState U) :
    (∀ i, ρ.mat * basisProj i = basisProj i * ρ.mat) ↔
      ∃ p : ObservationalFidelity.FinDist U, ρ = diagState p :=
  (commute_basisProj_iff_offDiag_zero ρ.mat).trans (diagonal_iff_classical ρ)

/-- **`diagState_injective`.** Distinct finite distributions give distinct density states. -/
theorem diagState_injective {U : Type*} [Fintype U] [DecidableEq U] :
    Function.Injective (diagState (U := U)) := by
  intro p q h
  refine ObservationalFidelity.FinDist.ext fun u => ?_
  have h' := congrFun (congrFun (congrArg DensityState.mat h) u) u
  rw [diagState_mat, diagState_mat, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h'
  exact_mod_cast h'

end LayerJoins

#print axioms LayerJoins.diagonal_iff_classical
#print axioms LayerJoins.commute_basisProj_iff_offDiag_zero
#print axioms LayerJoins.commutes_with_diagonals_iff_classical
#print axioms LayerJoins.diagState_injective
