import AlgebraicCancellation.ArithmeticCircuits
import QuantumOperatorLayer
import OperationalSpace.Models.QuantumL3
import QuantumMultiBody.OperationalBridge

/-! Collision-free transitions in the symmetric and alternating tensor subspaces. -/
namespace AlgebraicCancellation
open Matrix QuantumOperatorLayer QuantumMultiBody OperationalSpace.Models.QuantumL3
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

abbrev ModeWord (n m : ℕ) := Fin n → Fin m

noncomputable section
variable {n m : ℕ}

/-- A basis vector for each ordering of the occupied modes, with its character weight. -/
def orbitVector (S : Fin n ↪ Fin m) (w : Equiv.Perm (Fin n) → ℂ) (x : ModeWord n m) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), if S ∘ σ = x then w σ else 0

def orbitFactor (n : ℕ) : ℂ := ((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ)

def signedWeight (χ : Equiv.Perm (Fin n) →* ℤˣ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  orbitFactor n * ((χ σ : ℤ) : ℂ)

def bosonicState (S : Fin n ↪ Fin m) : ModeWord n m → ℂ :=
  orbitVector S (signedWeight 1)

def fermionicState (S : Fin n ↪ Fin m) : ModeWord n m → ℂ :=
  orbitVector S (signedWeight Equiv.Perm.sign)

def tensorPowerApply (U : Matrix (Fin m) (Fin m) ℂ) (v : ModeWord n m → ℂ)
    (y : ModeWord n m) : ℂ := ∑ x, (∏ i, U (y i) (x i)) * v x

theorem sum_orbitVector (S : Fin n ↪ Fin m) (w : Equiv.Perm (Fin n) → ℂ)
    (f : ModeWord n m → ℂ) : ∑ x, f x * orbitVector S w x = ∑ σ : Equiv.Perm (Fin n), f (S ∘ σ) * w σ := by
  simp only [orbitVector, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

theorem star_orbitVector (S : Fin n ↪ Fin m) (χ : Equiv.Perm (Fin n) →* ℤˣ)
    (y : ModeWord n m) : star (orbitVector S (signedWeight χ) y) = orbitVector S (signedWeight χ) y := by
  unfold orbitVector
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : S ∘ σ = y <;> simp [h, signedWeight, orbitFactor]

theorem orbitFactor_normalizes (n : ℕ) :
    (n.factorial : ℂ) * (orbitFactor n * orbitFactor n) = 1 := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have e : (n.factorial : ℝ) * ((Real.sqrt n.factorial)⁻¹ * (Real.sqrt n.factorial)⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), mul_inv_cancel₀ hn]
  simpa [orbitFactor] using congrArg Complex.ofReal e

/-- For each input ordering σ, write the output ordering as ρσ. Reindexing the tensor
factors by σ leaves a product indexed by ρ alone. The sum over σ supplies exactly the
factorial that cancels the two state normalizations. -/
theorem orbit_transition (χ : Equiv.Perm (Fin n) →* ℤˣ) (S T : Fin n ↪ Fin m)
    (U : Matrix (Fin m) (Fin m) ℂ) :
    inner ℂ (WithLp.toLp 2 (orbitVector T (signedWeight χ)))
      (WithLp.toLp 2 (tensorPowerApply U (orbitVector S (signedWeight χ)))) =
      ∑ ρ, ((χ ρ : ℤ) : ℂ) * ∏ i, U (T (ρ i)) (S i) := by
  let amp (ρ : Equiv.Perm (Fin n)) := ∏ i, U (T (ρ i)) (S i)
  have reindex (σ ρ : Equiv.Perm (Fin n)) :
      (∏ i, U (T ((ρ * σ) i)) (S (σ i))) = amp ρ :=
    Equiv.prod_comp σ (fun j => U (T (ρ j)) (S j))
  have weights (σ ρ : Equiv.Perm (Fin n)) :
      signedWeight χ σ * signedWeight χ (ρ * σ) =
        orbitFactor n * orbitFactor n * (χ ρ : ℤ) := by
    rcases Int.units_eq_one_or (χ σ) with h | h <;>
      simp [signedWeight, map_mul, h] <;> ring
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Pi.star_apply, star_orbitVector, sum_orbitVector]
  simp only [tensorPowerApply, sum_orbitVector, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _σ : Equiv.Perm (Fin n), (orbitFactor n * orbitFactor n) *
          ∑ ρ, ((χ ρ : ℤ) : ℂ) * amp ρ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Equiv.sum_comp (Equiv.mulRight σ), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ _
      change (∏ i, U (T ((ρ * σ) i)) (S (σ i))) * signedWeight χ σ *
        signedWeight χ (ρ * σ) = _
      rw [reindex, mul_assoc, weights]
      ring
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, orbitFactor_normalizes, one_mul]

theorem bosonic_transition_eq_permanent (S T : Fin n ↪ Fin m) (U : Matrix (Fin m) (Fin m) ℂ) :
    inner ℂ (WithLp.toLp 2 (bosonicState T)) (WithLp.toLp 2 (tensorPowerApply U (bosonicState S))) =
      (U.submatrix T S).permanent := by
  simpa [bosonicState, permanent] using orbit_transition 1 S T U

theorem fermionic_transition_eq_det (S T : Fin n ↪ Fin m) (U : Matrix (Fin m) (Fin m) ℂ) :
    inner ℂ (WithLp.toLp 2 (fermionicState T)) (WithLp.toLp 2 (tensorPowerApply U (fermionicState S))) =
      (U.submatrix T S).det := by
  simpa [fermionicState, det_apply, Units.smul_def, zsmul_eq_mul] using orbit_transition Equiv.Perm.sign S T U

theorem tensorPowerApply_one (v : ModeWord n m → ℂ) : tensorPowerApply 1 v = v := by
  classical
  funext y
  unfold tensorPowerApply
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (f := fun j => (1 : Matrix (Fin m) (Fin m) ℂ) (y j) (x j))
      (Finset.mem_univ i) (Matrix.one_apply_ne (Ne.symm hi)), zero_mul]
  · simp

theorem bosonicState_inner_self_eq_one (S : Fin n ↪ Fin m) :
    inner ℂ (WithLp.toLp 2 (bosonicState S)) (WithLp.toLp 2 (bosonicState S)) = 1 := by
  simpa only [tensorPowerApply_one, Matrix.submatrix_one_embedding, Matrix.permanent_one]
    using bosonic_transition_eq_permanent S S 1

theorem bosonicState_norm_one (S : Fin n ↪ Fin m) : ‖WithLp.toLp 2 (bosonicState S)‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), bosonicState_inner_self_eq_one]
  simp

theorem fermionicState_inner_self_eq_one (S : Fin n ↪ Fin m) :
    inner ℂ (WithLp.toLp 2 (fermionicState S)) (WithLp.toLp 2 (fermionicState S)) = 1 := by
  simpa only [tensorPowerApply_one, Matrix.submatrix_one_embedding, Matrix.det_one]
    using fermionic_transition_eq_det S S 1

theorem fermionicState_norm_one (S : Fin n ↪ Fin m) : ‖WithLp.toLp 2 (fermionicState S)‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), fermionicState_inner_self_eq_one]
  simp

/-- Right multiplication by the particle relabeling permutes the orbit summands. -/
theorem orbit_exchange (χ : Equiv.Perm (Fin n) →* ℤˣ) (S : Fin n ↪ Fin m)
    (τ : Equiv.Perm (Fin n)) (x : ModeWord n m) :
    orbitVector S (signedWeight χ) (x ∘ τ) =
      ((χ τ : ℤ) : ℂ) * orbitVector S (signedWeight χ) x := by
  unfold orbitVector
  rw [← Equiv.sum_comp (Equiv.mulRight τ), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have eqv : S ∘ (σ * τ : Equiv.Perm (Fin n)) = x ∘ τ ↔ S ∘ σ = x :=
    ⟨fun h => funext fun i => by simpa using congrFun h (τ.symm i),
     fun h => congrArg (fun f => f ∘ τ) h⟩
  change (if S ∘ (σ * τ : Equiv.Perm (Fin n)) = x ∘ τ then _ else _) = _
  by_cases h : S ∘ σ = x
  · rw [if_pos (eqv.mpr h), if_pos h]
    simp [signedWeight, mul_left_comm, mul_comm]
  · rw [if_neg (fun he => h (eqv.mp he)), if_neg h, mul_zero]

theorem bosonicState_exchange_symm (S : Fin n ↪ Fin m) (τ : Equiv.Perm (Fin n)) (x : ModeWord n m) :
    bosonicState S (x ∘ τ) = bosonicState S x := by
  simpa [bosonicState] using orbit_exchange 1 S τ x

theorem fermionicState_exchange_antisymm (S : Fin n ↪ Fin m) (τ : Equiv.Perm (Fin n)) (x : ModeWord n m) :
    fermionicState S (x ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * fermionicState S x :=
  orbit_exchange Equiv.Perm.sign S τ x

def hadamardBS : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; 1, -1]

theorem hadamardBS_isUnitary : IsUnitary hadamardBS := by
  have sq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [hadamardBS, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, sq]

theorem hong_ou_mandel_interference : hadamardBS.permanent = 0 ∧ hadamardBS.det = -1 ∧
    ‖hadamardBS.det‖ ^ 2 = 1 := by
  have sq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have d : hadamardBS.det = -1 := by
    rw [det_fin_two]
    norm_num [hadamardBS, sq]
  rw [d]
  simp [permanent_fin_two, hadamardBS]

/-- One interferometer acts isometrically on density states. Its collision-free
two-particle coincidence amplitudes distinguish the two exchange symmetries. -/
theorem linear_optical_unitary_dpi_join (ρ σ : DensityState (Fin 2)) :
    let channel := unitaryKrausChannel hadamardBS hadamardBS_isUnitary.1
    let ports := Function.Embedding.refl (Fin 2)
    traceDist (channel.applyDensity ρ) (channel.applyDensity σ) = traceDist ρ σ ∧
      inner ℂ (WithLp.toLp 2 (bosonicState ports))
        (WithLp.toLp 2 (tensorPowerApply hadamardBS (bosonicState ports))) = 0 ∧
      inner ℂ (WithLp.toLp 2 (fermionicState ports))
        (WithLp.toLp 2 (tensorPowerApply hadamardBS (fermionicState ports))) = -1 := by
  let ports := Function.Embedding.refl (Fin 2)
  exact ⟨le_antisymm (l3_kraus_traceDist_dpi_via_baseNorm _ ρ σ)
    (unitary_preserves_baseDist _ hadamardBS_isUnitary ρ σ).2.ge,
    (bosonic_transition_eq_permanent ports ports hadamardBS).trans hong_ou_mandel_interference.1,
    (fermionic_transition_eq_det ports ports hadamardBS).trans hong_ou_mandel_interference.2.1⟩

end
end AlgebraicCancellation
