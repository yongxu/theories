import AlgebraicCancellation

/-! Standalone CB3 statement contracts. These types are inputs to verification.
Keep changes to them subject to separate review. -/
open AlgebraicCancellation Becoming Matrix
open QuantumOperatorLayer QuantumMultiBody
open scoped BigOperators Matrix

example : ∀ {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) {i j : ι}, i ≠ j → ∀ c : R, (M.updateRow j (M j + c • M i)).det = M.det :=
  @AlgebraicCancellation.det_row_add_invariant

example : ∀ {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) {i j : ι}, i ≠ j → M i = M j → M.det = 0 :=
  @AlgebraicCancellation.det_zero_of_two_rows_eq

example : ∀ {R : Type*} [CommSemiring R] (n : ℕ), (allOnes (R := R) n).permanent = n.factorial :=
  @AlgebraicCancellation.perm_allOnes_eq_factorial

example : ∀ n : ℕ, 0 < (allOnes (R := ℕ) n).permanent :=
  @AlgebraicCancellation.perm_allOnes_pos

example : ∀ {R : Type*} [CommRing R] (n : ℕ), 2 ≤ n → (allOnes (R := R) n).det = 0 :=
  @AlgebraicCancellation.det_allOnes_eq_zero

example : ∀ {R : Type*} [CommRing R] (n : ℕ) (hn : 2 ≤ n), (2 : R) ≠ 0 →
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    ∃ M : Matrix (Fin n) (Fin n) R, (M.updateRow b (M b + M a)).permanent ≠ M.permanent :=
  @AlgebraicCancellation.perm_not_row_add_invariant

example : ∀ {F C : Type} (D : DiscreteField F) (xs : List C) (p r : DiscreteField.Row C F)
    (s : F) (v : C → F), D.value xs p v = p.rhs →
    (D.value xs (D.comb r p s) v = (D.comb r p s).rhs ↔ D.value xs r v = r.rhs) :=
  @AlgebraicCancellation.field_elimination_row_cancellation_bridge

example : ∀ {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] [CharP R 2]
    (M : Matrix ι ι R), M.permanent = M.det :=
  @AlgebraicCancellation.permanent_eq_det_of_charTwo

example : ∀ {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R),
    det2_slp.eval (Function.uncurry X) = X.det :=
  @AlgebraicCancellation.det2_slp_eval

example : ∀ {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R),
    perm2_slp.eval (Function.uncurry X) = X.permanent :=
  @AlgebraicCancellation.perm2_slp_eval

example : ∀ {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R),
    det3_slp.eval (Function.uncurry X) = X.det :=
  @AlgebraicCancellation.det3_slp_eval

example : ∀ {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R),
    X.permanent = (hadamard !![1, -1; 1, 1] X).det :=
  @AlgebraicCancellation.polya_sign_flip_works_n2

example : ∀ {R : Type*} [CommRing R], (2 : R) ≠ 0 →
    ¬ ∃ S : Matrix (Fin 3) (Fin 3) R, ∀ X, X.permanent = (hadamard S X).det :=
  @AlgebraicCancellation.polya_impossibility_n3

example : ∀ {R : Type*} [CommRing R] {n : ℕ}, 3 ≤ n → (2 : R) ≠ 0 →
    ¬ ∃ S : Matrix (Fin n) (Fin n) R, ∀ X, X.permanent = (hadamard S X).det :=
  @AlgebraicCancellation.polya_impossibility_ge_three

example : ∀ {R : Type*} [CommRing R] [CharP R 2] {n : ℕ} (X : Matrix (Fin n) (Fin n) R),
    X.permanent = (hadamard (allOnes n) X).det :=
  @AlgebraicCancellation.polya_charTwo_escape

example : ∀ {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R),
    (grenetMatrix3 X).det = X.permanent :=
  @AlgebraicCancellation.grenet_det7_computes_perm3

example : ∀ {R : Type*} [CommRing R], IsAffineMatrixMap (grenetMatrix3 (R := R)) :=
  @AlgebraicCancellation.grenetMatrix3_isAffine

example : ∀ n : ℕ, (Matrix.of fun (i j : Fin n) => (MvPolynomial.X (i, j) : Poly n)).permanent = permPoly n :=
  @AlgebraicCancellation.permPoly_eq_matrix_permanent

example : ∀ {n : ℕ}, 3 ≤ n → ∀ {k : ℕ} (p : Program ℕ (Fin n × Fin n) k)
    (i : Fin k) (σ : Equiv.Perm (Fin n)) (d t : Exponent n), d ∈ (registers p i).support →
    Completes (registers p i) t → d+t = permMonomial σ → (2*n)/3 < monomialDegree d →
      ∃ j, FeedsProduct p j ∧ BalancedWitness (registers p j) σ :=
  @AlgebraicCancellation.balanced_register

example : ∀ {n : ℕ}, 3 ≤ n → ∀ C : MonotoneArithDAG n,
    C.evalWith MvPolynomial.C MvPolynomial.X = permPoly n →
    n.choose (n/3) ≤ C.size ∧ 2^(n/3) ≤ C.size :=
  @AlgebraicCancellation.jerrum_snir

example : ∀ {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n)
    (k : Fin (n+1)) {I J : Type*} (u : I → OrderedWord n) (v : J → OrderedWord n),
    hankel B.coeff k u v = Matrix.of (fun (i : I) (p : Fin (B.width k)) => B.forward (u i) k p) *
      Matrix.of (fun (p : Fin (B.width k)) (j : J) => B.backward (v j) k p) :=
  @AlgebraicCancellation.ncABP_hankel_factorizes

example : ∀ {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n) (k : Fin (n+1))
    {I J : Type*} [Fintype I] [Fintype J] (u : I → OrderedWord n) (v : J → OrderedWord n),
    (hankel B.coeff k u v).rank ≤ B.width k :=
  @AlgebraicCancellation.ncABP_hankel_rank_le_width

example : ∀ {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n) (k : Fin (n+1)),
    (wordHankel B.coeff k).rank ≤ B.width k :=
  @AlgebraicCancellation.full_word_hankel_rank_le_width

example : ∀ {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n), B.coeff = ncPerm n →
    ∀ k : Fin (n+1), n.choose k.val ≤ B.width k :=
  @AlgebraicCancellation.nisan_ncPerm_layer_width

example : ∀ {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n), B.coeff = ncDet n →
    ∀ k : Fin (n+1), n.choose k.val ≤ B.width k :=
  @AlgebraicCancellation.nisan_ncDet_layer_width

example : ∀ {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n), B.coeff = ncPerm n →
    2^n ≤ ∑ k, B.width k :=
  @AlgebraicCancellation.nisan_ncPerm_total_size

example : ∀ {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n), B.coeff = ncDet n →
    2^n ≤ ∑ k, B.width k :=
  @AlgebraicCancellation.nisan_ncDet_total_size

example : ∀ {n m : ℕ} (S T : Fin n ↪ Fin m) (U : Matrix (Fin m) (Fin m) ℂ),
    inner ℂ (WithLp.toLp 2 (bosonicState T)) (WithLp.toLp 2 (tensorPowerApply U (bosonicState S))) =
      (U.submatrix T S).permanent :=
  @AlgebraicCancellation.bosonic_transition_eq_permanent

example : ∀ {n m : ℕ} (S T : Fin n ↪ Fin m) (U : Matrix (Fin m) (Fin m) ℂ),
    inner ℂ (WithLp.toLp 2 (fermionicState T)) (WithLp.toLp 2 (tensorPowerApply U (fermionicState S))) =
      (U.submatrix T S).det :=
  @AlgebraicCancellation.fermionic_transition_eq_det

example : ∀ {n m : ℕ} (S : Fin n ↪ Fin m), ‖WithLp.toLp 2 (bosonicState S)‖ = 1 :=
  @AlgebraicCancellation.bosonicState_norm_one

example : ∀ {n m : ℕ} (S : Fin n ↪ Fin m), ‖WithLp.toLp 2 (fermionicState S)‖ = 1 :=
  @AlgebraicCancellation.fermionicState_norm_one

example : ∀ {n m : ℕ} (S : Fin n ↪ Fin m) (τ : Equiv.Perm (Fin n)) (x : ModeWord n m),
    bosonicState S (x ∘ τ) = bosonicState S x :=
  @AlgebraicCancellation.bosonicState_exchange_symm

example : ∀ {n m : ℕ} (S : Fin n ↪ Fin m) (τ : Equiv.Perm (Fin n)) (x : ModeWord n m),
    fermionicState S (x ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * fermionicState S x :=
  @AlgebraicCancellation.fermionicState_exchange_antisymm

example : IsUnitary hadamardBS :=
  @AlgebraicCancellation.hadamardBS_isUnitary

example : hadamardBS.permanent = 0 ∧ hadamardBS.det = -1 ∧ ‖hadamardBS.det‖ ^ 2 = 1 :=
  @AlgebraicCancellation.hong_ou_mandel_interference

example : ∀ ρ σ : DensityState (Fin 2),
    let Φ := unitaryKrausChannel hadamardBS hadamardBS_isUnitary.1
    let ports := Function.Embedding.refl (Fin 2)
    traceDist (Φ.applyDensity ρ) (Φ.applyDensity σ) = traceDist ρ σ ∧
      inner ℂ (WithLp.toLp 2 (bosonicState ports))
        (WithLp.toLp 2 (tensorPowerApply hadamardBS (bosonicState ports))) = 0 ∧
      inner ℂ (WithLp.toLp 2 (fermionicState ports))
        (WithLp.toLp 2 (tensorPowerApply hadamardBS (fermionicState ports))) = -1 :=
  @AlgebraicCancellation.linear_optical_unitary_dpi_join

example : ∀ law : Prop → Prop, law True →
    (¬ (∀ w : ComplexityWorld, law w.vpNeVnp → w.pNeNp)) ∧
      ¬ (∀ w : ComplexityWorld, law w.vpNeVnp → ¬ w.pNeNp) :=
  @AlgebraicCancellation.algebraic_sep_cannot_entail_boolean_sep

example : ∃ w : ComplexityWorld, w.grh ∧ w.vpNeVnp ∧ BurgisserImplication w ∧
    ¬ w.pNeNp ∧ ¬ w.npNotInPpoly :=
  @AlgebraicCancellation.burgisser_and_vp_ne_vnp_not_sufficient_for_boolean

example : ∀ {F I : Type*} (semantics : F → I → Prop) (stmt : F) (i : I) (_ : semantics stmt i), ∃ a b : FormalProofArtifact F I,
    machineView.verbal a = (stmt, True) ∧ machineView.verbal b = (stmt, True) ∧
      interpretedTruth semantics i a ∧ ¬ interpretedTruth semantics i b :=
  @AlgebraicCancellation.kernel_verdict_situational_for_interpreted_truth

example : ∀ {F I : Type*} (semantics : F → I → Prop) (stmt : F) (i : I) (_ : semantics stmt i) (cert : F × Prop → Prop),
    ¬ ((∀ a : FormalProofArtifact F I, interpretedTruth semantics i a → cert (machineView.verbal a)) ∧
       (∀ a : FormalProofArtifact F I, cert (machineView.verbal a) → interpretedTruth semantics i a)) :=
  @AlgebraicCancellation.machine_view_cannot_certify_interpreted_truth

example : ∀ {F I : Type*} (semantics : F → I → Prop) (stmt : F) (i : I) (_ : semantics stmt i) (cert : FormalProofArtifact F I → Prop),
    Kernel.Modal.Closed (fun a b => machineView.verbal a = machineView.verbal b) cert →
    ¬ ((∀ a, interpretedTruth semantics i a → cert a) ∧ (∀ a, cert a → interpretedTruth semantics i a)) :=
  @AlgebraicCancellation.machine_view_closed_classifier

example : AlgebraicCancellationLaw :=
  @AlgebraicCancellation.algebraicCancellationLaw_holds

example : ∀ {P F : Type} (p : P) (f : F),
    let w := algebraicCancellationWitness p f
    ¬ (∀ d' (sig : P → ℕ → F → Prop), w.Law d' → Unrestricted sig) ∧
      ¬ Unrestricted w.adverseEval :=
  @AlgebraicCancellation.algebraic_cancellation_firewall_not_entails

example : ∀ {V : Type*} (target : V → Prop) (v₀ : V), ¬ target v₀ →
    ¬ ∀ d v, AlgebraicSystemLaw d → target v :=
  @AlgebraicCancellation.algebraic_cancellation_cannot_entail_target

example : ∀ (t : ℕ) (sample : Fin t → ℕ) (cert : (Fin t → ℕ) → Prop),
    ¬ ((∀ s, benchmarkPrefix t s = sample → ¬ PolynomialSize s → cert (benchmarkPrefix t s)) ∧
       (∀ s, benchmarkPrefix t s = sample → cert (benchmarkPrefix t s) → ¬ PolynomialSize s)) :=
  @AlgebraicCancellation.finite_prefix_cannot_classify_superpolynomial_size

example : ∀ (t : ℕ) (sample : Fin t → ℕ) (cert : (Fin t → ℕ) → Prop),
    ¬ ((∀ w : AlgebraicBenchmark Unit, benchmarkPrefix t (w.minimumSize ()) = sample →
          w.vp ≠ w.vnp → cert sample) ∧
       (∀ w : AlgebraicBenchmark Unit, benchmarkPrefix t (w.minimumSize ()) = sample →
          cert sample → w.vp ≠ w.vnp)) :=
  @AlgebraicCancellation.finite_benchmark_prefix_cannot_certify_vp_ne_vnp
