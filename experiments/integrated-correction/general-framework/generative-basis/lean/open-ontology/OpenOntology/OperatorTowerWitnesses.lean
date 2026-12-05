import OpenOntology.OperatorTowerTheory

/-!
# Operator Tower Sharpness & Non-Commutative Extension Walls (`OpenOntology.OperatorTowerWitnesses`)

Split leaf for `OpenOntology.OperatorTower`: branching-zero center witness and Section 3
qubit/Bell non-commutative extension walls & commutative recovery.
-/

namespace OpenOntology.OperatorTower

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer
open ObservationalFidelity
open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.ClassicalL2 OperationalSpace.Models.QuantumL3

/-- **Sharpness Witness (`l3_branching_zero_center_flat_witness`, backing `1 ≤ m`):**
When branching is trivial (`m = 0`), the Type I edge-mode center remains flat (`finrank = 1`)
across every stage `k → k + 1`, refuting strict center growth. -/
theorem l3_branching_zero_center_flat_witness (k : ℕ) :
    Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 ∧
    Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 ∧
    Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) =
      Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) ∧
    ¬ (Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) <
      Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2))) := by
  have hK : Module.finrank ℂ
      (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 := by
    rw [center_finrank_eq, Fintype.card_fin, zero_add, one_pow]
  have hK1 : Module.finrank ℂ
      (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 := by
    rw [center_finrank_eq, Fintype.card_fin, zero_add, one_pow]
  exact ⟨hK, hK1, hK.trans hK1.symm, by rw [hK, hK1]; exact Nat.lt_irrefl 1⟩


/-! ## Section 3: Qubit / Bell Non-Commutative Extension Walls (Tier +1) & Commutative Recovery -/

/-- **Classical `L2` Extension Is Disturbance-Free (`l2_classical_extension_nondisturbing`):**
Appending ANY new classical observable `q₂ : V → O₂` onto `q₁ : V → O₁` commutes identically,
admits exact joint Born distribution `pushforward (fun v => (q₁ v, q₂ v)) μ`, leaves `diagDensity μ`
invariant under both Lüders channels, incurs zero `maxDisturbDraw`, and allows universal classical
state broadcasting. -/
theorem l2_classical_extension_nondisturbing
    {V O₁ O₂ : Type} [Fintype V] [DecidableEq V] [Fintype O₁] [DecidableEq O₁]
    [Fintype O₂] [DecidableEq O₂]
    (q₁ : V → O₁) (q₂ : V → O₂) (μ : FinDist V)
    (compat : List (DensityState V)) (scale : ℕ) :
    (∀ o₁ o₂, classicalProj q₁ o₁ * classicalProj q₂ o₂ =
      classicalProj q₂ o₂ * classicalProj q₁ o₁) ∧
    commutingJointDist
      (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
      (classicalProj q₂) (classicalProj_isOrthoProjFamily q₂)
      (classicalProj_comm q₁ q₂) (diagDensity μ) =
      pushforward (fun v => (q₁ v, q₂ v)) μ ∧
    (ludersChannel (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)).apply
      (diagDensity μ).mat = (diagDensity μ).mat ∧
    (ludersChannel (classicalProj q₂) (classicalProj_isOrthoProjFamily q₂)).apply
      (diagDensity μ).mat = (diagDensity μ).mat ∧
    (∀ o₂, GenerativeViability.maxDisturbDraw
      (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
      (classicalProj q₂ o₂) compat scale = 0) ∧
    Broadcasts (classicalBipartiteComposite V V) (fun _ => True) (classicalBroadcastChannel V) := by
  have hCls := classical_vs_quantum_incompatibility_contrast.1 q₁ q₂ μ
  refine ⟨hCls.1, hCls.2.1, hCls.2.2, luders_classicalProj_diagDensity q₂ μ, ?_,
    l2_universal_broadcastable V⟩
  intro o₂
  exact GenerativeViability.maxDisturbDraw_eq_zero_of_commute
    (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
    (classicalProj q₂ o₂)
    (isHermitian_of_starProjection ((classicalProj_isOrthoProjFamily q₂).1 o₂))
    (fun o₁ => classicalProj_comm q₁ q₂ o₁ o₂) compat scale

/-- Standalone qubit (`Fin 2`) non-commuting disturbance witness (`0 < maxDisturbDraw`) whenever
`1 ≤ scale` and `plusState ∈ compat` (for the arbitrary stage-`k` `StageAlg k` tower version,
see `tower_stage_noncommuting_disturbance_wall`). -/
theorem l3_noncommuting_tower_step_incurs_disturbance
    (compat : List (DensityState (Fin 2))) (hPlus : plusState ∈ compat)
    (scale : ℕ) (hScale : 1 ≤ scale) :
    0 < GenerativeViability.maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily
      pauliX compat scale := by
  have hGe := (GenerativeViability.luders_disturbance_enters_ifaceDraw
    (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale).2
    (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) compat hPlus
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hScale) hGe.1

/-- **Qubit (`Fin 2`) Non-Commutative Ontology Extension Wall (`l3_noncommutative_ontology_extension_wall`):**
On a qubit (`Fin 2`), extending a `Z`-basis ontology with incompatible observable `pauliX`
(for the full inductive `StageAlg k` tower disturbance wall, see `tower_stage_noncommuting_disturbance_wall`):
(1) violates commutation (`comm pauliX pauliZ ≠ 0`),
(2) forbids any joint 4-outcome PSD POVM (`¬ JointPOVMCompatiblePair`),
(3) strictly disturbs `pauliX` on `plusState` (`1 → 0`, `¬ ProjectiveNonDisturbing`),
(4) injects `≥ scale` into `maxDisturbDraw` & `ifaceDraw_L3` and strictly raises `projMeasTotalBurden`
    for `0 < scale` relative to commuting `(pauliZProj, pauliZ)`,
(5) obeys strict Robertson floor `1 > 0` on `(pauliX, pauliY)` and forbids universal quantum cloning. -/
theorem l3_noncommutative_ontology_extension_wall
    (A : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (compat : List (DensityState (Fin 2)))
    (hPlus : plusState ∈ compat) (scale : ℕ) :
    comm pauliX pauliZ ≠ 0 ∧
    ¬ JointPOVMCompatiblePair projZ0 projZ1 projXPlus projXMinus ∧
    ¬ ProjectiveNonDisturbing pauliZProj pauliZProj_isOrthoProjFamily ∧
    (pauliX * plusState.mat).trace = 1 ∧
    (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0 ∧
    GenerativeViability.maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliZ compat scale = 0 ∧
    scale ≤ GenerativeViability.maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale ∧
    Module.finrank ℂ A + scale ≤
      GenerativeViability.ifaceDraw_L3 A pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale ∧
    (0 < scale → ∀ (Rem : Type) (resp : Bool → Rem) (states : List (DensityState (Fin 2)))
        (remDebit : DensityState (Fin 2) → Rem → ℕ),
      GenerativeViability.ExtLt
        (GenerativeViability.projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily
          resp states remDebit pauliZ compat scale)
        (GenerativeViability.projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily
          resp states remDebit pauliX compat scale)) ∧
    obsVar ket0State pauliX * obsVar ket0State pauliY = 1 ∧
    (∀ {ι : Type} [Fintype ι] (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)),
      ¬ (Φ.applyDensity ket0State = DensityState.kronecker ket0State ket0State ∧
         Φ.applyDensity plusState = prodDensity plusState plusState)) := by
  have hIncUnit := GenerativeViability.incompatible_probe_raises_l3_burden
    A (fun _ => ()) [] (fun _ _ => 0) compat hPlus scale
  have hRob := pauli_xy_robertson_attained
  refine ⟨pauli_xz_noncommuting, l3_pauli_not_joint_povm_compatible, OperationalSpace.Models.QuantumL3.l3_pauliZ_not_nondisturbing,
    pauli_luders_disturbs_x.1, pauli_luders_disturbs_x.2.1,
    hIncUnit.1, hIncUnit.2.2.1, hIncUnit.2.2.2.1, ?_, ?_, fun Φ => OperationalSpace.Models.QuantumL3.l3_no_cloning_zeroQubit_plusState Φ⟩
  · intro hPos Rem resp states remDebit
    exact (GenerativeViability.incompatible_probe_raises_l3_burden
      A resp states remDebit compat hPlus scale).2.2.2.2.2 hPos
  · rw [hRob.1, hRob.2.1, one_mul]

/-- Global entangled stabilizer observable `X ⊗ X`. -/
noncomputable def bellXXOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  bellPauliX ⊗ₖ bellPauliX

/-- Binary spectral projection family `(1 ± X ⊗ X) / 2` for the entangled stabilizer `X ⊗ X`. -/
noncomputable def bellXXProj (b : Bool) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
    (if b then (1 : ℂ) else (-1 : ℂ)) • bellXXOp)

theorem bellXXOp_isHermitian : IsHermitian bellXXOp := by
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [bellXXOp, bellPauliX, Matrix.conjTranspose_apply]

theorem bellXXOp_sq : bellXXOp * bellXXOp = 1 := by
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [bellXXOp, bellPauliX, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem bellXXProj_isOrthoProjFamily : IsOrthoProjFamily bellXXProj := by
  refine ⟨fun b => ⟨?_, ?_⟩, ?_, fun b₁ b₂ hne => ?_⟩
  · change bellXXProj b * bellXXProj b = bellXXProj b
    cases b with
    | false =>
      simp only [bellXXProj, Bool.false_eq_true, ite_false, neg_smul, one_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, bellXXOp_sq]
      ext a c
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
      ring
    | true =>
      simp only [bellXXProj, ite_true, one_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, bellXXOp_sq]
      ext a c
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
  · change (bellXXProj b)ᴴ = bellXXProj b
    cases b <;>
      · ext a c
        rcases a with ⟨a₁, a₂⟩
        rcases c with ⟨c₁, c₂⟩
        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
          simp [bellXXProj, bellXXOp, bellPauliX, Matrix.conjTranspose_apply]
  · rw [Fintype.sum_bool]
    ext a c
    simp only [bellXXProj, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · simp only [bellXXProj, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, bellXXOp_sq]
      ext a c
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
      ring
    · simp only [bellXXProj, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, bellXXOp_sq]
      ext a c
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
      ring
    · exact absurd rfl hne

theorem bellXXOp_comm_ZZ :
    QuantumOperatorLayer.comm bellXXOp (bellPauliZ ⊗ₖ bellPauliZ) = 0 := by
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [QuantumOperatorLayer.comm, bellXXOp, bellPauliX, bellPauliZ, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem bellXXOp_noncomm_Z_local :
    QuantumOperatorLayer.comm bellXXOp (bellPauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 := by
  intro hZero
  have hEntry := congrFun (congrFun hZero ((0 : Fin 2), (0 : Fin 2))) ((1 : Fin 2), (1 : Fin 2))
  simp [QuantumOperatorLayer.comm, bellXXOp, bellPauliX, bellPauliZ, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at hEntry
  norm_num at hEntry

/-- **Bipartite Qubit (`Fin 2 × Fin 2`) Entangled Cross-Stage Obstruction & Non-Local Stabilizer Escape
(`l3_entangled_cross_stage_obstruction`):**
On two qubits (`Fin 2 × Fin 2`), `bellPhiPlus` and `bellPhiMinus` are completely invisible to ALL
local-subsystem + computational-basis extensions (`localAndBasisSummary` agrees, `< 1` `ApproxSummary`
fails), violate CHSH `≤ 2` (`2√2`, `¬ UniversalBellLocality`, `¬ IsSeparable`), yet are maximally
separated (`tvDist = 1`) by the global entangled extension `bellXXProj` — which commutes with global
`Z ⊗ Z` yet fails to commute with single-party `Z ⊗ I`. -/
theorem l3_entangled_cross_stage_obstruction :
    ScaleIrreducibility.OperatorBoundary.localAndBasisSummary bellPhiPlus =
      ScaleIrreducibility.OperatorBoundary.localAndBasisSummary bellPhiMinus ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ε < 1 →
      ¬ ScaleIrreducibility.ContinuousMargin.ApproxSummary
          (fun (_ : Unit) ρ => ScaleIrreducibility.OperatorBoundary.qMargin (fun _ : Unit => bellXXOp) () ρ)
          ScaleIrreducibility.OperatorBoundary.localAndBasisSummary ε) ∧
    (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
    ¬ (∀ ρ : DensityState (Fin 2 × Fin 2), True → |(ρ.mat * bellChshOp).trace.re| ≤ 2) ∧
    ¬ IsSeparable bellPhiPlus ∧
    ¬ IsSeparable bellPhiMinus ∧
    tvDist
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiPlus)
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiMinus) = 1 ∧
    comm bellXXOp (bellPauliZ ⊗ₖ bellPauliZ) = 0 ∧
    comm bellXXOp (bellPauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 := by
  have hSep := ScaleIrreducibility.OperatorBoundary.l3_entangled_scale_lift_strict_separation
  have hDistPlus : orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiPlus = diracDist true := by
    refine FinDist.ext fun b => ?_
    cases b
    · change (bellPhiPlus.mat * bellXXProj false).trace.re = (diracDist true).w false
      simp only [bellXXProj, ite_false, neg_smul, one_smul, Matrix.mul_smul, Matrix.mul_add,
        Matrix.mul_one, Matrix.mul_neg, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_neg,
        bellPhiPlus.trace_one, bellXXOp, bellPhiPlus_trace_XX, smul_eq_mul, add_neg_cancel, mul_zero,
        Complex.zero_re, diracDist, FiniteProb.diracDist, Bool.false_eq_true, ite_false]
    · change (bellPhiPlus.mat * bellXXProj true).trace.re = (diracDist true).w true
      simp only [bellXXProj, ite_true, one_smul, Matrix.mul_smul, Matrix.mul_add,
        Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, bellPhiPlus.trace_one, bellXXOp,
        bellPhiPlus_trace_XX, smul_eq_mul, diracDist, FiniteProb.diracDist]
      norm_num
  have hDistMinus : orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiMinus = diracDist false := by
    refine FinDist.ext fun b => ?_
    cases b
    · change (bellPhiMinus.mat * bellXXProj false).trace.re = (diracDist false).w false
      simp only [bellXXProj, Bool.false_eq_true, ite_false, neg_smul, one_smul, Matrix.mul_smul,
        Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, Matrix.trace_smul, Matrix.trace_add,
        Matrix.trace_neg, bellPhiMinus.trace_one, bellXXOp, bellPhiMinus_trace_XX, smul_eq_mul,
        diracDist, FiniteProb.diracDist]
      norm_num
    · change (bellPhiMinus.mat * bellXXProj true).trace.re = (diracDist false).w true
      simp only [bellXXProj, ite_true, one_smul, Matrix.mul_smul, Matrix.mul_add,
        Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, bellPhiMinus.trace_one, bellXXOp,
        bellPhiMinus_trace_XX, smul_eq_mul, add_neg_cancel, mul_zero, Complex.zero_re, diracDist,
        FiniteProb.diracDist, Bool.true_eq_false, ite_false]
  have hTvOne : tvDist
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiPlus)
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiMinus) = 1 := by
    rw [hDistPlus, hDistMinus, tvDist_diracDist_eq]
    simp [diracDist, FiniteProb.diracDist]
  exact ⟨hSep.1, hSep.2.1, hSep.2.2.1, hSep.2.2.2.1, hSep.2.2.2.2.1,
    (fun hAll => by have h := bell_chsh_eq_two_sqrt_two.2; linarith [(abs_le.mp (hAll bellPhiPlus trivial)).2]), bell_not_separable, bellPhiMinus_not_separable,
    hTvOne, bellXXOp_comm_ZZ, bellXXOp_noncomm_Z_local⟩

/-- **Exact `L3 → L2` Commutative Recovery Along the Tower (`tower_commutative_recovers_classical`):**
Specializing `I = J = Unit` on `StageSector k` collapses `A = A' = Z(A)` and `condExpChannel` to
diagonal `edgeLaw`; diagonal states recover exact `tvDist` and `CHSH ≤ 2`. -/
theorem tower_commutative_recovers_classical (k : ℕ)
    (ρ : DensityState (SectorIdx (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit))) :
    localSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) =
      commutantSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ∧
    centerAlgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) =
      localSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ∧
    (condExpChannel (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit)).apply ρ.mat =
      Matrix.diagonal (fun p =>
        ((edgeLaw (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ρ).w p.1 : ℂ)) ∧
    (∀ {U : Type} [Fintype U] [DecidableEq U] (p q : FinDist U),
      traceDist (diagState p) (diagState q) = tvDist p q) ∧
    (∀ ρ : DensityState (Fin 2 × Fin 2), IsSeparable ρ → |(ρ.mat * bellChshOp).trace.re| ≤ 2) := by
  have hUnit := unitUnit_full_classical ρ
  exact ⟨hUnit.1, unitLocal_center_eq_local (fun _ => Unit), hUnit.2,
    fun p q => diagState_traceDist_eq_tvDist p q,
    fun _ hSep => isSeparable_chsh_le_two hSep chshA₀_involution chshA₁_involution
      chshB₀_involution chshB₁_involution⟩

end OpenOntology.OperatorTower
