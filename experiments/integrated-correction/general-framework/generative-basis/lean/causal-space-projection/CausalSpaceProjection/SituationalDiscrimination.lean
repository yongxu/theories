import CausalSpaceProjection.ComplexNecessity
import CausalSpaceProjection.RenouNetwork
import CausalSpaceProjection.SpaceHierarchy
import CausalSpaceProjection.ProjectionTaxonomy
import FrontierB.PostQuantumUniversality
import OperationalSpace.CommutingBroadcast
import Becoming.Kernel.Modal
import ProjectionAudit.Core

/-!
# Six Operational Discriminating Situations (`CausalSpaceProjection.SituationalDiscrimination`)

Row `CFP2` (3 December 2026). Formalizes operational discrimination between models, substrates,
and representations as a **projection fiber split** (`ProjectionAudit.Situational`, routed through
`Becoming.Kernel.Modal.agree_refutes_closed_cert`): two items agree identically under a coarse
observation map `coarse`, refuting every coarse-only classifier, yet are strictly separated by an
additional operational probe, intervention, or network composite (`wide`).

Organizes six discriminating situations by importing and joining upstream and sibling theorems
without reproving them (Board Rule 9). Rungs 1, 3a, 5, and 6 instantiate `OperationalSituationSplit`
directly on a common carrier; Rungs 2 and 4 compare distinct operational model interfaces
(`ClassicalL2`, `QuantumL3`, `gbit`) directly alongside their shared local agreement/constraints:
1. **Rung 1 (`rung1_passive_prefix_vs_causal_intervention`):** Classical structural causal models
   `X → Y` vs. `Y → X` sharing the same passive joint distribution yet splitting under `do(X = false)`,
   paired with the quantum Bell-release finite-prefix situational split (`CausalFlowPhysics`).
2. **Rung 2 (`rung2_classical_vs_quantum_four_criteria`):** Diagonal pointer-readout agreement of
   `classicalFairCoin` and `ketPlusState`, split across all four matrix-free Tier +1 classicality
   criteria (`OperationalSpace.Classicality`, `ClassicalL2`, `QuantumL3`, `CommutingBroadcast`).
3. **Rung 3 (`rung3_real_vs_complex_quantum`):** Exact real simulation of single-system quantum
   experiments and single-source CHSH `2√2` (`ComplexNecessity`), split by composite local
   tomography (`ρ±` `σ_y ⊗ σ_y` witness) and by the dual-independent-source Renou network
   (`6√2` complex attainment vs. `< 6√2` for every finite-dimensional real model in `RenouNetwork`).
4. **Rung 4 (`rung4_quantum_vs_postquantum_gpt`):** Shared no-signaling, universal base-norm DPI,
   and failure of universal broadcasting across complex quantum `L3` and post-quantum `gbit`, split
   by the universal finite-dimensional quantum Tsirelson ceiling `|CHSH| ≤ 2√2` vs. Popescu–Rohrlich
   `CHSH = 4` (`FrontierB.PostQuantumUniversality`).
5. **Rung 5 (`rung5_pure_wavefunction_vs_open_mixed`):** Identical pointer populations for `|+⟩⟨+|`
   and `I/2`, split by complementary Pauli-`X` readout (`1` vs. `1/2`), von Neumann entropy (`0` vs.
   `log 2`), and leaked environment mutual information `I(S':E') = log 2`.
6. **Rung 6 (`rung6_isolated_basis_symmetry_vs_einselection`):** Isolated unitary basis covariance
   and shared fixed point `I/2` of `Z`-pinching and `X`-pinching, split on `|0⟩⟨0|` by pointer-basis
   coupling (`SpaceHierarchy`, `CausalFlowPhysics.DecoherenceAndClassicality`).
-/

namespace CausalSpaceProjection

open OperationalSpace OperationalSpace.Models.ClassicalL2 OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer QuantumMultiBody LayerJoins CausalFlowPhysics
open FrontierB.PostQuantumUniversality Becoming.Kernel.Modal ProjectionAudit
open scoped Matrix Kronecker BigOperators

/-! ## Structural Bridge: Operational Discrimination as Fiber Split -/

set_option genSizeOfSpec false in
/-- An operational discriminating situation: two items `left, right : Carrier` agree under a coarse
observation `coarse`, satisfy opposite sides of a target property `target`, and are explicitly
separated by a widening readout `wide`. -/
structure OperationalSituationSplit (Carrier Coarse Wide : Type*) where
  coarse : Carrier → Coarse
  wide : Carrier → Wide
  target : Carrier → Prop
  left : Carrier
  right : Carrier
  coarse_eq : coarse left = coarse right
  target_left : target left
  not_target_right : ¬ target right
  wide_ne : wide left ≠ wide right

/-- Every operational situation split realizes `ProjectionAudit.Situational`, refutes every
coarse-only classifier as both sound and complete, and is separated by the widened pair
`(coarse, wide)`. -/
theorem operationalSplit_refutes_coarse_and_widening_separates
    {Carrier Coarse Wide : Type*} (S : OperationalSituationSplit Carrier Coarse Wide)
    (cert : Coarse → Prop) :
    Situational S.coarse S.target ∧
    ¬ VerbalInvariant S.coarse S.target ∧
    ¬ ((∀ x, S.target x → cert (S.coarse x)) ∧ (∀ x, cert (S.coarse x) → S.target x)) ∧
    (S.coarse S.left, S.wide S.left) ≠ (S.coarse S.right, S.wide S.right) := by
  have hSit : Situational S.coarse S.target :=
    ⟨S.left, S.right, S.coarse_eq, S.target_left, S.not_target_right⟩
  refine ⟨hSit, situational_not_verbalInvariant hSit,
    (situational_refutes_verbal_cert S.coarse_eq S.target_left S.not_target_right cert).2.2,
    fun h => S.wide_ne (congrArg Prod.snd h)⟩

/-! ## Rung 1: Static Correlation / Finite Prefix vs. Directed Causal Intervention -/

/-- Binary structural causal direction (`false` = `X → Y`, `true` = `Y → X`) driven by a fair bit. -/
abbrev BinarySCM := Bool

/-- Passive joint distribution `P(X, Y)` for both `X → Y` and `Y → X`: uniform on `{(0,0), (1,1)}`. -/
noncomputable def scmPassiveJoint (_m : BinarySCM) : Bool × Bool → ℝ :=
  fun xy => if xy.1 = xy.2 then 1 / 2 else 0

/-- Interventional distribution `P(Y | do(X = false))`: deterministic `Y = false` under `X → Y`,
uniform `(1/2, 1/2)` under `Y → X`. -/
noncomputable def scmDoXFalseY (m : BinarySCM) : Bool → ℝ :=
  if m then fun _ => 1 / 2 else fun y => if y = false then 1 else 0

/-- Target property: setting `X = false` deterministically forces `Y = false`. -/
def scmYRespondsToX (m : BinarySCM) : Prop :=
  scmDoXFalseY m false = 1

/-- Explicit Rung 1 classical SCM fiber split: identical passive joint law, separated by `do(X = false)`. -/
noncomputable def rung1ClassicalSplit :
    OperationalSituationSplit BinarySCM (Bool × Bool → ℝ) (Bool → ℝ) where
  coarse := scmPassiveJoint
  wide := scmDoXFalseY
  target := scmYRespondsToX
  left := false
  right := true
  coarse_eq := rfl
  target_left := by simp [scmYRespondsToX, scmDoXFalseY]
  not_target_right := by norm_num [scmYRespondsToX, scmDoXFalseY]
  wide_ne := by
    intro h
    have h0 := congrFun h false
    norm_num [scmDoXFalseY] at h0

/-- **Rung 1 (`rung1_passive_prefix_vs_causal_intervention`):** Static passive distributions cannot
resolve causal direction (`X → Y` vs. `Y → X`), and finite local quantum prefixes cannot certify
compatibility with eternal isolated local unitary evolution of `I/2` (`AlwaysProductIsolated`);
intervention or cross-boundary release splits both fibers. -/
theorem rung1_passive_prefix_vs_causal_intervention (T : Nat)
    (scmCert : (Bool × Bool → ℝ) → Prop) (traceCert : List (DensityState (Fin 2)) → Prop) :
    (Situational scmPassiveJoint scmYRespondsToX ∧
      ¬ ((∀ m, scmYRespondsToX m → scmCert (scmPassiveJoint m)) ∧
         (∀ m, scmCert (scmPassiveJoint m) → scmYRespondsToX m)) ∧
      scmDoXFalseY false ≠ scmDoXFalseY true) ∧
    (Situational (prefixOf T) AlwaysProductIsolated ∧
      ¬ ((∀ tr, AlwaysProductIsolated tr → traceCert (prefixOf T tr)) ∧
         (∀ tr, traceCert (prefixOf T tr) → AlwaysProductIsolated tr))) := by
  have h1 := operationalSplit_refutes_coarse_and_widening_separates rung1ClassicalSplit scmCert
  have hAgree := bellReleaseTrace_agrees T
  have hBad := bellReleaseTrace_not_isolated T
  have hSitQ : Situational (prefixOf T) AlwaysProductIsolated :=
    ⟨fun _ => DensityState.maxMixed (Fin 2), bellReleaseTrace T, hAgree, mixedTrace_isolated, hBad⟩
  refine ⟨⟨h1.1, h1.2.2.1, rung1ClassicalSplit.wide_ne⟩, hSitQ, ?_⟩
  exact (situational_refutes_verbal_cert hAgree mixedTrace_isolated hBad traceCert).2.2

/-! ## Rung 2: Classical Simplex (`L2`) vs. Complex Quantum Space (`L3`) -/

/-- **Rung 2 (`rung2_classical_vs_quantum_four_criteria`):** A fair classical bit and the qubit
`|+⟩⟨+|` have identical computational-basis pointer probabilities (`1/2, 1/2`), yet classical `L2`
and complex quantum `L3` split on all four matrix-free Tier +1 classicality criteria: joint effect
compatibility, non-disturbing projective readout, Bell–CHSH locality, and universal broadcasting. -/
theorem rung2_classical_vs_quantum_four_criteria :
    ((∀ i : Fin 2, (diagDist ketPlusState).w i = classicalFairCoin.val i) ∧
      (∀ e f : Effect (classicalBaseNormSpace (Fin 2)),
        JointEffectCompatible (classicalBaseNormSpace (Fin 2)) e f) ∧
      ¬ JointEffectCompatible (quantumBaseNormSpace (Fin 2)) projZ0Effect projXPlusEffect) ∧
    ((∀ obs : Fin 2 → Bool,
        InstrumentNonDisturbing (classicalBaseNormSpace (Fin 2)) (classicalReadoutInstrument obs)) ∧
      ¬ InstrumentNonDisturbing (quantumBaseNormSpace (Fin 2)) pauliZLudersInstrument) ∧
    (CHSHBounded (classicalBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True) ∧
      ¬ CHSHBounded (quantumBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True)) ∧
    ((∃ Φ : OperationalChannel (classicalBaseNormSpace (Fin 2))
          (classicalBaseNormSpace (Fin 2 × Fin 2)),
        StateBroadcastable (classicalBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True) Φ) ∧
      (∀ Φ : OperationalChannel (quantumBaseNormSpace (Fin 2))
          (quantumBaseNormSpace (Fin 2 × Fin 2)),
        ¬ StateBroadcastable (quantumBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True) Φ)) := by
  have hdiag : ∀ i : Fin 2, (diagDist ketPlusState).w i = classicalFairCoin.val i := by
    intro i
    fin_cases i <;> simp [diagDist, ketPlusState_mat_entry, classicalFairCoin]
  refine ⟨⟨hdiag, fun e f => l2_all_effects_joint_compatible e f, l3_pauli_not_joint_effect_compatible⟩,
    ⟨fun obs => l2_projective_instrument_nondisturbing obs, l3_pauliZ_instrument_disturbs⟩,
    ⟨l2_bipartite_chsh_bounded (Fin 2) (Fin 2), l3_chsh_separable_vs_entangled.2⟩,
    ⟨three_regime_broadcast_separation.1, three_regime_broadcast_separation.2.1⟩⟩

/-! ## Rung 3: Real Quantum Theory (`ℝ`) vs. Complex Quantum Theory (`ℂ`) -/

/-- Coarse product-observable readout of a real two-rebit matrix: its trace against every real
symmetric product observable `A ⊗ B`. -/
noncomputable def realProductReadout (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    RealSymMat (Fin 2) → RealSymMat (Fin 2) → ℝ :=
  fun A B => ((A.val ⊗ₖ B.val) * ρ).trace

/-- Explicit Rung 3 real bipartite local-tomography fiber split (`ρ_+` vs. `ρ_-`). -/
noncomputable def rung3RealLocalTomographySplit :
    OperationalSituationSplit (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (RealSymMat (Fin 2) → RealSymMat (Fin 2) → ℝ) ℝ where
  coarse := realProductReadout
  wide := fun ρ => (realSigmaYTensorSigmaY * ρ).trace
  target := fun ρ => (realSigmaYTensorSigmaY * ρ).trace = 1
  left := realBlindStatePlus
  right := realBlindStateMinus
  coarse_eq := by
    funext A B
    exact real_local_tomography_fails_sigmaY_witness.2.2.2.1 A B
  target_left := real_local_tomography_fails_sigmaY_witness.2.2.2.2.2.1
  not_target_right := by
    rw [real_local_tomography_fails_sigmaY_witness.2.2.2.2.2.2]
    norm_num
  wide_ne := by
    rw [real_local_tomography_fails_sigmaY_witness.2.2.2.2.2.1,
      real_local_tomography_fails_sigmaY_witness.2.2.2.2.2.2]
    norm_num

/-- **Rung 3 (`rung3_real_vs_complex_quantum`):** Real quantum theory exactly reproduces all
single-system complex statistics and single-source Bell–CHSH (`2√2`), yet splits from complex
quantum theory in two composite situations: (a) local tomography fails in `ℝ` (witnessed as a
`ProjectionAudit.Situational` fiber split on `ρ±`) while holding in `ℂ`, and (b) in the dual
independent-source Renou network every finite-dimensional real model scores strictly below the
4-qubit complex value `6√2`. -/
theorem rung3_real_vs_complex_quantum
    {a u v c : Type*} [Fintype a] [Fintype u] [Fintype v] [Fintype c]
    [DecidableEq a] [DecidableEq u] [DecidableEq v] [DecidableEq c]
    (m : RealNetworkModel a u v c)
    (prodCert : (RealSymMat (Fin 2) → RealSymMat (Fin 2) → ℝ) → Prop) :
    ((realBellPhiPlus * (realChshA₀ ⊗ₖ realChshB₀ + realChshA₀ ⊗ₖ realChshB₁ +
        realChshA₁ ⊗ₖ realChshB₀ - realChshA₁ ⊗ₖ realChshB₁)).trace = 2 * Real.sqrt 2 ∧
      (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2) ∧
    (Situational realProductReadout (fun ρ => (realSigmaYTensorSigmaY * ρ).trace = 1) ∧
      ¬ ((∀ ρ, (realSigmaYTensorSigmaY * ρ).trace = 1 → prodCert (realProductReadout ρ)) ∧
         (∀ ρ, prodCert (realProductReadout ρ) → (realSigmaYTensorSigmaY * ρ).trace = 1)) ∧
      (∀ X Y : HermMat (Fin 2 × Fin 2),
        (∀ A B : HermMat (Fin 2), ((A.val ⊗ₖ B.val) * X.val).trace.re =
          ((A.val ⊗ₖ B.val) * Y.val).trace.re) → X = Y)) ∧
    (renouComplexScore renouComplexWitness = 6 * Real.sqrt 2 ∧
      renouRealScore m < renouComplexScore renouComplexWitness) := by
  have hSplit := operationalSplit_refutes_coarse_and_widening_separates rung3RealLocalTomographySplit prodCert
  exact ⟨⟨single_source_chsh_real_attains_tsirelson, bell_chsh_eq_two_sqrt_two.1⟩,
    ⟨hSplit.1, hSplit.2.2.1, fun X Y h => complex_local_tomography_holds X Y h⟩,
    ⟨renou_complex_network_attains_six_sqrt_two, renou_complex_strictly_beats_every_real_network m⟩⟩

/-! ## Rung 4: Complex Quantum Space (`L3`) vs. Post-Quantum GPT (`gbit` / PR-Box) -/

/-- **Rung 4 (`rung4_quantum_vs_postquantum_gpt`):** Both complex quantum theory and the post-quantum
square-bit GPT obey universal base-norm DPI and forbid universal state broadcasting, yet they are
strictly separated by the CHSH Tsirelson ceiling (`|CHSH_Q| ≤ 2√2` vs. PR-box `CHSH = 4 > 2√2`). -/
theorem rung4_quantum_vs_postquantum_gpt
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (s : State (quantumBaseNormSpace (m × n)))
    (a₀ a₁ : Effect (quantumBaseNormSpace m)) (b₀ b₁ : Effect (quantumBaseNormSpace n)) :
    ((∀ Φ : OperationalChannel gbitBaseNormSpace gbitBaseNormSpace,
        ∀ x : GbitVec, gbitBaseNormSpace.baseNorm (Φ.map x) ≤ gbitBaseNormSpace.baseNorm x) ∧
      (∀ Φ : OperationalChannel gbitBaseNormSpace gbitBipBaseNormSpace,
        ¬ StateBroadcastable gbitBipartiteComposite (fun _ => True) Φ) ∧
      (∀ Φ : OperationalChannel (quantumBaseNormSpace (Fin 2))
          (quantumBaseNormSpace (Fin 2 × Fin 2)),
        ¬ StateBroadcastable (quantumBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True) Φ)) ∧
    (|(quantumBipartiteComposite m n).chshValue a₀ a₁ b₀ b₁ s| ≤ 2 * Real.sqrt 2 ∧
      gbitBipartiteComposite.chshValue gbitEffX gbitEffY gbitEffX gbitEffY prBoxState = 4 ∧
      2 * Real.sqrt 2 < gbitBipartiteComposite.chshValue gbitEffX gbitEffY gbitEffX gbitEffY prBoxState) := by
  have hlt : 2 * Real.sqrt 2 < (4 : ℝ) := by
    have hsq : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  refine ⟨⟨fun Φ x => gbit_baseNorm_dpi Φ x, gbit_no_universal_broadcast,
      three_regime_broadcast_separation.2.1⟩,
    ⟨quantum_tsirelson_bound s a₀ a₁ b₀ b₁, prBox_chsh_eq_four, ?_⟩⟩
  rw [prBox_chsh_eq_four]
  exact hlt

/-! ## Rung 5: Pure Wavefunction Superposition vs. Open Mixed Subsystem State -/

/-- Explicit Rung 5 fiber split: `|+⟩⟨+|` and `I/2` share identical pointer populations (`pinch`),
yet split under complementary Pauli-`X` readout (`1` vs. `1/2`) and purity (`vonNeumannEnt = 0`). -/
noncomputable def rung5PureVsMixedSplit :
    OperationalSituationSplit (DensityState (Fin 2)) (DensityState (Fin 2)) ℝ where
  coarse := pinch.applyDensity
  wide := fun ρ => projXPlusEffect.eval (densityToState ρ)
  target := fun ρ => vonNeumannEnt ρ = 0
  left := ketPlusState
  right := DensityState.maxMixed (Fin 2)
  coarse_eq := by
    have hmax : pinch.applyDensity (DensityState.maxMixed (Fin 2)) = DensityState.maxMixed (Fin 2) := by
      apply DensityState.ext
      change pinch.apply (DensityState.maxMixed (Fin 2)).mat = (DensityState.maxMixed (Fin 2)).mat
      rw [pinch_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [DensityState.maxMixed]
    exact stage3_orthogonal_phase_collision.2.1.trans hmax.symm
  target_left := vonNeumannEnt_pure ketPlus ketPlus_norm
  not_target_right := by
    rw [vonNeumannEnt_maxMixed]
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    exact hpos.ne'
  wide_ne := by
    have h1 : projXPlusEffect.eval (densityToState ketPlusState) = 1 :=
      stage4_strictly_separated_from_stage3_decoherence.2.2.2.2.2.2.1
    have h2 : projXPlusEffect.eval (densityToState (DensityState.maxMixed (Fin 2))) = 1 / 2 := by
      change (projXPlus * (DensityState.maxMixed (Fin 2)).mat).trace.re = 1 / 2
      norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, projXPlus, DensityState.maxMixed]
    rw [h1, h2]
    norm_num

/-- **Rung 5 (`rung5_pure_wavefunction_vs_open_mixed`):** Pointer-basis populations cannot distinguish
pure superposition `|+⟩⟨+|` from open mixed state `I/2`; complementary Pauli-`X` readout (`1` vs.
`1/2`), von Neumann entropy (`0` vs. `log 2`), and leaked environment mutual information `I(S':E') = log 2`
separate them cleanly. -/
theorem rung5_pure_wavefunction_vs_open_mixed (ptrCert : DensityState (Fin 2) → Prop) :
    Situational (pinch (n := Fin 2)).applyDensity (fun ρ : DensityState (Fin 2) => vonNeumannEnt ρ = 0) ∧
    ¬ ((∀ ρ : DensityState (Fin 2), vonNeumannEnt ρ = 0 → ptrCert (pinch.applyDensity ρ)) ∧
       (∀ ρ : DensityState (Fin 2), ptrCert (pinch.applyDensity ρ) → vonNeumannEnt ρ = 0)) ∧
    projXPlusEffect.eval (densityToState ketPlusState) = 1 ∧
    projXPlusEffect.eval (densityToState (DensityState.maxMixed (Fin 2))) = 1 / 2 ∧
    quantumMutualInfo ((unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
      (DensityState.kronecker ketPlusState (DensityState.maxMixed (Fin 2)))) = Real.log 2 := by
  have hSplit := operationalSplit_refutes_coarse_and_widening_separates rung5PureVsMixedSplit ptrCert
  have h2 : projXPlusEffect.eval (densityToState (DensityState.maxMixed (Fin 2))) = 1 / 2 := by
    change (projXPlus * (DensityState.maxMixed (Fin 2)).mat).trace.re = 1 / 2
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, projXPlus, DensityState.maxMixed]
  exact ⟨hSplit.1, hSplit.2.2.1, stage4_strictly_separated_from_stage3_decoherence.2.2.2.2.2.2.1,
    h2, cz_einselection_entropy_and_classicality.2.2.2.2.1⟩

/-! ## Rung 6: Isolated Coordinate Symmetry vs. Coupling-Selected Pointer Basis -/

/-- Exact `X`-basis pinching channel `ρ ↦ H (pinch (H ρ H)) H` obtained by conjugating `Z`-pinching
with the self-adjoint Hadamard unitary `hadamardU`. -/
noncomputable def xPinchApply (ρ : DensityState (Fin 2)) : DensityState (Fin 2) :=
  (basisReprChannel hadamardU hadamardU_isUnitary).applyDensity
    (pinch.applyDensity ((basisReprChannel hadamardU hadamardU_isUnitary).applyDensity ρ))

theorem hadamardU_hermitian : hadamardUᴴ = hadamardU := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardU, Matrix.conjTranspose_apply]

theorem xPinchApply_maxMixed :
    xPinchApply (DensityState.maxMixed (Fin 2)) = DensityState.maxMixed (Fin 2) := by
  have hHmax : (basisReprChannel hadamardU hadamardU_isUnitary).applyDensity
      (DensityState.maxMixed (Fin 2)) = DensityState.maxMixed (Fin 2) := by
    apply DensityState.ext
    change (basisReprChannel hadamardU hadamardU_isUnitary).apply (DensityState.maxMixed (Fin 2)).mat = _
    rw [basisReprChannel, unitaryKrausChannel_apply_eq, Matrix.conjTranspose_conjTranspose]
    calc
      hadamardUᴴ * (DensityState.maxMixed (Fin 2)).mat * hadamardU
          = ((1 / 2 : ℝ) : ℂ) • (hadamardUᴴ * hadamardU) := by
            simp [DensityState.maxMixed]
      _ = (DensityState.maxMixed (Fin 2)).mat := by
            rw [hadamardU_isUnitary.1]
            simp [DensityState.maxMixed]
  have hPmax : pinch.applyDensity (DensityState.maxMixed (Fin 2)) = DensityState.maxMixed (Fin 2) := by
    apply DensityState.ext
    change pinch.apply (DensityState.maxMixed (Fin 2)).mat = (DensityState.maxMixed (Fin 2)).mat
    rw [pinch_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [DensityState.maxMixed]
  unfold xPinchApply
  rw [hHmax, hPmax, hHmax]

theorem xPinchApply_ket0State :
    xPinchApply QuantumOperatorLayer.ket0State = DensityState.maxMixed (Fin 2) := by
  have hH0 : (basisReprChannel hadamardU hadamardU_isUnitary).applyDensity
      QuantumOperatorLayer.ket0State = ketPlusState := by
    apply DensityState.ext
    change (basisReprChannel hadamardU hadamardU_isUnitary).apply QuantumOperatorLayer.ket0State.mat =
      ketPlusState.mat
    rw [basisReprChannel, unitaryKrausChannel_apply_eq, Matrix.conjTranspose_conjTranspose,
      hadamardU_hermitian, ket0State_mat_eq]
    have hs : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h0 (i : Fin 2) : hadamardU i 0 = ((Real.sqrt 2 : ℂ)⁻¹) := by
      fin_cases i <;> simp [hadamardU]
    have h0' (j : Fin 2) : hadamardU 0 j = ((Real.sqrt 2 : ℂ)⁻¹) := by
      fin_cases j <;> simp [hadamardU]
    ext i j
    rw [ketPlusState_mat_entry]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, projZ0, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, add_zero]
    rw [h0 i, h0' j, hs]
  have hHmax : (basisReprChannel hadamardU hadamardU_isUnitary).applyDensity
      (DensityState.maxMixed (Fin 2)) = DensityState.maxMixed (Fin 2) := by
    apply DensityState.ext
    change (basisReprChannel hadamardU hadamardU_isUnitary).apply (DensityState.maxMixed (Fin 2)).mat = _
    rw [basisReprChannel, unitaryKrausChannel_apply_eq, Matrix.conjTranspose_conjTranspose]
    calc
      hadamardUᴴ * (DensityState.maxMixed (Fin 2)).mat * hadamardU
          = ((1 / 2 : ℝ) : ℂ) • (hadamardUᴴ * hadamardU) := by
            simp [DensityState.maxMixed]
      _ = (DensityState.maxMixed (Fin 2)).mat := by
            rw [hadamardU_isUnitary.1]
            simp [DensityState.maxMixed]
  unfold xPinchApply
  rw [hH0, stage3_orthogonal_phase_collision.2.1, hHmax]

/-- **Rung 6 (`rung6_isolated_basis_symmetry_vs_einselection`):** On test input `I/2`, `Z`-pinching
and `X`-pinching agree identically (and isolated unitary evolution has full basis covariance);
preparing a `Z` eigenstate `|0⟩⟨0|` splits them cleanly: `Z`-coupling fixes `|0⟩⟨0|`, whereas
`X`-pinching maps `|0⟩⟨0|` to `I/2 ≠ |0⟩⟨0|`. -/
theorem rung6_isolated_basis_symmetry_vs_einselection
    (probeCert : DensityState (Fin 2) → Prop) :
    let zChan : DensityState (Fin 2) → DensityState (Fin 2) :=
      (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 (DensityState.maxMixed (Fin 2))).applyDensity
    (zChan (DensityState.maxMixed (Fin 2)) = xPinchApply (DensityState.maxMixed (Fin 2)) ∧
      zChan QuantumOperatorLayer.ket0State = QuantumOperatorLayer.ket0State ∧
      xPinchApply QuantumOperatorLayer.ket0State = DensityState.maxMixed (Fin 2) ∧
      zChan QuantumOperatorLayer.ket0State ≠ xPinchApply QuantumOperatorLayer.ket0State) ∧
    (Situational (fun ch : DensityState (Fin 2) → DensityState (Fin 2) =>
        ch (DensityState.maxMixed (Fin 2)))
      (fun ch => ch QuantumOperatorLayer.ket0State = QuantumOperatorLayer.ket0State) ∧
      ¬ ((∀ ch : DensityState (Fin 2) → DensityState (Fin 2),
            ch QuantumOperatorLayer.ket0State = QuantumOperatorLayer.ket0State →
            probeCert (ch (DensityState.maxMixed (Fin 2)))) ∧
         (∀ ch : DensityState (Fin 2) → DensityState (Fin 2),
            probeCert (ch (DensityState.maxMixed (Fin 2))) →
            ch QuantumOperatorLayer.ket0State = QuantumOperatorLayer.ket0State))) := by
  let zChan : DensityState (Fin 2) → DensityState (Fin 2) :=
    (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 (DensityState.maxMixed (Fin 2))).applyDensity
  have hzMax : zChan (DensityState.maxMixed (Fin 2)) = DensityState.maxMixed (Fin 2) := by
    have hp := (orthogonal_records_eq_pinch czFamily czFamily_isUnitary
      (DensityState.maxMixed (Fin 2)) czFamily_orthogonal_on_maxMixed
      (DensityState.maxMixed (Fin 2))).1
    refine hp.trans ?_
    apply DensityState.ext
    change pinch.apply (DensityState.maxMixed (Fin 2)).mat = (DensityState.maxMixed (Fin 2)).mat
    rw [pinch_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [DensityState.maxMixed]
  have hAgree : zChan (DensityState.maxMixed (Fin 2)) = xPinchApply (DensityState.maxMixed (Fin 2)) :=
    hzMax.trans xPinchApply_maxMixed.symm
  have hz0 : zChan QuantumOperatorLayer.ket0State = QuantumOperatorLayer.ket0State :=
    coupling_breaks_basis_symmetry.1
  have hneq : QuantumOperatorLayer.ket0State ≠ DensityState.maxMixed (Fin 2) := by
    intro h
    have e := congrArg (fun s : DensityState (Fin 2) => s.mat 0 0) h
    simp [ket0State_mat_eq, projZ0, DensityState.maxMixed] at e
  have hNotX0 : ¬ (xPinchApply QuantumOperatorLayer.ket0State = QuantumOperatorLayer.ket0State) := by
    rw [xPinchApply_ket0State]
    exact hneq.symm
  let hSplit : OperationalSituationSplit
      (DensityState (Fin 2) → DensityState (Fin 2)) (DensityState (Fin 2)) (DensityState (Fin 2)) :=
    { coarse := fun ch => ch (DensityState.maxMixed (Fin 2))
      wide := fun ch => ch QuantumOperatorLayer.ket0State
      target := fun ch => ch QuantumOperatorLayer.ket0State = QuantumOperatorLayer.ket0State
      left := zChan
      right := xPinchApply
      coarse_eq := hAgree
      target_left := hz0
      not_target_right := hNotX0
      wide_ne := by rw [hz0, xPinchApply_ket0State]; exact hneq }
  have hRes := operationalSplit_refutes_coarse_and_widening_separates hSplit probeCert
  exact ⟨⟨hAgree, hz0, xPinchApply_ket0State, hSplit.wide_ne⟩, ⟨hRes.1, hRes.2.2.1⟩⟩

end CausalSpaceProjection
