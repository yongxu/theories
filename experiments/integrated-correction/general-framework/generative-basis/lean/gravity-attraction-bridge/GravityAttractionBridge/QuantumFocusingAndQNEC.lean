import Becoming.Kernel.Modal
import UmegakiDPI
import QuantumOperatorLayer
import QuantumMultiBody
import CausalFlowPhysics.InternalEntropyProduction
import InevitableLaws.HorizonThermodynamicsAndGravity
import Mathlib.Tactic

/-!
# Quantum Focusing Conjecture, QNEC, Tripartite SSA & Discrete Min-Cut SSA

Part 1 of `GravityAttractionBridge` (`CFP10b`). Establishes the quantum-informational roots of
gravitational attraction:

1. **Tripartite Strong Subadditivity via Umegaki DPI (`tripartite_ssa_from_umegaki_dpi`):**
   Constructs the explicit CPTP partial-trace Kraus channel `traceCChannel : KrausChannel C (A × (B × C)) (A × B)`
   and invokes `UmegakiDPI.umegakiRelEnt_dpi_kraus` on `ρ_{ABC} ‖ ρ_A ⊗ ρ_{BC}` to prove
   `I(A : B) ≤ I(A : BC)` and `S(ABC) + S(B) ≤ S(AB) + S(BC)`, with product saturation and
   concrete 3-qubit witnesses (both strict inequality and entangled saturation).
2. **Discrete Non-Negative Edge-Capacity Min-Cut Submodularity (`mincut_submodular_ssa`):**
   Proves `cutCap (A ∪ B) + cutCap (A ∩ B) ≤ cutCap A + cutCap B` and holographic minimal-cut
   strong subadditivity `minCut(ABC) + minCut(B) ≤ minCut(AB) + minCut(BC)`.
3. **QFC ↔ QNEC & Gravitational Attraction Sign:**
   Bridges `InevitableLaws.horizonNewtonConstant hbar η_S = 1 / (4 * hbar * η_S)` to prove
   `qfc_and_raychaudhuri_entail_qnec`, `dpi_qnec_forces_null_focusing`, and three sharp
   countermodels (`negative_entropy_density_flips_to_repulsion`,
   `infinite_entropy_capacity_decouples_gravity`, `quantum_casimir_negative_energy_allowed_by_qnec`).
-/

namespace GravityAttractionBridge

open scoped Matrix Kronecker BigOperators Topology
open Filter
open QuantumOperatorLayer
open QuantumMultiBody
open UmegakiDPI
open CausalFlowPhysics
open InevitableLaws

noncomputable section

/-! ## Section 1: Tripartite Strong Subadditivity from Umegaki DPI -/

/-- Partial trace over the third subsystem `C` on `A × (B × C)`. -/
def partialTraceC {A B C : Type*} [Fintype C]
    (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun ab ab' => ∑ c : C, M (ab.1, (ab.2, c)) (ab'.1, (ab'.2, c))

/-- Explicit CPTP Kraus channel realizing `partialTraceC` (`K_c = I_{AB} ⊗ ⟨c|`). -/
def traceCChannel (A B C : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] :
    KrausChannel C (A × (B × C)) (A × B) where
  kraus c := Matrix.of fun ab abc => if abc = (ab.1, (ab.2, c)) then (1 : ℂ) else 0
  tp := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single (a, b)]
      · by_cases h : a' = a ∧ b' = b ∧ c' = c
        · rcases h with ⟨rfl, rfl, rfl⟩; simp
        · have hne : ¬ (a = a' ∧ b = b' ∧ c = c') :=
            fun ⟨ha, hb, hc⟩ => h ⟨ha.symm, hb.symm, hc.symm⟩
          simp [h, hne]
      · intro ab _ hab
        rcases ab with ⟨a₀, b₀⟩
        have hne : ¬ (a = a₀ ∧ b = b₀) := fun ⟨ha, hb⟩ => hab (Prod.ext ha.symm hb.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ (a, b)) hmem
    · intro k _ hk
      refine Finset.sum_eq_zero fun ab _ => ?_
      have hne : ¬ (a = ab.1 ∧ b = ab.2 ∧ c = k) := fun ⟨_, _, hc⟩ => hk hc.symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ c) hmem

theorem traceCChannel_apply {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    (traceCChannel A B C).apply M = partialTraceC M := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [KrausChannel.apply, traceCChannel, partialTraceC, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (a', (b', c))]
  · rw [Finset.sum_eq_single (a, (b, c))]
    · simp
    · intro abc _ habc; simp [habc]
    · intro hmem; exact absurd (Finset.mem_univ (a, (b, c))) hmem
  · intro abc' _ habc'; simp [habc']
  · intro hmem; exact absurd (Finset.mem_univ (a', (b', c))) hmem

/-- Reduced density state `ρ_{AB}` obtained by tracing out `C` via `traceCChannel`. -/
def partialTraceC_density {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ : DensityState (A × (B × C))) : DensityState (A × B) :=
  (traceCChannel A B C).applyDensity ρ

theorem partialTraceC_density_mat {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ : DensityState (A × (B × C))) :
    (partialTraceC_density ρ).mat = partialTraceC ρ.mat :=
  traceCChannel_apply ρ.mat

theorem partialTraceB_partialTraceC_density {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ : DensityState (A × (B × C))) :
    partialTraceB_density (partialTraceC_density ρ) = partialTraceB_density ρ := by
  apply DensityState.ext
  ext a a'
  simp only [partialTraceB_density, partialTraceB, partialTraceC_density_mat, partialTraceC,
    Matrix.of_apply, Fintype.sum_prod_type]

theorem partialTraceA_partialTraceC_density {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ : DensityState (A × (B × C))) :
    partialTraceA_density (partialTraceC_density ρ) =
      partialTraceB_density (partialTraceA_density ρ) := by
  apply DensityState.ext
  ext b b'
  simp only [partialTraceA_density, partialTraceB_density, partialTraceA, partialTraceB,
    partialTraceC_density_mat, partialTraceC, Matrix.of_apply]
  exact Finset.sum_comm

theorem traceCChannel_apply_kronecker {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (σA : DensityState A) (σBC : DensityState (B × C)) :
    (traceCChannel A B C).applyDensity (DensityState.kronecker σA σBC) =
      DensityState.kronecker σA (partialTraceB_density σBC) := by
  apply DensityState.ext
  change (traceCChannel A B C).apply (σA.mat ⊗ₖ σBC.mat) = σA.mat ⊗ₖ partialTraceB σBC.mat
  rw [traceCChannel_apply]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTraceC, partialTraceB, Matrix.of_apply, Matrix.kronecker_apply]
  rw [← Finset.mul_sum]

/-- **Tripartite Quantum Mutual Information Monotonicity & Strong Subadditivity (`tripartite_ssa_from_umegaki_dpi`):**
Direct application of `UmegakiDPI.umegakiRelEnt_dpi_kraus` along `traceCChannel` to
`D(ρ_{ABC} ‖ ρ_A ⊗ ρ_{BC})` proves `I(A : B) ≤ I(A : BC)` and hence
`S(ABC) + S(B) ≤ S(AB) + S(BC)`. -/
theorem tripartite_ssa_from_umegaki_dpi {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ : DensityState (A × (B × C))) :
    quantumMutualInfo (partialTraceC_density ρ) ≤ quantumMutualInfo ρ ∧
      vonNeumannEnt ρ + vonNeumannEnt (partialTraceB_density (partialTraceA_density ρ)) ≤
        vonNeumannEnt (partialTraceC_density ρ) + vonNeumannEnt (partialTraceA_density ρ) := by
  have hdpi := umegakiRelEnt_dpi_kraus (traceCChannel A B C) ρ
    (DensityState.kronecker (partialTraceB_density ρ) (partialTraceA_density ρ))
    (bipartite_supportLe_marginals ρ)
  have hL :
      umegakiRelEnt ((traceCChannel A B C).applyDensity ρ)
        ((traceCChannel A B C).applyDensity
          (DensityState.kronecker (partialTraceB_density ρ) (partialTraceA_density ρ))) =
      quantumMutualInfo (partialTraceC_density ρ) := by
    rw [traceCChannel_apply_kronecker, ← partialTraceB_partialTraceC_density ρ,
      ← partialTraceA_partialTraceC_density ρ]
    rfl
  have hmi : quantumMutualInfo (partialTraceC_density ρ) ≤ quantumMutualInfo ρ := by
    rw [← hL]
    exact hdpi
  have hssa :
      vonNeumannEnt ρ + vonNeumannEnt (partialTraceB_density (partialTraceA_density ρ)) ≤
        vonNeumannEnt (partialTraceC_density ρ) + vonNeumannEnt (partialTraceA_density ρ) := by
    have h1 := hmi
    rw [quantumMutualInfo_eq_entropies (partialTraceC_density ρ),
      quantumMutualInfo_eq_entropies ρ, partialTraceB_partialTraceC_density ρ,
      partialTraceA_partialTraceC_density ρ] at h1
    linarith
  exact ⟨hmi, hssa⟩

/-- Product states saturate tripartite strong subadditivity with vanishing mutual information. -/
theorem tripartite_ssa_product_saturation {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρA : DensityState A) (ρB : DensityState B) (ρC : DensityState C) :
    let ρ := DensityState.kronecker ρA (DensityState.kronecker ρB ρC)
    quantumMutualInfo (partialTraceC_density ρ) = 0 ∧
      quantumMutualInfo ρ = 0 ∧
      vonNeumannEnt ρ + vonNeumannEnt (partialTraceB_density (partialTraceA_density ρ)) =
        vonNeumannEnt (partialTraceC_density ρ) + vonNeumannEnt (partialTraceA_density ρ) := by
  dsimp only
  let ρBC := DensityState.kronecker ρB ρC
  let ρ := DensityState.kronecker ρA ρBC
  have hMargBC : partialTraceA_density ρ = ρBC := partialTraceA_kronecker ρA ρBC
  have hMargB : partialTraceB_density ρBC = ρB := partialTraceB_kronecker ρB ρC
  have hMargAB : partialTraceC_density ρ = DensityState.kronecker ρA ρB := by
    change (traceCChannel A B C).applyDensity (DensityState.kronecker ρA ρBC) = _
    rw [traceCChannel_apply_kronecker, hMargB]
  have hMI_AB : quantumMutualInfo (partialTraceC_density ρ) = 0 := by
    rw [quantumMutualInfo_eq_entropies, partialTraceB_partialTraceC_density,
      partialTraceA_partialTraceC_density, hMargAB, hMargBC, hMargB, partialTraceB_kronecker,
      vonNeumannEnt_kronecker]
    ring
  have hMI_ABC : quantumMutualInfo ρ = 0 := by
    dsimp only [ρ, ρBC]
    rw [quantumMutualInfo_eq_entropies, partialTraceB_kronecker, partialTraceA_kronecker]
    simp only [vonNeumannEnt_kronecker]
    ring
  refine ⟨hMI_AB, hMI_ABC, ?_⟩
  rw [hMargAB, hMargBC, hMargB]
  dsimp only [ρ, ρBC]
  simp only [vonNeumannEnt_kronecker]
  ring

/-- Concrete 3-qubit witness matrix `ρ = (1/2) |000⟩⟨000| + (1/2) |101⟩⟨101|` exhibiting
strict SSA separation `S(ABC) + S(B) < S(AB) + S(BC)` and `I(A : B) < I(A : BC)`. -/
def threeQubitStrictSSAMat :
    Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  Matrix.diagonal fun x => ((if x = (0, (0, 0)) ∨ x = (1, (0, 1)) then (1 / 2 : ℝ) else 0 : ℝ) : ℂ)

theorem threeQubitStrictSSAMat_psd : IsPosSemidef threeQubitStrictSSAMat := by
  refine IsPosSemidef.diagonal (fun (x : Fin 2 × (Fin 2 × Fin 2)) => ?_)
  split_ifs <;> norm_num

/-- Concrete 3-qubit density state `(1/2) |000⟩⟨000| + (1/2) |101⟩⟨101|`. -/
def threeQubitStrictSSAState : DensityState (Fin 2 × (Fin 2 × Fin 2)) where
  mat := threeQubitStrictSSAMat
  psd := threeQubitStrictSSAMat_psd
  trace_one := by
    change (Matrix.diagonal fun (x : Fin 2 × (Fin 2 × Fin 2)) =>
      ((if x = (0, (0, 0)) ∨ x = (1, (0, 1)) then (1 / 2 : ℝ) else 0 : ℝ) : ℂ)).trace = 1
    rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

/-- Concrete 3-qubit witnesses: (1) `(1/2)|000⟩⟨000| + (1/2)|101⟩⟨101|` strictly separates
`S(ABC) + S(B) = log 2 < 2 * log 2 = S(AB) + S(BC)` and `I(A : B) = 0 < log 2 = I(A : BC)`,
and (2) `|0⟩⟨0| ⊗ |Φ⁺⟩⟨Φ⁺|` saturates SSA with entangled `BC` (`S(ABC) + S(B) = log 2`). -/
theorem tripartite_ssa_three_qubit_witness :
    (vonNeumannEnt threeQubitStrictSSAState +
        vonNeumannEnt (partialTraceB_density (partialTraceA_density threeQubitStrictSSAState)) <
      vonNeumannEnt (partialTraceC_density threeQubitStrictSSAState) +
        vonNeumannEnt (partialTraceA_density threeQubitStrictSSAState)) ∧
    (quantumMutualInfo (partialTraceC_density threeQubitStrictSSAState) <
      quantumMutualInfo threeQubitStrictSSAState) ∧
    (let ent := DensityState.kronecker CausalFlowPhysics.ket0State bellPhiPlus
     vonNeumannEnt ent + vonNeumannEnt (partialTraceB_density (partialTraceA_density ent)) =
       vonNeumannEnt (partialTraceC_density ent) + vonNeumannEnt (partialTraceA_density ent)) := by
  let w3 : SpectralWitness threeQubitStrictSSAState.mat :=
    { U := 1
      unitary := isUnitary_one
      eigs := fun x => if x = (0, (0, 0)) ∨ x = (1, (0, 1)) then (1 / 2 : ℝ) else 0
      decomp := by
        ext x y
        by_cases hxy : x = y
        · subst hxy
          simp [threeQubitStrictSSAState, threeQubitStrictSSAMat]
        · simp [threeQubitStrictSSAState, threeQubitStrictSSAMat, hxy] }
  have hS_ABC : vonNeumannEnt threeQubitStrictSSAState = Real.log 2 := by
    rw [vonNeumannEnt_spectral threeQubitStrictSSAState w3, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [w3, Prod.mk.injEq, Fin.isValue, zero_ne_one, false_and, and_false, or_self, ↓reduceIte,
      or_false, one_ne_zero, false_or, zero_mul, add_zero, zero_add]
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
    ring
  have hMargBC : partialTraceA_density threeQubitStrictSSAState =
      DensityState.kronecker CausalFlowPhysics.ket0State (DensityState.maxMixed (Fin 2)) := by
    apply DensityState.ext
    ext ⟨b, c⟩ ⟨b', c'⟩
    fin_cases b <;> fin_cases c <;> fin_cases b' <;> fin_cases c' <;>
      norm_num [partialTraceA_density, partialTraceA, threeQubitStrictSSAState,
        threeQubitStrictSSAMat, DensityState.kronecker, CausalFlowPhysics.ket0State, DensityState.pure,
        CausalFlowPhysics.ket0, DensityState.maxMixed, Matrix.kronecker_apply, Fin.sum_univ_two]
  have hMargAB : partialTraceC_density threeQubitStrictSSAState =
      DensityState.kronecker (DensityState.maxMixed (Fin 2)) CausalFlowPhysics.ket0State := by
    apply DensityState.ext
    ext ⟨a, b⟩ ⟨a', b'⟩
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      norm_num [partialTraceC_density_mat, partialTraceC, threeQubitStrictSSAState,
        threeQubitStrictSSAMat, DensityState.kronecker, CausalFlowPhysics.ket0State, DensityState.pure,
        CausalFlowPhysics.ket0, DensityState.maxMixed, Matrix.kronecker_apply, Fin.sum_univ_two]
  have hS_BC : vonNeumannEnt (partialTraceA_density threeQubitStrictSSAState) = Real.log 2 := by
    rw [hMargBC, vonNeumannEnt_kronecker, CausalFlowPhysics.ket0State, vonNeumannEnt_pure,
      vonNeumannEnt_maxMixed]
    norm_num
  have hS_AB : vonNeumannEnt (partialTraceC_density threeQubitStrictSSAState) = Real.log 2 := by
    rw [hMargAB, vonNeumannEnt_kronecker, CausalFlowPhysics.ket0State, vonNeumannEnt_pure,
      vonNeumannEnt_maxMixed]
    norm_num
  have hS_B : vonNeumannEnt (partialTraceB_density (partialTraceA_density threeQubitStrictSSAState)) = 0 := by
    rw [hMargBC, partialTraceB_kronecker, CausalFlowPhysics.ket0State, vonNeumannEnt_pure]
  have hS_A : vonNeumannEnt (partialTraceB_density threeQubitStrictSSAState) = Real.log 2 := by
    rw [← partialTraceB_partialTraceC_density, hMargAB, partialTraceB_kronecker, vonNeumannEnt_maxMixed]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [quantumMutualInfo_eq_entropies (partialTraceC_density threeQubitStrictSSAState),
      quantumMutualInfo_eq_entropies threeQubitStrictSSAState,
      partialTraceB_partialTraceC_density, partialTraceA_partialTraceC_density]
    linarith
  · dsimp only
    let ent := DensityState.kronecker CausalFlowPhysics.ket0State bellPhiPlus
    have hEntBC : partialTraceA_density ent = bellPhiPlus :=
      partialTraceA_kronecker CausalFlowPhysics.ket0State bellPhiPlus
    have hEntB : partialTraceB_density (partialTraceA_density ent) = DensityState.maxMixed (Fin 2) := by
      rw [hEntBC, bellPhiPlus_marginalS_eq_maxMixed]
    have hEntAB : partialTraceC_density ent =
        DensityState.kronecker CausalFlowPhysics.ket0State (DensityState.maxMixed (Fin 2)) := by
      change (traceCChannel (Fin 2) (Fin 2) (Fin 2)).applyDensity
        (DensityState.kronecker CausalFlowPhysics.ket0State bellPhiPlus) = _
      rw [traceCChannel_apply_kronecker, bellPhiPlus_marginalS_eq_maxMixed]
    have hBellPure : vonNeumannEnt bellPhiPlus = 0 := by
      have hU := bellDisentangleU_maps_bellPhiPlus_to_ket00
      have hInv := vonNeumannEnt_unitary_invariant bellDisentangleU bellDisentangleU_isUnitary bellPhiPlus
      rw [hU, ket00State, vonNeumannEnt_kronecker, CausalFlowPhysics.ket0State, vonNeumannEnt_pure] at hInv
      linarith
    rw [hEntB, hEntBC, hEntAB]
    simp only [vonNeumannEnt_kronecker]
    rw [hBellPure, CausalFlowPhysics.ket0State, vonNeumannEnt_pure, vonNeumannEnt_maxMixed]
    norm_num

/-! ## Section 2: Discrete Non-Negative Edge-Capacity Cut Submodularity & Min-Cut SSA -/

/-- Cut capacity of vertex subset `A` under directed/undirected edge capacities `cap : V → V → ℝ`. -/
def cutCap {V : Type*} [Fintype V] [DecidableEq V] (cap : V → V → ℝ) (A : Finset V) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ Finset.univ \ A, cap u v

theorem cutCap_eq_indicator_sum {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (A : Finset V) :
    cutCap cap A = ∑ u : V, ∑ v : V, (if u ∈ A ∧ v ∉ A then cap u v else 0) := by
  unfold cutCap
  calc
    ∑ u ∈ A, ∑ v ∈ Finset.univ \ A, cap u v
        = ∑ u ∈ A, ∑ v : V, (if v ∉ A then cap u v else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    _ = ∑ u : V, if u ∈ A then ∑ v : V, (if v ∉ A then cap u v else 0) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp
    _ = ∑ u : V, ∑ v : V, (if u ∈ A ∧ v ∉ A then cap u v else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ A
      · simp [hu]
      · simp [hu]

/-- **Discrete Cut Submodularity:**
For any non-negative edge capacity `cap : V → V → ℝ`,
`cutCap cap (A ∪ B) + cutCap cap (A ∩ B) ≤ cutCap cap A + cutCap cap B`. -/
theorem cutCap_submodular {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (hcap : ∀ u v, 0 ≤ cap u v) (A B : Finset V) :
    cutCap cap (A ∪ B) + cutCap cap (A ∩ B) ≤ cutCap cap A + cutCap cap B := by
  rw [cutCap_eq_indicator_sum, cutCap_eq_indicator_sum,
    cutCap_eq_indicator_sum, cutCap_eq_indicator_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hc := hcap u v
  by_cases hua : u ∈ A <;> by_cases hub : u ∈ B <;>
    by_cases hva : v ∈ A <;> by_cases hvb : v ∈ B <;>
    simp [hua, hub, hva, hvb] <;> linarith

/-- Finite collection of bulk cuts homologous to boundary region `R ⊆ bdry` (`cut ∩ bdry = R`). -/
def homologousCuts {V : Type*} [Fintype V] [DecidableEq V] (bdry R : Finset V) :
    Finset (Finset V) :=
  Finset.univ.filter fun cut => cut ∩ bdry = R

theorem homologousCuts_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {bdry R : Finset V} (hR : R ⊆ bdry) : (homologousCuts bdry R).Nonempty :=
  ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ R, Finset.inter_eq_left.mpr hR⟩⟩

/-- Minimal cut capacity among all bulk cuts `cut` with `cut ∩ bdry = R`. -/
def minCut {V : Type*} [Fintype V] [DecidableEq V] (cap : V → V → ℝ)
    (bdry R : Finset V) (hR : R ⊆ bdry) : ℝ :=
  ((homologousCuts bdry R).image (cutCap cap)).min'
    ((homologousCuts_nonempty hR).image (cutCap cap))

theorem minCut_le_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) {bdry R cut : Finset V} (hR : R ⊆ bdry) (hcut : cut ∩ bdry = R) :
    minCut cap bdry R hR ≤ cutCap cap cut := by
  unfold minCut
  refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨cut, ?_, rfl⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ cut, hcut⟩

theorem exists_minCut_witness {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) {bdry R : Finset V} (hR : R ⊆ bdry) :
    ∃ cut : Finset V, cut ∩ bdry = R ∧ cutCap cap cut = minCut cap bdry R hR := by
  unfold minCut
  have hmem := Finset.min'_mem ((homologousCuts bdry R).image (cutCap cap))
    ((homologousCuts_nonempty hR).image (cutCap cap))
  obtain ⟨cut, hcut, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨cut, (Finset.mem_filter.mp hcut).2, hEq⟩

/-- **Minimal-Cut Strong Subadditivity (`mincut_submodular_ssa`):**
For boundary regions `A, B, C ⊆ bdry` with `Disjoint A C` and non-negative edge capacities `cap`,
`minCut(ABC) + minCut(B) ≤ minCut(AB) + minCut(BC)`. -/
theorem mincut_submodular_ssa {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (hcap : ∀ u v, 0 ≤ cap u v)
    (bdry A B C : Finset V)
    (hA : A ⊆ bdry) (hB : B ⊆ bdry) (hC : C ⊆ bdry)
    (hAC_disj : Disjoint A C) :
    have hAB : A ∪ B ⊆ bdry := Finset.union_subset hA hB
    have hBC : B ∪ C ⊆ bdry := Finset.union_subset hB hC
    have hABC : A ∪ B ∪ C ⊆ bdry := Finset.union_subset hAB hC
    minCut cap bdry (A ∪ B ∪ C) hABC + minCut cap bdry B hB ≤
      minCut cap bdry (A ∪ B) hAB + minCut cap bdry (B ∪ C) hBC := by
  have hAB : A ∪ B ⊆ bdry := Finset.union_subset hA hB
  have hBC : B ∪ C ⊆ bdry := Finset.union_subset hB hC
  have hABC : A ∪ B ∪ C ⊆ bdry := Finset.union_subset hAB hC
  obtain ⟨cut₁, hcut₁_hom, hcut₁_min⟩ := exists_minCut_witness cap hAB
  obtain ⟨cut₂, hcut₂_hom, hcut₂_min⟩ := exists_minCut_witness cap hBC
  have hUnion : (cut₁ ∪ cut₂) ∩ bdry = A ∪ B ∪ C := by
    rw [Finset.union_inter_distrib_right, hcut₁_hom, hcut₂_hom]
    ext x
    simp only [Finset.mem_union]
    tauto
  have hInter : (cut₁ ∩ cut₂) ∩ bdry = B := by
    ext x
    have h1 := Finset.ext_iff.mp hcut₁_hom x
    have h2 := Finset.ext_iff.mp hcut₂_hom x
    simp only [Finset.mem_inter, Finset.mem_union] at h1 h2 ⊢
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hxb⟩
      rcases h1.mp ⟨hx1, hxb⟩ with hxA | hxB
      · rcases h2.mp ⟨hx2, hxb⟩ with hxB | hxC
        · exact hxB
        · exfalso; exact Finset.disjoint_left.mp hAC_disj hxA hxC
      · exact hxB
    · intro hxB
      have ⟨hx1, hxb⟩ := h1.mpr (Or.inr hxB)
      have ⟨hx2, _⟩ := h2.mpr (Or.inl hxB)
      exact ⟨⟨hx1, hx2⟩, hxb⟩
  have hMinABC := minCut_le_of_mem cap hABC hUnion
  have hMinB := minCut_le_of_mem cap hB hInter
  have hSub := cutCap_submodular cap hcap cut₁ cut₂
  linarith

/-! ## Section 3: QFC ↔ QNEC, Gravitational Focusing & Sharp Countermodels -/

/-- **QFC + Raychaudhuri Entail QNEC (`qfc_and_raychaudhuri_entail_qnec`):**
Using `G = horizonNewtonConstant hbar η_S = 1 / (4 * hbar * η_S)`, if null Raychaudhuri gives
`A_dd = -A * (σSq + Rkk)` (locally stationary cut `θ = 0`) with Einstein null projection
`Rkk = 8 * π * G * Tkk`, then QFC (`η_S * A_dd + S_out_dd ≤ 0`) implies QNEC up to shear
(and exact QNEC `(hbar / (2 * π * A)) * S_out_dd ≤ Tkk` when `σSq = 0`). -/
theorem qfc_and_raychaudhuri_entail_qnec
    {hbar η_S A σSq Rkk Tkk A_dd S_out_dd : ℝ}
    (hhbar : 0 < hbar) (hη : 0 < η_S) (hA : 0 < A)
    (hEin : Rkk = 8 * Real.pi * horizonNewtonConstant hbar η_S * Tkk)
    (hRay : A_dd = -A * (σSq + Rkk))
    (hQFC : η_S * A_dd + S_out_dd ≤ 0) :
    (hbar / (2 * Real.pi * A)) * S_out_dd ≤ Tkk + (hbar * η_S / (2 * Real.pi)) * σSq ∧
    (σSq = 0 → (hbar / (2 * Real.pi * A)) * S_out_dd ≤ Tkk) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hTerm : η_S * A_dd = -η_S * A * σSq - (2 * Real.pi * A / hbar) * Tkk := by
    rw [hRay, hEin, horizonNewtonConstant]
    field_simp [hhbar.ne', hη.ne', hpi.ne', hA.ne']
    ring
  have hIneq : S_out_dd ≤ η_S * A * σSq + (2 * Real.pi * A / hbar) * Tkk := by
    linarith
  have hScale : 0 < hbar / (2 * Real.pi * A) := by positivity
  have hQNEC : (hbar / (2 * Real.pi * A)) * S_out_dd ≤
      Tkk + (hbar * η_S / (2 * Real.pi)) * σSq := by
    have hmul := mul_le_mul_of_nonneg_left hIneq hScale.le
    have hR : (hbar / (2 * Real.pi * A)) * (η_S * A * σSq + (2 * Real.pi * A / hbar) * Tkk) =
        Tkk + (hbar * η_S / (2 * Real.pi)) * σSq := by
      field_simp [hhbar.ne', hpi.ne', hA.ne']
      ring
    linarith
  refine ⟨hQNEC, fun hσ0 => ?_⟩
  rw [hσ0, mul_zero, add_zero] at hQNEC
  exact hQNEC

/-- **DPI + QNEC Force Null Gravitational Focusing (`dpi_qnec_forces_null_focusing`):**
When `η_S > 0`, `hbar > 0`, `A > 0`, `G = horizonNewtonConstant hbar η_S`, QNEC holds, and
quantum mutual-information / DPI monotonicity supplies `0 ≤ S_out_dd`, we get
`0 ≤ Tkk`, `0 ≤ Rkk`, and `A'' = -A * (σSq + Rkk) ≤ 0` for all `0 ≤ σSq`. -/
theorem dpi_qnec_forces_null_focusing
    {hbar η_S A Rkk Tkk S_out_dd : ℝ}
    (hhbar : 0 < hbar) (hη : 0 < η_S) (hA : 0 < A)
    (hEin : Rkk = 8 * Real.pi * horizonNewtonConstant hbar η_S * Tkk)
    (hQNEC : (hbar / (2 * Real.pi * A)) * S_out_dd ≤ Tkk)
    (hDPI : 0 ≤ S_out_dd) :
    0 ≤ Tkk ∧ 0 ≤ Rkk ∧ (∀ σSq : ℝ, 0 ≤ σSq → -A * (σSq + Rkk) ≤ 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hCoeff : 0 ≤ hbar / (2 * Real.pi * A) := by positivity
  have hT : 0 ≤ Tkk := le_trans (mul_nonneg hCoeff hDPI) hQNEC
  have hG : 0 < horizonNewtonConstant hbar η_S := by
    unfold horizonNewtonConstant
    positivity
  have hR : 0 ≤ Rkk := by
    rw [hEin]
    positivity
  refine ⟨hT, hR, fun σSq hσ => ?_⟩
  nlinarith

/-- **Countermodel 1 (`negative_entropy_density_flips_to_repulsion`):**
If horizon entropy-area density `η_S < 0` flips sign, then `G = horizonNewtonConstant hbar η_S < 0`,
so positive matter energy `Tkk > 0` yields `Rkk < 0` and repulsive defocusing `0 < -A * Rkk`. -/
theorem negative_entropy_density_flips_to_repulsion
    {hbar η_S A Tkk : ℝ} (hhbar : 0 < hbar) (hη_neg : η_S < 0) (hA : 0 < A) (hT : 0 < Tkk) :
    let G := horizonNewtonConstant hbar η_S
    let Rkk := 8 * Real.pi * G * Tkk
    G < 0 ∧ Rkk < 0 ∧ 0 < -A * Rkk := by
  dsimp only
  have hDen : 4 * hbar * η_S < 0 := by nlinarith
  have hG : horizonNewtonConstant hbar η_S < 0 := by
    unfold horizonNewtonConstant
    exact div_neg_of_pos_of_neg one_pos hDen
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR : 8 * Real.pi * horizonNewtonConstant hbar η_S * Tkk < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hG) hT
  have hRep : 0 < -A * (8 * Real.pi * horizonNewtonConstant hbar η_S * Tkk) := by
    rw [neg_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hA hR)
  exact ⟨hG, hR, hRep⟩

/-- **Countermodel 2 (`infinite_entropy_capacity_decouples_gravity`):**
As area entropy capacity `η_S → +∞`, `G = horizonNewtonConstant hbar η_S → 0` and
curvature response `Rkk = 8 * π * G * Tkk → 0`, decoupling gravity from matter. -/
theorem infinite_entropy_capacity_decouples_gravity
    {hbar : ℝ} (hhbar : 0 < hbar) (Tkk : ℝ) :
    Filter.Tendsto (fun η_S => horizonNewtonConstant hbar η_S) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun η_S => 8 * Real.pi * horizonNewtonConstant hbar η_S * Tkk)
      Filter.atTop (𝓝 0) := by
  have hG : Filter.Tendsto (fun η_S => horizonNewtonConstant hbar η_S) Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto (fun η_S => (4 * hbar) * η_S) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
    have hinv : Filter.Tendsto (fun η_S => ((4 * hbar) * η_S)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hmul
    refine hinv.congr fun η_S => ?_
    unfold horizonNewtonConstant
    rw [one_div, mul_assoc]
  refine ⟨hG, ?_⟩
  have hScale : Filter.Tendsto (fun η_S => (8 * Real.pi * Tkk) * horizonNewtonConstant hbar η_S)
      Filter.atTop (𝓝 ((8 * Real.pi * Tkk) * 0)) :=
    hG.const_mul (8 * Real.pi * Tkk)
  rw [mul_zero] at hScale
  refine hScale.congr fun η_S => by ring

/-- **Countermodel 3 (`quantum_casimir_negative_energy_allowed_by_qnec`):**
Unlike the classical Null Energy Condition, QNEC allows negative energy density `Tkk < 0`
(Casimir-style state with `S_out_dd < 0`), yielding repulsive area defocusing `0 < -A * Rkk`
while still satisfying both QNEC and QFC (`η_S * (-A * Rkk) + S_out_dd ≤ 0`). -/
theorem quantum_casimir_negative_energy_allowed_by_qnec
    {hbar η_S A : ℝ} (hhbar : 0 < hbar) (hη : 0 < η_S) (hA : 0 < A) :
    ∃ Tkk S_out_dd : ℝ,
      Tkk < 0 ∧
      S_out_dd < 0 ∧
      (hbar / (2 * Real.pi * A)) * S_out_dd ≤ Tkk ∧
      η_S * (-A * (8 * Real.pi * horizonNewtonConstant hbar η_S * Tkk)) + S_out_dd ≤ 0 ∧
      0 < -A * (8 * Real.pi * horizonNewtonConstant hbar η_S * Tkk) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨-1, -(2 * Real.pi * A / hbar), by norm_num, neg_neg_of_pos (by positivity), ?_, ?_, ?_⟩
  · have hEq : (hbar / (2 * Real.pi * A)) * (-(2 * Real.pi * A / hbar)) = -1 := by
      field_simp [hhbar.ne', hpi.ne', hA.ne']
    linarith
  · have hEq : η_S * (-A * (8 * Real.pi * horizonNewtonConstant hbar η_S * (-1))) +
        -(2 * Real.pi * A / hbar) = 0 := by
      unfold horizonNewtonConstant
      field_simp [hhbar.ne', hη.ne', hpi.ne', hA.ne']
      ring
    linarith
  · have hG : 0 < horizonNewtonConstant hbar η_S := by
      unfold horizonNewtonConstant
      positivity
    have hpos : 0 < A * (8 * Real.pi * horizonNewtonConstant hbar η_S) := by positivity
    linarith

end

end GravityAttractionBridge
