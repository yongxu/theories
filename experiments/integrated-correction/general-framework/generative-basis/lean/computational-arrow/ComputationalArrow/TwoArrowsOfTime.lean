import CausalFlowPhysics.InternalEntropyProduction
import CausalFlowPhysics.DecoherenceAndClassicality
import QuantumOperatorLayer.QuantumL3
import Becoming.Kernel.FiniteCounting
import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin

/-!
# The Two Arrows of Time: Independence of Thermodynamic Entropy Production and Reversible Circuit Complexity (`ComputationalArrow.TwoArrowsOfTime`)

Module 4 of `ComputationalArrow` (Row `CB2`, Layer `L2/L3`, standard 3 axioms only, zero
`UniversalKernel` imports). Proves the exact mathematical independence of the **First Arrow of
Time** (thermodynamic local entropy production `Σ ≥ 0` in `CausalFlowPhysics`) and the **Second
Arrow of Time** (computational scrambling / reversible unitary circuit complexity in closed
lossless unitary dynamics):

1. **Permutation Unitary Embedding & Exact Zero Thermodynamic Entropy Production
   (`permMat`, `permMat_isUnitary`, `permMat_mul`, `permMat_one`, `permMat_injective`,
   `closed_permUnitary_preserves_entropy`, `closed_permUnitary_zero_localEntropyProduction`):**
   - Embeds `Equiv.Perm n` faithfully as a group homomorphism into finite-dimensional unitary
     matrices `Matrix n n ℂ`.
   - Routes directly through `CausalFlowPhysics.vonNeumannEnt_unitary_invariant`,
     `QuantumMultiBody.unitary_preserves_baseDist`, and
     `CausalFlowPhysics.exact_quantum_entropy_production` /
     `exact_quantum_entropy_production_eq_zero_iff` to show that every permutation unitary
     preserves von Neumann entropy (`ΔS = 0`), trace distance, and produces strictly zero
     bipartite thermodynamic entropy production (`Σ = 0`, `I(S':E') = 0`) when decoupled from
     an arbitrary environment bath `ω`.
2. **Reversible Circuit Complexity & Shannon Gate-Ball Counting Lower Bound
   (`GateBasis`, `evalCircuit`, `HasCircuitComplexityLe`, `hasCircuitComplexityLe_inv_iff`,
   `reachablePerms`, `mem_reachablePerms_iff`, `reachablePerms_card_le`,
   `permUnitary_list_counting_lower_bound`, `zero_entropy_unitary_exceeds_circuit_bound`,
   `most_zero_entropy_permutations_high_complexity`, `concrete_fin8_zero_entropy_high_complexity`,
   `qubits_poly_circuit_beaten_by_zero_entropy_unitaries`):**
   - Formalizes finite reversible circuits over arbitrary finite gate alphabets `ι`, proves
     exact forward/inverse complexity symmetry (`hasCircuitComplexityLe_inv_iff`), and bounds
     the exact `T`-gate reachable ball by `(Fintype.card ι + 1) ^ T`.
   - Joins directly to `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`
     (Core Kernel I) to prove that whenever `(Fintype.card ι + 1) ^ T < (Fintype.card n).factorial`,
     there exist zero-entropy permutation unitaries whose forward and inverse circuit complexities
     both strictly exceed `T`, that overwhelming fractions of zero-entropy permutations are
     high-complexity, and that on `k`-qubit systems (`Fin (2 ^ k)`) zero-entropy reversible
     unitaries eventually beat every polynomial circuit-size and gate-alphabet bound.
3. **Exact Independence of the Two Arrows of Time (`positive_entropy_production_in_single_gate`,
   `swapPerm_single_gate_positive_entropy_production`, `two_arrows_independent`,
   `two_arrows_independent_witnesses`):**
   - **Direction 1 (Thermodynamic Arrow in 1 Elementary Gate):** Directly invokes
     `CausalFlowPhysics.cz_einselection_entropy_and_classicality` (`czUnitary`, `Σ = I = log 2 > 0`)
     AND exhibits a 1-gate classical permutation (`swapPerm`, circuit complexity `1`) with
     `Σ = log 2 > 0`.
   - **Direction 2 (Computational Arrow at Zero Thermodynamic Entropy Production):** Combines
     Shannon reversible circuit lower bounds with exact `ΔS = 0` and `Σ = 0`, instantiated both
     parametrically and concretely on `Fin 8` (`3 ^ 9 = 19683 < 40320 = 8!`).
4. **Key-Blind Unitary Scrambling Marginal vs. Global Reversibility (`keyBlindOutput`,
   `keyBlindChannel`, `keyed_unitary_globally_reversible`, `keyControlledUnitary`,
   `keyControlledUnitary_marginals`, `pauliOTP`, `pauli_otp_twirl_eq_maxMixed`,
   `pauli_otp_globally_pure_locally_maxMixed`, `pauli_otp_stinespring_entropy_production`):**
   - Models uniform key-averaged unitary scrambling both directly via `DensityState.mix`, as a
     CPTP `KrausChannel`, and as the Stinespring local marginal of a key-controlled global unitary.
   - Proves the exact 1-qubit Pauli one-time pad twirl (`{I, X, Y, Z}`): every individual key
     branch is pure (`S = 0`), trace-distance preserving, and 1-step invertible by `(U k)ᴴ`, yet
     averaging uniformly over the unknown key produces `DensityState.maxMixed (Fin 2)` with
     `S = Real.log 2 > 0` and exact Reeb–Wolf local entropy production `Σ = I(S':K') = Real.log 2`.

All declarations are named and non-private, avoid `lemma`/`class`/`instance`/`opaque`/
`partial`/`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, import zero `UniversalKernel`
modules, and depend only on Lean's three standard axioms.
-/

namespace ComputationalArrow

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer
open QuantumMultiBody
open OperationalSpace
open OperationalSpace.Models.QuantumL3
open CausalFlowPhysics
open UmegakiDPI
open LayerJoins

/-! ## Section 1: Permutation Unitary Embedding & Exact Zero Thermodynamic Entropy Production -/

/-- Permutation matrix `P_σ` sending basis vector `|j⟩` to `|σ j⟩`: entry `(i, j)` is `1` if
`i = σ j` and `0` otherwise. -/
def permMat {n : Type*} [DecidableEq n] (σ : Equiv.Perm n) : Matrix n n ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

/-- The identity permutation embeds as the identity matrix. -/
theorem permMat_one {n : Type*} [DecidableEq n] :
    permMat (1 : Equiv.Perm n) = (1 : Matrix n n ℂ) := by
  ext i j
  simp [permMat, Matrix.one_apply]

/-- Group homomorphism law: `permMat (σ * τ) = permMat σ * permMat τ`. -/
theorem permMat_mul {n : Type*} [Fintype n] [DecidableEq n] (σ τ : Equiv.Perm n) :
    permMat (σ * τ) = permMat σ * permMat τ := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp
  · intro k _ hne
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (τ j)) hmem

/-- Adjoint of a permutation matrix equals the permutation matrix of the inverse permutation. -/
theorem permMat_conjTranspose {n : Type*} [DecidableEq n] (σ : Equiv.Perm n) :
    (permMat σ)ᴴ = permMat σ⁻¹ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permMat, Matrix.of_apply]
  by_cases h : j = σ i
  · have hinv : i = σ⁻¹ j := (Equiv.eq_symm_apply σ).mpr h.symm
    rw [if_pos h, if_pos hinv, star_one]
  · have hinv : i ≠ σ⁻¹ j := fun heq => h ((Equiv.eq_symm_apply σ).mp heq).symm
    rw [if_neg h, if_neg hinv, star_zero]

/-- Every finite permutation embeds as an exact unitary matrix (`P_σᴴ P_σ = 1 ∧ P_σ P_σᴴ = 1`). -/
theorem permMat_isUnitary {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    IsUnitary (permMat σ) := by
  constructor
  · rw [permMat_conjTranspose, ← permMat_mul, inv_mul_cancel, permMat_one]
  · rw [permMat_conjTranspose, ← permMat_mul, mul_inv_cancel, permMat_one]

/-- Distinct permutations embed as distinct unitary matrices. -/
theorem permMat_injective {n : Type*} [DecidableEq n] {σ τ : Equiv.Perm n}
    (h : permMat σ = permMat τ) : σ = τ := by
  ext j
  have hij := congrFun (congrFun h (σ j)) j
  simp only [permMat, Matrix.of_apply, ↓reduceIte] at hij
  by_contra hne
  rw [if_neg hne] at hij
  exact one_ne_zero hij

/-- Single-Kraus unitary quantum channel realizing the classical reversible permutation `σ`. -/
def permUnitaryChannel {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    KrausChannel (Fin 1) n n :=
  unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1

/-- **Closed Permutation Unitary Preserves Von Neumann Entropy (`closed_permUnitary_preserves_entropy`):**
Every classical reversible permutation unitary preserves von Neumann entropy identically (`ΔS = 0`)
on every finite-dimensional quantum state, via `CausalFlowPhysics.vonNeumannEnt_unitary_invariant`. -/
theorem closed_permUnitary_preserves_entropy {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (ρ : DensityState n) :
    vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
      vonNeumannEnt ρ :=
  vonNeumannEnt_unitary_invariant (permMat σ) (permMat_isUnitary σ) ρ

/-- Every permutation unitary preserves quantum trace distance identically (`unitary_preserves_baseDist`). -/
theorem closed_permUnitary_preserves_traceDist {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (ρ τ : DensityState n) :
    traceDist ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ)
        ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity τ) =
      traceDist ρ τ :=
  (unitary_preserves_baseDist (permMat σ) (permMat_isUnitary σ) ρ τ).2

/-- Tensoring a permutation unitary on `n` with the identity on an environment `e` is unitary. -/
theorem permMat_kronecker_one_isUnitary {n e : Type*} [Fintype n] [DecidableEq n]
    [Fintype e] [DecidableEq e] (σ : Equiv.Perm n) :
    IsUnitary (permMat σ ⊗ₖ (1 : Matrix e e ℂ)) := by
  constructor
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      (permMat_isUnitary σ).1, Matrix.one_mul, Matrix.one_kronecker_one]
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      (permMat_isUnitary σ).2, Matrix.one_mul, Matrix.one_kronecker_one]

/-- Decoupled bipartite evolution `(P_σ ⊗ I_E)(ρ ⊗ ω)(P_σ ⊗ I_E)ᴴ = (P_σ ρ P_σᴴ) ⊗ ω`. -/
theorem permMat_kronecker_one_applyDensity {n e : Type*} [Fintype n] [DecidableEq n]
    [Fintype e] [DecidableEq e] (σ : Equiv.Perm n) (ρ : DensityState n) (ω : DensityState e) :
    (unitaryKrausChannel (permMat σ ⊗ₖ (1 : Matrix e e ℂ))
      (permMat_kronecker_one_isUnitary (e := e) σ).1).applyDensity (DensityState.kronecker ρ ω) =
      DensityState.kronecker
        ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) ω := by
  apply DensityState.ext
  change (unitaryKrausChannel (permMat σ ⊗ₖ (1 : Matrix e e ℂ))
      (permMat_kronecker_one_isUnitary (e := e) σ).1).apply (ρ.mat ⊗ₖ ω.mat) =
    ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).apply ρ.mat) ⊗ₖ ω.mat
  rw [unitaryKrausChannel_apply_eq, unitaryKrausChannel_apply_eq, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- **Exact Zero Thermodynamic Entropy Production for Arbitrary Reversible Permutations
(`closed_permUnitary_zero_localEntropyProduction`):**
Embedding any classical reversible permutation `σ` as `permMat σ ⊗ₖ 1` decoupled from an arbitrary
environment bath `ω` yields exact zero local Reeb–Wolf entropy production (`Σ = 0`), zero leaked
mutual information (`I(S':E') = 0`), and unchanged bath state (`ρ'_E = ω`), routed directly through
`CausalFlowPhysics.exact_quantum_entropy_production_eq_zero_iff`. -/
theorem closed_permUnitary_zero_localEntropyProduction {n e : Type*}
    [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]
    (σ : Equiv.Perm n) (ρ : DensityState n) (ω : DensityState e) :
    let U := permMat σ ⊗ₖ (1 : Matrix e e ℂ)
    let hU := permMat_kronecker_one_isUnitary (e := e) σ
    let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    ρ'S = (unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ ∧
    ρ'E = ω ∧
    quantumMutualInfo ρ' = 0 ∧
    localEntropyProduction ρ ρ'S ρ'E ω = 0 := by
  dsimp only
  let U := permMat σ ⊗ₖ (1 : Matrix e e ℂ)
  let hU := permMat_kronecker_one_isUnitary (e := e) σ
  let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
  let ρ'S := partialTraceB_density ρ'
  let ρ'E := partialTraceA_density ρ'
  have hprod : ρ' = DensityState.kronecker
      ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) ω :=
    permMat_kronecker_one_applyDensity σ ρ ω
  have hS : ρ'S = (unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ := by
    change partialTraceB_density ρ' = _
    rw [hprod, partialTraceB_kronecker]
  have hE : ρ'E = ω := by
    change partialTraceA_density ρ' = _
    rw [hprod, partialTraceA_kronecker]
  have hsupp : SupportLe ρ'E.mat ω.mat := by
    rw [hE]
    exact supportLe_self ω.mat
  have hρ'_eq : ρ' = DensityState.kronecker ρ'S ω := by
    rw [hS]
    exact hprod
  have hSigma : localEntropyProduction ρ ρ'S ρ'E ω = 0 :=
    (exact_quantum_entropy_production_eq_zero_iff U hU ρ ω hsupp).mpr hρ'_eq
  have hDecomp := (exact_quantum_entropy_production U hU ρ ω hsupp).2.1
  have hMI : quantumMutualInfo ρ' = 0 := by
    change localEntropyProduction ρ ρ'S ρ'E ω = quantumMutualInfo ρ' + umegakiRelEnt ρ'E ω at hDecomp
    rw [hSigma, hE, umegakiRelEnt_self, add_zero] at hDecomp
    exact hDecomp.symm
  exact ⟨hS, hE, hMI, hSigma⟩

/-! ## Section 2: Reversible Circuit Complexity & Shannon Gate-Ball Counting Lower Bound -/

/-- Abstract finite reversible gate alphabet `ι` acting on carrier `n` via permutations. -/
structure GateBasis (ι : Type*) [Fintype ι] (n : Type*) where
  gate : ι → Equiv.Perm n

/-- Inverse gate basis obtained by replacing each elementary gate with its group inverse. -/
def GateBasis.inv {ι n : Type*} [Fintype ι] (G : GateBasis ι n) : GateBasis ι n where
  gate g := (G.gate g)⁻¹

/-- Evaluate a reversible circuit (list of gate indices) as a composition of permutations in
`Equiv.Perm n`. -/
def evalCircuit {ι n : Type*} (gate : ι → Equiv.Perm n) : List ι → Equiv.Perm n
  | [] => 1
  | g :: gs => gate g * evalCircuit gate gs

theorem evalCircuit_nil {ι n : Type*} (gate : ι → Equiv.Perm n) :
    evalCircuit gate [] = 1 :=
  rfl

theorem evalCircuit_cons {ι n : Type*} (gate : ι → Equiv.Perm n) (g : ι) (gs : List ι) :
    evalCircuit gate (g :: gs) = gate g * evalCircuit gate gs :=
  rfl

theorem evalCircuit_append {ι n : Type*} (gate : ι → Equiv.Perm n) (c₁ c₂ : List ι) :
    evalCircuit gate (c₁ ++ c₂) = evalCircuit gate c₁ * evalCircuit gate c₂ := by
  induction c₁ with
  | nil => simp [evalCircuit]
  | cons g gs ih =>
    simp only [List.cons_append, evalCircuit, ih, mul_assoc]

/-- Reversing a circuit and inverting each gate evaluates to the exact inverse permutation. -/
theorem evalCircuit_reverse_inv {ι n : Type*} (gate : ι → Equiv.Perm n) (c : List ι) :
    evalCircuit (fun g => (gate g)⁻¹) c.reverse = (evalCircuit gate c)⁻¹ := by
  induction c with
  | nil => simp [evalCircuit]
  | cons g gs ih =>
    rw [List.reverse_cons, evalCircuit_append, ih, evalCircuit_cons, evalCircuit_cons,
      evalCircuit_nil, mul_one, mul_inv_rev]

theorem permMat_evalCircuit_cons {ι n : Type*} [Fintype n] [DecidableEq n]
    (gate : ι → Equiv.Perm n) (g : ι) (gs : List ι) :
    permMat (evalCircuit gate (g :: gs)) = permMat (gate g) * permMat (evalCircuit gate gs) :=
  permMat_mul (gate g) (evalCircuit gate gs)

/-- Predicate asserting that permutation `σ` is realizable by a circuit over `gate` of length
at most `T`. -/
def HasCircuitComplexityLe {ι n : Type*} (gate : ι → Equiv.Perm n) (T : Nat)
    (σ : Equiv.Perm n) : Prop :=
  ∃ c : List ι, c.length ≤ T ∧ evalCircuit gate c = σ

theorem hasCircuitComplexityLe_zero_iff {ι n : Type*}
    (gate : ι → Equiv.Perm n) (σ : Equiv.Perm n) :
    HasCircuitComplexityLe gate 0 σ ↔ σ = 1 := by
  constructor
  · rintro ⟨c, hlen, heval⟩
    cases c with
    | nil => exact heval.symm
    | cons _ _ => exact absurd hlen (Nat.not_succ_le_zero _)
  · intro h
    exact ⟨[], le_rfl, h.symm⟩

theorem hasCircuitComplexityLe_mono {ι n : Type*} {gate : ι → Equiv.Perm n}
    {T₁ T₂ : Nat} (hT : T₁ ≤ T₂) {σ : Equiv.Perm n}
    (h : HasCircuitComplexityLe gate T₁ σ) : HasCircuitComplexityLe gate T₂ σ := by
  rcases h with ⟨c, hlen, heval⟩
  exact ⟨c, le_trans hlen hT, heval⟩

/-- **Exact Forward/Inverse Reversible Circuit Complexity Symmetry (`hasCircuitComplexityLe_inv_iff`):**
A permutation `σ⁻¹` is computable in at most `T` inverse gates iff `σ` is computable in at most `T`
forward gates. -/
theorem hasCircuitComplexityLe_inv_iff {ι n : Type*}
    (gate : ι → Equiv.Perm n) (T : Nat) (σ : Equiv.Perm n) :
    HasCircuitComplexityLe (fun g => (gate g)⁻¹) T σ⁻¹ ↔ HasCircuitComplexityLe gate T σ := by
  constructor
  · rintro ⟨c, hlen, heval⟩
    refine ⟨c.reverse, by simpa using hlen, ?_⟩
    have hinv := evalCircuit_reverse_inv (fun g => (gate g)⁻¹) c
    have hgate : (fun g => ((gate g)⁻¹)⁻¹) = gate := by
      funext g
      exact inv_inv (gate g)
    rw [hgate] at hinv
    rw [hinv, heval, inv_inv]
  · rintro ⟨c, hlen, heval⟩
    refine ⟨c.reverse, by simpa using hlen, ?_⟩
    rw [evalCircuit_reverse_inv, heval]

/-- Exact finite set of all permutations in `Equiv.Perm n` reachable within `T` gates from `gate`. -/
def reachablePerms {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (gate : ι → Equiv.Perm n) : Nat → Finset (Equiv.Perm n)
  | 0 => {1}
  | T + 1 =>
    let prev := reachablePerms gate T
    prev ∪ prev.biUnion (fun σ => Finset.univ.image (fun g => gate g * σ))

/-- Exact membership characterization of the `T`-gate reachable ball. -/
theorem mem_reachablePerms_iff {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (gate : ι → Equiv.Perm n) (T : Nat) (σ : Equiv.Perm n) :
    σ ∈ reachablePerms gate T ↔ HasCircuitComplexityLe gate T σ := by
  induction T generalizing σ with
  | zero =>
    simp [reachablePerms, hasCircuitComplexityLe_zero_iff]
  | succ T ih =>
    simp only [reachablePerms, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hprev | ⟨τ, hτ, g, rfl⟩)
      · exact hasCircuitComplexityLe_mono (Nat.le_succ T) ((ih σ).mp hprev)
      · rcases (ih τ).mp hτ with ⟨c, hlen, heval⟩
        exact ⟨g :: c, Nat.succ_le_succ hlen, by rw [evalCircuit_cons, heval]⟩
    · rintro ⟨c, hlen, rfl⟩
      cases c with
      | nil =>
        left
        exact (ih 1).mpr ⟨[], Nat.zero_le T, rfl⟩
      | cons g cs =>
        right
        refine ⟨evalCircuit gate cs, (ih _).mpr ⟨cs, Nat.le_of_succ_le_succ hlen, rfl⟩, g, rfl⟩

/-- **Shannon Reversible Gate-Ball Cardinality Bound (`reachablePerms_card_le`):**
At most `(Fintype.card ι + 1) ^ T` permutations are computable in at most `T` gates from `ι`. -/
theorem reachablePerms_card_le {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (gate : ι → Equiv.Perm n) (T : Nat) :
    (reachablePerms gate T).card ≤ (Fintype.card ι + 1) ^ T := by
  induction T with
  | zero =>
    simp [reachablePerms]
  | succ T ih =>
    let prev := reachablePerms gate T
    calc
      (reachablePerms gate (T + 1)).card
          = (prev ∪ prev.biUnion (fun σ => Finset.univ.image (fun g => gate g * σ))).card := rfl
      _ ≤ prev.card + (prev.biUnion (fun σ => Finset.univ.image (fun g => gate g * σ))).card :=
        Finset.card_union_le _ _
      _ ≤ prev.card + ∑ σ ∈ prev, (Finset.univ.image (fun g => gate g * σ)).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ prev.card + ∑ _σ ∈ prev, (Finset.univ : Finset ι).card :=
        Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
      _ = prev.card + prev.card * Fintype.card ι := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
      _ = prev.card * (Fintype.card ι + 1) := by ring
      _ ≤ (Fintype.card ι + 1) ^ T * (Fintype.card ι + 1) :=
        Nat.mul_le_mul_right (Fintype.card ι + 1) ih
      _ = (Fintype.card ι + 1) ^ (T + 1) := (pow_succ (Fintype.card ι + 1) T).symm

/-- Bridge from Mathlib's `List.Nodup` to Core Kernel I's `Becoming.Distinct`. -/
theorem distinct_of_nodup {α : Type*} : ∀ {xs : List α}, xs.Nodup → Becoming.Distinct xs
  | [], _ => trivial
  | _ :: _, h =>
    have hcons := List.nodup_cons.mp h
    ⟨hcons.1, distinct_of_nodup hcons.2⟩

/-- **Board Rule 9 Join to Core Kernel I (`permUnitary_list_counting_lower_bound`):**
No finite list of strictly fewer than `(Fintype.card n)!` matrices can contain every permutation
unitary `permMat σ`, derived directly from `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`
and `permMat_injective`. -/
theorem permUnitary_list_counting_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    (U_list : List (Matrix n n ℂ)) (hshort : U_list.length < (Fintype.card n).factorial) :
    ∃ σ : Equiv.Perm n, permMat σ ∉ U_list := by
  by_contra hall
  have hall' : ∀ σ : Equiv.Perm n, permMat σ ∈ U_list :=
    fun σ => Classical.byContradiction fun h => hall ⟨σ, h⟩
  let perms : List (Equiv.Perm n) := (Finset.univ : Finset (Equiv.Perm n)).toList
  have hdist : Becoming.Distinct perms := distinct_of_nodup (Finset.nodup_toList _)
  have hlen : perms.length = (Fintype.card n).factorial := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_perm]
  exact Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list hdist permMat
    (fun σ _ => hall' σ)
    (fun _ _ _ _ h => permMat_injective h)
    (hlen.symm ▸ hshort)

/-- **Shannon Counting Lower Bound for Zero-Entropy Reversible Unitaries
(`zero_entropy_unitary_exceeds_circuit_bound`):**
Whenever `(Fintype.card ι + 1) ^ T < (Fintype.card n).factorial`, there exists a reversible
permutation `σ : Equiv.Perm n` whose unitary embedding `permMat σ` preserves von Neumann entropy
identically (`ΔS = 0` on every density state) yet cannot be synthesized in `≤ T` forward gates
and cannot be inverted in `≤ T` inverse gates. -/
theorem zero_entropy_unitary_exceeds_circuit_bound {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n]
    (gate : ι → Equiv.Perm n) (T : Nat)
    (hcount : (Fintype.card ι + 1) ^ T < (Fintype.card n).factorial) :
    ∃ σ : Equiv.Perm n,
      IsUnitary (permMat σ) ∧
      (∀ ρ : DensityState n,
        vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
          vonNeumannEnt ρ) ∧
      ¬ HasCircuitComplexityLe gate T σ ∧
      ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) T σ⁻¹ := by
  let U_list : List (Matrix n n ℂ) := (reachablePerms gate T).toList.map permMat
  have hshort : U_list.length < (Fintype.card n).factorial := by
    rw [List.length_map, Finset.length_toList]
    exact lt_of_le_of_lt (reachablePerms_card_le gate T) hcount
  obtain ⟨σ, hnotmem⟩ := permUnitary_list_counting_lower_bound U_list hshort
  have hnotreach : σ ∉ reachablePerms gate T := by
    intro hmem
    apply hnotmem
    exact List.mem_map_of_mem ((Finset.mem_toList).mpr hmem)
  have hhard : ¬ HasCircuitComplexityLe gate T σ :=
    fun h => hnotreach ((mem_reachablePerms_iff gate T σ).mpr h)
  have hhard_inv : ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) T σ⁻¹ :=
    fun h => hhard ((hasCircuitComplexityLe_inv_iff gate T σ).mp h)
  exact ⟨σ, permMat_isUnitary σ, closed_permUnitary_preserves_entropy σ, hhard, hhard_inv⟩

/-- Bipartite extension of `zero_entropy_unitary_exceeds_circuit_bound`: the high-complexity
permutation unitary `permMat σ ⊗ₖ 1` produces strictly zero Reeb–Wolf local entropy production
(`localEntropyProduction = 0`) against every environment bath `ω : DensityState e`. -/
theorem zero_entropy_production_unitary_exceeds_circuit_bound {ι n e : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]
    (G : GateBasis ι n) (T : Nat)
    (hcount : (Fintype.card ι + 1) ^ T < (Fintype.card n).factorial) :
    ∃ σ : Equiv.Perm n,
      IsUnitary (permMat σ) ∧
      (∀ ρ : DensityState n,
        vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
          vonNeumannEnt ρ) ∧
      (∀ (ρ : DensityState n) (ω : DensityState e),
        let U := permMat σ ⊗ₖ (1 : Matrix e e ℂ)
        let hU := permMat_kronecker_one_isUnitary (e := e) σ
        let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
        localEntropyProduction ρ (partialTraceB_density ρ') (partialTraceA_density ρ') ω = 0) ∧
      ¬ HasCircuitComplexityLe G.gate T σ ∧
      ¬ HasCircuitComplexityLe G.inv.gate T σ⁻¹ := by
  obtain ⟨σ, hU, hEnt, hHard, hHardInv⟩ :=
    zero_entropy_unitary_exceeds_circuit_bound G.gate T hcount
  refine ⟨σ, hU, hEnt, ?_, hHard, hHardInv⟩
  intro ρ ω
  exact (closed_permUnitary_zero_localEntropyProduction (e := e) σ ρ ω).2.2.2

/-- Rotation and the transposition of its first two consecutive points. -/
def sym2Gen (index : Fin 2) : Equiv.Perm (Fin 8) :=
  if index = 0 then finRotate 8 else Equiv.swap 0 (finRotate 8 0)

/-- In a finite group the subgroup and positive-word closures agree. -/
theorem sym2Gen_generates_all (σ : Equiv.Perm (Fin 8)) :
    ∃ length, HasCircuitComplexityLe sym2Gen length σ := by
  let words : Submonoid (Equiv.Perm (Fin 8)) := {
    carrier := Set.range (evalCircuit sym2Gen)
    one_mem' := ⟨[], rfl⟩
    mul_mem' := by
      rintro _ _ ⟨first, rfl⟩ ⟨second, rfl⟩
      exact ⟨first ++ second, evalCircuit_append _ _ _⟩ }
  have generators : Submonoid.closure {finRotate 8, Equiv.swap 0 (finRotate 8 0)} ≤ words := by
    apply Submonoid.closure_le.mpr
    rintro _ (rfl | heq)
    · exact ⟨[0], by simp [evalCircuit, sym2Gen]⟩
    · obtain rfl := Set.mem_singleton_iff.mp heq
      exact ⟨[1], by simp [evalCircuit, sym2Gen]⟩
  rw [← Subgroup.closure_toSubmonoid_of_finite,
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (n := 8) (by decide))
      (support_finRotate_of_le (n := 8) (by decide))] at generators
  obtain ⟨circuit, realizes⟩ := generators (show σ ∈ (⊤ : Subgroup _).toSubmonoid from trivial)
  exact ⟨circuit.length, circuit, le_rfl, realizes⟩

/-- Over a generating basis, the counting obstruction is a finite minimum above nine,
not an unreachable permutation. Closed evolution has zero entropy change and production. -/
theorem generating_basis_zero_entropy_finite_but_high_complexity :
    ∃ σ : Equiv.Perm (Fin 8),
      (∀ ρ, vonNeumannEnt ((permUnitaryChannel σ).applyDensity ρ) = vonNeumannEnt ρ) ∧
      (∀ (ρ : DensityState (Fin 8)) (ω : DensityState (Fin 2)),
        let U := permMat σ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
        let output := (unitaryKrausChannel U (permMat_kronecker_one_isUnitary σ).1).applyDensity
          (DensityState.kronecker ρ ω)
        localEntropyProduction ρ (partialTraceB_density output) (partialTraceA_density output) ω = 0) ∧
      (∃ length, HasCircuitComplexityLe sym2Gen length σ) ∧ ¬ HasCircuitComplexityLe sym2Gen 9 σ := by
  obtain ⟨σ, _, entropy, hard, _⟩ := zero_entropy_unitary_exceeds_circuit_bound sym2Gen 9 (by decide)
  exact ⟨σ, entropy, fun ρ ω => (closed_permUnitary_zero_localEntropyProduction σ ρ ω).2.2.2,
    sym2Gen_generates_all σ, hard⟩

/-- **Quantitative Typicality of High Complexity Among Zero-Entropy Permutations
(`most_zero_entropy_permutations_high_complexity`):**
Whenever `M * (Fintype.card ι + 1) ^ T ≤ (Fintype.card n).factorial`, at most a `1 / M` fraction of
all `(Fintype.card n)!` zero-entropy permutation unitaries have circuit complexity `≤ T`, and at
least an `(M - 1) / M` fraction strictly exceed `T` gates in both forward and inverse directions. -/
theorem most_zero_entropy_permutations_high_complexity {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n]
    (gate : ι → Equiv.Perm n) (T M : Nat)
    (hfrac : M * (Fintype.card ι + 1) ^ T ≤ (Fintype.card n).factorial) :
    (reachablePerms gate T).card * M ≤ (Fintype.card n).factorial ∧
    (M - 1) * (Fintype.card n).factorial ≤
      (Finset.univ \ reachablePerms gate T).card * M ∧
    ∀ σ ∈ Finset.univ \ reachablePerms gate T,
      (∀ ρ : DensityState n,
        vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
          vonNeumannEnt ρ) ∧
      ¬ HasCircuitComplexityLe gate T σ ∧
      ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) T σ⁻¹ := by
  have hball : (reachablePerms gate T).card * M ≤ (Fintype.card n).factorial := by
    calc
      (reachablePerms gate T).card * M
          = M * (reachablePerms gate T).card := mul_comm _ _
      _ ≤ M * (Fintype.card ι + 1) ^ T := Nat.mul_le_mul_left M (reachablePerms_card_le gate T)
      _ ≤ (Fintype.card n).factorial := hfrac
  have hsub_card : (Finset.univ \ reachablePerms gate T).card =
      (Fintype.card n).factorial - (reachablePerms gate T).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_perm]
  have hcomp : (M - 1) * (Fintype.card n).factorial ≤
      (Finset.univ \ reachablePerms gate T).card * M := by
    rw [hsub_card]
    have hle : (reachablePerms gate T).card ≤ (Fintype.card n).factorial := by
      calc
        (reachablePerms gate T).card ≤ (Finset.univ : Finset (Equiv.Perm n)).card :=
          Finset.card_le_univ _
        _ = (Fintype.card n).factorial := by rw [Finset.card_univ, Fintype.card_perm]
    cases M with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have h1 : (reachablePerms gate T).card * (m + 1) ≤ (Fintype.card n).factorial := hball
      have h2 : ((Fintype.card n).factorial - (reachablePerms gate T).card) * (m + 1) +
          (reachablePerms gate T).card * (m + 1) = (Fintype.card n).factorial * (m + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      have h3 : m * (Fintype.card n).factorial + (Fintype.card n).factorial =
          (Fintype.card n).factorial * (m + 1) := by ring
      omega
  refine ⟨hball, hcomp, ?_⟩
  intro σ hσ
  have hnot : σ ∉ reachablePerms gate T := (Finset.mem_sdiff.mp hσ).2
  have hhard : ¬ HasCircuitComplexityLe gate T σ :=
    fun h => hnot ((mem_reachablePerms_iff gate T σ).mpr h)
  have hhard_inv : ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) T σ⁻¹ :=
    fun h => hhard ((hasCircuitComplexityLe_inv_iff gate T σ).mp h)
  exact ⟨closed_permUnitary_preserves_entropy σ, hhard, hhard_inv⟩

/-- Elementary factorial domination: `a ^ b ≤ (a + b)!` for all natural numbers `a, b`. -/
theorem pow_le_factorial_add (a b : Nat) : a ^ b ≤ (a + b).factorial := by
  induction b with
  | zero =>
    rw [pow_zero, Nat.add_zero]
    exact Nat.succ_le_of_lt (Nat.factorial_pos a)
  | succ b ih =>
    have hstep : a + (b + 1) = (a + b) + 1 := by omega
    rw [pow_succ, hstep, Nat.factorial_succ, mul_comm (a + b + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- Strict factorial domination: for every positive `a ≥ 1` and every `b`,
`a ^ b < (a + b + 1)!`. -/
theorem pow_lt_factorial_add_succ {a : Nat} (ha : 1 ≤ a) (b : Nat) :
    a ^ b < (a + b + 1).factorial := by
  have hle : a ^ b ≤ (a + b).factorial := pow_le_factorial_add a b
  have hpos : 0 < (a + b).factorial := Nat.factorial_pos (a + b)
  have hgt : 1 < a + b + 1 := by omega
  calc
    a ^ b ≤ (a + b).factorial := hle
    _ = 1 * (a + b).factorial := (one_mul _).symm
    _ < (a + b + 1) * (a + b).factorial := Nat.mul_lt_mul_of_pos_right hgt hpos
    _ = (a + b + 1).factorial := (Nat.factorial_succ (a + b)).symm

/-- Universal threshold criterion: whenever `Fintype.card ι + T + 2 ≤ Fintype.card n`, there exists
a zero-entropy permutation unitary on `n` exceeding `T` gates (in both forward and inverse
directions). -/
theorem zero_entropy_unitary_exceeds_arbitrary_bound {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n]
    (gate : ι → Equiv.Perm n) (T : Nat)
    (hsize : Fintype.card ι + T + 2 ≤ Fintype.card n) :
    ∃ σ : Equiv.Perm n,
      IsUnitary (permMat σ) ∧
      (∀ ρ : DensityState n,
        vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
          vonNeumannEnt ρ) ∧
      ¬ HasCircuitComplexityLe gate T σ ∧
      ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) T σ⁻¹ := by
  have hlt : (Fintype.card ι + 1) ^ T < (Fintype.card n).factorial := by
    calc
      (Fintype.card ι + 1) ^ T
          < (Fintype.card ι + 1 + T + 1).factorial :=
        pow_lt_factorial_add_succ (Nat.succ_le_succ (Nat.zero_le _)) T
      _ ≤ (Fintype.card n).factorial :=
        Nat.factorial_le (by omega)
  exact zero_entropy_unitary_exceeds_circuit_bound gate T hlt

/-- Elementary exponential-over-linear bound: `a * (a + 3) + a ≤ 2 ^ (a + 3)` for all `a`. -/
theorem linear_base_le_two_pow (a : Nat) : a * (a + 3) + a ≤ 2 ^ (a + 3) := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    cases a with
    | zero => norm_num
    | succ a =>
      cases a with
      | zero => norm_num
      | succ a =>
        have hpow : 2 ^ (a + 3 + 3) = 2 * 2 ^ (a + 2 + 3) := by
          rw [show a + 3 + 3 = (a + 2 + 3) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]
        have hquad : (a + 3) * (a + 3 + 3) + (a + 3) ≤
            2 * ((a + 2) * (a + 2 + 3) + (a + 2)) := by
          nlinarith
        exact le_trans hquad (Nat.mul_le_mul_left 2 ih)

/-- Elementary exponential-over-linear bound: for every `a`, `a * n + a ≤ 2 ^ n` for all `n ≥ a + 3`. -/
theorem linear_eventually_le_two_pow (a : Nat) :
    ∀ n : Nat, a + 3 ≤ n → a * n + a ≤ 2 ^ n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero =>
    simpa using linear_base_le_two_pow a
  | succ m ih =>
    have hstep : a + 3 + (m + 1) = (a + 3 + m) + 1 := by omega
    rw [hstep, pow_succ, mul_comm (2 ^ (a + 3 + m)) 2]
    have hlin : a * ((a + 3 + m) + 1) + a ≤ 2 * (a * (a + 3 + m) + a) := by
      nlinarith
    exact le_trans hlin (Nat.mul_le_mul_left 2 (ih (by omega)))

/-- Pure-`Nat` exponential-over-monomial bound: for every degree `m`, `k ^ m ≤ 2 ^ k` for all
sufficiently large `k`. -/
theorem pow_eventually_le_two_pow (m : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → k ^ m ≤ 2 ^ k := by
  cases m with
  | zero =>
    refine ⟨0, fun k _ => ?_⟩
    exact Nat.one_le_pow k 2 (by norm_num)
  | succ m =>
    let d : Nat := m + 1
    let N : Nat := d + 3
    refine ⟨d * N, fun k hk => ?_⟩
    let q : Nat := k / d
    have hd_pos : 0 < d := Nat.succ_pos m
    have hNq : N ≤ q := (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hk)
    have hmod : k % d < d := Nat.mod_lt k hd_pos
    have hk_le : k ≤ d * q + d := by
      have hdecomp : d * q + k % d = k := Nat.div_add_mod k d
      omega
    have hq_exp : d * q + d ≤ 2 ^ q := linear_eventually_le_two_pow d q hNq
    have hk_exp : k ≤ 2 ^ q := le_trans hk_le hq_exp
    calc
      k ^ d ≤ (2 ^ q) ^ d := Nat.pow_le_pow_left hk_exp d
      _ = 2 ^ (q * d) := (pow_mul 2 q d).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self k d)

/-- Pure-`Nat` exponential-over-polynomial bound: for every `c, d, b`, `c * k ^ d + b ≤ 2 ^ k`
for all sufficiently large `k`. -/
theorem poly_eventually_le_two_pow (c d b : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → c * k ^ d + b ≤ 2 ^ k := by
  obtain ⟨K₁, hK₁⟩ := pow_eventually_le_two_pow (d + 1)
  refine ⟨max K₁ (c + b + 1), fun k hk => ?_⟩
  have hk₁ : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk₂ : c + b + 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkd_pos : 1 ≤ k ^ d := Nat.one_le_pow d k (by omega)
  have hpoly : c * k ^ d + b ≤ k ^ (d + 1) := by
    calc
      c * k ^ d + b ≤ c * k ^ d + b * k ^ d :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right b hkd_pos) _
      _ = (c + b) * k ^ d := (Nat.add_mul c b (k ^ d)).symm
      _ ≤ k * k ^ d := Nat.mul_le_mul_right (k ^ d) (by omega)
      _ = k ^ (d + 1) := by rw [pow_succ, mul_comm]
  exact le_trans hpoly (hK₁ k hk₁)

/-- **Parametric `k`-Qubit Growth Theorem (`qubits_poly_circuit_beaten_by_zero_entropy_unitaries`):**
For ANY polynomial gate-alphabet size `g(k) = c₁ * k ^ d₁ + c₁` and ANY polynomial circuit-size
bound `T(k) = c₂ * k ^ d₂ + c₂`, there exists a qubit threshold `K` such that for every `k ≥ K`
and every reversible gate basis on `Fin (2 ^ k)`, there exists a `k`-qubit classical permutation
unitary with exact zero thermodynamic entropy production (`ΔS = 0` and `localEntropyProduction = 0`)
that strictly exceeds `T(k)` gates in both forward and inverse directions. -/
theorem qubits_poly_circuit_beaten_by_zero_entropy_unitaries
    (c₁ d₁ c₂ d₂ : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      ∀ (gate : Fin (c₁ * k ^ d₁ + c₁) → Equiv.Perm (Fin (2 ^ k))),
        ∃ σ : Equiv.Perm (Fin (2 ^ k)),
          IsUnitary (permMat σ) ∧
          (∀ ρ : DensityState (Fin (2 ^ k)),
            vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
              vonNeumannEnt ρ) ∧
          (∀ (ρ : DensityState (Fin (2 ^ k))) (ω : DensityState (Fin 2)),
            let U := permMat σ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
            let hU := permMat_kronecker_one_isUnitary (e := Fin 2) σ
            let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
            localEntropyProduction ρ (partialTraceB_density ρ') (partialTraceA_density ρ') ω = 0) ∧
          ¬ HasCircuitComplexityLe gate (c₂ * k ^ d₂ + c₂) σ ∧
          ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) (c₂ * k ^ d₂ + c₂) σ⁻¹ := by
  let d : Nat := max d₁ d₂
  let c : Nat := c₁ + c₂
  let b : Nat := c₁ + c₂ + 2
  obtain ⟨K₁, hK₁⟩ := poly_eventually_le_two_pow c d b
  refine ⟨max K₁ 1, fun k hk gate => ?_⟩
  have hk₁ : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hpow₁ : k ^ d₁ ≤ k ^ d := Nat.pow_le_pow_right hk_pos (le_max_left d₁ d₂)
  have hpow₂ : k ^ d₂ ≤ k ^ d := Nat.pow_le_pow_right hk_pos (le_max_right d₁ d₂)
  have hsize : Fintype.card (Fin (c₁ * k ^ d₁ + c₁)) + (c₂ * k ^ d₂ + c₂) + 2 ≤
      Fintype.card (Fin (2 ^ k)) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    have hsum : (c₁ * k ^ d₁ + c₁) + (c₂ * k ^ d₂ + c₂) + 2 ≤ c * k ^ d + b := by
      dsimp only [c, b]
      have hm₁ : c₁ * k ^ d₁ ≤ c₁ * k ^ d := Nat.mul_le_mul_left c₁ hpow₁
      have hm₂ : c₂ * k ^ d₂ ≤ c₂ * k ^ d := Nat.mul_le_mul_left c₂ hpow₂
      nlinarith
    exact le_trans hsum (hK₁ k hk₁)
  obtain ⟨σ, hU, hEnt, hHard, hHardInv⟩ :=
    zero_entropy_unitary_exceeds_arbitrary_bound gate (c₂ * k ^ d₂ + c₂) hsize
  refine ⟨σ, hU, hEnt, ?_, hHard, hHardInv⟩
  intro ρ ω
  exact (closed_permUnitary_zero_localEntropyProduction (e := Fin 2) σ ρ ω).2.2.2

/-- **Concrete Explicit Witness on `Fin 8` (`concrete_fin8_zero_entropy_high_complexity`):**
On 3-qubit classical states (`Fin 8`, `8! = 40320`) with ANY 2-gate basis `gate : Fin 2 → Perm (Fin 8)`:
1. More than half of all `40320` zero-entropy permutations exceed circuit size `9`
   (`2 * (reachablePerms gate 9).card ≤ 2 * 3 ^ 9 = 39366 < 40320`);
2. There exists an explicit zero-entropy permutation unitary `permMat σ` (`ΔS = 0` and
   `localEntropyProduction = 0`) that strictly exceeds `9` forward gates and `9` inverse gates. -/
theorem concrete_fin8_zero_entropy_high_complexity
    (gate : Fin 2 → Equiv.Perm (Fin 8)) :
    (reachablePerms gate 9).card * 2 ≤ (Fintype.card (Fin 8)).factorial ∧
    ∃ σ : Equiv.Perm (Fin 8),
      IsUnitary (permMat σ) ∧
      (∀ ρ : DensityState (Fin 8),
        vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
          vonNeumannEnt ρ) ∧
      (∀ (ρ : DensityState (Fin 8)) (ω : DensityState (Fin 2)),
        let U := permMat σ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
        let hU := permMat_kronecker_one_isUnitary (e := Fin 2) σ
        let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
        localEntropyProduction ρ (partialTraceB_density ρ') (partialTraceA_density ρ') ω = 0) ∧
      ¬ HasCircuitComplexityLe gate 9 σ ∧
      ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) 9 σ⁻¹ := by
  have hfrac : 2 * (Fintype.card (Fin 2) + 1) ^ 9 ≤ (Fintype.card (Fin 8)).factorial := by
    norm_num [Nat.factorial]
  have hcount : (Fintype.card (Fin 2) + 1) ^ 9 < (Fintype.card (Fin 8)).factorial := by
    norm_num [Nat.factorial]
  have hmost := (most_zero_entropy_permutations_high_complexity gate 9 2 hfrac).1
  obtain ⟨σ, hU, hEnt, hHard, hHardInv⟩ :=
    zero_entropy_unitary_exceeds_circuit_bound gate 9 hcount
  refine ⟨hmost, σ, hU, hEnt, ?_, hHard, hHardInv⟩
  intro ρ ω
  exact (closed_permUnitary_zero_localEntropyProduction (e := Fin 2) σ ρ ω).2.2.2

/-! ## Section 3: Exact Independence of the Two Arrows of Time -/

/-- **Direction 1A — Single Elementary Quantum Gate Produces Positive Thermodynamic Entropy
(`positive_entropy_production_in_single_gate`):**
Direct Board Rule 9 invocation of `CausalFlowPhysics.cz_einselection_entropy_and_classicality`:
a single 2-qubit controlled-`Z` gate (`czUnitary`) acting on `|+⟩⟨+| ⊗ (I/2)` conserves global
entropy (`S = log 2`), collapses the system to classical `pinch |+⟩⟨+| = I/2`, and produces
strictly positive Reeb–Wolf local entropy production `Σ = I(S':E') = Real.log 2 > 0`. -/
theorem positive_entropy_production_in_single_gate :
    let ω := DensityState.maxMixed (Fin 2)
    let ρ' := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
      (DensityState.kronecker ketPlusState ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    IsUnitary czUnitary ∧
    vonNeumannEnt ρ' = Real.log 2 ∧
    ρ'S = ω ∧
    ρ'S = pinch.applyDensity ketPlusState ∧
    quantumMutualInfo ρ' = Real.log 2 ∧
    localEntropyProduction ketPlusState ρ'S ρ'E ω = Real.log 2 ∧
    0 < localEntropyProduction ketPlusState ρ'S ρ'E ω := by
  have hcz := cz_einselection_entropy_and_classicality
  exact ⟨czUnitary_isUnitary, hcz.1, hcz.2.1, hcz.2.2.1, hcz.2.2.2.2.1, hcz.2.2.2.2.2.1,
    hcz.2.2.2.2.2.2⟩

/-- Classical 2-qubit coordinate swap permutation on `Fin 2 × Fin 2`. -/
def swapPerm : Equiv.Perm (Fin 2 × Fin 2) :=
  Equiv.prodComm (Fin 2) (Fin 2)

/-- The permutation matrix of `swapPerm` coincides identically with `CausalFlowPhysics.swapU`. -/
theorem permMat_swapPerm_eq_swapU : permMat swapPerm = swapU := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [permMat, swapPerm, swapU, Equiv.prodComm, Prod.swap, eq_comm, and_comm]

/-- **Direction 1B — Single Classical Permutation Gate Produces Positive Thermodynamic Entropy
(`swapPerm_single_gate_positive_entropy_production`):**
Even inside the classical permutation circuit model itself, the single 1-gate permutation
`swapPerm` (circuit complexity `1`) acting on `|0⟩⟨0| ⊗ (I/2)` maps the system to `I/2` and the
bath to `|0⟩⟨0|`, producing strictly positive thermodynamic entropy production
`Σ = D(|0⟩⟨0| ‖ I/2) = Real.log 2 > 0`. -/
theorem swapPerm_single_gate_positive_entropy_production :
    let ω := DensityState.maxMixed (Fin 2)
    let ρ' := (unitaryKrausChannel (permMat swapPerm) (permMat_isUnitary swapPerm).1).applyDensity
      (DensityState.kronecker CausalFlowPhysics.ket0State ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    HasCircuitComplexityLe (fun _ : Fin 1 => swapPerm) 1 swapPerm ∧
    ρ'S = ω ∧
    ρ'E = CausalFlowPhysics.ket0State ∧
    localEntropyProduction CausalFlowPhysics.ket0State ρ'S ρ'E ω = Real.log 2 ∧
    0 < localEntropyProduction CausalFlowPhysics.ket0State ρ'S ρ'E ω := by
  dsimp only
  let ω := DensityState.maxMixed (Fin 2)
  have hcomp : HasCircuitComplexityLe (fun _ : Fin 1 => swapPerm) 1 swapPerm :=
    ⟨[(0 : Fin 1)], le_rfl, by simp [evalCircuit]⟩
  have hexch : (unitaryKrausChannel (permMat swapPerm) (permMat_isUnitary swapPerm).1).applyDensity
      (DensityState.kronecker CausalFlowPhysics.ket0State ω) =
      DensityState.kronecker ω CausalFlowPhysics.ket0State := by
    apply DensityState.ext
    change (unitaryKrausChannel (permMat swapPerm) (permMat_isUnitary swapPerm).1).apply
      (CausalFlowPhysics.ket0State.mat ⊗ₖ ω.mat) = ω.mat ⊗ₖ CausalFlowPhysics.ket0State.mat
    rw [unitaryKrausChannel_apply_eq, permMat_swapPerm_eq_swapU]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [swapU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, ω, DensityState.maxMixed, CausalFlowPhysics.ket0State,
        CausalFlowPhysics.ket0, DensityState.pure, Matrix.kronecker_apply, mul_comm]
  have hS : partialTraceB_density ((unitaryKrausChannel (permMat swapPerm)
      (permMat_isUnitary swapPerm).1).applyDensity
      (DensityState.kronecker CausalFlowPhysics.ket0State ω)) = ω := by
    rw [hexch, partialTraceB_kronecker]
  have hE : partialTraceA_density ((unitaryKrausChannel (permMat swapPerm)
      (permMat_isUnitary swapPerm).1).applyDensity
      (DensityState.kronecker CausalFlowPhysics.ket0State ω)) = CausalFlowPhysics.ket0State := by
    rw [hexch, partialTraceA_kronecker]
  have hbath : bathEntropyFlow CausalFlowPhysics.ket0State ω = 0 := by
    unfold bathEntropyFlow
    let wω := maxMixedSpectralWitness (Fin 2)
    have hlog_ω : -matLog ω.isHermitian = ((Real.log 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      change -(matFunc ω.isHermitian Real.log) = _
      rw [matFunc_eq_spectralWitness _ wω Real.log]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [SpectralWitness.funcApply, wω, maxMixedSpectralWitness]
    rw [hlog_ω, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub,
      CausalFlowPhysics.ket0State.trace_one, ω.trace_one, sub_self, smul_zero, Complex.zero_re]
  have hSigma : localEntropyProduction CausalFlowPhysics.ket0State
      (partialTraceB_density ((unitaryKrausChannel (permMat swapPerm)
        (permMat_isUnitary swapPerm).1).applyDensity
        (DensityState.kronecker CausalFlowPhysics.ket0State ω)))
      (partialTraceA_density ((unitaryKrausChannel (permMat swapPerm)
        (permMat_isUnitary swapPerm).1).applyDensity
        (DensityState.kronecker CausalFlowPhysics.ket0State ω))) ω = Real.log 2 := by
    rw [hS, hE]
    unfold localEntropyProduction
    rw [hbath, show vonNeumannEnt CausalFlowPhysics.ket0State = 0 from vonNeumannEnt_pure ..,
      show vonNeumannEnt ω = Real.log 2 by rw [vonNeumannEnt_maxMixed]; norm_num]
    ring
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨hcomp, hS, hE, hSigma, hSigma.symm ▸ hpos⟩

/-- **Flagship Independence Theorem (`two_arrows_independent`):**
The First Arrow of Time (thermodynamic entropy production `Σ ≥ 0`) and the Second Arrow of Time
(reversible unitary circuit complexity) are mathematically independent:
1. **Low complexity (`1` gate), strictly positive thermodynamic entropy production (`Σ = log 2 > 0`):**
   Both 1-gate `czUnitary` (quantum einselection, `I = log 2`) and 1-gate `swapPerm` (classical
   reversible permutation, circuit complexity `1`) produce `localEntropyProduction = Real.log 2 > 0`.
2. **Zero thermodynamic entropy production (`ΔS = 0`, `Σ = 0`), arbitrarily high circuit complexity (`> T`):**
   For any finite gate basis `gate : ι → Equiv.Perm n`, circuit bound `T`, and environment `e`
   satisfying `(Fintype.card ι + 1) ^ T < (Fintype.card n).factorial`, there exists a reversible
   unitary `permMat σ` with exact `ΔS = 0` and `localEntropyProduction = 0` whose forward and
   inverse circuit complexities both strictly exceed `T`. -/
theorem two_arrows_independent {ι n e : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]
    (gate : ι → Equiv.Perm n) (T : Nat)
    (hcount : (Fintype.card ι + 1) ^ T < (Fintype.card n).factorial) :
    (let ω := DensityState.maxMixed (Fin 2)
     let ρCZ := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
       (DensityState.kronecker ketPlusState ω)
     let ρSwap := (unitaryKrausChannel (permMat swapPerm) (permMat_isUnitary swapPerm).1).applyDensity
       (DensityState.kronecker CausalFlowPhysics.ket0State ω)
     localEntropyProduction ketPlusState (partialTraceB_density ρCZ) (partialTraceA_density ρCZ) ω =
       Real.log 2 ∧
     0 < localEntropyProduction ketPlusState (partialTraceB_density ρCZ) (partialTraceA_density ρCZ) ω ∧
     HasCircuitComplexityLe (fun _ : Fin 1 => swapPerm) 1 swapPerm ∧
     localEntropyProduction CausalFlowPhysics.ket0State
       (partialTraceB_density ρSwap) (partialTraceA_density ρSwap) ω = Real.log 2) ∧
    (∃ σ : Equiv.Perm n,
      IsUnitary (permMat σ) ∧
      (∀ ρ : DensityState n,
        vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
          vonNeumannEnt ρ) ∧
      (∀ (ρ : DensityState n) (ω : DensityState e),
        let U := permMat σ ⊗ₖ (1 : Matrix e e ℂ)
        let hU := permMat_kronecker_one_isUnitary (e := e) σ
        let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
        localEntropyProduction ρ (partialTraceB_density ρ') (partialTraceA_density ρ') ω = 0) ∧
      ¬ HasCircuitComplexityLe gate T σ ∧
      ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) T σ⁻¹) := by
  have h1 := positive_entropy_production_in_single_gate
  have h1b := swapPerm_single_gate_positive_entropy_production
  obtain ⟨σ, hU, hEnt, hZero, hHard, hHardInv⟩ :=
    zero_entropy_production_unitary_exceeds_circuit_bound (e := e) ⟨gate⟩ T hcount
  exact ⟨⟨h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, h1b.1, h1b.2.2.2.1⟩,
    ⟨σ, hU, hEnt, hZero, hHard, hHardInv⟩⟩

/-- **Concrete Unconditional Witnesses of Both Directions (`two_arrows_independent_witnesses`):**
Explicit instantiation with zero numeric hypotheses: 1-gate `czUnitary` and 1-gate `swapPerm`
yield `Σ = Real.log 2 > 0`, whereas on `Fin 8` with any 2-gate basis there exists a reversible
permutation unitary with exact `ΔS = 0` and `Σ = 0` whose forward and inverse circuit complexity
strictly exceed `9`. -/
theorem two_arrows_independent_witnesses (gate : Fin 2 → Equiv.Perm (Fin 8)) :
    (let ω := DensityState.maxMixed (Fin 2)
     let ρCZ := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
       (DensityState.kronecker ketPlusState ω)
     localEntropyProduction ketPlusState (partialTraceB_density ρCZ) (partialTraceA_density ρCZ) ω =
       Real.log 2 ∧
     0 < localEntropyProduction ketPlusState (partialTraceB_density ρCZ) (partialTraceA_density ρCZ) ω) ∧
    (∃ σ : Equiv.Perm (Fin 8),
      IsUnitary (permMat σ) ∧
      (∀ ρ : DensityState (Fin 8),
        vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
          vonNeumannEnt ρ) ∧
      (∀ (ρ : DensityState (Fin 8)) (ω : DensityState (Fin 2)),
        let U := permMat σ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
        let hU := permMat_kronecker_one_isUnitary (e := Fin 2) σ
        let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
        localEntropyProduction ρ (partialTraceB_density ρ') (partialTraceA_density ρ') ω = 0) ∧
      ¬ HasCircuitComplexityLe gate 9 σ ∧
      ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) 9 σ⁻¹) := by
  have hcount : (Fintype.card (Fin 2) + 1) ^ 9 < (Fintype.card (Fin 8)).factorial := by
    norm_num [Nat.factorial]
  have h := two_arrows_independent (e := Fin 2) gate 9 hcount
  exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

/-! ## Section 4: Key-Blind Unitary Scrambling Marginal vs. Global Reversibility -/

/-- Uniform probability weight `1 / |κ|` over a finite key space `κ`. -/
noncomputable def uniformWeight (κ : Type*) [Fintype κ] : κ → ℝ :=
  fun _ => 1 / (Fintype.card κ : ℝ)

theorem uniformWeight_nonneg (κ : Type*) [Fintype κ] (k : κ) : 0 ≤ uniformWeight κ k := by
  unfold uniformWeight
  positivity

theorem uniformWeight_sum_one (κ : Type*) [Fintype κ] [Nonempty κ] :
    ∑ k : κ, uniformWeight κ k = 1 := by
  unfold uniformWeight
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hc]

/-- Key-blind mixed output state `(1 / |κ|) ∑_k U_k ρ U_kᴴ` constructed via `DensityState.mix`. -/
noncomputable def keyBlindOutput {κ n : Type*} [Fintype κ] [Nonempty κ]
    [Fintype n] [DecidableEq n]
    (U : κ → Matrix n n ℂ) (hU : ∀ k, IsUnitary (U k)) (ρ : DensityState n) :
    DensityState n :=
  DensityState.mix (uniformWeight κ) (uniformWeight_nonneg κ) (uniformWeight_sum_one κ)
    (fun k => (unitaryKrausChannel (U k) (hU k).1).applyDensity ρ)

/-- Key-blind unitary scrambling realized as an explicit CPTP `KrausChannel κ n n`. -/
noncomputable def keyBlindChannel {κ n : Type*} [Fintype κ] [Nonempty κ]
    [Fintype n] [DecidableEq n]
    (U : κ → Matrix n n ℂ) (hU : ∀ k, IsUnitary (U k)) : KrausChannel κ n n where
  kraus k := ((1 / Real.sqrt (Fintype.card κ : ℝ) : ℝ) : ℂ) • U k
  tp := by
    have hc_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hc_ne : (Fintype.card κ : ℝ) ≠ 0 := ne_of_gt hc_pos
    have hsq : ((1 / Real.sqrt (Fintype.card κ : ℝ) : ℝ) : ℂ) *
        ((1 / Real.sqrt (Fintype.card κ : ℝ) : ℝ) : ℂ) =
        ((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hc_pos)]
    have hterm : ∀ k : κ,
        (((1 / Real.sqrt (Fintype.card κ : ℝ) : ℝ) : ℂ) • U k)ᴴ *
          (((1 / Real.sqrt (Fintype.card κ : ℝ) : ℝ) : ℂ) • U k) =
        ((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      intro k
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hsq, (hU k).1]
    have hcast : (Fintype.card κ : ℂ) * ((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      have hcc : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast hc_ne
      field_simp [hcc]
    ext i j
    simp only [Matrix.sum_apply, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [← mul_assoc, hcast, one_mul]

theorem keyBlindChannel_applyDensity {κ n : Type*} [Fintype κ] [Nonempty κ]
    [Fintype n] [DecidableEq n]
    (U : κ → Matrix n n ℂ) (hU : ∀ k, IsUnitary (U k)) (ρ : DensityState n) :
    (keyBlindChannel U hU).applyDensity ρ = keyBlindOutput U hU ρ := by
  have hc_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ((1 / Real.sqrt (Fintype.card κ : ℝ) : ℝ) : ℂ) *
      ((1 / Real.sqrt (Fintype.card κ : ℝ) : ℝ) : ℂ) =
      ((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hc_pos)]
  apply DensityState.ext
  change ∑ k : κ, (((1 / Real.sqrt (Fintype.card κ : ℝ) : ℝ) : ℂ) • U k) * ρ.mat *
      (((1 / Real.sqrt (Fintype.card κ : ℝ) : ℝ) : ℂ) • U k)ᴴ =
    ∑ k : κ, (uniformWeight κ k : ℂ) •
      ((unitaryKrausChannel (U k) (hU k).1).apply ρ.mat)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [unitaryKrausChannel_apply_eq, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  rfl

/-- **Global Reversibility for Every Fixed Key (`keyed_unitary_globally_reversible`):**
For every key `k : κ`, the single-key unitary branch preserves von Neumann entropy identically
(`ΔS = 0`), is inverted identically by `(U k)ᴴ`, and preserves quantum trace distance identically. -/
theorem keyed_unitary_globally_reversible {κ n : Type*} [Fintype n] [DecidableEq n]
    (U : κ → Matrix n n ℂ) (hU : ∀ k, IsUnitary (U k)) (k : κ) (ρ σ : DensityState n) :
    vonNeumannEnt ((unitaryKrausChannel (U k) (hU k).1).applyDensity ρ) = vonNeumannEnt ρ ∧
    (unitaryKrausChannel (U k)ᴴ (hU k).conjTranspose.1).applyDensity
      ((unitaryKrausChannel (U k) (hU k).1).applyDensity ρ) = ρ ∧
    traceDist ((unitaryKrausChannel (U k) (hU k).1).applyDensity ρ)
      ((unitaryKrausChannel (U k) (hU k).1).applyDensity σ) = traceDist ρ σ := by
  refine ⟨vonNeumannEnt_unitary_invariant (U k) (hU k) ρ, ?_,
    (unitary_preserves_baseDist (U k) (hU k) ρ σ).2⟩
  apply DensityState.ext
  exact unitaryKrausChannel_inv_apply (U k) (hU k).1 (hU k).2 ρ.mat

/-- Key-blind averaging monotonically contracts trace distance via base-norm DPI
(`OperationalSpace.Models.QuantumL3.l3_kraus_traceDist_dpi_via_baseNorm`). -/
theorem keyBlind_contracts_traceDist {κ n : Type*} [Fintype κ] [Nonempty κ]
    [Fintype n] [DecidableEq n]
    (U : κ → Matrix n n ℂ) (hU : ∀ k, IsUnitary (U k)) (ρ σ : DensityState n) :
    traceDist (keyBlindOutput U hU ρ) (keyBlindOutput U hU σ) ≤ traceDist ρ σ := by
  rw [← keyBlindChannel_applyDensity U hU ρ, ← keyBlindChannel_applyDensity U hU σ]
  exact l3_kraus_traceDist_dpi_via_baseNorm (keyBlindChannel U hU) ρ σ

/-- Key-controlled bipartite unitary `∑_k U_k ⊗ |k⟩⟨k|` acting on system `n` conditioned on key `κ`. -/
def keyControlledUnitary {κ n : Type*} [DecidableEq κ]
    (U : κ → Matrix n n ℂ) : Matrix (n × κ) (n × κ) ℂ :=
  Matrix.of fun a b => if a.2 = b.2 then U a.2 a.1 b.1 else 0

theorem keyControlledUnitary_isUnitary {κ n : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] (U : κ → Matrix n n ℂ) (hU : ∀ k, IsUnitary (U k)) :
    IsUnitary (keyControlledUnitary U) := by
  constructor
  · ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [keyControlledUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      have hprod : (∑ a : n, star (U k₁ a i₁) * U k₁ a i₂) = if i₁ = i₂ then 1 else 0 := by
        have hu := congrFun (congrFun (hU k₁).1 i₁) i₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      have hsum : (∑ a : n, ∑ k : κ,
          star (if k = k₁ then U k a i₁ else 0) * (if k = k₁ then U k a i₂ else 0)) =
          ∑ a : n, star (U k₁ a i₁) * U k₁ a i₂ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single k₁]
        · simp
        · intro k _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
      rw [hsum, hprod]
      by_cases hi : i₁ = i₂
      · subst hi; simp
      · have hp : (i₁, k₁) ≠ (i₂, k₁) := fun h => hi (congrArg Prod.fst h)
        simp [hp, hi]
    · have hp : (i₁, k₁) ≠ (i₂, k₂) := fun h => hk (congrArg Prod.snd h)
      rw [if_neg hp]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : k = k₁
      · simp [h1, hk]
      · simp [h1]
  · ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [keyControlledUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      have hprod : (∑ a : n, U k₁ i₁ a * star (U k₁ i₂ a)) = if i₁ = i₂ then 1 else 0 := by
        have hu := congrFun (congrFun (hU k₁).2 i₁) i₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      have hsum : (∑ a : n, ∑ k : κ,
          (if k₁ = k then U k₁ i₁ a else 0) * star (if k₁ = k then U k₁ i₂ a else 0)) =
          ∑ a : n, U k₁ i₁ a * star (U k₁ i₂ a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single k₁]
        · simp
        · intro k _ hne; simp [Ne.symm hne]
        · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
      rw [hsum, hprod]
      by_cases hi : i₁ = i₂
      · subst hi; simp
      · have hp : (i₁, k₁) ≠ (i₂, k₁) := fun h => hi (congrArg Prod.fst h)
        simp [hp, hi]
    · have hp : (i₁, k₁) ≠ (i₂, k₂) := fun h => hk (congrArg Prod.snd h)
      rw [if_neg hp]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : k₁ = k
      · have h2 : k₂ ≠ k := fun h => hk (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]

/-- **Stinespring Bridge for Key-Blind Scrambling (`keyControlledUnitary_marginals`):**
Tracing out a uniform key register `ω = I / |κ|` after the globally reversible key-controlled
unitary `∑_k U_k ⊗ |k⟩⟨k|` recovers `keyBlindOutput U hU ρ` on the system, leaves the key
marginal unchanged (`ω`), and yields exact Reeb–Wolf local entropy production equal to the
system–key mutual information `Σ = I(S':K') = S(keyBlindOutput U hU ρ) - S(ρ)`. -/
theorem keyControlledUnitary_marginals {κ n : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype n] [DecidableEq n] (U : κ → Matrix n n ℂ) (hU : ∀ k, IsUnitary (U k))
    (ρ : DensityState n) :
    let ω := DensityState.maxMixed κ
    let Uctrl := keyControlledUnitary U
    let hUctrl := keyControlledUnitary_isUnitary U hU
    let ρ' := (unitaryKrausChannel Uctrl hUctrl.1).applyDensity (DensityState.kronecker ρ ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'K := partialTraceA_density ρ'
    ρ'S = keyBlindOutput U hU ρ ∧
    ρ'K = ω ∧
    quantumMutualInfo ρ' = vonNeumannEnt (keyBlindOutput U hU ρ) - vonNeumannEnt ρ ∧
    localEntropyProduction ρ ρ'S ρ'K ω = vonNeumannEnt (keyBlindOutput U hU ρ) - vonNeumannEnt ρ := by
  dsimp only
  let ω := DensityState.maxMixed κ
  let Uctrl := keyControlledUnitary U
  let hUctrl := keyControlledUnitary_isUnitary U hU
  let ρ' := (unitaryKrausChannel Uctrl hUctrl.1).applyDensity (DensityState.kronecker ρ ω)
  let ρ'S := partialTraceB_density ρ'
  let ρ'K := partialTraceA_density ρ'
  have hS : ρ'S = keyBlindOutput U hU ρ := by
    apply DensityState.ext
    ext i j
    change partialTraceB ((unitaryKrausChannel Uctrl hUctrl.1).apply (ρ.mat ⊗ₖ ω.mat)) i j =
      (∑ k : κ, (uniformWeight κ k : ℂ) •
        ((unitaryKrausChannel (U k) (hU k).1).apply ρ.mat)) i j
    rw [unitaryKrausChannel_apply_eq, Matrix.sum_apply]
    simp only [partialTraceB, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kronecker_apply, Uctrl, keyControlledUnitary, Fintype.sum_prod_type, ω,
      DensityState.maxMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, uniformWeight]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [unitaryKrausChannel_apply_eq]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hinner :
        (∑ a : n, ∑ k₂ : κ,
          (∑ b : n, ∑ k₁ : κ,
            (if k = k₁ then U k i b else 0) * (ρ.mat b a * ((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) *
              if k₁ = k₂ then 1 else 0)) *
          star (if k = k₂ then U k j a else 0)) =
        ((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) *
          ∑ a : n, (∑ b : n, U k i b * ρ.mat b a) * star (U k j a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        have hinner2 :
            (∑ b : n, ∑ k₁ : κ,
              (if k = k₁ then U k i b else 0) *
                (ρ.mat b a * ((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) * if k₁ = k then 1 else 0)) =
            ((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) * ∑ b : n, U k i b * ρ.mat b a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single k]
          · simp; ring
          · intro k₁ _ hk₁; simp [Ne.symm hk₁]
          · intro hmem; exact absurd (Finset.mem_univ k) hmem
        rw [hinner2]
        ring
      · intro k₂ _ hk₂; simp [Ne.symm hk₂]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    simpa [mul_assoc] using hinner
  have hK : ρ'K = ω := by
    apply DensityState.ext
    ext k₁ k₂
    change partialTraceA ((unitaryKrausChannel Uctrl hUctrl.1).apply (ρ.mat ⊗ₖ ω.mat)) k₁ k₂ =
      ω.mat k₁ k₂
    rw [unitaryKrausChannel_apply_eq]
    simp only [partialTraceA, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kronecker_apply, Uctrl, keyControlledUnitary, Fintype.sum_prod_type, ω,
      DensityState.maxMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [if_pos rfl, mul_one]
      have hterm : ∀ i : n,
          (∑ a : n, ∑ l₂ : κ,
            (∑ b : n, ∑ l₁ : κ,
              (if k₁ = l₁ then U k₁ i b else 0) *
                (ρ.mat b a * (((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) * if l₁ = l₂ then 1 else 0))) *
            star (if k₁ = l₂ then U k₁ i a else 0)) =
          ((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) *
            ((U k₁ * ρ.mat * (U k₁)ᴴ) i i) := by
        intro i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single k₁]
        · simp only [↓reduceIte]
          have hinner2 :
              (∑ b : n, ∑ l₁ : κ,
                (if k₁ = l₁ then U k₁ i b else 0) *
                  (ρ.mat b a * (((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) * if l₁ = k₁ then 1 else 0))) =
              ((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) * ∑ b : n, U k₁ i b * ρ.mat b a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single k₁]
            · simp; ring
            · intro l₁ _ hl₁; simp [Ne.symm hl₁]
            · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
          rw [hinner2]
          ring
        · intro l₂ _ hl₂; simp [Ne.symm hl₂]
        · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      have htr : ∑ i : n, (U k₁ * ρ.mat * (U k₁)ᴴ) i i = 1 := by
        change (U k₁ * ρ.mat * (U k₁)ᴴ).trace = 1
        rw [Matrix.trace_mul_cycle, (hU k₁).1, Matrix.one_mul, ρ.trace_one]
      rw [htr, mul_one]
    · rw [if_neg hk, mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun l₂ _ => ?_
      by_cases h2 : k₂ = l₂
      · subst h2
        have hzero :
            (∑ b : n, ∑ l₁ : κ,
              (if k₁ = l₁ then U k₁ i b else 0) *
                (ρ.mat b a * (((1 / (Fintype.card κ : ℝ) : ℝ) : ℂ) * if l₁ = k₂ then 1 else 0))) = 0 := by
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun l₁ _ => ?_
          by_cases h1 : k₁ = l₁
          · subst h1; simp [hk]
          · simp [h1]
        rw [hzero, zero_mul]
      · simp [h2]
  have hS_global : vonNeumannEnt ρ' = vonNeumannEnt ρ + vonNeumannEnt ω := by
    rw [vonNeumannEnt_unitary_invariant Uctrl hUctrl, vonNeumannEnt_kronecker]
  have hMI : quantumMutualInfo ρ' = vonNeumannEnt (keyBlindOutput U hU ρ) - vonNeumannEnt ρ := by
    rw [quantumMutualInfo_eq_entropies]
    change vonNeumannEnt ρ'S + vonNeumannEnt ρ'K - vonNeumannEnt ρ' = _
    rw [hS, hK, hS_global]
    ring
  have hsupp : SupportLe ρ'K.mat ω.mat := by
    rw [hK]
    exact supportLe_self ω.mat
  have hDecomp := (exact_quantum_entropy_production Uctrl hUctrl ρ ω hsupp).2.1
  have hSigma : localEntropyProduction ρ ρ'S ρ'K ω =
      vonNeumannEnt (keyBlindOutput U hU ρ) - vonNeumannEnt ρ := by
    change localEntropyProduction ρ ρ'S ρ'K ω = quantumMutualInfo ρ' + umegakiRelEnt ρ'K ω at hDecomp
    rw [hDecomp, hMI, hK, umegakiRelEnt_self, add_zero]
  exact ⟨hS, hK, hMI, hSigma⟩

/-- Concrete 1-qubit Pauli one-time pad unitary family `{I, X, Y, Z}` indexed by `Fin 4`. -/
def pauliOTP : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => pauliX
  | 2 => pauliY
  | 3 => pauliZ

theorem pauliOTP_isUnitary (k : Fin 4) : IsUnitary (pauliOTP k) := by
  fin_cases k
  · exact isUnitary_one
  · exact pauliX_isUnitary
  · exact pauliY_isUnitary
  · exact pauliZ_isUnitary

/-- **Exact 1-Qubit Pauli One-Time Pad Twirl (`pauli_otp_twirl_eq_maxMixed`):**
Averaging uniformly over `{I, X, Y, Z}` maps EVERY 1-qubit density state `ρ` identically to the
maximally mixed state `DensityState.maxMixed (Fin 2)`. -/
theorem pauli_otp_twirl_eq_maxMixed (ρ : DensityState (Fin 2)) :
    keyBlindOutput pauliOTP pauliOTP_isUnitary ρ = DensityState.maxMixed (Fin 2) := by
  have htr : ρ.mat 0 0 + ρ.mat 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using ρ.trace_one
  apply DensityState.ext
  ext i j
  change (∑ k : Fin 4, (uniformWeight (Fin 4) k : ℂ) •
      ((unitaryKrausChannel (pauliOTP k) (pauliOTP_isUnitary k).1).apply ρ.mat)) i j =
    (DensityState.maxMixed (Fin 2)).mat i j
  rw [Matrix.sum_apply, Fin.sum_univ_four]
  simp only [Matrix.smul_apply, smul_eq_mul, uniformWeight, Fintype.card_fin,
    unitaryKrausChannel_apply_eq, pauliOTP, DensityState.maxMixed, Matrix.conjTranspose_one,
    pauliX_isHermitian.eq, pauliY_isHermitian.eq, pauliZ_isHermitian.eq,
    Matrix.one_mul, Matrix.mul_one]
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · linear_combination (1 / 2 : ℂ) * htr - (1 / 4 : ℂ) * ρ.mat 1 1 * Complex.I_sq
  · linear_combination (1 / 4 : ℂ) * ρ.mat 1 0 * Complex.I_sq
  · linear_combination (1 / 4 : ℂ) * ρ.mat 0 1 * Complex.I_sq
  · linear_combination (1 / 2 : ℂ) * htr - (1 / 4 : ℂ) * ρ.mat 0 0 * Complex.I_sq

/-- **Key-Known Preservation vs. Key-Blind Complete Hiding (`pauli_otp_key_blind_indistinguishable`):**
For any two qubit states `ρ, σ`, every individual Pauli OTP key preserves their exact trace
distance, whereas without the key both map identically to `I/2` (trace distance `0`). -/
theorem pauli_otp_key_blind_indistinguishable (ρ σ : DensityState (Fin 2)) :
    (∀ k : Fin 4,
      traceDist ((unitaryKrausChannel (pauliOTP k) (pauliOTP_isUnitary k).1).applyDensity ρ)
        ((unitaryKrausChannel (pauliOTP k) (pauliOTP_isUnitary k).1).applyDensity σ) =
        traceDist ρ σ) ∧
    keyBlindOutput pauliOTP pauliOTP_isUnitary ρ = keyBlindOutput pauliOTP pauliOTP_isUnitary σ ∧
    traceDist (keyBlindOutput pauliOTP pauliOTP_isUnitary ρ)
      (keyBlindOutput pauliOTP pauliOTP_isUnitary σ) = 0 := by
  have heq : keyBlindOutput pauliOTP pauliOTP_isUnitary ρ =
      keyBlindOutput pauliOTP pauliOTP_isUnitary σ := by
    rw [pauli_otp_twirl_eq_maxMixed ρ, pauli_otp_twirl_eq_maxMixed σ]
  refine ⟨fun k => (keyed_unitary_globally_reversible pauliOTP pauliOTP_isUnitary k ρ σ).2.2,
    heq, ?_⟩
  rw [heq]
  exact traceDist_self _

/-- **Quantum One-Time Pad Horizon Bridge (`pauli_otp_globally_pure_locally_maxMixed`):**
Acting on `|0⟩⟨0|` (`CausalFlowPhysics.ket0State`):
1. Every individual key `k : Fin 4` evolves `|0⟩⟨0|` unitarily into a pure state (`vonNeumannEnt = 0`),
   globally invertible in one step by `(pauliOTP k)ᴴ`;
2. Yet averaging uniformly over the unknown key `k` yields `DensityState.maxMixed (Fin 2)` with
   strictly positive von Neumann entropy `Real.log 2 > 0`. -/
theorem pauli_otp_globally_pure_locally_maxMixed :
    (∀ k : Fin 4,
      vonNeumannEnt ((unitaryKrausChannel (pauliOTP k) (pauliOTP_isUnitary k).1).applyDensity
        CausalFlowPhysics.ket0State) = 0 ∧
      (unitaryKrausChannel (pauliOTP k)ᴴ (pauliOTP_isUnitary k).conjTranspose.1).applyDensity
        ((unitaryKrausChannel (pauliOTP k) (pauliOTP_isUnitary k).1).applyDensity
          CausalFlowPhysics.ket0State) = CausalFlowPhysics.ket0State) ∧
    keyBlindOutput pauliOTP pauliOTP_isUnitary CausalFlowPhysics.ket0State =
      DensityState.maxMixed (Fin 2) ∧
    vonNeumannEnt (keyBlindOutput pauliOTP pauliOTP_isUnitary CausalFlowPhysics.ket0State) =
      Real.log 2 ∧
    0 < vonNeumannEnt (keyBlindOutput pauliOTP pauliOTP_isUnitary CausalFlowPhysics.ket0State) := by
  have hS0 : vonNeumannEnt CausalFlowPhysics.ket0State = 0 :=
    vonNeumannEnt_pure CausalFlowPhysics.ket0 CausalFlowPhysics.ket0_norm
  have hbranch : ∀ k : Fin 4,
      vonNeumannEnt ((unitaryKrausChannel (pauliOTP k) (pauliOTP_isUnitary k).1).applyDensity
        CausalFlowPhysics.ket0State) = 0 ∧
      (unitaryKrausChannel (pauliOTP k)ᴴ (pauliOTP_isUnitary k).conjTranspose.1).applyDensity
        ((unitaryKrausChannel (pauliOTP k) (pauliOTP_isUnitary k).1).applyDensity
          CausalFlowPhysics.ket0State) = CausalFlowPhysics.ket0State := by
    intro k
    have hrev := keyed_unitary_globally_reversible pauliOTP pauliOTP_isUnitary k
      CausalFlowPhysics.ket0State CausalFlowPhysics.ket0State
    exact ⟨hrev.1.trans hS0, hrev.2.1⟩
  have htwirl : keyBlindOutput pauliOTP pauliOTP_isUnitary CausalFlowPhysics.ket0State =
      DensityState.maxMixed (Fin 2) :=
    pauli_otp_twirl_eq_maxMixed CausalFlowPhysics.ket0State
  have hSmax : vonNeumannEnt (keyBlindOutput pauliOTP pauliOTP_isUnitary
      CausalFlowPhysics.ket0State) = Real.log 2 := by
    rw [htwirl, vonNeumannEnt_maxMixed]
    norm_num
  have hpos : 0 < vonNeumannEnt (keyBlindOutput pauliOTP pauliOTP_isUnitary
      CausalFlowPhysics.ket0State) := by
    rw [hSmax]
    exact Real.log_pos (by norm_num)
  exact ⟨hbranch, htwirl, hSmax, hpos⟩

/-- **Stinespring Entropy Production of Key-Blind Pauli Scrambling
(`pauli_otp_stinespring_entropy_production`):**
Coupling `|0⟩⟨0|` to a maximally mixed 2-bit key register `ω = I / 4` via
`keyControlledUnitary pauliOTP` yields local marginal `I / 2`, unchanged key marginal `I / 4`,
and exact Reeb–Wolf local entropy production equal to leaked system–key mutual information
`Σ = I(S':K') = Real.log 2 > 0`. -/
theorem pauli_otp_stinespring_entropy_production :
    let ω := DensityState.maxMixed (Fin 4)
    let Uctrl := keyControlledUnitary pauliOTP
    let hUctrl := keyControlledUnitary_isUnitary pauliOTP pauliOTP_isUnitary
    let ρ' := (unitaryKrausChannel Uctrl hUctrl.1).applyDensity
      (DensityState.kronecker CausalFlowPhysics.ket0State ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'K := partialTraceA_density ρ'
    ρ'S = DensityState.maxMixed (Fin 2) ∧
    ρ'K = ω ∧
    quantumMutualInfo ρ' = Real.log 2 ∧
    localEntropyProduction CausalFlowPhysics.ket0State ρ'S ρ'K ω = Real.log 2 ∧
    0 < localEntropyProduction CausalFlowPhysics.ket0State ρ'S ρ'K ω := by
  have hm := keyControlledUnitary_marginals pauliOTP pauliOTP_isUnitary CausalFlowPhysics.ket0State
  have htwirl := pauli_otp_globally_pure_locally_maxMixed
  have hS0 : vonNeumannEnt CausalFlowPhysics.ket0State = 0 :=
    vonNeumannEnt_pure CausalFlowPhysics.ket0 CausalFlowPhysics.ket0_norm
  refine ⟨hm.1.trans htwirl.2.1, hm.2.1, ?_, ?_, ?_⟩
  · rw [hm.2.2.1, htwirl.2.2.1, hS0, sub_zero]
  · rw [hm.2.2.2, htwirl.2.2.1, hS0, sub_zero]
  · rw [hm.2.2.2, htwirl.2.2.1, hS0, sub_zero]
    exact Real.log_pos (by norm_num)

end ComputationalArrow
