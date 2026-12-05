import CausalFlowPhysics.InternalEntropyProduction
import QuantumOperatorLayer.Dephasing
import QuantumOperatorLayer.CommutingBroadcast
import QuantumOperatorLayer.SubalgebraBoundary
import Becoming.LeastLoss

/-!
# Bridge 2: Unitary Pointer-Basis Decoherence → Classical `L2` Emergence & Commutant Blindness

Part of `CausalFlowPhysics` (Row `CFP1`, 3 December 2026). Connects Bridge 1's composite
reversible unitary `(S ⊗ E, U)` directly to `LayerJoins.Dephasing.pinch`, classical
`OperationalSpace.Models.QuantumL3.l3_commutative_recovers_l2`, Barnum commuting broadcasting
(`OperationalSpace.Quantum.commuting_density_broadcastable`), `QuantumOperatorLayer.SubalgebraBoundary`,
and `Becoming.LeastLoss`:

1. **Controlled Pointer-Basis Unitary Einselection:**
   `pointerControlledUnitary V` (`U = ∑_i |i⟩⟨i|_S ⊗ V_i^(E)`) is strictly unitary
   (`pointerControlledUnitary_isUnitary`), preserving global entropy and distinguishability.
2. **Exact Off-Diagonal Decoherence Factor Law (`pointer_decoherence_entry_law`):**
   `(Φ_{U,ω}(ρ))_{i,j} = Tr(V_jᴴ V_i ω) · ρ_{i,j}`, leaving all pointer populations `ρ_{i,i}`
   invariant (`pointer_decoherence_diag_preserved`).
3. **Orthogonal Environment Records ⇒ Exact Classical `L2` World:**
   Under `OrthogonalEnvRecords V ω` (`∀ i ≠ j, Tr(V_jᴴ V_i ω) = 0`), the induced Stinespring
   local channel coincides identically with complete basis dephasing `LayerJoins.pinch`
   (`orthogonal_records_eq_pinch`), embedding outputs isometrically into classical `L2`
   (`orthogonal_records_traceDist_eq_tvDist`), making every pair of pulled-back quantum effects
   jointly compatible (`orthogonal_records_effects_joint_compatible`), and making every pair of
   output states jointly broadcastable (`orthogonal_records_states_broadcastable`).
4. **Joint Bridge-1 × Bridge-2 Positive-Entropy Einselection Witness (`cz_einselection_entropy_and_classicality`):**
   On 2-qubit controlled-`Z` (`V 0 = 1, V 1 = Z`) with `ω = I/2` (`IsPosDef`) and input `|+⟩⟨+|`,
   global entropy is conserved (`S = log 2`), local state collapses from pure (`S = 0`) to
   maximally mixed (`S = log 2`), local Reeb–Wolf entropy production equals exact leaked mutual
   information `Σ = I(S':E') = Real.log 2 > 0`, AND the local channel equals exact classical `pinch`.
5. **Partial-Decoherence Sharpness Wall (`cz_partial_decoherence_wall`):**
   With biased environment `ω = diag(3/4, 1/4)`, the off-diagonal damping factor is `1/2 ≠ 0`,
   retaining half of the `|+⟩` coherence (`≠ pinch`), proving `OrthogonalEnvRecords` cannot be dropped.
6. **Discrete Counting Shadow & Commutant Blindness:**
   Links the same subsystem-vs-environment split to `Becoming.Law.Lossless.narrowing_spreads`
   (0-axiom phase-space expansion) and `QuantumOperatorLayer.SubalgebraBoundary` commutant blindness.

All declarations are named and non-private, avoid `lemma`/`class`/`opaque`/`partial`/`sorry`/
`admit`/`axiom`/`unsafe`/`native_decide`, and depend only on Lean's three standard axioms.
-/

namespace CausalFlowPhysics

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer
open QuantumMultiBody
open OperationalSpace
open OperationalSpace.Models.QuantumL3
open OperationalSpace.Quantum
open UmegakiDPI
open LayerJoins

/-! ## Section 1: Controlled Pointer-Basis Unitary & Exact Decoherence Law -/

/-- Pointer-basis controlled unitary `U = ∑_i |i⟩⟨i|_S ⊗ V_i^(E)` on `s × e`. -/
def pointerControlledUnitary {s e : Type*} [DecidableEq s]
    (V : s → Matrix e e ℂ) : Matrix (s × e) (s × e) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then V a.1 a.2 b.2 else 0

theorem pointerControlledUnitary_isUnitary {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i)) :
    IsUnitary (pointerControlledUnitary V) := by
  constructor
  · ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [pointerControlledUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Finset.sum_eq_single i₁]
      · have hprod : (∑ k : e, star (V i₁ k j₁) * V i₁ k j₂) = if j₁ = j₂ then 1 else 0 := by
          have hu := congrFun (congrFun (hV i₁).1 j₁) j₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
        by_cases hj : j₁ = j₂
        · subst hj; simpa using hprod
        · have hp : (i₁, j₁) ≠ (i₁, j₂) := fun h => hj (congrArg Prod.snd h)
          simpa [hp, hj] using hprod
      · intro i _ hne
        refine Finset.sum_eq_zero fun k _ => by simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
    · have hp : (i₁, j₁) ≠ (i₂, j₂) := fun h => hi (congrArg Prod.fst h)
      rw [if_neg hp]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : i = i₁
      · simp [h1, hi]
      · simp [h1]
  · ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [pointerControlledUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Finset.sum_eq_single i₁]
      · have hprod : (∑ k : e, V i₁ j₁ k * star (V i₁ j₂ k)) = if j₁ = j₂ then 1 else 0 := by
          have hu := congrFun (congrFun (hV i₁).2 j₁) j₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
        by_cases hj : j₁ = j₂
        · subst hj; simpa using hprod
        · have hp : (i₁, j₁) ≠ (i₁, j₂) := fun h => hj (congrArg Prod.snd h)
          simpa [hp, hj] using hprod
      · intro i _ hne
        refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
    · have hp : (i₁, j₁) ≠ (i₂, j₂) := fun h => hi (congrArg Prod.fst h)
      rw [if_neg hp]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : i₁ = i
      · have h2 : i₂ ≠ i := fun h => hi (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]

/-- Environment overlap decoherence factor `c_{i,j} = Tr(V_jᴴ V_i ω)`. -/
noncomputable def decoherenceFactor {s e : Type*} [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (ω : DensityState e) (i j : s) : ℂ :=
  ((V j)ᴴ * V i * ω.mat).trace

theorem decoherenceFactor_diag {s e : Type*} [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i)) (ω : DensityState e) (i : s) :
    decoherenceFactor V ω i i = 1 := by
  unfold decoherenceFactor
  rw [(hV i).1, Matrix.one_mul, ω.trace_one]

/-- **Exact Pointer-Basis Off-Diagonal Decoherence Law (`pointer_decoherence_entry_law`):**
Under `U = ∑_i |i⟩⟨i| ⊗ V_i`, the induced local channel multiplies entry `(i, j)` of any matrix `X`
by the environment record overlap `decoherenceFactor V ω i j = Tr(V_jᴴ V_i ω)`. -/
theorem pointer_decoherence_entry_law {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (X : Matrix s s ℂ) (i j : s) :
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).apply X i j =
      decoherenceFactor V ω i j * X i j := by
  rw [stinespringLocalChannel_apply]
  simp only [partialTraceB, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kronecker_apply, pointerControlledUnitary, Fintype.sum_prod_type]
  have hinner : ∀ k : e,
      (∑ a : s, ∑ b : e,
        (∑ c : s, ∑ d : e,
          (if i = c then V i k d else 0) * (X c a * ω.mat d b)) *
        star (if j = a then V j k b else 0)) =
      (∑ b : e, ∑ d : e, star (V j k b) * V i k d * ω.mat d b) * X i j := by
    intro k
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by simp; ring
      · intro c _ hc; refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hc]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  calc
    ∑ k : e, ∑ a : s, ∑ b : e,
        (∑ c : s, ∑ d : e,
          (if i = c then V i k d else 0) * (X c a * ω.mat d b)) *
        star (if j = a then V j k b else 0)
        = ∑ k : e, (∑ b : e, ∑ d : e, star (V j k b) * V i k d * ω.mat d b) * X i j :=
      Finset.sum_congr rfl fun k _ => hinner k
    _ = (∑ k : e, ∑ b : e, ∑ d : e, star (V j k b) * V i k d * ω.mat d b) * X i j :=
      (Finset.sum_mul _ _ _).symm
    _ = decoherenceFactor V ω i j * X i j := by
      congr 1
      unfold decoherenceFactor
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      calc
        ∑ k : e, ∑ b : e, ∑ d : e, star (V j k b) * V i k d * ω.mat d b
            = ∑ b : e, ∑ k : e, ∑ d : e, star (V j k b) * V i k d * ω.mat d b :=
          Finset.sum_comm
        _ = ∑ b : e, ∑ d : e, ∑ k : e, star (V j k b) * V i k d * ω.mat d b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b : e, ∑ d : e, (∑ k : e, star (V j k b) * V i k d) * ω.mat d b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            (Finset.sum_mul _ _ _).symm

theorem pointer_decoherence_diag_preserved {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (X : Matrix s s ℂ) (i : s) :
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).apply X i i = X i i := by
  rw [pointer_decoherence_entry_law V hV ω X i i, decoherenceFactor_diag V hV ω i, one_mul]

/-! ## Section 2: Orthogonal Environment Records ⇒ Exact Classical `L2` World -/

/-- Environment records distinguish distinct pointer states when `Tr(V_jᴴ V_i ω) = 0` for `i ≠ j`. -/
def OrthogonalEnvRecords {s e : Type*} [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (ω : DensityState e) : Prop :=
  ∀ i j : s, i ≠ j → decoherenceFactor V ω i j = 0

/-- **Orthogonal Environment Records Equal Exact Basis Dephasing (`orthogonal_records_eq_pinch`):**
Whenever `OrthogonalEnvRecords V ω` holds, the Stinespring local channel induced by the global
unitary `pointerControlledUnitary V` equals `LayerJoins.pinch` identically on all matrices and
maps every density state to the diagonal classical state `diagState (diagDist ρ)`. -/
theorem orthogonal_records_eq_pinch_apply {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (hOrth : OrthogonalEnvRecords V ω) (X : Matrix s s ℂ) :
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).apply X = pinch.apply X := by
  rw [pinch_apply]
  ext i j
  rw [pointer_decoherence_entry_law V hV ω X i j]
  by_cases hij : i = j
  · subst hij
    rw [decoherenceFactor_diag V hV ω i, one_mul, Matrix.diagonal_apply_eq]
    rfl
  · rw [hOrth i j hij, zero_mul, Matrix.diagonal_apply_ne _ hij]

theorem orthogonal_records_eq_pinch {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (hOrth : OrthogonalEnvRecords V ω) (ρ : DensityState s) :
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ =
      pinch.applyDensity ρ ∧
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ =
      diagState (diagDist ρ) := by
  have h1 : (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ = pinch.applyDensity ρ :=
    DensityState.ext (orthogonal_records_eq_pinch_apply V hV ω hOrth ρ.mat)
  exact ⟨h1, h1.trans (pinch_state ρ)⟩

/-- **Isometric Emergence of Classical Total Variation Distance:**
Under orthogonal environment records, trace distance between locally evolved quantum states
equals the classical `L2` total variation distance between their pointer-basis distributions. -/
theorem orthogonal_records_traceDist_eq_tvDist {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (hOrth : OrthogonalEnvRecords V ω) (ρ σ : DensityState s) :
    traceDist
      ((stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ)
      ((stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity σ) =
      ObservationalFidelity.tvDist (diagDist ρ) (diagDist σ) := by
  rw [(orthogonal_records_eq_pinch V hV ω hOrth ρ).1,
    (orthogonal_records_eq_pinch V hV ω hOrth σ).1]
  exact pinch_traceDist ρ σ

/-- **Emergent Classical Joint-Effect Compatibility:**
Any two quantum effects (even noncommuting Pauli `X, Z`) pulled back through a pointer-basis
channel with orthogonal environment records admit a joint classical effect table. -/
theorem orthogonal_records_effects_joint_compatible {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (hOrth : OrthogonalEnvRecords V ω)
    (e₁ e₂ : Effect (quantumBaseNormSpace s)) :
    let Φ := krausPositiveUnitMap
      (stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω)
    BinaryEffectCompatible (quantumBaseNormSpace s) (e₁.pullback Φ) (e₂.pullback Φ) := by
  dsimp only
  have hchan : krausPositiveUnitMap
      (stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω) =
      krausPositiveUnitMap (pinch (n := s)) := by
    have extMap (a b : PositiveUnitMap (quantumBaseNormSpace s) (quantumBaseNormSpace s))
        (h : a.map = b.map) : a = b := by
      cases a; cases b; cases h; rfl
    apply extMap
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    exact orthogonal_records_eq_pinch_apply V hV ω hOrth X.1
  rw [hchan]
  exact pinched_effects_joint e₁ e₂

/-- **Emergent Classical Broadcastability:**
Any two quantum states (even noncommuting `|0⟩, |+⟩`) after orthogonal-record pointer decoherence
commute and become jointly broadcastable via `OperationalSpace.Quantum.commuting_density_broadcastable`. -/
theorem orthogonal_records_states_broadcastable {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (hOrth : OrthogonalEnvRecords V ω) (ρ σ : DensityState s) :
    let ρ' := (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ
    let σ' := (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity σ
    ρ'.mat * σ'.mat = σ'.mat * ρ'.mat ∧
    ∃ Φ : KrausChannel (Fin (Fintype.card s)) s (s × s),
      partialTraceB_density (Φ.applyDensity ρ') = ρ' ∧
      partialTraceA_density (Φ.applyDensity ρ') = ρ' ∧
      partialTraceB_density (Φ.applyDensity σ') = σ' ∧
      partialTraceA_density (Φ.applyDensity σ') = σ' := by
  dsimp only
  have hρ := (orthogonal_records_eq_pinch V hV ω hOrth ρ).2
  have hσ := (orthogonal_records_eq_pinch V hV ω hOrth σ).2
  have hcomm :
      ((stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ).mat *
      ((stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity σ).mat =
      ((stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity σ).mat *
      ((stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ).mat := by
    rw [hρ, hσ, diagState_mat, diagState_mat, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  refine ⟨hcomm, ?_⟩
  obtain ⟨Φ, ⟨hB1, hA1⟩, hB2, hA2⟩ := commuting_density_broadcastable _ _ hcomm
  exact ⟨Φ, hB1, hA1, hB2, hA2⟩

/-! ## Section 3: Joint Bridge-1 × Bridge-2 Witness (`CZ` + `I/2`) & Partial-Decoherence Wall -/

/-- Two-qubit controlled-`Z` environment unitary family: `V 0 = I`, `V 1 = Z`. -/
def czFamily : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => bellPauliZ

theorem czFamily_isUnitary (i : Fin 2) : IsUnitary (czFamily i) := by
  fin_cases i
  · exact isUnitary_one
  · change IsUnitary bellPauliZ
    exact ⟨by rw [bellPauliZ_isHermitian.eq, bellPauliZ_sq],
           by rw [bellPauliZ_isHermitian.eq, bellPauliZ_sq]⟩

/-- Controlled-`Z` global unitary on `Fin 2 × Fin 2`. -/
def czUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pointerControlledUnitary czFamily

theorem czUnitary_isUnitary : IsUnitary czUnitary :=
  pointerControlledUnitary_isUnitary czFamily czFamily_isUnitary

theorem czFamily_decoherenceFactor_diag (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    decoherenceFactor czFamily (biasedQubitDiag p hp0 hp1) 0 1 = ((2 * p - 1 : ℝ) : ℂ) ∧
    decoherenceFactor czFamily (biasedQubitDiag p hp0 hp1) 1 0 = ((2 * p - 1 : ℝ) : ℂ) := by
  have hz : (bellPauliZ * (biasedQubitDiag p hp0 hp1).mat).trace = ((2 * p - 1 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp [bellPauliZ, biasedQubitDiag, diagState_mat, qubitDist]
    ring
  constructor
  · change ((bellPauliZᴴ * 1) * _).trace = _
    simpa only [bellPauliZ_isHermitian.eq, Matrix.mul_one] using hz
  · change (((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * bellPauliZ) * _).trace = _
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul] using hz

theorem maxMixed_fin2_eq_biasedHalf :
    DensityState.maxMixed (Fin 2) = biasedQubitDiag (1 / 2) (by norm_num) (by norm_num) := by
  apply DensityState.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [DensityState.maxMixed, biasedQubitDiag, diagState_mat, qubitDist]

theorem czFamily_orthogonal_on_maxMixed :
    OrthogonalEnvRecords czFamily (DensityState.maxMixed (Fin 2)) := by
  intro i j hij
  rw [maxMixed_fin2_eq_biasedHalf]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact (czFamily_decoherenceFactor_diag (1 / 2) (by norm_num) (by norm_num)).1.trans (by norm_num)
  · exact (czFamily_decoherenceFactor_diag (1 / 2) (by norm_num) (by norm_num)).2.trans (by norm_num)
  · exact absurd rfl hij

/-- Pure `|+⟩` qubit vector `(1/√2, 1/√2)`. -/
noncomputable def ketPlus : Fin 2 → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]

theorem ketPlus_norm : star ketPlus ⬝ᵥ ketPlus = 1 := by
  have hs2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, inv_sqrt_two_sq]; norm_num
  simp only [ketPlus, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal, hs2]
  norm_num

/-- Pure qubit state `|+⟩⟨+|`. -/
noncomputable def ketPlusState : DensityState (Fin 2) :=
  DensityState.pure ketPlus ketPlus_norm

theorem ketPlusState_mat_entry (i j : Fin 2) : ketPlusState.mat i j = (1 / 2 : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simpa [ketPlusState, DensityState.pure, ketPlus] using inv_sqrt_two_inv_C

/-- **Joint Bridge-1 × Bridge-2 Witness (`cz_einselection_entropy_and_classicality`):**
On 2-qubit controlled-`Z` acting on `|+⟩⟨+| ⊗ (I/2)` (where `ω = I/2` is `IsPosDef`):
1. Global entropy is strictly conserved (`S(ρ') = Real.log 2 = S(|+⟩) + S(I/2)`);
2. Locally, the system state collapses from pure (`S = 0`) to maximally mixed `I/2`
   (`S = Real.log 2`), equal to `pinch |+⟩⟨+|` (exact classical `L2` emergence);
3. Environment marginal stays `I/2` (zero bath displacement, zero heat flow);
4. Emergent local Reeb–Wolf entropy production equals exact leaked system–environment mutual
   information: `Σ = I(S':E') = Real.log 2 > 0`. -/
theorem cz_einselection_entropy_and_classicality :
    let ω := DensityState.maxMixed (Fin 2)
    let ρ' := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
      (DensityState.kronecker ketPlusState ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    vonNeumannEnt ρ' = Real.log 2 ∧
    ρ'S = ω ∧
    ρ'S = pinch.applyDensity ketPlusState ∧
    ρ'E = ω ∧
    quantumMutualInfo ρ' = Real.log 2 ∧
    localEntropyProduction ketPlusState ρ'S ρ'E ω = Real.log 2 ∧
    0 < localEntropyProduction ketPlusState ρ'S ρ'E ω := by
  dsimp only
  let ω := DensityState.maxMixed (Fin 2)
  let ρ' := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
    (DensityState.kronecker ketPlusState ω)
  let ρ'S := partialTraceB_density ρ'
  let ρ'E := partialTraceA_density ρ'
  have hS_ω : vonNeumannEnt ω = Real.log 2 := by
    rw [vonNeumannEnt_maxMixed]; norm_num
  have hS_plus : vonNeumannEnt ketPlusState = 0 := vonNeumannEnt_pure ketPlus ketPlus_norm
  have hS_global : vonNeumannEnt ρ' = Real.log 2 := by
    rw [vonNeumannEnt_unitary_invariant czUnitary czUnitary_isUnitary,
      vonNeumannEnt_kronecker, hS_plus, hS_ω, zero_add]
  have hρ'S_eq_pinch : ρ'S = pinch.applyDensity ketPlusState := by
    have hst := stinespringLocalChannel_applyDensity czUnitary czUnitary_isUnitary.1 ω ketPlusState
    exact hst.symm.trans (orthogonal_records_eq_pinch czFamily czFamily_isUnitary ω
      czFamily_orthogonal_on_maxMixed ketPlusState).1
  have hρ'S_eq_ω : ρ'S = ω := by
    rw [hρ'S_eq_pinch]
    apply DensityState.ext
    change pinch.apply ketPlusState.mat = ω.mat
    rw [pinch_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ketPlusState_mat_entry, ω, DensityState.maxMixed]
  have hρ'E_eq_ω : ρ'E = ω := by
    apply DensityState.ext
    ext j₁ j₂
    change partialTraceA ((unitaryKrausChannel czUnitary czUnitary_isUnitary.1).apply
      (ketPlusState.mat ⊗ₖ ω.mat)) j₁ j₂ = ω.mat j₁ j₂
    rw [unitaryKrausChannel_apply_eq]
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp [partialTraceA, czUnitary, pointerControlledUnitary, czFamily, bellPauliZ,
        ketPlusState_mat_entry, ω, DensityState.maxMixed, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  have hI : quantumMutualInfo ρ' = Real.log 2 := by
    calc
      _ = vonNeumannEnt ρ'S + vonNeumannEnt ρ'E - vonNeumannEnt ρ' := quantumMutualInfo_eq_entropies _
      _ = _ := by rw [hρ'S_eq_ω, hρ'E_eq_ω, hS_ω, hS_global]; ring
  have hE_supp : SupportLe ρ'E.mat ω.mat := by rw [hρ'E_eq_ω]; exact supportLe_self _
  have hRW := (exact_quantum_entropy_production czUnitary czUnitary_isUnitary ketPlusState ω hE_supp).2.1
  have hSigma : localEntropyProduction ketPlusState ρ'S ρ'E ω = Real.log 2 := by
    change localEntropyProduction ketPlusState ρ'S ρ'E ω =
      quantumMutualInfo ρ' + umegakiRelEnt ρ'E ω at hRW
    rw [hRW, hI, hρ'E_eq_ω, umegakiRelEnt_self, add_zero]
  have hpos : 0 < localEntropyProduction ketPlusState ρ'S ρ'E ω := by
    rw [hSigma]; exact Real.log_pos (by norm_num)
  exact ⟨hS_global, hρ'S_eq_ω, hρ'S_eq_pinch, hρ'E_eq_ω, hI, hSigma, hpos⟩

/-- **Partial-Decoherence Sharpness Wall (`cz_partial_decoherence_wall`):**
When the environment is biased (`ω = diag(3/4, 1/4)`), `decoherenceFactor = 1/2 ≠ 0`, so the
local output retains off-diagonal coherence `(1/4 ≠ 0)` and strictly differs from classical `pinch`.
Thus `OrthogonalEnvRecords` cannot be dropped from `orthogonal_records_eq_pinch`. -/
theorem cz_partial_decoherence_wall :
    let ω := biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
    let out := (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 ω).applyDensity ketPlusState
    decoherenceFactor czFamily ω 0 1 = (1 / 2 : ℂ) ∧
    out.mat 0 1 = (1 / 4 : ℂ) ∧
    out ≠ pinch.applyDensity ketPlusState := by
  dsimp only
  let ω := biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
  let out := (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 ω).applyDensity ketPlusState
  have hc : decoherenceFactor czFamily ω 0 1 = (1 / 2 : ℂ) := by
    rw [(czFamily_decoherenceFactor_diag (3 / 4) (by norm_num) (by norm_num)).1]
    norm_num
  have hentry : out.mat 0 1 = (1 / 4 : ℂ) := by
    change (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 ω).apply ketPlusState.mat 0 1 = _
    exact (pointer_decoherence_entry_law czFamily czFamily_isUnitary ω ketPlusState.mat 0 1).trans
      (by rw [hc, ketPlusState_mat_entry]; norm_num)
  have hne : out ≠ pinch.applyDensity ketPlusState := by
    intro heq
    have h01 := congrFun (congrFun (congrArg DensityState.mat heq) 0) 1
    change out.mat 0 1 = (pinch.apply ketPlusState.mat) 0 1 at h01
    rw [hentry, pinch_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h01
    norm_num at h01
  exact ⟨hc, hentry, hne⟩

/-! ## Section 4: Discrete Counting Shadow (`Becoming.LeastLoss`) & Subalgebra Blindness -/

/-- **Discrete Phase-Space Shadow of Environment Record Expansion:**
Under any lossless global step (`Becoming.Law.Lossless next`), if `k` distinct global states are
compressed into `ps` subsystem states while separated by `(part, rest)`, the environment `rest`
must occupy at least `k / ps.length` states (`Becoming.Law.Lossless.narrowing_spreads`). -/
theorem lossless_global_compression_expands_environment
    {S P E : Type} {next : S → S} (hLossless : Becoming.Law.Lossless next)
    {part : S → P} {rest : S → E}
    (hApart : ∀ x y : S, part x = part y → rest x = rest y → x = y)
    {xs : List S} (hDist : Becoming.Distinct xs)
    (n : Nat) {ps : List P} {es : List E}
    (hParts : ∀ x, x ∈ xs → part (Becoming.Law.orbit next x n) ∈ ps)
    (hRests : ∀ x, x ∈ xs → rest (Becoming.Law.orbit next x n) ∈ es) :
    xs.length ≤ ps.length * es.length := by
  by_cases empty : xs = []
  · simp [empty]
  have nodup : xs.Nodup := by
    clear hParts hRests empty
    induction xs with
    | nil => simp
    | cons x tail ih => exact List.nodup_cons.mpr ⟨hDist.1, ih hDist.2⟩
  obtain ⟨base, _⟩ := List.exists_mem_of_ne_nil xs empty
  let atIndex (i : Nat) : S := if hi : i < xs.length then xs[i] else base
  apply Nat.le_of_not_gt (hLossless.narrowing_spreads (h := atIndex) hApart ?_ n ?_ ?_)
  · intro i j hij hj heq
    simp only [atIndex, dif_pos (hij.trans hj), dif_pos hj] at heq
    exact hij.ne (nodup.getElem_inj_iff.mp heq)
  · intro i hi
    simpa only [atIndex, dif_pos hi] using hParts xs[i] (List.getElem_mem hi)
  · intro i hi
    simpa only [atIndex, dif_pos hi] using hRests xs[i] (List.getElem_mem hi)

/-- **Local Subalgebra Commutant-Drain Blindness & Widening Healing:**
In a Type I two-sector observable subalgebra `A` (`SubalgebraBoundary`), there exist global states
indistinguishable to every local observable in `A` yet split across an `A'`-local commutant drain,
while widening the algebra heals the blindness (`commutant_drain_blind_to_local`,
`widening_subalgebra_heals_blindness`). -/
theorem subalgebra_commutant_blindness_and_healing
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {I J : Λ → Type*} [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (i₀ : I α₀) (j₀ j₁ : J α₀) (hne : j₀ ≠ j₁) :
    ∃ (ρ σ : DensityState (SectorIdx I J)),
      (∀ O ∈ localSubalgebra I J, (O * ρ.mat).trace = (O * σ.mat).trace) ∧
      ∃ (C : Matrix (SectorIdx I J) (SectorIdx I J) ℂ),
        C ∈ commutantSubalgebra I J ∧
        (C * ρ.mat).trace ≠ (C * σ.mat).trace := by
  let atIndex (x : SectorIdx I J) : DensityState (SectorIdx I J) :=
    ⟨basisProj x, sharp_isPosSemidef (basisProj_isHermitian x) (basisProj_mul_self x), by
      simp [basisProj, Matrix.trace_diagonal]⟩
  have readIndex (O : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) (x : SectorIdx I J) :
      (O * (atIndex x).mat).trace = O x x := by
    simp [atIndex, basisProj, Matrix.trace, Matrix.diag, Matrix.mul_diagonal, mul_ite]
  let x : SectorIdx I J := ⟨α₀, (i₀, j₀)⟩
  let y : SectorIdx I J := ⟨α₀, (i₀, j₁)⟩
  refine ⟨atIndex x, atIndex y, ?_, commutantElem I J α₀ j₀ j₀,
    commutantElem_mem I J α₀ j₀ j₀, ?_⟩
  · intro O hO
    rw [readIndex, readIndex]
    exact (show IsLocalMatrix I J O from hO).2.2 α₀ i₀ i₀ j₀ j₁
  · simp [readIndex, x, y, commutantElem_apply_same, Ne.symm hne]

end CausalFlowPhysics
