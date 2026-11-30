import UniversalKernel.UniversalLaws
import ObservationalFidelity
import QuantumOperatorLayer
import OperationalSpace.Models.QuantumL3

/-!
# Four Classicality Separations — Tier +1 Classical/Commutative Separation (`UniversalKernel.ClassicalitySeparations`)

Phase C2 + Wave 1 Core Kernel II Downward Inversion, 27–28 November 2026. Separates
**four distinct Tier +1 predicates** (never conflated via `OR`, since separable quantum states
already satisfy `CHSH ≤ 2` and single-state marginals admit product couplings):

1. **`JointPOVMCompatiblePair`:** Joint positive operator-valued measurement realizing two
   prescribed projective measurements cleanly (`commuting_observables_joint_dist` holds vs.
   `pauli_xz_no_joint_povm` fails for `[X, Z] ≠ 0`).
2. **`ProjectiveNonDisturbing`:** Lüders projective instrument preserves all Hermitian observable
   expectations (`luders_nondisturb_iff_commute` characterizes commutation iff non-disturbance,
   refuted by `pauli_luders_disturbs_x`).
3. **`UniversalBellLocality`:** Every bipartite state in a state family obeys `|CHSH| ≤ 2`
   (holds for classical LHV & diagonal/separable states; violated by `bellPhiPlus` at `2√2 > 2`).
4. **`UniversalBroadcastable`:** Admissible channel broadcasting every state with exact
   marginals (holds for every classical `FinDist U` via `pushforward (fun x => (x, x))`;
   refuted for `KrausChannel` cloning of non-orthogonal states `|0⟩⟨0|` and `|+⟩⟨+|` downward
   from `OperationalSpace.no_broadcasting_of_dist_expansion` via
   `OperationalSpace.Models.QuantumL3`).
-/

namespace UniversalKernel

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer

/-! ## Tier +1 Predicate 1: Joint POVM Compatibility -/

/-- Two binary projective pairs `(P₀, P₁)` and `(Q₀, Q₁)` on `ℂ^n` are `JointPOVMCompatiblePair`
when a single 4-outcome positive semidefinite POVM recovers all four operator marginals. -/
def JointPOVMCompatiblePair {n : Type*} [Fintype n] (P₀ P₁ Q₀ Q₁ : Matrix n n ℂ) : Prop :=
  ∃ G : Bool × Bool → Matrix n n ℂ,
    (∀ ab, IsPosSemidef (G ab)) ∧
    G (true, true) + G (true, false) = P₀ ∧
    G (false, true) + G (false, false) = P₁ ∧
    G (true, true) + G (false, true) = Q₀ ∧
    G (true, false) + G (false, false) = Q₁

/-- Any two commuting orthogonal projections admit a joint PSD operator table and exact joint
state marginals on every `ρ`. -/
theorem l3_commuting_joint_compatible {n ι κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [Fintype κ]
    (P : ι → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (Q : κ → Matrix n n ℂ) (hQ : IsOrthoProjFamily Q)
    (hcomm : ∀ a b, P a * Q b = Q b * P a)
    (ρ : DensityState n) :
    ObservationalFidelity.pushforward Prod.fst (commutingJointDist P hP Q hQ hcomm ρ) =
      orthoProjDist P hP ρ ∧
    ObservationalFidelity.pushforward Prod.snd (commutingJointDist P hP Q hQ hcomm ρ) =
      orthoProjDist Q hQ ρ :=
  let h := commuting_observables_joint_dist P hP Q hQ hcomm ρ
  ⟨h.1, h.2.1⟩

/-- **Tier +1 Separation 1 (`l3_pauli_not_joint_povm_compatible`):**
Non-commuting Pauli observables `Z` and `X` violate `JointPOVMCompatiblePair`. -/
theorem l3_pauli_not_joint_povm_compatible :
    ¬ JointPOVMCompatiblePair projZ0 projZ1 projXPlus projXMinus :=
  pauli_xz_no_joint_povm

/-! ## Tier +1 Predicate 2: Projective Non-Disturbance -/

/-- A projective family `(P, hP)` is universally `ProjectiveNonDisturbing` when its Lüders
instrument leaves every Hermitian observable's expectation invariant on every state `ρ`. -/
def ProjectiveNonDisturbing {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) : Prop :=
  ∀ (B : Matrix n n ℂ), IsHermitian B → ∀ ρ : DensityState n,
    (B * (ludersChannel P hP).apply ρ.mat).trace = (B * ρ.mat).trace

/-- A single Hermitian observable `B` is left undisturbed by `P` iff `B` commutes with all `P k`. -/
theorem l3_nondisturb_iff_commutes {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (B : Matrix n n ℂ) (hB : IsHermitian B) :
    (∀ ρ : DensityState n, (B * (ludersChannel P hP).apply ρ.mat).trace = (B * ρ.mat).trace) ↔
      (∀ k, P k * B = B * P k) :=
  luders_nondisturb_iff_commute P hP B hB

/-- **Tier +1 Separation 2 (`l3_pauliZ_not_nondisturbing`):**
Measurement of Pauli `Z` fails `ProjectiveNonDisturbing` on `pauliX`. -/
theorem l3_pauliZ_not_nondisturbing :
    ¬ ProjectiveNonDisturbing pauliZProj pauliZProj_isOrthoProjFamily := by
  intro hND
  exact pauli_luders_disturbs_x.2.2 (hND pauliX pauliX_isHermitian plusState)

/-! ## Tier +1 Predicate 3: Universal Bell-CHSH ≤ 2 Locality -/

/-- Universal Bell-CHSH `≤ 2` predicate over a designated state predicate `States`. -/
def UniversalBellLocality (States : DensityState (Fin 2 × Fin 2) → Prop) : Prop :=
  ∀ ρ, States ρ → |(ρ.mat * bellChshOp).trace.re| ≤ 2

/-- Classical LHV models satisfy the CHSH `≤ 2` bound for arbitrary finite hidden variables. -/
theorem l2_lhv_bell_local {Λ : Type*} [Fintype Λ]
    (p : ObservationalFidelity.FinDist Λ) (a₀ a₁ b₀ b₁ : Λ → ℝ)
    (ha₀ : ∀ l, |a₀ l| ≤ 1) (ha₁ : ∀ l, |a₁ l| ≤ 1)
    (hb₀ : ∀ l, |b₀ l| ≤ 1) (hb₁ : ∀ l, |b₁ l| ≤ 1) :
    |∑ l : Λ, p.w l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| ≤ 2 :=
  lhv_chsh_le_two p a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁

/-- Diagonal (classical-embedded) bipartite qubit states satisfy `UniversalBellLocality`. -/
theorem l2_diagonal_bell_local :
    UniversalBellLocality (fun ρ => ∃ p : ObservationalFidelity.FinDist (Fin 2 × Fin 2),
      ρ = diagState p) := by
  rintro _ ⟨p, rfl⟩
  exact (diagonal_state_obeys_chsh_two p bellPhiPlus).2.2.1

/-- Even separable quantum states obey `UniversalBellLocality`. -/
theorem l3_separable_bell_local :
    UniversalBellLocality IsSeparable := by
  intro ρ hSep
  exact isSeparable_chsh_le_two hSep
    chshA₀_involution chshA₁_involution chshB₀_involution chshB₁_involution

/-- **Tier +1 Separation 3 (`l3_full_quantum_violates_bell_local`):**
Over all bipartite `DensityState (Fin 2 × Fin 2)`, `UniversalBellLocality` fails (`bellPhiPlus`
reaches `2√2 > 2` and is non-separable). -/
theorem l3_full_quantum_violates_bell_local :
    ¬ UniversalBellLocality (fun _ => True) := by
  intro hAll
  have hle : |(bellPhiPlus.mat * bellChshOp).trace.re| ≤ 2 := hAll bellPhiPlus trivial
  have hpos : (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re := bell_chsh_eq_two_sqrt_two.2
  linarith [(abs_le.mp hle).2]

/-! ## Tier +1 Predicate 4: Universal State Broadcasting / Cloning -/

/-- A class of states `S` with marginals `m₁, m₂ : AdmissibleMap Prod S` has an admissible
broadcaster when a single admissible map `clone : AdmissibleMap S Prod` reproduces both
marginals identically on every state `s`. -/
def UniversalBroadcastable {S Prod : Type*}
    (m₁ m₂ : AdmissibleMap Prod S) (clone : AdmissibleMap S Prod) : Prop :=
  (∀ s, m₁.apply (clone.apply s) = s) ∧ (∀ s, m₂.apply (clone.apply s) = s)

/-- Classical finite distributions are universally broadcastable via diagonal pushforward. -/
noncomputable def classicalDiagBroadcast (U : Type*) [Fintype U] [DecidableEq U] :
    AdmissibleMap (ObservationalFidelity.FinDist U) (ObservationalFidelity.FinDist (U × U)) :=
  ⟨fun p => ObservationalFidelity.pushforward (fun x => (x, x)) p⟩

/-- Marginal map `fst` on bipartite finite distributions. -/
noncomputable def finDistMarginalFst (U : Type*) [Fintype U] :
    AdmissibleMap (ObservationalFidelity.FinDist (U × U)) (ObservationalFidelity.FinDist U) :=
  ⟨ObservationalFidelity.pushforward Prod.fst⟩

/-- Marginal map `snd` on bipartite finite distributions. -/
noncomputable def finDistMarginalSnd (U : Type*) [Fintype U] :
    AdmissibleMap (ObservationalFidelity.FinDist (U × U)) (ObservationalFidelity.FinDist U) :=
  ⟨ObservationalFidelity.pushforward Prod.snd⟩

/-- **Tier +1 Positive 4 (`l2_classical_universal_broadcastable`):**
Every finite classical probability distribution admits exact universal broadcasting. -/
theorem l2_classical_universal_broadcastable (U : Type*) [Fintype U] [DecidableEq U] :
    UniversalBroadcastable (finDistMarginalFst U) (finDistMarginalSnd U)
      (classicalDiagBroadcast U) := by
  constructor <;> intro p <;> apply ObservationalFidelity.FinDist.ext <;> intro u <;>
    simp only [finDistMarginalFst, finDistMarginalSnd, classicalDiagBroadcast,
      ObservationalFidelity.pushforward, FiniteProb.pushforward, Fintype.sum_prod_type]
  · rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single u]
      · simp only [Prod.mk.injEq]
        rw [Finset.sum_eq_single u]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ u) h
      · intro b _ hb
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [Prod.mk.injEq]
        by_cases hxu : x = u
        · subst hxu; simp [Ne.symm hb]
        · simp [hxu]
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha]
    · intro h; exact absurd (Finset.mem_univ u) h
  · rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte, Prod.mk.injEq]
        rw [Finset.sum_eq_single u]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ u) h
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hbu : b = u
      · subst hbu
        simp only [↓reduceIte, Prod.mk.injEq]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa]
      · simp [hbu]
    · intro h; exact absurd (Finset.mem_univ u) h

/-- Computational `|0⟩⟨0|` qubit density state. -/
noncomputable def zeroQubitState : DensityState (Fin 2) :=
  DensityState.pure (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0) (by
    simp)

/-- Rational PSD matrix `P₂ = (1/220) * [144, -60; -60, 25]` for upper-bounding `d(|0⟩⟨0|, |+⟩⟨+|)`. -/
noncomputable def cloneSplitP : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(144 / 220 : ℂ), (-60 / 220 : ℂ); (-60 / 220 : ℂ), (25 / 220 : ℂ)]

/-- Rational PSD matrix `Q₂ = P₂ - (|0⟩⟨0| - |+⟩⟨+|) = (1/220) * [34, 50; 50, 135]`. -/
noncomputable def cloneSplitQ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(34 / 220 : ℂ), (50 / 220 : ℂ); (50 / 220 : ℂ), (135 / 220 : ℂ)]

theorem cloneSplitP_psd : IsPosSemidef cloneSplitP := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cloneSplitP, Matrix.conjTranspose_apply]
  · have h00 : cloneSplitP 0 0 = ((144 / 220 : ℝ) : ℂ) := by norm_num [cloneSplitP]
    have h01 : cloneSplitP 0 1 = ((-60 / 220 : ℝ) : ℂ) := by norm_num [cloneSplitP]
    have h10 : cloneSplitP 1 0 = ((-60 / 220 : ℝ) : ℂ) := by norm_num [cloneSplitP]
    have h11 : cloneSplitP 1 1 = ((25 / 220 : ℝ) : ℂ) := by norm_num [cloneSplitP]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, h00, h01, h10, h11,
      Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (12 * (v 0).re - 5 * (v 1).re),
      sq_nonneg (12 * (v 0).im - 5 * (v 1).im)]

theorem cloneSplitQ_psd : IsPosSemidef cloneSplitQ := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cloneSplitQ, Matrix.conjTranspose_apply]
  · have h00 : cloneSplitQ 0 0 = ((34 / 220 : ℝ) : ℂ) := by norm_num [cloneSplitQ]
    have h01 : cloneSplitQ 0 1 = ((50 / 220 : ℝ) : ℂ) := by norm_num [cloneSplitQ]
    have h10 : cloneSplitQ 1 0 = ((50 / 220 : ℝ) : ℂ) := by norm_num [cloneSplitQ]
    have h11 : cloneSplitQ 1 1 = ((135 / 220 : ℝ) : ℂ) := by norm_num [cloneSplitQ]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, h00, h01, h10, h11,
      Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (34 * (v 0).re + 50 * (v 1).re), sq_nonneg ((v 1).re),
      sq_nonneg (34 * (v 0).im + 50 * (v 1).im), sq_nonneg ((v 1).im)]

theorem zero_minus_plus_eq_split :
    zeroQubitState.mat - plusState.mat = cloneSplitP - cloneSplitQ := by
  ext i j
  rw [plusState_mat_eq]
  fin_cases i <;> fin_cases j <;>
    simp [zeroQubitState, DensityState.pure, Matrix.vecMulVec_apply, projXPlus, cloneSplitP, cloneSplitQ] <;> norm_num

/-- Elementary rational upper bound: `traceDist |0⟩⟨0| |+⟩⟨+| ≤ 169 / 220` (`≈ 0.768 < 6/7`). -/
theorem traceDist_zero_plus_le :
    traceDist zeroQubitState plusState ≤ 169 / 220 := by
  have hle := traceNormSplit_le_of_split cloneSplitP_psd cloneSplitQ_psd zero_minus_plus_eq_split
  have htr : cloneSplitP.trace.re + cloneSplitQ.trace.re = 338 / 220 := by
    simp [Matrix.trace, Fin.sum_univ_two, cloneSplitP, cloneSplitQ]
    norm_num
  rw [htr] at hle
  unfold traceDist
  linarith

/-- Product pure state `ρ ⊗ₖ ρ` on `Fin 2 × Fin 2`. -/
noncomputable def prodDensity {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState m) (σ : DensityState n) :
    DensityState (m × n) where
  mat := ρ.mat ⊗ₖ σ.mat
  psd := ρ.psd.kronecker σ.psd
  trace_one := by
    rw [Matrix.trace_kronecker, ρ.trace_one, σ.trace_one, mul_one]

/-- Rational witness vector `(5, -1, -1, -1)` witnessing `traceDist (|00⟩⟨00|, |++⟩⟨++|) ≥ 6/7`. -/
def cloneTestVec : Fin 2 × Fin 2 → ℂ
  | (0, 0) => 5
  | _ => -1

/-- Hermitian involution `M = 2 * |w⟩⟨w|/28 - 1` satisfying `M * M = 1`. -/
noncomputable def cloneSepInvolution : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of (fun a b => (2 / 28 : ℂ) * cloneTestVec a * cloneTestVec b) - 1

theorem cloneSepInvolution_hermitian : IsHermitian cloneSepInvolution := by
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [cloneSepInvolution, cloneTestVec, Matrix.conjTranspose_apply]

theorem cloneSepInvolution_sq : cloneSepInvolution * cloneSepInvolution = 1 := by
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [cloneSepInvolution, cloneTestVec, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> norm_num

/-- Elementary rational lower bound: `6 / 7 ≤ traceDist (|00⟩⟨00|) (|++⟩⟨++|)`. -/
theorem traceDist_prod_zero_plus_ge :
    (6 / 7 : ℝ) ≤ traceDist (prodDensity zeroQubitState zeroQubitState) (prodDensity plusState plusState) := by
  let X := (prodDensity zeroQubitState zeroQubitState).mat - (prodDensity plusState plusState).mat
  have hX : IsHermitian X :=
    (prodDensity zeroQubitState zeroQubitState).psd.1.sub (prodDensity plusState plusState).psd.1
  have hBound : IsPosSemidef (1 - cloneSepInvolution * cloneSepInvolution) := by
    rw [cloneSepInvolution_sq, sub_self]
    exact isPosSemidef_zero
  have hle := traceNormSplit_le_abs_trace_of_pos_bound cloneSepInvolution_hermitian hBound hX
  have hval : (cloneSepInvolution * X).trace.re = 12 / 7 := by
    dsimp only [X, prodDensity]
    rw [plusState_mat_eq]
    simp [cloneSepInvolution, cloneTestVec, zeroQubitState, DensityState.pure, Matrix.vecMulVec_apply,
      projXPlus, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  rw [hval] at hle
  unfold traceDist
  have hpos : (12 / 7 : ℝ) ≤ traceNormSplit X := le_trans (by norm_num) hle
  linarith

/-- **Tier +1 Separation 4 (`l3_no_universal_quantum_cloning`):**
No CPTP `KrausChannel` on qubits can clone even the two pure states `|0⟩⟨0|` and `|+⟩⟨+|`.
Derived downward from the matrix-free universal obstruction
`OperationalSpace.no_broadcasting_of_dist_expansion` (backed directly by
`OperationalChannel.baseDist_dpi`) via `OperationalSpace.Models.QuantumL3`. -/
theorem l3_no_universal_quantum_cloning {ι : Type*} [Fintype ι]
    (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)) :
    ¬ (Φ.applyDensity zeroQubitState = prodDensity zeroQubitState zeroQubitState ∧
       Φ.applyDensity plusState = prodDensity plusState plusState) := by
  rintro ⟨h0, h1⟩
  have hZeroEq : zeroQubitState = OperationalSpace.Quantum.zeroQubit := by
    apply DensityState.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [zeroQubitState, OperationalSpace.Quantum.zeroQubit, ket0State, ket0,
        DensityState.pure, Matrix.vecMulVec_apply]
  have hProdEq : ∀ (ρ σ : DensityState (Fin 2)),
      prodDensity ρ σ = OperationalSpace.Quantum.prodDensity ρ σ :=
    fun _ _ => DensityState.ext rfl
  let C := OperationalSpace.Models.QuantumL3.quantumBipartiteComposite (Fin 2) (Fin 2)
  let s₀ := OperationalSpace.Models.QuantumL3.densityToState OperationalSpace.Quantum.zeroQubit
  let s₁ := OperationalSpace.Models.QuantumL3.densityToState plusState
  have hApply0 : (OperationalSpace.Models.QuantumL3.krausOperationalChannel Φ).applyState s₀ =
      C.prodState s₀ s₀ := by
    rw [OperationalSpace.Models.QuantumL3.krausOperationalChannel_applyState, ← hZeroEq, h0,
      hProdEq, hZeroEq]
    dsimp only [C, s₀, OperationalSpace.Models.QuantumL3.quantumBipartiteComposite]
    rw [OperationalSpace.Models.QuantumL3.stateToDensity_densityToState]
  have hApply1 : (OperationalSpace.Models.QuantumL3.krausOperationalChannel Φ).applyState s₁ =
      C.prodState s₁ s₁ := by
    rw [OperationalSpace.Models.QuantumL3.krausOperationalChannel_applyState, h1, hProdEq]
    dsimp only [C, s₁, OperationalSpace.Models.QuantumL3.quantumBipartiteComposite]
    rw [OperationalSpace.Models.QuantumL3.stateToDensity_densityToState]
  have hBroadcast : OperationalSpace.StateBroadcastable C (fun s => s = s₀ ∨ s = s₁)
      (OperationalSpace.Models.QuantumL3.krausOperationalChannel Φ) := by
    rintro s (rfl | rfl)
    · rw [hApply0]
      exact ⟨C.margLeft_prod s₀ s₀, C.margRight_prod s₀ s₀⟩
    · rw [hApply1]
      exact ⟨C.margLeft_prod s₁ s₁, C.margRight_prod s₁ s₁⟩
  have hexpand :
      (OperationalSpace.Models.QuantumL3.quantumBaseNormSpace (Fin 2)).baseDist s₀.val s₁.val <
      (OperationalSpace.Models.QuantumL3.quantumBaseNormSpace (Fin 2 × Fin 2)).baseDist
        (C.prodState s₀ s₀).val (C.prodState s₁ s₁).val := by
    have hDist1 :
        (OperationalSpace.Models.QuantumL3.quantumBaseNormSpace (Fin 2)).baseDist s₀.val s₁.val =
          traceDist OperationalSpace.Quantum.zeroQubit plusState :=
      OperationalSpace.Models.QuantumL3.quantum_baseDist_eq_traceDist
        OperationalSpace.Quantum.zeroQubit plusState
    have hDist2 :
        (OperationalSpace.Models.QuantumL3.quantumBaseNormSpace (Fin 2 × Fin 2)).baseDist
          (C.prodState s₀ s₀).val (C.prodState s₁ s₁).val =
        traceDist
          (OperationalSpace.Quantum.prodDensity
            OperationalSpace.Quantum.zeroQubit OperationalSpace.Quantum.zeroQubit)
          (OperationalSpace.Quantum.prodDensity plusState plusState) := by
      have hp0 : C.prodState s₀ s₀ =
          OperationalSpace.Models.QuantumL3.densityToState
            (OperationalSpace.Quantum.prodDensity
              OperationalSpace.Quantum.zeroQubit OperationalSpace.Quantum.zeroQubit) := by
        dsimp only [C, s₀, OperationalSpace.Models.QuantumL3.quantumBipartiteComposite]
        rw [OperationalSpace.Models.QuantumL3.stateToDensity_densityToState]
      have hpp : C.prodState s₁ s₁ =
          OperationalSpace.Models.QuantumL3.densityToState
            (OperationalSpace.Quantum.prodDensity plusState plusState) := by
        dsimp only [C, s₁, OperationalSpace.Models.QuantumL3.quantumBipartiteComposite]
        rw [OperationalSpace.Models.QuantumL3.stateToDensity_densityToState]
      rw [hp0, hpp, OperationalSpace.Models.QuantumL3.quantum_baseDist_eq_traceDist]
    rw [hDist1, hDist2]
    linarith [OperationalSpace.Quantum.traceDist_zeroQubit_plusState_le,
      OperationalSpace.Quantum.traceDist_prod_zeroQubit_plusState_ge]
  exact OperationalSpace.no_broadcasting_of_dist_expansion C (fun s => s = s₀ ∨ s = s₁)
    (OperationalSpace.Models.QuantumL3.krausOperationalChannel Φ)
    (Or.inl rfl) (Or.inr rfl)
    (OperationalSpace.Models.QuantumL3.pure_uniqueProductMarginal ket0 ket0_norm)
    (OperationalSpace.Models.QuantumL3.pure_uniqueProductMarginal plusVec plusVec_norm)
    hexpand hBroadcast

end UniversalKernel
