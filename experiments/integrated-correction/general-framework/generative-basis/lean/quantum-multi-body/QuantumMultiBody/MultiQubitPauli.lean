import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Multi-Qubit Pauli Algebra & Full Operator Span (`QuantumMultiBody.MultiQubitPauli`)

3 December 2026 (Row `SB1`, harvested and distilled from May 2026
`HilbertPauliFunctor.lean` and `PauliRingIso.lean`).
Constructs the recursive `n`-qubit Pauli matrix representation `pauliNMat`, proves Hermiticity,
unitarity, Hilbert–Schmidt orthogonality (`pauliNMat_trace_mul_eq`), full `ℂ`-linear span of
`Mat_{2^n}(ℂ)` (`pauliN_span_top`), disjoint-support commutativity (`pauliN_disjoint_support_commute`),
and single-slot `X`/`Z` anticommutation (`pauliN_same_slot_xz_anticommute`).

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, contain zero disallowed market words,
and depend only on Lean's three standard axioms via Mathlib.
-/

namespace QuantumMultiBody

open scoped Matrix Kronecker BigOperators

/-! ## Section 1: Single-Qubit Pauli Alphabet & Matrices -/

/-- Single-qubit Pauli alphabet `{I, X, Y, Z}`. -/
inductive PauliBase : Type where
  | I
  | X
  | Y
  | Z

/-- Explicit bijection `PauliBase ≃ Fin 4` (avoids `deriving` and `native_decide`). -/
def pauliBaseEquivFin4 : PauliBase ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun i :=
    match i with
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Named decidable equality for `PauliBase`. -/
instance instDecidableEqPauliBase : DecidableEq PauliBase :=
  fun a b => decidable_of_iff (pauliBaseEquivFin4 a = pauliBaseEquivFin4 b)
    pauliBaseEquivFin4.injective.eq_iff

/-- Named `Fintype` instance for `PauliBase`. -/
instance instFintypePauliBase : Fintype PauliBase :=
  Fintype.ofEquiv (Fin 4) pauliBaseEquivFin4.symm

/-- Named `Nonempty` instance for `PauliBase`. -/
instance instNonemptyPauliBase : Nonempty PauliBase := ⟨.I⟩

/-- Canonical `2 × 2` complex matrix for each single-qubit Pauli symbol. -/
def pauliBaseMat : PauliBase → Matrix (Fin 2) (Fin 2) ℂ
  | .I => !![1, 0; 0, 1]
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

theorem pauliBaseMat_I : pauliBaseMat .I = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliBaseMat]

theorem pauliBaseMat_isHermitian (b : PauliBase) : (pauliBaseMat b)ᴴ = pauliBaseMat b := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliBaseMat, Matrix.conjTranspose_apply]

theorem pauliBaseMat_sq (b : PauliBase) : pauliBaseMat b * pauliBaseMat b = 1 := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliBaseMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliBaseMat_unitary (b : PauliBase) :
    (pauliBaseMat b)ᴴ * pauliBaseMat b = 1 ∧ pauliBaseMat b * (pauliBaseMat b)ᴴ = 1 := by
  rw [pauliBaseMat_isHermitian]
  exact ⟨pauliBaseMat_sq b, pauliBaseMat_sq b⟩

theorem pauliBaseMat_trace_mul_eq (b₁ b₂ : PauliBase) :
    ((pauliBaseMat b₁)ᴴ * pauliBaseMat b₂).trace = if b₁ = b₂ then (2 : ℂ) else 0 := by
  rw [pauliBaseMat_isHermitian]
  cases b₁ <;> cases b₂ <;>
    simp [pauliBaseMat, Fin.sum_univ_two, Matrix.trace] <;> norm_num

theorem pauliBaseMat_xz_anticommute :
    pauliBaseMat .X * pauliBaseMat .Z = -(pauliBaseMat .Z * pauliBaseMat .X) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliBaseMat, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Section 2: Recursive `n`-Qubit Pauli Representation -/

/-- Basis equivalence `Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1))`. -/
def qubitProdEquiv (n : ℕ) : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (Equiv.cast (by rw [pow_succ']))

/-- Recursive `n`-qubit Pauli matrix `pauliNMat w : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ`. -/
def pauliNMat : ∀ {n : ℕ}, (Fin n → PauliBase) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, _ => (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
  | n + 1, w =>
      Matrix.reindex (qubitProdEquiv n) (qubitProdEquiv n)
        (pauliBaseMat (w 0) ⊗ₖ pauliNMat (fun i : Fin n => w i.succ))

theorem pauliNMat_zero (w : Fin 0 → PauliBase) :
    pauliNMat w = (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) :=
  rfl

theorem pauliNMat_succ {n : ℕ} (w : Fin (n + 1) → PauliBase) :
    pauliNMat w =
      Matrix.reindex (qubitProdEquiv n) (qubitProdEquiv n)
        (pauliBaseMat (w 0) ⊗ₖ pauliNMat (fun i : Fin n => w i.succ)) :=
  rfl

theorem pauliNMat_all_I : ∀ {n : ℕ},
    pauliNMat (fun _ : Fin n => PauliBase.I) = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  | 0 => rfl
  | n + 1 => by
      rw [pauliNMat_succ, pauliBaseMat_I, pauliNMat_all_I (n := n), Matrix.one_kronecker_one]
      ext i j
      by_cases hij : i = j
      · subst j; simp [Matrix.reindex_apply]
      · have hne : (qubitProdEquiv n).symm i ≠ (qubitProdEquiv n).symm j :=
          fun h => hij ((qubitProdEquiv n).symm.injective h)
        simp [Matrix.reindex_apply, hij, hne]

theorem matrix_reindex_conjTranspose {α β : Type*}
    (e : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex e e A)ᴴ = Matrix.reindex e e Aᴴ := by
  ext i j; rfl

theorem pauliNMat_isHermitian : ∀ {n : ℕ} (w : Fin n → PauliBase),
    (pauliNMat w)ᴴ = pauliNMat w
  | 0, _ => by
      ext i j; fin_cases i; fin_cases j; simp [pauliNMat]
  | n + 1, w => by
      rw [pauliNMat_succ, matrix_reindex_conjTranspose, Matrix.conjTranspose_kronecker,
        pauliBaseMat_isHermitian, pauliNMat_isHermitian (fun i : Fin n => w i.succ)]

theorem matrix_reindex_mul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  simpa only [Matrix.reindexAlgEquiv_apply] using
    (Matrix.reindexAlgEquiv_mul (R := ℂ) (A := ℂ) e A B).symm

theorem matrix_reindex_one {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = (1 : Matrix β β ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [Matrix.reindex_apply]
  · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    simp [Matrix.reindex_apply, hij, hne]

theorem pauliNMat_sq : ∀ {n : ℕ} (w : Fin n → PauliBase),
    pauliNMat w * pauliNMat w = 1
  | 0, _ => by
      ext i j; fin_cases i; fin_cases j; simp [pauliNMat]
  | n + 1, w => by
      rw [pauliNMat_succ, matrix_reindex_mul, ← Matrix.mul_kronecker_mul, pauliBaseMat_sq,
        pauliNMat_sq (fun i : Fin n => w i.succ), Matrix.one_kronecker_one, matrix_reindex_one]

theorem pauliNMat_unitary {n : ℕ} (w : Fin n → PauliBase) :
    (pauliNMat w)ᴴ * pauliNMat w = 1 ∧ pauliNMat w * (pauliNMat w)ᴴ = 1 := by
  rw [pauliNMat_isHermitian]
  exact ⟨pauliNMat_sq w, pauliNMat_sq w⟩

/-! ## Section 3: Hilbert–Schmidt Orthogonality & Full `ℂ`-Linear Span -/

theorem trace_reindex_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  rw [Matrix.trace]
  change (∑ i : β, A (e.symm i) (e.symm i)) = ∑ i : α, A i i
  simpa using e.symm.sum_comp (fun i : α => A i i)

theorem word_eq_iff_head_tail {n : ℕ} (w₁ w₂ : Fin (n + 1) → PauliBase) :
    w₁ = w₂ ↔
      w₁ 0 = w₂ 0 ∧ (fun i : Fin n => w₁ i.succ) = (fun i : Fin n => w₂ i.succ) := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨hh, ht⟩
    funext i
    refine Fin.cases hh (fun j => congrFun ht j) i

/-- Hilbert–Schmidt orthogonality: `Tr(P_{w₁}ᴴ P_{w₂}) = 2^n` if `w₁ = w₂` else `0`. -/
theorem pauliNMat_trace_mul_eq : ∀ {n : ℕ} (w₁ w₂ : Fin n → PauliBase),
    ((pauliNMat w₁)ᴴ * pauliNMat w₂).trace = if w₁ = w₂ then ((2 ^ n : ℕ) : ℂ) else 0
  | 0, w₁, w₂ => by
      have hw : w₁ = w₂ := funext fun i => Fin.elim0 i
      simp [hw, pauliNMat_zero, Matrix.trace]
  | n + 1, w₁, w₂ => by
      let t₁ : Fin n → PauliBase := fun i => w₁ i.succ
      let t₂ : Fin n → PauliBase := fun i => w₂ i.succ
      have htr : ((pauliNMat w₁)ᴴ * pauliNMat w₂).trace =
          ((pauliBaseMat (w₁ 0))ᴴ * pauliBaseMat (w₂ 0)).trace *
            ((pauliNMat t₁)ᴴ * pauliNMat t₂).trace := by
        calc
          ((pauliNMat w₁)ᴴ * pauliNMat w₂).trace
              = (Matrix.reindex (qubitProdEquiv n) (qubitProdEquiv n)
                  ((pauliBaseMat (w₁ 0))ᴴ ⊗ₖ (pauliNMat t₁)ᴴ) *
                Matrix.reindex (qubitProdEquiv n) (qubitProdEquiv n)
                  (pauliBaseMat (w₂ 0) ⊗ₖ pauliNMat t₂)).trace := by
                simp only [pauliNMat_succ, matrix_reindex_conjTranspose, Matrix.conjTranspose_kronecker]
                rfl
          _ = (Matrix.reindex (qubitProdEquiv n) (qubitProdEquiv n)
                  (((pauliBaseMat (w₁ 0))ᴴ ⊗ₖ (pauliNMat t₁)ᴴ) *
                    (pauliBaseMat (w₂ 0) ⊗ₖ pauliNMat t₂))).trace := by
                rw [matrix_reindex_mul]
          _ = (((pauliBaseMat (w₁ 0))ᴴ ⊗ₖ (pauliNMat t₁)ᴴ) *
                  (pauliBaseMat (w₂ 0) ⊗ₖ pauliNMat t₂)).trace := trace_reindex_eq _ _
          _ = (((pauliBaseMat (w₁ 0))ᴴ * pauliBaseMat (w₂ 0)) ⊗ₖ
                  ((pauliNMat t₁)ᴴ * pauliNMat t₂)).trace := by
                rw [← Matrix.mul_kronecker_mul]
          _ = ((pauliBaseMat (w₁ 0))ᴴ * pauliBaseMat (w₂ 0)).trace *
                  ((pauliNMat t₁)ᴴ * pauliNMat t₂).trace := Matrix.trace_kronecker _ _
      rw [htr, pauliBaseMat_trace_mul_eq, pauliNMat_trace_mul_eq t₁ t₂]
      by_cases hh : w₁ 0 = w₂ 0
      · by_cases ht : t₁ = t₂
        · have hw : w₁ = w₂ := (word_eq_iff_head_tail w₁ w₂).mpr ⟨hh, ht⟩
          rw [if_pos hh, if_pos ht, if_pos hw, pow_succ']
          push_cast; ring
        · have hw : w₁ ≠ w₂ := fun h => ht ((word_eq_iff_head_tail w₁ w₂).mp h).2
          rw [if_pos hh, if_neg ht, if_neg hw, mul_zero]
      · have hw : w₁ ≠ w₂ := fun h => hh ((word_eq_iff_head_tail w₁ w₂).mp h).1
        rw [if_neg hh, if_neg hw, zero_mul]

theorem pauliNMat_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (fun w : Fin n → PauliBase => pauliNMat w) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have h0 : ((pauliNMat q)ᴴ * (∑ w : Fin n → PauliBase, g w • pauliNMat w)).trace = 0 := by
    rw [hg]
    simp
  have h1 : ((pauliNMat q)ᴴ * (∑ w : Fin n → PauliBase, g w • pauliNMat w)).trace =
      g q * ((2 ^ n : ℕ) : ℂ) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliNMat_trace_mul_eq]
    rw [Finset.sum_eq_single q]
    · rw [if_pos rfl]
    · intro w _ hne
      rw [if_neg hne.symm, mul_zero]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  have hnz : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0))
  exact mul_right_cancel₀ hnz (by simpa [h1] using h0)

/-- Full `ℂ`-linear span of `Mat_{2^n}(ℂ)` by the `n`-qubit Pauli matrices. -/
theorem pauliN_span_top (n : ℕ) :
    Submodule.span ℂ (Set.range (@pauliNMat n)) = ⊤ := by
  have hcard : Fintype.card (Fin n → PauliBase) =
      Module.finrank ℂ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    have hPB : Fintype.card PauliBase = 4 := by
      rw [Fintype.card_congr pauliBaseEquivFin4, Fintype.card_fin]
    rw [Fintype.card_fun, Fintype.card_fin, hPB, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
  exact (pauliNMat_linearIndependent n).span_eq_top_of_card_eq_finrank hcard

/-! ## Section 4: Locality / Disjoint-Support Commutativity & Same-Slot Anticommutation -/

/-- Matrix multiplication of `n`-qubit Paulis is the Kronecker head/tail product. -/
theorem pauliNMat_mul_succ {n : ℕ} (w₁ w₂ : Fin (n + 1) → PauliBase) :
    pauliNMat w₁ * pauliNMat w₂ =
      Matrix.reindex (qubitProdEquiv n) (qubitProdEquiv n)
        ((pauliBaseMat (w₁ 0) * pauliBaseMat (w₂ 0)) ⊗ₖ
          (pauliNMat (fun i : Fin n => w₁ i.succ) * pauliNMat (fun i : Fin n => w₂ i.succ))) := by
  rw [pauliNMat_succ, pauliNMat_succ, matrix_reindex_mul, ← Matrix.mul_kronecker_mul]

/-- Pauli words with disjoint non-identity support commute across all `n` qubits. -/
theorem pauliN_disjoint_support_commute : ∀ {n : ℕ} (w₁ w₂ : Fin n → PauliBase),
    (∀ i : Fin n, w₁ i = .I ∨ w₂ i = .I) →
    pauliNMat w₁ * pauliNMat w₂ = pauliNMat w₂ * pauliNMat w₁
  | 0, _, _, _ => by
      simp [pauliNMat_zero]
  | n + 1, w₁, w₂, hDisj => by
      rw [pauliNMat_mul_succ, pauliNMat_mul_succ]
      have hHead : pauliBaseMat (w₁ 0) * pauliBaseMat (w₂ 0) =
          pauliBaseMat (w₂ 0) * pauliBaseMat (w₁ 0) := by
        cases hDisj 0 with
        | inl h1 => rw [h1, pauliBaseMat_I, Matrix.one_mul, Matrix.mul_one]
        | inr h2 => rw [h2, pauliBaseMat_I, Matrix.one_mul, Matrix.mul_one]
      have hTail : pauliNMat (fun i : Fin n => w₁ i.succ) * pauliNMat (fun i : Fin n => w₂ i.succ) =
          pauliNMat (fun i : Fin n => w₂ i.succ) * pauliNMat (fun i : Fin n => w₁ i.succ) :=
        pauliN_disjoint_support_commute _ _ fun i => hDisj i.succ
      rw [hHead, hTail]

/-- Single-qubit-slot Pauli word placing `b` at site `k : Fin n` and `I` elsewhere. -/
def singleSlotPauli {n : ℕ} (k : Fin n) (b : PauliBase) : Fin n → PauliBase :=
  fun i => if i = k then b else .I

/-- Single-slot `X` and `Z` at the same qubit `k : Fin n` anticommute and never commute. -/
theorem pauliN_same_slot_xz_anticommute : ∀ {n : ℕ} (k : Fin n),
    pauliNMat (singleSlotPauli k .X) * pauliNMat (singleSlotPauli k .Z) =
      -(pauliNMat (singleSlotPauli k .Z) * pauliNMat (singleSlotPauli k .X)) ∧
    pauliNMat (singleSlotPauli k .X) * pauliNMat (singleSlotPauli k .Z) ≠
      pauliNMat (singleSlotPauli k .Z) * pauliNMat (singleSlotPauli k .X)
  | 0, k => Fin.elim0 k
  | n + 1, k => by
      refine Fin.cases ?_ ?_ k
      · have hTailX : (fun i : Fin n => singleSlotPauli (0 : Fin (n + 1)) .X i.succ) =
            fun _ => .I := by
          funext i; simp [singleSlotPauli, Fin.succ_ne_zero]
        have hTailZ : (fun i : Fin n => singleSlotPauli (0 : Fin (n + 1)) .Z i.succ) =
            fun _ => .I := by
          funext i; simp [singleSlotPauli, Fin.succ_ne_zero]
        have hAnti :
            pauliNMat (singleSlotPauli (0 : Fin (n + 1)) .X) *
              pauliNMat (singleSlotPauli (0 : Fin (n + 1)) .Z) =
            -(pauliNMat (singleSlotPauli (0 : Fin (n + 1)) .Z) *
              pauliNMat (singleSlotPauli (0 : Fin (n + 1)) .X)) := by
          rw [pauliNMat_mul_succ, pauliNMat_mul_succ, hTailX, hTailZ, pauliNMat_all_I,
            Matrix.one_mul]
          simp only [singleSlotPauli, ↓reduceIte, pauliBaseMat_xz_anticommute]
          ext i j
          simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply]
        refine ⟨hAnti, ?_⟩
        intro hComm
        have h2 := hComm.symm.trans hAnti
        have hNeg : pauliNMat (singleSlotPauli (0 : Fin (n + 1)) .Z) *
            pauliNMat (singleSlotPauli (0 : Fin (n + 1)) .X) = 0 := by
          ext i j
          have hij := congrFun (congrFun h2 i) j
          simp only [Matrix.neg_apply] at hij
          have h2x : (2 : ℂ) * (pauliNMat (singleSlotPauli (0 : Fin (n + 1)) .Z) *
              pauliNMat (singleSlotPauli (0 : Fin (n + 1)) .X)) i j = 0 := by
            rw [two_mul]
            conv_lhs => rhs; rw [hij]
            exact add_neg_cancel _
          exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
        have hSq := congrArg (fun M => M * pauliNMat (singleSlotPauli (0 : Fin (n + 1)) .X)) hNeg
        dsimp only at hSq
        rw [Matrix.zero_mul, Matrix.mul_assoc, pauliNMat_sq, Matrix.mul_one] at hSq
        have hId := congrArg (fun M => pauliNMat (singleSlotPauli (0 : Fin (n + 1)) .Z) * M) hSq
        dsimp only at hId
        rw [Matrix.mul_zero, pauliNMat_sq] at hId
        have h00 := congrFun (congrFun hId 0) 0
        simp at h00
      · intro k'
        have hAntiTail := (pauliN_same_slot_xz_anticommute k').1
        have hHeadX : singleSlotPauli k'.succ .X 0 = .I :=
          if_neg (Fin.succ_ne_zero k').symm
        have hHeadZ : singleSlotPauli k'.succ .Z 0 = .I :=
          if_neg (Fin.succ_ne_zero k').symm
        have hTailX : (fun i : Fin n => singleSlotPauli k'.succ .X i.succ) =
            singleSlotPauli k' .X := by
          funext i; simp [singleSlotPauli, Fin.succ_inj]
        have hTailZ : (fun i : Fin n => singleSlotPauli k'.succ .Z i.succ) =
            singleSlotPauli k' .Z := by
          funext i; simp [singleSlotPauli, Fin.succ_inj]
        have hAnti :
            pauliNMat (singleSlotPauli k'.succ .X) *
              pauliNMat (singleSlotPauli k'.succ .Z) =
            -(pauliNMat (singleSlotPauli k'.succ .Z) *
              pauliNMat (singleSlotPauli k'.succ .X)) := by
          rw [pauliNMat_mul_succ, pauliNMat_mul_succ, hHeadX, hHeadZ, pauliBaseMat_I,
            Matrix.one_mul, hTailX, hTailZ, hAntiTail]
          ext i j
          simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply]
        refine ⟨hAnti, ?_⟩
        intro hComm
        have h2 := hComm.symm.trans hAnti
        have hNeg : pauliNMat (singleSlotPauli k'.succ .Z) *
            pauliNMat (singleSlotPauli k'.succ .X) = 0 := by
          ext i j
          have hij := congrFun (congrFun h2 i) j
          simp only [Matrix.neg_apply] at hij
          have h2x : (2 : ℂ) * (pauliNMat (singleSlotPauli k'.succ .Z) *
              pauliNMat (singleSlotPauli k'.succ .X)) i j = 0 := by
            rw [two_mul]
            conv_lhs => rhs; rw [hij]
            exact add_neg_cancel _
          exact (mul_eq_zero.mp h2x).resolve_left (by norm_num)
        have hSq := congrArg (fun M => M * pauliNMat (singleSlotPauli k'.succ .X)) hNeg
        dsimp only at hSq
        rw [Matrix.zero_mul, Matrix.mul_assoc, pauliNMat_sq, Matrix.mul_one] at hSq
        have hId := congrArg (fun M => pauliNMat (singleSlotPauli k'.succ .Z) * M) hSq
        dsimp only at hId
        rw [Matrix.mul_zero, pauliNMat_sq] at hId
        have h00 := congrFun (congrFun hId 0) 0
        simp at h00

end QuantumMultiBody
