import Dao.Core.Structure.SymmetryComposition
import Dao.Analysis.Quantum.RealComplexTomography
import Dao.Analysis.Geometry.RenouNetwork
import Dao.Analysis.Quantum.QuadraticToRebitBridge
import Dao.Analysis.Quantum.ContactEcho

/-!
# Real chirality of several rebits, odd-cycle frustration, and shared ancillas

Proof-term-linked Rank-1 extension connecting `Dao.Core.Structure.SymmetryComposition`,
`Dao.Core.Structure.HorizonAtlas`, `Dao.Analysis.Quantum.RealComplexTomography`,
`Dao.Analysis.Quantum.QuadraticToRebitBridge`, `Dao.Analysis.Geometry.RenouNetwork`, and
`Dao.Analysis.Quantum.ContactEcho`.

**Main theorem.** `threeRebitFrustratedTripleForcesZero`: for three rebits, every odd-parity
relative-chirality sign triple forces any invariant real matrix to be zero, while every even-parity
triple admits mutually orthogonal trace-1 PSD product-blind states
(`threeRebitConsistentTriplesAdmitStates`).

## Main Results

1. **§1 Exact 2-Body Chirality Sign Correspondence:**
   - `sharedChiralityVecIffNegOne`: on `Fin 2 × Fin 2 → ℝ`,
     `localChiralityA *ᵥ v = localChiralityB *ᵥ v ↔ realSigmaYTensorSigmaY *ᵥ v = -v`
     (and `↔ realBlindPOVMMinus *ᵥ v = v`).
   - `oppositeChiralityVecIffPosOne`:
     `localChiralityA *ᵥ v = -(localChiralityB *ᵥ v) ↔ realSigmaYTensorSigmaY *ᵥ v = v`
     (and `↔ realBlindPOVMPlus *ᵥ v = v`).
   - `sharedChiralityStateIsMinusSector`: matrix-level eigen-sector identities identifying
     `realBlindStateMinus` with shared chirality and `realBlindStatePlus` with opposite chirality.
   - `realifyBipartiteLivesInSharedChiralitySector`: explicit isometry `bipartiteChiralityIso`
     mapping the shared complex `Fin 2` ancilla of `realifyMat` onto the `-1` shared-chirality
     projector `realBlindPOVMMinus` inside `(m × n) × (Fin 2 × Fin 2)`.

2. **§2 3-Rebit Chiral Odd-Cycle Frustration (`W₁₂ W₂₃ W₁₃ = -1`) & Holonomy:**
   - Unified `rebitOp N A` with `rebitOpMul`, `rebitOpTrace`, `rebitOpTranspose`, `rebitOpOne`,
     and `traceSymMulRotGenZero`.
   - For `N = 3`, `w12`, `w23`, `w13` are pairwise commuting symmetric involutions with
     `threeRebitChiralityProductNegOne : w12 * w23 * w13 = -1`.
   - Complete 8-triple classification (`boolSign false = -1`, `boolSign true = +1`):
     `threeRebitFrustratedTripleForcesZero` (all 4 odd-parity triples force `M = 0`) and
     `threeRebitConsistentTriplesAdmitStates` (all 4 even-parity triples yield mutually orthogonal
     trace-1 symmetric PSD product-blind states).
   - `threeRebitFrustrationInstantiatesHolonomy`: maps every sign triple to a 3-cycle
     `GroupHolonomyNet boolXorGroup`, proves odd-parity triples yield `¬ GlobalGauge` via
     `SymmetryComposition.nontrivialGroupHolonomyRefutesGlobalGauge`, and explicitly links
     `(false, false, true)` (`(-1, -1, +1)`) to `HorizonAtlas.mobiusAtlas`.

3. **§3 General `N`-Rebit `2^{N-1}` Product-Blind Superselection Sectors:**
   - For arbitrary `n : ℕ` (`N = n + 1` rebits) and `σ : Fin n → Bool`, constructs `sectorProj n σ`
     and `sectorState n σ := (1 / 2 : ℝ) • sectorProj n σ`.
   - Proves symmetry, idempotence, pairwise orthogonality, PSD, partition of unity, trace `2`
     (hence trace `1` for `sectorState`), universal `(n + 1)`-fold symmetric product blindness
     (`nRebitSectorsProductBlind`), global separation (`nRebitSectorsGloballySeparated`), and
     sector cardinality `2 ^ n`.

4. **§4 Shared `i`, Shared-Rebit Ancilla, and Independent Sources:**
   - `sharedAncillaReproducesBipartiteComplex`: exact real reproduction of bipartite complex
     product observables and unitaries using a shared `Fin 2` ancilla.
   - `sharedAncillaCouplesBothSubsystems`:
     both subsystems' imaginary scalings map to the same `realRotGen` on the shared ancilla,
     contrasting with `RenouNetwork.renouComplexStrictlyBeatsEveryRealNetwork` when independent
     sources forbid cross-source ancilla sharing.
   - `sharedIAncillaAndSourceFacts`: states side by side `complexSharedICollapsesRelativeChirality`,
     the shared-rebit ancilla, and the Renou independent-source separation.

5. **§5 Proof-Term Specializations into `SymmetryComposition`:**
   - `oneSidedTransposeHiddenFromSymmetricParts`: packages `ℤ₂` matrix transpose on `M₂(ℝ)` as a
     `CarrierGroupSys` with symmetric-part invariant observation and invokes
     `SymmetryComposition.pairLocalBlindToRelativeSymmetry` on `realBlindStatePlus` vs
     `realBlindStateMinus`.
   - `contactEchoFlipFacts`: packages `ℤ₂` flip on `Bool` and `FinDist Bool`
     (preserving `ContactEcho.bath`), relates `ContactEcho.first true` / `first false` via the
     async flip `(true, false)`, and re-exports `accounting` (marginals only), `recovered`, `erased`, `echoSplit`;
     note `symmetrizedBoolDist` is identically `fun _ => 1 / 2` (vacuous readout equality).

## Honest Scope, Assumptions & Boundaries

- **Finite-dimensional matrix models only:** All matrix constructions live on finite index types
  over `ℝ` and `ℂ`; no infinite-dimensional Hilbert spaces, C*-algebras, or field theories are
  claimed.
- **Standard tensor-product composition premise:** Multi-rebit blindness, odd-cycle frustration,
  and the Renou independent-source separation rely on the standard Kronecker-product composition
  rule. Alternative real formulations with modified composition rules change the premise and are
  not ruled out here.
- **Domain-free Rank-1 substrate:** Mathematical results only; no empirical or normative claims
  are made beyond the formal statements proved inside Lean.
-/

namespace Dao.Analysis.Quantum.MultiBodyChirality

open scoped Matrix Kronecker BigOperators
open Dao.Core.Structure.GroupFactorization
open Dao.Core.Structure.HorizonAtlas
open Dao.Core.Structure.SymmetryComposition
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Coding
open Dao.Analysis.Quantum.QuantumRelativeEntropy
open Dao.Analysis.Quantum.RealComplexTomography
open Dao.Analysis.Geometry.RenouNetwork
open Dao.Analysis.Quantum.QuadraticToRebitBridge
open Dao.Analysis.Quantum.ContactEcho

noncomputable section

/-! ## §1. Exact 2-Body Chirality Sign Correspondence -/

/-- **§1a:** A real two-rebit vector has shared local chirality (`J_A v = J_B v`) iff it lies in
the `-1` eigenspace of `realSigmaYTensorSigmaY = J_A * J_B`, equivalently the `+1` eigenspace of
`realBlindPOVMMinus`. -/
theorem sharedChiralityVecIffNegOne (v : Fin 2 × Fin 2 → ℝ) :
    (localChiralityA *ᵥ v = localChiralityB *ᵥ v ↔ realSigmaYTensorSigmaY *ᵥ v = -v) ∧
    (realSigmaYTensorSigmaY *ᵥ v = -v ↔ realBlindPOVMMinus *ᵥ v = v) := by
  constructor
  · constructor
    · intro h
      have hA := congrArg (localChiralityA *ᵥ ·) h
      dsimp only at hA
      rw [Matrix.mulVec_mulVec, localChiralityASq, Matrix.neg_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, localChiralityProdEq] at hA
      exact hA.symm
    · intro h
      rw [← localChiralityProdEq, ← Matrix.mulVec_mulVec] at h
      have hA := congrArg (localChiralityA *ᵥ ·) h
      dsimp only at hA
      rw [Matrix.mulVec_mulVec, localChiralityASq, Matrix.neg_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_neg] at hA
      exact (neg_inj.mp hA).symm
  · constructor
    · intro h
      simp only [realBlindPOVMMinus, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h]
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
      ring
    · intro h
      have h2 := congrArg ((2 : ℝ) • ·) h
      simp only [realBlindPOVMMinus, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        smul_smul] at h2
      ext i
      have hi := congrFun h2 i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
      linarith

/-- **§1b:** A real two-rebit vector has opposite local chirality (`J_A v = -J_B v`) iff it lies
in the `+1` eigenspace of `realSigmaYTensorSigmaY = J_A * J_B`, equivalently the `+1` eigenspace
of `realBlindPOVMPlus`. -/
theorem oppositeChiralityVecIffPosOne (v : Fin 2 × Fin 2 → ℝ) :
    (localChiralityA *ᵥ v = -(localChiralityB *ᵥ v) ↔ realSigmaYTensorSigmaY *ᵥ v = v) ∧
    (realSigmaYTensorSigmaY *ᵥ v = v ↔ realBlindPOVMPlus *ᵥ v = v) := by
  constructor
  · constructor
    · intro h
      have hA := congrArg (localChiralityA *ᵥ ·) h
      dsimp only at hA
      rw [Matrix.mulVec_mulVec, localChiralityASq, Matrix.neg_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_neg, Matrix.mulVec_mulVec, localChiralityProdEq] at hA
      exact neg_inj.mp hA.symm
    · intro h
      rw [← localChiralityProdEq, ← Matrix.mulVec_mulVec] at h
      have hA := congrArg (localChiralityA *ᵥ ·) h
      dsimp only at hA
      rw [Matrix.mulVec_mulVec, localChiralityASq, Matrix.neg_mulVec, Matrix.one_mulVec] at hA
      exact hA.symm
  · constructor
    · intro h
      simp only [realBlindPOVMPlus, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, h]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    · intro h
      have h2 := congrArg ((2 : ℝ) • ·) h
      simp only [realBlindPOVMPlus, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        smul_smul] at h2
      ext i
      have hi := congrFun h2 i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
      linarith

/-- **§1c:** At the state-matrix level, `realBlindStateMinus` carries shared chirality
(`J_A ρ₋ = J_B ρ₋`) and `realBlindStatePlus` carries opposite chirality (`J_A ρ₊ = -J_B ρ₊`). -/
theorem sharedChiralityStateIsMinusSector :
    localChiralityA * realBlindStateMinus = localChiralityB * realBlindStateMinus ∧
    localChiralityA * realBlindStatePlus = -(localChiralityB * realBlindStatePlus) := by
  have hSectors := blindStatesAreRelativeChiralitySectors
  constructor
  · have h := congrArg (localChiralityA * ·) hSectors.2.2.2
    dsimp only at h
    rw [← Matrix.mul_assoc, ← localChiralityProdEq, ← Matrix.mul_assoc, localChiralityASq,
      neg_one_mul, Matrix.mul_neg] at h
    exact (neg_inj.mp (by simpa [Matrix.neg_mul] using h)).symm
  · have h := congrArg (localChiralityA * ·) hSectors.2.2.1
    dsimp only at h
    rw [← Matrix.mul_assoc, ← localChiralityProdEq, ← Matrix.mul_assoc, localChiralityASq,
      neg_one_mul] at h
    simpa [Matrix.neg_mul] using h.symm

/-- Canonical `2 × 2` real block representation of a complex number `z`. -/
def realifyBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z.re, -z.im; z.im, z.re]

/-- Isometric embedding of a single shared `Fin 2` ancilla into the shared-chirality `-1`
subspace of two independent `Fin 2` ancillas:
`e₀ = (|0,0⟩ - |1,1⟩) / √2`, `e₁ = (|1,0⟩ + |0,1⟩) / √2`. -/
def bipartiteChiralityIso : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • Matrix.of fun (p : Fin 2 × Fin 2) (a : Fin 2) =>
    match p, a with
    | (0, 0), 0 => (1 : ℝ)
    | (1, 1), 0 => (-1 : ℝ)
    | (1, 0), 1 => (1 : ℝ)
    | (0, 1), 1 => (1 : ℝ)
    | _, _ => (0 : ℝ)

theorem bipartiteChiralityIsoOrthonormal :
    bipartiteChiralityIsoᵀ * bipartiteChiralityIso = 1 := by
  have hsq : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [bipartiteChiralityIso, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    field_simp [hne] <;> linarith [hsq]

theorem bipartiteChiralityIsoProjectsMinus :
    bipartiteChiralityIso * bipartiteChiralityIsoᵀ = realBlindPOVMMinus := by
  have hsq : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bipartiteChiralityIso, realBlindPOVMMinus, realSigmaYTensorSigmaY, realRotGen,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    field_simp [hne] <;> linarith [hsq]

theorem bipartiteChiralityIsoIntertwinesBlock (z w : ℂ) :
    (realifyBlock z ⊗ₖ realifyBlock w) * bipartiteChiralityIso =
      bipartiteChiralityIso * realifyBlock (z * w) := by
  ext ⟨i, j⟩ a
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    simp [realifyBlock, bipartiteChiralityIso, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- Full-system isometric lift from `(m × n) × Fin 2` (shared ancilla) to
`(m × n) × (Fin 2 × Fin 2)` (two local ancillas). -/
def bipartiteChiralityLift (m n : Type*) [DecidableEq m] [DecidableEq n] :
    Matrix ((m × n) × (Fin 2 × Fin 2)) ((m × n) × Fin 2) ℝ :=
  (1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ bipartiteChiralityIso

/-- Reindexing equivalence between `(m × Fin 2) × (n × Fin 2)` and
`(m × n) × (Fin 2 × Fin 2)`. -/
def swapMiddleEquiv (m n : Type*) : (m × Fin 2) × (n × Fin 2) ≃ (m × n) × (Fin 2 × Fin 2) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **§1d:** Exact sign-convention bridge for bipartite `realifyMat`. Under the canonical isometry
`bipartiteChiralityLift m n`:
1. Its range projection is exactly `1_{m×n} ⊗ₖ realBlindPOVMMinus` (the shared-chirality `-1`
   sector, satisfying `J_A = J_B`).
2. Every reindexed bipartite product `realifyMat A ⊗ₖ realifyMat B` (covering states and unitaries)
   intertwines the lift with `realifyMat (A ⊗ₖ B)`.
3. For any normalized complex state `ρ` on `m × n`, the lifted real state
   `V * ((1/2) • realifyMat ρ.mat) * Vᵀ` is fixed by `1_{m×n} ⊗ₖ realBlindPOVMMinus`, is PSD,
   has trace `1`, and is annihilated by `1_{m×n} ⊗ₖ realBlindPOVMPlus`. -/
theorem realifyBipartiteLivesInSharedChiralitySector {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (ρ : DensityState (m × n)) :
    let V := bipartiteChiralityLift m n
    let PMinus : Matrix ((m × n) × (Fin 2 × Fin 2)) ((m × n) × (Fin 2 × Fin 2)) ℝ :=
      (1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ realBlindPOVMMinus
    let PPlus : Matrix ((m × n) × (Fin 2 × Fin 2)) ((m × n) × (Fin 2 × Fin 2)) ℝ :=
      (1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ realBlindPOVMPlus
    let rhoLift := V * ((1 / 2 : ℝ) • realifyMat ρ.mat) * Vᵀ
    Vᵀ * V = 1 ∧
    V * Vᵀ = PMinus ∧
    (Matrix.reindex (swapMiddleEquiv m n) (swapMiddleEquiv m n) (realifyMat A ⊗ₖ realifyMat B)) * V =
      V * realifyMat (A ⊗ₖ B) ∧
    Vᵀ * (Matrix.reindex (swapMiddleEquiv m n) (swapMiddleEquiv m n)
      (realifyMat A ⊗ₖ realifyMat B)) * V = realifyMat (A ⊗ₖ B) ∧
    PMinus * rhoLift = rhoLift ∧
    PPlus * rhoLift = 0 ∧
    RealIsPosSemidef rhoLift ∧
    rhoLift.trace = 1 := by
  dsimp only
  let V := bipartiteChiralityLift m n
  have hTrKron : (V)ᵀ =
      (1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ bipartiteChiralityIsoᵀ := by
    ext ⟨⟨i, j⟩, a⟩ ⟨⟨k, l⟩, ⟨b, c⟩⟩
    simp [V, bipartiteChiralityLift, Matrix.transpose_apply,
      Matrix.one_apply, eq_comm]
  have hVtV : Vᵀ * V = 1 := by
    rw [hTrKron]
    change ((1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ bipartiteChiralityIsoᵀ) *
        ((1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ bipartiteChiralityIso) = 1
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, bipartiteChiralityIsoOrthonormal,
      Matrix.one_kronecker_one]
  have hVVt : V * Vᵀ = (1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ realBlindPOVMMinus := by
    rw [hTrKron]
    change ((1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ bipartiteChiralityIso) *
        ((1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ bipartiteChiralityIsoᵀ) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, bipartiteChiralityIsoProjectsMinus]
  have hInter :
      (Matrix.reindex (swapMiddleEquiv m n) (swapMiddleEquiv m n) (realifyMat A ⊗ₖ realifyMat B)) * V =
      V * realifyMat (A ⊗ₖ B) := by
    ext ⟨⟨i, j⟩, ⟨a, b⟩⟩ ⟨⟨k, l⟩, c⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.reindex_apply, Matrix.submatrix_apply,
      swapMiddleEquiv, Matrix.kronecker_apply, realifyMat,
      Matrix.of_apply, V, bipartiteChiralityLift, Matrix.one_apply, Prod.mk.injEq]
    have hL :
        (∑ x : m, ∑ y : n, ∑ u : Fin 2, ∑ v : Fin 2,
          (realifyBlock (A i x) a u * realifyBlock (B j y) b v) *
          ((if x = k ∧ y = l then (1 : ℝ) else 0) * bipartiteChiralityIso (u, v) c)) =
        ((realifyBlock (A i k) ⊗ₖ realifyBlock (B j l)) * bipartiteChiralityIso) (a, b) c := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l]
        · simp
        · intro y _ hy; simp [hy]
        · intro hl; exact (hl (Finset.mem_univ l)).elim
      · intro x _ hx; simp [hx]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hR :
        (∑ x : m, ∑ y : n, ∑ u : Fin 2,
          ((if i = x ∧ j = y then (1 : ℝ) else 0) * bipartiteChiralityIso (a, b) u) *
          realifyBlock (A x k * B y l) u c) =
        (bipartiteChiralityIso * realifyBlock (A i k * B j l)) (a, b) c := by
      simp only [Matrix.mul_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro x _ hx; simp [Ne.symm hx]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    change (∑ x : m, ∑ y : n, ∑ u : Fin 2, ∑ v : Fin 2,
          (realifyBlock (A i x) a u * realifyBlock (B j y) b v) *
          ((if x = k ∧ y = l then (1 : ℝ) else 0) * bipartiteChiralityIso (u, v) c)) =
        (∑ x : m, ∑ y : n, ∑ u : Fin 2,
          ((if i = x ∧ j = y then (1 : ℝ) else 0) * bipartiteChiralityIso (a, b) u) *
          realifyBlock (A x k * B y l) u c)
    rw [hL, hR, bipartiteChiralityIsoIntertwinesBlock]
  have hConj :
      Vᵀ * (Matrix.reindex (swapMiddleEquiv m n) (swapMiddleEquiv m n)
        (realifyMat A ⊗ₖ realifyMat B)) * V = realifyMat (A ⊗ₖ B) := by
    rw [Matrix.mul_assoc, hInter, ← Matrix.mul_assoc, hVtV, Matrix.one_mul]
  have hPMV : ((1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ realBlindPOVMMinus) * V = V := by
    rw [← hVVt, Matrix.mul_assoc, hVtV, Matrix.mul_one]
  have hPPV : ((1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ realBlindPOVMPlus) * V = 0 := by
    rw [← hPMV, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      splitZeroDivisorsMapToRealBlindPOVM.2.2.2.1]
    simp
  have hFix : ((1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ realBlindPOVMMinus) *
      (V * ((1 / 2 : ℝ) • realifyMat ρ.mat) * Vᵀ) =
      V * ((1 / 2 : ℝ) • realifyMat ρ.mat) * Vᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPMV]
  have hAnn : ((1 : Matrix (m × n) (m × n) ℝ) ⊗ₖ realBlindPOVMPlus) *
      (V * ((1 / 2 : ℝ) • realifyMat ρ.mat) * Vᵀ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPPV, Matrix.zero_mul, Matrix.zero_mul]
  have hPsd : RealIsPosSemidef (V * ((1 / 2 : ℝ) • realifyMat ρ.mat) * Vᵀ) := by
    have hBase := realPsdSmul (realifyMat_preserves_psd ρ.psd) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hSym : (realifyMat ρ.mat)ᵀ = realifyMat ρ.mat :=
      smul_right_injective (Matrix ((m × n) × Fin 2) ((m × n) × Fin 2) ℝ)
        (by norm_num : (1 / 2 : ℝ) ≠ 0) (by simpa [Matrix.transpose_smul] using hBase.1)
    refine ⟨by simp [Matrix.transpose_mul, hSym, Matrix.mul_assoc], fun v => ?_⟩
    have hv : v ᵥ* V = Vᵀ *ᵥ v := by
      simpa using (Matrix.vecMul_transpose Vᵀ v)
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hv]
    exact hBase.2 (Vᵀ *ᵥ v)
  have hTr : (V * ((1 / 2 : ℝ) • realifyMat ρ.mat) * Vᵀ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
      Matrix.trace_smul, realifyMat_trace, ρ.traceOne, Complex.one_re, smul_eq_mul]
    norm_num
  exact ⟨hVtV, hVVt, hInter, hConj, hFix, hAnn, hPsd, hTr⟩

/-! ## §2. Unified `N`-Rebit Product Operator & 3-Rebit Odd-Cycle Frustration -/

/-- `N`-rebit tensor product operator `(A₀ ⊗ ⋯ ⊗ A_{N-1})` on `Fin N → Fin 2`. -/
def rebitOp (N : ℕ) (A : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  Matrix.of fun u v => ∏ k : Fin N, A k (u k) (v k)

theorem rebitOpMul (N : ℕ) (A B : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    rebitOp N A * rebitOp N B = rebitOp N (fun k => A k * B k) := by
  ext u v
  simp only [rebitOp, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun k x => A k (u k) x * B k x (v k)).symm

theorem rebitOpTrace (N : ℕ) (A : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    (rebitOp N A).trace = ∏ k : Fin N, (A k).trace := by
  simp only [rebitOp, Matrix.trace, Matrix.diag, Matrix.of_apply]
  exact (Fintype.prod_sum fun k x => A k x x).symm

theorem rebitOpTranspose (N : ℕ) (A : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    (rebitOp N A)ᵀ = rebitOp N (fun k => (A k)ᵀ) := rfl

theorem rebitOpOne (N : ℕ) :
    rebitOp N (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext u v
  by_cases h : u = v
  · subst h
    simp [rebitOp, Matrix.one_apply]
  · simp only [rebitOp, Matrix.of_apply, Matrix.one_apply, h, ↓reduceIte]
    have hDiff : ∃ k : Fin N, u k ≠ v k := by
      by_contra hAll
      push Not at hAll
      exact h (funext hAll)
    obtain ⟨k, hk⟩ := hDiff
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem rebitOpUpdateSmul (N : ℕ) (c : ℝ) (i : Fin N) (A : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    rebitOp N (Function.update A i (c • A i)) = c • rebitOp N A := by
  ext u v
  simp only [rebitOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k => A k (u k) (v k)) (Finset.mem_univ i)]
  have hRest :
      ∏ k ∈ Finset.univ.erase i, Function.update A i (c • A i) k (u k) (v k) =
      ∏ k ∈ Finset.univ.erase i, A k (u k) (v k) :=
    Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [hRest, Function.update_self]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem rebitOpUpdateNeg (N : ℕ) (i : Fin N) (A : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    rebitOp N (Function.update A i (-A i)) = -rebitOp N A := by
  simpa using rebitOpUpdateSmul N (-1) i A

theorem traceSymMulRotGenZero (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : Aᵀ = A) :
    (A * realRotGen).trace = 0 := by
  have h01 : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, realRotGen, h01]

/-- Sign encoding for pair chirality labels: `false ↦ -1` (shared), `true ↦ +1` (opposite). -/
def boolSign : Bool → ℝ
  | false => -1
  | true => 1

theorem boolSignSq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

theorem boolSignNeMul (a b : Bool) (h : a ≠ b) : boolSign a * boolSign b = -1 := by
  cases a <;> cases b <;> simp_all [boolSign]

theorem boolSignProdThree (a b c : Bool) :
    boolSign a * boolSign b * boolSign c = if (a ^^ b ^^ c) then 1 else -1 := by
  cases a <;> cases b <;> cases c <;> norm_num [boolSign]

/-- Single-site complex structure `J_k` on `n + 1` rebits. -/
def chiralityJN (n : ℕ) (k : Fin (n + 1)) :
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℝ :=
  rebitOp (n + 1) (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) k realRotGen)

theorem chiralityJNSq (n : ℕ) (k : Fin (n + 1)) :
    chiralityJN n k * chiralityJN n k = -1 := by
  unfold chiralityJN
  rw [rebitOpMul]
  have hFun :
      (fun j => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) k realRotGen j *
                Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) k realRotGen j) =
      Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) k (-1) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [realRotGen_sq]
    · simp [hj]
  rw [hFun, rebitOpUpdateNeg, rebitOpOne]

theorem chiralityJNTranspose (n : ℕ) (k : Fin (n + 1)) :
    (chiralityJN n k)ᵀ = -chiralityJN n k := by
  unfold chiralityJN
  rw [rebitOpTranspose]
  have hFun :
      (fun j => (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) k realRotGen j)ᵀ) =
      Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) k (-realRotGen) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [realRotGen_skew]
    · simp [hj]
  have hNeg := rebitOpUpdateNeg (n + 1) k
    (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) k realRotGen)
  simp only [Function.update_self, Function.update_idem] at hNeg
  rw [hFun, hNeg]

theorem chiralityJNComm (n : ℕ) (i j : Fin (n + 1)) :
    chiralityJN n i * chiralityJN n j = chiralityJN n j * chiralityJN n i := by
  unfold chiralityJN
  rw [rebitOpMul, rebitOpMul]
  congr 1
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; rfl
  · simp only [Function.update_of_ne hj, Matrix.mul_one, Matrix.one_mul]
  · simp only [Function.update_of_ne hi, Matrix.mul_one, Matrix.one_mul]
  · simp only [Function.update_of_ne hi, Function.update_of_ne hj]

/-- Pairwise relative chirality operator `J_i * J_j` on `n + 1` rebits. -/
def pairWN (n : ℕ) (i j : Fin (n + 1)) :
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℝ :=
  chiralityJN n i * chiralityJN n j

theorem pairWNSymm (n : ℕ) (i j : Fin (n + 1)) : (pairWN n i j)ᵀ = pairWN n i j := by
  unfold pairWN
  rw [Matrix.transpose_mul, chiralityJNTranspose, chiralityJNTranspose,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, chiralityJNComm]

theorem pairWNSq (n : ℕ) (i j : Fin (n + 1)) : pairWN n i j * pairWN n i j = 1 := by
  unfold pairWN
  calc
    chiralityJN n i * chiralityJN n j * (chiralityJN n i * chiralityJN n j)
        = (chiralityJN n i * chiralityJN n i) * (chiralityJN n j * chiralityJN n j) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (chiralityJN n j), chiralityJNComm n j i,
              Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = (-1) * (-1) := by rw [chiralityJNSq, chiralityJNSq]
    _ = 1 := by simp

theorem pairWNComm (n : ℕ) (i j k l : Fin (n + 1)) :
    pairWN n i j * pairWN n k l = pairWN n k l * pairWN n i j := by
  unfold pairWN
  calc
    chiralityJN n i * chiralityJN n j * (chiralityJN n k * chiralityJN n l)
        = chiralityJN n i * (chiralityJN n k * chiralityJN n j) * chiralityJN n l := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (chiralityJN n j) (chiralityJN n k),
              chiralityJNComm n j k]
    _ = chiralityJN n k * (chiralityJN n i * chiralityJN n j) * chiralityJN n l := by
            simp only [← Matrix.mul_assoc (chiralityJN n i) (chiralityJN n k),
              chiralityJNComm n i k, Matrix.mul_assoc]
    _ = chiralityJN n k * chiralityJN n i * (chiralityJN n l * chiralityJN n j) := by
            simp only [Matrix.mul_assoc, chiralityJNComm n j l]
    _ = chiralityJN n k * chiralityJN n l * (chiralityJN n i * chiralityJN n j) := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (chiralityJN n i) (chiralityJN n l),
              chiralityJNComm n i l]

/-- Pairwise relative chirality `W_{0, k+1} = J_0 * J_{k+1}` anchored at site `0`. -/
def pairW0 (n : ℕ) (k : Fin n) :
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℝ :=
  pairWN n 0 k.succ

theorem pairW0Symm (n : ℕ) (k : Fin n) : (pairW0 n k)ᵀ = pairW0 n k := pairWNSymm n 0 k.succ
theorem pairW0Sq (n : ℕ) (k : Fin n) : pairW0 n k * pairW0 n k = 1 := pairWNSq n 0 k.succ
theorem pairW0Comm (n : ℕ) (j k : Fin n) :
    pairW0 n j * pairW0 n k = pairW0 n k * pairW0 n j := pairWNComm n 0 j.succ 0 k.succ

/-- Single-site complex structure on 3 rebits. -/
abbrev chiralityJ (k : Fin 3) := chiralityJN 2 k

/-- Pairwise relative chirality operator on 3 rebits. -/
abbrev pairW (i j : Fin 3) := pairWN 2 i j

/-- `W₁₂ = J₀ * J₁`. -/
abbrev w12 := pairW 0 1
/-- `W₂₃ = J₁ * J₂`. -/
abbrev w23 := pairW 1 2
/-- `W₁₃ = J₀ * J₂`. -/
abbrev w13 := pairW 0 2

theorem w12Sq : w12 * w12 = 1 := pairWNSq 2 0 1
theorem w23Sq : w23 * w23 = 1 := pairWNSq 2 1 2
theorem w13Sq : w13 * w13 = 1 := pairWNSq 2 0 2
theorem w12Symm : w12ᵀ = w12 := pairWNSymm 2 0 1
theorem w23Symm : w23ᵀ = w23 := pairWNSymm 2 1 2
theorem w13Symm : w13ᵀ = w13 := pairWNSymm 2 0 2

theorem threeRebitPairComm :
    w12 * w23 = w23 * w12 ∧ w12 * w13 = w13 * w12 ∧ w23 * w13 = w13 * w23 :=
  ⟨pairWNComm 2 0 1 1 2, pairWNComm 2 0 1 0 2, pairWNComm 2 1 2 0 2⟩

/-- **§2a (3-Rebit Odd-Cycle Identity):** `W₁₂ * W₂₃ * W₁₃ = -1`. -/
theorem threeRebitChiralityProductNegOne :
    w12 * w23 * w13 = -(1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ) := by
  unfold w12 w23 w13 pairW pairWN
  calc
    chiralityJ 0 * chiralityJ 1 * (chiralityJ 1 * chiralityJ 2) * (chiralityJ 0 * chiralityJ 2)
        = (chiralityJ 0 * (chiralityJ 1 * chiralityJ 1) * chiralityJ 2) *
            (chiralityJ 0 * chiralityJ 2) := by
              simp only [Matrix.mul_assoc]
    _ = -(chiralityJ 0 * chiralityJ 2) * (chiralityJ 0 * chiralityJ 2) := by
              rw [chiralityJNSq 2 1, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
    _ = -((chiralityJ 0 * chiralityJ 2) * (chiralityJ 0 * chiralityJ 2)) := by
              rw [Matrix.neg_mul]
    _ = -1 := by
              change -(pairWN 2 0 2 * pairWN 2 0 2) = -1
              rw [pairWNSq 2 0 2]

/-- **§2b (All 4 Frustrated Odd-Parity Triples Force `M = 0`):** whenever
`s₁₂ ^^ s₂₃ ^^ s₁₃ = true` (including Möbius `(false, false, true)` = `(-1, -1, +1)` and
all-opposite `(true, true, true)` = `(+1, +1, +1)`), no nonzero matrix (hence no trace-1
density matrix) can simultaneously satisfy all three eigen-sector equations. -/
theorem threeRebitFrustratedTripleForcesZero (s12 s23 s13 : Bool)
    (hOdd : (s12 ^^ s23 ^^ s13) = true)
    (M : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)
    (h12 : w12 * M = boolSign s12 • M)
    (h23 : w23 * M = boolSign s23 • M)
    (h13 : w13 * M = boolSign s13 • M) :
    M = 0 := by
  have hProd : (w12 * w23 * w13) * M = (boolSign s12 * boolSign s23 * boolSign s13) • M := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h13, Matrix.mul_smul, h23,
      Matrix.mul_smul, Matrix.mul_smul, h12, smul_smul, smul_smul]
    congr 1; ring
  rw [threeRebitChiralityProductNegOne, neg_one_mul, boolSignProdThree, hOdd,
    if_pos rfl, one_smul] at hProd
  ext u v
  have hEntry := congrFun (congrFun hProd u) v
  simp only [Matrix.neg_apply, Matrix.zero_apply] at hEntry ⊢
  linarith

/-! ## §3. General `N`-Rebit `2^{N-1}` Mutually Orthogonal Product-Blind Sectors -/

/-- Commuting single-pair projector `(1 / 2) • (1 + boolSign b • pairW0 n k)`. -/
def pairProj (n : ℕ) (b : Bool) (k : Fin n) :
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 + boolSign b • pairW0 n k)

theorem pairProjSymm (n : ℕ) (b : Bool) (k : Fin n) : (pairProj n b k)ᵀ = pairProj n b k := by
  simp only [pairProj, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
    pairW0Symm]

theorem pairProjIdem (n : ℕ) (b : Bool) (k : Fin n) :
    pairProj n b k * pairProj n b k = pairProj n b k := by
  unfold pairProj
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    pairW0Sq, smul_smul, smul_smul, boolSignSq, one_smul]
  ext u v
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem pairProjOrth (n : ℕ) {a b : Bool} (hNe : a ≠ b) (k : Fin n) :
    pairProj n a k * pairProj n b k = 0 := by
  unfold pairProj
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    pairW0Sq, smul_smul, smul_smul, boolSignNeMul a b hNe]
  ext u v
  cases a <;> cases b <;>
    (try exact absurd rfl hNe) <;>
    simp only [boolSign, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul] <;>
    ring

theorem pairProjSumOne (n : ℕ) (k : Fin n) :
    pairProj n false k + pairProj n true k = 1 := by
  ext u v
  simp only [pairProj, boolSign, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem pairProjComm (n : ℕ) (a b : Bool) (j k : Fin n) :
    pairProj n a j * pairProj n b k = pairProj n b k * pairProj n a j := by
  unfold pairProj
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, pairW0Comm n j k]
  ext u v
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Recursive product of commuting pair projectors over the first `m ≤ n` pairs. -/
def sectorProjUpTo (n : ℕ) : (m : ℕ) → m ≤ n → (Fin m → Bool) →
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℝ
  | 0, _, _ => 1
  | m + 1, hm, σ =>
    pairProj n (σ ⟨m, Nat.lt_succ_self m⟩) ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ *
      sectorProjUpTo n m (Nat.le_of_succ_le hm) (fun k => σ k.castSucc)

/-- Superselection projector on `n + 1` rebits indexed by `σ : Fin n → Bool`. -/
def sectorProj (n : ℕ) (σ : Fin n → Bool) :
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℝ :=
  sectorProjUpTo n n le_rfl σ

/-- Trace-normalized state `(1 / 2) • sectorProj n σ` on `n + 1` rebits. -/
def sectorState (n : ℕ) (σ : Fin n → Bool) :
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℝ :=
  (1 / 2 : ℝ) • sectorProj n σ

private theorem pairProjCommSectorUpTo (n : ℕ) (b : Bool) (j : Fin n) :
    ∀ (m : ℕ) (hm : m ≤ n) (σ : Fin m → Bool),
      pairProj n b j * sectorProjUpTo n m hm σ = sectorProjUpTo n m hm σ * pairProj n b j
  | 0, _, _ => by simp [sectorProjUpTo]
  | m + 1, hm, σ => by
    unfold sectorProjUpTo
    rw [← Matrix.mul_assoc, pairProjComm, Matrix.mul_assoc,
      pairProjCommSectorUpTo n b j m (Nat.le_of_succ_le hm) _, ← Matrix.mul_assoc]

private theorem sectorProjUpToSymm (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (σ : Fin m → Bool),
      (sectorProjUpTo n m hm σ)ᵀ = sectorProjUpTo n m hm σ
  | 0, _, _ => by simp [sectorProjUpTo]
  | m + 1, hm, σ => by
    unfold sectorProjUpTo
    rw [Matrix.transpose_mul, pairProjSymm,
      sectorProjUpToSymm n m (Nat.le_of_succ_le hm) _, ← pairProjCommSectorUpTo]

private theorem sectorProjUpToIdem (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (σ : Fin m → Bool),
      sectorProjUpTo n m hm σ * sectorProjUpTo n m hm σ = sectorProjUpTo n m hm σ
  | 0, _, _ => by simp [sectorProjUpTo]
  | m + 1, hm, σ => by
    unfold sectorProjUpTo
    set P := pairProj n (σ ⟨m, Nat.lt_succ_self m⟩) ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩
    set Q := sectorProjUpTo n m (Nat.le_of_succ_le hm) (fun k => σ k.castSucc)
    have hComm : Q * P = P * Q := (pairProjCommSectorUpTo n _ _ m _ _).symm
    calc
      (P * Q) * (P * Q) = P * ((Q * P) * Q) := by simp only [Matrix.mul_assoc]
      _ = (P * P) * (Q * Q) := by rw [hComm]; simp only [Matrix.mul_assoc]
      _ = P * Q := by rw [pairProjIdem, sectorProjUpToIdem n m _ _]

private theorem sectorProjUpToOrth (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) {σ τ : Fin m → Bool}, σ ≠ τ →
      sectorProjUpTo n m hm σ * sectorProjUpTo n m hm τ = 0
  | 0, _, σ, τ, hNe => absurd (funext fun k => Fin.elim0 k) hNe
  | m + 1, hm, σ, τ, hNe => by
    unfold sectorProjUpTo
    set idx : Fin n := ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩
    set P₁ := pairProj n (σ ⟨m, Nat.lt_succ_self m⟩) idx
    set P₂ := pairProj n (τ ⟨m, Nat.lt_succ_self m⟩) idx
    set Q₁ := sectorProjUpTo n m (Nat.le_of_succ_le hm) (fun k => σ k.castSucc)
    set Q₂ := sectorProjUpTo n m (Nat.le_of_succ_le hm) (fun k => τ k.castSucc)
    have hComm : Q₁ * P₂ = P₂ * Q₁ := (pairProjCommSectorUpTo n _ _ m _ _).symm
    have hFactor : (P₁ * Q₁) * (P₂ * Q₂) = (P₁ * P₂) * (Q₁ * Q₂) := by
      calc
        (P₁ * Q₁) * (P₂ * Q₂) = P₁ * ((Q₁ * P₂) * Q₂) := by simp only [Matrix.mul_assoc]
        _ = (P₁ * P₂) * (Q₁ * Q₂) := by rw [hComm]; simp only [Matrix.mul_assoc]
    rw [hFactor]
    by_cases hLast : σ ⟨m, Nat.lt_succ_self m⟩ = τ ⟨m, Nat.lt_succ_self m⟩
    · have hInit : (fun k : Fin m => σ k.castSucc) ≠ (fun k : Fin m => τ k.castSucc) := by
        intro hEq
        apply hNe
        funext k
        by_cases hk : k.val < m
        · exact congrFun hEq ⟨k.val, hk⟩
        · have hEqIdx : k = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp k.isLt) (Nat.le_of_not_lt hk))
          rw [hEqIdx, hLast]
      rw [sectorProjUpToOrth n m _ hInit, Matrix.mul_zero]
    · rw [pairProjOrth n hLast idx, Matrix.zero_mul]

private theorem sectorProjUpToSumOne (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      ∑ σ : Fin m → Bool, sectorProjUpTo n m hm σ = 1
  | 0, _ => by
    rw [Finset.univ_unique]
    simp [sectorProjUpTo]
  | m + 1, hm => by
    let eqv : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.2 p.1
        invFun := fun σ => (σ ⟨m, Nat.lt_succ_self m⟩, fun k => σ k.castSucc)
        left_inv := fun ⟨b, f⟩ => Prod.ext (by simp [Fin.snoc]) (funext fun k => by simp [Fin.snoc])
        right_inv := fun σ => funext fun k => by
          by_cases hk : k.val < m
          · simp [Fin.snoc, hk]
          · have hkEq : k = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
            subst hkEq
            simp [Fin.snoc, Fin.last] }
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    have hTerm (b : Bool) (f : Fin m → Bool) :
        sectorProjUpTo n (m + 1) hm (eqv (b, f)) =
          pairProj n b ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ *
            sectorProjUpTo n m (Nat.le_of_succ_le hm) f := by
      have hL : eqv (b, f) ⟨m, Nat.lt_succ_self m⟩ = b := by simp [eqv, Fin.snoc]
      have hI : (fun k : Fin m => eqv (b, f) k.castSucc) = f := funext fun k => by
        simp [eqv, Fin.snoc]
      rw [sectorProjUpTo]
      rw [hL, hI]
    simp_rw [hTerm]
    rw [Finset.sum_congr rfl fun b _ => by
      rw [← Finset.mul_sum, sectorProjUpToSumOne n m (Nat.le_of_succ_le hm), Matrix.mul_one]]
    rw [Fintype.sum_bool, add_comm (pairProj n true _) (pairProj n false _), pairProjSumOne]

private theorem pairW0MulRebitOp (n : ℕ) (k : Fin n)
    (B : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℝ) :
    rebitOp (n + 1) B * pairW0 n k =
      rebitOp (n + 1)
        (Function.update (Function.update B 0 (B 0 * realRotGen)) k.succ (B k.succ * realRotGen)) := by
  unfold pairW0 pairWN chiralityJN
  rw [rebitOpMul, rebitOpMul]
  congr 1
  funext j
  by_cases h0 : j = 0
  · subst h0
    have hNe : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    simp [hNe]
  · by_cases hk : j = k.succ
    · subst hk; simp [h0]
    · simp [h0, hk]

private theorem traceRebitOpSectorProjUpToZero (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (σ : Fin m → Bool)
      (B : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℝ) (r : Fin (n + 1)),
      m < r.val → (B r).trace = 0 →
      (rebitOp (n + 1) B * sectorProjUpTo n m hm σ).trace = 0
  | 0, _, _, B, r, _, hTr => by
    simp only [sectorProjUpTo, Matrix.mul_one, rebitOpTrace]
    exact Finset.prod_eq_zero (Finset.mem_univ r) hTr
  | m + 1, hm, σ, B, r, hr, hTr => by
    unfold sectorProjUpTo pairProj
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul]
    have h1 : (rebitOp (n + 1) B * sectorProjUpTo n m (Nat.le_of_succ_le hm)
        (fun k => σ k.castSucc)).trace = 0 :=
      traceRebitOpSectorProjUpToZero n m (Nat.le_of_succ_le hm) _ B r (by omega) hTr
    have h2 : (rebitOp (n + 1) B * (pairW0 n ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ *
        sectorProjUpTo n m (Nat.le_of_succ_le hm) (fun k => σ k.castSucc))).trace = 0 := by
      rw [← Matrix.mul_assoc, pairW0MulRebitOp]
      apply traceRebitOpSectorProjUpToZero n m (Nat.le_of_succ_le hm) _ _ r (by omega)
      have hr0 : r ≠ 0 := fun h => by subst h; simp at hr
      have hrm : r ≠ (⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ : Fin n).succ := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      simp only [Function.update_of_ne hrm, Function.update_of_ne hr0, hTr]
    simp [h1, h2]

private theorem traceRebitOpSectorProjUpTo (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (σ : Fin m → Bool)
      (B : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ j : Fin m, (B (j.castLE hm).succ)ᵀ = B (j.castLE hm).succ) →
      (rebitOp (n + 1) B * sectorProjUpTo n m hm σ).trace =
        (1 / 2 : ℝ) ^ m * (rebitOp (n + 1) B).trace
  | 0, _, _, B, _ => by simp [sectorProjUpTo]
  | m + 1, hm, σ, B, hSym => by
    unfold sectorProjUpTo pairProj
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul]
    set kIdx : Fin n := ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩
    have h1 := traceRebitOpSectorProjUpTo n m (Nat.le_of_succ_le hm)
      (fun j => σ j.castSucc) B (fun j => hSym j.castSucc)
    have h2 : (rebitOp (n + 1) B * (pairW0 n kIdx *
        sectorProjUpTo n m (Nat.le_of_succ_le hm) (fun j => σ j.castSucc))).trace = 0 := by
      rw [← Matrix.mul_assoc, pairW0MulRebitOp]
      apply traceRebitOpSectorProjUpToZero n m (Nat.le_of_succ_le hm) _ _ kIdx.succ
        (by simp [kIdx])
      rw [Function.update_self]
      exact traceSymMulRotGenZero (B kIdx.succ) (hSym ⟨m, Nat.lt_succ_self m⟩)
    rw [h1, h2]
    simp only [smul_eq_mul, mul_zero, add_zero, pow_succ]
    ring

theorem sectorProjSymmetric (n : ℕ) (σ : Fin n → Bool) :
    (sectorProj n σ)ᵀ = sectorProj n σ :=
  sectorProjUpToSymm n n le_rfl σ

theorem sectorProjIdem (n : ℕ) (σ : Fin n → Bool) :
    sectorProj n σ * sectorProj n σ = sectorProj n σ :=
  sectorProjUpToIdem n n le_rfl σ

theorem sectorProjOrthogonal (n : ℕ) {σ τ : Fin n → Bool} (hNe : σ ≠ τ) :
    sectorProj n σ * sectorProj n τ = 0 :=
  sectorProjUpToOrth n n le_rfl hNe

theorem sectorProjPosSemidef (n : ℕ) (σ : Fin n → Bool) :
    RealIsPosSemidef (sectorProj n σ) := by
  have hGram : (sectorProj n σ)ᵀ * sectorProj n σ = sectorProj n σ := by
    rw [sectorProjSymmetric, sectorProjIdem]
  rw [← hGram]
  exact realGramPsd (sectorProj n σ)

theorem sectorProjSumOne (n : ℕ) :
    ∑ σ : Fin n → Bool, sectorProj n σ = 1 :=
  sectorProjUpToSumOne n n le_rfl

theorem sectorProjTraceTwo (n : ℕ) (σ : Fin n → Bool) :
    (sectorProj n σ).trace = 2 := by
  have h := traceRebitOpSectorProjUpTo n n le_rfl σ
    (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ => Matrix.transpose_one)
  rw [rebitOpOne, Matrix.one_mul] at h
  have hTr1 : (1 : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℝ).trace =
      (2 : ℝ) ^ (n + 1) := by
    simp [Matrix.trace]
  rw [show sectorProj n σ = sectorProjUpTo n n le_rfl σ from rfl, h, hTr1, pow_succ]
  have hPow : ((1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  linarith [mul_assoc ((1 / 2 : ℝ) ^ n) ((2 : ℝ) ^ n) (2 : ℝ)]

/-- **§3a:** Every `sectorState n σ` is PSD and trace-normalized (`trace = 1`). -/
theorem sectorStateValid (n : ℕ) (σ : Fin n → Bool) :
    RealIsPosSemidef (sectorState n σ) ∧ (sectorState n σ).trace = 1 :=
  ⟨realPsdSmul (sectorProjPosSemidef n σ) (by norm_num), by
    simp [sectorState, Matrix.trace_smul, sectorProjTraceTwo]⟩

/-- **§3b:** For every `n : ℕ` (`N = n + 1` rebits) and EVERY `(n + 1)`-fold product of real
symmetric observables, all `2^n` sector states produce identical expectation values. -/
theorem nRebitSectorsProductBlind (n : ℕ)
    (A : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℝ) (hSym : ∀ k, (A k)ᵀ = A k)
    (σ τ : Fin n → Bool) :
    (rebitOp (n + 1) A * sectorState n σ).trace = (rebitOp (n + 1) A * sectorState n τ).trace := by
  have hEval (ρ : Fin n → Bool) :
      (rebitOp (n + 1) A * sectorState n ρ).trace =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (rebitOp (n + 1) A).trace) := by
    unfold sectorState sectorProj
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      traceRebitOpSectorProjUpTo n n le_rfl ρ A (fun j => hSym (j.castLE le_rfl).succ)]
  rw [hEval σ, hEval τ]

/-- **§3c:** Globally, `{sectorProj n σ}` forms a sharp projective measurement perfectly
separating all `2^n` sectors. -/
theorem nRebitSectorsGloballySeparated (n : ℕ) (σ τ : Fin n → Bool) :
    (sectorProj n σ * sectorState n τ).trace = if σ = τ then 1 else 0 := by
  unfold sectorState
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  by_cases h : σ = τ
  · subst h
    rw [if_pos rfl, sectorProjIdem, sectorProjTraceTwo]
    norm_num
  · rw [if_neg h, sectorProjOrthogonal n h, Matrix.trace_zero, mul_zero]

/-- **§3d:** Exact sector count `2^n = 2^{N-1}` for `N = n + 1` rebits. -/
theorem nRebitSectorCount (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- Projectors for the 4 consistent even-parity triples on 3 rebits (`s₁₃ = s₁₂ ^^ s₂₃`). -/
def threeRebitSectorProj (s12 s23 : Bool) :
    Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 + boolSign s12 • w12) * ((1 / 2 : ℝ) • (1 + boolSign s23 • w23))

/-- Trace-1 symmetric PSD state for each consistent even-parity 3-rebit triple. -/
def threeRebitSectorState (s12 s23 : Bool) :
    Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ :=
  (1 / 2 : ℝ) • threeRebitSectorProj s12 s23

private theorem threeRebitProjEqSectorProj (s12 s23 : Bool) :
    threeRebitSectorProj s12 s23 =
      sectorProj 2 ![s12, s12 ^^ s23] := by
  have hw23 : w23 = -(w12 * w13) := by
    have h := congrArg (· * w13) threeRebitChiralityProductNegOne
    dsimp only at h
    rw [Matrix.mul_assoc, w13Sq, Matrix.mul_one, neg_one_mul] at h
    have h2 := congrArg (w12 * ·) h
    dsimp only at h2
    rw [← Matrix.mul_assoc, w12Sq, Matrix.one_mul, Matrix.mul_neg] at h2
    exact h2
  have hProd : (boolSign s12 • w12) * (boolSign (s12 ^^ s23) • w13) =
      boolSign s23 • w23 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw23]
    cases s12 <;> cases s23 <;>
      ext u v <;> simp [boolSign]
  have h0 : (![s12, s12 ^^ s23] : Fin 2 → Bool) 0 = s12 := rfl
  have h1 : (![s12, s12 ^^ s23] : Fin 2 → Bool) 1 = (s12 ^^ s23) := rfl
  unfold threeRebitSectorProj sectorProj sectorProjUpTo
  unfold sectorProjUpTo sectorProjUpTo
  simp only [Matrix.mul_one]
  change (1 / 2 : ℝ) • (1 + boolSign s12 • w12) * ((1 / 2 : ℝ) • (1 + boolSign s23 • w23)) =
    pairProj 2 (s12 ^^ s23) 1 * pairProj 2 s12 0
  unfold pairProj
  change (1 / 2 : ℝ) • (1 + boolSign s12 • w12) * ((1 / 2 : ℝ) • (1 + boolSign s23 • w23)) =
    (1 / 2 : ℝ) • (1 + boolSign (s12 ^^ s23) • w13) * ((1 / 2 : ℝ) • (1 + boolSign s12 • w12))
  calc
    (1 / 2 : ℝ) • (1 + boolSign s12 • w12) * ((1 / 2 : ℝ) • (1 + boolSign s23 • w23))
        = (1 / 4 : ℝ) • (1 + boolSign s12 • w12 + boolSign s23 • w23 +
            (boolSign s12 • w12) * (boolSign s23 • w23)) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
                Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
              ext u v; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    _ = (1 / 4 : ℝ) • (1 + boolSign (s12 ^^ s23) • w13 + boolSign s12 • w12 +
            (boolSign (s12 ^^ s23) • w13) * (boolSign s12 • w12)) := by
              have h12_23 : (boolSign s12 • w12) * (boolSign s23 • w23) =
                  boolSign (s12 ^^ s23) • w13 := by
                have h := congrArg ((boolSign s12 • w12) * ·) hProd
                dsimp only at h
                rw [← Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
                  w12Sq, smul_smul, boolSignSq, one_smul, Matrix.one_mul] at h
                exact h.symm
              have h13_12 : (boolSign (s12 ^^ s23) • w13) * (boolSign s12 • w12) =
                  boolSign s23 • w23 := by
                rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← threeRebitPairComm.2.1,
                  mul_comm (boolSign (s12 ^^ s23)) (boolSign s12), ← smul_smul,
                  ← Matrix.mul_smul, ← Matrix.smul_mul]
                exact hProd
              rw [h12_23, h13_12]
              ext u v; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    _ = (1 / 2 : ℝ) • (1 + boolSign (s12 ^^ s23) • w13) *
          ((1 / 2 : ℝ) • (1 + boolSign s12 • w12)) := by
              conv_rhs =>
                rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
                  Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
              ext u v; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- **§2c (All 4 Consistent Even-Parity Triples Admit Valid Orthogonal Product-Blind States):**
for every triple `(s₁₂, s₂₃, s₁₃)` with `s₁₂ ^^ s₂₃ ^^ s₁₃ = false` (`(-1,-1,-1)`, `(-1,+1,+1)`,
`(+1,-1,+1)`, `(+1,+1,-1)`), `threeRebitSectorState s12 s23` is symmetric PSD of trace `1`,
satisfies all three eigen-sector equations, is mutually orthogonal to the other 3 sectors, and
is completely blind to every 3-fold product of real symmetric observables. -/
theorem threeRebitConsistentTriplesAdmitStates :
    (∀ s12 s23 s13 : Bool, (s12 ^^ s23 ^^ s13) = false →
      let ρ := threeRebitSectorState s12 s23
      RealIsPosSemidef ρ ∧
      ρ.trace = 1 ∧
      w12 * ρ = boolSign s12 • ρ ∧
      w23 * ρ = boolSign s23 • ρ ∧
      w13 * ρ = boolSign s13 • ρ ∧
      (∀ A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ, (∀ k, (A k)ᵀ = A k) →
        (rebitOp 3 A * ρ).trace = (rebitOp 3 A * threeRebitSectorState false false).trace)) ∧
    (∀ a1 a2 b1 b2 : Bool, (a1, a2) ≠ (b1, b2) →
      threeRebitSectorState a1 a2 * threeRebitSectorState b1 b2 = 0) := by
  have hEigenP (W : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ) (hSq : W * W = 1) (b : Bool) :
      W * ((1 / 2 : ℝ) • (1 + boolSign b • W)) =
        boolSign b • ((1 / 2 : ℝ) • (1 + boolSign b • W)) := by
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hSq, smul_smul]
    ext u v
    cases b <;> simp only [boolSign, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;> ring
  constructor
  · intro s12 s23 s13 hEven
    have hs13 : s13 = (s12 ^^ s23) := by cases s12 <;> cases s23 <;> cases s13 <;> simp_all
    subst hs13
    have hEq : threeRebitSectorState s12 s23 = sectorState 2 ![s12, s12 ^^ s23] := by
      simp [threeRebitSectorState, sectorState, threeRebitProjEqSectorProj]
    have hValid : RealIsPosSemidef (threeRebitSectorState s12 s23) ∧
        (threeRebitSectorState s12 s23).trace = 1 := by
      rw [hEq]; exact sectorStateValid 2 _
    have hE12 : w12 * threeRebitSectorState s12 s23 = boolSign s12 • threeRebitSectorState s12 s23 := by
      unfold threeRebitSectorState threeRebitSectorProj
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hEigenP w12 w12Sq s12, Matrix.smul_mul,
        smul_comm]
    have hE23 : w23 * threeRebitSectorState s12 s23 = boolSign s23 • threeRebitSectorState s12 s23 := by
      unfold threeRebitSectorState threeRebitSectorProj
      rw [Matrix.mul_smul, ← Matrix.mul_assoc,
        show w23 * ((1 / 2 : ℝ) • (1 + boolSign s12 • w12)) =
          ((1 / 2 : ℝ) • (1 + boolSign s12 • w12)) * w23 by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
              one_mul, mul_one, threeRebitPairComm.1],
        Matrix.mul_assoc, hEigenP w23 w23Sq s23, Matrix.mul_smul, smul_comm]
    have hE13 : w13 * threeRebitSectorState s12 s23 =
        boolSign (s12 ^^ s23) • threeRebitSectorState s12 s23 := by
      have h13_eq : w13 = -(w12 * w23) := by
        have h := congrArg (· * w13) threeRebitChiralityProductNegOne
        dsimp only at h
        rw [Matrix.mul_assoc, w13Sq, Matrix.mul_one, neg_one_mul] at h
        have h' := congrArg Neg.neg h
        rw [neg_neg] at h'
        exact h'.symm
      rw [h13_eq, Matrix.neg_mul, Matrix.mul_assoc, hE23, Matrix.mul_smul, hE12, smul_smul,
        ← neg_one_smul ℝ, smul_smul]
      congr 1
      cases s12 <;> cases s23 <;> norm_num [boolSign]
    have hBlind : ∀ A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ, (∀ k, (A k)ᵀ = A k) →
        (rebitOp 3 A * threeRebitSectorState s12 s23).trace =
          (rebitOp 3 A * threeRebitSectorState false false).trace := by
      intro A hSym
      rw [hEq, show threeRebitSectorState false false = sectorState 2 ![false, false] by
        simp [threeRebitSectorState, sectorState, threeRebitProjEqSectorProj]]
      exact nRebitSectorsProductBlind 2 A hSym _ _
    exact ⟨hValid.1, hValid.2, hE12, hE23, hE13, hBlind⟩
  · intro a1 a2 b1 b2 hNe
    have hNe' : (![a1, a1 ^^ a2] : Fin 2 → Bool) ≠ ![b1, b1 ^^ b2] := by
      intro hEq
      have h0 : a1 = b1 := congrFun hEq 0
      have h1 : (a1 ^^ a2) = (b1 ^^ b2) := congrFun hEq 1
      apply hNe
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all
    rw [show threeRebitSectorState a1 a2 = sectorState 2 ![a1, a1 ^^ a2] by
          simp [threeRebitSectorState, sectorState, threeRebitProjEqSectorProj],
        show threeRebitSectorState b1 b2 = sectorState 2 ![b1, b1 ^^ b2] by
          simp [threeRebitSectorState, sectorState, threeRebitProjEqSectorProj]]
    simp [sectorState, sectorProjOrthogonal 2 hNe']

/-- 3-cycle `GroupHolonomyNet boolXorGroup` associated with a 3-rebit sign triple
`(s₁₂, s₂₃, s₁₃)`. -/
def threeRebitHolonomyNet (s12 s23 s13 : Bool) :
    GroupHolonomyNet Bool TriClaim TriPatch where
  grp := Dao.Core.Structure.SymmetryComposition.boolXorGroup
  src
    | .p0 => .v0
    | .p1 => .v1
    | .p2 => .v2
  dst
    | .p0 => .v1
    | .p1 => .v2
    | .p2 => .v0
  trans
    | .p0 => s12
    | .p1 => s23
    | .p2 => s13

/-- **§2d:** Odd-parity 3-rebit chirality triples map directly to twisted 3-cycle holonomy
networks, refuting `GlobalGauge` via `SymmetryComposition.nontrivialGroupHolonomyRefutesGlobalGauge`;
moreover, the Möbius triple `(false, false, true)` (`(-1, -1, +1)`) matches
`HorizonAtlas.mobiusAtlas` verbatim on patch admissibility. -/
theorem threeRebitFrustrationInstantiatesHolonomy :
    (∀ s12 s23 s13 : Bool, (s12 ^^ s23 ^^ s13) = true →
      ¬ GlobalGauge (threeRebitHolonomyNet s12 s23 s13)) ∧
    (∀ k : TriPatch, ∀ s : TriClaim → Bool,
      (threeRebitHolonomyNet false false true).toHorizonAtlas.admissible k s ↔
        mobiusAtlas.admissible k s) := by
  constructor
  · intro s12 s23 s13 hOdd
    let net := threeRebitHolonomyNet s12 s23 s13
    let loop : NetWalk net TriClaim.v0 TriClaim.v0 :=
      .cons TriPatch.p0 rfl rfl
        (.cons TriPatch.p1 rfl rfl
          (.cons TriPatch.p2 rfl rfl (.nil TriClaim.v0)))
    have hHol : loop.holonomy = (s12 ^^ s23 ^^ s13) := by
      dsimp only [loop, net, NetWalk.holonomy, threeRebitHolonomyNet,
        Dao.Core.Structure.SymmetryComposition.boolXorGroup,
        Dao.Core.Structure.GroupFactorization.boolXorGroup, boolXor]
      cases s12 <;> cases s23 <;> cases s13 <;> rfl
    refine nontrivialGroupHolonomyRefutesGlobalGauge net loop ?_
    rw [hHol, hOdd]
    exact fun h => Bool.noConfusion h
  · intro k s
    cases k <;> cases h0 : s .v0 <;> cases h1 : s .v1 <;> cases h2 : s .v2 <;>
      simp [threeRebitHolonomyNet, GroupHolonomyNet.toHorizonAtlas, mobiusAtlas,
        mobiusAdmissible, Dao.Core.Structure.SymmetryComposition.boolXorGroup,
        Dao.Core.Structure.GroupFactorization.boolXorGroup,
        boolXor, h0, h1, h2]

/-! ## §4. Shared `i`, Shared-Rebit Ancilla, and Independent Sources -/

/-- **§4a (Shared Ancilla Simulation):** bipartite complex product observables and
product unitaries are reproduced identically in real matrix mechanics when both subsystems share
a single `Fin 2` ancilla via `realifyMat`. -/
theorem sharedAncillaReproducesBipartiteComplex
    (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : DensityState (m × n))
    (UA EA : Matrix m m ℂ) (UB EB : Matrix n n ℂ) :
    (realifyMat (EA ⊗ₖ EB) *
      (realifyMat (UA ⊗ₖ UB) * ((1 / 2 : ℝ) • realifyMat ρ.mat) *
        (realifyMat (UA ⊗ₖ UB))ᵀ)).trace =
      ((EA ⊗ₖ EB) * ((UA ⊗ₖ UB) * ρ.mat * (UA ⊗ₖ UB)ᴴ)).trace.re :=
  singleSystemRealReproducesComplex ρ (UA ⊗ₖ UB) (EA ⊗ₖ EB)

/-- **§4b (Shared Ancilla Couples Both Subsystems):** for `m = Fin 1, n = Fin 1`, applying `i` to
the first factor and applying `i` to the second factor produce the EXACT SAME operator
`realRotGen` on the single shared `Fin 2` ancilla (nontrivial, squaring to `-1`). -/
theorem sharedAncillaCouplesBothSubsystems :
    let opL := realifyMat ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ⊗ₖ
      (1 : Matrix (Fin 1) (Fin 1) ℂ))
    let opR := realifyMat ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ
      (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
    opL = opR ∧
    (∀ a b : Fin 2, opL (0, a) (0, b) = realRotGen a b) ∧
    opL * opL = -1 ∧
    opL ≠ 1 := by
  dsimp only
  have hEq :
      realifyMat ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ⊗ₖ
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      realifyMat ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ
        (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
    ext ⟨⟨i, j⟩, a⟩ ⟨⟨k, l⟩, b⟩
    fin_cases i; fin_cases j; fin_cases k; fin_cases l; fin_cases a <;> fin_cases b <;>
      simp [realifyMat]
  have hEntry : ∀ a b : Fin 2,
      realifyMat ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ⊗ₖ
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) ((0, 0), a) ((0, 0), b) = realRotGen a b := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [realifyMat, realRotGen]
  have hSq :
      realifyMat ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ⊗ₖ
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
      realifyMat ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ⊗ₖ
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) = -1 := by
    rw [← realifyMat_mul]
    ext ⟨⟨i, j⟩, a⟩ ⟨⟨k, l⟩, b⟩
    fin_cases i; fin_cases j; fin_cases k; fin_cases l; fin_cases a <;> fin_cases b <;>
      simp [realifyMat, Matrix.mul_apply, Fintype.sum_prod_type]
  have hNe :
      realifyMat ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ⊗ₖ
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h ((0, 0), 0)) ((0, 0), 0)
    simp [realifyMat] at h00
  exact ⟨hEq, hEntry, hSq, hNe⟩

/-- **§4c (Three facts side by side):**
1. Shared global `i`: `(i I) ⊗ₖ (i I) = -I`, so relative chirality is only a global sign.
   Complex local tomography is a separate theorem, `complexLocalTomographyHolds`.
2. Shared real `Fin 2` ancilla: `realifyMat` reproduces every bipartite complex
   product experiment exactly. For `1 × 1` matrices, `i` on the left and `i` on the right become the
   same real matrix.
3. Independent-source contrast: one complex network scores strictly higher than every
   finite-dimensional real network in the model with independent sources
   (`RenouNetwork.renouComplexStrictlyBeatsEveryRealNetwork`). -/
theorem sharedIAncillaAndSourceFacts :
    ((Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
      (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
      -(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∧
    (∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (ρ : DensityState (m × n))
      (UA EA : Matrix m m ℂ) (UB EB : Matrix n n ℂ),
      (realifyMat (EA ⊗ₖ EB) *
        (realifyMat (UA ⊗ₖ UB) * ((1 / 2 : ℝ) • realifyMat ρ.mat) *
          (realifyMat (UA ⊗ₖ UB))ᵀ)).trace =
        ((EA ⊗ₖ EB) * ((UA ⊗ₖ UB) * ρ.mat * (UA ⊗ₖ UB)ᴴ)).trace.re) ∧
    (realifyMat ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ⊗ₖ
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      realifyMat ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ
        (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)))) ∧
    (∀ (a u v c : Type) [Fintype a] [Fintype u] [Fintype v] [Fintype c]
      [DecidableEq a] [DecidableEq u] [DecidableEq v] [DecidableEq c]
      (m : RealNetworkModel a u v c),
      renouScore m < renouScore renouComplexWitness) :=
  ⟨complexSharedICollapsesRelativeChirality,
   sharedAncillaReproducesBipartiteComplex,
   sharedAncillaCouplesBothSubsystems.1,
   fun _ _ _ _ _ _ _ _ _ _ _ _ m => renouComplexStrictlyBeatsEveryRealNetwork m⟩

/-! ## §5. Proof-Term Specializations into `SymmetryComposition` -/

/-- `ℤ₂` acting on `M₂(ℝ)` by matrix transpose (`false ↦ id`, `true ↦ transpose`). -/
def rebitTransposeSys : CarrierGroupSys Bool (Matrix (Fin 2) (Fin 2) ℝ) where
  grp := Dao.Core.Structure.SymmetryComposition.boolXorGroup
  act
    | false, M => M
    | true, M => Mᵀ
  actOne _ := rfl
  actMul g h M := by
    cases g <;> cases h <;>
      simp [Dao.Core.Structure.SymmetryComposition.boolXorGroup,
        Dao.Core.Structure.GroupFactorization.boolXorGroup, boolXor,
        Matrix.transpose_transpose]

/-- Symmetric-part local observation `M ↦ (1/2) • (M + Mᵀ)`, invariant under transpose. -/
def rebitTransposeObs (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

theorem rebitTransposeLocalObsInv : LocalObsInv rebitTransposeSys rebitTransposeObs := by
  intro g M
  cases g
  · rfl
  · simp [rebitTransposeSys, rebitTransposeObs, Matrix.transpose_transpose, add_comm]

/-- **§5a (Transpose on One Side Is Hidden From Symmetric Parts):** transposing the first member of
`(realRotGen, realRotGen)` leaves both symmetric parts unchanged, but changes the state built from
the pair from `realBlindStatePlus` to `realBlindStateMinus`. So no test on the two symmetric parts
decides whether the trace against `realSigmaYTensorSigmaY` is `1`. The equal readings come from
`SymmetryComposition.pairLocalBlindToRelativeSymmetry`; this is one use of that theorem. -/
theorem oneSidedTransposeHiddenFromSymmetricParts :
    let pairPlus : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
      (realRotGen, realRotGen)
    let pairMinus : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
      (rebitTransposeSys.act true realRotGen, rebitTransposeSys.act false realRotGen)
    let toState := fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ =>
      (1 / 4 : ℝ) • (1 + p.1 ⊗ₖ p.2)
    LocalObsInv rebitTransposeSys rebitTransposeObs ∧
    toState pairPlus = realBlindStatePlus ∧
    toState pairMinus = realBlindStateMinus ∧
    (rebitTransposeObs pairPlus.1, rebitTransposeObs pairPlus.2) =
      (rebitTransposeObs pairMinus.1, rebitTransposeObs pairMinus.2) ∧
    (∀ Cert : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ → Prop,
      ¬ ((∀ p, (realSigmaYTensorSigmaY * toState p).trace = 1 →
            Cert (rebitTransposeObs p.1, rebitTransposeObs p.2)) ∧
         (∀ p, Cert (rebitTransposeObs p.1, rebitTransposeObs p.2) →
            (realSigmaYTensorSigmaY * toState p).trace = 1))) := by
  dsimp only
  have hPlus : (1 / 4 : ℝ) • (1 + realRotGen ⊗ₖ realRotGen) = realBlindStatePlus := rfl
  have hMinus : (1 / 4 : ℝ) • (1 + (rebitTransposeSys.act true realRotGen) ⊗ₖ
      (rebitTransposeSys.act false realRotGen)) = realBlindStateMinus := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [rebitTransposeSys, realRotGen_skew, realBlindStateMinus, realSigmaYTensorSigmaY,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply,
      Matrix.neg_apply, smul_eq_mul]
    ring
  have hSepP : (realSigmaYTensorSigmaY * ((1 / 4 : ℝ) • (1 + realRotGen ⊗ₖ realRotGen))).trace = 1 :=
    realBlindStatesGlobalSeparation.1
  have hSepM : (realSigmaYTensorSigmaY * ((1 / 4 : ℝ) • (1 +
      (rebitTransposeSys.act true realRotGen) ⊗ₖ
      (rebitTransposeSys.act false realRotGen)))).trace = -1 := by
    rw [hMinus]; exact realBlindStatesGlobalSeparation.2
  have hMother := pairLocalBlindToRelativeSymmetry rebitTransposeSys rebitTransposeObs
    rebitTransposeLocalObsInv (false, false) (true, false) (realRotGen, realRotGen)
  have hMother' :
      (rebitTransposeObs realRotGen, rebitTransposeObs realRotGen) =
      (rebitTransposeObs (rebitTransposeSys.act true realRotGen),
        rebitTransposeObs (rebitTransposeSys.act false realRotGen)) := by
    simpa [pairObs, pairAct, rebitTransposeSys] using hMother
  refine ⟨rebitTransposeLocalObsInv, hPlus, hMinus, hMother', ?_⟩
  intro Cert ⟨hComp, hSound⟩
  have hRefute := pairAgreeRefutesClosedCert rebitTransposeSys rebitTransposeObs
    rebitTransposeLocalObsInv (false, false) (true, false) (realRotGen, realRotGen)
    (fun p => (realSigmaYTensorSigmaY * ((1 / 4 : ℝ) • (1 + p.1 ⊗ₖ p.2))).trace = 1)
    (by simpa [pairAct, rebitTransposeSys] using hSepP)
    (by
      change (realSigmaYTensorSigmaY * ((1 / 4 : ℝ) • (1 +
        (rebitTransposeSys.act true realRotGen) ⊗ₖ
        (rebitTransposeSys.act false realRotGen)))).trace ≠ 1
      rw [hSepM]; norm_num)
    (fun p => Cert (rebitTransposeObs p.1, rebitTransposeObs p.2))
    (fun _ hx _ hEq => by
      change Cert (pairObs rebitTransposeObs _) at hx ⊢
      rwa [← hEq])
  exact hRefute.2.2 ⟨fun p hp => hComp p hp, fun p hp => hSound p hp⟩

/-- `ℤ₂` acting on `Bool` by `boolXor`. -/
def boolFlipSys : CarrierGroupSys Bool Bool := boolSys

/-- `ℤ₂` acting on `FinDist Bool` by pushing forward along `boolXor`. -/
def finDistFlipSys : CarrierGroupSys Bool (FinDist Bool) where
  grp := Dao.Core.Structure.SymmetryComposition.boolXorGroup
  act g d := pushMap (boolXor g) d
  actOne d := by
    apply FinDist.ext
    intro b
    cases b <;> simp [pushMap, Dao.Core.Structure.SymmetryComposition.boolXorGroup,
      Dao.Core.Structure.GroupFactorization.boolXorGroup, boolXor]
  actMul g h d := by
    apply FinDist.ext
    intro b
    cases g <;> cases h <;> cases b <;>
      simp [pushMap, Dao.Core.Structure.SymmetryComposition.boolXorGroup,
        Dao.Core.Structure.GroupFactorization.boolXorGroup, boolXor]

/-- Constant-`1/2` `ℤ₂`-symmetrized readout on `Bool` (since `d.w b + d.w (!b) = 1` by `d.sumEqOne`). -/
def symmetrizedBoolDist (d : FinDist Bool) (b : Bool) : ℝ :=
  (d.w b + d.w (!b)) / 2

theorem finDistFlipLocalObsInv : LocalObsInv finDistFlipSys symmetrizedBoolDist := by
  intro g d
  funext b
  cases g <;> cases b <;>
    simp [finDistFlipSys, symmetrizedBoolDist, pushMap, boolXor] <;> ring

/-- **§5b (Flip facts for `ContactEcho`):** Relates `ContactEcho.first true` and `first false`
via the asynchronous `ℤ₂` flip `(true, false)` on `(diracDist false, bath)`, shows `bath` is a
`finDistFlipSys` fixed point, and re-exports `accounting` (marginals only), `recovered`, `erased`,
and `echoSplit`. **Vacuity caveat:** `symmetrizedBoolDist d b = (d.w b + d.w (!b)) / 2 = 1 / 2`
identically (by `d.sumEqOne`), so the `LocalObsInv` and final `pairLocalBlindToRelativeSymmetry`
equality conjuncts hold vacuously for a constant readout rather than from `ContactEcho.report`. -/
theorem contactEchoFlipFacts :
    LocalObsInv finDistFlipSys symmetrizedBoolDist ∧
    (∀ g : Bool, finDistFlipSys.act g bath = bath) ∧
    (prodDist (diracDist true) bath =
      prodDist (finDistFlipSys.act true (diracDist false)) (finDistFlipSys.act false bath)) ∧
    (first true = pushMap (fun p => (boolFlipSys.act true p.1, boolFlipSys.act false p.2))
      (first false)) ∧
    (margFst (first true) = bath ∧ margSnd (first true) = bath ∧
      margFst (first false) = bath ∧ margSnd (first false) = bath) ∧
    (∀ s : Bool, second (first s) = diracDist s) ∧
    (∀ s : Bool, second (replaceBath (first s)) = bath) ∧
    Dao.Core.Kernel.Observation.FiberSplit report (fun s => plusProbability s = 1) ∧
    (symmetrizedBoolDist (finDistFlipSys.act true (diracDist false)),
      symmetrizedBoolDist (finDistFlipSys.act false bath)) =
    (symmetrizedBoolDist (finDistFlipSys.act false (diracDist false)),
      symmetrizedBoolDist (finDistFlipSys.act false bath)) := by
  have hBathFix : ∀ g : Bool, finDistFlipSys.act g bath = bath := by
    intro g
    apply FinDist.ext
    intro b
    cases g <;> cases b <;> simp [finDistFlipSys, bath, uniformDist, pushMap, boolXor]
  have hFlipDirac : finDistFlipSys.act true (diracDist false) = diracDist true := by
    apply FinDist.ext
    intro b
    cases b <;> simp [finDistFlipSys, diracDist, pushMap, boolXor]
  have hInitFlip :
      prodDist (diracDist true) bath =
        prodDist (finDistFlipSys.act true (diracDist false)) (finDistFlipSys.act false bath) := by
    rw [hFlipDirac, hBathFix false]
  have hFirstFlip :
      first true =
        pushMap (fun p => (boolFlipSys.act true p.1, boolFlipSys.act false p.2)) (first false) := by
    apply FinDist.ext
    intro ⟨x, e⟩
    cases x <;> cases e <;>
      simp [first, boolFlipSys, boolSys, boolXor, pushMap,
        Dao.Analysis.Dynamics.EntropyBalance.controlledFlip, prodDist, diracDist,
        bath, uniformDist, Fintype.sum_prod_type]
  have hMother := pairLocalBlindToRelativeSymmetry finDistFlipSys symmetrizedBoolDist
    finDistFlipLocalObsInv (true, false) (false, false) (diracDist false, bath)
  have hAccT := accounting true
  have hAccF := accounting false
  exact ⟨finDistFlipLocalObsInv, hBathFix, hInitFlip, hFirstFlip,
    ⟨hAccT.1, hAccT.2.1, hAccF.1, hAccF.2.1⟩,
    recovered, erased, echoSplit, hMother⟩

end

end Dao.Analysis.Quantum.MultiBodyChirality
