import QuantumOperatorLayer
import OperationalSpace.Models.QuantumL3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pusey-Barrett-Rudolph (PBR) Theorem & Ontic Independence (`QuantumOnticFoundations.PBRTheorem`)

Formalizes the Pusey-Barrett-Rudolph (2012) ontic-state exclusion theorem across three pillars:

1. **Concrete 2-Copy PBR Theorem (`|0⟩`, `|+⟩`):**
   - `pbrTwoCopyBasisKet`, `pbr_two_copy_basis_orthonormal`, `pbrTwoCopyProj`,
     `pbr_two_copy_proj_complete`, and `pbr_two_copy_antidistinguishable`.
   - General preparation-independent discrete/atomic `OnticProductModel` (`Λ → ℝ` summed via
     `HasSum`, so each preparation has at most countable support) over arbitrary carriers `Λ`
     (`OnticOverlapWitness` and finite `Fintype Λ` minimum-sum overlap), with
     `pbr_two_copy_no_epistemic_overlap`.
2. **Full General Arbitrary-Angle `n`-Copy PBR Theorem (`t ∈ (0, 1]`):**
   - Here `t` is the canonical pure-state amplitude ratio `|ψ_b(t)⟩ = (|0⟩ + (-1)^b t |1⟩)/√(1+t²)`
     with overlap `(1 - t²) / (1 + t²)` (`t = 1` gives the orthogonal pair).
   - `pbr_exists_n_and_phase`: existence of `n ≥ 1` and `β ∈ [0, π]` with
     `‖(1 + t * exp (β * I)) ^ n - 1‖ = 1` via Intermediate Value Theorem.
   - `hadamardN`, `hadamardN_isUnitary`, `diagPhase`, `pbrGeneralUnitary`,
     `pbrGeneralUnitary_isUnitary`, `pbr_general_angle_antidistinguishable`, and
     `pbr_general_angle_no_epistemic_overlap`.
3. **Sharp Boundary Wall & Non-Vacuity (`single_copy_epistemic_overlap_possible`,
   `deterministicOnticPBRModel_reproducesBorn`):**
   - Explicit `Fin 3` single-copy (`n = 1`) psi-epistemic model reproducing Pauli-`Z` and
     Pauli-`X` Born probabilities on `|0⟩` and `|+⟩` with overlap `1 / 2 > 0` (showing single-copy
     `Z`/`X` statistics do not exclude epistemic overlap without multi-copy antidistinguishability;
     the `n = 1` model satisfies product weights automatically and does not test non-factorization).
   - Explicit deterministic two-state psi-ontic model `deterministicOnticPBRModel` reproducing
     general `n`-copy Born probabilities, proving non-vacuity of `ReproducesBorn`.
-/

namespace QuantumOnticFoundations

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer

/-! ## Section 1: Product Kets, Orthonormal Projectors, and Ontic Product Models -/

/-- Tensor product ket `(u ⊗ v)(a, b) = u a * v b` on `m × n`. -/
def ketProd {m n : Type*} (u : m → ℂ) (v : n → ℂ) : m × n → ℂ :=
  fun p => u p.1 * v p.2

/-- Product of two normalized kets is normalized. -/
theorem ketProd_norm {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℂ) (v : n → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    star (ketProd u v) ⬝ᵥ ketProd u v = 1 := by
  simp only [dotProduct, Pi.star_apply, ketProd, Fintype.sum_prod_type]
  calc
    ∑ a : m, ∑ b : n, star (u a * v b) * (u a * v b)
        = ∑ a : m, ∑ b : n, (star (u a) * u a) * (star (v b) * v b) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [star_mul]
      ring
    _ = (∑ a : m, star (u a) * u a) * (∑ b : n, star (v b) * v b) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = 1 := by
      have hu' : ∑ a : m, star (u a) * u a = 1 := hu
      have hv' : ∑ b : n, star (v b) * v b = 1 := hv
      rw [hu', hv', mul_one]

/-- The pure density matrix of `ketProd u v` equals the Kronecker product of the factor density matrices. -/
theorem densityPure_ketProd_eq_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (u : m → ℂ) (v : n → ℂ)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    (DensityState.pure (ketProd u v) (ketProd_norm u v hu hv)).mat =
      (DensityState.pure u hu).mat ⊗ₖ (DensityState.pure v hv).mat := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [DensityState.pure, Matrix.vecMulVec_apply, Pi.star_apply, ketProd,
    Matrix.kronecker_apply, star_mul]
  ring

/-- Trace of a rank-1 projector `|ξ⟩⟨ξ|` against a pure density state `|ψ⟩⟨ψ|`. -/
theorem pureProj_mul_pureState_trace {n : Type*} [Fintype n] [DecidableEq n]
    (ξ ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (Matrix.vecMulVec ξ (star ξ) * (DensityState.pure ψ hψ).mat).trace =
      (star ψ ⬝ᵥ ξ) * (star ξ ⬝ᵥ ψ) := by
  rw [DensityState.pure_mul_trace]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply]
  calc
    ∑ i : n, star (ψ i) * ∑ j : n, ξ i * star (ξ j) * ψ j
        = ∑ i : n, (star (ψ i) * ξ i) * ∑ j : n, star (ξ j) * ψ j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i : n, star (ψ i) * ξ i) * (∑ j : n, star (ξ j) * ψ j) := by
      rw [← Finset.sum_mul]

/-- Orthogonality `⟨ξ | ψ⟩ = 0` implies zero Born probability `(Tr(|ξ⟩⟨ξ| |ψ⟩⟨ψ|)).re = 0`. -/
theorem pureProj_mul_pureState_trace_re_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (ξ ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (horth : star ξ ⬝ᵥ ψ = 0) :
    (Matrix.vecMulVec ξ (star ξ) * (DensityState.pure ψ hψ).mat).trace.re = 0 := by
  rw [pureProj_mul_pureState_trace, horth, mul_zero, Complex.zero_re]

/-- Any orthonormal basis indexed by `κ ≃ n` yields a complete orthogonal projection family. -/
theorem isOrthoProjFamily_of_orthonormal_equiv {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ n) (v : κ → (n → ℂ))
    (hv : ∀ j k : κ, star (v j) ⬝ᵥ v k = if j = k then 1 else 0) :
    IsOrthoProjFamily (fun k => Matrix.vecMulVec (v k) (star (v k))) := by
  refine ⟨fun k => ⟨?_, ?_⟩, ?_, fun j k hjk => ?_⟩
  · ext i i'
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      ∑ l : n, v k i * star (v k l) * (v k l * star (v k i'))
          = v k i * (∑ l : n, star (v k l) * v k l) * star (v k i') := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      _ = v k i * 1 * star (v k i') := by
        have hk : ∑ l : n, star (v k l) * v k l = 1 := by simpa [dotProduct] using hv k k
        rw [hk]
      _ = v k i * star (v k i') := by ring
  · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_vecMulVec, star_star]
  · let U : Matrix n n ℂ := Matrix.of fun i j => v (e.symm j) i
    have hLeft : Uᴴ * U = 1 := by
      ext j k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        U]
      have hjk : star (v (e.symm j)) ⬝ᵥ v (e.symm k) = if e.symm j = e.symm k then 1 else 0 :=
        hv (e.symm j) (e.symm k)
      simpa [dotProduct, e.symm.apply_eq_iff_eq] using hjk
    have hRight : U * Uᴴ = 1 := mul_eq_one_comm.mp hLeft
    ext i i'
    have hEntry := congrArg (fun M : Matrix n n ℂ => M i i') hRight
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      U] at hEntry
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [← Equiv.sum_comp e.symm (fun a => v a i * star (v a i'))]
    exact hEntry
  · ext i i'
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    calc
      ∑ l : n, v j i * star (v j l) * (v k l * star (v k i'))
          = v j i * (∑ l : n, star (v j l) * v k l) * star (v k i') := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      _ = v j i * 0 * star (v k i') := by
        have h0 : ∑ l : n, star (v j l) * v k l = 0 := by simpa [dotProduct, hjk] using hv j k
        rw [h0]
      _ = 0 := by ring

set_option genSizeOfSpec false in
/-- Preparation-independent `n`-copy ontological model over an arbitrary ontic space `Λ`. -/
structure OnticProductModel (Λ : Type*) (n : ℕ) (κ : Type*) [Fintype κ] where
  μ : Fin 2 → Λ → ℝ
  μ_nonneg : ∀ b l, 0 ≤ μ b l
  μ_sum_one : ∀ b, HasSum (μ b) 1
  resp : κ → (Fin n → Λ) → ℝ
  resp_nonneg : ∀ k ls, 0 ≤ resp k ls
  resp_sum_one : ∀ ls, ∑ k : κ, resp k ls = 1

/-- Independent product preparation weight `∏ i, μ (x i) (ls i)`. -/
def OnticProductModel.prodWeight {Λ : Type*} {n : ℕ} {κ : Type*} [Fintype κ]
    (M : OnticProductModel Λ n κ) (x : Fin n → Fin 2) (ls : Fin n → Λ) : ℝ :=
  ∏ i : Fin n, M.μ (x i) (ls i)

/-- Every product preparation weight is nonnegative. -/
theorem OnticProductModel.prodWeight_nonneg {Λ : Type*} {n : ℕ} {κ : Type*} [Fintype κ]
    (M : OnticProductModel Λ n κ) (x : Fin n → Fin 2) (ls : Fin n → Λ) :
    0 ≤ M.prodWeight x ls :=
  Finset.prod_nonneg fun i _ => M.μ_nonneg (x i) (ls i)

/-- Reproducing a target table of Born probabilities via product preparation weights. -/
def OnticProductModel.ReproducesBorn {Λ : Type*} {n : ℕ} {κ : Type*} [Fintype κ]
    (M : OnticProductModel Λ n κ) (bornProb : κ → (Fin n → Fin 2) → ℝ) : Prop :=
  ∀ (k : κ) (x : Fin n → Fin 2),
    HasSum (fun ls : Fin n → Λ => M.prodWeight x ls * M.resp k ls) (bornProb k x)

/-- On finite ontic spaces `[Fintype Λ]`, finite sum reproduction implies `ReproducesBorn`. -/
theorem OnticProductModel.reproduces_of_fintype {Λ : Type*} [Fintype Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : OnticProductModel Λ n κ) (bornProb : κ → (Fin n → Fin 2) → ℝ)
    (hsum : ∀ (k : κ) (x : Fin n → Fin 2),
      ∑ ls : Fin n → Λ, M.prodWeight x ls * M.resp k ls = bornProb k x) :
    M.ReproducesBorn bornProb := by
  intro k x
  rw [← hsum k x]
  exact hasSum_fintype _

/-- Epistemic overlap witness: a single ontic state `l : Λ` accessible under both preparations. -/
def OnticOverlapWitness {Λ : Type*} {n : ℕ} {κ : Type*} [Fintype κ]
    (M : OnticProductModel Λ n κ) : Prop :=
  ∃ l : Λ, 0 < M.μ 0 l ∧ 0 < M.μ 1 l

/-- On finite ontic spaces, positive classical overlap `∑ l, min (μ 0 l) (μ 1 l) > 0` yields an
`OnticOverlapWitness`. -/
theorem onticOverlapWitness_of_fintype_min_sum {Λ : Type*} [Fintype Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : OnticProductModel Λ n κ)
    (hsum : 0 < ∑ l : Λ, min (M.μ 0 l) (M.μ 1 l)) :
    OnticOverlapWitness M := by
  by_contra hnone
  have hle : ∀ l ∈ (Finset.univ : Finset Λ), min (M.μ 0 l) (M.μ 1 l) ≤ 0 := by
    intro l _
    by_cases h0 : 0 < M.μ 0 l
    · have h1 : ¬ 0 < M.μ 1 l := fun h1 => hnone ⟨l, h0, h1⟩
      exact le_trans (min_le_right _ _) (not_lt.mp h1)
    · exact le_trans (min_le_left _ _) (not_lt.mp h0)
  have hnonpos : ∑ l : Λ, min (M.μ 0 l) (M.μ 1 l) ≤ 0 := Finset.sum_nonpos hle
  exact not_lt_of_ge hnonpos hsum

/-- Core PBR exclusion theorem: if every measurement outcome `k : κ` has a product preparation `x`
with zero probability (`bornProb k x = 0`), then no `OnticProductModel` reproducing `bornProb` can
possess an epistemic overlap witness. -/
theorem no_epistemic_overlap_of_antidistinguishable {Λ : Type*} {n : ℕ} {κ : Type*} [Fintype κ]
    (M : OnticProductModel Λ n κ) (bornProb : κ → (Fin n → Fin 2) → ℝ)
    (hrep : M.ReproducesBorn bornProb)
    (hanti : ∀ k : κ, ∃ x : Fin n → Fin 2, bornProb k x = 0) :
    ¬ OnticOverlapWitness M := by
  rintro ⟨l₀, hl₀0, hl₀1⟩
  let ls₀ : Fin n → Λ := fun _ => l₀
  have hresp_zero : ∀ k : κ, M.resp k ls₀ = 0 := by
    intro k
    obtain ⟨x, hx⟩ := hanti k
    have hs := hrep k x
    rw [hx] at hs
    have hnonneg : ∀ ls : Fin n → Λ, 0 ≤ M.prodWeight x ls * M.resp k ls :=
      fun ls => mul_nonneg (M.prodWeight_nonneg x ls) (M.resp_nonneg k ls)
    have hle : M.prodWeight x ls₀ * M.resp k ls₀ ≤ 0 := by
      calc
        M.prodWeight x ls₀ * M.resp k ls₀
            ≤ ∑' ls : Fin n → Λ, M.prodWeight x ls * M.resp k ls :=
          hs.summable.le_tsum ls₀ (fun ls _ => hnonneg ls)
        _ = 0 := hs.tsum_eq
    have hprod_zero : M.prodWeight x ls₀ * M.resp k ls₀ = 0 :=
      le_antisymm hle (hnonneg ls₀)
    have hweight_pos : 0 < M.prodWeight x ls₀ := by
      refine Finset.prod_pos fun i _ => ?_
      obtain ⟨a, ha⟩ : ∃ a : Fin 2, x i = a := ⟨x i, rfl⟩
      rw [ha]
      fin_cases a
      · exact hl₀0
      · exact hl₀1
    exact (mul_eq_zero.mp hprod_zero).resolve_left (ne_of_gt hweight_pos)
  have hsum_zero : ∑ k : κ, M.resp k ls₀ = 0 :=
    Finset.sum_eq_zero fun k _ => hresp_zero k
  have hsum_one : ∑ k : κ, M.resp k ls₀ = 1 := M.resp_sum_one ls₀
  linarith

/-! ## Section 2: Concrete 2-Copy PBR Theorem (`|0⟩`, `|+⟩`) -/

/-- The four entangled 2-qubit PBR basis kets:
- `|\xi_0⟩ = (|01⟩ + |10⟩) / √2`
- `|\xi_1⟩ = (|0-⟩ + |1+⟩) / √2`
- `|\xi_2⟩ = (|+1⟩ + |-0⟩) / √2`
- `|\xi_3⟩ = (|+-⟩ + |-+⟩) / √2` -/
noncomputable def pbrTwoCopyBasisKet (k : Fin 4) : Fin 2 × Fin 2 → ℂ :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  match k with
  | 0 => s • (ketProd ket0 ket1 + ketProd ket1 ket0)
  | 1 => s • (ketProd ket0 minusVec + ketProd ket1 plusVec)
  | 2 => s • (ketProd plusVec ket1 + ketProd minusVec ket0)
  | 3 => s • (ketProd plusVec minusVec + ketProd minusVec plusVec)

/-- Explicit coordinate characterization of `pbrTwoCopyBasisKet` on `Fin 2 × Fin 2`. -/
theorem pbrTwoCopyBasisKet_eval (k : Fin 4) (a b : Fin 2) :
    let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
    let h : ℂ := (1 / 2 : ℂ)
    pbrTwoCopyBasisKet k (a, b) =
      match k with
      | 0 => if a ≠ b then s else 0
      | 1 => match a, b with | 0, 0 => h | 0, 1 => -h | 1, 0 => h | 1, 1 => h
      | 2 => match a, b with | 0, 0 => h | 0, 1 => h | 1, 0 => -h | 1, 1 => h
      | 3 => match a, b with | 0, 0 => s | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -s := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [pbrTwoCopyBasisKet, ketProd, ket0, ket1, plusVec, minusVec, hsq]
  all_goals first | (norm_num; done) | ring

/-- Orthonormality of the four 2-copy PBR basis kets. -/
theorem pbr_two_copy_basis_orthonormal :
    ∀ i j : Fin 4, star (pbrTwoCopyBasisKet i) ⬝ᵥ pbrTwoCopyBasisKet j = if i = j then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  intro i j
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    pbrTwoCopyBasisKet_eval]
  fin_cases i <;> fin_cases j <;>
    simp [hconj] <;>
    (try norm_num) <;>
    (try (ring_nf; rw [show ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 by rw [sq]; exact hsq]; norm_num))

/-- The four rank-1 orthogonal projectors for the 2-copy PBR measurement. -/
noncomputable def pbrTwoCopyProj (k : Fin 4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec (pbrTwoCopyBasisKet k) (star (pbrTwoCopyBasisKet k))

/-- Bijection between `Fin 4` and `Fin 2 × Fin 2`. -/
def fin4EquivFin2Prod : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun k := match k with | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  invFun p := match p with | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 3
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- Completeness and mutual orthogonality of the 2-copy PBR projection family. -/
theorem pbr_two_copy_proj_complete : QuantumOperatorLayer.IsOrthoProjFamily pbrTwoCopyProj :=
  isOrthoProjFamily_of_orthonormal_equiv fin4EquivFin2Prod pbrTwoCopyBasisKet
    pbr_two_copy_basis_orthonormal

/-- Single-qubit kets for the 2-copy PBR protocol: `0 ↦ |0⟩`, `1 ↦ |+⟩`. -/
noncomputable def pbrTwoCopyInputKet (b : Fin 2) : Fin 2 → ℂ :=
  if b = 0 then ket0 else plusVec

/-- Single-qubit density states for the 2-copy PBR protocol: `0 ↦ |0⟩⟨0|`, `1 ↦ |+⟩⟨+|`. -/
noncomputable def pbrTwoCopyInputState (b : Fin 2) : DensityState (Fin 2) :=
  if b = 0 then ket0State else plusState

/-- Normalization of `pbrTwoCopyInputKet`. -/
theorem pbrTwoCopyInputKet_norm (b : Fin 2) :
    star (pbrTwoCopyInputKet b) ⬝ᵥ pbrTwoCopyInputKet b = 1 := by
  fin_cases b
  · exact ket0_norm
  · exact plusVec_norm

/-- Density matrix of `pbrTwoCopyInputKet b` matches `pbrTwoCopyInputState b`. -/
theorem pbrTwoCopyInputState_mat_eq (b : Fin 2) :
    (pbrTwoCopyInputState b).mat = (DensityState.pure (pbrTwoCopyInputKet b) (pbrTwoCopyInputKet_norm b)).mat := by
  fin_cases b
  · simp [pbrTwoCopyInputState, pbrTwoCopyInputKet, ket0State, DensityState.pure]
  · simp [pbrTwoCopyInputState, pbrTwoCopyInputKet, plusState, DensityState.pure]

/-- Indexing the four product inputs `(0,0), (0,1), (1,0), (1,1)` by `Fin 4`. -/
def pbrTwoCopyIndex (k : Fin 4) : Fin 2 → Fin 2 :=
  fun i => if i = 0 then (fin4EquivFin2Prod k).1 else (fin4EquivFin2Prod k).2

/-- Concrete 2-copy antidistinguishability: each `|\xi_k⟩` is orthogonal to the `k`-th product
state in `{|00⟩, |0+⟩, |+0⟩, |++⟩}`, and gives zero Born probability. -/
theorem pbr_two_copy_antidistinguishable (k : Fin 4) :
    let x := pbrTwoCopyIndex k
    star (pbrTwoCopyBasisKet k) ⬝ᵥ
        ketProd (pbrTwoCopyInputKet (x 0)) (pbrTwoCopyInputKet (x 1)) = 0 ∧
      (pbrTwoCopyProj k *
        ((pbrTwoCopyInputState (x 0)).mat ⊗ₖ (pbrTwoCopyInputState (x 1)).mat)).trace.re = 0 := by
  intro x
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by rw [sq]; exact hsq
  have hsq3 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [pow_succ, hsq2]
  have horth :
      star (pbrTwoCopyBasisKet k) ⬝ᵥ
        ketProd (pbrTwoCopyInputKet (x 0)) (pbrTwoCopyInputKet (x 1)) = 0 := by
    dsimp [x, pbrTwoCopyIndex, fin4EquivFin2Prod]
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      pbrTwoCopyBasisKet_eval, ketProd, pbrTwoCopyInputKet]
    fin_cases k <;> simp [ket0, plusVec, hconj]
  refine ⟨horth, ?_⟩
  rw [pbrTwoCopyInputState_mat_eq (x 0), pbrTwoCopyInputState_mat_eq (x 1),
    ← densityPure_ketProd_eq_kronecker]
  exact pureProj_mul_pureState_trace_re_eq_zero _ _ _ horth

/-- Concrete 2-copy PBR theorem: no preparation-independent ontological model over any ontic
space `Λ` reproducing the Born probabilities of `pbrTwoCopyProj` on `{|00⟩, |0+⟩, |+0⟩, |++⟩}`
can assign an epistemic overlap witness to `|0⟩` and `|+⟩`. -/
theorem pbr_two_copy_no_epistemic_overlap {Λ : Type*} (M : OnticProductModel Λ 2 (Fin 4))
    (hrep : M.ReproducesBorn (fun k x =>
      (pbrTwoCopyProj k * ((pbrTwoCopyInputState (x 0)).mat ⊗ₖ (pbrTwoCopyInputState (x 1)).mat)).trace.re)) :
    ¬ OnticOverlapWitness M :=
  no_epistemic_overlap_of_antidistinguishable M _ hrep fun k =>
    ⟨pbrTwoCopyIndex k, (pbr_two_copy_antidistinguishable k).2⟩

/-- Finite-`Λ` corollary of `pbr_two_copy_no_epistemic_overlap` using the classical overlap sum
`∑ l, min (μ 0 l) (μ 1 l)`. -/
theorem pbr_two_copy_no_epistemic_overlap_fintype {Λ : Type*} [Fintype Λ]
    (M : OnticProductModel Λ 2 (Fin 4))
    (hsum : ∀ (k : Fin 4) (x : Fin 2 → Fin 2),
      ∑ ls : Fin 2 → Λ, M.prodWeight x ls * M.resp k ls =
        (pbrTwoCopyProj k * ((pbrTwoCopyInputState (x 0)).mat ⊗ₖ (pbrTwoCopyInputState (x 1)).mat)).trace.re) :
    ¬ (0 < ∑ l : Λ, min (M.μ 0 l) (M.μ 1 l)) :=
  fun hpos =>
    pbr_two_copy_no_epistemic_overlap M (M.reproduces_of_fintype _ hsum)
      (onticOverlapWitness_of_fintype_min_sum M hpos)

/-! ## Section 3: General Arbitrary-Angle `n`-Copy PBR Theorem (`t ∈ (0, 1]`) -/

/-- Bernoulli lower bound `1 + n * t ≤ (1 + t) ^ n` for `0 ≤ t`. -/
theorem one_add_mul_le_pow_nonneg (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    1 + (n : ℝ) * t ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1t : 0 ≤ 1 + t := by linarith
    have hk : 0 ≤ (k : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)
    calc
      1 + ((k + 1 : ℕ) : ℝ) * t = 1 + (k : ℝ) * t + t := by push_cast; ring
      _ ≤ (1 + (k : ℝ) * t) * (1 + t) := by
        nlinarith [hk]
      _ ≤ (1 + t) ^ k * (1 + t) := mul_le_mul_of_nonneg_right ih h1t
      _ = (1 + t) ^ (k + 1) := by ring

/-- Key phase-matching theorem for arbitrary inner product `(1 - t²) / (1 + t²)`:
for every `t ∈ (0, 1]`, there exist `n ≥ 1` and `β ∈ [0, π]` such that
`‖(1 + t * exp (β * I)) ^ n - 1‖ = 1`. -/
theorem pbr_exists_n_and_phase (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ (n : ℕ) (β : ℝ), 0 < n ∧ 0 ≤ β ∧ β ≤ Real.pi ∧
      ‖(1 + (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) ^ n - 1‖ = 1 := by
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (1 / t)
  have hnt : 1 < (n : ℝ) * t := by
    have h := mul_lt_mul_of_pos_right hn_gt ht0
    rwa [one_div_mul_cancel (ne_of_gt ht0)] at h
  have hn_pos : 0 < n := by
    by_contra h0
    have hzero : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero] at hnt
    norm_num at hnt
  have hpow_ge : 2 ≤ (1 + t) ^ n := by
    have hbern := one_add_mul_le_pow_nonneg t (le_of_lt ht0) n
    linarith
  let g : ℝ → ℝ := fun β => ‖(1 + (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) ^ n - 1‖
  have hg_cont : Continuous g := by
    refine Continuous.norm ?_
    refine Continuous.sub ?_ continuous_const
    refine Continuous.pow ?_ n
    refine Continuous.add continuous_const ?_
    refine Continuous.mul continuous_const ?_
    exact Complex.continuous_exp.comp (Continuous.mul Complex.continuous_ofReal continuous_const)
  have hg0 : 1 ≤ g 0 := by
    have hval : (1 + (t : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) ^ n - 1 =
        (((1 + t) ^ n - 1 : ℝ) : ℂ) := by
      simp
    have hnonneg : 0 ≤ (1 + t) ^ n - 1 := by linarith
    calc
      1 ≤ (1 + t) ^ n - 1 := by linarith
      _ = ‖(1 + t) ^ n - 1‖ := (Real.norm_of_nonneg hnonneg).symm
      _ = ‖(((1 + t) ^ n - 1 : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
      _ = g 0 := by rw [← hval]
  have hgpi : g Real.pi ≤ 1 := by
    have hval : (1 + (t : ℂ) * Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I)) ^ n - 1 =
        -(((1 - (1 - t) ^ n : ℝ) : ℂ)) := by
      rw [Complex.exp_pi_mul_I]
      push_cast
      ring
    have h1mt_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have h1mt_le : 1 - t ≤ 1 := by linarith
    have hpow_nonneg : 0 ≤ (1 - t) ^ n := pow_nonneg h1mt_nonneg n
    have hpow_le : (1 - t) ^ n ≤ 1 := pow_le_one₀ h1mt_nonneg h1mt_le
    have hdiff_nonneg : 0 ≤ 1 - (1 - t) ^ n := sub_nonneg.mpr hpow_le
    calc
      g Real.pi = ‖-(((1 - (1 - t) ^ n : ℝ) : ℂ))‖ := by rw [← hval]
      _ = ‖(((1 - (1 - t) ^ n : ℝ) : ℂ))‖ := norm_neg _
      _ = ‖1 - (1 - t) ^ n‖ := Complex.norm_real _
      _ = 1 - (1 - t) ^ n := Real.norm_of_nonneg hdiff_nonneg
      _ ≤ 1 := by linarith
  obtain ⟨β, hβ_mem, hβ_eq⟩ :=
    intermediate_value_Icc' Real.pi_pos.le hg_cont.continuousOn ⟨hgpi, hg0⟩
  exact ⟨n, β, hn_pos, hβ_mem.1, hβ_mem.2, hβ_eq⟩

/-- Single-qubit Hadamard entry `⟨a | H | b⟩ = (1/√2) * (-1)^(a && b)`. -/
noncomputable def hadamardEntry (a b : Bool) : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) * (if a && b then -1 else 1)

/-- `n`-qubit Hadamard matrix `H^{⊗ n}` on `Fin n → Bool`. -/
noncomputable def hadamardN (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, hadamardEntry (x i) (y i)

/-- Single-qubit Hadamard entries form an orthogonal self-adjoint pair. -/
theorem hadamardEntry_sum_mul (a c : Bool) :
    ∑ b : Bool, hadamardEntry a b * hadamardEntry b c = if a = c then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases a <;> cases c <;> simp [hadamardEntry] <;>
    (ring_nf; rw [show ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 by rw [sq]; exact hsq]; norm_num)

/-- `hadamardN n` is Hermitian. -/
theorem hadamardN_isHermitian (n : ℕ) : IsHermitian (hadamardN n) := by
  ext x y
  simp only [hadamardN, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  cases x i <;> cases y i <;> simp [hadamardEntry, hconj]

/-- `hadamardN n` squares to the identity matrix (`H^{⊗ n} * H^{⊗ n} = 1`). -/
theorem hadamardN_mul_self (n : ℕ) : hadamardN n * hadamardN n = 1 := by
  ext x z
  simp only [Matrix.mul_apply, hadamardN, Matrix.of_apply, Matrix.one_apply]
  calc
    ∑ y : Fin n → Bool, (∏ i : Fin n, hadamardEntry (x i) (y i)) *
        (∏ i : Fin n, hadamardEntry (y i) (z i))
        = ∑ y : Fin n → Bool, ∏ i : Fin n, hadamardEntry (x i) (y i) * hadamardEntry (y i) (z i) := by
      refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin n, ∑ b : Bool, hadamardEntry (x i) b * hadamardEntry b (z i) :=
      (Fintype.prod_sum fun i b => hadamardEntry (x i) b * hadamardEntry b (z i)).symm
    _ = ∏ i : Fin n, (if x i = z i then (1 : ℂ) else 0) := by
      refine Finset.prod_congr rfl fun i _ => hadamardEntry_sum_mul (x i) (z i)
    _ = if x = z then 1 else 0 := by
      by_cases hxz : x = z
      · subst hxz; simp
      · have hex : ∃ i : Fin n, x i ≠ z i := by
          by_contra hall
          apply hxz
          funext i
          by_contra hne
          exact hall ⟨i, hne⟩
        obtain ⟨i₀, hi₀⟩ := hex
        rw [if_neg hxz]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- `hadamardN n` is unitary for every `n : ℕ`. -/
theorem hadamardN_isUnitary (n : ℕ) : IsUnitary (hadamardN n) := by
  refine ⟨?_, ?_⟩ <;> rw [(hadamardN_isHermitian n).eq, hadamardN_mul_self]

/-- Hamming weight of `y : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (y : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if y i then 1 else 0

/-- Diagonal phase entry at `y : Fin n → Bool`: `z` at all-false (`|0...0⟩`),
`exp (β * I) ^ hammingWeight y` otherwise. -/
noncomputable def diagPhaseEntry (n : ℕ) (β : ℝ) (z : ℂ) (y : Fin n → Bool) : ℂ :=
  if y = (fun _ => false) then z else Complex.exp ((β : ℂ) * Complex.I) ^ hammingWeight y

/-- Diagonal phase unitary `diagPhase n β z` in the computational basis on `Fin n → Bool`. -/
noncomputable def diagPhase (n : ℕ) (β : ℝ) (z : ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal (diagPhaseEntry n β z)

/-- A complex number of norm `1` satisfies `star w * w = 1` and `w * star w = 1`. -/
theorem star_mul_self_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : star w * w = 1 := by
  have hsq : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_comm, hsq, hw]
  simp

/-- `diagPhase n β z` is unitary whenever `‖z‖ = 1`. -/
theorem diagPhase_isUnitary (n : ℕ) (β : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    IsUnitary (diagPhase n β z) := by
  have hunit : ∀ y : Fin n → Bool,
      star (diagPhaseEntry n β z y) * diagPhaseEntry n β z y = 1 := by
    intro y
    by_cases hy : y = (fun _ => false)
    · simp only [diagPhaseEntry, hy, ↓reduceIte]
      exact star_mul_self_of_norm_eq_one hz
    · simp only [diagPhaseEntry, hy, ↓reduceIte]
      refine star_mul_self_of_norm_eq_one ?_
      rw [norm_pow, Complex.norm_exp_ofReal_mul_I β, one_pow]
  constructor
  · ext y y'
    simp only [diagPhase, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hy : y = y'
    · subst hy
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        exact hunit y
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ y) hmem
    · simp only [if_neg hy]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hky : k = y
      · subst hky
        rw [if_neg hy, mul_zero]
      · simp [hky]
  · ext y y'
    simp only [diagPhase, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hy : y = y'
    · subst hy
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        rw [mul_comm]
        exact hunit y
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ y) hmem
    · simp only [if_neg hy]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hky : y = k
      · subst hky
        rw [if_neg (Ne.symm hy), star_zero, mul_zero]
      · simp [hky]

/-- The `n`-qubit general PBR unitary `hadamardN n * diagPhase n β z`. -/
noncomputable def pbrGeneralUnitary (n : ℕ) (β : ℝ) (z : ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  hadamardN n * diagPhase n β z

/-- `pbrGeneralUnitary n β z` is unitary whenever `‖z‖ = 1`. -/
theorem pbrGeneralUnitary_isUnitary (n : ℕ) (β : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    IsUnitary (pbrGeneralUnitary n β z) := by
  have hH := hadamardN_isUnitary n
  have hD := diagPhase_isUnitary n β z hz
  constructor
  · calc
      (hadamardN n * diagPhase n β z)ᴴ * (hadamardN n * diagPhase n β z)
          = (diagPhase n β z)ᴴ * ((hadamardN n)ᴴ * hadamardN n) * diagPhase n β z := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = (diagPhase n β z)ᴴ * 1 * diagPhase n β z := by rw [hH.1]
      _ = 1 := by rw [Matrix.mul_one, hD.1]
  · calc
      (hadamardN n * diagPhase n β z) * (hadamardN n * diagPhase n β z)ᴴ
          = hadamardN n * (diagPhase n β z * (diagPhase n β z)ᴴ) * (hadamardN n)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = hadamardN n * 1 * (hadamardN n)ᴴ := by rw [hD.2]
      _ = 1 := by rw [Matrix.mul_one, hH.2]

/-- The `2^n` measurement basis kets `ξ x` formed from conjugate rows of `pbrGeneralUnitary`. -/
noncomputable def pbrGeneralBasisKet (n : ℕ) (β : ℝ) (z : ℂ) (x : Fin n → Bool) :
    (Fin n → Bool) → ℂ :=
  fun y => star (pbrGeneralUnitary n β z x y)

/-- Orthonormality of the `2^n` general PBR basis kets. -/
theorem pbrGeneralBasisKet_orthonormal (n : ℕ) (β : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ∀ x x' : Fin n → Bool,
      star (pbrGeneralBasisKet n β z x) ⬝ᵥ pbrGeneralBasisKet n β z x' =
        if x = x' then 1 else 0 := by
  intro x x'
  have hU := (pbrGeneralUnitary_isUnitary n β z hz).2
  have hEntry := congrArg (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ => M x x') hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hEntry
  simpa [dotProduct, pbrGeneralBasisKet] using hEntry

/-- Complete orthogonal projection family `{|ξ_x⟩⟨ξ_x|}` for the general PBR measurement. -/
noncomputable def pbrGeneralProj (n : ℕ) (β : ℝ) (z : ℂ) (x : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.vecMulVec (pbrGeneralBasisKet n β z x) (star (pbrGeneralBasisKet n β z x))

/-- Completeness of `pbrGeneralProj`. -/
theorem pbr_general_proj_complete (n : ℕ) (β : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    IsOrthoProjFamily (pbrGeneralProj n β z) :=
  isOrthoProjFamily_of_orthonormal_equiv (Equiv.refl (Fin n → Bool))
    (pbrGeneralBasisKet n β z) (pbrGeneralBasisKet_orthonormal n β z hz)

/-- Single-qubit state `|\psi_b(t)⟩ = (|0⟩ + (-1)^b t |1⟩) / √(1 + t²)`. -/
noncomputable def pbrAngleKet (t : ℝ) (b : Bool) : Fin 2 → ℂ :=
  fun i => ((Real.sqrt (1 + t ^ 2))⁻¹ : ℂ) * if i = 0 then 1 else (if b then -(t : ℂ) else (t : ℂ))

/-- `pbrAngleKet t b` is normalized for every `t : ℝ` and `b : Bool`. -/
theorem pbrAngleKet_norm (t : ℝ) (b : Bool) :
    star (pbrAngleKet t b) ⬝ᵥ pbrAngleKet t b = 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : ((Real.sqrt (1 + t ^ 2) : ℂ)⁻¹) * ((Real.sqrt (1 + t ^ 2) : ℂ)⁻¹) =
      (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
  have hsq_pow : ((Real.sqrt (1 + t ^ 2) : ℂ)⁻¹) ^ 2 = (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [sq]; exact hsq
  have hconj : star ((Real.sqrt (1 + t ^ 2) : ℂ)⁻¹) = (Real.sqrt (1 + t ^ 2) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hne : (1 + t ^ 2 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, pbrAngleKet]
  cases b <;>
    simp [hconj] <;>
    (ring_nf; rw [hsq_pow]; push_cast; calc
      ((1 + (t : ℂ) ^ 2)⁻¹ + (1 + (t : ℂ) ^ 2)⁻¹ * (t : ℂ) ^ 2)
          = (1 + (t : ℂ) ^ 2)⁻¹ * (1 + (t : ℂ) ^ 2) := by ring
      _ = 1 := inv_mul_cancel₀ hne)

/-- `n`-copy product ket `|\psi_{x_1}(t)⟩ ⊗ ... ⊗ |\psi_{x_n}(t)⟩` on `Fin n → Bool`. -/
noncomputable def pbrProdKet (t : ℝ) {n : ℕ} (x : Fin n → Bool) : (Fin n → Bool) → ℂ :=
  fun y => ∏ i : Fin n, pbrAngleKet t (x i) (if y i then 1 else 0)

/-- `pbrProdKet t x` is normalized for every `t : ℝ` and `x : Fin n → Bool`. -/
theorem pbrProdKet_norm (t : ℝ) {n : ℕ} (x : Fin n → Bool) :
    star (pbrProdKet t x) ⬝ᵥ pbrProdKet t x = 1 := by
  let f : Fin n → Bool → ℂ := fun i b =>
    star (pbrAngleKet t (x i) (if b then 1 else 0)) * pbrAngleKet t (x i) (if b then 1 else 0)
  have hps : (∏ i : Fin n, ∑ b : Bool, f i b) = ∑ y : Fin n → Bool, ∏ i : Fin n, f i (y i) :=
    Fintype.prod_sum f
  simp only [dotProduct, Pi.star_apply, pbrProdKet, star_prod]
  calc
    ∑ y : Fin n → Bool, (∏ i : Fin n, star (pbrAngleKet t (x i) (if y i then 1 else 0))) *
        (∏ i : Fin n, pbrAngleKet t (x i) (if y i then 1 else 0))
        = ∑ y : Fin n → Bool, ∏ i : Fin n, f i (y i) := by
      refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin n, ∑ b : Bool, f i b := hps.symm
    _ = ∏ i : Fin n, (1 : ℂ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hn : star (pbrAngleKet t (x i)) ⬝ᵥ pbrAngleKet t (x i) = 1 := pbrAngleKet_norm t (x i)
      simpa [f, dotProduct, Fin.sum_univ_two, add_comm] using hn
    _ = 1 := Finset.prod_const_one

/-- Cancellation identity: `hadamardEntry (x i) (y i) * pbrAngleKet t (x i) (if y i then 1 else 0)`
equals `(1/√(2(1+t²))) * (if y i then t else 1)`, independent of `x i`. -/
theorem hadamardEntry_mul_pbrAngleKet (t : ℝ) (a b : Bool) :
    hadamardEntry a b * pbrAngleKet t a (if b then 1 else 0) =
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (1 + t ^ 2) : ℂ)⁻¹) *
        (if b then (t : ℂ) else 1) := by
  cases a <;> cases b <;> simp [hadamardEntry, pbrAngleKet] <;> ring

/-- Exact orthogonality `⟨ξ_x | ψ_x⟩ = 0` for the matched phase `z = -((1 + t * exp(β*I))^n - 1)`. -/
theorem pbrGeneralBasisKet_orthogonal_of_phase (t : ℝ) (n : ℕ) (β : ℝ)
    (x : Fin n → Bool) :
    let z : ℂ := -((1 + (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) ^ n - 1)
    star (pbrGeneralBasisKet n β z x) ⬝ᵥ pbrProdKet t x = 0 := by
  intro z
  let w : ℂ := Complex.exp ((β : ℂ) * Complex.I)
  let c : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (1 + t ^ 2) : ℂ)⁻¹)
  have hsum_pow :
      ∑ y : Fin n → Bool, w ^ hammingWeight y * (∏ i : Fin n, if y i then (t : ℂ) else 1) =
        (1 + (t : ℂ) * w) ^ n := by
    have hpow_prod : ∀ y : Fin n → Bool,
        w ^ hammingWeight y * (∏ i : Fin n, if y i then (t : ℂ) else 1) =
          ∏ i : Fin n, (if y i then (t : ℂ) * w else 1) := by
      intro y
      have hw : w ^ hammingWeight y = ∏ i : Fin n, (if y i then w else 1) := by
        unfold hammingWeight
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Finset.sum_boole, Nat.cast_id]
      rw [hw, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases y i <;> simp [mul_comm]
    simp_rw [hpow_prod]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then (t : ℂ) * w else 1)]
    simp [add_comm]
  have hinner :
      star (pbrGeneralBasisKet n β z x) ⬝ᵥ pbrProdKet t x =
        c ^ n * ((1 + (t : ℂ) * w) ^ n - 1 + z) := by
    calc
      star (pbrGeneralBasisKet n β z x) ⬝ᵥ pbrProdKet t x
          = ∑ y : Fin n → Bool, (pbrGeneralUnitary n β z x y) * pbrProdKet t x y := by
        simp [dotProduct, pbrGeneralBasisKet]
      _ = ∑ y : Fin n → Bool, (hadamardN n x y * diagPhaseEntry n β z y) * pbrProdKet t x y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [pbrGeneralUnitary, diagPhase, hadamardN]
      _ = ∑ y : Fin n → Bool, diagPhaseEntry n β z y *
            (∏ i : Fin n, hadamardEntry (x i) (y i) * pbrAngleKet t (x i) (if y i then 1 else 0)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hadamardN, Matrix.of_apply, pbrProdKet, Finset.prod_mul_distrib]
        ring
      _ = ∑ y : Fin n → Bool, diagPhaseEntry n β z y *
            (c ^ n * ∏ i : Fin n, if y i then (t : ℂ) else 1) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        simp_rw [hadamardEntry_mul_pbrAngleKet, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← mul_pow, c]
      _ = c ^ n * ∑ y : Fin n → Bool,
            diagPhaseEntry n β z y * (∏ i : Fin n, if y i then (t : ℂ) else 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      _ = c ^ n * ((1 + (t : ℂ) * w) ^ n - 1 + z) := by
        congr 1
        let f0 : (Fin n → Bool) → ℂ := fun y =>
          w ^ hammingWeight y * (∏ i : Fin n, if y i then (t : ℂ) else 1)
        have hdiff :
            (∑ y : Fin n → Bool, diagPhaseEntry n β z y * (∏ i : Fin n, if y i then (t : ℂ) else 1)) -
              ∑ y : Fin n → Bool, f0 y = z - 1 := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single (fun _ : Fin n => false)]
          · simp [diagPhaseEntry, f0, hammingWeight]
          · intro y _ hy
            simp [diagPhaseEntry, hy, f0, w]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum_pow] at hdiff
        calc
          ∑ y : Fin n → Bool, diagPhaseEntry n β z y * (∏ i : Fin n, if y i then (t : ℂ) else 1)
              = (z - 1) + (1 + (t : ℂ) * w) ^ n := eq_add_of_sub_eq hdiff
          _ = (1 + (t : ℂ) * w) ^ n - 1 + z := by ring
  have hz_cancel : (1 + (t : ℂ) * w) ^ n - 1 + z = 0 := by
    dsimp [z, w]
    ring
  rw [hinner, hz_cancel, mul_zero]

/-- General arbitrary-angle `n`-copy antidistinguishability theorem:
for every `t ∈ (0, 1]`, there exists `n ≥ 1` and an orthonormal basis `ξ` of `2^n` vectors on
`Fin n → Bool` whose projectors form a complete family and satisfy `⟨ξ x | ψ_x⟩ = 0` for all `x`. -/
theorem pbr_general_angle_antidistinguishable (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ (n : ℕ) (ξ : (Fin n → Bool) → ((Fin n → Bool) → ℂ)),
      0 < n ∧
      (∀ x x' : Fin n → Bool, star (ξ x) ⬝ᵥ ξ x' = if x = x' then 1 else 0) ∧
      (∀ x : Fin n → Bool,
        star (ξ x) ⬝ᵥ pbrProdKet t x = 0 ∧
        (Matrix.vecMulVec (ξ x) (star (ξ x)) *
          (DensityState.pure (pbrProdKet t x) (pbrProdKet_norm t x)).mat).trace.re = 0) := by
  obtain ⟨n, β, hn_pos, _, _, hnorm⟩ := pbr_exists_n_and_phase t ht0 ht1
  let z : ℂ := -((1 + (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) ^ n - 1)
  have hz : ‖z‖ = 1 := by dsimp [z]; rw [norm_neg]; exact hnorm
  refine ⟨n, pbrGeneralBasisKet n β z, hn_pos,
    pbrGeneralBasisKet_orthonormal n β z hz, fun x => ?_⟩
  have horth := pbrGeneralBasisKet_orthogonal_of_phase t n β x
  refine ⟨horth, pureProj_mul_pureState_trace_re_eq_zero _ _ (pbrProdKet_norm t x) horth⟩

/-- General arbitrary-angle `n`-copy PBR no-epistemic-overlap theorem:
for every `t ∈ (0, 1]`, there exist `n ≥ 1` and a complete orthogonal projection family `P` on
`n` qubits such that NO preparation-independent ontological model over any ontic space `Λ`
reproducing the Born probabilities of `P` on `{pbrProdKet t x}` can have an epistemic overlap
witness between `|\psi_0(t)⟩` and `|\psi_1(t)⟩`. -/
theorem pbr_general_angle_no_epistemic_overlap (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ (n : ℕ) (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      0 < n ∧ IsOrthoProjFamily P ∧
      ∀ (Λ : Type*) (M : OnticProductModel Λ n (Fin n → Bool)),
        M.ReproducesBorn (fun k x =>
          (P k * (DensityState.pure (pbrProdKet t (fun i => decide (x i = 1)))
            (pbrProdKet_norm t _)).mat).trace.re) →
        ¬ OnticOverlapWitness M := by
  obtain ⟨n, ξ, hn_pos, hbasis, hanti⟩ := pbr_general_angle_antidistinguishable t ht0 ht1
  have hcomplete : IsOrthoProjFamily (fun k => Matrix.vecMulVec (ξ k) (star (ξ k))) :=
    isOrthoProjFamily_of_orthonormal_equiv (Equiv.refl (Fin n → Bool)) ξ hbasis
  refine ⟨n, fun k => Matrix.vecMulVec (ξ k) (star (ξ k)), hn_pos, hcomplete, ?_⟩
  intro Λ M hrep
  refine no_epistemic_overlap_of_antidistinguishable M _ hrep fun k => ?_
  refine ⟨fun i => if k i then 1 else 0, ?_⟩
  have hdec : (fun i => decide ((if k i then (1 : Fin 2) else 0) = 1)) = k := by
    funext i
    cases k i <;> simp
  rw [hdec]
  exact (hanti k).2

/-! ## Section 4: Sharp Boundary Wall (`single_copy_epistemic_overlap_possible`) -/

/-- Explicit 3-state single-copy preparation distributions for `|0⟩` and `|+⟩`. -/
noncomputable def singleCopyMu (b : Fin 2) (l : Fin 3) : ℝ :=
  if b = 0 then (match l with | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 0)
  else (match l with | 0 => 1 / 2 | 1 => 0 | 2 => 1 / 2)

/-- Single-copy Pauli-`Z` response probabilities on `Fin 3`. -/
def singleCopyRespZ (out : Bool) (l : Fin 3) : ℝ :=
  if out then (match l with | 0 => 1 | 1 => 1 | 2 => 0)
  else (match l with | 0 => 0 | 1 => 0 | 2 => 1)

/-- Single-copy Pauli-`X` response probabilities on `Fin 3`. -/
def singleCopyRespX (out : Bool) (l : Fin 3) : ℝ :=
  if out then (match l with | 0 => 1 | 1 => 0 | 2 => 1)
  else (match l with | 0 => 0 | 1 => 1 | 2 => 0)

/-- Single-copy ontological model for Pauli-`Z` on `|0⟩` and `|+⟩`. -/
noncomputable def singleCopyZModel : OnticProductModel (Fin 3) 1 Bool where
  μ := singleCopyMu
  μ_nonneg b l := by
    fin_cases b <;> fin_cases l <;> norm_num [singleCopyMu]
  μ_sum_one b := by
    have hsum : ∑ l : Fin 3, singleCopyMu b l = 1 := by
      fin_cases b <;> norm_num [singleCopyMu, Fin.sum_univ_three]
    exact hsum ▸ hasSum_fintype (singleCopyMu b)
  resp out ls := singleCopyRespZ out (ls 0)
  resp_nonneg out ls := by
    generalize hl : ls 0 = l
    cases out <;> fin_cases l <;> norm_num [singleCopyRespZ]
  resp_sum_one ls := by
    generalize hl : ls 0 = l
    fin_cases l <;> norm_num [Fintype.sum_bool, singleCopyRespZ]

/-- Single-copy ontological model for Pauli-`X` on `|0⟩` and `|+⟩`. -/
noncomputable def singleCopyXModel : OnticProductModel (Fin 3) 1 Bool where
  μ := singleCopyMu
  μ_nonneg := singleCopyZModel.μ_nonneg
  μ_sum_one := singleCopyZModel.μ_sum_one
  resp out ls := singleCopyRespX out (ls 0)
  resp_nonneg out ls := by
    generalize hl : ls 0 = l
    cases out <;> fin_cases l <;> norm_num [singleCopyRespX]
  resp_sum_one ls := by
    generalize hl : ls 0 = l
    fin_cases l <;> norm_num [Fintype.sum_bool, singleCopyRespX]

/-- Explicit positive minimum-overlap sum `∑ l, min (μ 0 l) (μ 1 l) = 1 / 2 > 0` for the
single-copy `Fin 3` psi-epistemic model. -/
theorem single_copy_epistemic_overlap_min_sum :
    0 < ∑ l : Fin 3, min (singleCopyMu 0 l) (singleCopyMu 1 l) := by
  simp only [Fin.sum_univ_three, singleCopyMu]
  norm_num

/-- Sharp boundary wall: at `n = 1` copy, a 3-ontic-state psi-epistemic model exists with
strictly positive epistemic overlap (`1 / 2 > 0`) that reproduces the exact Pauli-`Z` and
Pauli-`X` Born probabilities of both `|0⟩` and `|+⟩`. -/
theorem single_copy_epistemic_overlap_possible :
    OnticOverlapWitness singleCopyZModel ∧
    singleCopyZModel.ReproducesBorn (fun b x =>
      (pauliZProj b * (pbrTwoCopyInputState (x 0)).mat).trace.re) ∧
    singleCopyXModel.ReproducesBorn (fun b x =>
      (pauliXProj b * (pbrTwoCopyInputState (x 0)).mat).trace.re) := by
  have hoverZ : OnticOverlapWitness singleCopyZModel :=
    ⟨0, by norm_num [singleCopyZModel, singleCopyMu], by norm_num [singleCopyZModel, singleCopyMu]⟩
  have hrepZ : singleCopyZModel.ReproducesBorn (fun b x =>
      (pauliZProj b * (pbrTwoCopyInputState (x 0)).mat).trace.re) := by
    refine singleCopyZModel.reproduces_of_fintype _ fun b x => ?_
    have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
    rw [hx]
    have hsum :
        (∑ ls : Fin 1 → Fin 3, singleCopyZModel.prodWeight (fun _ => x 0) ls *
          singleCopyZModel.resp b ls) =
        ∑ l : Fin 3, singleCopyMu (x 0) l * singleCopyRespZ b l := by
      let e : (Fin 1 → Fin 3) ≃ Fin 3 :=
        { toFun := fun ls => ls 0
          invFun := fun l _ => l
          left_inv := fun ls => funext fun i => by fin_cases i; rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [OnticProductModel.prodWeight, singleCopyZModel, e]
    rw [hsum]
    generalize hx0 : x 0 = a
    cases b <;> fin_cases a <;>
      simp [Fin.sum_univ_three, singleCopyMu, singleCopyRespZ, pauliZProj,
        pbrTwoCopyInputState, ket0State_mat_eq, plusState_mat_eq, projZ0, projZ1, projXPlus,
        Matrix.trace, Fin.sum_univ_two]
    all_goals norm_num
  have hrepX : singleCopyXModel.ReproducesBorn (fun b x =>
      (pauliXProj b * (pbrTwoCopyInputState (x 0)).mat).trace.re) := by
    refine singleCopyXModel.reproduces_of_fintype _ fun b x => ?_
    have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
    rw [hx]
    have hsum :
        (∑ ls : Fin 1 → Fin 3, singleCopyXModel.prodWeight (fun _ => x 0) ls *
          singleCopyXModel.resp b ls) =
        ∑ l : Fin 3, singleCopyMu (x 0) l * singleCopyRespX b l := by
      let e : (Fin 1 → Fin 3) ≃ Fin 3 :=
        { toFun := fun ls => ls 0
          invFun := fun l _ => l
          left_inv := fun ls => funext fun i => by fin_cases i; rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [OnticProductModel.prodWeight, singleCopyXModel, e]
    rw [hsum]
    generalize hx0 : x 0 = a
    cases b <;> fin_cases a <;>
      simp [Fin.sum_univ_three, singleCopyMu, singleCopyRespX, pauliXProj,
        pbrTwoCopyInputState, ket0State_mat_eq, plusState_mat_eq, projZ0, projXPlus, projXMinus,
        Matrix.trace, Fin.sum_univ_two]
    all_goals norm_num
  exact ⟨hoverZ, hrepZ, hrepX⟩

/-- Explicit deterministic `ψ`-ontic product model (`Λ = Fin 2`) demonstrating that the
`ReproducesBorn` hypothesis of `pbr_general_angle_no_epistemic_overlap` is non-vacuous for any
complete orthogonal projection family `P` on `Fin n → Bool`. -/
noncomputable def deterministicOnticPBRModel (t : ℝ) (n : ℕ)
    (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hP : IsOrthoProjFamily P) :
    OnticProductModel (Fin 2) n (Fin n → Bool) where
  μ b l := if l = b then 1 else 0
  μ_nonneg b l := by split_ifs <;> norm_num
  μ_sum_one b := by
    have hsum : ∑ l : Fin 2, (if l = b then (1 : ℝ) else 0) = 1 := by simp
    convert hasSum_fintype (fun l : Fin 2 => if l = b then (1 : ℝ) else 0)
    exact hsum.symm
  resp k ls :=
    (P k * (DensityState.pure (pbrProdKet t (fun i => decide (ls i = 1)))
      (pbrProdKet_norm t _)).mat).trace.re
  resp_nonneg k ls := by
    rw [Matrix.trace_mul_comm]
    exact (DensityState.pure _ _).psd.trace_mul_nonneg (isPosSemidef_of_starProjection (hP.1 k))
  resp_sum_one ls := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hP.2.1, Matrix.one_mul]
    exact (DensityState.pure _ _).trace_re

theorem deterministicOnticPBRModel_reproducesBorn (t : ℝ) (n : ℕ)
    (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hP : IsOrthoProjFamily P) :
    (deterministicOnticPBRModel t n P hP).ReproducesBorn (fun k x =>
      (P k * (DensityState.pure (pbrProdKet t (fun i => decide (x i = 1)))
        (pbrProdKet_norm t _)).mat).trace.re) := by
  refine (deterministicOnticPBRModel t n P hP).reproduces_of_fintype _ fun k x => ?_
  have hwt : ∀ ls : Fin n → Fin 2,
      (deterministicOnticPBRModel t n P hP).prodWeight x ls = if ls = x then 1 else 0 := by
    intro ls
    by_cases hls : ls = x
    · subst hls
      simp [OnticProductModel.prodWeight, deterministicOnticPBRModel]
    · have hex : ∃ i : Fin n, ls i ≠ x i := by
        by_contra hall
        exact hls (funext fun i => by by_contra hne; exact hall ⟨i, hne⟩)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [if_neg hls]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [deterministicOnticPBRModel, hi₀]
  simp_rw [hwt]
  simp [deterministicOnticPBRModel]

end QuantumOnticFoundations
