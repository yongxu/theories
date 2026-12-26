import Dao.Analysis.Quantum.QuantumRelativeEntropy
import Dao.Analysis.Dynamics.EntropyBalance

/-!
# Unitary evolution and finite quantum entropy balance

Finite-dimensional version of the entropy accounting in the archived
`CausalFlowPhysics/InternalEntropyProduction.lean`. The initial state may be
entangled. A joint unitary preserves its entropy, while the local expression
can spend pre-existing mutual information.

We compute diagonal weights in a product eigenbasis of the *reference*.
The actual density operator need not be diagonal in that basis. Positivity
converts vanishing weights into kernel inclusions, so the only support test
needed in the balance is on the bath.

**Main theorem.** `entropyBalance`: under a joint unitary with the final bath state supported
inside the initial bath support, entropy production accounts for system entropy change, bath
relative entropy, and the initial-versus-final mutual-information balance.
-/

noncomputable section
namespace Dao.Analysis.Quantum.QuantumEntropyBalance

open Dao.Analysis.Quantum.QuantumRelativeEntropy
open scoped Matrix Kronecker ComplexOrder

variable {n s e : Type*} [Fintype n] [DecidableEq n]
  [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]

/-! ## Partial traces and product states -/

/-- Trace out the bath. -/
def system (ρ : DensityState (s × e)) : DensityState s where
  mat := ∑ j : e, ρ.mat.submatrix (·, j) (·, j)
  psd := Matrix.posSemidef_sum _ fun _ _ => ρ.psd.submatrix _
  traceOne := by
    rw [Matrix.trace_sum, ← ρ.traceOne, Matrix.trace, Fintype.sum_prod_type_right]
    rfl

/-- Trace out the system. -/
def bath (ρ : DensityState (s × e)) : DensityState e where
  mat := ∑ i : s, ρ.mat.submatrix (i, ·) (i, ·)
  psd := Matrix.posSemidef_sum _ fun _ _ => ρ.psd.submatrix _
  traceOne := by
    rw [Matrix.trace_sum, ← ρ.traceOne, Matrix.trace, Fintype.sum_prod_type]
    rfl

def tensor (σ : DensityState s) (τ : DensityState e) : DensityState (s × e) where
  mat := σ.mat ⊗ₖ τ.mat
  psd := σ.psd.kronecker τ.psd
  traceOne := by rw [Matrix.trace_kronecker, σ.traceOne, τ.traceOne, mul_one]

theorem systemTensor (σ : DensityState s) (τ : DensityState e) : system (tensor σ τ) = σ := by
  apply DensityState.ext
  ext i j
  simp only [system, tensor, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    ← Finset.mul_sum]
  change σ.mat i j * τ.mat.trace = _
  rw [τ.traceOne, mul_one]

theorem bathTensor (σ : DensityState s) (τ : DensityState e) : bath (tensor σ τ) = τ := by
  apply DensityState.ext
  ext i j
  simp only [bath, tensor, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    ← Finset.sum_mul]
  change σ.mat.trace * τ.mat i j = _
  rw [σ.traceOne, one_mul]

private theorem systemTrace (ρ : DensityState (s × e)) (A : Matrix s s ℂ) :
    (ρ.mat * (A ⊗ₖ (1 : Matrix e e ℂ))).trace = ((system ρ).mat * A).trace := by
  rw [Matrix.trace, Fintype.sum_prod_type_right]
  unfold system
  rw [Finset.sum_mul, Matrix.trace_sum]
  simp [Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply]

private theorem bathTrace (ρ : DensityState (s × e)) (B : Matrix e e ℂ) :
    (ρ.mat * ((1 : Matrix s s ℂ) ⊗ₖ B)).trace = ((bath ρ).mat * B).trace := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  unfold bath
  rw [Finset.sum_mul, Matrix.trace_sum]
  simp [Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type_right, Matrix.one_apply]

/-! ## Joint weights and support in the reference eigenbasis -/

private def tensorBasis {A : Matrix s s ℂ} {B : Matrix e e ℂ}
    (a : SpectralWitness A) (b : SpectralWitness B) : SpectralWitness (A ⊗ₖ B) where
  U := a.U ⊗ₖ b.U
  unitary := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, a.unitary.1, a.unitary.2, b.unitary.1, b.unitary.2,
      Matrix.one_kronecker_one]
    exact ⟨rfl, rfl⟩
  eigs p := a.eigs p.1 * b.eigs p.2
  decomp := by
    have hd : Matrix.diagonal (fun p : s × e => ((a.eigs p.1 * b.eigs p.2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (a.eigs i : ℂ)) ⊗ₖ Matrix.diagonal (fun j => (b.eigs j : ℂ)) := by
      simp only [Matrix.diagonal_kronecker_diagonal, Complex.ofReal_mul]
    rw [hd, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← a.decomp, ← b.decomp]

private def weight (ρ : DensityState n) {A : Matrix n n ℂ} (a : SpectralWitness A) (i : n) : ℂ :=
  (a.Uᴴ * ρ.mat * a.U) i i

private theorem weightNonneg (ρ : DensityState n) {A : Matrix n n ℂ}
    (a : SpectralWitness A) (i : n) : 0 ≤ weight ρ a i :=
  (ρ.psd.conjTranspose_mul_mul_same a.U).diag_nonneg

private theorem traceInBasis (ρ : DensityState n) {A : Matrix n n ℂ}
    (a : SpectralWitness A) (f : n → ℂ) :
    (ρ.mat * (a.U * Matrix.diagonal f * a.Uᴴ)).trace = ∑ i, weight ρ a i * f i := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.mul_diagonal, weight]

private theorem systemMoment (ρ : DensityState (s × e)) {A : Matrix s s ℂ} {B : Matrix e e ℂ}
    (a : SpectralWitness A) (b : SpectralWitness B) (f : s → ℂ) :
    ∑ p, weight ρ (tensorBasis a b) p * f p.1 = ∑ i, weight (system ρ) a i * f i := by
  have hd : Matrix.diagonal (fun p : s × e => f p.1) =
      Matrix.diagonal f ⊗ₖ (1 : Matrix e e ℂ) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [← traceInBasis ρ (tensorBasis a b) (fun p => f p.1), ← traceInBasis,
    ← systemTrace, hd, show (tensorBasis a b).U = a.U ⊗ₖ b.U from rfl,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, b.unitary.2]

private theorem bathMoment (ρ : DensityState (s × e)) {A : Matrix s s ℂ} {B : Matrix e e ℂ}
    (a : SpectralWitness A) (b : SpectralWitness B) (f : e → ℂ) :
    ∑ p, weight ρ (tensorBasis a b) p * f p.2 = ∑ j, weight (bath ρ) b j * f j := by
  have hd : Matrix.diagonal (fun p : s × e => f p.2) =
      (1 : Matrix s s ℂ) ⊗ₖ Matrix.diagonal f := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [← traceInBasis ρ (tensorBasis a b) (fun p => f p.2), ← traceInBasis,
    ← bathTrace, hd, show (tensorBasis a b).U = a.U ⊗ₖ b.U from rfl,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, a.unitary.2]

/-- A zero measured probability kills the whole eigenvector, including coherences. -/
private theorem weightZeroIff (ρ : DensityState n) {A : Matrix n n ℂ}
    (a : SpectralWitness A) (i : n) :
    weight ρ a i = 0 ↔ ρ.mat *ᵥ (fun j => a.U j i) = 0 := by
  rw [← ρ.psd.dotProduct_mulVec_zero_iff, weight, Matrix.mul_assoc]
  rfl

private theorem weightZero (ρ : DensityState n) {A : Matrix n n ℂ}
    (a : SpectralWitness A) (h : SupportLe ρ.mat A) (i : n) (hi : a.eigs i = 0) :
    weight ρ a i = 0 := by
  apply (weightZeroIff ρ a i).mpr
  apply h
  funext j
  change (A * a.U) j i = 0
  rw [a.rightEigen, Matrix.mul_diagonal, hi, Complex.ofReal_zero, mul_zero]

private theorem supportOfWeightZero (ρ : DensityState n) {A : Matrix n n ℂ}
    (a : SpectralWitness A) (h : ∀ i, a.eigs i = 0 → weight ρ a i = 0) :
    SupportLe ρ.mat A := by
  intro v hv
  have hz := congrArg (a.Uᴴ *ᵥ ·) hv
  dsimp only at hz
  rw [Matrix.mulVec_mulVec, a.leftEigen, ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at hz
  rw [show ρ.mat = ρ.mat * a.U * a.Uᴴ by rw [Matrix.mul_assoc, a.unitary.2, Matrix.mul_one],
    ← Matrix.mulVec_mulVec]
  funext j
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : a.eigs i = 0
  · have hc : (ρ.mat * a.U) j i = 0 := congrFun ((weightZeroIff ρ a i).mp (h i hi)) j
    exact mul_eq_zero_of_left hc _
  · have hc := congrFun hz i
    rw [Matrix.mulVec_diagonal, Pi.zero_apply] at hc
    rw [(mul_eq_zero.mp hc).resolve_left (Complex.ofReal_ne_zero.mpr hi), mul_zero]

private theorem productWeightZero (ρ : DensityState (s × e)) {A : Matrix s s ℂ}
    {B : Matrix e e ℂ} (a : SpectralWitness A) (b : SpectralWitness B)
    (hS : SupportLe (system ρ).mat A) (hE : SupportLe (bath ρ).mat B)
    (p : s × e) (hp : (tensorBasis a b).eigs p = 0) :
    weight ρ (tensorBasis a b) p = 0 := by
  rcases p with ⟨i, j⟩
  rcases mul_eq_zero.mp hp with hi | hj
  · have hs := systemMoment ρ a b (Pi.single i 1)
    simp [Fintype.sum_prod_type_right, Pi.single_apply, weightZero _ a hS i hi] at hs
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => weightNonneg ρ (tensorBasis a b)
      (i, k))).mp hs j (Finset.mem_univ j)
  · have he := bathMoment ρ a b (Pi.single j 1)
    simp [Fintype.sum_prod_type, Pi.single_apply, weightZero _ b hE j hj] at he
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => weightNonneg ρ (tensorBasis a b)
      (k, j))).mp he i (Finset.mem_univ i)

/-- Marginal support inclusion implies joint support inclusion, even for entangled inputs. -/
theorem supportTensor (ρ : DensityState (s × e)) (σ : DensityState s) (τ : DensityState e)
    (hS : SupportLe (system ρ).mat σ.mat) (hE : SupportLe (bath ρ).mat τ.mat) :
    SupportLe ρ.mat (tensor σ τ).mat :=
  supportOfWeightZero ρ (tensorBasis (spectralWitnessOfHermitian σ.psd.1)
    (spectralWitnessOfHermitian τ.psd.1))
    (productWeightZero ρ _ _ hS hE)

private theorem traceLogBasis (ρ σ : DensityState n) (a : SpectralWitness σ.mat) :
    (ρ.mat * matLog σ.psd.1).trace = ∑ i, weight ρ a i * (Real.log (a.eigs i) : ℂ) := by
  rw [matLog, matFuncEqSpectralWitness _ a]
  exact traceInBasis ρ a _

/-- Split the logarithm only at nonzero joint weights. This avoids the false
operator identity for singular references with a totalized logarithm. -/
theorem traceLogTensor (ρ : DensityState (s × e)) (σ : DensityState s) (τ : DensityState e)
    (hS : SupportLe (system ρ).mat σ.mat) (hE : SupportLe (bath ρ).mat τ.mat) :
    (ρ.mat * matLog (tensor σ τ).psd.1).trace =
      ((system ρ).mat * matLog σ.psd.1).trace + ((bath ρ).mat * matLog τ.psd.1).trace := by
  let a := spectralWitnessOfHermitian σ.psd.1
  let b := spectralWitnessOfHermitian τ.psd.1
  rw [traceLogBasis ρ _ (tensorBasis a b), traceLogBasis (system ρ) σ a, traceLogBasis (bath ρ) τ b,
    ← systemMoment ρ a b, ← bathMoment ρ a b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  change weight ρ (tensorBasis a b) p * (Real.log ((tensorBasis a b).eigs p) : ℂ) = _
  by_cases hp : (tensorBasis a b).eigs p = 0
  · simp [productWeightZero ρ a b hS hE p hp]
  · have hn : a.eigs p.1 ≠ 0 ∧ b.eigs p.2 ≠ 0 := mul_ne_zero_iff.mp hp
    rw [show (tensorBasis a b).eigs p = a.eigs p.1 * b.eigs p.2 from rfl,
      Real.log_mul hn.1 hn.2, Complex.ofReal_add, mul_add]

/-! ## Entropy, mutual information and a joint unitary -/

def vonNeumannEnt (ρ : DensityState n) : ℝ := -(ρ.mat * matLog ρ.psd.1).trace.re

theorem entropySpectral (ρ : DensityState n) (a : SpectralWitness ρ.mat) :
    vonNeumannEnt ρ = -∑ i, a.eigs i * Real.log (a.eigs i) := by
  rw [vonNeumannEnt, matLog, matFuncEqSpectralWitness _ a]
  have hd := a.funcApplyMul id Real.log
  rw [a.funcApplyId] at hd
  rw [hd, a.traceFuncApply, Complex.re_sum]
  simp

/-- Any unitary on the joint space is allowed, including entangling ones. -/
def evolve (U : Matrix.unitaryGroup n ℂ) (ρ : DensityState n) : DensityState n where
  mat := U.val * ρ.mat * U.valᴴ
  psd := ρ.psd.mul_mul_conjTranspose_same U.val
  traceOne := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show U.valᴴ * U.val = 1 from U.prop.1,
      Matrix.one_mul, ρ.traceOne]

theorem entropyUnitary (U : Matrix.unitaryGroup n ℂ) (ρ : DensityState n) :
    vonNeumannEnt (evolve U ρ) = vonNeumannEnt ρ := by
  let a := spectralWitnessOfHermitian ρ.psd.1
  let b : SpectralWitness (evolve U ρ).mat :=
    { U := U.val * a.U
      unitary := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ,
          show U.valᴴ * U.val = 1 from U.prop.1, Matrix.one_mul, a.unitary.1,
          Matrix.mul_assoc U.val a.U, ← Matrix.mul_assoc a.U, a.unitary.2, Matrix.one_mul,
          show U.val * U.valᴴ = 1 from U.prop.2]
        exact ⟨rfl, rfl⟩
      eigs := a.eigs
      decomp := by
        change U.val * ρ.mat * U.valᴴ = _
        conv_lhs => rw [a.decomp]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc] }
  rw [entropySpectral _ b, entropySpectral _ a]

/-- Mutual information is a supported Umegaki divergence for every joint state. -/
def quantumMutualInfo (ρ : DensityState (s × e)) : ℝ :=
  umegakiRelEnt ρ (tensor (system ρ) (bath ρ))

theorem mutualInfoNonneg (ρ : DensityState (s × e)) : 0 ≤ quantumMutualInfo ρ :=
  umegakiRelEntNonneg _ _ (supportTensor ρ _ _ (fun _ h => h) (fun _ h => h))

theorem mutualInfoEqZeroIff (ρ : DensityState (s × e)) :
    quantumMutualInfo ρ = 0 ↔ ρ = tensor (system ρ) (bath ρ) :=
  umegakiRelEntEqZeroIff _ _ (supportTensor ρ _ _ (fun _ h => h) (fun _ h => h))

theorem mutualInfoEqEntropies (ρ : DensityState (s × e)) :
    quantumMutualInfo ρ = vonNeumannEnt (system ρ) + vonNeumannEnt (bath ρ) - vonNeumannEnt ρ := by
  unfold quantumMutualInfo umegakiRelEnt umegakiRelEntMat vonNeumannEnt
  rw [traceLogTensor ρ _ _ (fun _ h => h) (fun _ h => h), Complex.sub_re, Complex.add_re]
  ring

/-- The reference system is the actual system marginal, and τ is a reference bath. -/
theorem relativeEntropyTensor (ρ : DensityState (s × e)) (τ : DensityState e)
    (hE : SupportLe (bath ρ).mat τ.mat) :
    umegakiRelEnt ρ (tensor (system ρ) τ) = quantumMutualInfo ρ + umegakiRelEnt (bath ρ) τ := by
  rw [mutualInfoEqEntropies]
  unfold umegakiRelEnt umegakiRelEntMat vonNeumannEnt
  rw [traceLogTensor ρ _ _ (fun _ h => h) hE, Complex.sub_re, Complex.add_re, Complex.sub_re]
  ring

/-! ## Accounting for initial correlations -/

/-- Cross-entropy flow evaluated against the initial bath state. -/
def bathEntropyFlow (τ ω : DensityState e) : ℝ :=
  -(τ.mat * matLog ω.psd.1).trace.re - vonNeumannEnt ω

def entropyProduction (ρ ρ' : DensityState (s × e)) : ℝ :=
  vonNeumannEnt (system ρ') - vonNeumannEnt (system ρ) + bathEntropyFlow (bath ρ') (bath ρ)

/-- The algebraic balance holds even with the totalized logarithm. The
divergence interpretation in the next results requires bath support. -/
theorem entropyBalance (U : Matrix.unitaryGroup (s × e) ℂ) (ρ : DensityState (s × e)) :
    let ρ' := evolve U ρ
    entropyProduction ρ ρ' = quantumMutualInfo ρ' - quantumMutualInfo ρ +
      umegakiRelEnt (bath ρ') (bath ρ) := by
  dsimp only
  rw [mutualInfoEqEntropies, mutualInfoEqEntropies, entropyUnitary]
  unfold entropyProduction bathEntropyFlow vonNeumannEnt umegakiRelEnt umegakiRelEntMat
  rw [Complex.sub_re]
  ring

theorem correctedProductionEqKL (U : Matrix.unitaryGroup (s × e) ℂ) (ρ : DensityState (s × e))
    (hE : SupportLe (bath (evolve U ρ)).mat (bath ρ).mat) :
    let ρ' := evolve U ρ
    entropyProduction ρ ρ' + quantumMutualInfo ρ =
      umegakiRelEnt ρ' (tensor (system ρ') (bath ρ)) := by
  dsimp only
  rw [entropyBalance, relativeEntropyTensor _ _ hE]
  ring

theorem entropyProductionEqKLIff (U : Matrix.unitaryGroup (s × e) ℂ) (ρ : DensityState (s × e))
    (hE : SupportLe (bath (evolve U ρ)).mat (bath ρ).mat) :
    let ρ' := evolve U ρ
    entropyProduction ρ ρ' = umegakiRelEnt ρ' (tensor (system ρ') (bath ρ)) ↔
      ρ = tensor (system ρ) (bath ρ) := by
  dsimp only
  rw [← correctedProductionEqKL U ρ hE, ← mutualInfoEqZeroIff, eq_comm, add_eq_left]

theorem entropyProductionLowerBound (U : Matrix.unitaryGroup (s × e) ℂ) (ρ : DensityState (s × e))
    (hE : SupportLe (bath (evolve U ρ)).mat (bath ρ).mat) :
    let ρ' := evolve U ρ
    (-quantumMutualInfo ρ ≤ entropyProduction ρ ρ') ∧
      (entropyProduction ρ ρ' = -quantumMutualInfo ρ ↔ ρ' = tensor (system ρ') (bath ρ)) := by
  dsimp only
  have h := supportTensor (evolve U ρ) _ _ (fun _ h => h) hE
  rw [neg_le_iff_add_nonneg, eq_neg_iff_add_eq_zero,
    correctedProductionEqKL U ρ hE, umegakiRelEntEqZeroIff _ _ h]
  exact ⟨umegakiRelEntNonneg _ _ h, Iff.rfl⟩

/-! ## Gibbs bath -/

section Gibbs

variable [Nonempty e] (H : Matrix e e ℂ) (hH : H.IsHermitian) (β : ℝ)

private def partition : ℝ := ∑ j, Real.exp (-β * (spectralWitnessOfHermitian hH).eigs j)

private theorem partitionPos : 0 < partition H hH β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Normalized matrix exponential of the negative scaled Hamiltonian. -/
def gibbsState : DensityState e where
  mat := (spectralWitnessOfHermitian hH).funcApply
    (fun x => Real.exp (-β * x) / partition H hH β)
  psd := by
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    exact Matrix.PosSemidef.diagonal (Pi.le_def.mpr fun _ =>
      Complex.zero_le_real.mpr (div_nonneg (Real.exp_pos _).le (partitionPos H hH β).le))
  traceOne := by
    rw [SpectralWitness.traceFuncApply, ← Complex.ofReal_sum, ← Finset.sum_div]
    exact (congrArg Complex.ofReal (div_self (partitionPos H hH β).ne')).trans Complex.ofReal_one

private def gibbsBasis : SpectralWitness (gibbsState H hH β).mat where
  U := (spectralWitnessOfHermitian hH).U
  unitary := (spectralWitnessOfHermitian hH).unitary
  eigs j := Real.exp (-β * (spectralWitnessOfHermitian hH).eigs j) / partition H hH β
  decomp := rfl

theorem supportGibbs (τ : DensityState e) : SupportLe τ.mat (gibbsState H hH β).mat :=
  supportOfWeightZero τ (gibbsBasis H hH β) fun _ hz =>
    absurd hz (div_pos (Real.exp_pos _) (partitionPos H hH β)).ne'

/-- No commutation of the final bath state and the Hamiltonian is needed. -/
private theorem traceLogGibbs (τ : DensityState e) :
    (τ.mat * matLog (gibbsState H hH β).psd.1).trace =
      (-β : ℂ) * (τ.mat * H).trace - Real.log (partition H hH β) := by
  let a := spectralWitnessOfHermitian hH
  let g := gibbsBasis H hH β
  have hlog (i : e) : Real.log (g.eigs i) = -β * a.eigs i - Real.log (partition H hH β) := by
    change Real.log (Real.exp (-β * a.eigs i) / partition H hH β) = _
    rw [Real.log_div (Real.exp_pos _).ne' (partitionPos H hH β).ne', Real.log_exp]
  have hw : ∑ i, weight τ a i = 1 := by
    simpa [a.unitary.2, τ.traceOne] using (traceInBasis τ a (fun _ => 1)).symm
  have henergy : (τ.mat * H).trace = ∑ i, weight τ a i * (a.eigs i : ℂ) := by
    conv_lhs => rw [a.decomp]
    exact traceInBasis τ a _
  rw [traceLogBasis τ _ g, henergy]
  simp_rw [hlog, show ∀ i, weight τ g i = weight τ a i from fun _ => rfl,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, mul_sub, mul_left_comm _ (-↑β : ℂ),
    Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, ← Finset.mul_sum]

theorem bathEntropyFlowGibbs (τ : DensityState e) :
    bathEntropyFlow τ (gibbsState H hH β) =
      β * ((τ.mat * H).trace.re - ((gibbsState H hH β).mat * H).trace.re) := by
  rw [bathEntropyFlow, vonNeumannEnt, traceLogGibbs, traceLogGibbs]
  simp
  ring

/-- Thermal energy gain is positive into the bath. Calling the gain heat
also requires a physical convention about work and the bath boundary. -/
theorem thermalLandauer (U : Matrix.unitaryGroup (s × e) ℂ) (σ : DensityState s) :
    let ω := gibbsState H hH β
    let ρ' := evolve U (tensor σ ω)
    let gain := ((bath ρ').mat * H).trace.re - (ω.mat * H).trace.re
    β * gain = vonNeumannEnt σ - vonNeumannEnt (system ρ') +
        quantumMutualInfo ρ' + umegakiRelEnt (bath ρ') ω ∧
      vonNeumannEnt σ - vonNeumannEnt (system ρ') ≤ β * gain := by
  let ω := gibbsState H hH β
  let ρ' := evolve U (tensor σ ω)
  have hi : quantumMutualInfo (tensor σ ω) = 0 := by
    rw [mutualInfoEqZeroIff, systemTensor, bathTensor]
  have h := entropyBalance U (tensor σ ω)
  dsimp only at h ⊢
  unfold entropyProduction at h
  rw [hi, systemTensor, bathTensor, bathEntropyFlowGibbs] at h
  have hk := umegakiRelEntNonneg (bath ρ') ω (supportGibbs H hH β _)
  constructor
  · linarith only [h]
  · linarith only [h, mutualInfoNonneg ρ', hk]

end Gibbs

/-! ## Agreement with the finite classical balance -/

open Dao.Analysis.Probability.Divergences Dao.Analysis.Probability.Coding

theorem vonNeumannEntDiagonal (p : FinDist n) :
    vonNeumannEnt (diagonalState p) = shannonEntropy p := by
  let w : SpectralWitness (diagonalState p).mat :=
    { U := 1
      unitary := by simp
      eigs := p.w
      decomp := by simp [diagonalState] }
  exact entropySpectral _ w

theorem systemDiagonal (p : FinDist (s × e)) :
    system (diagonalState p) = diagonalState (margFst p) := by
  apply DensityState.ext
  ext i j
  by_cases hij : i = j <;>
    simp [system, diagonalState, Matrix.sum_apply, hij, margFst]

theorem bathDiagonal (p : FinDist (s × e)) :
    bath (diagonalState p) = diagonalState (margSnd p) := by
  apply DensityState.ext
  ext i j
  by_cases hij : i = j <;>
    simp [bath, diagonalState, Matrix.sum_apply, hij, margSnd]

theorem mutualInfoDiagonal (p : FinDist (s × e)) :
    quantumMutualInfo (diagonalState p) = mutualInfo p := by
  rw [mutualInfoEqEntropies, systemDiagonal, bathDiagonal, mutualInfoEqEntropySub,
    vonNeumannEntDiagonal, vonNeumannEntDiagonal, vonNeumannEntDiagonal]

theorem entropyProductionDiagonal (p q : FinDist (s × e)) :
    entropyProduction (diagonalState p) (diagonalState q) =
      Dynamics.EntropyBalance.entropyProduction p q := by
  have flow (τ ω : DensityState e) : bathEntropyFlow τ ω =
      umegakiRelEnt τ ω + vonNeumannEnt τ - vonNeumannEnt ω := by
    unfold bathEntropyFlow umegakiRelEnt umegakiRelEntMat vonNeumannEnt
    rw [Complex.sub_re]
    ring
  rw [entropyProduction, systemDiagonal, systemDiagonal, bathDiagonal, bathDiagonal,
    flow, umegakiRelEntDiagonal, klDivEqSubEntropy]
  simp only [vonNeumannEntDiagonal, Dynamics.EntropyBalance.entropyProduction,
    Dynamics.EntropyBalance.bathEntropyFlow]
  ring

/-! ## Bell pair: spending initial entanglement -/

private def c : ℂ := ↑(Real.sqrt 2 / 2)

private theorem cStar : starRingEnd ℂ c = c := Complex.conj_ofReal _

private theorem cSq : c * c = 1 / 2 := by
  unfold c
  norm_cast
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Hadamard on the span of |00⟩ and |11⟩, identity on the other two basis states. -/
private def mixer : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q =>
    if p.1 = p.2 then
      if q.1 = q.2 then (if p.1 && q.1 then -c else c) else 0
    else if p = q then 1 else 0

def bellGate : Matrix.unitaryGroup (Bool × Bool) ℂ := by
  refine ⟨mixer, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change mixerᴴ * mixer = 1
  ext ⟨x, y⟩ ⟨i, j⟩
  cases x <;> cases y <;> cases i <;> cases j <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, mixer, Matrix.one_apply, cStar, cSq]

def bellState := evolve bellGate (diagonalState (diracDist (false, false)))

/-- The two off-diagonal entries separate this example from a classical shared bit. -/
theorem bellEntry (x y : Bool × Bool) :
    bellState.mat x y = if x.1 = x.2 ∧ y.1 = y.2 then 1 / 2 else 0 := by
  change (mixer * (diagonalState (diracDist (false, false))).mat * mixerᴴ) x y = _
  rw [Matrix.mul_apply]
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [diagonalState, Matrix.mul_diagonal, diracDist, Fintype.sum_prod_type, mixer, cStar, cSq]

private theorem reverseEvolve (U : Matrix.unitaryGroup n ℂ) (ρ : DensityState n) :
    evolve U⁻¹ (evolve U ρ) = ρ := by
  apply DensityState.ext
  change U.valᴴ * (U.val * ρ.mat * U.valᴴ) * (U.valᴴ)ᴴ = ρ.mat
  have hu : U.valᴴ * U.val = 1 := U.prop.1
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc U.valᴴ, ← Matrix.mul_assoc U.valᴴ,
    hu, Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]

/-- A Bell pair becomes |00⟩. Mutual information falls by `2 log 2` nats,
while bath displacement contributes `log 2` nats. Both terms are finite. -/
theorem bellCounterexample :
    let ρ' := evolve bellGate⁻¹ bellState
    ρ' = diagonalState (diracDist (false, false)) ∧
      SupportLe (bath ρ').mat (bath bellState).mat ∧
      quantumMutualInfo bellState = 2 * Real.log 2 ∧ quantumMutualInfo ρ' = 0 ∧
      umegakiRelEnt (bath ρ') (bath bellState) = Real.log 2 ∧
      entropyProduction bellState ρ' = -Real.log 2 ∧ entropyProduction bellState ρ' < 0 := by
  let z := diagonalState (diracDist (false, false))
  have hs : system bellState = diagonalState fairBool := by
    apply DensityState.ext
    ext i j
    cases i <;> cases j <;>
      simp [system, bellEntry, diagonalState, fairBool]
  have he : bath bellState = diagonalState fairBool := by
    apply DensityState.ext
    ext i j
    cases i <;> cases j <;>
      simp [bath, bellEntry, diagonalState, fairBool]
  have h₀ : bath z = diagonalState (diracDist false) := by
    rw [bathDiagonal]
    congr 1
    rw [margSndEqPushMap, pushMapDirac]
  have hd : vonNeumannEnt z = 0 := by
    rw [vonNeumannEntDiagonal]
    simp [shannonEntropy, diracDist]
  have hI : quantumMutualInfo bellState = 2 * Real.log 2 := by
    rw [mutualInfoEqEntropies, hs, he, bellState, entropyUnitary, hd, vonNeumannEntDiagonal]
    norm_num [shannonEntropy, fairBool, Real.log_div]
    ring
  have hI' : quantumMutualInfo z = 0 := by
    rw [mutualInfoEqEntropies, h₀, hd, systemDiagonal, margFstEqPushMap, pushMapDirac]
    simp [vonNeumannEntDiagonal, shannonEntropy, diracDist]
  have hD : umegakiRelEnt (bath z) (bath bellState) = Real.log 2 := by
    rw [h₀, he, umegakiRelEntDiagonal]
    norm_num [klDiv, klDivFinset, diracDist, fairBool, Real.log_div]
  have hr : evolve bellGate⁻¹ bellState = z := reverseEvolve _ _
  have h := entropyBalance bellGate⁻¹ bellState
  dsimp only at h ⊢
  rw [hr, hI, hI', hD] at h
  rw [hr]
  refine ⟨rfl, ?_, hI, hI', hD, ?_, ?_⟩
  · rw [h₀, he, supportLeDiagonalIff]
    exact IsFullSupport.absCont (fun _ => by norm_num [fairBool]) _
  · linarith only [h]
  · linarith only [h, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

end Dao.Analysis.Quantum.QuantumEntropyBalance
