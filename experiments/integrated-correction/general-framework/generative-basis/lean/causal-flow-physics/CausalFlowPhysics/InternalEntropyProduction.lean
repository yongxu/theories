import OperationalSpace.PureMarginalFactorization
import UmegakiDPI.Core
import UmegakiDPI.Corollaries
import QuantumMultiBody.OperationalBridge
import QuantumOperatorLayer.BellBlindness
import OperationalSpace.DPIAsDissipation
import OperationalSpace.Models.QuantumL3

/-!
# Bridge 1: Reversible Global Unfolding → Emergent Local Entropy Production & Past-Hypothesis Wall

Part of `CausalFlowPhysics` (Row `CFP1`, 3 December 2026). Connects `UmegakiDPI`,
`QuantumMultiBody.OperationalBridge`, `QuantumOperatorLayer.BellBlindness`, and
`OperationalSpace.DPIAsDissipation` / `WillemsDissipative` on ONE composite quantum system
`(S ⊗ E, U)`:

1. **Basis-Independent Von Neumann Entropy & Unitary Invariance:**
   `vonNeumannEnt`, `vonNeumannEnt_spectral`, `vonNeumannEnt_nonneg`, `vonNeumannEnt_pure`,
   `vonNeumannEnt_maxMixed`, and `vonNeumannEnt_unitary_invariant`.
2. **CPTP Partial Traces & Kronecker Spectral Calculus:**
   `partialTraceRight` (`Tr_E` as a `KrausChannel`), `kroneckerSpectralWitness`,
   `vonNeumannEnt_kronecker` (`S(ρ ⊗ ω) = S(ρ) + S(ω)`), and `tensorPrepareChannel`.
3. **Universal Bipartite Support Domination & Logarithmic Factorization:**
   `bipartite_supportLe_kronecker`, `trace_mul_matLog_kronecker`, quantum mutual information
   `quantumMutualInfo` (`I(S:E) = S(S) + S(E) - S(SE) ≥ 0`), von Neumann subadditivity
   (`vonNeumannEnt_subadditive`), tensor additivity of Umegaki relative entropy
   (`umegakiRelEnt_kronecker_right`), and `bipartite_relEnt_product_ref_decomp`.
4. **Global Reversibility vs. Emergent Local Arrow of Time & Exact Reeb–Wolf / ELV Identity:**
   - Globally under unitary `U`, `umegakiRelEnt` and `traceDist` are conserved identically
     (`global_reversible_vs_local_arrow`).
   - For a product input with `SupportLe ρ'E.mat ω.mat`, the entropy production satisfies the exact
     Reeb–Wolf (2014) / Esposito–Lindenberg–Van den Broeck (2010) identity
     `localEntropyProduction = D(ρ' ‖ ρ'_S ⊗ ω) = I(S':E') + D(ρ'_E ‖ ω) ≥ 0`
     (`exact_quantum_entropy_production`), vanishes iff `ρ' = ρ'_S ⊗ ω`
     (`exact_quantum_entropy_production_eq_zero_iff`), specializes to the exact thermal quantum
     Landauer bound `β * Δ⟨H_E⟩ ≥ S(ρ_S) - S(ρ'_S)` (`quantum_landauer_thermal_bound`), and
     induces a zero-supply Willems dissipative pair system certifying `Becoming.Viability.Kernel`
     (`stinespring_induces_willems_viability`).
5. **Independent countermodels for preparation and support:**
   An explicit 2-qubit unitary `bellDisentangleU` mapping the entangled Bell state `|Φ⁺⟩⟨Φ⁺|`
   to `|00⟩⟨00|` against `ω_E = I/2` yields `localEntropyProduction = -Real.log 2 < 0`
   (`past_hypothesis_necessary_bell_countermodel`). SWAP on `(I/2) ⊗ |0⟩⟨0|` retains product
   preparation but violates bath support containment, with the same negative production
   (`singular_bath_support_necessary_swap_countermodel`).

All declarations are named and non-private, avoid `lemma`/`class`/`opaque`/`partial`/`sorry`/
`admit`/`axiom`/`unsafe`/`native_decide`, and depend only on Lean's three standard axioms.
-/

namespace CausalFlowPhysics

set_option maxHeartbeats 1400000

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer
open QuantumMultiBody
open OperationalSpace
open OperationalSpace.Models.QuantumL3
open OperationalSpace.DPIAsDissipation
open UmegakiDPI

/-! ## Section 1: Basis-Independent Von Neumann Entropy & Unitary Invariance -/

/-- Basis-independent von Neumann entropy `S(ρ) = - Re Tr(ρ log ρ)`. -/
noncomputable def vonNeumannEnt {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) : ℝ :=
  -(ρ.mat * matLog ρ.isHermitian).trace.re

theorem vonNeumannEnt_spectral {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (w : SpectralWitness ρ.mat) :
    vonNeumannEnt ρ = -∑ i : n, w.eigs i * Real.log (w.eigs i) := by
  unfold vonNeumannEnt
  congr 1
  have hlog : matLog ρ.isHermitian = w.funcApply Real.log :=
    matFunc_eq_spectralWitness ρ.isHermitian w Real.log
  rw [hlog]
  have hm : ρ.mat * w.funcApply Real.log = w.funcApply (fun x => x * Real.log x) := by
    calc
      ρ.mat * w.funcApply Real.log = w.funcApply id * w.funcApply Real.log := by
        congr 1; exact w.funcApply_id.symm
      _ = w.funcApply (fun x => id x * Real.log x) := w.funcApply_mul id Real.log
      _ = w.funcApply (fun x => x * Real.log x) := rfl
  rw [hm, w.trace_funcApply, Complex.re_sum]
  simp

theorem densityState_eigs_sum_one {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (w : SpectralWitness ρ.mat) :
    ∑ i : n, w.eigs i = 1 := by
  have htr : ρ.mat.trace.re = 1 := by rw [ρ.trace_one]; simp
  have hspec : ρ.mat.trace.re = ∑ i : n, w.eigs i := by
    calc
      ρ.mat.trace.re = (w.funcApply id).trace.re := by conv_lhs => rw [← w.funcApply_id]
      _ = ∑ i : n, w.eigs i := by rw [w.trace_funcApply, Complex.re_sum]; simp
  linarith

theorem densityState_eigs_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (w : SpectralWitness ρ.mat) (i : n) :
    w.eigs i ≤ 1 := by
  have hsum : ∑ j : n, w.eigs j = 1 := densityState_eigs_sum_one ρ w
  have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ w.eigs j := fun j _ => w.eigs_nonneg ρ.psd j
  have hle : w.eigs i ≤ ∑ j ∈ Finset.univ, w.eigs j :=
    Finset.single_le_sum hnonneg (Finset.mem_univ i)
  linarith

theorem vonNeumannEnt_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) : 0 ≤ vonNeumannEnt ρ := by
  let w := spectralWitnessOfHermitian ρ.isHermitian
  rw [vonNeumannEnt_spectral ρ w]
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  have h0 : 0 ≤ w.eigs i := w.eigs_nonneg ρ.psd i
  have h1 : w.eigs i ≤ 1 := densityState_eigs_le_one ρ w i
  by_cases hpos : 0 < w.eigs i
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)
  · have hz : w.eigs i = 0 := le_antisymm (not_lt.mp hpos) h0
    simp [hz]

theorem vonNeumannEnt_pure {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    vonNeumannEnt (DensityState.pure v hv) = 0 := by
  let ρ := DensityState.pure v hv
  let w := spectralWitnessOfHermitian ρ.isHermitian
  have hsq : ρ.mat * ρ.mat = ρ.mat := by
    ext i j
    simp only [ρ, DensityState.pure, Matrix.mul_apply]
    calc
      ∑ k : n, (v i * star (v k)) * (v k * star (v j))
          = v i * (∑ k : n, star (v k) * v k) * star (v j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = v i * (star v ⬝ᵥ v) * star (v j) := rfl
      _ = v i * star (v j) := by rw [hv, mul_one]
  have heig_sq : ∀ i : n, w.eigs i * w.eigs i = w.eigs i := by
    have hfunc : w.funcApply (fun x => x * x) = w.funcApply id := by
      calc
        w.funcApply (fun x => x * x) = w.funcApply id * w.funcApply id := (w.funcApply_mul id id).symm
        _ = ρ.mat * ρ.mat := by rw [w.funcApply_id]
        _ = ρ.mat := hsq
        _ = w.funcApply id := w.funcApply_id.symm
    have hdiag : Matrix.diagonal (fun i => ((w.eigs i * w.eigs i : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (w.eigs i : ℂ)) := by
      have hconj := congrArg (fun M => w.Uᴴ * M * w.U) hfunc
      simp only [SpectralWitness.funcApply, Matrix.mul_assoc] at hconj
      have hL : w.Uᴴ * (w.U * (Matrix.diagonal (fun i => ((w.eigs i * w.eigs i : ℝ) : ℂ)) *
          (w.Uᴴ * w.U))) = Matrix.diagonal (fun i => ((w.eigs i * w.eigs i : ℝ) : ℂ)) := by
        rw [w.unitary.1, Matrix.mul_one, ← Matrix.mul_assoc, w.unitary.1, Matrix.one_mul]
      have hR : w.Uᴴ * (w.U * (Matrix.diagonal (fun i => (w.eigs i : ℂ)) *
          (w.Uᴴ * w.U))) = Matrix.diagonal (fun i => (w.eigs i : ℂ)) := by
        rw [w.unitary.1, Matrix.mul_one, ← Matrix.mul_assoc, w.unitary.1, Matrix.one_mul]
      exact hL.symm.trans (hconj.trans hR)
    intro i
    have hi := congrFun (congrFun hdiag i) i
    simp only [Matrix.diagonal_apply_eq] at hi
    exact Complex.ofReal_inj.mp hi
  rw [vonNeumannEnt_spectral ρ w]
  have hsum : ∑ i : n, w.eigs i * Real.log (w.eigs i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h01 : w.eigs i = 0 ∨ w.eigs i = 1 := by
      have h := heig_sq i
      have hfac : w.eigs i * (w.eigs i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hz | ho
      · exact Or.inl hz
      · exact Or.inr (sub_eq_zero.mp ho)
    rcases h01 with hz | ho
    · simp [hz]
    · simp [ho]
  simp [hsum]

/-- Explicit diagonal spectral witness for the maximally mixed state `I / |n|`. -/
noncomputable def maxMixedSpectralWitness (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    SpectralWitness (DensityState.maxMixed n).mat where
  U := 1
  unitary := isUnitary_one
  eigs := fun _ => 1 / (Fintype.card n : ℝ)
  decomp := by
    ext i j
    simp [DensityState.maxMixed, Matrix.one_apply]

theorem vonNeumannEnt_maxMixed (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    vonNeumannEnt (DensityState.maxMixed n) = Real.log (Fintype.card n : ℝ) := by
  rw [vonNeumannEnt_spectral (DensityState.maxMixed n) (maxMixedSpectralWitness n)]
  simp only [maxMixedSpectralWitness, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    one_div, Real.log_inv]
  have hc : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hc]

/-- Conjugate spectral witness `U * w.U` for `U * A * Uᴴ`. -/
noncomputable def unitaryConjSpectralWitness {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : SpectralWitness A) (U : Matrix n n ℂ) (hU : IsUnitary U) :
    SpectralWitness (U * A * Uᴴ) where
  U := U * w.U
  unitary := isUnitary_mul_compat hU w.unitary
  eigs := w.eigs
  decomp := by
    conv_lhs => rw [w.decomp]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem unitaryKrausChannel_apply_eq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (X : Matrix n n ℂ) :
    (unitaryKrausChannel U hU).apply X = U * X * Uᴴ := by
  simp [KrausChannel.apply, unitaryKrausChannel]

/-- Unitary evolution preserves von Neumann entropy identically (zero global entropy production). -/
theorem vonNeumannEnt_unitary_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : IsUnitary U) (ρ : DensityState n) :
    vonNeumannEnt ((unitaryKrausChannel U hU.1).applyDensity ρ) = vonNeumannEnt ρ := by
  let w := spectralWitnessOfHermitian ρ.isHermitian
  have hmat : ((unitaryKrausChannel U hU.1).applyDensity ρ).mat = U * ρ.mat * Uᴴ :=
    unitaryKrausChannel_apply_eq U hU.1 ρ.mat
  let w' : SpectralWitness ((unitaryKrausChannel U hU.1).applyDensity ρ).mat :=
    { U := U * w.U
      unitary := isUnitary_mul_compat hU w.unitary
      eigs := w.eigs
      decomp := by
        exact hmat.trans (unitaryConjSpectralWitness w U hU).decomp }
  rw [vonNeumannEnt_spectral _ w', vonNeumannEnt_spectral ρ w]

theorem umegakiRelEnt_eq_neg_vonNeumannEnt_sub {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) :
    umegakiRelEnt ρ σ = -vonNeumannEnt ρ - (ρ.mat * matLog σ.isHermitian).trace.re := by
  unfold umegakiRelEnt umegakiRelEntMat vonNeumannEnt
  rw [Complex.sub_re]
  ring

/-! ## Section 2: CPTP Partial Traces, Tensor Preparation & Kronecker Spectral Calculus -/

/-- Partial trace over the right subsystem `e` as a CPTP `KrausChannel e (s × e) s`. -/
noncomputable def partialTraceRight {s e : Type*} [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e] :
    KrausChannel e (s × e) s :=
  OperationalSpace.Quantum.partialTraceRightChannel s e

theorem partialTraceRight_apply_eq_partialTraceB {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (M : Matrix (s × e) (s × e) ℂ) :
    (partialTraceRight (s := s) (e := e)).apply M = partialTraceB M := by
  exact OperationalSpace.Quantum.partialTraceRightChannel_apply M

theorem partialTraceRight_applyDensity {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)) :
    (partialTraceRight (s := s) (e := e)).applyDensity ρ = partialTraceB_density ρ := by
  apply DensityState.ext
  exact partialTraceRight_apply_eq_partialTraceB ρ.mat

theorem partialTraceLeft_apply_eq_partialTraceA {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (M : Matrix (s × e) (s × e) ℂ) :
    (partialTraceLeft (κ := s) (n := e)).apply M = partialTraceA M := by
  ext j₁ j₂
  simp only [KrausChannel.apply, partialTraceLeft, partialTraceA, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (i, j₂)]
  · rw [Finset.sum_eq_single (i, j₁)]
    · simp
    · intro p _ hp
      have hp' : ¬ (p.1 = i ∧ p.2 = j₁) := fun h => hp (Prod.ext h.1 h.2)
      simp [hp']
    · intro hp; exact absurd (Finset.mem_univ _) hp
  · intro q _ hq
    have hq' : ¬ (q.1 = i ∧ q.2 = j₂) := fun h => hq (Prod.ext h.1 h.2)
    simp [hq']
  · intro hq; exact absurd (Finset.mem_univ _) hq

theorem partialTraceLeft_applyDensity {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)) :
    (partialTraceLeft (κ := s) (n := e)).applyDensity ρ = partialTraceA_density ρ := by
  apply DensityState.ext
  exact partialTraceLeft_apply_eq_partialTraceA ρ.mat

theorem partialTraceB_kronecker {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState s) (ω : DensityState e) :
    partialTraceB_density (DensityState.kronecker ρ ω) = ρ := by
  exact OperationalSpace.Quantum.partialTraceRightDensity_prod ρ ω

theorem partialTraceA_kronecker {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState s) (ω : DensityState e) :
    partialTraceA_density (DensityState.kronecker ρ ω) = ω := by
  exact OperationalSpace.Quantum.partialTraceLeftDensity_prod ρ ω

/-- Kronecker product spectral witness for `A ⊗ₖ B`. -/
noncomputable def kroneckerSpectralWitness {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    {A : Matrix s s ℂ} {B : Matrix e e ℂ}
    (wA : SpectralWitness A) (wB : SpectralWitness B) :
    SpectralWitness (A ⊗ₖ B) where
  U := wA.U ⊗ₖ wB.U
  unitary := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, wA.unitary.1, wB.unitary.1,
        Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, wA.unitary.2, wB.unitary.2,
        Matrix.one_kronecker_one]
  eigs p := wA.eigs p.1 * wB.eigs p.2
  decomp := by
    have hdiag : Matrix.diagonal (fun p : s × e => ((wA.eigs p.1 * wB.eigs p.2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : s => (wA.eigs i : ℂ)) ⊗ₖ
          Matrix.diagonal (fun j : e => (wB.eigs j : ℂ)) := by
      simp only [Matrix.diagonal_kronecker_diagonal, Complex.ofReal_mul]
    rw [hdiag, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← wA.decomp, ← wB.decomp]

/-- Additivity of von Neumann entropy on product states: `S(ρ ⊗ ω) = S(ρ) + S(ω)`. -/
theorem vonNeumannEnt_kronecker {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState s) (ω : DensityState e) :
    vonNeumannEnt (DensityState.kronecker ρ ω) = vonNeumannEnt ρ + vonNeumannEnt ω := by
  let wρ := spectralWitnessOfHermitian ρ.isHermitian
  let wω := spectralWitnessOfHermitian ω.isHermitian
  let wK := kroneckerSpectralWitness wρ wω
  rw [vonNeumannEnt_spectral (DensityState.kronecker ρ ω) wK,
    vonNeumannEnt_spectral ρ wρ, vonNeumannEnt_spectral ω wω]
  have hsumρ : ∑ i : s, wρ.eigs i = 1 := densityState_eigs_sum_one ρ wρ
  have hsumω : ∑ j : e, wω.eigs j = 1 := densityState_eigs_sum_one ω wω
  have hprod : ∑ p : s × e, wK.eigs p * Real.log (wK.eigs p) =
      (∑ i : s, wρ.eigs i * Real.log (wρ.eigs i)) + (∑ j : e, wω.eigs j * Real.log (wω.eigs j)) := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ i : s, ∀ j : e,
        (wρ.eigs i * wω.eigs j) * Real.log (wρ.eigs i * wω.eigs j) =
          (wρ.eigs i * Real.log (wρ.eigs i)) * wω.eigs j +
            wρ.eigs i * (wω.eigs j * Real.log (wω.eigs j)) := by
      intro i j
      by_cases hi : wρ.eigs i = 0
      · simp [hi]
      · by_cases hj : wω.eigs j = 0
        · simp [hj]
        · rw [Real.log_mul hi hj]
          ring
    calc
      ∑ i : s, ∑ j : e, (wρ.eigs i * wω.eigs j) * Real.log (wρ.eigs i * wω.eigs j)
          = ∑ i : s, ∑ j : e,
              ((wρ.eigs i * Real.log (wρ.eigs i)) * wω.eigs j +
                wρ.eigs i * (wω.eigs j * Real.log (wω.eigs j))) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      _ = (∑ i : s, ∑ j : e, (wρ.eigs i * Real.log (wρ.eigs i)) * wω.eigs j) +
            (∑ i : s, ∑ j : e, wρ.eigs i * (wω.eigs j * Real.log (wω.eigs j))) := by
        simp_rw [Finset.sum_add_distrib]
      _ = (∑ i : s, (wρ.eigs i * Real.log (wρ.eigs i)) * (∑ j : e, wω.eigs j)) +
            ((∑ i : s, wρ.eigs i) * (∑ j : e, wω.eigs j * Real.log (wω.eigs j))) := by
        congr 1
        · refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i : s, wρ.eigs i * Real.log (wρ.eigs i)) +
            (∑ j : e, wω.eigs j * Real.log (wω.eigs j)) := by
        rw [hsumω, hsumρ, one_mul]
        simp
  change -(∑ p : s × e, wK.eigs p * Real.log (wK.eigs p)) = _
  rw [hprod]
  ring

/-- Appending an uncorrelated environment state `X ↦ X ⊗ₖ ω` as an explicit CPTP `KrausChannel`. -/
noncomputable def tensorPrepareChannel {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ω : DensityState e) : KrausChannel e s (s × e) where
  kraus k :=
    let w := spectralWitnessOfHermitian ω.isHermitian
    Matrix.of fun p i =>
      if p.1 = i then ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U p.2 k else 0
  tp := by
    let w := spectralWitnessOfHermitian ω.isHermitian
    ext i₁ i₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    have hinner : ∀ k : e,
        (∑ p : s × e,
          star (if p.1 = i₁ then ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U p.2 k else 0) *
          (if p.1 = i₂ then ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U p.2 k else 0)) =
        if i₁ = i₂ then (w.eigs k : ℂ) else 0 := by
      intro k
      rw [Fintype.sum_prod_type]
      by_cases h12 : i₁ = i₂
      · subst h12
        rw [if_pos rfl, Finset.sum_eq_single i₁]
        · have hsqrt : ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * ((Real.sqrt (w.eigs k) : ℝ) : ℂ) =
              (w.eigs k : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (w.eigs_nonneg ω.psd k)]
          have hcol : ∑ j : e, star (w.U j k) * w.U j k = 1 := by
            have hu := congrFun (congrFun w.unitary.1 k) k
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
          simp only
          calc
            ∑ j : e,
                star (((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U j k) *
                (((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U j k)
                = ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * ((Real.sqrt (w.eigs k) : ℝ) : ℂ) *
                    (∑ j : e, star (w.U j k) * w.U j k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by
                simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
                ring
            _ = (w.eigs k : ℂ) := by rw [hsqrt, hcol, mul_one]
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => by simp [hi]
        · intro hi; exact absurd (Finset.mem_univ i₁) hi
      · rw [if_neg h12]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases h1 : i = i₁
        · simp [h1, h12]
        · simp [h1]
    calc
      ∑ k : e, ∑ p : s × e,
          star (if p.1 = i₁ then ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U p.2 k else 0) *
          (if p.1 = i₂ then ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U p.2 k else 0)
          = ∑ k : e, if i₁ = i₂ then (w.eigs k : ℂ) else 0 :=
        Finset.sum_congr rfl fun k _ => hinner k
      _ = if i₁ = i₂ then 1 else 0 := by
        by_cases h12 : i₁ = i₂
        · simp only [h12, ↓reduceIte, ← Complex.ofReal_sum, densityState_eigs_sum_one ω w,
            Complex.ofReal_one]
        · simp [h12]

theorem tensorPrepareChannel_apply {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ω : DensityState e) (X : Matrix s s ℂ) :
    (tensorPrepareChannel (s := s) ω).apply X = X ⊗ₖ ω.mat := by
  let w := spectralWitnessOfHermitian ω.isHermitian
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [KrausChannel.apply, tensorPrepareChannel, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kronecker_apply]
  have hterm : ∀ k : e,
      (∑ a : s,
        (∑ b : s, (if i₁ = b then ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U j₁ k else 0) * X b a) *
        star (if i₂ = a then ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U j₂ k else 0)) =
      X i₁ i₂ * (w.U j₁ k * (w.eigs k : ℂ) * star (w.U j₂ k)) := by
    intro k
    rw [Finset.sum_eq_single i₂]
    · rw [Finset.sum_eq_single i₁]
      · have hsqrt : ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * ((Real.sqrt (w.eigs k) : ℝ) : ℂ) =
            (w.eigs k : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (w.eigs_nonneg ω.psd k)]
        simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
        calc
          ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U j₁ k * X i₁ i₂ *
              (((Real.sqrt (w.eigs k) : ℝ) : ℂ) * (starRingEnd ℂ) (w.U j₂ k))
              = X i₁ i₂ * (w.U j₁ k *
                  (((Real.sqrt (w.eigs k) : ℝ) : ℂ) * ((Real.sqrt (w.eigs k) : ℝ) : ℂ)) *
                  (starRingEnd ℂ) (w.U j₂ k)) := by ring
          _ = X i₁ i₂ * (w.U j₁ k * (w.eigs k : ℂ) * (starRingEnd ℂ) (w.U j₂ k)) := by rw [hsqrt]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · intro a _ ha; simp [Ne.symm ha]
    · intro hi; exact absurd (Finset.mem_univ i₂) hi
  calc
    ∑ k : e, ∑ a : s,
        (∑ b : s, (if i₁ = b then ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U j₁ k else 0) * X b a) *
        star (if i₂ = a then ((Real.sqrt (w.eigs k) : ℝ) : ℂ) * w.U j₂ k else 0)
        = ∑ k : e, X i₁ i₂ * (w.U j₁ k * (w.eigs k : ℂ) * star (w.U j₂ k)) :=
      Finset.sum_congr rfl fun k _ => hterm k
    _ = X i₁ i₂ * ∑ k : e, w.U j₁ k * (w.eigs k : ℂ) * star (w.U j₂ k) := (Finset.mul_sum _ _ _).symm
    _ = X i₁ i₂ * ω.mat j₁ j₂ := by
      congr 1
      have hd := congrFun (congrFun w.decomp j₁) j₂
      rw [hd]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

/-! ## Section 3: Universal Bipartite Support Domination & Logarithmic Factorization -/

theorem quadForm_eq_zero_iff_gram_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℂ} (v : n → ℂ) :
    (star v ⬝ᵥ ((Lᴴ * L) *ᵥ v)).re = 0 ↔ L *ᵥ v = 0 := by
  have hnorm : (star v ⬝ᵥ ((Lᴴ * L) *ᵥ v)).re = ∑ i : n, ‖(L *ᵥ v) i‖ ^ 2 := by
    have h1 : star v ⬝ᵥ ((Lᴴ * L) *ᵥ v) = star (L *ᵥ v) ⬝ᵥ (L *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, star_dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [h1, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (star ((L *ᵥ v) i) * (L *ᵥ v) i).re = _
    rw [mul_comm, ← complex_norm_sq_eq_mul_star, Complex.ofReal_re]
  rw [hnorm]
  constructor
  · intro h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖(L *ᵥ v) i‖).mp h
    funext i
    have hi := hall i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · intro h
    simp [h]

theorem sum_prod_quadForm_partialTraceB {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (M : Matrix (s × e) (s × e) ℂ) (u : s → ℂ) (U_E : Matrix e e ℂ) (hU : IsUnitary U_E) :
    ∑ j : e, star (fun p : s × e => u p.1 * U_E p.2 j) ⬝ᵥ
        (M *ᵥ (fun p : s × e => u p.1 * U_E p.2 j)) =
      star u ⬝ᵥ (partialTraceB M *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, partialTraceB, Matrix.of_apply, Pi.star_apply, star_mul]
  calc
    ∑ j : e, ∑ p : s × e, (star (U_E p.2 j) * star (u p.1)) *
        ∑ q : s × e, M p q * (u q.1 * U_E q.2 j)
        = ∑ i₁ : s, ∑ b₁ : e, ∑ i₂ : s, ∑ b₂ : e,
            star (u i₁) * M (i₁, b₁) (i₂, b₂) * u i₂ *
              (∑ j : e, U_E b₂ j * star (U_E b₁ j)) := by
      simp_rw [Fintype.sum_prod_type]
      calc
        ∑ j : e, ∑ i₁ : s, ∑ b₁ : e, (star (U_E b₁ j) * star (u i₁)) *
            ∑ i₂ : s, ∑ b₂ : e, M (i₁, b₁) (i₂, b₂) * (u i₂ * U_E b₂ j)
            = ∑ j : e, ∑ i₁ : s, ∑ b₁ : e, ∑ i₂ : s, ∑ b₂ : e,
                star (u i₁) * M (i₁, b₁) (i₂, b₂) * u i₂ * (U_E b₂ j * star (U_E b₁ j)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i₁ _ =>
            Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ => by ring
        _ = ∑ i₁ : s, ∑ j : e, ∑ b₁ : e, ∑ i₂ : s, ∑ b₂ : e,
              star (u i₁) * M (i₁, b₁) (i₂, b₂) * u i₂ * (U_E b₂ j * star (U_E b₁ j)) :=
          Finset.sum_comm
        _ = ∑ i₁ : s, ∑ b₁ : e, ∑ j : e, ∑ i₂ : s, ∑ b₂ : e,
              star (u i₁) * M (i₁, b₁) (i₂, b₂) * u i₂ * (U_E b₂ j * star (U_E b₁ j)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i₁ : s, ∑ b₁ : e, ∑ i₂ : s, ∑ j : e, ∑ b₂ : e,
              star (u i₁) * M (i₁, b₁) (i₂, b₂) * u i₂ * (U_E b₂ j * star (U_E b₁ j)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i₁ : s, ∑ b₁ : e, ∑ i₂ : s, ∑ b₂ : e, ∑ j : e,
              star (u i₁) * M (i₁, b₁) (i₂, b₂) * u i₂ * (U_E b₂ j * star (U_E b₁ j)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i₁ : s, ∑ b₁ : e, ∑ i₂ : s, ∑ b₂ : e,
              star (u i₁) * M (i₁, b₁) (i₂, b₂) * u i₂ *
                (∑ j : e, U_E b₂ j * star (U_E b₁ j)) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              (Finset.mul_sum _ _ _).symm
    _ = ∑ i₁ : s, ∑ b₁ : e, ∑ i₂ : s, star (u i₁) * M (i₁, b₁) (i₂, b₁) * u i₂ := by
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun i₂ _ => ?_
      have hrow : ∀ b₂ : e, (∑ j : e, U_E b₂ j * star (U_E b₁ j)) = if b₂ = b₁ then 1 else 0 := by
        intro b₂
        have hu := congrFun (congrFun hU.2 b₂) b₁
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      simp_rw [hrow]
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b₂ _ hb₂; simp [hb₂]
      · intro hb₁; exact absurd (Finset.mem_univ b₁) hb₁
    _ = ∑ i₁ : s, star (u i₁) * ∑ i₂ : s, (∑ b₁ : e, M (i₁, b₁) (i₂, b₁)) * u i₂ := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => by ring

theorem sum_prod_quadForm_partialTraceA {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (M : Matrix (s × e) (s × e) ℂ) (U_S : Matrix s s ℂ) (hU : IsUnitary U_S) (v : e → ℂ) :
    ∑ i : s, star (fun p : s × e => U_S p.1 i * v p.2) ⬝ᵥ
        (M *ᵥ (fun p : s × e => U_S p.1 i * v p.2)) =
      star v ⬝ᵥ (partialTraceA M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, partialTraceA, Matrix.of_apply, Pi.star_apply, star_mul]
  calc
    ∑ i : s, ∑ p : s × e, (star (v p.2) * star (U_S p.1 i)) *
        ∑ q : s × e, M p q * (U_S q.1 i * v q.2)
        = ∑ a₁ : s, ∑ j₁ : e, ∑ a₂ : s, ∑ j₂ : e,
            star (v j₁) * M (a₁, j₁) (a₂, j₂) * v j₂ *
              (∑ i : s, U_S a₂ i * star (U_S a₁ i)) := by
      simp_rw [Fintype.sum_prod_type]
      calc
        ∑ i : s, ∑ a₁ : s, ∑ j₁ : e, (star (v j₁) * star (U_S a₁ i)) *
            ∑ a₂ : s, ∑ j₂ : e, M (a₁, j₁) (a₂, j₂) * (U_S a₂ i * v j₂)
            = ∑ i : s, ∑ a₁ : s, ∑ j₁ : e, ∑ a₂ : s, ∑ j₂ : e,
                star (v j₁) * M (a₁, j₁) (a₂, j₂) * v j₂ * (U_S a₂ i * star (U_S a₁ i)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a₁ _ =>
            Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ => by ring
        _ = ∑ a₁ : s, ∑ i : s, ∑ j₁ : e, ∑ a₂ : s, ∑ j₂ : e,
              star (v j₁) * M (a₁, j₁) (a₂, j₂) * v j₂ * (U_S a₂ i * star (U_S a₁ i)) :=
          Finset.sum_comm
        _ = ∑ a₁ : s, ∑ j₁ : e, ∑ i : s, ∑ a₂ : s, ∑ j₂ : e,
              star (v j₁) * M (a₁, j₁) (a₂, j₂) * v j₂ * (U_S a₂ i * star (U_S a₁ i)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₁ : s, ∑ j₁ : e, ∑ a₂ : s, ∑ i : s, ∑ j₂ : e,
              star (v j₁) * M (a₁, j₁) (a₂, j₂) * v j₂ * (U_S a₂ i * star (U_S a₁ i)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₁ : s, ∑ j₁ : e, ∑ a₂ : s, ∑ j₂ : e, ∑ i : s,
              star (v j₁) * M (a₁, j₁) (a₂, j₂) * v j₂ * (U_S a₂ i * star (U_S a₁ i)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₁ : s, ∑ j₁ : e, ∑ a₂ : s, ∑ j₂ : e,
              star (v j₁) * M (a₁, j₁) (a₂, j₂) * v j₂ *
                (∑ i : s, U_S a₂ i * star (U_S a₁ i)) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              (Finset.mul_sum _ _ _).symm
    _ = ∑ a₁ : s, ∑ j₁ : e, ∑ j₂ : e, star (v j₁) * M (a₁, j₁) (a₁, j₂) * v j₂ := by
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun j₁ _ => ?_
      have hrow : ∀ a₂ : s, (∑ i : s, U_S a₂ i * star (U_S a₁ i)) = if a₂ = a₁ then 1 else 0 := by
        intro a₂
        have hu := congrFun (congrFun hU.2 a₂) a₁
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      simp_rw [hrow]
      rw [Finset.sum_eq_single a₁]
      · refine Finset.sum_congr rfl fun j₂ _ => by simp
      · intro a₂ _ ha₂; refine Finset.sum_eq_zero fun j₂ _ => by simp [ha₂]
      · intro ha₁; exact absurd (Finset.mem_univ a₁) ha₁
    _ = ∑ j₁ : e, star (v j₁) * ∑ j₂ : e, (∑ a₁ : s, M (a₁, j₁) (a₁, j₂)) * v j₂ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => by ring

/-- **Universal Bipartite Support Domination (`bipartite_supportLe_kronecker`):**
Whenever the two marginals of a bipartite density state `ρ` are support-dominated by `σS` and `σE`,
the joint state `ρ` is support-dominated by `σS ⊗ₖ σE` (holding even for singular/pure states). -/
theorem bipartite_supportLe_kronecker {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)) (σS : DensityState s) (σE : DensityState e)
    (hS : SupportLe (partialTraceB_density ρ).mat σS.mat)
    (hE : SupportLe (partialTraceA_density ρ).mat σE.mat) :
    SupportLe ρ.mat (DensityState.kronecker σS σE).mat := by
  obtain ⟨B, hB⟩ := ρ.psd.exists_gram
  let L := Bᴴ
  have hL : ρ.mat = Lᴴ * L := by simpa [L] using hB
  let wS := spectralWitnessOfHermitian σS.isHermitian
  let wE := spectralWitnessOfHermitian σE.isHermitian
  let wK := kroneckerSpectralWitness wS wE
  intro v hv
  have hdiag_sum :
      (star v ⬝ᵥ ((DensityState.kronecker σS σE).mat *ᵥ v)).re =
        ∑ p : s × e, ‖(wK.Uᴴ *ᵥ v) p‖ ^ 2 * (wS.eigs p.1 * wE.eigs p.2) := by
    have hq := quadForm_conj_right wK.U (Matrix.diagonal fun p => (wK.eigs p : ℂ)) v
    rw [← wK.decomp] at hq
    change (star v ⬝ᵥ ((σS.mat ⊗ₖ σE.mat) *ᵥ v)).re = _
    rw [hq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.mulVec_diagonal, Pi.star_apply, wK, kroneckerSpectralWitness]
    have hmul : star (((wS.U ⊗ₖ wE.U)ᴴ *ᵥ v) p) *
        (((wS.eigs p.1 * wE.eigs p.2 : ℝ) : ℂ) * ((wS.U ⊗ₖ wE.U)ᴴ *ᵥ v) p) =
        (((‖((wS.U ⊗ₖ wE.U)ᴴ *ᵥ v) p‖ ^ 2 * (wS.eigs p.1 * wE.eigs p.2) : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_mul, complex_norm_sq_eq_mul_star]
      ring
    rw [hmul, Complex.ofReal_re]
  rw [hdiag_sum] at hv
  have hterm_zero : ∀ p ∈ Finset.univ,
      ‖(wK.Uᴴ *ᵥ v) p‖ ^ 2 * (wS.eigs p.1 * wE.eigs p.2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (wS.eigs_nonneg σS.psd p.1)
        (wE.eigs_nonneg σE.psd p.2))).mp hv
  -- Decompose `v = wK.U *ᵥ (wK.Uᴴ *ᵥ v) = ∑ p, c_p • basis_p`
  let c : s × e → ℂ := wK.Uᴴ *ᵥ v
  let basis : s × e → (s × e → ℂ) := fun p q => wS.U q.1 p.1 * wE.U q.2 p.2
  have hv_expand : v = ∑ p : s × e, c p • basis p := by
    have h1 : v = wK.U *ᵥ c := by
      simp only [c, Matrix.mulVec_mulVec, wK.unitary.2, Matrix.one_mulVec]
    funext q
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      basis]
    change (∑ p : s × e, (wS.U q.1 p.1 * wE.U q.2 p.2) * c p) = _
    refine Finset.sum_congr rfl fun p _ => by ring
  -- Show `L *ᵥ (c p • basis p) = 0` for every `p`
  have hLp : ∀ p : s × e, c p • (L *ᵥ basis p) = 0 := by
    intro p
    have hp := hterm_zero p (Finset.mem_univ p)
    rcases mul_eq_zero.mp hp with hc0 | heig0
    · have hcz : c p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)
      simp [hcz]
    · suffices hLb : L *ᵥ basis p = 0 by simp [hLb]
      apply (quadForm_eq_zero_iff_gram_mulVec_zero (basis p)).mp
      rw [← hL]
      rcases mul_eq_zero.mp heig0 with hS0 | hE0
      · -- `wS.eigs p.1 = 0`, so `σS` vanishes on `col p.1 wS.U`, hence `partialTraceB ρ` vanishes there
        let u : s → ℂ := fun a => wS.U a p.1
        have hσS_zero : (star u ⬝ᵥ (σS.mat *ᵥ u)).re = 0 := by
          have hq := quadForm_conj_right wS.U (Matrix.diagonal fun i => (wS.eigs i : ℂ)) u
          rw [← wS.decomp] at hq
          have hu_std : wS.Uᴴ *ᵥ u = Pi.single p.1 (1 : ℂ) := by
            funext i
            have hu' := congrFun (congrFun wS.unitary.1 i) p.1
            simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, u,
              Pi.single_apply, eq_comm] using hu'
          rw [hq, hu_std]
          simp [dotProduct, Matrix.mulVec_single, Pi.single_apply, hS0]
        have htrB_zero : (star u ⬝ᵥ ((partialTraceB_density ρ).mat *ᵥ u)).re = 0 := hS u hσS_zero
        have hsum_eq := congrArg Complex.re (sum_prod_quadForm_partialTraceB ρ.mat u wE.U wE.unitary)
        rw [Complex.re_sum] at hsum_eq
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          ρ.psd.2 (fun q => u q.1 * wE.U q.2 j)).mp (hsum_eq.trans htrB_zero)
        exact hall p.2 (Finset.mem_univ p.2)
      · -- `wE.eigs p.2 = 0`, so `σE` vanishes on `col p.2 wE.U`, hence `partialTraceA ρ` vanishes there
        let uE : e → ℂ := fun b => wE.U b p.2
        have hσE_zero : (star uE ⬝ᵥ (σE.mat *ᵥ uE)).re = 0 := by
          have hq := quadForm_conj_right wE.U (Matrix.diagonal fun j => (wE.eigs j : ℂ)) uE
          rw [← wE.decomp] at hq
          have hu_std : wE.Uᴴ *ᵥ uE = Pi.single p.2 (1 : ℂ) := by
            funext j
            have hu' := congrFun (congrFun wE.unitary.1 j) p.2
            simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, uE,
              Pi.single_apply, eq_comm] using hu'
          rw [hq, hu_std]
          simp [dotProduct, Matrix.mulVec_single, Pi.single_apply, hE0]
        have htrA_zero : (star uE ⬝ᵥ ((partialTraceA_density ρ).mat *ᵥ uE)).re = 0 := hE uE hσE_zero
        have hsum_eq := congrArg Complex.re (sum_prod_quadForm_partialTraceA ρ.mat wS.U wS.unitary uE)
        rw [Complex.re_sum] at hsum_eq
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          ρ.psd.2 (fun q => wS.U q.1 i * uE q.2)).mp (hsum_eq.trans htrA_zero)
        exact hall p.1 (Finset.mem_univ p.1)
  rw [hL, quadForm_eq_zero_iff_gram_mulVec_zero, hv_expand, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Matrix.mulVec_smul]
  exact hLp p

theorem bipartite_supportLe_marginals {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)) :
    SupportLe ρ.mat
      (DensityState.kronecker (partialTraceB_density ρ) (partialTraceA_density ρ)).mat :=
  bipartite_supportLe_kronecker ρ (partialTraceB_density ρ) (partialTraceA_density ρ)
    (supportLe_self _) (supportLe_self _)

/-- **Master Logarithmic Factorization (`trace_mul_matLog_kronecker`):**
For any bipartite density state `ρ` whose marginals are support-dominated by `σS` and `σE`,
`Re Tr(ρ log(σS ⊗ σE)) = Re Tr(ρ_S log σS) + Re Tr(ρ_E log σE)`. -/
theorem trace_mul_matLog_kronecker {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)) (σS : DensityState s) (σE : DensityState e)
    (hS : SupportLe (partialTraceB_density ρ).mat σS.mat)
    (hE : SupportLe (partialTraceA_density ρ).mat σE.mat) :
    (ρ.mat * matLog (DensityState.kronecker σS σE).isHermitian).trace.re =
      ((partialTraceB_density ρ).mat * matLog σS.isHermitian).trace.re +
        ((partialTraceA_density ρ).mat * matLog σE.isHermitian).trace.re := by
  let wρ := spectralWitnessOfHermitian ρ.isHermitian
  let wS := spectralWitnessOfHermitian σS.isHermitian
  let wE := spectralWitnessOfHermitian σE.isHermitian
  let wK := kroneckerSpectralWitness wS wE
  have hsupp : SupportLe ρ.mat (DensityState.kronecker σS σE).mat :=
    bipartite_supportLe_kronecker ρ σS σE hS hE
  -- Evaluate LHS using wK
  have hLHS : (ρ.mat * matLog (DensityState.kronecker σS σE).isHermitian).trace.re =
      ∑ a : s × e, ∑ b : s × e, ‖(wρ.Uᴴ * wK.U) a b‖ ^ 2 *
        (wρ.eigs a * Real.log (wS.eigs b.1 * wE.eigs b.2)) := by
    change (ρ.mat * matFunc (DensityState.kronecker σS σE).isHermitian Real.log).trace.re = _
    have eqLog : matFunc (DensityState.kronecker σS σE).isHermitian Real.log = wK.funcApply Real.log :=
      matFunc_eq_spectralWitness _ wK Real.log
    rw [eqLog]
    exact trace_spectral_funcApply_re wρ wK Real.log
  -- Express `(matLog σS) ⊗ₖ 1` and `1 ⊗ₖ (matLog σE)` in the same `wK` basis
  have hlogS_kron : (matLog σS.isHermitian) ⊗ₖ (1 : Matrix e e ℂ) =
      wK.U * Matrix.diagonal (fun b : s × e => (Real.log (wS.eigs b.1) : ℂ)) * wK.Uᴴ := by
    have hdiag : Matrix.diagonal (fun b : s × e => (Real.log (wS.eigs b.1) : ℂ)) =
        Matrix.diagonal (fun i : s => (Real.log (wS.eigs i) : ℂ)) ⊗ₖ (1 : Matrix e e ℂ) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
      · subst hi; subst hj; simp
      · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h => hj (congrArg Prod.snd h)
        simp [hne, hj]
      · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h => hi (congrArg Prod.fst h)
        simp [hne, hi]
      · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h => hi (congrArg Prod.fst h)
        simp [hne, hi]
    change (matFunc σS.isHermitian Real.log) ⊗ₖ (1 : Matrix e e ℂ) = _
    rw [matFunc_eq_spectralWitness _ wS Real.log, SpectralWitness.funcApply, hdiag,
      show wK.U = wS.U ⊗ₖ wE.U from rfl, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, wE.unitary.2]
  have hlogE_kron : (1 : Matrix s s ℂ) ⊗ₖ (matLog σE.isHermitian) =
      wK.U * Matrix.diagonal (fun b : s × e => (Real.log (wE.eigs b.2) : ℂ)) * wK.Uᴴ := by
    have hdiag : Matrix.diagonal (fun b : s × e => (Real.log (wE.eigs b.2) : ℂ)) =
        (1 : Matrix s s ℂ) ⊗ₖ Matrix.diagonal (fun j : e => (Real.log (wE.eigs j) : ℂ)) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
      · subst hi; subst hj; simp
      · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h => hj (congrArg Prod.snd h)
        simp [hne, hj]
      · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h => hi (congrArg Prod.fst h)
        simp [hne, hi]
      · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h => hi (congrArg Prod.fst h)
        simp [hne, hi]
    change (1 : Matrix s s ℂ) ⊗ₖ (matFunc σE.isHermitian Real.log) = _
    rw [matFunc_eq_spectralWitness _ wE Real.log, SpectralWitness.funcApply, hdiag,
      show wK.U = wS.U ⊗ₖ wE.U from rfl, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, wS.unitary.2]
  -- Evaluate the two RHS trace terms in the `wK` basis via `trace_kronecker_left/right`
  have hRHS_S : ((partialTraceB_density ρ).mat * matLog σS.isHermitian).trace.re =
      ∑ a : s × e, ∑ b : s × e, ‖(wρ.Uᴴ * wK.U) a b‖ ^ 2 *
        (wρ.eigs a * Real.log (wS.eigs b.1)) := by
    have h1 : ((partialTraceB_density ρ).mat * matLog σS.isHermitian).trace =
        (ρ.mat * ((matLog σS.isHermitian) ⊗ₖ (1 : Matrix e e ℂ))).trace := by
      change (partialTraceB ρ.mat * _).trace = _
      rw [Matrix.trace_mul_comm (partialTraceB ρ.mat),
        ← trace_kronecker_left (matLog σS.isHermitian) ρ.mat, Matrix.trace_mul_comm]
    rw [h1, hlogS_kron]
    let gS : Matrix (s × e) (s × e) ℂ :=
      wK.U * Matrix.diagonal (fun b : s × e => (Real.log (wS.eigs b.1) : ℂ)) * wK.Uᴴ
    let wgS : SpectralWitness gS :=
      { U := wK.U, unitary := wK.unitary, eigs := fun b => Real.log (wS.eigs b.1), decomp := rfl }
    have htr := trace_spectral_funcApply_re wρ wgS id
    simpa [gS, wgS, SpectralWitness.funcApply_id] using htr
  have hRHS_E : ((partialTraceA_density ρ).mat * matLog σE.isHermitian).trace.re =
      ∑ a : s × e, ∑ b : s × e, ‖(wρ.Uᴴ * wK.U) a b‖ ^ 2 *
        (wρ.eigs a * Real.log (wE.eigs b.2)) := by
    have h1 : ((partialTraceA_density ρ).mat * matLog σE.isHermitian).trace =
        (ρ.mat * ((1 : Matrix s s ℂ) ⊗ₖ (matLog σE.isHermitian))).trace := by
      change (partialTraceA ρ.mat * _).trace = _
      rw [Matrix.trace_mul_comm (partialTraceA ρ.mat),
        ← trace_kronecker_right (matLog σE.isHermitian) ρ.mat, Matrix.trace_mul_comm]
    rw [h1, hlogE_kron]
    let gE : Matrix (s × e) (s × e) ℂ :=
      wK.U * Matrix.diagonal (fun b : s × e => (Real.log (wE.eigs b.2) : ℂ)) * wK.Uᴴ
    let wgE : SpectralWitness gE :=
      { U := wK.U, unitary := wK.unitary, eigs := fun b => Real.log (wE.eigs b.2), decomp := rfl }
    have htr := trace_spectral_funcApply_re wρ wgE id
    simpa [gE, wgE, SpectralWitness.funcApply_id] using htr
  rw [hLHS, hRHS_S, hRHS_E, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hW : (wρ.Uᴴ * wK.U) a b = 0
  · simp [hW]
  · by_cases ha : 0 < wρ.eigs a
    · have hb_pos : 0 < wS.eigs b.1 * wE.eigs b.2 :=
        eig_pos_of_overlap ρ.psd (DensityState.kronecker σS σE).psd hsupp wρ wK ha hW
      have hS_ne : wS.eigs b.1 ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hb_pos; exact lt_irrefl 0 hb_pos
      have hE_ne : wE.eigs b.2 ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hb_pos; exact lt_irrefl 0 hb_pos
      rw [Real.log_mul hS_ne hE_ne]
      ring
    · have ha0 : wρ.eigs a = 0 := le_antisymm (not_lt.mp ha) (wρ.eigs_nonneg ρ.psd a)
      simp [ha0]

/-- Quantum mutual information `I(S : E) := D(ρ_{SE} ‖ ρ_S ⊗ ρ_E)`. -/
noncomputable def quantumMutualInfo {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)) : ℝ :=
  umegakiRelEnt ρ (DensityState.kronecker (partialTraceB_density ρ) (partialTraceA_density ρ))

theorem quantumMutualInfo_eq_entropies {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)) :
    quantumMutualInfo ρ =
      vonNeumannEnt (partialTraceB_density ρ) + vonNeumannEnt (partialTraceA_density ρ) -
        vonNeumannEnt ρ := by
  unfold quantumMutualInfo
  rw [umegakiRelEnt_eq_neg_vonNeumannEnt_sub,
    trace_mul_matLog_kronecker ρ (partialTraceB_density ρ) (partialTraceA_density ρ)
      (supportLe_self _) (supportLe_self _)]
  unfold vonNeumannEnt
  ring

theorem quantumMutualInfo_nonneg {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)) : 0 ≤ quantumMutualInfo ρ :=
  umegakiRelEnt_nonneg ρ _ (bipartite_supportLe_marginals ρ)

/-- **Quantum Subadditivity (`vonNeumannEnt_subadditive`):**
`S(ρ_{SE}) ≤ S(ρ_S) + S(ρ_E)` for every finite-dimensional bipartite density state. -/
theorem vonNeumannEnt_subadditive {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)) :
    vonNeumannEnt ρ ≤
      vonNeumannEnt (partialTraceB_density ρ) + vonNeumannEnt (partialTraceA_density ρ) := by
  have h := quantumMutualInfo_nonneg ρ
  rw [quantumMutualInfo_eq_entropies] at h
  linarith

/-- Tensor stability of Umegaki relative entropy: `D(ρ ⊗ ω ‖ σ ⊗ ω) = D(ρ ‖ σ)`. -/
theorem umegakiRelEnt_kronecker_right {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ σ : DensityState s) (ω : DensityState e) (hsupp : SupportLe ρ.mat σ.mat) :
    umegakiRelEnt (DensityState.kronecker ρ ω) (DensityState.kronecker σ ω) =
      umegakiRelEnt ρ σ := by
  rw [umegakiRelEnt_eq_neg_vonNeumannEnt_sub, vonNeumannEnt_kronecker,
    trace_mul_matLog_kronecker (DensityState.kronecker ρ ω) σ ω
      (by simpa [partialTraceB_kronecker] using hsupp)
      (by simpa [partialTraceA_kronecker] using supportLe_self ω.mat),
    partialTraceB_kronecker, partialTraceA_kronecker, umegakiRelEnt_eq_neg_vonNeumannEnt_sub]
  unfold vonNeumannEnt
  ring

/-- **Bipartite Product-Reference Decomposition (`bipartite_relEnt_product_ref_decomp`):**
`D(ρ_{SE} ‖ ρ_S ⊗ ω_E) = I(S : E) + D(ρ_E ‖ ω_E)`. -/
theorem bipartite_relEnt_product_ref_decomp {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)) (ω : DensityState e)
    (hE : SupportLe (partialTraceA_density ρ).mat ω.mat) :
    umegakiRelEnt ρ (DensityState.kronecker (partialTraceB_density ρ) ω) =
      quantumMutualInfo ρ + umegakiRelEnt (partialTraceA_density ρ) ω := by
  rw [umegakiRelEnt_eq_neg_vonNeumannEnt_sub,
    trace_mul_matLog_kronecker ρ (partialTraceB_density ρ) ω (supportLe_self _) hE,
    quantumMutualInfo_eq_entropies, umegakiRelEnt_eq_neg_vonNeumannEnt_sub]
  unfold vonNeumannEnt
  ring

/-! ## Section 4: Global Reversibility vs. Emergent Local Arrow of Time & Exact Reeb–Wolf Identity -/

/-- Induced local Stinespring channel `Φ_{U,ω}(ρ_S) = Tr_E(U (ρ_S ⊗ ω) Uᴴ)` as a CPTP `KrausChannel`. -/
noncomputable def stinespringLocalChannel {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : Uᴴ * U = 1) (ω : DensityState e) :
    KrausChannel (e × (Fin 1 × e)) s s :=
  (partialTraceRight (s := s) (e := e)).comp
    ((unitaryKrausChannel U hU).comp (tensorPrepareChannel (s := s) ω))

theorem stinespringLocalChannel_apply {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : Uᴴ * U = 1) (ω : DensityState e) (X : Matrix s s ℂ) :
    (stinespringLocalChannel U hU ω).apply X =
      partialTraceB (U * (X ⊗ₖ ω.mat) * Uᴴ) := by
  rw [stinespringLocalChannel, KrausChannel.comp_apply, KrausChannel.comp_apply,
    tensorPrepareChannel_apply, unitaryKrausChannel_apply_eq,
    partialTraceRight_apply_eq_partialTraceB]

theorem stinespringLocalChannel_applyDensity {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : Uᴴ * U = 1) (ω : DensityState e) (ρ : DensityState s) :
    (stinespringLocalChannel U hU ω).applyDensity ρ =
      partialTraceB_density ((unitaryKrausChannel U hU).applyDensity (DensityState.kronecker ρ ω)) := by
  apply DensityState.ext
  change (stinespringLocalChannel U hU ω).apply ρ.mat = partialTraceB ((unitaryKrausChannel U hU).apply _)
  rw [unitaryKrausChannel_apply_eq, stinespringLocalChannel_apply]
  rfl

/-- **Global Reversibility vs. Emergent Local Arrow of Time (`global_reversible_vs_local_arrow`):**
On the SAME unitary composite evolution `U` starting from uncorrelated environment `ω`:
1. Globally, `umegakiRelEnt` and `traceDist` are conserved identically (no global arrow);
2. Locally on subsystem `S`, both `umegakiRelEnt` and `traceDist` contract monotonically. -/
theorem global_reversible_vs_local_arrow {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρ σ : DensityState s) (ω : DensityState e) (hsupp : SupportLe ρ.mat σ.mat) :
    let ρGlobal := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
    let σGlobal := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker σ ω)
    let Φ := stinespringLocalChannel U hU.1 ω
    umegakiRelEnt ρGlobal σGlobal = umegakiRelEnt ρ σ ∧
    traceDist ρGlobal σGlobal = traceDist (DensityState.kronecker ρ ω) (DensityState.kronecker σ ω) ∧
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ ∧
    traceDist (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ traceDist ρ σ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have channels (X : DensityState (s × e)) : (unitaryKrausChannel U hU.1).applyDensity X =
        (QuantumOperatorLayer.unitaryChannel U hU).applyDensity X := by
      apply DensityState.ext
      simp [KrausChannel.applyDensity, KrausChannel.apply, unitaryKrausChannel,
        QuantumOperatorLayer.unitaryChannel]
    rw [channels, channels, umegakiRelEnt_unitary_invariant]
    exact umegakiRelEnt_kronecker_right ρ σ ω hsupp
  · exact (unitary_preserves_baseDist U hU
      (DensityState.kronecker ρ ω) (DensityState.kronecker σ ω)).2
  · exact umegakiRelEnt_dpi_kraus (stinespringLocalChannel U hU.1 ω) ρ σ hsupp
  · exact l3_kraus_traceDist_dpi_via_baseNorm (stinespringLocalChannel U hU.1 ω) ρ σ

/-- Environment entropy flow `Re Tr((ρ'_E - ω_E) (- log ω_E))` (equals `β Δ⟨H_E⟩` for Gibbs `ω_E`). -/
noncomputable def bathEntropyFlow {e : Type*} [Fintype e] [DecidableEq e]
    (ρ'E ω : DensityState e) : ℝ :=
  ((ρ'E.mat - ω.mat) * (-matLog ω.isHermitian)).trace.re

/-- Total local entropy production `Σ := ΔS_S + bathEntropyFlow(ρ'_E, ω_E)`. -/
noncomputable def localEntropyProduction {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρS ρ'S : DensityState s) (ρ'E ω : DensityState e) : ℝ :=
  (vonNeumannEnt ρ'S - vonNeumannEnt ρS) + bathEntropyFlow ρ'E ω

/-- **Exact Quantum Entropy Production Identity (Reeb–Wolf 2014 / ELV 2010):**
For ANY finite-dimensional unitary `U` evolving an initially uncorrelated state `ρS ⊗ ω`
(with `SupportLe ρ'E ω`, automatic when `IsPosDef ω.mat`), the emergent local entropy production
equals the discarded bipartite relative entropy `D(ρ' ‖ ρ'_S ⊗ ω)` and decomposes identically into
non-negative system–environment mutual information plus environment displacement:
`Σ = D(ρ' ‖ ρ'_S ⊗ ω) = I(S':E') + D(ρ'_E ‖ ω) ≥ 0`. -/
theorem exact_quantum_entropy_production {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρS : DensityState s) (ω : DensityState e)
    (hE : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω))).mat ω.mat) :
    let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    localEntropyProduction ρS ρ'S ρ'E ω = umegakiRelEnt ρ' (DensityState.kronecker ρ'S ω) ∧
    localEntropyProduction ρS ρ'S ρ'E ω = quantumMutualInfo ρ' + umegakiRelEnt ρ'E ω ∧
    0 ≤ localEntropyProduction ρS ρ'S ρ'E ω := by
  dsimp only
  let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω)
  let ρ'S := partialTraceB_density ρ'
  let ρ'E := partialTraceA_density ρ'
  have hS_global : vonNeumannEnt ρ' = vonNeumannEnt ρS + vonNeumannEnt ω := by
    rw [vonNeumannEnt_unitary_invariant U hU (DensityState.kronecker ρS ω), vonNeumannEnt_kronecker]
  have hbath : bathEntropyFlow ρ'E ω =
      -(ρ'E.mat * matLog ω.isHermitian).trace.re - vonNeumannEnt ω := by
    unfold bathEntropyFlow vonNeumannEnt
    have hmul : (ρ'E.mat - ω.mat) * (-matLog ω.isHermitian) =
        -(ρ'E.mat * matLog ω.isHermitian) + (ω.mat * matLog ω.isHermitian) := by
      rw [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_neg]
      abel
    rw [hmul, Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re]
    ring
  have hEq1 : localEntropyProduction ρS ρ'S ρ'E ω =
      umegakiRelEnt ρ' (DensityState.kronecker ρ'S ω) := by
    rw [localEntropyProduction, hbath, umegakiRelEnt_eq_neg_vonNeumannEnt_sub, hS_global,
      trace_mul_matLog_kronecker ρ' ρ'S ω (supportLe_self _) hE]
    unfold vonNeumannEnt
    ring
  have hEq2 : localEntropyProduction ρS ρ'S ρ'E ω =
      quantumMutualInfo ρ' + umegakiRelEnt ρ'E ω :=
    hEq1.trans (bipartite_relEnt_product_ref_decomp ρ' ω hE)
  have hNonneg : 0 ≤ localEntropyProduction ρS ρ'S ρ'E ω := by
    rw [hEq1]
    exact umegakiRelEnt_nonneg ρ' (DensityState.kronecker ρ'S ω)
      (bipartite_supportLe_kronecker ρ' ρ'S ω (supportLe_self _) hE)
  exact ⟨hEq1, hEq2, hNonneg⟩

/-- Exact thermodynamic reversibility criterion: `Σ = 0` iff the evolved global state remains
uncorrelated with an unchanged environment (`ρ' = ρ'_S ⊗ ω`). -/
theorem exact_quantum_entropy_production_eq_zero_iff {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρS : DensityState s) (ω : DensityState e)
    (hE : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω))).mat ω.mat) :
    let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    localEntropyProduction ρS ρ'S ρ'E ω = 0 ↔ ρ' = DensityState.kronecker ρ'S ω := by
  dsimp only
  let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω)
  let ρ'S := partialTraceB_density ρ'
  let ρ'E := partialTraceA_density ρ'
  rw [(exact_quantum_entropy_production U hU ρS ω hE).1]
  exact umegakiRelEnt_eq_zero_iff ρ' (DensityState.kronecker ρ'S ω)
    (bipartite_supportLe_kronecker ρ' ρ'S ω (supportLe_self _) hE)

/-- Partition function `Z(H, β) = ∑ j, exp(-β E_j)` of a finite-dimensional Hermitian Hamiltonian. -/
noncomputable def gibbsPartition {e : Type*} [Fintype e] [DecidableEq e]
    (H : Matrix e e ℂ) (hH : IsHermitian H) (β : ℝ) : ℝ :=
  ∑ j : e, Real.exp (-β * (spectralWitnessOfHermitian hH).eigs j)

theorem gibbsPartition_pos {e : Type*} [Fintype e] [DecidableEq e] [Nonempty e]
    (H : Matrix e e ℂ) (hH : IsHermitian H) (β : ℝ) :
    0 < gibbsPartition H hH β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Thermal Gibbs density state `ω_β = exp(-β H) / Z` on any nonempty finite Hilbert space. -/
noncomputable def gibbsState {e : Type*} [Fintype e] [DecidableEq e] [Nonempty e]
    (H : Matrix e e ℂ) (hH : IsHermitian H) (β : ℝ) : DensityState e where
  mat := (spectralWitnessOfHermitian hH).funcApply
    (fun E => Real.exp (-β * E) / gibbsPartition H hH β)
  psd := (spectralWitnessOfHermitian hH).funcApply_psd fun _ =>
    div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (gibbsPartition_pos H hH β))
  trace_one := by
    rw [(spectralWitnessOfHermitian hH).trace_funcApply, ← Complex.ofReal_sum]
    have hZ : gibbsPartition H hH β ≠ 0 := ne_of_gt (gibbsPartition_pos H hH β)
    have hsum : ∑ j : e, Real.exp (-β * (spectralWitnessOfHermitian hH).eigs j) /
        gibbsPartition H hH β = 1 := by
      rw [← Finset.sum_div]
      exact div_self hZ
    rw [hsum, Complex.ofReal_one]

theorem gibbsState_isPosDef {e : Type*} [Fintype e] [DecidableEq e] [Nonempty e]
    (H : Matrix e e ℂ) (hH : IsHermitian H) (β : ℝ) :
    IsPosDef (gibbsState H hH β).mat :=
  (spectralWitnessOfHermitian hH).funcApply_posDef (f := fun E => Real.exp (-β * E) / gibbsPartition H hH β) fun _ =>
    div_pos (Real.exp_pos _) (gibbsPartition_pos H hH β)

theorem neg_matLog_gibbsState {e : Type*} [Fintype e] [DecidableEq e] [Nonempty e]
    (H : Matrix e e ℂ) (hH : IsHermitian H) (β : ℝ) :
    -matLog (gibbsState H hH β).isHermitian =
      (β : ℂ) • H + ((Real.log (gibbsPartition H hH β) : ℝ) : ℂ) • (1 : Matrix e e ℂ) := by
  let wH := spectralWitnessOfHermitian hH
  let Z := gibbsPartition H hH β
  let wG : SpectralWitness (gibbsState H hH β).mat :=
    { U := wH.U, unitary := wH.unitary,
      eigs := fun j => Real.exp (-β * wH.eigs j) / Z, decomp := rfl }
  change -(matFunc (gibbsState H hH β).isHermitian Real.log) = _
  rw [matFunc_eq_spectralWitness _ wG Real.log]
  have hlog : ∀ j : e, -Real.log (Real.exp (-β * wH.eigs j) / Z) =
      β * wH.eigs j + Real.log Z := by
    intro j
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (gibbsPartition_pos H hH β)),
      Real.log_exp]
    ring
  have hdiag : -Matrix.diagonal (fun j : e => (Real.log (wG.eigs j) : ℂ)) =
      (β : ℂ) • Matrix.diagonal (fun j : e => (wH.eigs j : ℂ)) +
        ((Real.log Z : ℝ) : ℂ) • (1 : Matrix e e ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_add]
      exact congrArg Complex.ofReal (hlog i)
    · simp [hij]
  calc
    -(wG.funcApply Real.log)
        = wH.U * (-Matrix.diagonal (fun j : e => (Real.log (wG.eigs j) : ℂ))) * wH.Uᴴ := by
      rw [mul_neg, neg_mul]
      rfl
    _ = wH.U * ((β : ℂ) • Matrix.diagonal (fun j : e => (wH.eigs j : ℂ)) +
          ((Real.log Z : ℝ) : ℂ) • (1 : Matrix e e ℂ)) * wH.Uᴴ := by rw [hdiag]
    _ = (β : ℂ) • (wH.U * Matrix.diagonal (fun j : e => (wH.eigs j : ℂ)) * wH.Uᴴ) +
          ((Real.log Z : ℝ) : ℂ) • (wH.U * (1 : Matrix e e ℂ) * wH.Uᴴ) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = (β : ℂ) • H + ((Real.log Z : ℝ) : ℂ) • (1 : Matrix e e ℂ) := by
      rw [← wH.decomp, Matrix.mul_one, wH.unitary.2]

/-- **Exact Thermal Quantum Landauer Bound (`quantum_landauer_thermal_bound`):**
When the initially uncorrelated environment is a thermal Gibbs bath `ω_β = exp(-β H) / Z`,
the heat exported to the bath `ΔQ_E = ⟨H⟩_{ρ'_E} - ⟨H⟩_{ω_β}` satisfies the exact equality
`β ΔQ_E = (S(ρ_S) - S(ρ'_S)) + I(S':E') + D(ρ'_E ‖ ω_β)` and hence `β ΔQ_E ≥ S(ρ_S) - S(ρ'_S)`. -/
theorem quantum_landauer_thermal_bound {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e] [Nonempty e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρS : DensityState s) (H : Matrix e e ℂ) (hH : IsHermitian H) (β : ℝ) :
    let ω := gibbsState H hH β
    let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    let deltaQ := (ρ'E.mat * H).trace.re - (ω.mat * H).trace.re
    β * deltaQ =
      (vonNeumannEnt ρS - vonNeumannEnt ρ'S) + quantumMutualInfo ρ' + umegakiRelEnt ρ'E ω ∧
    vonNeumannEnt ρS - vonNeumannEnt ρ'S ≤ β * deltaQ := by
  dsimp only
  let ω := gibbsState H hH β
  let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω)
  let ρ'S := partialTraceB_density ρ'
  let ρ'E := partialTraceA_density ρ'
  have hE : SupportLe ρ'E.mat ω.mat := supportLe_of_posDef ρ'E.mat (gibbsState_isPosDef H hH β)
  have hflow : bathEntropyFlow ρ'E ω =
      β * ((ρ'E.mat * H).trace.re - (ω.mat * H).trace.re) := by
    unfold bathEntropyFlow
    rw [neg_matLog_gibbsState H hH β, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one,
      Matrix.trace_sub, ρ'E.trace_one, ω.trace_one, sub_self, smul_zero, add_zero,
      Matrix.sub_mul, Matrix.trace_sub]
    simp [smul_eq_mul]
  have hRW := exact_quantum_entropy_production U hU ρS ω hE
  have hEq : β * ((ρ'E.mat * H).trace.re - (ω.mat * H).trace.re) =
      (vonNeumannEnt ρS - vonNeumannEnt ρ'S) + quantumMutualInfo ρ' + umegakiRelEnt ρ'E ω := by
    have h1 := hRW.2.1
    unfold localEntropyProduction at h1
    rw [hflow] at h1
    linarith
  have hLe : vonNeumannEnt ρS - vonNeumannEnt ρ'S ≤
      β * ((ρ'E.mat * H).trace.re - (ω.mat * H).trace.re) := by
    have hI := quantumMutualInfo_nonneg ρ'
    have hD := umegakiRelEnt_nonneg ρ'E ω hE
    linarith
  exact ⟨hEq, hLe⟩

/-- **Join to `WillemsDissipative` & `Becoming.Viability.Kernel` (`stinespring_induces_willems_viability`):**
Any family of Stinespring local channels derived from global unitary evolutions `U_k` and
environments `ω_k` induces a zero-supply Willems dissipative pair system whose base-distance
sublevels lie in the eternal viability kernel `Becoming.Viability.Kernel`. -/
theorem stinespring_induces_willems_viability {s e κ : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : κ → Matrix (s × e) (s × e) ℂ) (hU : ∀ k, (U k)ᴴ * (U k) = 1)
    (ω : κ → DensityState e) (ε : ℝ) (ρ σ : DensityState s)
    (hclose : traceDist ρ σ ≤ ε) :
    let Φ : κ → OperationalChannel (quantumBaseNormSpace s) (quantumBaseNormSpace s) :=
      fun k => krausOperationalChannel (stinespringLocalChannel (U k) (hU k) (ω k))
    Becoming.Viability.Kernel ((statePairSystem Φ).toProcess allInputs)
      (fun q => (quantumBaseNormSpace s).baseDist q.1.val q.2.val ≤ ε)
      (densityToState ρ, densityToState σ) := by
  dsimp only
  let Φ : κ → OperationalChannel (quantumBaseNormSpace s) (quantumBaseNormSpace s) :=
    fun k => krausOperationalChannel (stinespringLocalChannel (U k) (hU k) (ω k))
  have hp : (quantumBaseNormSpace s).baseDist (densityToState ρ).val (densityToState σ).val ≤ ε := by
    rw [quantum_baseDist_eq_traceDist]
    exact hclose
  exact state_indistinguishable_stays_indistinguishable Φ ε hp

/-! ## Section 5: Past-Hypothesis Necessity Countermodel (`|Φ⁺⟩ ↦ |00⟩`, `Σ = -log 2 < 0`) -/

/-- Explicit 2-qubit disentangling unitary `(H ⊗ I) · CNOT` mapping `|Φ⁺⟩ ↦ |00⟩`. -/
noncomputable def bellDisentangleU : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b =>
    let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    match a, b with
    | (0, 0), (0, 0) => s
    | (0, 0), (1, 1) => s
    | (0, 1), (0, 1) => s
    | (0, 1), (1, 0) => s
    | (1, 0), (0, 0) => s
    | (1, 0), (1, 1) => -s
    | (1, 1), (0, 1) => s
    | (1, 1), (1, 0) => -s
    | _, _ => 0

theorem bellDisentangleU_isUnitary : IsUnitary bellDisentangleU := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor <;> ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ <;>
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    norm_num [bellDisentangleU, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring_nf <;> norm_num [hs]

/-- Computational basis vector `|0⟩` on `Fin 2`. -/
def ket0 : Fin 2 → ℂ := ![1, 0]

theorem ket0_norm : star ket0 ⬝ᵥ ket0 = 1 := by
  simp [ket0, dotProduct, Fin.sum_univ_two]

/-- Pure qubit state `|0⟩⟨0|`. -/
noncomputable def ket0State : DensityState (Fin 2) :=
  DensityState.pure ket0 ket0_norm

/-- Product pure state `|00⟩⟨00|`. -/
noncomputable def ket00State : DensityState (Fin 2 × Fin 2) :=
  DensityState.kronecker ket0State ket0State

theorem bellDisentangleU_maps_bellPhiPlus_to_ket00 :
    (unitaryKrausChannel bellDisentangleU bellDisentangleU_isUnitary.1).applyDensity bellPhiPlus =
      ket00State := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  apply DensityState.ext
  change (unitaryKrausChannel bellDisentangleU bellDisentangleU_isUnitary.1).apply bellPhiPlus.mat =
    ket00State.mat
  rw [unitaryKrausChannel_apply_eq]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    norm_num [bellDisentangleU, bellPhiPlus, bellPhiPlusMat, ket00State, ket0State, DensityState.kronecker,
      DensityState.pure, ket0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  ring_nf
  norm_num [hs]

theorem bellPhiPlus_marginalS_eq_maxMixed :
    partialTraceB_density bellPhiPlus = DensityState.maxMixed (Fin 2) := by
  apply DensityState.ext
  simpa [DensityState.maxMixed] using partialTraceB_bellPhiPlus

theorem bellPhiPlus_marginalE_eq_maxMixed :
    partialTraceA_density bellPhiPlus = DensityState.maxMixed (Fin 2) := by
  apply DensityState.ext
  simpa [DensityState.maxMixed] using partialTraceA_bellPhiPlus

/-- **Past-Hypothesis Necessity Countermodel (`past_hypothesis_necessary_bell_countermodel`):**
Starting from an initially entangled Bell state `|Φ⁺⟩⟨Φ⁺|` (marginals `I/2`, reference bath
`ω_E = I/2` which is `IsPosDef`) and evolving unitarily via `bellDisentangleU` to `|00⟩⟨00|`
yields strictly negative local entropy production `Σ = -Real.log 2 < 0`. Thus the uncorrelated
(low-entropy / Past-Hypothesis) initial-state premise in `exact_quantum_entropy_production`
is mathematically indispensable. -/
theorem past_hypothesis_necessary_bell_countermodel :
    let ρInit := bellPhiPlus
    let ρS := partialTraceB_density ρInit
    let ω := DensityState.maxMixed (Fin 2)
    let ρFinal := (unitaryKrausChannel bellDisentangleU bellDisentangleU_isUnitary.1).applyDensity ρInit
    let ρ'S := partialTraceB_density ρFinal
    let ρ'E := partialTraceA_density ρFinal
    localEntropyProduction ρS ρ'S ρ'E ω = -Real.log 2 ∧
    localEntropyProduction ρS ρ'S ρ'E ω < 0 := by
  dsimp only
  have hS_init : vonNeumannEnt (partialTraceB_density bellPhiPlus) = Real.log 2 := by
    rw [bellPhiPlus_marginalS_eq_maxMixed, vonNeumannEnt_maxMixed]
    norm_num
  have hS_final : vonNeumannEnt (partialTraceB_density
      ((unitaryKrausChannel bellDisentangleU bellDisentangleU_isUnitary.1).applyDensity bellPhiPlus)) = 0 := by
    rw [bellDisentangleU_maps_bellPhiPlus_to_ket00, ket00State, partialTraceB_kronecker,
      ket0State, vonNeumannEnt_pure]
  have hbath_zero : bathEntropyFlow
      (partialTraceA_density ((unitaryKrausChannel bellDisentangleU
        bellDisentangleU_isUnitary.1).applyDensity bellPhiPlus))
      (DensityState.maxMixed (Fin 2)) = 0 := by
    unfold bathEntropyFlow
    let ω := DensityState.maxMixed (Fin 2)
    let wω := maxMixedSpectralWitness (Fin 2)
    have hlog_ω : -matLog ω.isHermitian = ((Real.log 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      change -(matFunc ω.isHermitian Real.log) = _
      rw [matFunc_eq_spectralWitness _ wω Real.log]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [SpectralWitness.funcApply, wω, maxMixedSpectralWitness]
    rw [hlog_ω, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub,
      (partialTraceA_density _).trace_one, ω.trace_one, sub_self, smul_zero, Complex.zero_re]
  have heq : localEntropyProduction (partialTraceB_density bellPhiPlus)
      (partialTraceB_density ((unitaryKrausChannel bellDisentangleU
        bellDisentangleU_isUnitary.1).applyDensity bellPhiPlus))
      (partialTraceA_density ((unitaryKrausChannel bellDisentangleU
        bellDisentangleU_isUnitary.1).applyDensity bellPhiPlus))
      (DensityState.maxMixed (Fin 2)) = -Real.log 2 := by
    unfold localEntropyProduction
    rw [hS_init, hS_final, hbath_zero]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Exchange the two qubit coordinates in the computational basis. -/
noncomputable def swapU : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun row col => if row.swap = col then 1 else 0

theorem swapU_isUnitary : IsUnitary swapU := by
  constructor <;> ext ⟨a, b⟩ ⟨c, d⟩ <;>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [swapU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Product preparation alone does not protect the sign for a singular reference bath:
SWAP populates its kernel, where the totalized logarithm vanishes. -/
theorem singular_bath_support_necessary_swap_countermodel :
    let mixed := DensityState.maxMixed (Fin 2)
    let out := (unitaryKrausChannel swapU swapU_isUnitary.1).applyDensity
      (DensityState.kronecker mixed ket0State)
    let sys := partialTraceB_density out
    let bath := partialTraceA_density out
    IsUnitary swapU ∧ sys = ket0State ∧ bath = mixed ∧ ¬ SupportLe bath.mat ket0State.mat ∧
      localEntropyProduction mixed sys bath ket0State = -Real.log 2 ∧
      localEntropyProduction mixed sys bath ket0State < 0 := by
  let mixed := DensityState.maxMixed (Fin 2)
  have exchanged : (unitaryKrausChannel swapU swapU_isUnitary.1).applyDensity
      (DensityState.kronecker mixed ket0State) = DensityState.kronecker ket0State mixed := by
    apply DensityState.ext
    rw [show ((unitaryKrausChannel swapU swapU_isUnitary.1).applyDensity _).mat = _ from
      unitaryKrausChannel_apply_eq ..]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [swapU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, DensityState.kronecker, Matrix.kronecker_apply, mul_comm]
  have unsupported : ¬ SupportLe mixed.mat ket0State.mat := by
    intro contained
    have zero := contained (![0, 1] : Fin 2 → ℂ) (by
      norm_num [ket0State, ket0, DensityState.pure, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    norm_num [mixed, DensityState.maxMixed, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply] at zero
  let spectrum : SpectralWitness ket0State.mat := {
    U := 1, unitary := isUnitary_one, eigs := ![1, 0], decomp := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ket0State, ket0, DensityState.pure] }
  have logZero : matLog ket0State.isHermitian = 0 := by
    change matFunc _ Real.log = _
    rw [matFunc_eq_spectralWitness _ spectrum Real.log]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spectrum, SpectralWitness.funcApply]
  dsimp only
  rw [exchanged, partialTraceB_kronecker, partialTraceA_kronecker]
  refine ⟨swapU_isUnitary, rfl, rfl, unsupported, ?_⟩
  simp [localEntropyProduction, bathEntropyFlow, logZero, show vonNeumannEnt ket0State = 0 from
    vonNeumannEnt_pure .., vonNeumannEnt_maxMixed, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end CausalFlowPhysics
