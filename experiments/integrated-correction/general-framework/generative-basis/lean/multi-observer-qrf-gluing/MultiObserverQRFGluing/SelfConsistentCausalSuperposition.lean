import MultiObserverQRFGluing.SingularityUVPhaseTransition
import MultiObserverQRFGluing.CausalSuperpositionDynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Coherent-State Bounce Recovery (`P_DYN_5`) & Self-Consistent Causal Superposition
(`MultiObserverQRFGluing.SelfConsistentCausalSuperposition`)

Deepens SW2 (`SingularityUVPhaseTransition` and `CausalSuperpositionDynamics`) in two directions:

1. **Formal Resolution of `P_DYN_5` (`sw3_fixed_width_prevents_zero_caustic_limit`,
   `sw3_coherent_bounce_recovers_classical_caustic`):**
   - Over the unified bounce-expectation law `⟨A⟩(G, σ) = 4 * ħ * G + c₁ * σ` (`c₁ > 0`, `ħ > 0`),
     holding the wavepacket width fixed (`σ = σ₀ > 0`) imposes a nonzero dispersion floor
     `c₁ * σ₀ < ⟨A⟩(G, σ₀)` and prevents `⟨A⟩(G, σ₀)` from converging to `0` as `G → 0+`
     (`nhdsWithin 0 (Set.Ioi 0)`), formally explaining the `P_DYN_5` defeat.
   - Replacing fixed `σ₀` with coherent-state scaling `σ_A(G) = c * √(ħ * G)` (`c > 0`) preserves
     the strict UV area floor `0 < A_min = 4 * ħ * G < ⟨A⟩(G)` and saturates conjugate uncertainty
     `σ_A(G) * dθ(G) = ħ * G` at every `G > 0`, while driving `⟨A⟩(G) → 0` as `G → 0+` AND
     retaining `O(1)` relative fluctuation `σ_A(G) / ⟨A⟩(G) → 1 / c₁ > 0`.
2. **Self-Consistent Coupled Causal Superposition (`sw3_self_consistent_evolution_isUnitary`,
   `sw3_zero_coupling_preserves_definite_order`, `sw3_grav_coupling_generates_indefinite_order_iff`,
   `sw3_corridor_dephasing_restores_definite_order`):**
   - Joint unitary evolution `U(ω, g, t) = exp(-i t H_tot(ω, g))` on `ℂ² ⊗ H` (`Fin 2 × H`)
     generated dynamically from the coupled Hamiltonian
     `H_tot(ω, g) = ω • (1 ⊗ A) + g • (σ_z ⊗ B)` with anticommuting Hermitian involutions
     `A² = 1`, `B² = 1`, `A B + B A = 0`.
   - At `g = 0`, `U(ω, 0, t)` factorizes as `1 ⊗ exp(-i t ω A)`, `|-⟩` postselection vanishes,
     and dynamical causal-order branch separation collapses.
   - For `g ≠ 0` (`sin(t √(ω² + g²)) ≠ 0`), branch evolution `U₀ ≠ U₁` dynamically generates
     indefinite causal order, nonzero `|-⟩` probability `(g² / (ω² + g²)) sin²(t √(ω² + g²))`,
     and crossed-branch anti-scalarity (`Becoming.Kernel.Enriched.total_refutes_crossed_relations`).
   - Control-qubit Z-dephasing (`sw2ControlDephaseChannel`) restores an exact classical convex
     mixture with `P(|-⟩) = 1 / 2 ≤ 1 / 2` and zero `pauliX ⊗ 1` coherence.
   - Concrete Pauli witness `(A = pauliX, B = pauliZ, ω = 1, g = 2, t = π / (2 √5))` achieving
     `P(|-⟩) = 4 / 5 > 1 / 2`, plus `ParamIndep` lock
     `sw3_self_consistent_switch_cannot_entail_4d_qg_path_integral`.

**Explicit Scope & Limitations (`Not proved`):**
- Models coherent-state half-line dispersion scaling and finite-dimensional `ℂ² ⊗ H` coupled
  Hamiltonian unitary evolution; does not prove full 4D quantum-gravity path-integral existence,
  continuum spacetime metric superposition, or semiclassical Einstein-equation emergence.
-/

namespace MultiObserverQRFGluing

open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open QuantumOperatorLayer
open Filter
open scoped Matrix Kronecker BigOperators Topology

noncomputable section

/-! ## Section 1: Formal Resolution of `P_DYN_5` (Fixed-Width Floor vs. Coherent-State Recovery) -/

/-- Unified UV bounce expectation family `⟨A⟩(G, σ) = 4 * ħ * G + c₁ * σ` on the
finite-capacity half-line `A ≥ 4 * ħ * G`. -/
def sw3BounceMean (hbar G sigma c1 : ℝ) : ℝ :=
  4 * hbar * G + c1 * sigma

/-- Coherent-state area dispersion scaling `σ_A(G) = c * √(ħ * G)`. -/
def sw3CoherentSigma (c hbar G : ℝ) : ℝ :=
  c * Real.sqrt (hbar * G)

/-- Coherent-state UV bounce expectation `⟨A⟩_coh(G) = 4 * ħ * G + c₁ * c * √(ħ * G)`. -/
def sw3CoherentBounceMean (hbar c c1 G : ℝ) : ℝ :=
  sw3BounceMean hbar G (sw3CoherentSigma c hbar G) c1

/-- Conjugate coherent expansion uncertainty `dθ(G) = √(ħ * G) / c`. -/
def sw3CoherentThetaUncert (c hbar G : ℝ) : ℝ :=
  Real.sqrt (hbar * G) / c

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for `sw3_fixed_width_prevents_zero_caustic_limit`. -/
structure SW3FixedWidthObstructionSummary (hbar sigma0 c1 : ℝ) : Prop where
  strictFloorPos : 0 < c1 * sigma0
  aboveFloorAllPosG : ∀ G : ℝ, 0 < G → c1 * sigma0 < sw3BounceMean hbar G sigma0 c1
  limitAtZeroPos :
    Tendsto (fun G : ℝ => sw3BounceMean hbar G sigma0 c1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c1 * sigma0))
  cannotTendToZero :
    ¬ Tendsto (fun G : ℝ => sw3BounceMean hbar G sigma0 c1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- **Fixed-Width Dispersion Floor Obstruction (`sw3_fixed_width_prevents_zero_caustic_limit`):**
Holding `σ₀ > 0` fixed as `G → 0+` prevents the bounce expectation `4 * ħ * G + c₁ * σ₀` from
dropping below `c₁ * σ₀ > 0` and refutes convergence to the classical caustic `0`. -/
theorem sw3_fixed_width_prevents_zero_caustic_limit (hbar sigma0 c1 : ℝ)
    (hHbar : 0 < hbar) (hSigma : 0 < sigma0) (hC1 : 0 < c1) :
    SW3FixedWidthObstructionSummary hbar sigma0 c1 := by
  have hFloorPos : 0 < c1 * sigma0 := mul_pos hC1 hSigma
  have hAbove : ∀ G : ℝ, 0 < G → c1 * sigma0 < sw3BounceMean hbar G sigma0 c1 := by
    intro G hG
    unfold sw3BounceMean
    have h4hG : 0 < 4 * hbar * G := by positivity
    linarith
  have hLimCont :
      Tendsto (fun G : ℝ => 4 * hbar * G + c1 * sigma0) (nhds 0) (nhds (c1 * sigma0)) := by
    have hMul : Tendsto (fun G : ℝ => 4 * hbar * G) (nhds 0) (nhds (4 * hbar * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    have hAdd : Tendsto (fun G : ℝ => 4 * hbar * G + c1 * sigma0) (nhds 0)
        (nhds (4 * hbar * 0 + c1 * sigma0)) :=
      hMul.add tendsto_const_nhds
    simpa [mul_zero, zero_add] using hAdd
  have hLimWithin :
      Tendsto (fun G : ℝ => sw3BounceMean hbar G sigma0 c1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (c1 * sigma0)) :=
    hLimCont.mono_left nhdsWithin_le_nhds
  have hNotZero :
      ¬ Tendsto (fun G : ℝ => sw3BounceMean hbar G sigma0 c1)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro hToZero
    have hEq : c1 * sigma0 = 0 := tendsto_nhds_unique hLimWithin hToZero
    linarith
  exact
    { strictFloorPos := hFloorPos
      aboveFloorAllPosG := hAbove
      limitAtZeroPos := hLimWithin
      cannotTendToZero := hNotZero }

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for `sw3_coherent_bounce_recovers_classical_caustic`. -/
structure SW3CoherentBounceRecoverySummary (hbar c c1 : ℝ) : Prop where
  areaFloorPreservedPos :
    ∀ G : ℝ, 0 < G → 0 < 4 * hbar * G ∧ 4 * hbar * G < sw3CoherentBounceMean hbar c c1 G
  uncertaintySaturated :
    ∀ G : ℝ, 0 < G → sw3CoherentSigma c hbar G * sw3CoherentThetaUncert c hbar G = hbar * G
  causticLimitRecovered :
    Tendsto (fun G : ℝ => sw3CoherentBounceMean hbar c c1 G)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  relativeFluctuationLimit :
    Tendsto (fun G : ℝ => sw3CoherentSigma c hbar G / sw3CoherentBounceMean hbar c c1 G)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / c1))
  relativeFluctuationOrderOne :
    ∀ G : ℝ, 0 < G → 4 * Real.sqrt (hbar * G) ≤ c1 * c →
      1 / (2 * c1) ≤ sw3CoherentSigma c hbar G / sw3CoherentBounceMean hbar c c1 G

/-- **Coherent-State Classical Caustic Recovery (`sw3_coherent_bounce_recovers_classical_caustic`):**
With `σ_A(G) = c * √(ħ * G)`:
1. For all `G > 0`, `A_min = 4 * ħ * G > 0` and `A_min < ⟨A⟩_coh(G)`.
2. Conjugate area-expansion uncertainty is saturated (`σ_A(G) * dθ(G) = ħ * G`).
3. As `G → 0+` on `nhdsWithin 0 (Set.Ioi 0)`, `⟨A⟩_coh(G) → 0` (resolving `P_DYN_5`).
4. Relative bounce fluctuation `σ_A(G) / ⟨A⟩_coh(G)` converges to `1 / c₁ > 0` (and stays
   `≥ 1 / (2 c₁)` for `4 √(ħ G) ≤ c₁ c`), preserving `O(1)` UV quantum fluctuation. -/
theorem sw3_coherent_bounce_recovers_classical_caustic (hbar c c1 : ℝ)
    (hHbar : 0 < hbar) (hC : 0 < c) (hC1 : 0 < c1) :
    SW3CoherentBounceRecoverySummary hbar c c1 := by
  have hFloorPres :
      ∀ G : ℝ, 0 < G → 0 < 4 * hbar * G ∧ 4 * hbar * G < sw3CoherentBounceMean hbar c c1 G := by
    intro G hG
    have h4hG : 0 < 4 * hbar * G := by positivity
    have hSqrt : 0 < Real.sqrt (hbar * G) := Real.sqrt_pos.mpr (mul_pos hHbar hG)
    have hDisp : 0 < c1 * sw3CoherentSigma c hbar G := by
      unfold sw3CoherentSigma
      exact mul_pos hC1 (mul_pos hC hSqrt)
    refine ⟨h4hG, ?_⟩
    unfold sw3CoherentBounceMean sw3BounceMean
    linarith
  have hUncert :
      ∀ G : ℝ, 0 < G → sw3CoherentSigma c hbar G * sw3CoherentThetaUncert c hbar G = hbar * G := by
    intro G hG
    unfold sw3CoherentSigma sw3CoherentThetaUncert
    have hCNe : c ≠ 0 := ne_of_gt hC
    have hProd : 0 ≤ hbar * G := le_of_lt (mul_pos hHbar hG)
    calc (c * Real.sqrt (hbar * G)) * (Real.sqrt (hbar * G) / c)
        = (c / c) * (Real.sqrt (hbar * G) * Real.sqrt (hbar * G)) := by ring
      _ = 1 * (hbar * G) := by rw [div_self hCNe, Real.mul_self_sqrt hProd]
      _ = hbar * G := one_mul _
  have hSqrtLim : Tendsto (fun G : ℝ => Real.sqrt (hbar * G)) (nhds 0) (nhds 0) := by
    have hMul : Tendsto (fun G : ℝ => hbar * G) (nhds 0) (nhds 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := hbar)).mul tendsto_id
    have hc : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
    simpa [Function.comp_def, Real.sqrt_zero] using hc.tendsto.comp hMul
  have hMeanLimCont :
      Tendsto (fun G : ℝ => sw3CoherentBounceMean hbar c c1 G) (nhds 0) (nhds 0) := by
    have h1 : Tendsto (fun G : ℝ => 4 * hbar * G) (nhds 0) (nhds 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := 4 * hbar)).mul tendsto_id
    have h2 : Tendsto (fun G : ℝ => c1 * (c * Real.sqrt (hbar * G))) (nhds 0) (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_const_nhds (x := c1)).mul ((tendsto_const_nhds (x := c)).mul hSqrtLim)
    have hAdd : Tendsto (fun G : ℝ => 4 * hbar * G + c1 * (c * Real.sqrt (hbar * G)))
        (nhds 0) (nhds 0) := by
      simpa [add_zero] using h1.add h2
    exact hAdd
  have hMeanLim :
      Tendsto (fun G : ℝ => sw3CoherentBounceMean hbar c c1 G)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hMeanLimCont.mono_left nhdsWithin_le_nhds
  have hRatioSimpl :
      ∀ G : ℝ, 0 < G →
        sw3CoherentSigma c hbar G / sw3CoherentBounceMean hbar c c1 G =
          c / (4 * Real.sqrt (hbar * G) + c1 * c) := by
    intro G hG
    have hSqrtPos : 0 < Real.sqrt (hbar * G) := Real.sqrt_pos.mpr (mul_pos hHbar hG)
    have hSqrtNe : Real.sqrt (hbar * G) ≠ 0 := ne_of_gt hSqrtPos
    have hSq : Real.sqrt (hbar * G) * Real.sqrt (hbar * G) = hbar * G :=
      Real.mul_self_sqrt (le_of_lt (mul_pos hHbar hG))
    unfold sw3CoherentBounceMean sw3BounceMean sw3CoherentSigma
    calc (c * Real.sqrt (hbar * G)) / (4 * hbar * G + c1 * (c * Real.sqrt (hbar * G)))
        = (c * Real.sqrt (hbar * G)) /
            (Real.sqrt (hbar * G) * (4 * Real.sqrt (hbar * G) + c1 * c)) := by
          congr 1
          calc 4 * hbar * G + c1 * (c * Real.sqrt (hbar * G))
              = 4 * (Real.sqrt (hbar * G) * Real.sqrt (hbar * G)) +
                  c1 * (c * Real.sqrt (hbar * G)) := by rw [hSq]
            _ = Real.sqrt (hbar * G) * (4 * Real.sqrt (hbar * G) + c1 * c) := by ring
      _ = c / (4 * Real.sqrt (hbar * G) + c1 * c) := by
          rw [mul_comm c (Real.sqrt (hbar * G)), mul_div_mul_left _ _ hSqrtNe]
  have hDenLim :
      Tendsto (fun G : ℝ => 4 * Real.sqrt (hbar * G) + c1 * c)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (c1 * c)) := by
    have h4Sqrt : Tendsto (fun G : ℝ => 4 * Real.sqrt (hbar * G)) (nhds 0) (nhds 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul hSqrtLim
    have hAdd : Tendsto (fun G : ℝ => 4 * Real.sqrt (hbar * G) + c1 * c) (nhds 0)
        (nhds (c1 * c)) := by
      simpa [zero_add] using h4Sqrt.add tendsto_const_nhds
    exact hAdd.mono_left nhdsWithin_le_nhds
  have hDenNe : c1 * c ≠ 0 := ne_of_gt (mul_pos hC1 hC)
  have hDivLim :
      Tendsto (fun G : ℝ => c / (4 * Real.sqrt (hbar * G) + c1 * c))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / c1)) := by
    have hRaw := tendsto_const_nhds.div hDenLim hDenNe
    have hEqVal : c / (c1 * c) = 1 / c1 := by
      have hCNe : c ≠ 0 := ne_of_gt hC
      field_simp [hCNe, ne_of_gt hC1]
    rwa [hEqVal] at hRaw
  have hRelLim :
      Tendsto (fun G : ℝ => sw3CoherentSigma c hbar G / sw3CoherentBounceMean hbar c c1 G)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / c1)) := by
    refine hDivLim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with G hG
    exact (hRatioSimpl G hG).symm
  have hRelOrderOne :
      ∀ G : ℝ, 0 < G → 4 * Real.sqrt (hbar * G) ≤ c1 * c →
        1 / (2 * c1) ≤ sw3CoherentSigma c hbar G / sw3CoherentBounceMean hbar c c1 G := by
    intro G hG hBound
    rw [hRatioSimpl G hG]
    have hSqrtNonneg : 0 ≤ Real.sqrt (hbar * G) := Real.sqrt_nonneg _
    have hDenPos : 0 < 4 * Real.sqrt (hbar * G) + c1 * c := by
      have hC1c : 0 < c1 * c := mul_pos hC1 hC
      linarith
    have hDenLe : 4 * Real.sqrt (hbar * G) + c1 * c ≤ 2 * (c1 * c) := by linarith
    have hStep1 : c / (2 * (c1 * c)) ≤ c / (4 * Real.sqrt (hbar * G) + c1 * c) :=
      div_le_div_of_nonneg_left (le_of_lt hC) hDenPos hDenLe
    have hEqLeft : c / (2 * (c1 * c)) = 1 / (2 * c1) := by
      have hCNe : c ≠ 0 := ne_of_gt hC
      have hC1Ne : c1 ≠ 0 := ne_of_gt hC1
      field_simp [hCNe, hC1Ne]
    rwa [hEqLeft] at hStep1
  exact
    { areaFloorPreservedPos := hFloorPres
      uncertaintySaturated := hUncert
      causticLimitRecovered := hMeanLim
      relativeFluctuationLimit := hRelLim
      relativeFluctuationOrderOne := hRelOrderOne }

/-! ## Section 2: Self-Consistent Dynamical Causal Superposition on `ℂ² ⊗ H` -/

/-- Coupled dynamical Hamiltonian `H_tot(ω, g) = ω (1 ⊗ A) + g (σ_z ⊗ B)` on `ℂ² ⊗ H`
(`Fin 2 × H`), where coupling `g` dynamically entangles causal order with system evolution. -/
def sw3CoupledOrderHam {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) (ω g : ℝ) : Matrix (Fin 2 × H) (Fin 2 × H) ℂ :=
  (ω : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) + (g : ℂ) • (pauliZ ⊗ₖ B)

/-- Effective `|0⟩`-branch system Hamiltonian `H_+ = ω A + g B` on `H`. -/
def sw3BranchHamPlus {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) (ω g : ℝ) : Matrix H H ℂ :=
  (ω : ℂ) • A + (g : ℂ) • B

/-- Effective `|1⟩`-branch system Hamiltonian `H_- = ω A - g B` on `H`. -/
def sw3BranchHamMinus {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) (ω g : ℝ) : Matrix H H ℂ :=
  (ω : ℂ) • A - (g : ℂ) • B

/-- Self-consistent joint unitary evolution `U(ω, g, t) = exp(-i t H_tot(ω, g))` on `ℂ² ⊗ H`. -/
def sw3SelfConsistentEvolution {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) (ω g t : ℝ) : Matrix (Fin 2 × H) (Fin 2 × H) ℂ :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • sw3CoupledOrderHam A B ω g)

/-- Dynamical `|0⟩`-branch unitary propagator `U_+ = exp(-i t H_+)`. -/
def sw3BranchEvoPlus {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) (ω g t : ℝ) : Matrix H H ℂ :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • sw3BranchHamPlus A B ω g)

/-- Dynamical `|1⟩`-branch unitary propagator `U_- = exp(-i t H_-)`. -/
def sw3BranchEvoMinus {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) (ω g t : ℝ) : Matrix H H ℂ :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • sw3BranchHamMinus A B ω g)

theorem sw3_pauliZ_eq_projZ0_sub_projZ1 :
    pauliZ = projZ0 - projZ1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, projZ0, projZ1]

theorem sw3_coupledOrderHam_eq_blocks {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) (ω g : ℝ) :
    sw3CoupledOrderHam A B ω g =
      projZ0 ⊗ₖ sw3BranchHamPlus A B ω g + projZ1 ⊗ₖ sw3BranchHamMinus A B ω g := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases i' <;>
    simp [sw3CoupledOrderHam, sw3BranchHamPlus, sw3BranchHamMinus, projZ0, projZ1, pauliZ,
      Matrix.kronecker_apply] <;> ring

theorem sw3_coupledOrderHam_isHermitian {H : Type*} [Fintype H] [DecidableEq H]
    {A B : Matrix H H ℂ} (hA : IsHermitian A) (hB : IsHermitian B) (ω g : ℝ) :
    IsHermitian (sw3CoupledOrderHam A B ω g) := by
  unfold sw3CoupledOrderHam
  exact ((isHermitian_kronecker isHermitian_one hA).smul_real ω).add
    ((isHermitian_kronecker pauliZ_isHermitian hB).smul_real g)

theorem sw3_branchHamPlus_isHermitian {H : Type*} [Fintype H] [DecidableEq H]
    {A B : Matrix H H ℂ} (hA : IsHermitian A) (hB : IsHermitian B) (ω g : ℝ) :
    IsHermitian (sw3BranchHamPlus A B ω g) :=
  (hA.smul_real ω).add (hB.smul_real g)

theorem sw3_branchHamMinus_isHermitian {H : Type*} [Fintype H] [DecidableEq H]
    {A B : Matrix H H ℂ} (hA : IsHermitian A) (hB : IsHermitian B) (ω g : ℝ) :
    IsHermitian (sw3BranchHamMinus A B ω g) :=
  (hA.smul_real ω).sub (hB.smul_real g)

theorem sw3_conjTranspose_pow {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) : ∀ n : ℕ, (X ^ n)ᴴ = (Xᴴ) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ', Matrix.conjTranspose_mul, sw3_conjTranspose_pow X n]

theorem sw3_matrix_exp_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) :
    (NormedSpace.exp X)ᴴ = NormedSpace.exp (Xᴴ) := by
  have hCont : Continuous (fun M : Matrix m m ℂ => Mᴴ) := by
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    simpa [Matrix.conjTranspose_apply] using
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  let fAdd : Matrix m m ℂ →+ Matrix m m ℂ :=
    { toFun := fun M => Mᴴ
      map_zero' := Matrix.conjTranspose_zero
      map_add' := fun M N => Matrix.conjTranspose_add M N }
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  have hMem : X ∈ Metric.eball (0 : Matrix m m ℂ)
      (NormedSpace.expSeries ℂ (Matrix m m ℂ)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hSum := (NormedSpace.expSeries_summable_of_mem_ball' _ hMem).hasSum.map fAdd hCont
  refine hSum.tsum_eq.symm.trans ?_
  congr 1
  funext n
  change ((Nat.factorial n : ℂ)⁻¹ • X ^ n)ᴴ = (Nat.factorial n : ℂ)⁻¹ • (Xᴴ) ^ n
  rw [Matrix.conjTranspose_smul, sw3_conjTranspose_pow]
  have hStarFact : star ((Nat.factorial n : ℂ)⁻¹) = (Nat.factorial n : ℂ)⁻¹ := by
    have hEq : ((Nat.factorial n : ℝ)⁻¹ : ℂ) = (Nat.factorial n : ℂ)⁻¹ := by push_cast; rfl
    rw [← hEq, Complex.star_def, Complex.conj_ofReal]
  rw [hStarFact]

theorem sw3_exp_hermitian_isUnitary {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℂ} (hK : IsHermitian K) (t : ℝ) :
    IsUnitary (NormedSpace.exp (-(Complex.I * (t : ℂ)) • K)) := by
  have hAdj : (-(Complex.I * (t : ℂ)) • K)ᴴ = (Complex.I * (t : ℂ)) • K := by
    rw [Matrix.conjTranspose_smul, hK.eq, Complex.star_def, map_neg, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    simp only [neg_mul, neg_neg]
  have hExpAdj : (NormedSpace.exp (-(Complex.I * (t : ℂ)) • K))ᴴ =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • K) := by
    rw [sw3_matrix_exp_conjTranspose, hAdj]
  have hComm : Commute ((Complex.I * (t : ℂ)) • K) (-(Complex.I * (t : ℂ)) • K) := by
    rw [neg_smul]
    exact (Commute.refl ((Complex.I * (t : ℂ)) • K)).neg_right
  refine ⟨?_, ?_⟩
  · rw [hExpAdj, ← Matrix.exp_add_of_commute _ _ hComm, neg_smul, add_neg_cancel,
      NormedSpace.exp_zero]
  · rw [hExpAdj, ← Matrix.exp_add_of_commute _ _ hComm.symm, neg_smul, neg_add_cancel,
      NormedSpace.exp_zero]

/-- **Self-Consistent Evolution Unitarity (`sw3_self_consistent_evolution_isUnitary`):**
For arbitrary `[Fintype H] [DecidableEq H]` and Hermitian `(A, B)`, the coupled dynamical
propagator `U(ω, g, t) = exp(-i t H_tot(ω, g))` is strictly unitary (`IsUnitary`), preserves
all Hilbert vector norms, and induces a CPTP `KrausChannel`. -/
theorem sw3_self_consistent_evolution_isUnitary {H : Type*} [Fintype H] [DecidableEq H]
    {A B : Matrix H H ℂ} (hA : IsHermitian A) (hB : IsHermitian B) (ω g t : ℝ) :
    IsUnitary (sw3SelfConsistentEvolution A B ω g t) ∧
    (∀ ψ : Fin 2 × H → ℂ,
      star (sw3SelfConsistentEvolution A B ω g t *ᵥ ψ) ⬝ᵥ
          (sw3SelfConsistentEvolution A B ω g t *ᵥ ψ) = star ψ ⬝ᵥ ψ) := by
  have hU := sw3_exp_hermitian_isUnitary (sw3_coupledOrderHam_isHermitian hA hB ω g) t
  refine ⟨hU, fun ψ => ?_⟩
  calc star (sw3SelfConsistentEvolution A B ω g t *ᵥ ψ) ⬝ᵥ
          (sw3SelfConsistentEvolution A B ω g t *ᵥ ψ)
      = (star ψ ᵥ* (sw3SelfConsistentEvolution A B ω g t)ᴴ) ⬝ᵥ
          (sw3SelfConsistentEvolution A B ω g t *ᵥ ψ) := by rw [Matrix.star_mulVec]
    _ = star ψ ⬝ᵥ ((sw3SelfConsistentEvolution A B ω g t)ᴴ *ᵥ
          (sw3SelfConsistentEvolution A B ω g t *ᵥ ψ)) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = star ψ ⬝ᵥ (((sw3SelfConsistentEvolution A B ω g t)ᴴ *
          sw3SelfConsistentEvolution A B ω g t) *ᵥ ψ) := by rw [Matrix.mulVec_mulVec]
    _ = star ψ ⬝ᵥ ((1 : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) *ᵥ ψ) := by rw [hU.1]
    _ = star ψ ⬝ᵥ ψ := Matrix.one_mulVec ψ

theorem sw3_block_kronecker_pow {H : Type*} [Fintype H] [DecidableEq H]
    (X Y : Matrix H H ℂ) : ∀ n : ℕ,
    (projZ0 ⊗ₖ X + projZ1 ⊗ₖ Y) ^ n = projZ0 ⊗ₖ (X ^ n) + projZ1 ⊗ₖ (Y ^ n)
  | 0 => by
      simp only [pow_zero, ← Matrix.add_kronecker, sw2_projZ0_add_projZ1, Matrix.one_kronecker_one]
  | n + 1 => by
      rw [pow_succ, sw3_block_kronecker_pow X Y n]
      simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, sw2_projZ0_sq, sw2_projZ1_sq,
        sw2_projZ0_mul_projZ1, sw2_projZ1_mul_projZ0, sw2_kronecker_zero_left]
      rw [add_zero, zero_add, ← pow_succ, ← pow_succ]

theorem sw3_exp_block_kronecker {H : Type*} [Fintype H] [DecidableEq H]
    (X Y : Matrix H H ℂ) :
    NormedSpace.exp (projZ0 ⊗ₖ X + projZ1 ⊗ₖ Y) =
      projZ0 ⊗ₖ NormedSpace.exp X + projZ1 ⊗ₖ NormedSpace.exp Y := by
  let L0 : Matrix H H ℂ →ₗ[ℂ] Matrix (Fin 2 × H) (Fin 2 × H) ℂ :=
    { toFun := fun M => projZ0 ⊗ₖ M
      map_add' := fun M N => Matrix.kronecker_add _ _ _
      map_smul' := fun c M => Matrix.kronecker_smul _ _ _ }
  let L1 : Matrix H H ℂ →ₗ[ℂ] Matrix (Fin 2 × H) (Fin 2 × H) ℂ :=
    { toFun := fun M => projZ1 ⊗ₖ M
      map_add' := fun M N => Matrix.kronecker_add _ _ _
      map_smul' := fun c M => Matrix.kronecker_smul _ _ _ }
  have hCont0 : Continuous L0 := L0.continuous_of_finiteDimensional
  have hCont1 : Continuous L1 := L1.continuous_of_finiteDimensional
  have hMemX : X ∈ Metric.eball (0 : Matrix H H ℂ)
      (NormedSpace.expSeries ℂ (Matrix H H ℂ)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  have hMemY : Y ∈ Metric.eball (0 : Matrix H H ℂ)
      (NormedSpace.expSeries ℂ (Matrix H H ℂ)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  have hHas0 := (NormedSpace.expSeries_summable_of_mem_ball' X hMemX).hasSum.map L0.toAddMonoidHom hCont0
  have hHas1 := (NormedSpace.expSeries_summable_of_mem_ball' Y hMemY).hasSum.map L1.toAddMonoidHom hCont1
  have hHasSum := hHas0.add hHas1
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  have hTerm : ∀ n : ℕ,
      (L0 ((Nat.factorial n : ℂ)⁻¹ • X ^ n) + L1 ((Nat.factorial n : ℂ)⁻¹ • Y ^ n)) =
        (Nat.factorial n : ℂ)⁻¹ • (projZ0 ⊗ₖ X + projZ1 ⊗ₖ Y) ^ n := by
    intro n
    dsimp [L0, L1]
    rw [Matrix.kronecker_smul, Matrix.kronecker_smul, ← smul_add, ← sw3_block_kronecker_pow X Y n]
  have hEq : (fun n => L0 ((Nat.factorial n : ℂ)⁻¹ • X ^ n) +
      L1 ((Nat.factorial n : ℂ)⁻¹ • Y ^ n)) =
      (fun n => (Nat.factorial n : ℂ)⁻¹ • (projZ0 ⊗ₖ X + projZ1 ⊗ₖ Y) ^ n) :=
    funext hTerm
  rw [hEq] at hHasSum
  exact hHasSum.tsum_eq.trans (congrArg₂ (· + ·) hHas0.tsum_eq.symm hHas1.tsum_eq.symm)

theorem sw3_self_consistent_evolution_block_eq {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) (ω g t : ℝ) :
    sw3SelfConsistentEvolution A B ω g t =
      projZ0 ⊗ₖ sw3BranchEvoPlus A B ω g t + projZ1 ⊗ₖ sw3BranchEvoMinus A B ω g t := by
  unfold sw3SelfConsistentEvolution sw3BranchEvoPlus sw3BranchEvoMinus
  rw [sw3_coupledOrderHam_eq_blocks, smul_add, Matrix.kronecker_smul, Matrix.kronecker_smul]
  exact sw3_exp_block_kronecker _ _

/-- Dynamical causal-order branch relation derived directly from the unitary branch
propagators `(U₀, U₁)` (collapses to uniform `True` when `U₀ = U₁`, crosses iff `U₀ ≠ U₁`). -/
def sw3DynamicalOrderLive {H : Type*} [Fintype H] [DecidableEq H]
    (U₀ U₁ : Matrix H H ℂ) : Sw2ControlBranch → CausalOrderBranch → Prop
  | .ctrlZero, .orderAB => True
  | .ctrlZero, .orderBA => U₀ = U₁
  | .ctrlOne, .orderAB => U₀ = U₁
  | .ctrlOne, .orderBA => True

theorem sw3_dynamicalOrderLive_safe_of_eq {H : Type*} [Fintype H] [DecidableEq H]
    {U₀ U₁ : Matrix H H ℂ} (hEq : U₀ = U₁) :
    ∃ (P : TotalPreorder CausalOrderBranch), SafeOrder (sw3DynamicalOrderLive U₀ U₁) P.le := by
  refine ⟨⟨fun _ _ => True, fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ => Or.inl trivial⟩, ?_⟩
  intro c a b ha _
  cases c <;> cases a <;> cases b <;> simp [sw3DynamicalOrderLive, hEq]

theorem sw3_dynamicalOrderLive_refutes_scalar_of_ne {H : Type*} [Fintype H] [DecidableEq H]
    {U₀ U₁ : Matrix H H ℂ} (hNe : U₀ ≠ U₁) :
    (∀ (P : TotalPreorder CausalOrderBranch), ¬ SafeOrder (sw3DynamicalOrderLive U₀ U₁) P.le) ∧
    ¬ NestedProfiles (sw3DynamicalOrderLive U₀ U₁) := by
  refine ⟨fun P hSafe => total_refutes_crossed_relations (sw3DynamicalOrderLive U₀ U₁) P.le P.total
    (c := .ctrlZero) (d := .ctrlOne) (a := .orderAB) (b := .orderBA)
    trivial hNe trivial hNe hSafe, ?_⟩
  intro hNest
  obtain ⟨P, hSafe⟩ := (total_safe_iff_nested (sw3DynamicalOrderLive U₀ U₁)).mpr hNest
  exact total_refutes_crossed_relations (sw3DynamicalOrderLive U₀ U₁) P.le P.total
    (c := .ctrlZero) (d := .ctrlOne) (a := .orderAB) (b := .orderBA)
    trivial hNe trivial hNe hSafe

/-- **Zero Gravitational Coupling Preserves Definite Causal Order
(`sw3_zero_coupling_preserves_definite_order`):**
At `g = 0`, `U(ω, 0, t)` factorizes as `1 ⊗ exp(-i t ω A)`, both branch propagators coincide
(`U₀ = U₁`), the `|+⟩ → |-⟩` postselected amplitude vanishes identically (`P(|-⟩) = 0`), and a
scalar total preorder is safe for `sw3DynamicalOrderLive`. -/
theorem sw3_zero_coupling_preserves_definite_order {H : Type*} [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) (ω t : ℝ) :
    sw3BranchHamPlus A B ω 0 = (ω : ℂ) • A ∧
    sw3BranchHamMinus A B ω 0 = (ω : ℂ) • A ∧
    sw3BranchEvoPlus A B ω 0 t = sw3BranchEvoMinus A B ω 0 t ∧
    sw3SelfConsistentEvolution A B ω 0 t =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sw3BranchEvoPlus A B ω 0 t ∧
    (∀ v : H → ℂ,
      sw2MinusPostselect (sw3SelfConsistentEvolution A B ω 0 t *ᵥ sw2PlusPrep v) = 0) ∧
    (∃ (P : TotalPreorder CausalOrderBranch),
      SafeOrder (sw3DynamicalOrderLive (sw3BranchEvoPlus A B ω 0 t)
        (sw3BranchEvoMinus A B ω 0 t)) P.le) := by
  have hPlus : sw3BranchHamPlus A B ω 0 = (ω : ℂ) • A := by
    unfold sw3BranchHamPlus
    simp
  have hMinus : sw3BranchHamMinus A B ω 0 = (ω : ℂ) • A := by
    unfold sw3BranchHamMinus
    simp
  have hEvoEq : sw3BranchEvoPlus A B ω 0 t = sw3BranchEvoMinus A B ω 0 t := by
    unfold sw3BranchEvoPlus sw3BranchEvoMinus
    rw [hPlus, hMinus]
  have hFact : sw3SelfConsistentEvolution A B ω 0 t =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sw3BranchEvoPlus A B ω 0 t := by
    rw [sw3_self_consistent_evolution_block_eq, ← hEvoEq, ← Matrix.add_kronecker,
      sw2_projZ0_add_projZ1]
  have hZeroPost : ∀ v : H → ℂ,
      sw2MinusPostselect (sw3SelfConsistentEvolution A B ω 0 t *ᵥ sw2PlusPrep v) = 0 := by
    intro v
    rw [hFact]
    ext x
    simp only [sw2MinusPostselect, sw2PlusPrep, Matrix.mulVec, dotProduct,
      Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      one_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    simp only [minusVec, plusVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_neg, Pi.zero_apply]
    ring
  exact ⟨hPlus, hMinus, hEvoEq, hFact, hZeroPost,
    sw3_dynamicalOrderLive_safe_of_eq hEvoEq⟩

/-- CPTP `KrausChannel` realization of `sw3SelfConsistentEvolution A B ω g t`. -/
def sw3SelfConsistentChannel {H : Type*} [Fintype H] [DecidableEq H]
    {A B : Matrix H H ℂ} (hA : IsHermitian A) (hB : IsHermitian B) (ω g t : ℝ) :
    KrausChannel Unit (Fin 2 × H) (Fin 2 × H) where
  kraus _ := sw3SelfConsistentEvolution A B ω g t
  tp := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    exact (sw3_self_consistent_evolution_isUnitary hA hB ω g t).1.1

/-- **Corridor Dephasing Restores Definite Order (`sw3_corridor_dephasing_restores_definite_order`):**
Applying control-qubit Z-dephasing (`sw2ControlDephaseChannel H`) to the output of
`sw3SelfConsistentChannel` produces an exact classical convex mixture `DensityState.mix` of
the two definite branch evolutions `U_+ ρ_sys U_+ᴴ` and `U_- ρ_sys U_-ᴴ`, erases
`pauliX ⊗ 1` coherence (`trace = 0`), and pins the `|-⟩` witness expectation to `1 / 2`. -/
theorem sw3_corridor_dephasing_restores_definite_order {H : Type*} [Fintype H] [DecidableEq H]
    {A B : Matrix H H ℂ} (hA : IsHermitian A) (hB : IsHermitian B) (ω g t : ℝ)
    (ρ_ctrl : DensityState (Fin 2)) (ρ_sys : DensityState H) :
    let U0 := sw3BranchEvoPlus A B ω g t
    let U1 := sw3BranchEvoMinus A B ω g t
    let hU0 : IsUnitary U0 := sw3_exp_hermitian_isUnitary (sw3_branchHamPlus_isHermitian hA hB ω g) t
    let hU1 : IsUnitary U1 := sw3_exp_hermitian_isUnitary (sw3_branchHamMinus_isHermitian hA hB ω g) t
    let swOut := (sw3SelfConsistentChannel hA hB ω g t).applyDensity (ρ_ctrl.kronecker ρ_sys)
    let dephOut := (sw2ControlDephaseChannel H).applyDensity swOut
    let branch0 : DensityState H :=
      ⟨U0 * ρ_sys.mat * U0ᴴ, ρ_sys.psd.conj_right U0,
        by
          calc (U0 * ρ_sys.mat * U0ᴴ).trace
              = (U0 * (ρ_sys.mat * U0ᴴ)).trace := by rw [Matrix.mul_assoc]
            _ = ((ρ_sys.mat * U0ᴴ) * U0).trace := Matrix.trace_mul_comm _ _
            _ = (ρ_sys.mat * (U0ᴴ * U0)).trace := by rw [Matrix.mul_assoc]
            _ = ρ_sys.mat.trace := by rw [hU0.1, Matrix.mul_one]
            _ = 1 := ρ_sys.trace_one⟩
    let branch1 : DensityState H :=
      ⟨U1 * ρ_sys.mat * U1ᴴ, ρ_sys.psd.conj_right U1,
        by
          calc (U1 * ρ_sys.mat * U1ᴴ).trace
              = (U1 * (ρ_sys.mat * U1ᴴ)).trace := by rw [Matrix.mul_assoc]
            _ = ((ρ_sys.mat * U1ᴴ) * U1).trace := Matrix.trace_mul_comm _ _
            _ = (ρ_sys.mat * (U1ᴴ * U1)).trace := by rw [Matrix.mul_assoc]
            _ = ρ_sys.mat.trace := by rw [hU1.1, Matrix.mul_one]
            _ = 1 := ρ_sys.trace_one⟩
    let w : Fin 2 → ℝ := fun i => if i = 0 then (ρ_ctrl.mat 0 0).re else (ρ_ctrl.mat 1 1).re
    (∃ hwNonneg : ∀ i, 0 ≤ w i, ∃ hwSum : ∑ i, w i = 1,
      dephOut = DensityState.mix w hwNonneg hwSum
        (fun i => if i = 0 then ket0State.kronecker branch0 else ket1State.kronecker branch1)) ∧
    ((pauliX ⊗ₖ (1 : Matrix H H ℂ)) * dephOut.mat).trace = 0 ∧
    ((projXMinus ⊗ₖ (1 : Matrix H H ℂ)) * dephOut.mat).trace.re = (1 / 2 : ℝ) := by
  intro U0 U1 hU0 hU1 swOut dephOut branch0 branch1 w
  have hwNonneg : ∀ i : Fin 2, 0 ≤ w i := by
    intro i; fin_cases i
    · exact sw2_density_diag_nonneg ρ_ctrl 0
    · exact sw2_density_diag_nonneg ρ_ctrl 1
  have hwSum : ∑ i : Fin 2, w i = 1 := by
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, w]
    exact sw2_density_diag_sum ρ_ctrl
  have hDephEq : dephOut.mat =
      (ρ_ctrl.mat 0 0) • (projZ0 ⊗ₖ (U0 * ρ_sys.mat * U0ᴴ)) +
      (ρ_ctrl.mat 1 1) • (projZ1 ⊗ₖ (U1 * ρ_sys.mat * U1ᴴ)) := by
    change (sw2ControlDephaseChannel H).apply
      ((sw3SelfConsistentChannel hA hB ω g t).apply (ρ_ctrl.mat ⊗ₖ ρ_sys.mat)) = _
    have hSwMat : (sw3SelfConsistentChannel hA hB ω g t).apply (ρ_ctrl.mat ⊗ₖ ρ_sys.mat) =
        (projZ0 * ρ_ctrl.mat * projZ0) ⊗ₖ (U0 * ρ_sys.mat * U0ᴴ) +
        (projZ0 * ρ_ctrl.mat * projZ1) ⊗ₖ (U0 * ρ_sys.mat * U1ᴴ) +
        (projZ1 * ρ_ctrl.mat * projZ0) ⊗ₖ (U1 * ρ_sys.mat * U0ᴴ) +
        (projZ1 * ρ_ctrl.mat * projZ1) ⊗ₖ (U1 * ρ_sys.mat * U1ᴴ) := by
      simp only [sw3SelfConsistentChannel, KrausChannel.apply, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, sw3_self_consistent_evolution_block_eq]
      change (projZ0 ⊗ₖ U0 + projZ1 ⊗ₖ U1) * (ρ_ctrl.mat ⊗ₖ ρ_sys.mat) *
          (projZ0 ⊗ₖ U0 + projZ1 ⊗ₖ U1)ᴴ = _
      rw [Matrix.conjTranspose_add, sw2_kronecker_conjTranspose, sw2_kronecker_conjTranspose,
        sw2_projZ0_herm, sw2_projZ1_herm]
      simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul]
      abel
    rw [hSwMat, (sw2ControlDephaseChannel H).apply_add, (sw2ControlDephaseChannel H).apply_add,
      (sw2ControlDephaseChannel H).apply_add]
    have hTerm : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (N : Matrix H H ℂ),
        (sw2ControlDephaseChannel H).apply (M ⊗ₖ N) =
          (projZ0 * M * projZ0 + projZ1 * M * projZ1) ⊗ₖ N := by
      intro M N
      simp only [sw2ControlDephaseChannel, KrausChannel.apply, Fin.sum_univ_two, Fin.isValue,
        ↓reduceIte, one_ne_zero]
      rw [sw2_kronecker_conjTranspose, sw2_kronecker_conjTranspose,
        sw2_projZ0_herm, sw2_projZ1_herm, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_kronecker]
    rw [hTerm, hTerm, hTerm, hTerm]
    simp only [Matrix.mul_assoc]
    have h00 : projZ0 * (projZ0 * (ρ_ctrl.mat * (projZ0 * projZ0))) = (ρ_ctrl.mat 0 0) • projZ0 := by
      rw [sw2_projZ0_sq, ← Matrix.mul_assoc, sw2_projZ0_sq, ← Matrix.mul_assoc, sw2_projZ0_sandwich]
    have h00z1 : projZ1 * (projZ0 * (ρ_ctrl.mat * (projZ0 * projZ1))) = 0 := by
      rw [sw2_projZ0_mul_projZ1, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have h01z0 : projZ0 * (projZ0 * (ρ_ctrl.mat * (projZ1 * projZ0))) = 0 := by
      rw [sw2_projZ1_mul_projZ0, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have h01z1 : projZ1 * (projZ0 * (ρ_ctrl.mat * (projZ1 * projZ1))) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sw2_projZ1_mul_projZ0, Matrix.zero_mul,
        Matrix.zero_mul]
    have h10z0 : projZ0 * (projZ1 * (ρ_ctrl.mat * (projZ0 * projZ0))) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sw2_projZ0_mul_projZ1, Matrix.zero_mul,
        Matrix.zero_mul]
    have h10z1 : projZ1 * (projZ1 * (ρ_ctrl.mat * (projZ0 * projZ1))) = 0 := by
      rw [sw2_projZ0_mul_projZ1, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have h11z0 : projZ0 * (projZ1 * (ρ_ctrl.mat * (projZ1 * projZ0))) = 0 := by
      rw [sw2_projZ1_mul_projZ0, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have h11 : projZ1 * (projZ1 * (ρ_ctrl.mat * (projZ1 * projZ1))) = (ρ_ctrl.mat 1 1) • projZ1 := by
      rw [sw2_projZ1_sq, ← Matrix.mul_assoc, sw2_projZ1_sq, ← Matrix.mul_assoc, sw2_projZ1_sandwich]
    rw [h00, h00z1, h01z0, h01z1, h10z0, h10z1, h11z0, h11]
    simp only [add_zero, zero_add, sw2_kronecker_zero_left, Matrix.smul_kronecker]
  refine ⟨⟨hwNonneg, hwSum, ?_⟩, ?_, ?_⟩
  · apply DensityState.ext
    rw [hDephEq]
    simp only [DensityState.mix, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, w,
      DensityState.kronecker, ket0State_mat_eq, ket1State_mat_eq, sw2_density_diag_real]
    rfl
  · rw [hDephEq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker]
    have hTrX0 : (pauliX * projZ0).trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two, pauliX, projZ0]
    have hTrX1 : (pauliX * projZ1).trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two, pauliX, projZ1]
    rw [hTrX0, hTrX1]
    simp
  · rw [hDephEq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.one_mul]
    have hTrM0 : (projXMinus * projZ0).trace = (1 / 2 : ℂ) := by
      simp [Matrix.trace, Fin.sum_univ_two, projXMinus, projZ0]
    have hTrM1 : (projXMinus * projZ1).trace = (1 / 2 : ℂ) := by
      simp [Matrix.trace, Fin.sum_univ_two, projXMinus, projZ1]
    have hTrB0 : (U0 * ρ_sys.mat * U0ᴴ).trace = 1 := branch0.trace_one
    have hTrB1 : (U1 * ρ_sys.mat * U1ᴴ).trace = 1 := branch1.trace_one
    rw [hTrM0, hTrM1, hTrB0, hTrB1, mul_one, mul_one]
    have hDiag0 := sw2_density_diag_real ρ_ctrl 0
    have hDiag1 := sw2_density_diag_real ρ_ctrl 1
    rw [← hDiag0, ← hDiag1]
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hSum := sw2_density_diag_sum ρ_ctrl
    have hHalf : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    rw [hHalf]
    linarith

/-! ### Exact Closed-Form Qubit Target (`ℂ² ⊗ ℂ²`) Coupling Equivalence & Pauli Witness -/

theorem sw3_anticomm_lin_sq {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAnti : A * B + B * A = 0) (ω g : ℝ) :
    ((ω : ℂ) • A + (g : ℂ) • B) * ((ω : ℂ) • A + (g : ℂ) • B) =
      ((ω ^ 2 + g ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hAB : B * A = -(A * B) := by
    have h := eq_neg_of_add_eq_zero_right hAnti
    exact h
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hA, hB, hAB, smul_smul,
    smul_neg]
  have hCancel : ((ω : ℂ) * (g : ℂ)) • (A * B) + -(((g : ℂ) * (ω : ℂ)) • (A * B)) = 0 := by
    rw [mul_comm (g : ℂ) (ω : ℂ), add_neg_cancel]
  rw [add_assoc, ← add_assoc (((ω : ℂ) * (g : ℂ)) • (A * B)), hCancel, zero_add,
    ← add_smul]
  congr 1
  push_cast
  ring

theorem sw3_exp_neg_i_t_lin_formula {M : Matrix (Fin 2) (Fin 2) ℂ} {r : ℝ}
    (hPos : 0 < r) (hSq : M * M = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (t : ℝ) :
    NormedSpace.exp (-(Complex.I * (t : ℂ)) • M) =
      (Real.cos (t * r) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * ((Real.sin (t * r) / r : ℝ) : ℂ)) • M := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := (r⁻¹ : ℂ) • M
  have hRNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hPos)
  have hQ : Q * Q = 1 := by
    dsimp [Q]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hSq, smul_smul]
    have hCoeff : (r⁻¹ : ℂ) * (r⁻¹ : ℂ) * ((r ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      field_simp [hRNe]
    rw [hCoeff, one_smul]
  have hExpEq : -(Complex.I * (t : ℂ)) • M = (Complex.I * ((-t * r : ℝ) : ℂ)) • Q := by
    dsimp [Q]
    rw [smul_smul]
    congr 1
    push_cast
    field_simp [hRNe]
    ring
  rw [hExpEq]
  change su2Exp Q (-t * r) = _
  rw [su2_exp_formula hQ (-t * r)]
  have hCos : Real.cos (-t * r) = Real.cos (t * r) := by
    rw [show -t * r = -(t * r) by ring, Real.cos_neg]
  have hSin : Real.sin (-t * r) = -Real.sin (t * r) := by
    rw [show -t * r = -(t * r) by ring, Real.sin_neg]
  rw [hCos, hSin]
  dsimp [Q]
  rw [smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  push_cast
  ring

theorem sw3_branch_evo_formulas {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAnti : A * B + B * A = 0)
    {ω g : ℝ} (hrPos : 0 < Real.sqrt (ω ^ 2 + g ^ 2)) (t : ℝ) :
    let r := Real.sqrt (ω ^ 2 + g ^ 2)
    sw3BranchEvoPlus A B ω g t =
      (Real.cos (t * r) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * ((Real.sin (t * r) / r : ℝ) : ℂ)) • ((ω : ℂ) • A + (g : ℂ) • B) ∧
    sw3BranchEvoMinus A B ω g t =
      (Real.cos (t * r) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * ((Real.sin (t * r) / r : ℝ) : ℂ)) • ((ω : ℂ) • A - (g : ℂ) • B) := by
  let r := Real.sqrt (ω ^ 2 + g ^ 2)
  have hSqR : r ^ 2 = ω ^ 2 + g ^ 2 := Real.sq_sqrt (by positivity)
  have hPlusSq : sw3BranchHamPlus A B ω g * sw3BranchHamPlus A B ω g =
      ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold sw3BranchHamPlus
    rw [sw3_anticomm_lin_sq hA hB hAnti ω g, hSqR]
  have hMinusSq : sw3BranchHamMinus A B ω g * sw3BranchHamMinus A B ω g =
      ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold sw3BranchHamMinus
    have hEq : (ω : ℂ) • A - (g : ℂ) • B = (ω : ℂ) • A + ((-g : ℝ) : ℂ) • B := by
      push_cast; rw [sub_eq_add_neg, neg_smul]
    rw [hEq, sw3_anticomm_lin_sq hA hB hAnti ω (-g)]
    simp [hSqR]
  refine ⟨sw3_exp_neg_i_t_lin_formula hrPos hPlusSq t,
    sw3_exp_neg_i_t_lin_formula hrPos hMinusSq t⟩

theorem sw3_invol_nonzero {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A * A = 1) (hB : B * B = 1) :
    B ≠ 0 ∧ A * B ≠ 0 := by
  have hBNe : B ≠ 0 := by
    intro h0
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      rw [← hB, h0, Matrix.zero_mul]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h1
    simp at h00
  have hABNe : A * B ≠ 0 := by
    intro h0
    have h1 : B = 0 := by
      calc B = 1 * B := (Matrix.one_mul B).symm
        _ = (A * A) * B := by rw [hA]
        _ = A * (A * B) := Matrix.mul_assoc A A B
        _ = A * 0 := by rw [h0]
        _ = 0 := Matrix.mul_zero A
    exact hBNe h1
  exact ⟨hBNe, hABNe⟩

theorem sw3_self_consistent_minus_postselect {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAnti : A * B + B * A = 0)
    {ω g : ℝ} (hrPos : 0 < Real.sqrt (ω ^ 2 + g ^ 2)) (t : ℝ) (v : Fin 2 → ℂ) :
    let r := Real.sqrt (ω ^ 2 + g ^ 2)
    sw2MinusPostselect (sw3SelfConsistentEvolution A B ω g t *ᵥ sw2PlusPrep v) =
      (-(Complex.I * ((Real.sin (t * r) * (g / r) : ℝ) : ℂ))) • (B *ᵥ v) := by
  intro r
  have hForm := sw3_branch_evo_formulas hA hB hAnti hrPos t
  have hsq : star ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    rw [hconj, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hDiff : sw3BranchEvoPlus A B ω g t - sw3BranchEvoMinus A B ω g t =
      (-(2 * Complex.I * ((Real.sin (t * r) * (g / r) : ℝ) : ℂ))) • B := by
    rw [hForm.1, hForm.2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    ring
  ext x
  rw [sw3_self_consistent_evolution_block_eq]
  simp only [sw2MinusPostselect, sw2PlusPrep, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.add_apply, Matrix.kronecker_apply, projZ0, projZ1,
    Fintype.sum_prod_type]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, one_mul]
  simp only [minusVec, plusVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, star_neg]
  have hS0 :
      star ((Real.sqrt 2 : ℂ)⁻¹) *
          ∑ y : Fin 2, (sw3BranchEvoPlus A B ω g t) x y * ((Real.sqrt 2 : ℂ)⁻¹ * v y) =
        (1 / 2 : ℂ) * ∑ y : Fin 2, (sw3BranchEvoPlus A B ω g t) x y * v y := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc star ((Real.sqrt 2 : ℂ)⁻¹) * ((sw3BranchEvoPlus A B ω g t) x y * ((Real.sqrt 2 : ℂ)⁻¹ * v y))
        = (star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹) *
            ((sw3BranchEvoPlus A B ω g t) x y * v y) := by ring
      _ = (1 / 2 : ℂ) * ((sw3BranchEvoPlus A B ω g t) x y * v y) := by rw [hsq]
  have hS1 :
      (-star ((Real.sqrt 2 : ℂ)⁻¹)) *
          ∑ y : Fin 2, (sw3BranchEvoMinus A B ω g t) x y * ((Real.sqrt 2 : ℂ)⁻¹ * v y) =
        -((1 / 2 : ℂ) * ∑ y : Fin 2, (sw3BranchEvoMinus A B ω g t) x y * v y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc (-star ((Real.sqrt 2 : ℂ)⁻¹)) *
          ((sw3BranchEvoMinus A B ω g t) x y * ((Real.sqrt 2 : ℂ)⁻¹ * v y))
        = -((star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹) *
            ((sw3BranchEvoMinus A B ω g t) x y * v y)) := by ring
      _ = -((1 / 2 : ℂ) * ((sw3BranchEvoMinus A B ω g t) x y * v y)) := by rw [hsq]
  rw [hS0, hS1, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
  have hSumDiff :
      ∑ y : Fin 2, ((sw3BranchEvoPlus A B ω g t) x y * v y -
          (sw3BranchEvoMinus A B ω g t) x y * v y) =
        ∑ y : Fin 2, (sw3BranchEvoPlus A B ω g t - sw3BranchEvoMinus A B ω g t) x y * v y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Matrix.sub_apply, sub_mul]
  rw [hSumDiff, hDiff]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem sw3_self_consistent_minus_prob {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hHermB : IsHermitian B) (hA : A * A = 1) (hB : B * B = 1) (hAnti : A * B + B * A = 0)
    {ω g : ℝ} (hrPos : 0 < Real.sqrt (ω ^ 2 + g ^ 2)) (t : ℝ)
    {v : Fin 2 → ℂ} (hv : star v ⬝ᵥ v = 1) :
    let w := sw2MinusPostselect (sw3SelfConsistentEvolution A B ω g t *ᵥ sw2PlusPrep v)
    (star w ⬝ᵥ w).re =
      (g ^ 2 / (ω ^ 2 + g ^ 2)) * (Real.sin (t * Real.sqrt (ω ^ 2 + g ^ 2))) ^ 2 := by
  intro w
  let r := Real.sqrt (ω ^ 2 + g ^ 2)
  let c : ℂ := -(Complex.I * ((Real.sin (t * r) * (g / r) : ℝ) : ℂ))
  have hw : w = c • (B *ᵥ v) := sw3_self_consistent_minus_postselect hA hB hAnti hrPos t v
  have hBvNorm : star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 1 := by
    calc star (B *ᵥ v) ⬝ᵥ (B *ᵥ v)
        = (star v ᵥ* Bᴴ) ⬝ᵥ (B *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Bᴴ *ᵥ (B *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ ((Bᴴ * B) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ ((B * B) *ᵥ v) := by rw [hHermB.eq]
      _ = star v ⬝ᵥ v := by rw [hB, Matrix.one_mulVec]
      _ = 1 := hv
  have hDot : star w ⬝ᵥ w = (star c * c) * 1 := by
    rw [hw]
    calc star (c • (B *ᵥ v)) ⬝ᵥ (c • (B *ᵥ v))
        = (star c • star (B *ᵥ v)) ⬝ᵥ (c • (B *ᵥ v)) := by rw [Pi.star_def, smul_star]
      _ = star c * (c * (star (B *ᵥ v) ⬝ᵥ (B *ᵥ v))) := by
          rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      _ = (star c * c) * 1 := by rw [hBvNorm]; ring
  have hStarC : star c * c = (((Real.sin (t * r) * (g / r)) ^ 2 : ℝ) : ℂ) := by
    dsimp [c]
    rw [star_neg, neg_mul_neg, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hI : (-Complex.I) * Complex.I = (1 : ℂ) := by
      calc (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
        _ = -(-1) := by rw [Complex.I_mul_I]
        _ = 1 := by ring
    calc ((-Complex.I) * ((Real.sin (t * r) * (g / r) : ℝ) : ℂ)) *
          (Complex.I * ((Real.sin (t * r) * (g / r) : ℝ) : ℂ))
        = ((-Complex.I) * Complex.I) *
            (((Real.sin (t * r) * (g / r) : ℝ) : ℂ) *
              ((Real.sin (t * r) * (g / r) : ℝ) : ℂ)) := by ring
      _ = ((Real.sin (t * r) * (g / r)) ^ 2 : ℝ) := by rw [hI, one_mul]; push_cast; ring
  rw [hDot, mul_one, hStarC, Complex.ofReal_re]
  have hRSq : r ^ 2 = ω ^ 2 + g ^ 2 := Real.sq_sqrt (by positivity)
  rw [← hRSq]
  ring

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for `sw3_grav_coupling_generates_indefinite_order_iff`. -/
structure SW3CoupledIndefiniteOrderIffSummary (A B : Matrix (Fin 2) (Fin 2) ℂ) (ω g t : ℝ) :
    Prop where
  branchHamNoncommIff :
    sw3BranchHamPlus A B ω g * sw3BranchHamMinus A B ω g ≠
      sw3BranchHamMinus A B ω g * sw3BranchHamPlus A B ω g ↔ g ≠ 0
  evolutionNonFactorIff :
    sw3SelfConsistentEvolution A B ω g t ≠
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sw3BranchEvoPlus A B ω g t ↔ g ≠ 0
  minusPostselectIff :
    (∃ v : Fin 2 → ℂ,
      sw2MinusPostselect (sw3SelfConsistentEvolution A B ω g t *ᵥ sw2PlusPrep v) ≠ 0) ↔ g ≠ 0
  branchAntiScalarityIff :
    ((∀ (P : TotalPreorder CausalOrderBranch),
        ¬ SafeOrder (sw3DynamicalOrderLive (sw3BranchEvoPlus A B ω g t)
          (sw3BranchEvoMinus A B ω g t)) P.le) ∧
      ¬ NestedProfiles (sw3DynamicalOrderLive (sw3BranchEvoPlus A B ω g t)
        (sw3BranchEvoMinus A B ω g t))) ↔ g ≠ 0

/-- **Dynamical Gravitational Coupling Generates Indefinite Causal Order Iff `g ≠ 0`
(`sw3_grav_coupling_generates_indefinite_order_iff`):**
For anticommuting Hermitian involutions `(A, B)` on `ℂ²` with `ω ≠ 0` and
`sin(t √(ω² + g²)) ≠ 0`, dynamical gravitational coupling `g ≠ 0` is equivalent to:
(1) non-commutativity of the emergent branch Hamiltonians `H_+` and `H_-`,
(2) non-factorizability of `U(ω, g, t) = exp(-i t H_tot(ω, g))`,
(3) nonzero `|+⟩ → |-⟩` postselected amplitude, and
(4) crossed-branch anti-scalarity of `sw3DynamicalOrderLive`. -/
theorem sw3_grav_coupling_generates_indefinite_order_iff
    {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAnti : A * B + B * A = 0)
    {ω g t : ℝ} (hOmega : ω ≠ 0)
    (hSin : Real.sin (t * Real.sqrt (ω ^ 2 + g ^ 2)) ≠ 0) :
    SW3CoupledIndefiniteOrderIffSummary A B ω g t := by
  have hrPos : 0 < Real.sqrt (ω ^ 2 + g ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hNonzero := sw3_invol_nonzero hA hB
  have hBNe : B ≠ 0 := hNonzero.1
  have hABNe : A * B ≠ 0 := hNonzero.2
  have hBA : B * A = -(A * B) := eq_neg_of_add_eq_zero_right hAnti
  have hHamComm :
      sw3BranchHamPlus A B ω g * sw3BranchHamMinus A B ω g -
          sw3BranchHamMinus A B ω g * sw3BranchHamPlus A B ω g =
        (-(4 * (ω : ℂ) * (g : ℂ))) • (A * B) := by
    unfold sw3BranchHamPlus sw3BranchHamMinus
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hBA,
      smul_neg, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hHamIff :
      sw3BranchHamPlus A B ω g * sw3BranchHamMinus A B ω g ≠
        sw3BranchHamMinus A B ω g * sw3BranchHamPlus A B ω g ↔ g ≠ 0 := by
    rw [ne_eq, ← sub_eq_zero, hHamComm]
    constructor
    · intro hNe hg0
      apply hNe
      rw [hg0]
      simp
    · intro hgNe h0
      apply hABNe
      have hScalar : -(4 * (ω : ℂ) * (g : ℂ)) ≠ 0 := by
        have hONe : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hOmega
        have hGNe : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgNe
        intro hSc
        rcases mul_eq_zero.mp (neg_eq_zero.mp hSc) with h4o | hG0
        · rcases mul_eq_zero.mp h4o with h4 | hO0
          · norm_num at h4
          · exact hONe hO0
        · exact hGNe hG0
      exact (smul_eq_zero.mp h0).resolve_left hScalar
  have hForm := sw3_branch_evo_formulas hA hB hAnti hrPos t
  let r := Real.sqrt (ω ^ 2 + g ^ 2)
  have hBranchDiffEq :
      sw3BranchEvoPlus A B ω g t - sw3BranchEvoMinus A B ω g t =
        (-(2 * Complex.I * ((Real.sin (t * r) * (g / r) : ℝ) : ℂ))) • B := by
    rw [hForm.1, hForm.2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    ring
  have hBranchNeIff : sw3BranchEvoPlus A B ω g t ≠ sw3BranchEvoMinus A B ω g t ↔ g ≠ 0 := by
    rw [ne_eq, ← sub_eq_zero, hBranchDiffEq]
    constructor
    · intro hNe hg0
      apply hNe
      rw [hg0]
      simp
    · intro hgNe h0
      apply hBNe
      have hScNe : -(2 * Complex.I * ((Real.sin (t * r) * (g / r) : ℝ) : ℂ)) ≠ 0 := by
        have hTerm : ((Real.sin (t * r) * (g / r) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_ne_zero hSin (div_ne_zero hgNe (ne_of_gt hrPos)))
        intro hSc
        have hM := neg_eq_zero.mp hSc
        rcases mul_eq_zero.mp hM with h2i | hT0
        · rcases mul_eq_zero.mp h2i with h2 | hI0
          · norm_num at h2
          · exact Complex.I_ne_zero hI0
        · exact hTerm hT0
      exact (smul_eq_zero.mp h0).resolve_left hScNe
  have hFactorIff :
      sw3SelfConsistentEvolution A B ω g t ≠
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sw3BranchEvoPlus A B ω g t ↔ g ≠ 0 := by
    rw [← hBranchNeIff, sw3_self_consistent_evolution_block_eq, ← sw2_projZ0_add_projZ1,
      Matrix.add_kronecker]
    constructor
    · intro hNe hEq
      apply hNe
      rw [hEq]
    · intro hNe hEq
      apply hNe
      ext i j
      have hEntry := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => M (1, i) (1, j)) hEq
      simpa [projZ0, projZ1, Matrix.kronecker_apply] using hEntry.symm
  have hPostIff :
      (∃ v : Fin 2 → ℂ,
        sw2MinusPostselect (sw3SelfConsistentEvolution A B ω g t *ᵥ sw2PlusPrep v) ≠ 0) ↔
        g ≠ 0 := by
    constructor
    · rintro ⟨v, hv⟩ hg0
      subst hg0
      exact hv ((sw3_zero_coupling_preserves_definite_order A B ω t).2.2.2.2.1 v)
    · intro hgNe
      have hScNe : -(Complex.I * ((Real.sin (t * r) * (g / r) : ℝ) : ℂ)) ≠ 0 := by
        have hTerm : ((Real.sin (t * r) * (g / r) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_ne_zero hSin (div_ne_zero hgNe (ne_of_gt hrPos)))
        exact neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hTerm)
      have hBV : ∃ v : Fin 2 → ℂ, B *ᵥ v ≠ 0 := by
        by_contra hAll
        push Not at hAll
        apply hBNe
        ext i j
        have hv := congrFun (hAll (Pi.single j 1)) i
        simpa [Matrix.mulVec_single, Pi.zero_apply] using hv
      rcases hBV with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [sw3_self_consistent_minus_postselect hA hB hAnti hrPos t v]
      intro h0
      apply hv
      ext i
      have hi := congrFun h0 i
      simpa [Pi.smul_apply, smul_eq_mul, hScNe] using hi
  have hAntiIff :
      ((∀ (P : TotalPreorder CausalOrderBranch),
          ¬ SafeOrder (sw3DynamicalOrderLive (sw3BranchEvoPlus A B ω g t)
            (sw3BranchEvoMinus A B ω g t)) P.le) ∧
        ¬ NestedProfiles (sw3DynamicalOrderLive (sw3BranchEvoPlus A B ω g t)
          (sw3BranchEvoMinus A B ω g t))) ↔ g ≠ 0 := by
    constructor
    · rintro ⟨hNoP, _⟩ hg0
      subst hg0
      obtain ⟨P, hSafe⟩ := (sw3_zero_coupling_preserves_definite_order A B ω t).2.2.2.2.2
      exact hNoP P hSafe
    · intro hgNe
      exact sw3_dynamicalOrderLive_refutes_scalar_of_ne (hBranchNeIff.mpr hgNe)
  exact
    { branchHamNoncommIff := hHamIff
      evolutionNonFactorIff := hFactorIff
      minusPostselectIff := hPostIff
      branchAntiScalarityIff := hAntiIff }

/-- **Concrete Non-Vacuous Pauli Dynamical Causal Superposition Witness
(`sw3_pauli_coupled_switch_witness`):**
With `(A = pauliX, B = pauliZ)`, `ω = 1`, `g = 2`, `t = π / (2 √5)`, the dynamically coupled
unitary `exp(-i t H_tot(1, 2))` starting from `|+⟩ ⊗ |0⟩` drives `P(|-⟩) = 4 / 5 > 1 / 2`
while refuting every scalar causal preorder. -/
theorem sw3_pauli_coupled_switch_witness :
    let ω : ℝ := 1
    let g : ℝ := 2
    let t : ℝ := Real.pi / (2 * Real.sqrt 5)
    let w := sw2MinusPostselect (sw3SelfConsistentEvolution pauliX pauliZ ω g t *ᵥ sw2PlusPrep ket0)
    IsUnitary (sw3SelfConsistentEvolution pauliX pauliZ ω g t) ∧
    (star w ⬝ᵥ w).re = (4 / 5 : ℝ) ∧
    (1 / 2 : ℝ) < (star w ⬝ᵥ w).re ∧
    ¬ NestedProfiles (sw3DynamicalOrderLive (sw3BranchEvoPlus pauliX pauliZ ω g t)
      (sw3BranchEvoMinus pauliX pauliZ ω g t)) := by
  let ω : ℝ := 1
  let g : ℝ := 2
  let t : ℝ := Real.pi / (2 * Real.sqrt 5)
  have hAnti : pauliX * pauliZ + pauliZ * pauliX = 0 := by
    rw [pauliX_mul_pauliZ, pauliZ_mul_pauliX]
    simp
  have hrEq : Real.sqrt (ω ^ 2 + g ^ 2) = Real.sqrt 5 := by
    congr 1; norm_num [ω, g]
  have hrPos : 0 < Real.sqrt (ω ^ 2 + g ^ 2) := by
    rw [hrEq]; exact Real.sqrt_pos.mpr (by norm_num)
  have hAngle : t * Real.sqrt (ω ^ 2 + g ^ 2) = Real.pi / 2 := by
    rw [hrEq]
    have hSqrt5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    dsimp [t]
    field_simp [hSqrt5]
  have hSin : Real.sin (t * Real.sqrt (ω ^ 2 + g ^ 2)) = 1 := by
    rw [hAngle, Real.sin_pi_div_two]
  have hProb := sw3_self_consistent_minus_prob pauliZ_isHermitian pauliX_sq pauliZ_sq hAnti
    hrPos t ket0_norm
  have hProbVal :
      (star (sw2MinusPostselect (sw3SelfConsistentEvolution pauliX pauliZ ω g t *ᵥ sw2PlusPrep ket0)) ⬝ᵥ
        sw2MinusPostselect (sw3SelfConsistentEvolution pauliX pauliZ ω g t *ᵥ sw2PlusPrep ket0)).re =
      (4 / 5 : ℝ) := by
    rw [hProb, hSin]
    norm_num [ω, g]
  have hUnit := (sw3_self_consistent_evolution_isUnitary pauliX_isHermitian pauliZ_isHermitian ω g t).1
  have hSinNe : Real.sin (t * Real.sqrt (ω ^ 2 + g ^ 2)) ≠ 0 := by
    rw [hSin]; exact one_ne_zero
  have hSummary := sw3_grav_coupling_generates_indefinite_order_iff
    pauliX_sq pauliZ_sq hAnti (ω := ω) (g := g) (t := t) one_ne_zero hSinNe
  have hAntiScalar := (hSummary.branchAntiScalarityIff.mpr (by norm_num [g])).2
  refine ⟨hUnit, hProbVal, ?_, hAntiScalar⟩
  linarith [hProbVal]

section SelfConsistentSwitchNonOverclaim

set_option genSizeOfSpec false in
/-- Configuration bundling coherent-state UV bounce resolution (`P_DYN_5`) and self-consistent
dynamical causal superposition on `ℂ² ⊗ ℂ²`. -/
structure SW3SelfConsistentCausalConfig where
  hbar : ℝ
  hHbar : 0 < hbar
  c : ℝ
  hC : 0 < c
  c1 : ℝ
  hC1 : 0 < c1
  sigma0 : ℝ
  hSigma0 : 0 < sigma0

def sw3CanonicalCausalBounceConfig : SW3SelfConsistentCausalConfig where
  hbar := 1
  hHbar := zero_lt_one
  c := 1
  hC := zero_lt_one
  c1 := 1
  hC1 := zero_lt_one
  sigma0 := 1
  hSigma0 := zero_lt_one

/-- Joint SW3 law uniting coherent-state `P_DYN_5` resolution and dynamical causal superposition. -/
def SW3SelfConsistentCausalLaw (cfg : SW3SelfConsistentCausalConfig) : Prop :=
  SW3FixedWidthObstructionSummary cfg.hbar cfg.sigma0 cfg.c1 ∧
  SW3CoherentBounceRecoverySummary cfg.hbar cfg.c cfg.c1 ∧
  (∀ ω t, (∃ (P : TotalPreorder CausalOrderBranch),
    SafeOrder (sw3DynamicalOrderLive (sw3BranchEvoPlus pauliX pauliZ ω 0 t)
      (sw3BranchEvoMinus pauliX pauliZ ω 0 t)) P.le)) ∧
  (1 / 2 : ℝ) <
    (star (sw2MinusPostselect (sw3SelfConsistentEvolution pauliX pauliZ 1 2
        (Real.pi / (2 * Real.sqrt 5)) *ᵥ sw2PlusPrep ket0)) ⬝ᵥ
      sw2MinusPostselect (sw3SelfConsistentEvolution pauliX pauliZ 1 2
        (Real.pi / (2 * Real.sqrt 5)) *ᵥ sw2PlusPrep ket0)).re

theorem sw3_selfConsistentCausalLaw_holds (cfg : SW3SelfConsistentCausalConfig) :
    SW3SelfConsistentCausalLaw cfg := by
  have hObs := sw3_fixed_width_prevents_zero_caustic_limit cfg.hbar cfg.sigma0 cfg.c1
    cfg.hHbar cfg.hSigma0 cfg.hC1
  have hRec := sw3_coherent_bounce_recovers_classical_caustic cfg.hbar cfg.c cfg.c1
    cfg.hHbar cfg.hC cfg.hC1
  have hZero : ∀ ω t, ∃ (P : TotalPreorder CausalOrderBranch),
      SafeOrder (sw3DynamicalOrderLive (sw3BranchEvoPlus pauliX pauliZ ω 0 t)
        (sw3BranchEvoMinus pauliX pauliZ ω 0 t)) P.le := fun ω t =>
    (sw3_zero_coupling_preserves_definite_order pauliX pauliZ ω t).2.2.2.2.2
  have hWit := sw3_pauli_coupled_switch_witness.2.2.1
  exact ⟨hObs, hRec, hZero, hWit⟩

theorem sw3_selfConsistentCausalLaw_inhabited :
    SW3SelfConsistentCausalLaw sw3CanonicalCausalBounceConfig :=
  sw3_selfConsistentCausalLaw_holds sw3CanonicalCausalBounceConfig

set_option genSizeOfSpec false in
/-- External specification for full 4D non-perturbative quantum-gravity path integral (Strong Wall 2). -/
structure SW3FourDQGPathIntegralSpec where
  actionScale : ℝ
  fourDQGPathIntegralExists : Prop

def sw3Unproved4DQGPathIntegral : SW3FourDQGPathIntegralSpec where
  actionScale := 1
  fourDQGPathIntegralExists := False

def SW3CausalLawWith4DQGPathIntegral (cfg : SW3SelfConsistentCausalConfig)
    (_ : SW3FourDQGPathIntegralSpec) : Prop :=
  SW3SelfConsistentCausalLaw cfg

def SW3FourDQGPathIntegralCertified (spec : SW3FourDQGPathIntegralSpec) : Prop :=
  spec.fourDQGPathIntegralExists

/-- **Non-Overclaim `ParamIndep` Lock (`sw3_self_consistent_switch_cannot_entail_4d_qg_path_integral`):**
Via `Becoming.Kernel.Modal.ParamIndep`, finite-dimensional coupled `ℂ² ⊗ H` switch unitaries
and 1D coherent-bounce scaling never entail existence of a full 4D quantum-gravity path integral. -/
theorem sw3_self_consistent_switch_cannot_entail_4d_qg_path_integral
    (spec : SW3FourDQGPathIntegralSpec) :
    ParamIndep SW3CausalLawWith4DQGPathIntegral ∧
    ¬ ∀ cfg s, SW3CausalLawWith4DQGPathIntegral cfg s → SW3FourDQGPathIntegralCertified s := by
  have hInd : ParamIndep SW3CausalLawWith4DQGPathIntegral := fun _ _ _ h => h
  have hWit : SW3CausalLawWith4DQGPathIntegral sw3CanonicalCausalBounceConfig spec :=
    sw3_selfConsistentCausalLaw_inhabited
  have hFail : ¬ SW3FourDQGPathIntegralCertified sw3Unproved4DQGPathIntegral := id
  exact ⟨hInd, hInd.cannot_entail
    (d := sw3CanonicalCausalBounceConfig) (v := spec) (v₀ := sw3Unproved4DQGPathIntegral)
    hWit hFail⟩

end SelfConsistentSwitchNonOverclaim

end

end MultiObserverQRFGluing
