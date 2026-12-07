import CFP9AnalyticFrontiers.PowersTypeIIIFactors
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Connes Cocycle Flow, Powers `R_λ` Cutoff Independence, & KMS-Strip Convexity (`TypeIIIQNEC.ConnesCocycleAndKMSStrip`)

Pillar 2 of `TypeIIIQNEC` (`CFP11`), building downward on `CFP9AnalyticFrontiers.PowersTypeIIIFactors`,
`QuantumFrontierFoundations.AlgebraicQFTAndModularFlow`, `QuantumOperatorLayer`, and Mathlib calculus.

1. **Abstract `ConnesCocycleFlow` & Algebraic Expectation Preservation:**
   - Defines `ConnesCocycleFlow (σ : ℝ → A → A)` (`u : ℝ → A`, unitarity `star (u s) * u s = 1`,
     `u s * star (u s) = 1`, `u 0 = 1`, and exact 1-cocycle law `u (s + t) = u s * σ s (u t)`).
   - Proves `cocycle_flow_intertwining` (`twistedFlow (s + t) a = twistedFlow s (twistedFlow t a)`)
     and `cocycle_flow_preserves_algebra_expectation` (cocycle conjugation preserves expectations
     of commuting/subalgebra observables).
2. **Concrete Matrix & Powers `R_λ` Connes Cocycle Construction:**
   - Defines `matrixComplexPower w s = ρ^{is}` for any `PosSpectralWitness w`, proves unitarity,
     group law, and witness-independence via `SpectralWitness.funcApply_eq_of_eq` (`cos`/`sin`).
   - Defines `matrixConnesCocycle hΨ hΩ s = ρ_Ψ^{is} * ρ_Ω^{-is}` for full-rank `IsPosDef`
     `DensityState n`, proving unitarity (`matrixConnesCocycle_unitary`) and the exact non-abelian
     1-cocycle identity `u_{s+t} = u_s * (ρ_Ω^{is} u_t ρ_Ω^{-is})` (`matrixConnesCocycle_law`).
   - Lifts local perturbations `(localPerturbSeq lam h0 k φk)` on `CFP9AnalyticFrontiers.PowersTypeIIIFactors`
     to level `n ≥ k`, proving `powersConnesCocycle_cutoff_independent`: tail Powers phases cancel
     identically so `matrixConnesCocycle` at cylinder cutoff `n ≥ k` equals `embedCylinderMat hkn`
     of the `k`-site cocycle and has identical `powersCylinderExpect` across all cutoffs `n ≥ k`.
3. **KMS-Strip Sum-Rule Convexity (`kms_strip_sum_rule_convexity`):**
   - Via Mathlib calculus (`HasDerivAt.tendsto_slope_zero_right`, `monotone_of_deriv_nonneg`,
     `Monotone.convexOn_univ_of_deriv`, `antitone_of_deriv_nonpos`), proves that any null-cut
     Araki relative entropy profile `f(λ)` obeying `f ≥ 0`, `f' ≤ 0` (Araki DPI), and the
     cocycle-flowed ANEC sum-rule lower bound on the KMS strip `-1/2 ≤ Im z ≤ 0` satisfies
     `f''(λ) ≥ 0` (`ConvexOn ℝ Set.univ f` and symmetric second-difference non-negativity).
-/

namespace TypeIIIQNEC

open scoped BigOperators Matrix
open Filter Topology
open QuantumOperatorLayer
open UmegakiDPI
open QuantumFrontierFoundations
open CFP9AnalyticFrontiers

/-! ## Section 1: Abstract `ConnesCocycleFlow` & Algebraic Expectation Preservation -/

section AbstractCocycle

set_option genSizeOfSpec false in
/-- **Connes Radon–Nikodym Cocycle Flow (`ConnesCocycleFlow`):**
A unitary 1-cocycle `u : ℝ → A` intertwining a reference flow `σ : ℝ → A → A`:
`star (u s) * u s = 1`, `u s * star (u s) = 1`, `u 0 = 1`, and `u (s + t) = u s * σ s (u t)`. -/
structure ConnesCocycleFlow {A : Type*} [Ring A] [StarRing A] (σ : ℝ → A → A) where
  u : ℝ → A
  unitary : ∀ s : ℝ, star (u s) * u s = 1 ∧ u s * star (u s) = 1
  u_zero : u 0 = 1
  cocycle : ∀ s t : ℝ, u (s + t) = u s * σ s (u t)

/-- The cocycle-intertwined flow `a ↦ u_s * σ_s(a) * (u_s)^*` satisfies the exact additive
group law whenever `σ` is a multiplicative `*-flow`. -/
theorem cocycle_flow_intertwining {A : Type*} [Ring A] [StarRing A]
    (σ : ℝ → A → A)
    (hσ_mul : ∀ s a b, σ s (a * b) = σ s a * σ s b)
    (hσ_star : ∀ s a, σ s (star a) = star (σ s a))
    (hσ_add : ∀ s t a, σ (s + t) a = σ s (σ t a))
    (flow : ConnesCocycleFlow σ) (s t : ℝ) (a : A) :
    flow.u (s + t) * σ (s + t) a * star (flow.u (s + t)) =
      flow.u s * σ s (flow.u t * σ t a * star (flow.u t)) * star (flow.u s) := by
  rw [flow.cocycle s t, hσ_add s t a, star_mul, ← hσ_star]
  simp only [hσ_mul, mul_assoc]

/-- **Algebraic Expectation Preservation (`cocycle_flow_preserves_algebra_expectation`):**
For any observable `a : A` commuting with the cocycle unitary `flow.u s` (e.g., `a ∈ A_λ` and
`flow.u s ∈ A_λ'`, or `a ∈ A_λ'` and `flow.u s ∈ A_λ`), conjugating by `flow.u s` preserves every
linear expectation `ω : A →ₗ[ℂ] ℂ`. -/
theorem cocycle_flow_preserves_algebra_expectation {A : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] {σ : ℝ → A → A} (flow : ConnesCocycleFlow σ)
    (ω : A →ₗ[ℂ] ℂ) (s : ℝ) (a : A) (hComm : flow.u s * a = a * flow.u s) :
    ω (flow.u s * a * star (flow.u s)) = ω a ∧
    ω (star (flow.u s) * a * flow.u s) = ω a := by
  have h1 : flow.u s * a * star (flow.u s) = a := by
    rw [hComm, mul_assoc, (flow.unitary s).2, mul_one]
  have hCommStar : star (flow.u s) * a = a * star (flow.u s) := by
    calc
      star (flow.u s) * a = star (flow.u s) * (a * 1) := by rw [mul_one]
      _ = star (flow.u s) * (a * (flow.u s * star (flow.u s))) := by
            rw [(flow.unitary s).2]
      _ = star (flow.u s) * ((a * flow.u s) * star (flow.u s)) := by simp only [mul_assoc]
      _ = star (flow.u s) * ((flow.u s * a) * star (flow.u s)) := by rw [hComm]
      _ = (star (flow.u s) * flow.u s) * a * star (flow.u s) := by simp only [mul_assoc]
      _ = a * star (flow.u s) := by rw [(flow.unitary s).1, one_mul]
  have h2 : star (flow.u s) * a * flow.u s = a := by
    rw [hCommStar, mul_assoc, (flow.unitary s).1, mul_one]
  exact ⟨congrArg ω h1, congrArg ω h2⟩

end AbstractCocycle

/-! ## Section 2: Concrete Matrix & Powers `R_λ` Connes Cocycle Construction -/

section MatrixAndPowersCocycle

/-- Complex power `A^{is} = exp(i s log A)` constructed from any `PosSpectralWitness A`. -/
noncomputable def matrixComplexPower {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) (s : ℝ) : Matrix n n ℂ :=
  w.U * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((s * Real.log (w.eigs k) : ℝ) : ℂ))) * w.Uᴴ

theorem matrixComplexPower_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) :
    matrixComplexPower w 0 = 1 := by
  unfold matrixComplexPower
  have hDiag : Matrix.diagonal (fun k =>
      Complex.exp (Complex.I * (((0 : ℝ) * Real.log (w.eigs k) : ℝ) : ℂ))) = 1 := by
    rw [← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext k
    simp
  rw [hDiag, Matrix.mul_one, w.unitary.2]

theorem matrixComplexPower_add {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) (s t : ℝ) :
    matrixComplexPower w (s + t) = matrixComplexPower w s * matrixComplexPower w t := by
  unfold matrixComplexPower
  calc
    w.U * Matrix.diagonal (fun k => Complex.exp (Complex.I * (((s + t) * Real.log (w.eigs k) : ℝ) : ℂ))) * w.Uᴴ
        = w.U * (Matrix.diagonal (fun k => Complex.exp (Complex.I * ((s * Real.log (w.eigs k) : ℝ) : ℂ))) *
            Matrix.diagonal (fun k => Complex.exp (Complex.I * ((t * Real.log (w.eigs k) : ℝ) : ℂ)))) * w.Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          apply congrArg Matrix.diagonal
          funext k
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
    _ = w.U * (Matrix.diagonal (fun k => Complex.exp (Complex.I * ((s * Real.log (w.eigs k) : ℝ) : ℂ))) *
          (w.Uᴴ * w.U) *
          Matrix.diagonal (fun k => Complex.exp (Complex.I * ((t * Real.log (w.eigs k) : ℝ) : ℂ)))) * w.Uᴴ := by
        rw [w.unitary.1, Matrix.mul_one]
    _ = (w.U * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((s * Real.log (w.eigs k) : ℝ) : ℂ))) * w.Uᴴ) *
          (w.U * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((t * Real.log (w.eigs k) : ℝ) : ℂ))) * w.Uᴴ) := by
        simp only [Matrix.mul_assoc]

theorem matrixComplexPower_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) (s : ℝ) :
    (matrixComplexPower w s)ᴴ = matrixComplexPower w (-s) := by
  unfold matrixComplexPower
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  apply congrArg Matrix.diagonal
  funext k
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

theorem matrixComplexPower_isUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) (s : ℝ) :
    IsUnitary (matrixComplexPower w s) := by
  constructor
  · rw [matrixComplexPower_conjTranspose, ← matrixComplexPower_add, neg_add_cancel,
      matrixComplexPower_zero]
  · rw [matrixComplexPower_conjTranspose, ← matrixComplexPower_add, add_neg_cancel,
      matrixComplexPower_zero]

/-- Witness-independence of `matrixComplexPower`: any two `PosSpectralWitness`es for the same
matrix `A` produce the exact same `matrixComplexPower w s`. -/
theorem matrixComplexPower_eq_of_witness {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w₁ w₂ : PosSpectralWitness A) (s : ℝ) :
    matrixComplexPower w₁ s = matrixComplexPower w₂ s := by
  let fc : ℝ → ℝ := fun x => Real.cos (s * Real.log x)
  let fs : ℝ → ℝ := fun x => Real.sin (s * Real.log x)
  have hSplit : ∀ w : PosSpectralWitness A,
      matrixComplexPower w s =
        w.toSpectralWitness.funcApply fc + Complex.I • w.toSpectralWitness.funcApply fs := by
    intro w
    unfold matrixComplexPower SpectralWitness.funcApply
    have hDiag : Matrix.diagonal (fun k => Complex.exp (Complex.I * ((s * Real.log (w.eigs k) : ℝ) : ℂ))) =
        Matrix.diagonal (fun k => (fc (w.eigs k) : ℂ)) +
          Complex.I • Matrix.diagonal (fun k => (fs (w.eigs k) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
          fc, fs]
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          mul_comm (Complex.I)]
      · simp [hij]
    rw [hDiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hSplit w₁, hSplit w₂,
    SpectralWitness.funcApply_eq_of_eq w₁.toSpectralWitness w₂.toSpectralWitness fc,
    SpectralWitness.funcApply_eq_of_eq w₁.toSpectralWitness w₂.toSpectralWitness fs]

/-- Explicit matrix Connes Radon–Nikodym cocycle `u_s = ρ_Ψ^{is} ρ_Ω^{-is}` for two full-rank
`IsPosDef` density states `Ψ, Ω`. -/
noncomputable def matrixConnesCocycle {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ Ω : DensityState n} (hΨ : IsPosDef Ψ.mat) (hΩ : IsPosDef Ω.mat) (s : ℝ) : Matrix n n ℂ :=
  matrixComplexPower (posSpectralWitnessOfPosDef hΨ) s *
    matrixComplexPower (posSpectralWitnessOfPosDef hΩ) (-s)

theorem matrixConnesCocycle_zero {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ Ω : DensityState n} (hΨ : IsPosDef Ψ.mat) (hΩ : IsPosDef Ω.mat) :
    matrixConnesCocycle hΨ hΩ 0 = 1 := by
  unfold matrixConnesCocycle
  rw [neg_zero, matrixComplexPower_zero, matrixComplexPower_zero, Matrix.one_mul]

/-- Unitarity of `matrixConnesCocycle hΨ hΩ s` (`u_s^* u_s = 1` and `u_s u_s^* = 1`). -/
theorem matrixConnesCocycle_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ Ω : DensityState n} (hΨ : IsPosDef Ψ.mat) (hΩ : IsPosDef Ω.mat) (s : ℝ) :
    IsUnitary (matrixConnesCocycle hΨ hΩ s) := by
  let uΨ := matrixComplexPower (posSpectralWitnessOfPosDef hΨ) s
  let uΩ := matrixComplexPower (posSpectralWitnessOfPosDef hΩ) (-s)
  have hUΨ := matrixComplexPower_isUnitary (posSpectralWitnessOfPosDef hΨ) s
  have hUΩ := matrixComplexPower_isUnitary (posSpectralWitnessOfPosDef hΩ) (-s)
  change (uΨ * uΩ)ᴴ * (uΨ * uΩ) = 1 ∧ (uΨ * uΩ) * (uΨ * uΩ)ᴴ = 1
  rw [Matrix.conjTranspose_mul]
  constructor
  · calc
      uΩᴴ * uΨᴴ * (uΨ * uΩ) = uΩᴴ * (uΨᴴ * uΨ) * uΩ := by simp only [Matrix.mul_assoc]
      _ = uΩᴴ * uΩ := by rw [hUΨ.1, Matrix.mul_one]
      _ = 1 := hUΩ.1
  · calc
      (uΨ * uΩ) * (uΩᴴ * uΨᴴ) = uΨ * (uΩ * uΩᴴ) * uΨᴴ := by simp only [Matrix.mul_assoc]
      _ = uΨ * uΨᴴ := by rw [hUΩ.2, Matrix.mul_one]
      _ = 1 := hUΨ.2

/-- **Exact Non-Abelian Matrix 1-Cocycle Law (`matrixConnesCocycle_law`):**
`u_{s+t} = u_s * (ρ_Ω^{is} u_t ρ_Ω^{-is})` for `u_s = ρ_Ψ^{is} ρ_Ω^{-is}`. -/
theorem matrixConnesCocycle_law {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ Ω : DensityState n} (hΨ : IsPosDef Ψ.mat) (hΩ : IsPosDef Ω.mat) (s t : ℝ) :
    matrixConnesCocycle hΨ hΩ (s + t) =
      matrixConnesCocycle hΨ hΩ s *
        (matrixComplexPower (posSpectralWitnessOfPosDef hΩ) s *
          matrixConnesCocycle hΨ hΩ t *
          matrixComplexPower (posSpectralWitnessOfPosDef hΩ) (-s)) := by
  let wΨ := posSpectralWitnessOfPosDef hΨ
  let wΩ := posSpectralWitnessOfPosDef hΩ
  change matrixComplexPower wΨ (s + t) * matrixComplexPower wΩ (-(s + t)) =
    (matrixComplexPower wΨ s * matrixComplexPower wΩ (-s)) *
      (matrixComplexPower wΩ s * (matrixComplexPower wΨ t * matrixComplexPower wΩ (-t)) *
        matrixComplexPower wΩ (-s))
  have hNeg : -(s + t) = (-t) + (-s) := by ring
  have hΩ_cancel : matrixComplexPower wΩ (-s) * matrixComplexPower wΩ s = 1 := by
    rw [← matrixComplexPower_add, neg_add_cancel, matrixComplexPower_zero]
  rw [matrixComplexPower_add wΨ s t, hNeg, matrixComplexPower_add wΩ (-t) (-s)]
  calc
    (matrixComplexPower wΨ s * matrixComplexPower wΨ t) *
        (matrixComplexPower wΩ (-t) * matrixComplexPower wΩ (-s))
        = matrixComplexPower wΨ s * 1 * (matrixComplexPower wΨ t * matrixComplexPower wΩ (-t)) *
            matrixComplexPower wΩ (-s) := by
          simp only [mul_one, Matrix.mul_assoc]
    _ = matrixComplexPower wΨ s * (matrixComplexPower wΩ (-s) * matrixComplexPower wΩ s) *
          (matrixComplexPower wΨ t * matrixComplexPower wΩ (-t)) * matrixComplexPower wΩ (-s) := by
        rw [hΩ_cancel]
    _ = (matrixComplexPower wΨ s * matrixComplexPower wΩ (-s)) *
          (matrixComplexPower wΩ s * (matrixComplexPower wΨ t * matrixComplexPower wΩ (-t)) *
            matrixComplexPower wΩ (-s)) := by
        simp only [Matrix.mul_assoc]

/-- Package `matrixConnesCocycle hΨ hΩ` as a `ConnesCocycleFlow` relative to `σ_s^Ω(X) = ρ_Ω^{is} X ρ_Ω^{-is}`. -/
noncomputable def matrixConnesCocycleFlow {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ Ω : DensityState n} (hΨ : IsPosDef Ψ.mat) (hΩ : IsPosDef Ω.mat) :
    ConnesCocycleFlow (fun s X =>
      matrixComplexPower (posSpectralWitnessOfPosDef hΩ) s * X *
        matrixComplexPower (posSpectralWitnessOfPosDef hΩ) (-s)) where
  u := matrixConnesCocycle hΨ hΩ
  unitary s := matrixConnesCocycle_unitary hΨ hΩ s
  u_zero := matrixConnesCocycle_zero hΨ hΩ
  cocycle := matrixConnesCocycle_law hΨ hΩ

/-- Explicit `PosSpectralWitness` for the `n`-site extension `(localPerturbSeq lam h0 k φk).state n`
(`k ≤ n`) of a full-rank `k`-site perturbation `φk`. -/
noncomputable def localPerturbSpectralWitness {lam : ℝ} (h0 : 0 < lam) {k n : ℕ} (hkn : k ≤ n)
    {φk : DensityState (QubitConfig k)} (hφ : IsPosDef φk.mat) :
    PosSpectralWitness ((localPerturbSeq lam h0 k φk).state n).mat :=
  let wφ := posSpectralWitnessOfPosDef hφ
  { U := embedCylinderMat hkn wφ.U
    unitary := by
      have hL : (embedCylinderMat hkn wφ.U)ᴴ * embedCylinderMat hkn wφ.U = 1 := by
        rw [embedCylinderMat_conjTranspose, ← embedCylinderMat_mul, wφ.unitary.1,
          embedCylinderMat_one]
      have hR : embedCylinderMat hkn wφ.U * (embedCylinderMat hkn wφ.U)ᴴ = 1 := by
        rw [embedCylinderMat_conjTranspose, ← embedCylinderMat_mul, wφ.unitary.2,
          embedCylinderMat_one]
      exact ⟨hL, hR⟩
    eigs := fun y => wφ.eigs (restrictConfig hkn y) * tailPowersWeight lam (tailConfig (n := k) y)
    pos := fun y => mul_pos (wφ.pos (restrictConfig hkn y))
      (Finset.prod_pos fun j _ => powersWeight_pos h0 _)
    decomp := by
      classical
      have hState : ((localPerturbSeq lam h0 k φk).state n).mat =
          (appendPowersChannel hkn lam h0).apply φk.mat := by
        simp [localPerturbSeq, dif_pos hkn, KrausChannel.applyDensity]
      rw [hState]
      ext y₁ y₂
      rw [appendPowersChannel_apply hkn lam h0, embedCylinderMat_conjTranspose, Matrix.mul_assoc,
        Matrix.mul_apply]
      simp_rw [Matrix.diagonal_mul, embedCylinderMat, Matrix.of_apply]
      rw [← (splitConfigEquiv hkn).symm.sum_comp, Fintype.sum_prod_type]
      have hTerm : ∀ (x : QubitConfig k) (t : TailIdx k n → Fin 2),
          (if tailConfig (n := k) y₁ = tailConfig (n := k) (joinConfig (x, t)) then
              wφ.U (restrictConfig hkn y₁) (restrictConfig hkn (joinConfig (x, t))) else 0) *
            (((wφ.eigs (restrictConfig hkn (joinConfig (x, t))) *
                tailPowersWeight lam (tailConfig (n := k) (joinConfig (x, t))) : ℝ) : ℂ) *
              (if tailConfig (n := k) (joinConfig (x, t)) = tailConfig (n := k) y₂ then
                wφ.Uᴴ (restrictConfig hkn (joinConfig (x, t))) (restrictConfig hkn y₂) else 0)) =
            if tailConfig (n := k) y₁ = t ∧ t = tailConfig (n := k) y₂ then
              (tailPowersWeight lam t : ℂ) *
                (wφ.U (restrictConfig hkn y₁) x * (wφ.eigs x : ℂ) * wφ.Uᴴ x (restrictConfig hkn y₂))
            else 0 := by
        intro x t
        rw [joinConfig_restrict _ _ hkn, joinConfig_tail _ _ hkn]
        by_cases h1 : tailConfig (n := k) y₁ = t
        · by_cases h2 : t = tailConfig (n := k) y₂
          · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Complex.ofReal_mul]
            ring
          · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero, mul_zero]
        · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
      have hSymm : ∀ p : QubitConfig k × (TailIdx k n → Fin 2),
          (splitConfigEquiv hkn).symm p = joinConfig p := fun _ => rfl
      simp_rw [hSymm, hTerm]
      rw [Finset.sum_comm]
      by_cases hy : tailConfig (n := k) y₁ = tailConfig (n := k) y₂
      · rw [if_pos hy, Finset.sum_eq_single (tailConfig (n := k) y₁)]
        · have hInner : (∑ x : QubitConfig k,
              if tailConfig (n := k) y₁ = tailConfig (n := k) y₁ ∧
                  tailConfig (n := k) y₁ = tailConfig (n := k) y₂ then
                (tailPowersWeight lam (tailConfig (n := k) y₁) : ℂ) *
                  (wφ.U (restrictConfig hkn y₁) x * (wφ.eigs x : ℂ) *
                    wφ.Uᴴ x (restrictConfig hkn y₂))
              else 0) =
              (tailPowersWeight lam (tailConfig (n := k) y₁) : ℂ) *
                (wφ.U * Matrix.diagonal (fun x => (wφ.eigs x : ℂ)) * wφ.Uᴴ)
                  (restrictConfig hkn y₁) (restrictConfig hkn y₂) := by
            simp only [hy, and_self, ↓reduceIte, ← Finset.mul_sum]
            rw [Matrix.mul_apply]
            simp_rw [Matrix.mul_diagonal]
          rw [hInner, ← wφ.decomp]
        · intro t _ ht
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [if_neg (fun h => ht h.1.symm)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg hy]
        symm
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun x _ => ?_
        rw [if_neg (fun h => hy (h.1.trans h.2))] }

theorem localPerturb_isPosDef {lam : ℝ} (h0 : 0 < lam) {k n : ℕ} (hkn : k ≤ n)
    {φk : DensityState (QubitConfig k)} (hφ : IsPosDef φk.mat) :
    IsPosDef ((localPerturbSeq lam h0 k φk).state n).mat := by
  let w := localPerturbSpectralWitness h0 hkn hφ
  refine ⟨((localPerturbSeq lam h0 k φk).state n).isHermitian, fun v hv => ?_⟩
  rw [w.decomp, quadForm_conj_right w.U (Matrix.diagonal fun x => (w.eigs x : ℂ)) v]
  have hw_ne : w.Uᴴ *ᵥ v ≠ 0 :=
    (show IsUnitary w.U from w.unitary).conjTranspose.mulVec_ne_zero hv
  exact (IsPosDef.diagonal w.pos).2 (w.Uᴴ *ᵥ v) hw_ne

theorem powersCylinderState_isPosDef {lam : ℝ} (h0 : 0 < lam) (n : ℕ) :
    IsPosDef (powersCylinderState lam h0 n).mat :=
  powersCylinderMat_isPosDef h0 n

/-- Canonical diagonal `PosSpectralWitness` for `powersCylinderMat lam n`. -/
noncomputable def powersCylinderSpectralWitness {lam : ℝ} (h0 : 0 < lam) (n : ℕ) :
    PosSpectralWitness (powersCylinderMat lam n) where
  U := 1
  unitary := isUnitary_one
  eigs := cylinderProdWeight lam
  pos := cylinderProdWeight_pos h0
  decomp := by
    rw [powersCylinderMat_eq_diagonal, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- **Powers `R_λ` Connes Cocycle UV-Cutoff Independence (`powersConnesCocycle_cutoff_independent`):**
For any local perturbation `φ_k` (`IsPosDef φk.mat`) on `k` sites embedded into the Powers
`R_λ` cylinder sequence `localPerturbSeq lam h0 k φk`:
1. At every cylinder cutoff `n ≥ k`, the matrix Connes cocycle `u_s^{(n)} = ψ_n^{is} ω_n^{-is}`
   equals `embedCylinderMat hkn (u_s^{(k)})` (the tail Powers phases `(w_tail)^{is} (w_tail)^{-is} = 1`
   cancel identically).
2. For any two cutoffs `n ≤ m` (`k ≤ n`), `embedCylinderMat hnm u_s^{(n)} = u_s^{(m)}`.
3. Every local `k`-site expectation `powersCylinderExpect lam n (embedCylinderMat hkn A * u_s^{(n)})`
   equals `powersCylinderExpect lam k (A * u_s^{(k)})`, strictly independent of cutoff `n ≥ k`. -/
theorem powersConnesCocycle_cutoff_independent {lam : ℝ} (h0 : 0 < lam) (k : ℕ)
    (φk : DensityState (QubitConfig k)) (hφ : IsPosDef φk.mat) (s : ℝ) :
    (∀ {n : ℕ} (hkn : k ≤ n),
      matrixConnesCocycle (localPerturb_isPosDef h0 hkn hφ) (powersCylinderState_isPosDef h0 n) s =
        embedCylinderMat hkn
          (matrixConnesCocycle hφ (powersCylinderState_isPosDef h0 k) s)) ∧
    (∀ {n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m),
      embedCylinderMat hnm
        (matrixConnesCocycle (localPerturb_isPosDef h0 hkn hφ) (powersCylinderState_isPosDef h0 n) s) =
        matrixConnesCocycle (localPerturb_isPosDef h0 (le_trans hkn hnm) hφ)
          (powersCylinderState_isPosDef h0 m) s) ∧
    (∀ {n : ℕ} (hkn : k ≤ n) (A : Matrix (QubitConfig k) (QubitConfig k) ℂ),
      powersCylinderExpect lam n (embedCylinderMat hkn A *
        matrixConnesCocycle (localPerturb_isPosDef h0 hkn hφ) (powersCylinderState_isPosDef h0 n) s) =
        powersCylinderExpect lam k (A *
          matrixConnesCocycle hφ (powersCylinderState_isPosDef h0 k) s)) := by
  have hMain : ∀ {n : ℕ} (hkn : k ≤ n),
      matrixConnesCocycle (localPerturb_isPosDef h0 hkn hφ) (powersCylinderState_isPosDef h0 n) s =
        embedCylinderMat hkn (matrixConnesCocycle hφ (powersCylinderState_isPosDef h0 k) s) := by
    classical
    intro n hkn
    let wφ := posSpectralWitnessOfPosDef hφ
    let wωk := powersCylinderSpectralWitness h0 k
    let wψn := localPerturbSpectralWitness h0 hkn hφ
    let wωn := powersCylinderSpectralWitness h0 n
    have hψn_eq : matrixComplexPower (posSpectralWitnessOfPosDef (localPerturb_isPosDef h0 hkn hφ)) s =
        matrixComplexPower wψn s := matrixComplexPower_eq_of_witness _ wψn s
    have hωn_eq : matrixComplexPower (posSpectralWitnessOfPosDef (powersCylinderState_isPosDef h0 n)) (-s) =
        matrixComplexPower wωn (-s) := matrixComplexPower_eq_of_witness _ wωn (-s)
    have hωk_eq : matrixComplexPower (posSpectralWitnessOfPosDef (powersCylinderState_isPosDef h0 k)) (-s) =
        matrixComplexPower wωk (-s) := matrixComplexPower_eq_of_witness _ wωk (-s)
    unfold matrixConnesCocycle
    rw [hψn_eq, hωn_eq, hωk_eq]
    ext y₁ y₂
    unfold matrixComplexPower
    simp only [wωn, powersCylinderSpectralWitness, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.mul_diagonal, wψn, localPerturbSpectralWitness]
    rw [embedCylinderMat_conjTranspose]
    have hMatLHS :
        (embedCylinderMat hkn wφ.U *
            Matrix.diagonal (fun y => Complex.exp (Complex.I * ((s * Real.log (wφ.eigs (restrictConfig hkn y) *
              tailPowersWeight lam (tailConfig (n := k) y)) : ℝ) : ℂ))) *
            embedCylinderMat hkn wφ.Uᴴ) y₁ y₂ =
          ∑ x : QubitConfig k, ∑ t : TailIdx k n → Fin 2,
            (if tailConfig (n := k) y₁ = tailConfig (n := k) (joinConfig (x, t)) then
                wφ.U (restrictConfig hkn y₁) (restrictConfig hkn (joinConfig (x, t))) else 0) *
              (Complex.exp (Complex.I * ((s * Real.log (wφ.eigs (restrictConfig hkn (joinConfig (x, t))) *
                tailPowersWeight lam (tailConfig (n := k) (joinConfig (x, t)))) : ℝ) : ℂ)) *
                (if tailConfig (n := k) (joinConfig (x, t)) = tailConfig (n := k) y₂ then
                  wφ.Uᴴ (restrictConfig hkn (joinConfig (x, t))) (restrictConfig hkn y₂) else 0)) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [Matrix.diagonal_mul, embedCylinderMat, Matrix.of_apply]
      rw [← (splitConfigEquiv hkn).symm.sum_comp, Fintype.sum_prod_type]
      rfl
    have hTailPos : ∀ y : QubitConfig n, 0 < tailPowersWeight lam (tailConfig (n := k) y) :=
      fun y => Finset.prod_pos fun j _ => powersWeight_pos h0 _
    have hProdPhase : ∀ y : QubitConfig n,
        Complex.exp (Complex.I * ((s * Real.log (wφ.eigs (restrictConfig hkn y) *
            tailPowersWeight lam (tailConfig (n := k) y)) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((s * Real.log (wφ.eigs (restrictConfig hkn y)) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((s * Real.log (tailPowersWeight lam (tailConfig (n := k) y)) : ℝ) : ℂ)) := by
      intro y
      rw [Real.log_mul (wφ.pos _).ne' (hTailPos y).ne', ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hCancelPhase : ∀ y : QubitConfig n,
        Complex.exp (Complex.I * ((s * Real.log (tailPowersWeight lam (tailConfig (n := k) y)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-s * Real.log (cylinderProdWeight lam y) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-s * Real.log (cylinderProdWeight lam (restrictConfig hkn y)) : ℝ) : ℂ)) := by
      intro y
      have hSplit : cylinderProdWeight lam y =
          cylinderProdWeight lam (restrictConfig hkn y) * tailPowersWeight lam (tailConfig (n := k) y) :=
        cylinderProdWeight_split hkn y
      rw [hSplit, Real.log_mul (cylinderProdWeight_pos h0 _).ne' (hTailPos y).ne',
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hTerm : ∀ (x : QubitConfig k) (t : TailIdx k n → Fin 2),
        (if tailConfig (n := k) y₁ = tailConfig (n := k) (joinConfig (x, t)) then
            wφ.U (restrictConfig hkn y₁) (restrictConfig hkn (joinConfig (x, t))) else 0) *
          (Complex.exp (Complex.I * ((s * Real.log (wφ.eigs (restrictConfig hkn (joinConfig (x, t))) *
            tailPowersWeight lam (tailConfig (n := k) (joinConfig (x, t)))) : ℝ) : ℂ)) *
            (if tailConfig (n := k) (joinConfig (x, t)) = tailConfig (n := k) y₂ then
              wφ.Uᴴ (restrictConfig hkn (joinConfig (x, t))) (restrictConfig hkn y₂) else 0)) =
          if tailConfig (n := k) y₁ = t ∧ t = tailConfig (n := k) y₂ then
            Complex.exp (Complex.I * ((s * Real.log (tailPowersWeight lam t) : ℝ) : ℂ)) *
              (wφ.U (restrictConfig hkn y₁) x *
                Complex.exp (Complex.I * ((s * Real.log (wφ.eigs x) : ℝ) : ℂ)) *
                wφ.Uᴴ x (restrictConfig hkn y₂))
          else 0 := by
      intro x t
      rw [hProdPhase (joinConfig (x, t)), joinConfig_restrict _ _ hkn, joinConfig_tail _ _ hkn]
      by_cases h1 : tailConfig (n := k) y₁ = t
      · by_cases h2 : t = tailConfig (n := k) y₂
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
          ring
        · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero, mul_zero]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
    have hSumSwap :
        (∑ x : QubitConfig k, ∑ t : TailIdx k n → Fin 2,
          (if tailConfig (n := k) y₁ = tailConfig (n := k) (joinConfig (x, t)) then
              wφ.U (restrictConfig hkn y₁) (restrictConfig hkn (joinConfig (x, t))) else 0) *
            (Complex.exp (Complex.I * ((s * Real.log (wφ.eigs (restrictConfig hkn (joinConfig (x, t))) *
              tailPowersWeight lam (tailConfig (n := k) (joinConfig (x, t)))) : ℝ) : ℂ)) *
              (if tailConfig (n := k) (joinConfig (x, t)) = tailConfig (n := k) y₂ then
                wφ.Uᴴ (restrictConfig hkn (joinConfig (x, t))) (restrictConfig hkn y₂) else 0))) *
          Complex.exp (Complex.I * ((-s * Real.log (cylinderProdWeight lam y₂) : ℝ) : ℂ)) =
        if tailConfig (n := k) y₁ = tailConfig (n := k) y₂ then
          (∑ x : QubitConfig k,
            wφ.U (restrictConfig hkn y₁) x *
              Complex.exp (Complex.I * ((s * Real.log (wφ.eigs x) : ℝ) : ℂ)) *
              wφ.Uᴴ x (restrictConfig hkn y₂)) *
            Complex.exp (Complex.I * ((-s * Real.log (cylinderProdWeight lam (restrictConfig hkn y₂)) : ℝ) : ℂ))
        else 0 := by
      simp_rw [hTerm]
      rw [Finset.sum_comm]
      by_cases hy : tailConfig (n := k) y₁ = tailConfig (n := k) y₂
      · rw [if_pos hy, Finset.sum_eq_single (tailConfig (n := k) y₁)]
        · have hInner : (∑ x : QubitConfig k,
              if tailConfig (n := k) y₁ = tailConfig (n := k) y₁ ∧
                  tailConfig (n := k) y₁ = tailConfig (n := k) y₂ then
                Complex.exp (Complex.I * ((s * Real.log (tailPowersWeight lam (tailConfig (n := k) y₁)) : ℝ) : ℂ)) *
                  (wφ.U (restrictConfig hkn y₁) x *
                    Complex.exp (Complex.I * ((s * Real.log (wφ.eigs x) : ℝ) : ℂ)) *
                    wφ.Uᴴ x (restrictConfig hkn y₂))
              else 0) =
              Complex.exp (Complex.I * ((s * Real.log (tailPowersWeight lam (tailConfig (n := k) y₂)) : ℝ) : ℂ)) *
                ∑ x : QubitConfig k,
                  wφ.U (restrictConfig hkn y₁) x *
                    Complex.exp (Complex.I * ((s * Real.log (wφ.eigs x) : ℝ) : ℂ)) *
                    wφ.Uᴴ x (restrictConfig hkn y₂) := by
            simp only [hy, and_self, ↓reduceIte, ← Finset.mul_sum]
          rw [hInner, mul_assoc, mul_left_comm, hCancelPhase y₂]
        · intro t _ ht
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [if_neg (fun h => ht h.1.symm)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg hy]
        have hZero : (∑ t : TailIdx k n → Fin 2, ∑ x : QubitConfig k,
            if tailConfig (n := k) y₁ = t ∧ t = tailConfig (n := k) y₂ then
              Complex.exp (Complex.I * ((s * Real.log (tailPowersWeight lam t) : ℝ) : ℂ)) *
                (wφ.U (restrictConfig hkn y₁) x *
                  Complex.exp (Complex.I * ((s * Real.log (wφ.eigs x) : ℝ) : ℂ)) *
                  wφ.Uᴴ x (restrictConfig hkn y₂))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun x _ => ?_
          rw [if_neg (fun h => hy (h.1.trans h.2))]
        rw [hZero, zero_mul]
    dsimp only [wφ] at hMatLHS
    rw [hMatLHS, hSumSwap, embedCylinderMat, Matrix.of_apply]
    by_cases hy : tailConfig (n := k) y₁ = tailConfig (n := k) y₂
    · rw [if_pos hy, if_pos hy]
      simp only [wωk, powersCylinderSpectralWitness, Matrix.one_mul, Matrix.conjTranspose_one,
        Matrix.mul_one]
      rw [Matrix.mul_diagonal, Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal]
      rfl
    · rw [if_neg hy, if_neg hy]
  refine ⟨hMain, ?_, ?_⟩
  · intro n m hkn hnm
    rw [hMain hkn, hMain (le_trans hkn hnm)]
    exact embedCylinderMat_trans hkn hnm _
  · intro n hkn A
    rw [hMain hkn, ← embedCylinderMat_mul hkn A _, powersCylinderExpect_embed h0 hkn]

end MatrixAndPowersCocycle

/-! ## Section 3: KMS-Strip Sum-Rule Convexity (`kms_strip_sum_rule_convexity`) -/

section KMSStripConvexity

/-- **KMS-Strip Sum-Rule Convexity (`kms_strip_sum_rule_convexity`):**
For any null-cut Araki relative entropy profile `f(λ) = S_rel(Ψ ‖ Ω ; A_λ)` with first and
second derivatives `f', f'' : ℝ → ℝ` obeying:
1. `0 ≤ f x` (Klein/Araki relative entropy non-negativity),
2. `HasDerivAt f (f' x) x` and `f' x ≤ 0` (Araki DPI along nested null cuts),
3. `HasDerivAt f' (f'' x) x`, and
4. the KMS-strip (`-1/2 ≤ Im z ≤ 0`) cocycle-flowed ANEC sum-rule lower bound
   `w * stripANEC (-1/2) x * h ≤ f' (x + h) - f' x` for all `h > 0` where `0 ≤ w` and
   `0 ≤ stripANEC y x` (`-1/2 ≤ y ≤ 0`) from `⟨Ψ_s | P_λ | Ψ_s⟩ ≥ 0`:

Mathlib calculus (`HasDerivAt.tendsto_slope_zero_right`, `monotone_of_deriv_nonneg`,
`Monotone.convexOn_univ_of_deriv`, `antitone_of_deriv_nonpos`) yields:
- `w * stripANEC (-1/2) x ≤ f'' x` and `0 ≤ f'' x` for all `x : ℝ`,
- `Antitone f` and `Monotone f'`,
- `ConvexOn ℝ Set.univ f`, and
- symmetric second-difference convexity `2 * f x ≤ f (x - h) + f (x + h)`. -/
theorem kms_strip_sum_rule_convexity
    (f f' f'' : ℝ → ℝ) (w : ℝ) (stripANEC : ℝ → ℝ → ℝ)
    (hw : 0 ≤ w)
    (hStripPos : ∀ y : ℝ, -1 / 2 ≤ y → y ≤ 0 → ∀ x : ℝ, 0 ≤ stripANEC y x)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hf' : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf'_nonpos : ∀ x : ℝ, f' x ≤ 0)
    (hf'' : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hSumRule : ∀ x h : ℝ, 0 < h →
      w * stripANEC (-1 / 2) x * h ≤ f' (x + h) - f' x) :
    (∀ x : ℝ, w * stripANEC (-1 / 2) x ≤ f'' x) ∧
    (∀ x : ℝ, 0 ≤ f'' x) ∧
    Antitone f ∧
    Monotone f' ∧
    ConvexOn ℝ Set.univ f ∧
    (∀ x h : ℝ, 0 ≤ f x ∧ 2 * f x ≤ f (x - h) + f (x + h)) := by
  have hLower : ∀ x : ℝ, w * stripANEC (-1 / 2) x ≤ f'' x := by
    intro x
    have hTend : Tendsto (fun h : ℝ => h⁻¹ • (f' (x + h) - f' x)) (𝓝[>] 0) (𝓝 (f'' x)) :=
      (hf'' x).tendsto_slope_zero_right
    have hEv : ∀ᶠ h : ℝ in 𝓝[>] 0, w * stripANEC (-1 / 2) x ≤ h⁻¹ • (f' (x + h) - f' x) := by
      refine eventually_mem_nhdsWithin.mono fun h hh => ?_
      have hpos : 0 < h := hh
      have hMul : w * stripANEC (-1 / 2) x * h ≤ f' (x + h) - f' x := hSumRule x h hpos
      change w * stripANEC (-1 / 2) x ≤ h⁻¹ * (f' (x + h) - f' x)
      calc
        w * stripANEC (-1 / 2) x
            = h⁻¹ * (w * stripANEC (-1 / 2) x * h) := by field_simp [hpos.ne']
        _ ≤ h⁻¹ * (f' (x + h) - f' x) :=
            mul_le_mul_of_nonneg_left hMul (inv_nonneg.mpr hpos.le)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hTend hEv
  have hNonneg2 : ∀ x : ℝ, 0 ≤ f'' x := by
    intro x
    have hANEC : 0 ≤ w * stripANEC (-1 / 2) x :=
      mul_nonneg hw (hStripPos (-1 / 2) (by norm_num) (by norm_num) x)
    exact le_trans hANEC (hLower x)
  have hf_diff : Differentiable ℝ f := fun x => (hf' x).differentiableAt
  have hf'_diff : Differentiable ℝ f' := fun x => (hf'' x).differentiableAt
  have hDeriv_eq : deriv f = f' := funext fun x => (hf' x).deriv
  have hDeriv2_eq : deriv f' = f'' := funext fun x => (hf'' x).deriv
  have hAnti : Antitone f :=
    antitone_of_deriv_nonpos hf_diff (fun x => by rw [hDeriv_eq]; exact hf'_nonpos x)
  have hMono : Monotone f' :=
    monotone_of_deriv_nonneg hf'_diff (fun x => by rw [hDeriv2_eq]; exact hNonneg2 x)
  have hConv : ConvexOn ℝ Set.univ f :=
    Monotone.convexOn_univ_of_deriv hf_diff (by rw [hDeriv_eq]; exact hMono)
  have hMid : ∀ x h : ℝ, 0 ≤ f x ∧ 2 * f x ≤ f (x - h) + f (x + h) := by
    intro x h
    refine ⟨hf_nonneg x, ?_⟩
    have hInequality := hConv.2 (Set.mem_univ (x - h)) (Set.mem_univ (x + h))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hMidArg : (1 / 2 : ℝ) • (x - h) + (1 / 2 : ℝ) • (x + h) = x := by
      simp only [smul_eq_mul]
      ring
    rw [hMidArg] at hInequality
    simp only [smul_eq_mul] at hInequality
    linarith
  exact ⟨hLower, hNonneg2, hAnti, hMono, hConv, hMid⟩

end KMSStripConvexity

end TypeIIIQNEC
