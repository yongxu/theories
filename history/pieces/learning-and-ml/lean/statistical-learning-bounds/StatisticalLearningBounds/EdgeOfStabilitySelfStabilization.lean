import RealDynamics.FrobeniusResidual
import StatisticalLearningBounds.FlatnessStability
import StatisticalLearningBounds.MaxMarginOptimizerGeometry
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Non-Homogeneous Edge-of-Stability Self-Stabilization & Central Flow (`StatisticalLearningBounds.EdgeOfStabilitySelfStabilization`)

Formalizes the local 3rd-order non-homogeneous Edge-of-Stability (EoS) mechanism (Damian–Nichani–Lee
2023) and Central Flow effective-drift equilibrium (Cohen et al. ICLR 2025) over Mathlib's real
symmetric matrix spectral theory:

## Main Results

1. **Spectral Sharpness (`eos_sharpness`, `eos_sharpness_ge_rayleigh`, `eos_sharpness_eq_top_eigval`):**
   - Defines `eos_sharpness H hH hd := hH.eigenvalues₀ 0` as the top eigenvalue of a real
     symmetric `d × d` Hessian `H` (`1 ≤ d`).
   - Proves the Rayleigh upper bound `eucDot u (H *ᵥ u) ≤ eos_sharpness H hH hd` for every unit
     vector `u` and exhibits attainment at the top orthonormal eigenvector.

2. **Hellmann–Feynman & Cubic Sharpness Derivative (`eos_top_eigval_deriv_eq_cubic`, `eos_sharpness_deriv_eq_cubic`, `eos_cubic_sharpness_deriv`):**
   - Along any differentiable family of matrices `H t` symmetric at `t₀` and differentiable unit
     eigenvector curve `u t`, proves `λ'(t₀) = ⟨u(t₀), H'(t₀) u(t₀)⟩ = ⟨∇S, v⟩`.

3. **Local Non-Homogeneous Cubic Self-Stabilization (`eos_cubic_self_stabilization_step`, `eos_self_stabilization_restores_below_threshold`):**
   - For the coupled 3rd-order local dynamics `(x_t, z_t)` with `S_t = S₀ + ⟨gS, z_t⟩`,
     `x_{t+1} = (1 - η S_t) x_t`, `z_{t+1} = z_t - η gPerp - (η / 2) x_t² gS`, and `gS ≠ 0`
     (with NO homogeneity assumption), proves exact sharpness drop
     `-η ⟨gS, gPerp⟩ - (η / 2) x_t² ‖gS‖²`, sign alternation and strict amplification when
     `2 / η < S_t`, and finite-step restoration strictly below `2 / η` whenever `2 / η < S₀` and
     `x₀ ≠ 0`.

4. **Central Flow Equilibrium & Projected-Gradient Descent (`eos_central_flow_equilibrium_variance`, `eos_central_flow_effective_drift`, `eos_central_flow_strict_loss_descent`):**
   - Defines `eos_centralFlowDrift η g gS σSq := -(η • (g + ((1 / 2) * σSq) • gS))`, proves
     tangency `⟨gS, v_CF⟩ = 0 ↔ σ² = (-2 ⟨gS, g⟩) / ‖gS‖² > 0` under progressive sharpening
     `⟨gS, g⟩ < 0`, proves identity with `-η • P_{gS⊥}(g)`, and proves strict loss descent when
     `g` is not collinear with `gS`.
-/

namespace StatisticalLearningBounds.EdgeOfStabilitySelfStabilization

open PassThrough StatisticalLearningBounds.MaxMarginOptimizerGeometry
open Matrix Filter
open scoped BigOperators Topology RealInnerProductSpace
open Classical

/-! ## 1. Spectral Sharpness & Rayleigh Bound -/

/-- Spectral sharpness `λ_max(H) = hH.eigenvalues₀ 0` of a real symmetric `d × d` Hessian matrix
`H` with `1 ≤ d`. -/
noncomputable def eos_sharpness {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (hd : 1 ≤ d) : ℝ :=
  hH.eigenvalues₀ ⟨0, by simpa using hd⟩

/-- **Rayleigh Upper Bound (`eos_sharpness_ge_rayleigh`):**
For any real symmetric `d × d` matrix `H` (`1 ≤ d`) and unit vector `u` (`eucNorm u = 1`), the
Rayleigh quotient `eucDot u (H *ᵥ u)` is bounded above by `eos_sharpness H hH hd`. -/
theorem eos_sharpness_ge_rayleigh {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (hd : 1 ≤ d) (u : Fin d → ℝ) (hu : eucNorm u = 1) :
    eucDot u (H *ᵥ u) ≤ eos_sharpness H hH hd := by
  have hSym : ∀ i j : Fin d, H i j = H j i := fun i j => by
    have h := congrFun (congrFun hH.eq j) i
    simpa [Matrix.conjTranspose_apply] using h
  have hAdj : ∀ v w : Fin d → ℝ, eucDot v (H *ᵥ w) = eucDot (H *ᵥ v) w := by
    intro v w
    unfold eucDot
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hSym i j]
    ring
  let b := hH.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
  have hBi : ∀ i : Fin d,
      ⟪b i, WithLp.toLp 2 (H *ᵥ u)⟫ = hH.eigenvalues i * ⟪b i, x⟫ := by
    intro i
    have h1 : ⟪b i, WithLp.toLp 2 (H *ᵥ u)⟫ = eucDot ⇑(b i) (H *ᵥ u) := by
      have hEq : WithLp.toLp 2 ⇑(b i) = b i := rfl
      rw [← hEq, toLp_inner_eq_eucDot]
    have h2 : eucDot ⇑(b i) u = ⟪b i, x⟫ := by
      have hEq : WithLp.toLp 2 ⇑(b i) = b i := rfl
      rw [← toLp_inner_eq_eucDot, hEq]
    rw [h1, hAdj, hH.mulVec_eigenvectorBasis i, eucDot_smul_left, h2]
  have hQuad : eucDot u (H *ᵥ u) = ∑ i : Fin d, hH.eigenvalues i * ⟪b i, x⟫ ^ 2 := by
    rw [← toLp_inner_eq_eucDot u (H *ᵥ u), ← b.sum_inner_mul_inner x (WithLp.toLp 2 (H *ᵥ u))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hBi i, real_inner_comm x (b i)]
    ring
  have hEigLe : ∀ i : Fin d, hH.eigenvalues i ≤ eos_sharpness H hH hd := fun i => by
    unfold Matrix.IsHermitian.eigenvalues eos_sharpness
    exact hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  calc eucDot u (H *ᵥ u)
      = ∑ i : Fin d, hH.eigenvalues i * ⟪b i, x⟫ ^ 2 := hQuad
    _ ≤ ∑ i : Fin d, eos_sharpness H hH hd * ⟪b i, x⟫ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hEigLe i) (sq_nonneg _)
    _ = eos_sharpness H hH hd * ∑ i : Fin d, ⟪b i, x⟫ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = eos_sharpness H hH hd := by
        rw [b.sum_sq_inner_right x, eucSpace_norm_eq_eucNorm u, hu, one_pow, mul_one]

/-- **Top Eigenvector Attainment (`eos_sharpness_eq_top_eigval`):**
For any real symmetric `d × d` matrix `H` with `1 ≤ d`, there exists a unit eigenvector `u`
attaining `H *ᵥ u = eos_sharpness H hH hd • u` and `eucDot u (H *ᵥ u) = eos_sharpness H hH hd`. -/
theorem eos_sharpness_eq_top_eigval {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) (hd : 1 ≤ d) :
    ∃ u : Fin d → ℝ,
      eucNorm u = 1 ∧
      H *ᵥ u = eos_sharpness H hH hd • u ∧
      eucDot u (H *ᵥ u) = eos_sharpness H hH hd := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let i₀ : Fin d := e ⟨0, by simpa using hd⟩
  let u : Fin d → ℝ := ⇑(hH.eigenvectorBasis i₀)
  have hUnit : eucNorm u = 1 := by
    rw [← eucSpace_norm_eq_eucNorm u]
    change ‖hH.eigenvectorBasis i₀‖ = 1
    exact hH.eigenvectorBasis.orthonormal.1 i₀
  have hEig : hH.eigenvalues i₀ = eos_sharpness H hH hd := by
    unfold Matrix.IsHermitian.eigenvalues eos_sharpness
    rw [show (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm i₀ =
      ⟨0, by simpa using hd⟩ from e.symm_apply_apply _]
  have hMulVec : H *ᵥ u = eos_sharpness H hH hd • u := by
    rw [← hEig]
    exact hH.mulVec_eigenvectorBasis i₀
  have hQuad : eucDot u (H *ᵥ u) = eos_sharpness H hH hd := by
    rw [hMulVec, eucDot_smul_right]
    have hSq : eucDot u u = 1 := by
      change eucSqNorm u = 1
      rw [← eucNorm_sq, hUnit, one_pow]
    rw [hSq, mul_one]
  exact ⟨u, hUnit, hMulVec, hQuad⟩

/-! ## 2. Hellmann–Feynman & Cubic Sharpness Derivative -/

/-- Sharpness gradient vector `(∇S) k = ∑ i, ∑ j, u i * T i j k * u j` induced by a 3rd-order
derivative tensor `T i j k = ∂_k H_{i j}` at unit eigenvector `u`. -/
def eos_sharpnessGrad {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ)
    (u : Fin d → ℝ) : Fin d → ℝ :=
  fun k => ∑ i : Fin d, ∑ j : Fin d, u i * T i j k * u j

/-- **Cubic Sharpness Derivative Identity (`eos_cubic_sharpness_deriv`):**
When the directional Hessian derivative satisfies `dH i j = eucDot (T i j) v`, the quadratic form
`eucDot u (dH *ᵥ u)` equals `eucDot (eos_sharpnessGrad T u) v`. -/
theorem eos_cubic_sharpness_deriv {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ)
    (dH : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ)
    (hdH : ∀ i j : Fin d, dH i j = eucDot (T i j) v) :
    eucDot u (dH *ᵥ u) = eucDot (eos_sharpnessGrad T u) v := by
  unfold eucDot eos_sharpnessGrad
  simp only [Matrix.mulVec, dotProduct, hdH]
  calc ∑ i : Fin d, u i * ∑ j : Fin d, (∑ k : Fin d, T i j k * v k) * u j
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (u i * T i j k * u j) * v k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, (u i * T i j k * u j) * v k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, (u i * T i j k * u j) * v k := Finset.sum_comm
    _ = ∑ k : Fin d, (∑ i : Fin d, ∑ j : Fin d, u i * T i j k * u j) * v k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [Finset.sum_mul]

/-- **Hellmann–Feynman Eigenvalue Derivative (`eos_top_eigval_deriv_eq_cubic`):**
Along any differentiable family of matrices `H t` that is symmetric at `t₀` and any differentiable
unit eigenvector curve `u t` (`H t *ᵥ u t = lam t • u t`, `eucNorm (u t) = 1`), the derivative
`lam'(t₀)` equals `eucDot (u t₀) (dH *ᵥ u t₀)` at fixed unit eigenvector `u t₀`. -/
theorem eos_top_eigval_deriv_eq_cubic {d : ℕ}
    (H : ℝ → Matrix (Fin d) (Fin d) ℝ) (dH : Matrix (Fin d) (Fin d) ℝ)
    (u : ℝ → Fin d → ℝ) (du : Fin d → ℝ) (lam : ℝ → ℝ) (dLam t₀ : ℝ)
    (hSym : (H t₀).IsHermitian)
    (hUnit : ∀ t : ℝ, eucNorm (u t) = 1)
    (hEig : ∀ t : ℝ, H t *ᵥ u t = lam t • u t)
    (hDerivH : ∀ i j : Fin d, HasDerivAt (fun t => H t i j) (dH i j) t₀)
    (hDerivU : ∀ i : Fin d, HasDerivAt (fun t => u t i) (du i) t₀)
    (hDerivLam : HasDerivAt lam dLam t₀) :
    dLam = eucDot (u t₀) (dH *ᵥ u t₀) := by
  have hSq1 : ∀ t : ℝ, eucSqNorm (u t) = 1 := fun t => by
    rw [← eucNorm_sq, hUnit t, one_pow]
  have hLamEq : ∀ t : ℝ, lam t = eucDot (u t) (H t *ᵥ u t) := fun t => by
    rw [hEig t, eucDot_smul_right]
    change lam t = lam t * eucSqNorm (u t)
    rw [hSq1 t, mul_one]
  have hNormDeriv : HasDerivAt (fun t => ∑ i : Fin d, u t i * u t i)
      (∑ i : Fin d, (du i * u t₀ i + u t₀ i * du i)) t₀ :=
    HasDerivAt.fun_sum fun i _ => (hDerivU i).fun_mul (hDerivU i)
  have hFunOne : (fun t => ∑ i : Fin d, u t i * u t i) = fun _ => (1 : ℝ) := by
    funext t
    exact hSq1 t
  rw [hFunOne] at hNormDeriv
  have hOrth2 : ∑ i : Fin d, (du i * u t₀ i + u t₀ i * du i) = 0 :=
    hNormDeriv.unique (hasDerivAt_const t₀ 1)
  have hOrth : eucDot (u t₀) du = 0 := by
    have hEq : ∑ i : Fin d, (du i * u t₀ i + u t₀ i * du i) = 2 * eucDot (u t₀) du := by
      unfold eucDot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hQuadDeriv :
      HasDerivAt (fun t => ∑ i : Fin d, ∑ j : Fin d, u t i * H t i j * u t j)
        (∑ i : Fin d, ∑ j : Fin d,
          ((du i * H t₀ i j + u t₀ i * dH i j) * u t₀ j + u t₀ i * H t₀ i j * du j)) t₀ :=
    HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ =>
        ((hDerivU i).fun_mul (hDerivH i j)).fun_mul (hDerivU j)
  have hFunLam :
      (fun t => ∑ i : Fin d, ∑ j : Fin d, u t i * H t i j * u t j) = lam := by
    funext t
    symm
    rw [hLamEq t]
    unfold eucDot
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hFunLam] at hQuadDeriv
  have hDerivVal :
      dLam = ∑ i : Fin d, ∑ j : Fin d,
        ((du i * H t₀ i j + u t₀ i * dH i j) * u t₀ j + u t₀ i * H t₀ i j * du j) :=
    hDerivLam.unique hQuadDeriv
  have hSymEntry : ∀ i j : Fin d, H t₀ i j = H t₀ j i := fun i j => by
    have h := congrFun (congrFun hSym.eq j) i
    simpa [Matrix.conjTranspose_apply] using h
  have hLeftZero :
      ∑ i : Fin d, ∑ j : Fin d, du i * H t₀ i j * u t₀ j = 0 := by
    have hMul : ∑ i : Fin d, ∑ j : Fin d, du i * H t₀ i j * u t₀ j =
        eucDot du (H t₀ *ᵥ u t₀) := by
      unfold eucDot
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hMul, hEig t₀, eucDot_smul_right, eucDot_comm du (u t₀), hOrth, mul_zero]
  have hRightZero :
      ∑ i : Fin d, ∑ j : Fin d, u t₀ i * H t₀ i j * du j = 0 := by
    have hSwap : ∑ i : Fin d, ∑ j : Fin d, u t₀ i * H t₀ i j * du j =
        eucDot du (H t₀ *ᵥ u t₀) := by
      unfold eucDot
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hSymEntry i j]
      ring
    rw [hSwap, hEig t₀, eucDot_smul_right, eucDot_comm du (u t₀), hOrth, mul_zero]
  have hMid :
      ∑ i : Fin d, ∑ j : Fin d, u t₀ i * dH i j * u t₀ j = eucDot (u t₀) (dH *ᵥ u t₀) := by
    unfold eucDot
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hSplit :
      (∑ i : Fin d, ∑ j : Fin d,
        ((du i * H t₀ i j + u t₀ i * dH i j) * u t₀ j + u t₀ i * H t₀ i j * du j)) =
      (∑ i : Fin d, ∑ j : Fin d, du i * H t₀ i j * u t₀ j) +
      (∑ i : Fin d, ∑ j : Fin d, u t₀ i * dH i j * u t₀ j) +
      (∑ i : Fin d, ∑ j : Fin d, u t₀ i * H t₀ i j * du j) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hDerivVal, hSplit, hLeftZero, hMid, hRightZero, zero_add, add_zero]

/-- Specialization of `eos_top_eigval_deriv_eq_cubic` to `eos_sharpness (H t) (hH t) hd`. -/
theorem eos_sharpness_deriv_eq_cubic {d : ℕ}
    (H : ℝ → Matrix (Fin d) (Fin d) ℝ) (hH : ∀ t : ℝ, (H t).IsHermitian) (hd : 1 ≤ d)
    (dH : Matrix (Fin d) (Fin d) ℝ) (u : ℝ → Fin d → ℝ) (du : Fin d → ℝ)
    (dLam t₀ : ℝ)
    (hUnit : ∀ t : ℝ, eucNorm (u t) = 1)
    (hTop : ∀ t : ℝ, H t *ᵥ u t = eos_sharpness (H t) (hH t) hd • u t)
    (hDerivH : ∀ i j : Fin d, HasDerivAt (fun t => H t i j) (dH i j) t₀)
    (hDerivU : ∀ i : Fin d, HasDerivAt (fun t => u t i) (du i) t₀)
    (hDerivS : HasDerivAt (fun t => eos_sharpness (H t) (hH t) hd) dLam t₀) :
    dLam = eucDot (u t₀) (dH *ᵥ u t₀) :=
  eos_top_eigval_deriv_eq_cubic H dH u du (fun t => eos_sharpness (H t) (hH t) hd) dLam t₀
    (hH t₀) hUnit hTop hDerivH hDerivU hDerivS

/-! ## 3. Damian–Nichani–Lee (2023) Local Non-Homogeneous Cubic Self-Stabilization -/

/-- Local sharpness `S(z) = S₀ + ⟨gS, z⟩` along the tangent/base coordinates `z`. -/
def eos_localSharpness {d : ℕ} (S₀ : ℝ) (gS z : Fin d → ℝ) : ℝ :=
  S₀ + eucDot gS z

/-- One step of the Damian–Nichani–Lee (2023) local 3rd-order non-homogeneous dynamics:
`x_{t+1} = (1 - η S_t) x_t`, `z_{t+1} = z_t - η gPerp - (η / 2) x_t² gS`. -/
noncomputable def eos_cubicStep {d : ℕ} (S₀ η : ℝ) (gS gPerp : Fin d → ℝ)
    (state : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  let x := state.1
  let z := state.2
  let S := eos_localSharpness S₀ gS z
  ((1 - η * S) * x, z - η • gPerp - ((η / 2) * x ^ 2) • gS)

/-- Iterated trajectory of `eos_cubicStep` starting from `(x₀, z₀)`. -/
noncomputable def eos_cubicTraj {d : ℕ} (S₀ η : ℝ) (gS gPerp : Fin d → ℝ)
    (x₀ : ℝ) (z₀ : Fin d → ℝ) : ℕ → ℝ × (Fin d → ℝ)
  | 0 => (x₀, z₀)
  | t + 1 => eos_cubicStep S₀ η gS gPerp (eos_cubicTraj S₀ η gS gPerp x₀ z₀ t)

/-- **One-Step Cubic Self-Stabilization (`eos_cubic_self_stabilization_step`):**
Along `eos_cubicStep` (with NO homogeneity assumption):
1. Sharpness changes by exact identity `S' - S = -η ⟨gS, gPerp⟩ - (η / 2) x² ‖gS‖²`;
2. Whenever `2 / η < S` and `x ≠ 0`, `x` alternates sign (`x' * x < 0`) and grows strictly
   with factor `|x'| = (η * S - 1) * |x| > |x|`. -/
theorem eos_cubic_self_stabilization_step {d : ℕ} (S₀ η : ℝ) (hη : 0 < η)
    (gS gPerp : Fin d → ℝ) (x : ℝ) (z : Fin d → ℝ) :
    let next := eos_cubicStep S₀ η gS gPerp (x, z)
    let S := eos_localSharpness S₀ gS z
    let S' := eos_localSharpness S₀ gS next.2
    (S' - S = -η * eucDot gS gPerp - (η / 2) * x ^ 2 * eucSqNorm gS) ∧
    (2 / η < S → x ≠ 0 →
      next.1 * x < 0 ∧ |x| < |next.1| ∧ |next.1| = (η * S - 1) * |x|) := by
  intro next S S'
  constructor
  · dsimp only [S', S, next, eos_cubicStep, eos_localSharpness]
    rw [eucDot_sub_right, eucDot_sub_right, eucDot_smul_right, eucDot_smul_right]
    change S₀ + (eucDot gS z - η * eucDot gS gPerp - η / 2 * x ^ 2 * eucSqNorm gS) -
        (S₀ + eucDot gS z) =
      -η * eucDot gS gPerp - η / 2 * x ^ 2 * eucSqNorm gS
    ring
  · intro hAbove hxNe
    have hMulGt : 2 < η * S := by
      have h := (div_lt_iff₀ hη).mp hAbove
      linarith [mul_comm S η]
    have hRlt : 1 - η * S < -1 := by linarith
    have hRNeg : 1 - η * S < 0 := by linarith
    have hAbsR : |1 - η * S| = η * S - 1 := by
      rw [abs_of_neg hRNeg]
      ring
    have hRGt : 1 < η * S - 1 := by linarith
    have hXSqPos : 0 < x ^ 2 := sq_pos_of_ne_zero hxNe
    have hXAbsPos : 0 < |x| := abs_pos.mpr hxNe
    have hSign : next.1 * x < 0 := by
      have hId : next.1 * x = (1 - η * S) * x ^ 2 := by
        dsimp only [next, eos_cubicStep, S]
        ring
      rw [hId]
      exact mul_neg_of_neg_of_pos hRNeg hXSqPos
    have hAbsEq : |next.1| = (η * S - 1) * |x| := by
      dsimp only [next, eos_cubicStep, S]
      rw [abs_mul, hAbsR]
    have hGrow : |x| < |next.1| := by
      rw [hAbsEq]
      nlinarith
    exact ⟨hSign, hGrow, hAbsEq⟩

/-- **Finite-Step Self-Stabilization Below Threshold (`eos_self_stabilization_restores_below_threshold`):**
For `0 < η`, nonzero sharpness gradient `gS ≠ 0`, and nonzero initial oscillation `x₀ ≠ 0`
starting above threshold `2 / η < S₀ + ⟨gS, z₀⟩`, the non-homogeneous cubic dynamics restores
sharpness strictly below `2 / η` in finitely many steps (`∃ t : ℕ, S_t < 2 / η`). -/
theorem eos_self_stabilization_restores_below_threshold {d : ℕ} (S₀ η : ℝ) (hη : 0 < η)
    (gS gPerp : Fin d → ℝ) (hgS : gS ≠ 0) (x₀ : ℝ) (hx₀ : x₀ ≠ 0)
    (z₀ : Fin d → ℝ) (hAbove : 2 / η < eos_localSharpness S₀ gS z₀) :
    ∃ t : ℕ, eos_localSharpness S₀ gS (eos_cubicTraj S₀ η gS gPerp x₀ z₀ t).2 < 2 / η := by
  let traj := eos_cubicTraj S₀ η gS gPerp x₀ z₀
  let S : ℕ → ℝ := fun t => eos_localSharpness S₀ gS (traj t).2
  let x : ℕ → ℝ := fun t => (traj t).1
  let c : ℝ := -η * eucDot gS gPerp
  let b : ℝ := (η / 2) * eucSqNorm gS
  have hbPos : 0 < b := by
    have hSqPos : 0 < eucSqNorm gS :=
      lt_of_le_of_ne (eucSqNorm_nonneg gS) fun h => hgS ((eucSqNorm_eq_zero_iff gS).mp h.symm)
    exact mul_pos (half_pos hη) hSqPos
  have hStepS : ∀ t : ℕ, S (t + 1) - S t = c - b * (x t) ^ 2 := fun t => by
    dsimp only [S, x, c, b]
    have hEqTraj : traj (t + 1) = eos_cubicStep S₀ η gS gPerp ((traj t).1, (traj t).2) := rfl
    have h1 := (eos_cubic_self_stabilization_step S₀ η hη gS gPerp (traj t).1 (traj t).2).1
    rw [← hEqTraj] at h1
    linarith
  have hStepX : ∀ t : ℕ, x (t + 1) = (1 - η * S t) * x t := fun t => rfl
  have hExistsLe : ∃ t : ℕ, S t ≤ 2 / η := by
    by_contra hNotLe
    push Not at hNotLe
    have hXNonzero : ∀ t : ℕ, x t ≠ 0 := by
      intro t
      induction t with
      | zero => exact hx₀
      | succ t ih =>
        rw [hStepX t]
        have hMulGt : 2 < η * S t := by
          have h := (div_lt_iff₀ hη).mp (hNotLe t)
          linarith [mul_comm (S t) η]
        exact mul_ne_zero (by linarith) ih
    have hStepAbs : ∀ t : ℕ, |x (t + 1)| = (η * S t - 1) * |x t| ∧ |x t| < |x (t + 1)| := by
      intro t
      have hMulGt : 2 < η * S t := by
        have h := (div_lt_iff₀ hη).mp (hNotLe t)
        linarith [mul_comm (S t) η]
      have hAbsEq : |x (t + 1)| = (η * S t - 1) * |x t| := by
        rw [hStepX t, abs_mul, abs_of_neg (by linarith)]
        congr 1
        ring
      have hGt1 : 1 < η * S t - 1 := by linarith
      have hXPos : 0 < |x t| := abs_pos.mpr (hXNonzero t)
      refine ⟨hAbsEq, ?_⟩
      rw [hAbsEq]
      nlinarith
    have hXSqMono : ∀ t k : ℕ, (x t) ^ 2 ≤ (x (t + k)) ^ 2 := by
      intro t k
      induction k with
      | zero => simp
      | succ k ih =>
        have hGrow : |x (t + k)| ≤ |x (t + k + 1)| := (hStepAbs (t + k)).2.le
        have hSqLe : (x (t + k)) ^ 2 ≤ (x (t + k + 1)) ^ 2 := by
          nlinarith [sq_abs (x (t + k)), sq_abs (x (t + k + 1)), abs_nonneg (x (t + k))]
        exact le_trans ih hSqLe
    by_cases hCross : ∃ T : ℕ, c < b * (x T) ^ 2
    · obtain ⟨T, hT⟩ := hCross
      let δ : ℝ := b * (x T) ^ 2 - c
      have hδPos : 0 < δ := sub_pos.mpr hT
      have hDrop : ∀ k : ℕ, S (T + k) ≤ S T - (k : ℝ) * δ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hSqLe : b * (x T) ^ 2 ≤ b * (x (T + k)) ^ 2 :=
            mul_le_mul_of_nonneg_left (hXSqMono T k) hbPos.le
          have hStepLe : S (T + k + 1) - S (T + k) ≤ -δ := by
            rw [hStepS (T + k)]
            dsimp only [δ]
            linarith
          have hNatCast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [show T + (k + 1) = T + k + 1 by omega, hNatCast]
          linarith
      obtain ⟨k, hk⟩ := exists_nat_gt ((S T - 2 / η) / δ)
      have hMulLt : S T - 2 / η < (k : ℝ) * δ := (div_lt_iff₀ hδPos).mp hk
      have hSLt : S (T + k) < 2 / η := by linarith [hDrop k]
      exact (lt_asymm (hNotLe (T + k)) hSLt)
    · push Not at hCross
      have hSMono : ∀ t : ℕ, S 0 ≤ S t := by
        intro t
        induction t with
        | zero => exact le_rfl
        | succ t ih =>
          have hNonneg : 0 ≤ S (t + 1) - S t := by
            rw [hStepS t]
            linarith [hCross t]
          linarith
      let r₀ : ℝ := η * S 0 - 1
      have hr₀Gt : 1 < r₀ := by
        have h := (div_lt_iff₀ hη).mp hAbove
        dsimp only [r₀, S, traj, eos_cubicTraj]
        linarith [mul_comm (eos_localSharpness S₀ gS z₀) η]
      have hr₀PowLe : ∀ t : ℕ, r₀ ^ t * |x 0| ≤ |x t| := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          have hRGt : r₀ ≤ η * S t - 1 := by
            dsimp only [r₀]
            nlinarith [hSMono t]
          have hAbsEq : |x (t + 1)| = (η * S t - 1) * |x t| := (hStepAbs t).1
          have hStep1 : r₀ * |x t| ≤ (η * S t - 1) * |x t| :=
            mul_le_mul_of_nonneg_right hRGt (abs_nonneg _)
          have hStep2 : r₀ * (r₀ ^ t * |x 0|) ≤ r₀ * |x t| :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          rw [pow_succ', mul_assoc, hAbsEq]
          exact le_trans hStep2 hStep1
      have hx0SqPos : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx₀
      have hDenomPos : 0 < b * (x 0) ^ 2 := mul_pos hbPos hx0SqPos
      obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (max (c / (b * (x 0) ^ 2)) 1 + 1) hr₀Gt
      have hrPowGeOne : 1 ≤ r₀ ^ t := one_le_pow₀ (by linarith)
      have hrPowSq : r₀ ^ t ≤ (r₀ ^ t) ^ 2 := by nlinarith
      have hC_lt : c / (b * (x 0) ^ 2) < (r₀ ^ t) ^ 2 := by
        have h1 : c / (b * (x 0) ^ 2) ≤ max (c / (b * (x 0) ^ 2)) 1 := le_max_left _ _
        linarith
      have hProdLt : c < b * (r₀ ^ t * |x 0|) ^ 2 := by
        have hMul := (div_lt_iff₀ hDenomPos).mp hC_lt
        calc c < (r₀ ^ t) ^ 2 * (b * (x 0) ^ 2) := hMul
          _ = b * (r₀ ^ t * |x 0|) ^ 2 := by
              rw [mul_pow, sq_abs]
              ring
      have hLower : b * (r₀ ^ t * |x 0|) ^ 2 ≤ b * (x t) ^ 2 := by
        have hSqLe : (r₀ ^ t * |x 0|) ^ 2 ≤ (x t) ^ 2 := by
          have hNonneg : 0 ≤ r₀ ^ t * |x 0| := mul_nonneg (pow_nonneg (by linarith) t) (abs_nonneg _)
          nlinarith [hr₀PowLe t, sq_abs (x t)]
        exact mul_le_mul_of_nonneg_left hSqLe hbPos.le
      linarith [hCross t]
  let T : ℕ := Nat.find hExistsLe
  have hTLe : S T ≤ 2 / η := Nat.find_spec hExistsLe
  have hTNeZero : T ≠ 0 := by
    intro hZero
    have hS0Le : S 0 ≤ 2 / η := by simpa [hZero] using hTLe
    exact not_le_of_gt hAbove hS0Le
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hTNeZero
  have hBeforeAbove : ∀ k : ℕ, k ≤ m → 2 / η < S k := by
    intro k hk
    have hkLtT : k < T := by omega
    exact lt_of_not_ge (Nat.find_min hExistsLe hkLtT)
  have hXmNe : x m ≠ 0 := by
    have hAllNe : ∀ k : ℕ, k ≤ m → x k ≠ 0 := by
      intro k
      induction k with
      | zero => intro _; exact hx₀
      | succ k ih =>
        intro hk
        rw [hStepX k]
        have hSk : 2 / η < S k := hBeforeAbove k (by omega)
        have hMulGt : 2 < η * S k := by
          have h := (div_lt_iff₀ hη).mp hSk
          linarith [mul_comm (S k) η]
        exact mul_ne_zero (by linarith) (ih (by omega))
    exact hAllNe m le_rfl
  have hTm1Le : S (m + 1) ≤ 2 / η := by simpa [hm] using hTLe
  rcases lt_or_eq_of_le hTm1Le with hStrict | hEq
  · exact ⟨m + 1, hStrict⟩
  · have hSm : 2 / η < S m := hBeforeAbove m le_rfl
    have hDropM : S (m + 1) - S m < 0 := by linarith
    rw [hStepS m] at hDropM
    have hStepGrowth :=
      (eos_cubic_self_stabilization_step S₀ η hη gS gPerp (x m) (traj m).2).2 hSm hXmNe
    have hXm1AbsGt : |x m| < |x (m + 1)| := by
      have hEqTraj : traj (m + 1) = eos_cubicStep S₀ η gS gPerp ((traj m).1, (traj m).2) := rfl
      simpa [x, hEqTraj] using hStepGrowth.2.1
    have hXmSqLt : (x m) ^ 2 < (x (m + 1)) ^ 2 := by
      nlinarith [sq_abs (x m), sq_abs (x (m + 1)), abs_nonneg (x m)]
    have hDropM1 : S (m + 2) - S (m + 1) < 0 := by
      rw [hStepS (m + 1)]
      have hMulLt : b * (x m) ^ 2 < b * (x (m + 1)) ^ 2 := mul_lt_mul_of_pos_left hXmSqLt hbPos
      linarith
    exact ⟨m + 2, by linarith⟩

/-! ## 4. Cohen et al. (ICLR 2025) Central Flow -/

/-- Cohen et al. (ICLR 2025) Central Flow effective drift:
`v_CF(η, g, gS, σ²) = -(η • (g + ((1 / 2) * σ²) • gS))`. -/
noncomputable def eos_centralFlowDrift {d : ℕ} (η : ℝ) (g gS : Fin d → ℝ)
    (σSq : ℝ) : Fin d → ℝ :=
  -(η • (g + ((1 / 2 : ℝ) * σSq) • gS))

/-- Canonical orthogonal projection `P_{gS⊥}(g) = g - (⟨gS, g⟩ / ‖gS‖²) • gS` onto `(span {gS})⊥`. -/
noncomputable def eos_orthProjPerp {d : ℕ} (gS g : Fin d → ℝ) : Fin d → ℝ :=
  g - (eucDot gS g / eucSqNorm gS) • gS

/-- **Central Flow Equilibrium Variance (`eos_central_flow_equilibrium_variance`):**
Under progressive sharpening `⟨gS, g⟩ < 0` and step size `0 < η`, tangency `⟨gS, v_CF⟩ = 0` holds
if and only if `σ² = (-2 ⟨gS, g⟩) / ‖gS‖² > 0`. -/
theorem eos_central_flow_equilibrium_variance {d : ℕ} {η : ℝ} (hη : 0 < η)
    (g gS : Fin d → ℝ) (hSharp : eucDot gS g < 0) (σSq : ℝ) :
    (eucDot gS (eos_centralFlowDrift η g gS σSq) = 0 ↔
      σSq = (-2 * eucDot gS g) / eucSqNorm gS ∧ 0 < σSq) ∧
    0 < (-2 * eucDot gS g) / eucSqNorm gS := by
  have hgS : gS ≠ 0 := by
    intro hZero
    rw [hZero, eucDot_zero_left] at hSharp
    exact lt_irrefl 0 hSharp
  have hSqPos : 0 < eucSqNorm gS :=
    lt_of_le_of_ne (eucSqNorm_nonneg gS) fun h => hgS ((eucSqNorm_eq_zero_iff gS).mp h.symm)
  have hEqVarPos : 0 < (-2 * eucDot gS g) / eucSqNorm gS :=
    div_pos (by linarith) hSqPos
  refine ⟨?_, hEqVarPos⟩
  unfold eos_centralFlowDrift
  rw [eucDot_neg_right, eucDot_smul_right, eucDot_add_right, eucDot_smul_right]
  change -(η * (eucDot gS g + 1 / 2 * σSq * eucSqNorm gS)) = 0 ↔
    σSq = (-2 * eucDot gS g) / eucSqNorm gS ∧ 0 < σSq
  constructor
  · intro h0
    have hMul0 : η * (eucDot gS g + 1 / 2 * σSq * eucSqNorm gS) = 0 := neg_eq_zero.mp h0
    have hInner0 : eucDot gS g + 1 / 2 * σSq * eucSqNorm gS = 0 :=
      (mul_eq_zero.mp hMul0).resolve_left hη.ne'
    have hEq : σSq = (-2 * eucDot gS g) / eucSqNorm gS :=
      eq_div_of_mul_eq hSqPos.ne' (by linarith)
    exact ⟨hEq, hEq ▸ hEqVarPos⟩
  · rintro ⟨rfl, _⟩
    have hZero : eucDot gS g + 1 / 2 * ((-2 * eucDot gS g) / eucSqNorm gS) * eucSqNorm gS = 0 := by
      have hMul : (-2 * eucDot gS g) / eucSqNorm gS * eucSqNorm gS = -2 * eucDot gS g :=
        div_mul_cancel₀ _ hSqPos.ne'
      calc eucDot gS g + 1 / 2 * ((-2 * eucDot gS g) / eucSqNorm gS) * eucSqNorm gS
          = eucDot gS g + 1 / 2 * (((-2 * eucDot gS g) / eucSqNorm gS) * eucSqNorm gS) := by ring
        _ = eucDot gS g + 1 / 2 * (-2 * eucDot gS g) := by rw [hMul]
        _ = 0 := by ring
    rw [hZero, mul_zero, neg_zero]

/-- **Central Flow Projected-Gradient Identity (`eos_central_flow_effective_drift`):**
At the equilibrium variance `σ² = (-2 ⟨gS, g⟩) / ‖gS‖²` (`gS ≠ 0`), Central Flow equals the
projected negative gradient `-(η • P_{gS⊥}(g))` and is orthogonal to `gS`. -/
theorem eos_central_flow_effective_drift {d : ℕ} (η : ℝ) (g gS : Fin d → ℝ)
    (hgS : gS ≠ 0) :
    let σSq := (-2 * eucDot gS g) / eucSqNorm gS
    eos_centralFlowDrift η g gS σSq = -(η • eos_orthProjPerp gS g) ∧
    eucDot gS (eos_centralFlowDrift η g gS σSq) = 0 := by
  intro σSq
  have hSqNe : eucSqNorm gS ≠ 0 := fun h => hgS ((eucSqNorm_eq_zero_iff gS).mp h)
  have hDriftEq : eos_centralFlowDrift η g gS σSq = -(η • eos_orthProjPerp gS g) := by
    unfold eos_centralFlowDrift eos_orthProjPerp
    have hCoeff : (1 / 2 : ℝ) * σSq = -(eucDot gS g / eucSqNorm gS) := by
      dsimp only [σSq]
      ring
    rw [hCoeff, neg_smul, ← sub_eq_add_neg]
  have hOrth : eucDot gS (eos_centralFlowDrift η g gS σSq) = 0 := by
    rw [hDriftEq, eucDot_neg_right, eucDot_smul_right]
    unfold eos_orthProjPerp
    rw [eucDot_sub_right, eucDot_smul_right]
    change -(η * (eucDot gS g - eucDot gS g / eucSqNorm gS * eucSqNorm gS)) = 0
    rw [div_mul_cancel₀ _ hSqNe, sub_self, mul_zero, neg_zero]
  exact ⟨hDriftEq, hOrth⟩

/-- **Central Flow Strict Loss Descent (`eos_central_flow_strict_loss_descent`):**
Whenever `0 < η`, `gS ≠ 0`, `g` is not collinear with `gS` (`∀ c : ℝ, g ≠ c • gS`), and `L` has
Fréchet derivative `eucDotCLM g` at `θ`, the Central Flow equilibrium drift `v_CF` has strictly
negative inner product with `g`, gives strictly negative directional derivative of `L`, and
strictly decreases `L` for all sufficiently small step parameters `α > 0`. -/
theorem eos_central_flow_strict_loss_descent {d : ℕ} (L : (Fin d → ℝ) → ℝ)
    (θ g gS : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (hgS : gS ≠ 0)
    (hNotCol : ∀ c : ℝ, g ≠ c • gS)
    (hDerivL : HasFDerivAt L (eucDotCLM g) θ) :
    let vCF := eos_centralFlowDrift η g gS ((-2 * eucDot gS g) / eucSqNorm gS)
    eucDot g vCF < 0 ∧
    HasDerivAt (fun t : ℝ => L (θ + t • vCF)) (eucDot g vCF) 0 ∧
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioo 0 α₀, L (θ + α • vCF) < L θ := by
  intro vCF
  let p : Fin d → ℝ := eos_orthProjPerp gS g
  have hEff := eos_central_flow_effective_drift η g gS hgS
  have hDriftEq : vCF = -(η • p) := hEff.1
  have hSqNe : eucSqNorm gS ≠ 0 := fun h => hgS ((eucSqNorm_eq_zero_iff gS).mp h)
  have hPNe : p ≠ 0 := by
    intro hZero
    have hEq : g = (eucDot gS g / eucSqNorm gS) • gS := by
      dsimp only [p, eos_orthProjPerp] at hZero
      exact sub_eq_zero.mp hZero
    exact hNotCol (eucDot gS g / eucSqNorm gS) hEq
  have hPSqPos : 0 < eucSqNorm p :=
    lt_of_le_of_ne (eucSqNorm_nonneg p) fun h => hPNe ((eucSqNorm_eq_zero_iff p).mp h.symm)
  have hOrthP : eucDot gS p = 0 := by
    dsimp only [p, eos_orthProjPerp]
    rw [eucDot_sub_right, eucDot_smul_right]
    change eucDot gS g - eucDot gS g / eucSqNorm gS * eucSqNorm gS = 0
    rw [div_mul_cancel₀ _ hSqNe, sub_self]
  have hDotGP : eucDot g p = eucSqNorm p := by
    have h1 : eucSqNorm p = eucDot (g - (eucDot gS g / eucSqNorm gS) • gS) p := rfl
    rw [eucDot_sub_left, eucDot_smul_left, hOrthP, mul_zero, sub_zero] at h1
    exact h1.symm
  have hDotNeg : eucDot g vCF < 0 := by
    rw [hDriftEq, eucDot_neg_right, eucDot_smul_right, hDotGP]
    have hPos : 0 < η * eucSqNorm p := mul_pos hη hPSqPos
    linarith
  have hLine : HasDerivAt (fun t : ℝ => θ + t • vCF) vCF 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const vCF |>.const_add θ
  have hL0 : HasFDerivAt L (eucDotCLM g) (θ + (0 : ℝ) • vCF) := by
    simpa using hDerivL
  have hComp : HasDerivAt (fun t : ℝ => L (θ + t • vCF)) (eucDot g vCF) 0 := by
    simpa [Function.comp_def, eucDotCLM] using hL0.comp_hasDerivAt (0 : ℝ) hLine
  have hMem : {α : ℝ | L (θ + α • vCF) < L θ} ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [hComp.tendsto_slope_zero_right.eventually_lt_const hDotNeg,
      self_mem_nhdsWithin] with α hSlope hPos
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hSlope
    have hSubNeg : L (θ + α • vCF) - L θ < 0 :=
      neg_of_mul_neg_right hSlope (inv_nonneg.mpr (le_of_lt hPos))
    exact sub_neg.mp hSubNeg
  obtain ⟨α₀, hα₀Pos, hSub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hMem
  exact ⟨hDotNeg, hComp, α₀, hα₀Pos, fun α hα => hSub ⟨hα.1, hα.2.le⟩⟩

end StatisticalLearningBounds.EdgeOfStabilitySelfStabilization
