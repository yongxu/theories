import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unfolding
import Dao.Analysis.Dynamics.ContractionAndTracking
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Switched Contraction, Equivariant Feedback & Sylvester Conditioning

**Main theorem.** `switchedContractionViabilityCert`: per-mode contraction with jump factor `μ ≥ 1` and dwell time `D` satisfying the ball-return inequality certifies viability of the switched process.

Rank-1 Mathlib `extension` module (one-way import into Rank-0 `Dao.Core.*` +
`Dao.Analysis.Dynamics.ContractionAndTracking`), proving three structural theorems:

1. **Equivariant Feedback Conjugacy (`equivariantFeedbackConjugacy`):**
   - For invertible linear matrices `M, M_inv : Matrix n n ℝ` (`M * M_inv = 1`, `M_inv * M = 1`),
     if `A_obs = M * A * M_inv`, `B_obs = M * B`, and `K_obs = K * M_inv`, then:
     - `A_obs - B_obs * K_obs = M * (A - B * K) * M_inv` (and for all powers `t : ℕ`);
     - closed-loop action commutes with `M.mulVec`;
     - pulled-back quadratic Lyapunov energy `quadEnergy (M_invᵀ * P * M_inv) (M.mulVec x)`
       equals `quadEnergy P x` identically, preserving both positive definiteness and any
       one-step Lyapunov contraction rate `ρ`.

2. **Sylvester Chart Conditioning Bound (`sylvesterChartConditioningBound`):**
   - For any linear operator `L : E →ₗ[ℝ] F` between normed real spaces (instantiated on the
     concrete matrix Sylvester operator `sylvesterOp A_obs A ΔΦ = A_obs * ΔΦ - ΔΦ * A`), if
     `L ΔΦ = R` and `σ_min * ‖ΔΦ‖ ≤ ‖L ΔΦ‖`, then `σ_min * ‖ΔΦ‖ ≤ ‖R‖`, and whenever `0 < σ_min`,
     `‖ΔΦ‖ ≤ ‖R‖ / σ_min` (with exact tightness when the lower bound is attained).
   - Records the numerical conditioning comparison `cstrVsQuadTankConditioningRatio` between
     reference singular values `σ_min = 0.0028` (QuadTank) and `σ_min = 0.15` (Henson–Seborg CSTR
     `dt = 0.15`), showing a `375 / 7 > 53`-fold amplification ratio.

3. **Switched Contraction Viability Certificate (`switchedContractionViabilityCert`):**
   - Lifts per-mode contractive dynamics (compatible with `ContractionAndTracking`) to a switched
     process (`K_old → K_new`, or arbitrary `Mode`) under either:
     - **Energy-drop handoff** (`dwell = 0`, `μ = 1`);
     - **Dwell-time handoff** (`dwell = D`, jump factor `μ ≥ 1`, contraction `0 ≤ ρ < 1`,
       additive disturbance `δ ≥ 0`, with `δ / (1 - ρ) ≤ R` and
       `μ * ρ ^ D * R + (1 - ρ ^ D) * (δ / (1 - ρ)) ≤ R`),
     directly instantiating `Dao.Core.Kernel.Fixpoint.ViabilityCert`, `ViabilityKernel`, and
     `Gfp (guardBoxOp (stepRel P) guard)`.
   - Includes a direct `ContractionAndTracking.eucNorm` corollary (`switchedTrackingBallViability`)
     and one example without dwell time: if the state doubles at every
     switch, it leaves every bound (`fastSwitchingRefutesViability`).

## Scope & Honesty

- The numerical reference values `0.0028` (QuadTank) and `0.15` (Henson–Seborg CSTR `dt = 0.15`)
  in `cstrVsQuadTankConditioningRatio` are external experimental parameters recorded as hypotheses/
  constants, not derived from physical PDEs inside Lean (`验 ⊭`).
-/

namespace Dao.Analysis.Dynamics.SwitchedContractionViability

open scoped BigOperators Matrix
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Dynamics.ContractionAndTracking

/-! ## 1. Equivariant Feedback Conjugacy & Quadratic Lyapunov Invariance -/

/-- Quadratic energy `xᵀ Q x` expressed via `dotProduct` and `Matrix.mulVec`. -/
def quadEnergy {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  dotProduct x (Q.mulVec x)

/-- Conjugacy identity for iterated matrix powers under invertible similarity `(M, M_inv)`. -/
theorem matrixConjPow {n : Type*} [Fintype n] [DecidableEq n]
    (M M_inv A : Matrix n n ℝ)
    (hMM : M * M_inv = 1) (hInvM : M_inv * M = 1) (t : ℕ) :
    (M * A * M_inv) ^ t = M * A ^ t * M_inv := by
  induction t with
  | zero =>
    simp [hMM]
  | succ t ih =>
    calc (M * A * M_inv) ^ (t + 1)
        = (M * A * M_inv) ^ t * (M * A * M_inv) := pow_succ _ t
      _ = (M * A ^ t * M_inv) * (M * A * M_inv) := by rw [ih]
      _ = M * A ^ t * (M_inv * M) * A * M_inv := by simp only [Matrix.mul_assoc]
      _ = M * A ^ t * 1 * A * M_inv := by rw [hInvM]
      _ = M * (A ^ t * A) * M_inv := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = M * A ^ (t + 1) * M_inv := by rw [← pow_succ]

/-- **Equivariant Feedback Conjugacy (`equivariantFeedbackConjugacy`):**
Under invertible coordinate change `M, M_inv` (`M * M_inv = 1`, `M_inv * M = 1`), transforming
`A_obs = M * A * M_inv`, `B_obs = M * B`, and `K_obs = K * M_inv` yields:
1. closed-loop similarity `A_obs - B_obs * K_obs = M * (A - B * K) * M_inv` (and for all `t : ℕ`);
2. equivariant closed-loop state update `(A_obs - B_obs * K_obs).mulVec (M.mulVec x) = M.mulVec ((A - B * K).mulVec x)`;
3. exact invariance of pulled-back quadratic Lyapunov energy `quadEnergy (M_invᵀ * P * M_inv) (M.mulVec x) = quadEnergy P x`;
4. exact preservation of one-step Lyapunov contraction with the same rate `ρ`;
5. strict preservation of positive definiteness of `P`. -/
theorem equivariantFeedbackConjugacy
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (M M_inv P : Matrix n n ℝ)
    (hMM : M * M_inv = 1) (hInvM : M_inv * M = 1) :
    let A_obs := M * A * M_inv
    let B_obs := M * B
    let K_obs := K * M_inv
    let P_obs := M_invᵀ * P * M_inv
    (A_obs - B_obs * K_obs = M * (A - B * K) * M_inv) ∧
    (∀ t : ℕ, (A_obs - B_obs * K_obs) ^ t = M * (A - B * K) ^ t * M_inv) ∧
    (∀ x : n → ℝ,
      (A_obs - B_obs * K_obs).mulVec (M.mulVec x) = M.mulVec ((A - B * K).mulVec x)) ∧
    (∀ x : n → ℝ, quadEnergy P_obs (M.mulVec x) = quadEnergy P x) ∧
    (∀ ρ : ℝ,
      (∀ x : n → ℝ, quadEnergy P ((A - B * K).mulVec x) ≤ ρ * quadEnergy P x) →
      (∀ y : n → ℝ, quadEnergy P_obs ((A_obs - B_obs * K_obs).mulVec y) ≤ ρ * quadEnergy P_obs y)) ∧
    ((∀ x : n → ℝ, x ≠ 0 → 0 < quadEnergy P x) →
      (∀ y : n → ℝ, y ≠ 0 → 0 < quadEnergy P_obs y)) := by
  intro A_obs B_obs K_obs P_obs
  have hCL : A_obs - B_obs * K_obs = M * (A - B * K) * M_inv := by
    simp [A_obs, B_obs, K_obs, mul_sub, sub_mul, Matrix.mul_assoc]
  have hPow : ∀ t : ℕ, (A_obs - B_obs * K_obs) ^ t = M * (A - B * K) ^ t * M_inv := by
    intro t
    rw [hCL]
    exact matrixConjPow M M_inv (A - B * K) hMM hInvM t
  have hStep : ∀ x : n → ℝ,
      (A_obs - B_obs * K_obs).mulVec (M.mulVec x) = M.mulVec ((A - B * K).mulVec x) := by
    intro x
    rw [hCL, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hInvM, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hEnergy : ∀ x : n → ℝ, quadEnergy P_obs (M.mulVec x) = quadEnergy P x := by
    intro x
    unfold quadEnergy
    have hMul : P_obs.mulVec (M.mulVec x) = M_invᵀ.mulVec (P.mulVec x) := by
      simp [P_obs, Matrix.mulVec_mulVec, Matrix.mul_assoc, hInvM]
    rw [hMul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, hInvM, Matrix.one_mulVec]
  have hSurj : ∀ y : n → ℝ, M.mulVec (M_inv.mulVec y) = y := by
    intro y
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  refine ⟨hCL, hPow, hStep, hEnergy, ?_, ?_⟩
  · intro ρ hContr y
    have hy := hSurj y
    rw [← hy, hStep (M_inv.mulVec y), hEnergy ((A - B * K).mulVec (M_inv.mulVec y)),
      hEnergy (M_inv.mulVec y)]
    exact hContr (M_inv.mulVec y)
  · intro hPD y hyNe
    have hxNe : M_inv.mulVec y ≠ 0 := by
      intro hZero
      apply hyNe
      rw [← hSurj y, hZero, Matrix.mulVec_zero]
    rw [← hSurj y, hEnergy (M_inv.mulVec y)]
    exact hPD (M_inv.mulVec y) hxNe

/-! ## 2. Sylvester Chart Conditioning Bound -/

/-- Concrete matrix Sylvester linear operator `ΔΦ ↦ A_obs * ΔΦ - ΔΦ * A`. -/
def sylvesterOp {n : Type*} [Fintype n] [DecidableEq n]
    (A_obs A : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun ΔΦ := A_obs * ΔΦ - ΔΦ * A
  map_add' X Y := by
    simp only [mul_add, add_mul]
    abel
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

/-- **Sylvester Chart Conditioning Bound (`sylvesterChartConditioningBound`):**
For any linear residual equation `L ΔΦ = R` between real normed spaces satisfying the minimum
singular-value lower bound `σ_min * ‖ΔΦ‖ ≤ ‖L ΔΦ‖`:
1. `σ_min * ‖ΔΦ‖ ≤ ‖R‖`;
2. if `0 < σ_min`, then `‖ΔΦ‖ ≤ ‖R‖ / σ_min`;
3. for any `0 < σ₁ ≤ σ₂` and `0 ≤ r`, `r / σ₂ ≤ r / σ₁` (smaller `σ_min` worsens the bound);
4. tightness: if `‖L ΔΦ‖ = σ_min * ‖ΔΦ‖` and `0 < σ_min`, then `‖ΔΦ‖ = ‖R‖ / σ_min`. -/
theorem sylvesterChartConditioningBound
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) (ΔΦ : E) (R : F) (σ_min : ℝ)
    (hEq : L ΔΦ = R)
    (hMinSv : σ_min * ‖ΔΦ‖ ≤ ‖L ΔΦ‖) :
    σ_min * ‖ΔΦ‖ ≤ ‖R‖ ∧
    (0 < σ_min → ‖ΔΦ‖ ≤ ‖R‖ / σ_min) ∧
    (∀ {σ₁ σ₂ r : ℝ}, 0 < σ₁ → σ₁ ≤ σ₂ → 0 ≤ r → r / σ₂ ≤ r / σ₁) ∧
    (0 < σ_min → ‖L ΔΦ‖ = σ_min * ‖ΔΦ‖ → ‖ΔΦ‖ = ‖R‖ / σ_min) := by
  have hBound : σ_min * ‖ΔΦ‖ ≤ ‖R‖ := by
    rw [← hEq]
    exact hMinSv
  refine ⟨hBound, ?_, ?_, ?_⟩
  · intro hPos
    exact (le_div_iff₀' hPos).mpr hBound
  · intro σ₁ σ₂ r hPos hLe hr
    exact div_le_div_of_nonneg_left hr hPos hLe
  · intro hPos hTight
    have hR : ‖R‖ = σ_min * ‖ΔΦ‖ := by rw [← hEq, hTight]
    rw [hR, mul_div_cancel_left₀ _ (ne_of_gt hPos)]

/-- Matrix Sylvester specialization of `sylvesterChartConditioningBound`. -/
theorem matrixSylvesterConditioningBound
    {n : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup (Matrix n n ℝ)] [NormedSpace ℝ (Matrix n n ℝ)]
    (A_obs A ΔΦ R : Matrix n n ℝ) (σ_min : ℝ)
    (hRes : A_obs * ΔΦ - ΔΦ * A = R)
    (hMinSv : σ_min * ‖ΔΦ‖ ≤ ‖A_obs * ΔΦ - ΔΦ * A‖)
    (hPos : 0 < σ_min) :
    ‖ΔΦ‖ ≤ ‖R‖ / σ_min := by
  have hBound : σ_min * ‖ΔΦ‖ ≤ ‖R‖ := by
    rw [← hRes]
    exact hMinSv
  exact (le_div_iff₀' hPos).mpr hBound

/-- Numerical conditioning comparison recording why small `σ_min = 0.0028` (QuadTank) amplifies
chart estimation error by `375 / 7 > 53×` relative to `σ_min = 0.15` (Henson–Seborg CSTR
`dt = 0.15`). Values are external experimental parameters (`DE-30`). -/
theorem cstrVsQuadTankConditioningRatio {r : ℝ} (hr : 0 ≤ r) :
    let σ_quad : ℝ := 28 / 10000
    let σ_cstr : ℝ := 15 / 100
    0 < σ_quad ∧
    0 < σ_cstr ∧
    σ_cstr / σ_quad = 375 / 7 ∧
    (53 : ℝ) < σ_cstr / σ_quad ∧
    r / σ_cstr = (20 / 3) * r ∧
    r / σ_quad = (2500 / 7) * r ∧
    r / σ_cstr ≤ r / σ_quad := by
  intro σ_quad σ_cstr
  have hQuadPos : 0 < σ_quad := by norm_num [σ_quad]
  have hCstrPos : 0 < σ_cstr := by norm_num [σ_cstr]
  have hRatio : σ_cstr / σ_quad = 375 / 7 := by norm_num [σ_cstr, σ_quad]
  have hGt : (53 : ℝ) < σ_cstr / σ_quad := by norm_num [σ_cstr, σ_quad]
  have hCstr : r / σ_cstr = (20 / 3) * r := by
    dsimp [σ_cstr]; ring
  have hQuad : r / σ_quad = (2500 / 7) * r := by
    dsimp [σ_quad]; ring
  refine ⟨hQuadPos, hCstrPos, hRatio, hGt, hCstr, hQuad, ?_⟩
  rw [hCstr, hQuad]
  nlinarith

/-! ## 3. Switched Contraction Viability Certificate (`K_old → K_new`) -/

/-- State of a switched controller carrying current mode `mode`, continuous plant/error state `x`,
and steps spent in the current mode `timer`. -/
structure SwitchedState (Mode : Type*) (X : Type*) where
  mode : Mode
  x : X
  timer : ℕ

/-- Envelope radius after `τ` steps in the active mode with dwell time `D`, jump factor `μ ≥ 1`,
contraction rate `ρ ∈ [0, 1)`, and steady-state disturbance radius `R_inf = δ / (1 - ρ)`. -/
noncomputable def dwellEnvelope (ρ μ R δ : ℝ) (D τ : ℕ) : ℝ :=
  let R_inf := δ / (1 - ρ)
  ρ ^ (min τ D) * (μ * R) + (1 - ρ ^ (min τ D)) * R_inf

/-- **Switched Contraction Viability Certificate (`switchedContractionViabilityCert`):**
Lifts per-mode contraction `V m x' ≤ ρ * V m x + δ` across arbitrary mode switches (`K_old → K_new`,
or any `Mode`) guarded by dwell time `D` and switch-jump factor `μ ≥ 1`.
1. Under the dwell-time absorption condition `μ * ρ ^ D * R + (1 - ρ ^ D) * (δ / (1 - ρ)) ≤ R`,
   the decaying envelope `K s := V s.mode s.x ≤ dwellEnvelope ρ μ R δ D s.timer` is a
   `Dao.Core.Kernel.Fixpoint.ViabilityCert` for the uniform guard
   `guard s := V s.mode s.x ≤ μ * R`, certifying both `ViabilityKernel` and
   `Gfp (guardBoxOp (stepRel P) guard)` (hence every finite `Trace` and infinite `Run`).
2. Specializing `D = 0, μ = 1` recovers immediate **energy-drop handoff** (`V m' x' ≤ V m x`)
   with zero dwell time. -/
theorem switchedContractionViabilityCert
    {Mode X A : Type*}
    (P : Process (SwitchedState Mode X) A)
    (V : Mode → X → ℝ)
    {ρ μ δ R : ℝ} {D : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hμ1 : 1 ≤ μ) (hδ0 : 0 ≤ δ) (hR0 : 0 ≤ R)
    (hRinf : δ / (1 - ρ) ≤ R)
    (hDwell : ρ ^ D * (μ * R) + (1 - ρ ^ D) * (δ / (1 - ρ)) ≤ R)
    (hStep : ∀ s a s', P.step s a s' →
      (s'.mode = s.mode ∧ s'.timer = s.timer + 1 ∧
        V s'.mode s'.x ≤ ρ * V s.mode s.x + δ) ∨
      (D ≤ s.timer ∧ s'.timer = 0 ∧
        V s'.mode s'.x ≤ μ * V s.mode s.x)) :
    let guard : SwitchedState Mode X → Prop := fun s => V s.mode s.x ≤ μ * R
    let K : SwitchedState Mode X → Prop := fun s => V s.mode s.x ≤ dwellEnvelope ρ μ R δ D s.timer
    ViabilityCert P guard K ∧
    (∀ s, K s →
      ViabilityKernel P guard s ∧
      Gfp (guardBoxOp (stepRel P) guard) s ∧
      (∀ t, (∃ as, Trace P s as t) → guard t) ∧
      (∀ r : Run P, r.state 0 = s → ∀ n : ℕ, guard (r.state n))) := by
  intro guard K
  let R_inf : ℝ := δ / (1 - ρ)
  have hGap : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hRinfNonneg : 0 ≤ R_inf := div_nonneg hδ0 hGap.le
  have hδ_eq : δ = (1 - ρ) * R_inf := by
    dsimp [R_inf]
    field_simp [ne_of_gt hGap]
  have hR_ge_Rinf : R_inf ≤ R := hRinf
  have hμR_ge_Rinf : R_inf ≤ μ * R := by nlinarith
  have hEnv_le : ∀ τ : ℕ, dwellEnvelope ρ μ R δ D τ ≤ μ * R := by
    intro τ
    unfold dwellEnvelope
    have hPow_le : ρ ^ (min τ D) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
    change ρ ^ (min τ D) * (μ * R) + (1 - ρ ^ (min τ D)) * R_inf ≤ μ * R
    nlinarith
  have hEnv_ge_Rinf : ∀ τ : ℕ, R_inf ≤ dwellEnvelope ρ μ R δ D τ := by
    intro τ
    unfold dwellEnvelope
    have hPow_nonneg : 0 ≤ ρ ^ (min τ D) := pow_nonneg hρ0 _
    change R_inf ≤ ρ ^ (min τ D) * (μ * R) + (1 - ρ ^ (min τ D)) * R_inf
    nlinarith
  have hCert : ViabilityCert P guard K := by
    refine ⟨?_, ?_⟩
    · intro s hs
      exact le_trans hs (hEnv_le s.timer)
    · intro s a s' hP hs
      rcases hStep s a s' hP with ⟨hMode, hTimer, hV⟩ | ⟨hTimerGe, hTimerZero, hV⟩
      · dsimp only [K] at hs ⊢
        rw [hTimer]
        have hBound : V s'.mode s'.x ≤ ρ * dwellEnvelope ρ μ R δ D s.timer + δ :=
          le_trans hV (by linarith [mul_le_mul_of_nonneg_left hs hρ0])
        by_cases hLt : s.timer < D
        · have hMin1 : min s.timer D = s.timer := Nat.min_eq_left (Nat.le_of_lt hLt)
          have hMin2 : min (s.timer + 1) D = s.timer + 1 := Nat.min_eq_left hLt
          have hExact : ρ * dwellEnvelope ρ μ R δ D s.timer + δ =
              dwellEnvelope ρ μ R δ D (s.timer + 1) := by
            unfold dwellEnvelope
            change ρ * (ρ ^ (min s.timer D) * (μ * R) + (1 - ρ ^ (min s.timer D)) * R_inf) + δ =
              ρ ^ (min (s.timer + 1) D) * (μ * R) + (1 - ρ ^ (min (s.timer + 1) D)) * R_inf
            rw [hMin1, hMin2, pow_succ, hδ_eq]
            ring
          exact le_trans hBound (le_of_eq hExact)
        · have hGe : D ≤ s.timer := Nat.le_of_not_lt hLt
          have hMin1 : min s.timer D = D := Nat.min_eq_right hGe
          have hMin2 : min (s.timer + 1) D = D := Nat.min_eq_right (Nat.le_trans hGe (Nat.le_succ _))
          have hEqEnv : dwellEnvelope ρ μ R δ D (s.timer + 1) = dwellEnvelope ρ μ R δ D s.timer := by
            unfold dwellEnvelope
            rw [hMin1, hMin2]
          have hGeRinf : R_inf ≤ dwellEnvelope ρ μ R δ D s.timer := hEnv_ge_Rinf s.timer
          rw [hEqEnv]
          have hStay : ρ * dwellEnvelope ρ μ R δ D s.timer + δ ≤
              dwellEnvelope ρ μ R δ D s.timer := by
            have hAux : ρ * dwellEnvelope ρ μ R δ D s.timer + (1 - ρ) * R_inf ≤
                dwellEnvelope ρ μ R δ D s.timer := by
              nlinarith
            linarith [hδ_eq]
          exact le_trans hBound hStay
      · dsimp only [K] at hs ⊢
        rw [hTimerZero]
        have hMinD : min s.timer D = D := Nat.min_eq_right hTimerGe
        have hAtD : dwellEnvelope ρ μ R δ D s.timer ≤ R := by
          unfold dwellEnvelope
          rw [hMinD]
          exact hDwell
        have hVleR : V s.mode s.x ≤ R := le_trans hs hAtD
        have hEnvZero : dwellEnvelope ρ μ R δ D 0 = μ * R := by
          unfold dwellEnvelope
          simp
        rw [hEnvZero]
        exact le_trans hV (mul_le_mul_of_nonneg_left hVleR (by linarith))
  refine ⟨hCert, fun s hs => ?_⟩
  have hKern : ViabilityKernel P guard s := hCert.kernel hs
  have hGfp : Gfp (guardBoxOp (stepRel P) guard) s := kernelIffGfp.mp hKern
  have hTrace : ∀ t, (∃ as, Trace P s as t) → guard t :=
    (gfpStepViability P guard s).mp hGfp
  have hRun : ∀ r : Run P, r.state 0 = s → ∀ n : ℕ, guard (r.state n) := by
    intro r hr0 n
    have hTr := r.windowTrace n 0
    rw [hr0, Nat.zero_add] at hTr
    exact hTrace (r.state n) ⟨r.window 0 n, hTr⟩
  exact ⟨hKern, hGfp, hTrace, hRun⟩

/-- **Zero-Dwell Energy-Drop Handoff (`energyDropHandoffViabilityCert`):**
When switching from `K_old` (`false`) to `K_new` (`true`) never increases energy (`V m' x' ≤ V m x`)
and each mode contracts with `δ / (1 - ρ) ≤ R`, the ball `V s.mode s.x ≤ R` is a direct
`ViabilityCert`, `ViabilityKernel`, and `Gfp` with **zero dwell time**. -/
theorem energyDropHandoffViabilityCert
    {X A : Type*}
    (P : Process (SwitchedState Bool X) A)
    (V : Bool → X → ℝ)
    {ρ δ R : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hR : δ / (1 - ρ) ≤ R)
    (hStep : ∀ s a s', P.step s a s' →
      (s'.mode = s.mode ∧ V s'.mode s'.x ≤ ρ * V s.mode s.x + δ) ∨
      (V s'.mode s'.x ≤ V s.mode s.x)) :
    let guard : SwitchedState Bool X → Prop := fun s => V s.mode s.x ≤ R
    ViabilityCert P guard guard ∧
    (∀ s, guard s →
      ViabilityKernel P guard s ∧
      Gfp (guardBoxOp (stepRel P) guard) s) := by
  intro guard
  have hGap : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hAbsorb : ρ * R + δ ≤ R := by
    have hMul := (div_le_iff₀ hGap).mp hR
    linarith
  have hCert : ViabilityCert P guard guard := by
    refine ⟨fun _ hs => hs, fun s a s' hP hs => ?_⟩
    rcases hStep s a s' hP with ⟨_, hV⟩ | hDrop
    · dsimp only [guard] at hs ⊢
      have hMul : ρ * V s.mode s.x ≤ ρ * R := mul_le_mul_of_nonneg_left hs hρ0
      linarith
    · exact le_trans hDrop hs
  exact ⟨hCert, fun s hs =>
    let hKern := hCert.kernel hs
    ⟨hKern, kernelIffGfp.mp hKern⟩⟩

/-- Direct bridge lifting `ContractionAndTracking` Euclidean tracking-ball contraction to a
switched `K_old → K_new` process (`Mode = Bool`) under dwell-time handoff (`D ≥ 1`, `μ ≥ 1`). -/
theorem switchedTrackingBallViability
    {d : ℕ} {A : Type*}
    (P : Process (SwitchedState Bool ((Fin d → ℝ) × (Fin d → ℝ))) A)
    {ρ μ δ R : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hμ1 : 1 ≤ μ) (hδ0 : 0 ≤ δ) (hR0 : 0 ≤ R)
    (hDwell : ρ ^ D * (μ * R) + (1 - ρ ^ D) * (δ / (1 - ρ)) ≤ R)
    (hStep : ∀ s a s', P.step s a s' →
      (s'.mode = s.mode ∧ s'.timer = s.timer + 1 ∧
        eucNorm (s'.x.1 - s'.x.2) ≤ ρ * eucNorm (s.x.1 - s.x.2) + δ) ∨
      (D ≤ s.timer ∧ s'.timer = 0 ∧
        eucNorm (s'.x.1 - s'.x.2) ≤ μ * eucNorm (s.x.1 - s.x.2))) :
    let guard : SwitchedState Bool ((Fin d → ℝ) × (Fin d → ℝ)) → Prop :=
      fun s => eucNorm (s.x.1 - s.x.2) ≤ μ * R
    ∀ s, eucNorm (s.x.1 - s.x.2) ≤ dwellEnvelope ρ μ R δ D s.timer →
      ViabilityKernel P guard s ∧
      Gfp (guardBoxOp (stepRel P) guard) s ∧
      (∀ t, (∃ as, Trace P s as t) → guard t) ∧
      (∀ r : Run P, r.state 0 = s → ∀ n : ℕ, guard (r.state n)) := by
  intro guard s hs
  have hPowLt : ρ ^ D < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.ne_of_gt hD)
  have hPos : 0 < 1 - ρ ^ D := sub_pos.mpr hPowLt
  have hPowNonneg : 0 ≤ ρ ^ D := pow_nonneg hρ0 D
  have hRinf : δ / (1 - ρ) ≤ R := by
    have h1 : (1 - ρ ^ D) * (δ / (1 - ρ)) ≤ (1 - μ * ρ ^ D) * R := by
      have hSub : ρ ^ D * (μ * R) = (μ * ρ ^ D) * R := by ring
      linarith
    have h2 : (1 - μ * ρ ^ D) * R ≤ (1 - ρ ^ D) * R := by
      have hMul : ρ ^ D ≤ μ * ρ ^ D := by nlinarith
      exact mul_le_mul_of_nonneg_right (by linarith) hR0
    exact le_of_mul_le_mul_left (le_trans h1 h2) hPos
  exact (switchedContractionViabilityCert P (fun _ x => eucNorm (x.1 - x.2))
    hρ0 hρ1 hμ1 hδ0 hR0 hRinf hDwell hStep).2 s hs

/-- Counterexample: the mode flips at every step and `x` doubles at every step. From `x = 1`, the
state leaves every finite radius `R`, so `ViabilityKernel` fails. The factor `2` can be read as a
jump by `4` times a contraction by `1/2`; the statement contains only the factor `2`. -/
theorem fastSwitchingRefutesViability (R : ℝ) :
    let P : Process (SwitchedState Bool ℝ) Unit := {
      step := fun s _ s' => s'.mode = !s.mode ∧ s'.x = 2 * s.x ∧ s'.timer = 0
    }
    let s₀ : SwitchedState Bool ℝ := ⟨false, 1, 0⟩
    ¬ ViabilityKernel P (fun s => s.x ≤ R) s₀ := by
  intro P s₀ hKern
  have hReach : ∀ n : ℕ, Reach P s₀ ⟨n % 2 == 1, (2 : ℝ) ^ n, 0⟩ := by
    intro n
    induction n with
    | zero =>
      simpa [s₀] using Reach.refl P s₀
    | succ n ih =>
      have hStep : P.step ⟨n % 2 == 1, (2 : ℝ) ^ n, 0⟩ ()
          ⟨(n + 1) % 2 == 1, (2 : ℝ) ^ (n + 1), 0⟩ := by
        refine ⟨?_, ?_, rfl⟩
        · cases h : n % 2 with
          | zero =>
            have h1 : (n + 1) % 2 = 1 := by omega
            simp [h1]
          | succ k =>
            have hEq : n % 2 = 1 := by omega
            have h1 : (n + 1) % 2 = 0 := by omega
            have hk : k = 0 := by omega
            subst hk
            simp [h1]
        · rw [pow_succ]; ring
      exact Reach.trans ih (Reach.ofStep hStep)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hBound : (2 : ℝ) ^ n ≤ R := hKern _ (hReach n)
  have hNatLe : (n : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n))
  linarith

end Dao.Analysis.Dynamics.SwitchedContractionViability
