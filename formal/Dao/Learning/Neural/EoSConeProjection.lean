import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unfolding
import Dao.Core.Meta
import Dao.Analysis.Dynamics.DescentAndInvariance
import Dao.Analysis.Geometry.EuclideanProjection
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic
import Mathlib.Topology.Compactness.Compact

/-!
# Multi-Eigenvalue EoS Cone Projection and Mode-Selection LCP

**Main theorem.** `multiEosLcpIffConeProjection`: for nonnegative `uStar`, solving the multi-eigenvalue EoS linear complementarity problem is equivalent to cone projection of the central-flow drift.

**Main theorem.** `multiEosLcpExistsUniqueOfSpd`: when `Γ` is uniformly bounded below in norm (`lamMin > 0`), the mode-selection LCP has a unique solution `uStar`.

Proved inside this model:
- Euclidean matrix algebra, `MultiEosSystem` / `multiEosStep` surrogate fixed-point map, and
  Lyapunov functionals (`§1`).
- Central-flow cone projection and mode-selection LCP equivalence (`multiEosLcpIffNnlMinimizer`,
  `multiEosLcpIffConeProjection`), SPD existence/uniqueness (`multiEosLcpExistsUniqueOfSpd`), and
  a one-step bound for a suppressed mode (`multiEosSuppressedModeExtinction`): its sharpness drops
  by at least `η * Δ_j / 2` while the coupling deviation is at most `Δ_j` (`§2`).

External assumptions & scope:
- **Frozen Extension Scope:** `multiEosStep` is a discrete-time **surrogate fixed-point map**
  modeling `k ≥ 1` EoS and `m ≥ 1` slow coordinates, unbridged to full-network gradient descent
  (any link to full-network GD relies on an unformalized ISS remainder hypothesis). This module
  and its companion `Dao.Learning.Neural.EoSHypocoerciveTube` are frozen against further
  surrogate-only expansion unless bridging directly to actual network GD.
- Split from the former `MultiEigenvalueEoS.lean` (3,313 LOC, Decision 3 = A).
- Zero `Dao.Alignment` consumers.

Contract:
- Mathlib extension (`Dao.Learning.Neural`); zero imports from `Dao.Alignment`.
-/

namespace Dao.Learning.Neural.EoSConeProjection

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Dynamics.DescentAndInvariance
open scoped BigOperators Matrix

/-! ## Section 1: Euclidean Matrix Algebra, Dynamics, and Lyapunov Functionals -/

/-- Adjoint identity for `eucDot` and `Matrix.mulVec`:
`⟨x, Γ *ᵥ u⟩ = ⟨Γᵀ *ᵥ x, u⟩`. -/
theorem multiEosEucDotMulVecAdj {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (x : Fin m → ℝ) (u : Fin k → ℝ) :
    eucDot x (Γ *ᵥ u) = eucDot (Γ.transpose *ᵥ x) u := by
  unfold eucDot
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Gram energy identity: `‖Γ *ᵥ u‖₂² = ⟨u, (Γᵀ * Γ) *ᵥ u⟩`. -/
theorem multiEosEucSqNormMulVecEqGram {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin k → ℝ) :
    eucSqNorm (Γ *ᵥ u) = eucDot u ((Γ.transpose * Γ) *ᵥ u) := by
  unfold eucSqNorm
  rw [multiEosEucDotMulVecAdj, Matrix.mulVec_mulVec, eucDotComm]

/-- Operator-norm transfer to transpose: if `‖Γ *ᵥ v‖² ≤ LG ‖v‖²` for all `v`, then
`‖Γᵀ *ᵥ y‖² ≤ LG ‖y‖²` for all `y`. -/
theorem multiEosEucSqNormTransposeLe {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ) {LG : ℝ}
    (hLG : 0 ≤ LG) (hOp : ∀ v : Fin k → ℝ, eucSqNorm (Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (y : Fin m → ℝ) :
    eucSqNorm (Γ.transpose *ᵥ y) ≤ LG * eucSqNorm y := by
  let v := Γ.transpose *ᵥ y
  by_cases hv : eucSqNorm v = 0
  · rw [hv]
    exact mul_nonneg hLG (eucSqNormNonneg y)
  · have hvPos : 0 < eucSqNorm v := lt_of_le_of_ne (eucSqNormNonneg v) (Ne.symm hv)
    have hId : eucSqNorm v = eucDot y (Γ *ᵥ v) := by
      unfold eucSqNorm
      exact (multiEosEucDotMulVecAdj Γ y v).symm
    have hCS : eucSqNorm v ≤ eucNorm y * eucNorm (Γ *ᵥ v) := by
      calc eucSqNorm v = eucDot y (Γ *ᵥ v) := hId
        _ ≤ |eucDot y (Γ *ᵥ v)| := le_abs_self _
        _ ≤ eucNorm y * eucNorm (Γ *ᵥ v) := absEucDotLeMulEucNorm y (Γ *ᵥ v)
    have hSq : (eucSqNorm v) ^ 2 ≤ (eucNorm y * eucNorm (Γ *ᵥ v)) ^ 2 :=
      sq_le_sq' (by linarith [hvPos]) hCS
    have hNormY : eucNorm y ^ 2 = eucSqNorm y := by
      unfold eucNorm; exact Real.sq_sqrt (eucSqNormNonneg y)
    have hNormGv : eucNorm (Γ *ᵥ v) ^ 2 = eucSqNorm (Γ *ᵥ v) := by
      unfold eucNorm; exact Real.sq_sqrt (eucSqNormNonneg _)
    have hSq2 : (eucSqNorm v) ^ 2 ≤ LG * eucSqNorm y * eucSqNorm v := by
      calc (eucSqNorm v) ^ 2 ≤ eucNorm y ^ 2 * eucNorm (Γ *ᵥ v) ^ 2 := by
            nlinarith [hSq]
        _ = eucSqNorm y * eucSqNorm (Γ *ᵥ v) := by rw [hNormY, hNormGv]
        _ ≤ eucSqNorm y * (LG * eucSqNorm v) :=
            mul_le_mul_of_nonneg_left (hOp v) (eucSqNormNonneg y)
        _ = LG * eucSqNorm y * eucSqNorm v := by ring
    nlinarith [mul_le_mul_of_nonneg_right (by linarith [hSq2] :
      eucSqNorm v * eucSqNorm v ≤ (LG * eucSqNorm y) * eucSqNorm v) (inv_pos.mpr hvPos).le,
      show eucSqNorm v * eucSqNorm v * (eucSqNorm v)⁻¹ = eucSqNorm v by field_simp [hvPos.ne'],
      show LG * eucSqNorm y * eucSqNorm v * (eucSqNorm v)⁻¹ = LG * eucSqNorm y by
        field_simp [hvPos.ne']]

/-- Column-span membership predicate `∃ ξ, x = Γ *ᵥ ξ` (handles arbitrary rank `k, m`). -/
def MultiEosInRange {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ) (x : Fin m → ℝ) : Prop :=
  ∃ ξ : Fin k → ℝ, x = Γ *ᵥ ξ

theorem multiEosInRangeZero {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ) :
    MultiEosInRange Γ 0 :=
  ⟨0, by simp⟩

theorem multiEosInRangeMulVec {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ) (u : Fin k → ℝ) :
    MultiEosInRange Γ (Γ *ᵥ u) :=
  ⟨u, rfl⟩

theorem multiEosInRangeAdd {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ) {x y : Fin m → ℝ}
    (hx : MultiEosInRange Γ x) (hy : MultiEosInRange Γ y) :
    MultiEosInRange Γ (x + y) := by
  obtain ⟨ξx, rfl⟩ := hx
  obtain ⟨ξy, rfl⟩ := hy
  exact ⟨ξx + ξy, by simp [Matrix.mulVec_add]⟩

theorem multiEosInRangeSub {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ) {x y : Fin m → ℝ}
    (hx : MultiEosInRange Γ x) (hy : MultiEosInRange Γ y) :
    MultiEosInRange Γ (x - y) := by
  obtain ⟨ξx, rfl⟩ := hx
  obtain ⟨ξy, rfl⟩ := hy
  exact ⟨ξx - ξy, by simp [Matrix.mulVec_sub]⟩

theorem multiEosInRangeSmul {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ) (c : ℝ) {x : Fin m → ℝ}
    (hx : MultiEosInRange Γ x) :
    MultiEosInRange Γ (c • x) := by
  obtain ⟨ξ, rfl⟩ := hx
  exact ⟨c • ξ, by simp [Matrix.mulVec_smul]⟩

/-- Coupled nonlinear multi-eigenvalue EoS dynamics on `ℝ^m × ℝ^k`:
- `Γ`: `m × k` sharpness-gradient matrix `(∇λ₁, …, ∇λ_k)`
- `Q`: `k × k` symmetric quartic softening matrix
- `d`: slow drift vector (`a = Γᵀ d` progressive sharpening)
- `η`: discrete GD step size (`η > 0`). -/
structure MultiEosSystem (m k : ℕ) where
  Γ : Matrix (Fin m) (Fin k) ℝ
  Q : Matrix (Fin k) (Fin k) ℝ
  d : Fin m → ℝ
  η : ℝ

/-- Effective excess sharpness vector `δ̃(z, u) = Γᵀ z - Q u` (scaled around `2 / η`). -/
noncomputable def multiEosDelta {m k : ℕ} (sys : MultiEosSystem m k)
    (z : Fin m → ℝ) (u : Fin k → ℝ) : Fin k → ℝ :=
  sys.Γ.transpose *ᵥ z - sys.Q *ᵥ u

/-- Exact one-step discrete multi-eigenvalue EoS update `(z', u')`. -/
noncomputable def multiEosStep {m k : ℕ} (sys : MultiEosSystem m k)
    (state : (Fin m → ℝ) × (Fin k → ℝ)) : (Fin m → ℝ) × (Fin k → ℝ) :=
  let z := state.1
  let u := state.2
  let δ := multiEosDelta sys z u
  (z + sys.η • sys.d - (sys.η / 2) • (sys.Γ *ᵥ u),
   fun i => (1 + sys.η * δ i) ^ 2 * u i)

/-- Perturbed one-step update incorporating higher-order `C³` remainders `(rz, ru)`. -/
noncomputable def multiEosPerturbedStep {m k : ℕ} (sys : MultiEosSystem m k)
    (state : (Fin m → ℝ) × (Fin k → ℝ))
    (rem : (Fin m → ℝ) × (Fin k → ℝ)) : (Fin m → ℝ) × (Fin k → ℝ) :=
  let base := multiEosStep sys state
  (base.1 + rem.1, base.2 + rem.2)

/-- Iterated unperturbed trajectory of `multiEosStep`. -/
noncomputable def multiEosTraj {m k : ℕ} (sys : MultiEosSystem m k)
    (s₀ : (Fin m → ℝ) × (Fin k → ℝ)) : ℕ → (Fin m → ℝ) × (Fin k → ℝ)
  | 0 => s₀
  | t + 1 => multiEosStep sys (multiEosTraj sys s₀ t)

/-- Scalar Bregman divergence `u - u* - u* * log(u / u*)` on fast mode energy `u`. -/
noncomputable def multiEosBregman (uStar u : ℝ) : ℝ :=
  u - uStar - uStar * Real.log (u / uStar)

/-- Ambient Bregman–quadratic Hamiltonian around equilibrium `(z*, u*)`:
`V(z, u) = (1/2) ‖z - z*‖² + (1/4) ∑_i (u_i - u*_i - u*_i log(u_i / u*_i))`. -/
noncomputable def multiEosHamiltonian {m k : ℕ}
    (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    (z : Fin m → ℝ) (u : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * eucSqNorm (z - zStar) +
    (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (u i)

/-- Hypocoercive perturbed Lyapunov functional:
`W_γ(z, u) = V(z, u) - γ ⟨Γᵀ (z - z*), u - u*⟩`. -/
noncomputable def multiEosHypoLyapunov {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (zStar : Fin m → ℝ) (uStar : Fin k → ℝ) (γ : ℝ)
    (z : Fin m → ℝ) (u : Fin k → ℝ) : ℝ :=
  multiEosHamiltonian zStar uStar z u -
    γ * eucDot (Γ.transpose *ᵥ (z - zStar)) (u - uStar)

/-! ## Section 2 (Pillar 1): Central-Flow Cone Projection & Mode-Selection LCP -/

/-- NNLS quadratic objective `Φ(u) = (1/4) ‖Γ u‖₂² - ⟨d, Γ u⟩`. -/
noncomputable def multiEosNnlObj {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) (u : Fin k → ℝ) : ℝ :=
  (1 / 4 : ℝ) * eucSqNorm (Γ *ᵥ u) - eucDot d (Γ *ᵥ u)

/-- LCP slack vector `s(u) = (1/2) (Γᵀ Γ) u - Γᵀ d`. -/
noncomputable def multiEosSlack {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) (u : Fin k → ℝ) : Fin k → ℝ :=
  (1 / 2 : ℝ) • ((Γ.transpose * Γ) *ᵥ u) - Γ.transpose *ᵥ d

/-- Central-Flow effective drift `v_CF(u) = d - (1/2) Γ u`. -/
noncomputable def multiEosCfDrift {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) (u : Fin k → ℝ) : Fin m → ℝ :=
  d - (1 / 2 : ℝ) • (Γ *ᵥ u)

/-- Multi-mode linear complementarity condition on `u* : Fin k → ℝ`. -/
def MultiEosIsLCP {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) (uStar : Fin k → ℝ) : Prop :=
  (∀ i : Fin k, 0 ≤ uStar i) ∧
  (∀ i : Fin k, 0 ≤ multiEosSlack Γ d uStar i) ∧
  (∀ i : Fin k, uStar i * multiEosSlack Γ d uStar i = 0)

/-- Euclidean projection onto the sharpness-non-increasing cone
`C_Γ = {v ∈ ℝ^m | ∀ i, (Γᵀ v)_i ≤ 0}`. -/
def MultiEosIsConeProj {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (d vStar : Fin m → ℝ) : Prop :=
  (∀ i : Fin k, (Γ.transpose *ᵥ vStar) i ≤ 0) ∧
  (∀ v : Fin m → ℝ, (∀ i : Fin k, (Γ.transpose *ᵥ v) i ≤ 0) →
    eucSqNorm (d - vStar) ≤ eucSqNorm (d - v))

/-- Exact identity relating `Γᵀ (v_CF(u))` and `-multiEosSlack Γ d u`. -/
theorem multiEosTransposeCfDriftEqNegSlack {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) (u : Fin k → ℝ) :
    Γ.transpose *ᵥ multiEosCfDrift Γ d u = -multiEosSlack Γ d u := by
  ext i
  simp [multiEosCfDrift, multiEosSlack, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec]

/-- Exact quadratic expansion of `multiEosNnlObj`:
`Φ(u + h) - Φ(u) = ⟨h, slack(u)⟩ + (1/4) ‖Γ h‖₂²`. -/
theorem multiEosNnlObjAddEq {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) (u h : Fin k → ℝ) :
    multiEosNnlObj Γ d (u + h) - multiEosNnlObj Γ d u =
      eucDot h (multiEosSlack Γ d u) + (1 / 4 : ℝ) * eucSqNorm (Γ *ᵥ h) := by
  unfold multiEosNnlObj multiEosSlack
  have hMul : Γ *ᵥ (u + h) = Γ *ᵥ u + Γ *ᵥ h := Matrix.mulVec_add Γ u h
  have hSq : eucSqNorm (Γ *ᵥ u + Γ *ᵥ h) =
      eucSqNorm (Γ *ᵥ u) + 2 * eucDot (Γ *ᵥ u) (Γ *ᵥ h) + eucSqNorm (Γ *ᵥ h) := by
    unfold eucSqNorm
    rw [eucDotAddLeft, eucDotAddRight, eucDotAddRight, eucDotComm (Γ *ᵥ h) (Γ *ᵥ u)]
    ring
  rw [hMul, hSq, eucDotAddRight, eucDotSubRight, eucDotSmulRight]
  have h1 : eucDot h ((Γ.transpose * Γ) *ᵥ u) = eucDot (Γ *ᵥ u) (Γ *ᵥ h) := by
    rw [← Matrix.mulVec_mulVec, eucDotComm, ← multiEosEucDotMulVecAdj]
  have h2 : eucDot h (Γ.transpose *ᵥ d) = eucDot d (Γ *ᵥ h) := by
    rw [eucDotComm, ← multiEosEucDotMulVecAdj]
  rw [h1, h2]
  ring

/-- **Pillar 1a (`multiEosLcpIffNnlMinimizer`):**
For ANY `(m, k)` and ANY `Γ : Matrix (Fin m) (Fin k) ℝ`, `u* ≥ 0` minimizes `Φ(u)` over `{u ≥ 0}`
if and only if `u*` solves the LCP `MultiEosIsLCP Γ d u*`. -/
@[pillar P2 construction]
theorem multiEosLcpIffNnlMinimizer {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) (uStar : Fin k → ℝ) (hNonneg : ∀ i : Fin k, 0 ≤ uStar i) :
    (∀ v : Fin k → ℝ, (∀ i : Fin k, 0 ≤ v i) →
      multiEosNnlObj Γ d uStar ≤ multiEosNnlObj Γ d v) ↔
    MultiEosIsLCP Γ d uStar := by
  constructor
  · intro hMin
    have hSlackNonneg : ∀ j : Fin k, 0 ≤ multiEosSlack Γ d uStar j := by
      intro j
      by_contra hNeg
      have hLt : multiEosSlack Γ d uStar j < 0 := lt_of_not_ge hNeg
      let c : ℝ := eucSqNorm (Γ *ᵥ Pi.single j (1 : ℝ))
      have hc : 0 ≤ c := eucSqNormNonneg _
      let t : ℝ := (-multiEosSlack Γ d uStar j) / (c + 1)
      have htPos : 0 < t := div_pos (neg_pos.mpr hLt) (by linarith)
      let v : Fin k → ℝ := uStar + t • Pi.single j (1 : ℝ)
      have hvNonneg : ∀ i : Fin k, 0 ≤ v i := by
        intro i
        by_cases hi : i = j
        · subst hi
          simp [v]
          linarith [hNonneg i]
        · simp [v, hi]
          exact hNonneg i
      have hLe := hMin v hvNonneg
      have hExp := multiEosNnlObjAddEq Γ d uStar (t • Pi.single j (1 : ℝ))
      have hvEq : uStar + t • Pi.single j (1 : ℝ) = v := rfl
      rw [hvEq] at hExp
      have hDot : eucDot (t • Pi.single j (1 : ℝ)) (multiEosSlack Γ d uStar) =
          t * multiEosSlack Γ d uStar j := by
        rw [eucDotSmulLeft]
        congr 1
        unfold eucDot
        simp [Pi.single_apply]
      have hQuad : eucSqNorm (Γ *ᵥ (t • Pi.single j (1 : ℝ))) = t ^ 2 * c := by
        have hSmul : Γ *ᵥ (t • Pi.single j (1 : ℝ)) = t • (Γ *ᵥ Pi.single j (1 : ℝ)) :=
          Matrix.mulVec_smul Γ t _
        rw [hSmul]
        unfold eucSqNorm
        rw [eucDotSmulLeft, eucDotSmulRight]
        dsimp only [c, eucSqNorm]
        ring
      rw [hDot, hQuad] at hExp
      have hBound : t * c ≤ -multiEosSlack Γ d uStar j := by
        calc t * c = (-multiEosSlack Γ d uStar j) * (c / (c + 1)) := by
              simp only [t]; ring
          _ ≤ (-multiEosSlack Γ d uStar j) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
                (neg_nonneg.mpr hLt.le)
          _ = -multiEosSlack Γ d uStar j := mul_one _
      have hSq : (1 / 4 : ℝ) * (t ^ 2 * c) ≤ (t / 4) * (-multiEosSlack Γ d uStar j) := by
        have hEq : (1 / 4 : ℝ) * (t ^ 2 * c) = (t / 4) * (t * c) := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hBound (by linarith)
      have hStrict : t * multiEosSlack Γ d uStar j < 0 := mul_neg_of_pos_of_neg htPos hLt
      linarith
    refine ⟨hNonneg, hSlackNonneg, fun j => ?_⟩
    by_contra hNe
    have hProdPos : 0 < uStar j * multiEosSlack Γ d uStar j :=
      lt_of_le_of_ne (mul_nonneg (hNonneg j) (hSlackNonneg j)) (Ne.symm hNe)
    have huPos : 0 < uStar j := by
      by_contra hU
      have hU0 : uStar j = 0 := le_antisymm (le_of_not_gt hU) (hNonneg j)
      simp [hU0] at hProdPos
    have hsPos : 0 < multiEosSlack Γ d uStar j := by
      by_contra hS
      have hS0 : multiEosSlack Γ d uStar j = 0 := le_antisymm (le_of_not_gt hS) (hSlackNonneg j)
      simp [hS0] at hProdPos
    let c : ℝ := eucSqNorm (Γ *ᵥ Pi.single j (1 : ℝ))
    have hc : 0 ≤ c := eucSqNormNonneg _
    let t : ℝ := min (uStar j) (multiEosSlack Γ d uStar j / (c + 1))
    have htPos : 0 < t := lt_min huPos (div_pos hsPos (by linarith))
    let v : Fin k → ℝ := uStar + (-t) • Pi.single j (1 : ℝ)
    have hvNonneg : ∀ i : Fin k, 0 ≤ v i := by
      intro i
      by_cases hi : i = j
      · subst hi
        simp [v]
        linarith [min_le_left (uStar i) (multiEosSlack Γ d uStar i / (c + 1))]
      · simp [v, hi]
        exact hNonneg i
    have hLe := hMin v hvNonneg
    have hExp := multiEosNnlObjAddEq Γ d uStar ((-t) • Pi.single j (1 : ℝ))
    have hvEq : uStar + (-t) • Pi.single j (1 : ℝ) = v := rfl
    rw [hvEq] at hExp
    have hDot : eucDot ((-t) • Pi.single j (1 : ℝ)) (multiEosSlack Γ d uStar) =
        -t * multiEosSlack Γ d uStar j := by
      rw [eucDotSmulLeft]
      have hSingle : eucDot (Pi.single j (1 : ℝ)) (multiEosSlack Γ d uStar) =
          multiEosSlack Γ d uStar j := by
        unfold eucDot
        simp [Pi.single_apply]
      rw [hSingle]
    have hQuad : eucSqNorm (Γ *ᵥ ((-t) • Pi.single j (1 : ℝ))) = t ^ 2 * c := by
      have hSmul : Γ *ᵥ ((-t) • Pi.single j (1 : ℝ)) = (-t) • (Γ *ᵥ Pi.single j (1 : ℝ)) :=
        Matrix.mulVec_smul Γ (-t) _
      rw [hSmul]
      unfold eucSqNorm
      rw [eucDotSmulLeft, eucDotSmulRight]
      dsimp only [c, eucSqNorm]
      ring
    rw [hDot, hQuad] at hExp
    have hTc : t * c ≤ multiEosSlack Γ d uStar j := by
      calc t * c ≤ (multiEosSlack Γ d uStar j / (c + 1)) * c :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hc
        _ = multiEosSlack Γ d uStar j * (c / (c + 1)) := by ring
        _ ≤ multiEosSlack Γ d uStar j * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hsPos.le
        _ = multiEosSlack Γ d uStar j := mul_one _
    have hSq : (1 / 4 : ℝ) * (t ^ 2 * c) ≤ (t / 4) * multiEosSlack Γ d uStar j := by
      have hEq : (1 / 4 : ℝ) * (t ^ 2 * c) = (t / 4) * (t * c) := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hTc (by linarith)
    have hMain : 0 < t * multiEosSlack Γ d uStar j := mul_pos htPos hsPos
    linarith
  · intro hLcp v hvNonneg
    obtain ⟨_, hSlack, hComp⟩ := hLcp
    have hExp := multiEosNnlObjAddEq Γ d uStar (v - uStar)
    have hvEq : uStar + (v - uStar) = v := add_sub_cancel uStar v
    rw [hvEq] at hExp
    have hDotNonneg : 0 ≤ eucDot (v - uStar) (multiEosSlack Γ d uStar) := by
      rw [eucDotSubLeft]
      have hLeft : 0 ≤ eucDot v (multiEosSlack Γ d uStar) := by
        unfold eucDot
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hvNonneg i) (hSlack i)
      have hRight : eucDot uStar (multiEosSlack Γ d uStar) = 0 := by
        unfold eucDot
        exact Finset.sum_eq_zero fun i _ => hComp i
      linarith
    have hQuadNonneg : 0 ≤ (1 / 4 : ℝ) * eucSqNorm (Γ *ᵥ (v - uStar)) :=
      mul_nonneg (by norm_num) (eucSqNormNonneg _)
    linarith

/-- **Pillar 1b (`multiEosLcpIffConeProjection`):**
For ANY `(m, k)` and ANY `u* ≥ 0`, `u*` solves the multi-mode LCP iff the Central-Flow drift
`v_CF = d - (1/2) Γ u*` is the exact Euclidean projection of `d` onto the sharpness-non-increasing
cone `C_Γ = {v ∈ ℝ^m | ∀ i, (Γᵀ v)_i ≤ 0}`. -/
@[pillar P1 construction]
theorem multiEosLcpIffConeProjection {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) (uStar : Fin k → ℝ) (hNonneg : ∀ i : Fin k, 0 ≤ uStar i) :
    MultiEosIsLCP Γ d uStar ↔ MultiEosIsConeProj Γ d (multiEosCfDrift Γ d uStar) := by
  let vStar := multiEosCfDrift Γ d uStar
  have hTrans : Γ.transpose *ᵥ vStar = -multiEosSlack Γ d uStar :=
    multiEosTransposeCfDriftEqNegSlack Γ d uStar
  constructor
  · intro hLcp
    obtain ⟨_, hSlack, hComp⟩ := hLcp
    refine ⟨fun i => ?_, fun v hv => ?_⟩
    · rw [congrFun hTrans i]
      simp only [Pi.neg_apply]
      linarith [hSlack i]
    · have hExp : eucSqNorm (d - v) - eucSqNorm (d - vStar) =
          eucSqNorm (vStar - v) + 2 * eucDot (d - vStar) (vStar - v) := by
        have hEq : d - v = (d - vStar) + (vStar - v) := by ext j; simp
        rw [hEq]
        unfold eucSqNorm
        rw [eucDotAddLeft, eucDotAddRight, eucDotAddRight, eucDotComm (vStar - v) (d - vStar)]
        ring
      have hDv : d - vStar = (1 / 2 : ℝ) • (Γ *ᵥ uStar) := by
        ext j
        simp [vStar, multiEosCfDrift]
      have hCross : 2 * eucDot (d - vStar) (vStar - v) =
          eucDot uStar (Γ.transpose *ᵥ vStar - Γ.transpose *ᵥ v) := by
        rw [hDv, eucDotSmulLeft]
        have hMul : 2 * ((1 / 2 : ℝ) * eucDot (Γ *ᵥ uStar) (vStar - v)) =
            eucDot (Γ *ᵥ uStar) (vStar - v) := by ring
        rw [hMul, eucDotComm, multiEosEucDotMulVecAdj, eucDotComm, Matrix.mulVec_sub]
      have hCrossNonneg : 0 ≤ 2 * eucDot (d - vStar) (vStar - v) := by
        rw [hCross, hTrans]
        unfold eucDot
        refine Finset.sum_nonneg fun i _ => ?_
        have hTerm1 : uStar i * (-multiEosSlack Γ d uStar i) = 0 := by
          have := hComp i; linarith
        have hTerm2 : 0 ≤ uStar i * (-(Γ.transpose *ᵥ v) i) :=
          mul_nonneg (hNonneg i) (neg_nonneg.mpr (hv i))
        simp only [Pi.sub_apply, Pi.neg_apply]
        linarith [hTerm1, hTerm2, show uStar i * (-multiEosSlack Γ d uStar i - (Γ.transpose *ᵥ v) i) =
          uStar i * (-multiEosSlack Γ d uStar i) + uStar i * (-(Γ.transpose *ᵥ v) i) by ring]
      have hSqNonneg : 0 ≤ eucSqNorm (vStar - v) := eucSqNormNonneg _
      linarith
  · intro hProj
    obtain ⟨hCone, hMin⟩ := hProj
    have hSlack : ∀ i : Fin k, 0 ≤ multiEosSlack Γ d uStar i := by
      intro i
      have hC := hCone i
      rw [congrFun hTrans i] at hC
      simp only [Pi.neg_apply] at hC
      linarith
    have hScale : ∀ t : ℝ, 0 ≤ t → (∀ i : Fin k, (Γ.transpose *ᵥ (t • vStar)) i ≤ 0) := by
      intro t ht i
      rw [Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ht (hCone i)
    have hDotLe : eucDot (d - vStar) vStar ≤ 0 := by
      by_contra hGt
      have hPos : 0 < eucDot (d - vStar) vStar := lt_of_not_ge hGt
      have hDenPos : 0 < eucDot vStar vStar + 1 :=
        add_pos_of_nonneg_of_pos (eucSqNormNonneg vStar) one_pos
      let s : ℝ := eucDot (d - vStar) vStar / (eucDot vStar vStar + 1)
      have hsPos : 0 < s := div_pos hPos hDenPos
      have h2 := hMin ((1 + s) • vStar) (hScale (1 + s) (by linarith))
      have hEq : d - (1 + s) • vStar = (d - vStar) - s • vStar := by ext j; simp; ring
      change eucSqNorm (d - vStar) ≤ eucSqNorm (d - (1 + s) • vStar) at h2
      have hSub2 : eucSqNorm ((d - vStar) - s • vStar) =
          eucSqNorm (d - vStar) - 2 * eucDot (d - vStar) (s • vStar) + eucSqNorm (s • vStar) :=
        eucSqNormSub (d - vStar) (s • vStar)
      rw [hEq, hSub2, eucDotSmulRight] at h2
      have hSm : eucSqNorm (s • vStar) = s ^ 2 * eucDot vStar vStar := by
        unfold eucSqNorm; rw [eucDotSmulLeft, eucDotSmulRight]; ring
      rw [hSm] at h2
      have hsMul : s * eucDot vStar vStar < eucDot (d - vStar) vStar := by
        have hEqS : s * (eucDot vStar vStar + 1) = eucDot (d - vStar) vStar := by
          dsimp only [s]; field_simp [hDenPos.ne']
        linarith
      have hNegQ : s * (s * eucDot vStar vStar - 2 * eucDot (d - vStar) vStar) < 0 :=
        mul_neg_of_pos_of_neg hsPos (by linarith)
      linarith
    have hDotGe : 0 ≤ eucDot (d - vStar) vStar := by
      by_cases hv0 : eucDot vStar vStar = 0
      · have hvZero : vStar = 0 := (eucSqNormEqZeroIff vStar).mp hv0
        rw [hvZero, eucDotZeroRight]
      · by_contra hLt
        have hNeg : eucDot (d - vStar) vStar < 0 := lt_of_not_ge hLt
        have hVsPos : 0 < eucDot vStar vStar :=
          lt_of_le_of_ne (eucSqNormNonneg vStar) (Ne.symm hv0)
        let s : ℝ := min (1 / 2 : ℝ) (-eucDot (d - vStar) vStar / eucDot vStar vStar)
        have hsPos : 0 < s := lt_min (by norm_num) (div_pos (neg_pos.mpr hNeg) hVsPos)
        have hsLeRat : s ≤ -eucDot (d - vStar) vStar / eucDot vStar vStar := min_le_right _ _
        have hMinS := hMin ((1 - s) • vStar) (hScale (1 - s) (by linarith [min_le_left (1 / 2 : ℝ) (-eucDot (d - vStar) vStar / eucDot vStar vStar)]))
        have hEq2 : d - (1 - s) • vStar = (d - vStar) + s • vStar := by ext j; simp; ring
        change eucSqNorm (d - vStar) ≤ eucSqNorm (d - (1 - s) • vStar) at hMinS
        rw [hEq2, eucSqNormAdd, eucDotSmulRight] at hMinS
        have hSm : eucSqNorm (s • vStar) = s ^ 2 * eucDot vStar vStar := by
          unfold eucSqNorm; rw [eucDotSmulLeft, eucDotSmulRight]; ring
        rw [hSm] at hMinS
        have hsMul : s * eucDot vStar vStar ≤ -eucDot (d - vStar) vStar := by
          have := mul_le_mul_of_nonneg_right hsLeRat hVsPos.le
          rwa [div_mul_cancel₀ _ hVsPos.ne'] at this
        have hQuadNeg : s * (2 * eucDot (d - vStar) vStar + s * eucDot vStar vStar) < 0 :=
          mul_neg_of_pos_of_neg hsPos (by linarith)
        linarith
    have hOrtho : eucDot (d - vStar) vStar = 0 := le_antisymm hDotLe hDotGe
    have hDv : d - vStar = (1 / 2 : ℝ) • (Γ *ᵥ uStar) := by
      ext j; simp [vStar, multiEosCfDrift]
    rw [hDv, eucDotSmulLeft, eucDotComm, multiEosEucDotMulVecAdj, hTrans, eucDotNegLeft,
      eucDotComm] at hOrtho
    have hSumZero : ∑ i : Fin k, uStar i * multiEosSlack Γ d uStar i = 0 := by
      have hEq : (1 / 2 : ℝ) * -eucDot uStar (multiEosSlack Γ d uStar) = 0 := hOrtho
      unfold eucDot at hEq
      linarith
    have hComp : ∀ i : Fin k, uStar i * multiEosSlack Γ d uStar i = 0 := by
      have hAll := Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin k)))
        (f := fun i => uStar i * multiEosSlack Γ d uStar i)
        (fun i _ => mul_nonneg (hNonneg i) (hSlack i))
      exact fun i => hAll.mp hSumZero i (Finset.mem_univ i)
    exact ⟨hNonneg, hSlack, hComp⟩

/-- **Pillar 1c (`multiEosLcpExistsUniqueOfSpd`):**
Whenever `G = Γᵀ Γ` is coercive (`λ_min * ‖v‖² ≤ ‖Γ v‖²`, `λ_min > 0`), a unique global NNLS / LCP
solution `u* ≥ 0` exists (via finite-dimensional compactness on `[0, R]^k`) and yields the unique
cone-projected Central-Flow drift `v_CF = d - (1/2) Γ u*`. -/
@[pillar P2 construction]
theorem multiEosLcpExistsUniqueOfSpd {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) {lamMin : ℝ} (hLam : 0 < lamMin)
    (hSpd : ∀ v : Fin k → ℝ, lamMin * eucSqNorm v ≤ eucSqNorm (Γ *ᵥ v)) :
    ∃! uStar : Fin k → ℝ, MultiEosIsLCP Γ d uStar := by
  let a : Fin k → ℝ := Γ.transpose *ᵥ d
  let R : ℝ := (4 * eucNorm a + 4) / lamMin
  have hRPos : 0 < R := div_pos (by linarith [eucNormNonneg a]) hLam
  let K : Set (Fin k → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 R
  have hKCompact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKNe : K.Nonempty := ⟨0, fun _ _ => ⟨le_rfl, hRPos.le⟩⟩
  have hCont : Continuous (multiEosNnlObj Γ d) := by
    have hLin : Continuous fun u : Fin k → ℝ => Γ *ᵥ u :=
      continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul (continuous_apply j)
    have hSq : Continuous fun y : Fin m → ℝ => eucSqNorm y :=
      continuous_finsetSum Finset.univ fun i _ =>
        (continuous_apply i).mul (continuous_apply i)
    have hDot : Continuous fun y : Fin m → ℝ => eucDot d y :=
      continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul (continuous_apply i)
    exact (continuous_const.mul (hSq.comp hLin)).sub (hDot.comp hLin)
  obtain ⟨uStar, huMem, huMin⟩ := hKCompact.exists_isMinOn hKNe hCont.continuousOn
  have huNonneg : ∀ i : Fin k, 0 ≤ uStar i := fun i => (huMem i (Set.mem_univ i)).1
  have hZeroMem : (0 : Fin k → ℝ) ∈ K := fun _ _ => ⟨le_rfl, hRPos.le⟩
  have huLeZero : multiEosNnlObj Γ d uStar ≤ 0 := by
    have h0 : multiEosNnlObj Γ d uStar ≤ multiEosNnlObj Γ d 0 := huMin hZeroMem
    have hObj0 : multiEosNnlObj Γ d 0 = 0 := by simp [multiEosNnlObj, eucSqNorm, eucDot]
    linarith
  have hGlobalMin : ∀ v : Fin k → ℝ, (∀ i : Fin k, 0 ≤ v i) →
      multiEosNnlObj Γ d uStar ≤ multiEosNnlObj Γ d v := by
    intro v hvNonneg
    by_cases hvInK : v ∈ K
    · exact huMin hvInK
    · have hNotAllLe : ∃ j : Fin k, R < v j := by
        by_contra hAll
        push Not at hAll
        exact hvInK fun i _ => ⟨hvNonneg i, hAll i⟩
      obtain ⟨j, hj⟩ := hNotAllLe
      have hjSq : R ^ 2 < eucSqNorm v := by
        have hSingle : (v j) ^ 2 ≤ eucSqNorm v := by
          unfold eucSqNorm eucDot
          have hSub := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)))
            (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ j)
          linarith [show v j * v j = (v j) ^ 2 by ring]
        have hR2 : R ^ 2 < (v j) ^ 2 := by nlinarith
        linarith
      have hvNormGt : R < eucNorm v := Real.lt_sqrt_of_sq_lt hjSq
      have hDotBound : |eucDot d (Γ *ᵥ v)| ≤ eucNorm a * eucNorm v := by
        rw [multiEosEucDotMulVecAdj]
        exact absEucDotLeMulEucNorm a v
      have hLower : (lamMin / 4) * eucNorm v ^ 2 - eucNorm a * eucNorm v ≤
          multiEosNnlObj Γ d v := by
        unfold multiEosNnlObj
        have h1 := hSpd v
        have hEqSq : eucNorm v ^ 2 = eucSqNorm v := eucNormSq v
        have hAbs := (abs_le.mp hDotBound).2
        rw [← hEqSq] at h1
        linarith
      have hPosQuad : 0 < (lamMin / 4) * eucNorm v ^ 2 - eucNorm a * eucNorm v := by
        have h1 : 4 * eucNorm a < lamMin * R := by
          have hEq : lamMin * R = 4 * eucNorm a + 4 := by
            simp only [R]; field_simp [hLam.ne']
          linarith
        have h2 : 4 * eucNorm a < lamMin * eucNorm v := by nlinarith
        have hvPos : 0 < eucNorm v := lt_trans hRPos hvNormGt
        nlinarith
      linarith
  have hLcpStar : MultiEosIsLCP Γ d uStar :=
    (multiEosLcpIffNnlMinimizer Γ d uStar huNonneg).mp hGlobalMin
  refine ⟨uStar, hLcpStar, fun u₂ hu₂ => ?_⟩
  obtain ⟨h2Nonneg, h2Slack, h2Comp⟩ := hu₂
  obtain ⟨_, h1Slack, h1Comp⟩ := hLcpStar
  have hCross1 : 0 ≤ eucDot (u₂ - uStar) (multiEosSlack Γ d uStar) := by
    rw [eucDotSubLeft]
    have hA : 0 ≤ eucDot u₂ (multiEosSlack Γ d uStar) := by
      unfold eucDot; exact Finset.sum_nonneg fun i _ => mul_nonneg (h2Nonneg i) (h1Slack i)
    have hB : eucDot uStar (multiEosSlack Γ d uStar) = 0 := by
      unfold eucDot; exact Finset.sum_eq_zero fun i _ => h1Comp i
    linarith
  have hCross2 : 0 ≤ eucDot (uStar - u₂) (multiEosSlack Γ d u₂) := by
    rw [eucDotSubLeft]
    have hA : 0 ≤ eucDot uStar (multiEosSlack Γ d u₂) := by
      unfold eucDot; exact Finset.sum_nonneg fun i _ => mul_nonneg (huNonneg i) (h2Slack i)
    have hB : eucDot u₂ (multiEosSlack Γ d u₂) = 0 := by
      unfold eucDot; exact Finset.sum_eq_zero fun i _ => h2Comp i
    linarith
  have hDiffSlack : multiEosSlack Γ d uStar - multiEosSlack Γ d u₂ =
      (1 / 2 : ℝ) • ((Γ.transpose * Γ) *ᵥ (uStar - u₂)) := by
    ext i; simp [multiEosSlack, Matrix.mulVec_sub]; ring
  have hGramNonpos : eucSqNorm (Γ *ᵥ (uStar - u₂)) ≤ 0 := by
    have hSum : 0 ≤ eucDot (u₂ - uStar) (multiEosSlack Γ d uStar - multiEosSlack Γ d u₂) := by
      rw [eucDotSubRight, eucDotSubLeft, eucDotSubLeft]
      rw [eucDotSubLeft] at hCross1
      have hNeg : eucDot (uStar - u₂) (multiEosSlack Γ d u₂) =
          eucDot uStar (multiEosSlack Γ d u₂) - eucDot u₂ (multiEosSlack Γ d u₂) :=
        eucDotSubLeft _ _ _
      linarith
    rw [hDiffSlack, eucDotSmulRight] at hSum
    have hSign : eucDot (u₂ - uStar) ((Γ.transpose * Γ) *ᵥ (uStar - u₂)) =
        -eucSqNorm (Γ *ᵥ (uStar - u₂)) := by
      have hU : u₂ - uStar = -(uStar - u₂) := by ext i; simp
      rw [hU, eucDotNegLeft, ← multiEosEucSqNormMulVecEqGram]
    rw [hSign] at hSum
    linarith
  have hSqZero : eucSqNorm (uStar - u₂) = 0 := by
    have h1 := hSpd (uStar - u₂)
    have h2 : 0 ≤ eucSqNorm (uStar - u₂) := eucSqNormNonneg _
    nlinarith
  have hZero : uStar - u₂ = 0 := (eucSqNormEqZeroIff (uStar - u₂)).mp hSqZero
  exact (sub_eq_zero.mp hZero).symm

/-- **Pillar 1d (`multiEosSuppressedModeExtinction`):**
For any mode `j` strictly suppressed at the LCP (`(Γᵀ v_CF)_j ≤ -Δ_j < 0`), along any state
whose `G`-coupling deviation stays within `Δ_j`, the sharpness `(Γᵀ z)_j` drops by at least
`η * Δ_j / 2` in one step, and whenever `δ̃_{t,j} ∈ [-(2/η - rMin), -rMin]`, the one-step
multiplier satisfies `(1 + η * δval)^2 * uval ≤ (1 - η * rMin)^2 * uval` with `0 ≤ 1 - η rMin < 1`. -/
@[pillar P2 construction]
theorem multiEosSuppressedModeExtinction {m k : ℕ} (sys : MultiEosSystem m k)
    (hη : 0 < sys.η) (uStar : Fin k → ℝ) (j : Fin k) {Δj : ℝ}
    (hSupp : Δj ≤ multiEosSlack sys.Γ sys.d uStar j) :
    (∀ z : Fin m → ℝ, ∀ u : Fin k → ℝ,
      |(sys.Γ.transpose *ᵥ (sys.Γ *ᵥ (u - uStar))) j| ≤ Δj →
      let z' := (multiEosStep sys (z, u)).1
      (sys.Γ.transpose *ᵥ z') j - (sys.Γ.transpose *ᵥ z) j ≤ -(sys.η * Δj / 2)) ∧
    (∀ uval δval rMin : ℝ, 0 ≤ uval → 0 < rMin →
      -2 / sys.η + rMin ≤ δval → δval ≤ -rMin →
      sys.η * rMin ≤ 1 →
      (1 + sys.η * δval) ^ 2 * uval ≤ (1 - sys.η * rMin) ^ 2 * uval ∧
      0 ≤ 1 - sys.η * rMin ∧ 1 - sys.η * rMin < 1) := by
  constructor
  · intro z u hCouple z'
    have hStep : z' - z = sys.η • (multiEosCfDrift sys.Γ sys.d uStar -
        (1 / 2 : ℝ) • (sys.Γ *ᵥ (u - uStar))) := by
      ext i
      simp [z', multiEosStep, multiEosCfDrift, Matrix.mulVec_sub]
      ring
    have hTrans : (sys.Γ.transpose *ᵥ z') j - (sys.Γ.transpose *ᵥ z) j =
        (sys.Γ.transpose *ᵥ (z' - z)) j := by
      rw [Matrix.mulVec_sub]; rfl
    rw [hTrans, hStep, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [congrFun (multiEosTransposeCfDriftEqNegSlack sys.Γ sys.d uStar) j]
    simp only [Pi.neg_apply]
    have hAbs := (abs_le.mp hCouple).1
    nlinarith
  · intro uval δval rMin hu hRMin hLo hHi _
    have hUpper : 1 + sys.η * δval ≤ 1 - sys.η * rMin := by nlinarith
    have hLower : -(1 - sys.η * rMin) ≤ 1 + sys.η * δval := by
      have hMul : -2 + sys.η * rMin ≤ sys.η * δval := by
        have h1 : sys.η * (-2 / sys.η + rMin) ≤ sys.η * δval :=
          mul_le_mul_of_nonneg_left hLo hη.le
        have hEq : sys.η * (-2 / sys.η + rMin) = -2 + sys.η * rMin := by
          field_simp [hη.ne']
        linarith
      linarith
    have hAbsLe : |1 + sys.η * δval| ≤ 1 - sys.η * rMin := abs_le.mpr ⟨hLower, hUpper⟩
    have hSqLe : (1 + sys.η * δval) ^ 2 ≤ (1 - sys.η * rMin) ^ 2 := by
      rw [← sq_abs (1 + sys.η * δval)]
      exact sq_le_sq' (by linarith [abs_nonneg (1 + sys.η * δval)]) hAbsLe
    have hProd : 0 < sys.η * rMin := mul_pos hη hRMin
    refine ⟨mul_le_mul_of_nonneg_right hSqLe hu, by linarith [hProd], ?_⟩
    linarith

end Dao.Learning.Neural.EoSConeProjection
