import Dao.Core.Meta
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.StorageEscape
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Analysis.Operational
import Dao.Analysis.Dynamics
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Multi-Eigenvalue Edge-of-Stability Cone Projection, Hypocoercive Stability Tube & Cross-Mode Instability (`Dao.Learning.MultiEigenvalueEoS`)

Rank-2 Mathlib domain module (`0 sorryAx`, standard axioms `[propext, Classical.choice, Quot.sound]`,
building natively on `Dao.Core.{Unfolding, Observation, Persistence, Boundaries}` and
`Dao.Analysis.{Operational, Dynamics}`):

Attacks the discrete-time local stability problem for a **surrogate fixed-point map**
(`multiEosStep`) modeling `k ≥ 1` Edge-of-Stability (EoS) coordinates and `m ≥ 1` slow coordinates
(not full-network gradient descent; connection to network GD rests on the ISS remainder bound):

1. **Pillar 1 — Multi-Mode Central-Flow Cone Projection & Mode-Selection LCP (Arbitrary `k, m`):**
   - `multiEosLcpIffNnlMinimizer`: `u* ≥ 0` minimizes `Φ(u) = (1/4) ‖Γ u‖² - ⟨d, Γ u⟩`
     over `{u ≥ 0}` iff it solves the linear complementarity problem (LCP).
   - `multiEosLcpIffConeProjection`: `u* ≥ 0` solves the LCP iff the Central-Flow drift
     `v_CF = d - (1/2) Γ u*` is the exact Euclidean projection of `d` onto the
     sharpness-non-increasing cone `C_Γ = {v | ∀ i, (Γᵀ v)_i ≤ 0}` (valid for ANY rank of `Γ`).
   - `multiEosLcpExistsUniqueOfSpd`: Whenever `G = Γᵀ Γ` is coercive, a unique LCP / NNLS
     minimizer `u* ≥ 0` exists via finite-dimensional compactness (`IsCompact.exists_isMinOn`).
   - `multiEosSuppressedModeExtinction`: Strictly suppressed modes (`slack_j ≥ Δ_j > 0`) suffer
     linear sharpness drop `-η Δ_j / 2` per step, with a 1-step contraction factor
     `(1 - η rMin)^2 < 1` once `δ̃_{t,j} ∈ [-(2/η - rMin), -rMin]`.

2. **Pillar 2 — Exact Discrete Anti-Symplectic Energy Growth When `Q = 0` (Arbitrary `k, m`):**
   - `multiEosPureCubicEnergyIdentity`: When quartic softening `Q = 0`, the cross terms
     `∓(η/2) ⟨Δδ, Δu⟩` cancel identically, yielding `V(z_{t+1}, u_{t+1}) - V(z_t, u_t) ≥ 0`
     (strictly `> 0` off equilibrium for EVERY `η > 0`).

3. **Pillar 3 — Analytic Bregman Bounds, Local Fixed-Point Hypocoercivity & ISS `ViabilityKernel`:**
   - `multiEosLogOneAddGeQuad` and `multiEosBregmanTwoSidedQuad`: Exact non-asymptotic quadratic
     bounds for `log(1 + s)` on `[-ρ, ρ]` and `u - u* - u* log(u / u*)` on `[uMin, uMax]`.
   - `multiEosHypocoerciveEquiv`, `multiEosDiscreteHypocoerciveContraction`, and
     `multiEosIssStabilityTubeViability`: Local exponential stability and ISS of the fixed point
     `(zStar, uStar)` (`d = (1/2) Γ u*`, `Γᵀ z* = Q u*`) in the local tube `MultiEosInTube`
     (`R ≤ RMax`). Under quartic coercivity `hSoftening : μ_Q ‖v‖² ≤ ⟨v, Q v⟩` (`μ_Q > 0`),
     operator bound `hOpQ`, and Gram coercivity on `range(Γ)`, `W_γ = V - γ ⟨Γᵀ Δz, Δu⟩`
     contracts geometrically `W_γ(z', u') ≤ (1 - η c_diss) W_γ(z, u)` for explicit `γ, η*, R`
     (`hQSymm : Qᵀ = Q` is retained as a compatibility hypothesis and is unused in the proof).

4. **Pillar 4 — Multi-Mode Cross-Coupling Hardening Escape Wall (`k = 2, m = 2`):**
   - `multiEosCrossModeHardeningEscapeWall`: Exhibits `Q = !![q, -c; -c, q]` (`0 < q < c`)
     where every 1D slice has positive softening `q > 0`, yet the invariant diagonal manifold
     `z₀ = z₁, u₀ = u₁` strictly grows `V` on every off-equilibrium step and escapes every bounded
     tube `V ≤ R` in finite time, refuting `Dao.Core.Kernel.Fixpoint.ViabilityKernel`.

5. **Pillar 5 — Permanent Firewalls (`验 ⊭` and `独 ⊭`):**
   - `multiEosFinitePrefixNeverCertifies` (via `Dao.Core.Kernel.FiniteLog` / `Boundaries`)
   - `multiEosDynamicsNotEntailsNormative` (via `Dao.Core.Kernel.Boundaries.ParamIndep`)
-/

namespace Dao.Learning.MultiEigenvalueEoS

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Operational
open Dao.Analysis.Dynamics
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

/-! ## Section 3 (Pillar 2): Exact Discrete Anti-Symplectic Energy Growth (`Q = 0`) -/

/-- Exact change in slow quadratic energy `(1/2) ‖z - z*‖²` along `multiEosStep`. -/
theorem multiEosSlowEnergyDiff {m k : ℕ} (sys : MultiEosSystem m k)
    (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    (hDriftEq : sys.d = (1 / 2 : ℝ) • (sys.Γ *ᵥ uStar))
    (z : Fin m → ℝ) (u : Fin k → ℝ) :
    let z' := (multiEosStep sys (z, u)).1
    (1 / 2 : ℝ) * eucSqNorm (z' - zStar) - (1 / 2 : ℝ) * eucSqNorm (z - zStar) =
      -(sys.η / 2) * eucDot (sys.Γ.transpose *ᵥ (z - zStar)) (u - uStar) +
        (sys.η ^ 2 / 8) * eucSqNorm (sys.Γ *ᵥ (u - uStar)) := by
  intro z'
  have hStep : z' - zStar = (z - zStar) - (sys.η / 2) • (sys.Γ *ᵥ (u - uStar)) := by
    ext i
    simp [z', multiEosStep, hDriftEq, Matrix.mulVec_sub]
    ring
  rw [hStep, eucSqNormSub, eucDotSmulRight, multiEosEucDotMulVecAdj]
  unfold eucSqNorm
  rw [eucDotSmulLeft, eucDotSmulRight]
  ring

/-- Exact change in scalar Bregman term `u - u* - u* log(u / u*)` under `u' = (1 + s)^2 u`. -/
theorem multiEosBregmanStepDiff {uStar u s : ℝ}
    (huStar : 0 < uStar) (hu : 0 < u) (hs : 0 < 1 + s) :
    multiEosBregman uStar ((1 + s) ^ 2 * u) - multiEosBregman uStar u =
      2 * s * (u - uStar) + u * s ^ 2 + 2 * uStar * (s - Real.log (1 + s)) := by
  unfold multiEosBregman
  have hRatioPos : 0 < u / uStar := div_pos hu huStar
  have hSqPos : 0 < (1 + s) ^ 2 := sq_pos_of_pos hs
  have hLogMul : Real.log (((1 + s) ^ 2 * u) / uStar) =
      Real.log ((1 + s) ^ 2) + Real.log (u / uStar) := by
    rw [show ((1 + s) ^ 2 * u) / uStar = (1 + s) ^ 2 * (u / uStar) by ring]
    exact Real.log_mul hSqPos.ne' hRatioPos.ne'
  have hLogPow : Real.log ((1 + s) ^ 2) = 2 * Real.log (1 + s) := by
    rw [Real.log_pow]; ring
  rw [hLogMul, hLogPow]
  ring

/-- **Pillar 2 (`multiEosPureCubicEnergyIdentity`):**
For ANY `(k, m)` and ANY `η > 0`, when quartic softening `Q = 0` (`u*_i, u_i > 0`, `1 + η δ_i > 0`,
and equilibrium `d = (1/2) Γ u*`, `Γᵀ z* = 0`), the Hamiltonian `V(z, u)` satisfies the exact
identity:
`V(z', u') - V(z, u) = (η²/8) ‖Γ(u - u*)‖² + (1/4) ∑_i (u_i (η δ_i)² + 2 u*_i (η δ_i - log(1 + η δ_i))) ≥ 0`,
and is **strictly positive** whenever `Γ(u - u*) ≠ 0` or `δ ≠ 0`. Pure cubic valleys cannot
stabilize discrete GD for ANY positive step size `η > 0`. -/
@[pillar P2 obstruction]
theorem multiEosPureCubicEnergyIdentity {m k : ℕ} (sys : MultiEosSystem m k)
    (hQ : sys.Q = 0) (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    (hDriftEq : sys.d = (1 / 2 : ℝ) • (sys.Γ *ᵥ uStar))
    (hZStar : sys.Γ.transpose *ᵥ zStar = 0)
    (huStarPos : ∀ i : Fin k, 0 < uStar i)
    (z : Fin m → ℝ) (u : Fin k → ℝ)
    (huPos : ∀ i : Fin k, 0 < u i)
    (hStepPos : ∀ i : Fin k, 0 < 1 + sys.η * (sys.Γ.transpose *ᵥ (z - zStar)) i) :
    let next := multiEosStep sys (z, u)
    let Δδ := sys.Γ.transpose *ᵥ (z - zStar)
    multiEosHamiltonian zStar uStar next.1 next.2 -
        multiEosHamiltonian zStar uStar z u =
      (sys.η ^ 2 / 8) * eucSqNorm (sys.Γ *ᵥ (u - uStar)) +
        (1 / 4 : ℝ) * ∑ i : Fin k,
          (u i * (sys.η * Δδ i) ^ 2 +
            2 * uStar i * (sys.η * Δδ i - Real.log (1 + sys.η * Δδ i))) ∧
    0 ≤ multiEosHamiltonian zStar uStar next.1 next.2 -
        multiEosHamiltonian zStar uStar z u ∧
    ((sys.Γ *ᵥ (u - uStar) ≠ 0 ∧ sys.η ≠ 0) ∨ (sys.η ≠ 0 ∧ Δδ ≠ 0) →
      0 < multiEosHamiltonian zStar uStar next.1 next.2 -
        multiEosHamiltonian zStar uStar z u) := by
  intro next Δδ
  have hDeltaEq : multiEosDelta sys z u = Δδ := by
    ext i
    simp [multiEosDelta, Δδ, hQ, Matrix.mulVec_sub, hZStar]
  have hSlow := multiEosSlowEnergyDiff sys zStar uStar hDriftEq z u
  have hFast :
      (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (next.2 i) -
          (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (u i) =
        (sys.η / 2) * eucDot Δδ (u - uStar) +
          (1 / 4 : ℝ) * ∑ i : Fin k,
            (u i * (sys.η * Δδ i) ^ 2 +
              2 * uStar i * (sys.η * Δδ i - Real.log (1 + sys.η * Δδ i))) := by
    have hSub : ∑ i : Fin k, multiEosBregman (uStar i) (next.2 i) -
        ∑ i : Fin k, multiEosBregman (uStar i) (u i) =
        ∑ i : Fin k, (multiEosBregman (uStar i) (next.2 i) - multiEosBregman (uStar i) (u i)) :=
      (Finset.sum_sub_distrib _ _).symm
    have hSumEq : ∑ i : Fin k,
        (multiEosBregman (uStar i) (next.2 i) - multiEosBregman (uStar i) (u i)) =
        ∑ i : Fin k, (2 * (sys.η * Δδ i) * (u i - uStar i) +
          (u i * (sys.η * Δδ i) ^ 2 +
            2 * uStar i * (sys.η * Δδ i - Real.log (1 + sys.η * Δδ i)))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hNextI : next.2 i = (1 + sys.η * Δδ i) ^ 2 * u i := by
        simp [next, multiEosStep, hDeltaEq]
      rw [hNextI]
      have hB := multiEosBregmanStepDiff (huStarPos i) (huPos i) (hStepPos i)
      linarith
    have hDotEq : (1 / 4 : ℝ) * ∑ i : Fin k, 2 * (sys.η * Δδ i) * (u i - uStar i) =
        (sys.η / 2) * eucDot Δδ (u - uStar) := by
      unfold eucDot
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    calc (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (next.2 i) -
          (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (u i)
        = (1 / 4 : ℝ) * (∑ i : Fin k, multiEosBregman (uStar i) (next.2 i) -
            ∑ i : Fin k, multiEosBregman (uStar i) (u i)) := by ring
      _ = (1 / 4 : ℝ) * ∑ i : Fin k, (2 * (sys.η * Δδ i) * (u i - uStar i) +
            (u i * (sys.η * Δδ i) ^ 2 +
              2 * uStar i * (sys.η * Δδ i - Real.log (1 + sys.η * Δδ i)))) := by
            rw [hSub, hSumEq]
      _ = (1 / 4 : ℝ) * ∑ i : Fin k, 2 * (sys.η * Δδ i) * (u i - uStar i) +
            (1 / 4 : ℝ) * ∑ i : Fin k, (u i * (sys.η * Δδ i) ^ 2 +
              2 * uStar i * (sys.η * Δδ i - Real.log (1 + sys.η * Δδ i))) := by
            rw [Finset.sum_add_distrib, mul_add]
      _ = (sys.η / 2) * eucDot Δδ (u - uStar) +
            (1 / 4 : ℝ) * ∑ i : Fin k, (u i * (sys.η * Δδ i) ^ 2 +
              2 * uStar i * (sys.η * Δδ i - Real.log (1 + sys.η * Δδ i))) := by
            rw [hDotEq]
  have hId : multiEosHamiltonian zStar uStar next.1 next.2 -
      multiEosHamiltonian zStar uStar z u =
      (sys.η ^ 2 / 8) * eucSqNorm (sys.Γ *ᵥ (u - uStar)) +
        (1 / 4 : ℝ) * ∑ i : Fin k,
          (u i * (sys.η * Δδ i) ^ 2 +
            2 * uStar i * (sys.η * Δδ i - Real.log (1 + sys.η * Δδ i))) := by
    unfold multiEosHamiltonian
    have hS : (1 / 2 : ℝ) * eucSqNorm (next.1 - zStar) - (1 / 2 : ℝ) * eucSqNorm (z - zStar) =
        -(sys.η / 2) * eucDot Δδ (u - uStar) + (sys.η ^ 2 / 8) * eucSqNorm (sys.Γ *ᵥ (u - uStar)) :=
      hSlow
    linarith
  have hLogNonneg : ∀ i : Fin k, 0 ≤ sys.η * Δδ i - Real.log (1 + sys.η * Δδ i) := fun i => by
    linarith [Real.log_le_sub_one_of_pos (hStepPos i)]
  have hTermNonneg : ∀ i : Fin k, 0 ≤ u i * (sys.η * Δδ i) ^ 2 +
      2 * uStar i * (sys.η * Δδ i - Real.log (1 + sys.η * Δδ i)) := fun i =>
    add_nonneg (mul_nonneg (huPos i).le (sq_nonneg _))
      (mul_nonneg (by linarith [huStarPos i]) (hLogNonneg i))
  have hSumNonneg : 0 ≤ (1 / 4 : ℝ) * ∑ i : Fin k,
      (u i * (sys.η * Δδ i) ^ 2 +
        2 * uStar i * (sys.η * Δδ i - Real.log (1 + sys.η * Δδ i))) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hTermNonneg i)
  have hNonneg : 0 ≤ multiEosHamiltonian zStar uStar next.1 next.2 -
      multiEosHamiltonian zStar uStar z u := by
    rw [hId]
    exact add_nonneg (mul_nonneg (by positivity) (eucSqNormNonneg _)) hSumNonneg
  refine ⟨hId, hNonneg, fun hCond => ?_⟩
  rw [hId]
  rcases hCond with ⟨hGu, hEta⟩ | ⟨hEta, hDelta⟩
  · have hSqPos : 0 < eucSqNorm (sys.Γ *ᵥ (u - uStar)) :=
      lt_of_le_of_ne (eucSqNormNonneg _)
        (fun h0 => hGu ((eucSqNormEqZeroIff _).mp h0.symm))
    have hEtaSq : 0 < sys.η ^ 2 / 8 := div_pos (sq_pos_of_ne_zero hEta) (by norm_num)
    linarith [mul_pos hEtaSq hSqPos, hSumNonneg]
  · have hEx : ∃ i : Fin k, Δδ i ≠ 0 := by
      by_contra hAll
      push Not at hAll
      exact hDelta (funext hAll)
    obtain ⟨j, hj⟩ := hEx
    have hTermPos : 0 < u j * (sys.η * Δδ j) ^ 2 +
        2 * uStar j * (sys.η * Δδ j - Real.log (1 + sys.η * Δδ j)) := by
      have hSq : 0 < u j * (sys.η * Δδ j) ^ 2 :=
        mul_pos (huPos j) (sq_pos_of_ne_zero (mul_ne_zero hEta hj))
      have h2 : 0 ≤ 2 * uStar j * (sys.η * Δδ j - Real.log (1 + sys.η * Δδ j)) :=
        mul_nonneg (by linarith [huStarPos j]) (hLogNonneg j)
      linarith
    have hSingle : u j * (sys.η * Δδ j) ^ 2 +
        2 * uStar j * (sys.η * Δδ j - Real.log (1 + sys.η * Δδ j)) ≤
        ∑ i : Fin k, (u i * (sys.η * Δδ i) ^ 2 +
          2 * uStar i * (sys.η * Δδ i - Real.log (1 + sys.η * Δδ i))) :=
      Finset.single_le_sum (fun i _ => hTermNonneg i) (Finset.mem_univ j)
    have hSlowNonneg : 0 ≤ (sys.η ^ 2 / 8) * eucSqNorm (sys.Γ *ᵥ (u - uStar)) :=
      mul_nonneg (by positivity) (eucSqNormNonneg _)
    linarith

/-! ## Section 4 (Pillar 3): Analytic Bregman Bounds, Hypocoercive Contraction & ISS `Viability.Kernel` -/

/-- Exact symmetric quadratic lower bound on `log(1 + s)` for `s ∈ [-ρ, ρ]` (`0 ≤ ρ < 1`):
`s - s² / (2 (1 - ρ)) ≤ log(1 + s)`. -/
theorem multiEosLogOneAddGeQuad {ρ s : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsLo : -ρ ≤ s) (hsHi : s ≤ ρ) :
    s - s ^ 2 / (2 * (1 - ρ)) ≤ Real.log (1 + s) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / (2 * (1 - ρ)))
  have hf0 : f 0 = 0 := by simp [f]
  have hfDeriv : ∀ x ∈ Set.Icc (-ρ) ρ,
      HasDerivAt f (x * (x + ρ) / ((1 + x) * (1 - ρ))) x := by
    intro x hx
    have hxPos : 0 < 1 + x := by linarith [hx.1]
    have hLog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have h2 := h1.log hxPos.ne'
      simpa [one_div] using h2
    have hPoly : HasDerivAt (fun t : ℝ => t - t ^ 2 / (2 * (1 - ρ)))
        (1 - x / (1 - ρ)) x := by
      have hSq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have hDiv : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 - ρ)))
          ((2 * x) / (2 * (1 - ρ))) x := hSq.div_const _
      have hSub := (hasDerivAt_id x).sub hDiv
      convert hSub using 1
      field_simp [show (1 - ρ) ≠ 0 by linarith]
    have hSub := hLog.sub hPoly
    convert hSub using 1
    field_simp [hxPos.ne', show (1 - ρ) ≠ 0 by linarith]; ring
  have hfCont : ContinuousOn f (Set.Icc (-ρ) ρ) := fun x hx =>
    (hfDeriv x hx).continuousAt.continuousWithinAt
  by_cases hsNonneg : 0 ≤ s
  · have hMono : MonotoneOn f (Set.Icc 0 ρ) := by
      have hNegρ : -ρ ≤ 0 := by linarith
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ)
        (hfCont.mono (Set.Icc_subset_Icc_left hNegρ)) ?_ ?_
      · intro x hx
        exact (hfDeriv x (Set.Icc_subset_Icc_left hNegρ
          (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxIcc := Set.Icc_subset_Icc_left hNegρ (interior_subset hx)
        rw [(hfDeriv x hxIcc).deriv]
        have hx0 : 0 ≤ x := (interior_subset hx).1
        have hDen : 0 < (1 + x) * (1 - ρ) := mul_pos (by linarith [hxIcc.1]) (by linarith)
        exact div_nonneg (mul_nonneg hx0 (by linarith)) hDen.le
    have hGe := hMono ⟨le_rfl, hρ0⟩ ⟨hsNonneg, hsHi⟩ hsNonneg
    rw [hf0] at hGe
    dsimp only [f] at hGe
    linarith
  · have hsLe : s ≤ 0 := le_of_not_ge hsNonneg
    have hAnti : AntitoneOn f (Set.Icc (-ρ) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-ρ) 0)
        (hfCont.mono (Set.Icc_subset_Icc_right hρ0)) ?_ ?_
      · intro x hx
        exact (hfDeriv x (Set.Icc_subset_Icc_right hρ0
          (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxIcc := Set.Icc_subset_Icc_right hρ0 (interior_subset hx)
        rw [(hfDeriv x hxIcc).deriv]
        have hx0 : x ≤ 0 := (interior_subset hx).2
        have hxSum : 0 ≤ x + ρ := by linarith [hxIcc.1]
        have hDen : 0 < (1 + x) * (1 - ρ) := mul_pos (by linarith [hxIcc.1]) (by linarith)
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx0 hxSum) hDen.le
    have hGe := hAnti ⟨hsLo, hsLe⟩ ⟨by linarith, le_rfl⟩ hsLe
    rw [hf0] at hGe
    dsimp only [f] at hGe
    linarith

/-- Exact two-sided quadratic equivalence for the Bregman energy `u - u* - u* log(u / u*)`
on any positive interval `[uMin, uMax]` containing `u*`:
`(u* / (2 uMax²)) (u - u*)² ≤ multiEosBregman u* u ≤ (u* / (2 uMin²)) (u - u*)²`. -/
theorem multiEosBregmanTwoSidedQuad {uMin uMax uStar u : ℝ}
    (huMinPos : 0 < uMin) (huStarLo : uMin ≤ uStar) (huStarHi : uStar ≤ uMax)
    (huLo : uMin ≤ u) (huHi : u ≤ uMax) :
    (uStar / (2 * uMax ^ 2)) * (u - uStar) ^ 2 ≤ multiEosBregman uStar u ∧
    multiEosBregman uStar u ≤ (uStar / (2 * uMin ^ 2)) * (u - uStar) ^ 2 := by
  have huStarPos : 0 < uStar := lt_of_lt_of_le huMinPos huStarLo
  have huMaxPos : 0 < uMax := lt_of_lt_of_le huStarPos huStarHi
  have hb0 : multiEosBregman uStar uStar = 0 := by
    simp [multiEosBregman, div_self huStarPos.ne']
  have hBregDeriv : ∀ x ∈ Set.Icc uMin uMax,
      HasDerivAt (multiEosBregman uStar) (1 - uStar / x) x := by
    intro x hx
    have hxPos : 0 < x := lt_of_lt_of_le huMinPos hx.1
    have hDiv : HasDerivAt (fun t : ℝ => t / uStar) (1 / uStar) x :=
      (hasDerivAt_id x).div_const uStar
    have hLog : HasDerivAt (fun t : ℝ => Real.log (t / uStar)) (1 / x) x := by
      have h := hDiv.log (div_pos hxPos huStarPos).ne'
      convert h using 1
      field_simp [hxPos.ne', huStarPos.ne']
    have hB := ((hasDerivAt_id x).sub_const uStar).sub (hLog.const_mul uStar)
    convert hB using 1
    field_simp [hxPos.ne']
  have hPolyDeriv : ∀ c x : ℝ,
      HasDerivAt (fun t : ℝ => c * (t - uStar) ^ 2) (2 * c * (x - uStar)) x := by
    intro c x
    have h := ((hasDerivAt_id x).sub_const uStar).pow 2
    convert h.const_mul c using 1
    dsimp only [id]; ring
  let gLo : ℝ → ℝ := fun x => multiEosBregman uStar x - (uStar / (2 * uMax ^ 2)) * (x - uStar) ^ 2
  have hgLo0 : gLo uStar = 0 := by simp [gLo, hb0]
  have hgLoDeriv : ∀ x ∈ Set.Icc uMin uMax,
      HasDerivAt gLo ((x - uStar) * (1 / x - uStar / uMax ^ 2)) x := by
    intro x hx
    have hxPos : 0 < x := lt_of_lt_of_le huMinPos hx.1
    have h := (hBregDeriv x hx).sub (hPolyDeriv (uStar / (2 * uMax ^ 2)) x)
    convert h using 1
    field_simp [hxPos.ne', huMaxPos.ne']
  have hLo : (uStar / (2 * uMax ^ 2)) * (u - uStar) ^ 2 ≤ multiEosBregman uStar u := by
    have hCont : ContinuousOn gLo (Set.Icc uMin uMax) := fun x hx =>
      (hgLoDeriv x hx).continuousAt.continuousWithinAt
    have hFac : ∀ x ∈ Set.Icc uMin uMax, 0 ≤ 1 / x - uStar / uMax ^ 2 := by
      intro x hx
      have hxPos : 0 < x := lt_of_lt_of_le huMinPos hx.1
      have h1 : x * uStar ≤ uMax ^ 2 := by nlinarith [hx.2, huStarHi]
      rw [sub_nonneg, div_le_div_iff₀ (pow_pos huMaxPos 2) hxPos]
      linarith
    by_cases huGe : uStar ≤ u
    · have hMono : MonotoneOn gLo (Set.Icc uStar uMax) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc uStar uMax)
          (hCont.mono (Set.Icc_subset_Icc_left huStarLo)) ?_ ?_
        · intro x hx
          exact (hgLoDeriv x (Set.Icc_subset_Icc_left huStarLo
            (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxIcc := Set.Icc_subset_Icc_left huStarLo (interior_subset hx)
          rw [(hgLoDeriv x hxIcc).deriv]
          exact mul_nonneg (sub_nonneg.mpr (interior_subset hx).1) (hFac x hxIcc)
      have hGe := hMono ⟨le_rfl, huStarHi⟩ ⟨huGe, huHi⟩ huGe
      rw [hgLo0] at hGe
      dsimp only [gLo] at hGe
      linarith
    · have huLe : u ≤ uStar := le_of_not_ge huGe
      have hAnti : AntitoneOn gLo (Set.Icc uMin uStar) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc uMin uStar)
          (hCont.mono (Set.Icc_subset_Icc_right huStarHi)) ?_ ?_
        · intro x hx
          exact (hgLoDeriv x (Set.Icc_subset_Icc_right huStarHi
            (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxIcc := Set.Icc_subset_Icc_right huStarHi (interior_subset hx)
          rw [(hgLoDeriv x hxIcc).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hx).2)
            (hFac x hxIcc)
      have hGe := hAnti ⟨huLo, huLe⟩ ⟨huStarLo, le_rfl⟩ huLe
      rw [hgLo0] at hGe
      dsimp only [gLo] at hGe
      linarith
  let gHi : ℝ → ℝ := fun x => (uStar / (2 * uMin ^ 2)) * (x - uStar) ^ 2 - multiEosBregman uStar x
  have hgHi0 : gHi uStar = 0 := by simp [gHi, hb0]
  have hgHiDeriv : ∀ x ∈ Set.Icc uMin uMax,
      HasDerivAt gHi ((x - uStar) * (uStar / uMin ^ 2 - 1 / x)) x := by
    intro x hx
    have hxPos : 0 < x := lt_of_lt_of_le huMinPos hx.1
    have h := (hPolyDeriv (uStar / (2 * uMin ^ 2)) x).sub (hBregDeriv x hx)
    convert h using 1
    field_simp [hxPos.ne', huMinPos.ne']
  have hHi : multiEosBregman uStar u ≤ (uStar / (2 * uMin ^ 2)) * (u - uStar) ^ 2 := by
    have hCont : ContinuousOn gHi (Set.Icc uMin uMax) := fun x hx =>
      (hgHiDeriv x hx).continuousAt.continuousWithinAt
    have hFac : ∀ x ∈ Set.Icc uMin uMax, 0 ≤ uStar / uMin ^ 2 - 1 / x := by
      intro x hx
      have hxPos : 0 < x := lt_of_lt_of_le huMinPos hx.1
      have h1 : uMin ^ 2 ≤ uStar * x := by nlinarith [hx.1, huStarLo]
      rw [sub_nonneg, div_le_div_iff₀ hxPos (sq_pos_of_pos huMinPos)]
      linarith
    by_cases huGe : uStar ≤ u
    · have hMono : MonotoneOn gHi (Set.Icc uStar uMax) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc uStar uMax)
          (hCont.mono (Set.Icc_subset_Icc_left huStarLo)) ?_ ?_
        · intro x hx
          exact (hgHiDeriv x (Set.Icc_subset_Icc_left huStarLo
            (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxIcc := Set.Icc_subset_Icc_left huStarLo (interior_subset hx)
          rw [(hgHiDeriv x hxIcc).deriv]
          exact mul_nonneg (sub_nonneg.mpr (interior_subset hx).1) (hFac x hxIcc)
      have hGe := hMono ⟨le_rfl, huStarHi⟩ ⟨huGe, huHi⟩ huGe
      rw [hgHi0] at hGe
      dsimp only [gHi] at hGe
      linarith
    · have huLe : u ≤ uStar := le_of_not_ge huGe
      have hAnti : AntitoneOn gHi (Set.Icc uMin uStar) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc uMin uStar)
          (hCont.mono (Set.Icc_subset_Icc_right huStarHi)) ?_ ?_
        · intro x hx
          exact (hgHiDeriv x (Set.Icc_subset_Icc_right huStarHi
            (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxIcc := Set.Icc_subset_Icc_right huStarHi (interior_subset hx)
          rw [(hgHiDeriv x hxIcc).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hx).2)
            (hFac x hxIcc)
      have hGe := hAnti ⟨huLo, huLe⟩ ⟨huStarLo, le_rfl⟩ huLe
      rw [hgHi0] at hGe
      dsimp only [gHi] at hGe
      linarith
  exact ⟨hLo, hHi⟩

/-- Lipschitz bound on `multiEosBregman u*` over `[uMin, uMax]`:
`|breg u* b - breg u* a| ≤ (uMax / uMin) * |b - a|`. -/
theorem multiEosBregmanLipschitz {uMin uMax uStar a b : ℝ}
    (huMinPos : 0 < uMin) (huStarLo : uMin ≤ uStar) (huStarHi : uStar ≤ uMax)
    (haLo : uMin ≤ a) (haHi : a ≤ uMax) (hbLo : uMin ≤ b) (hbHi : b ≤ uMax) :
    |multiEosBregman uStar b - multiEosBregman uStar a| ≤ (uMax / uMin) * |b - a| := by
  have huStarPos : 0 < uStar := lt_of_lt_of_le huMinPos huStarLo
  have huMaxPos : 0 < uMax := lt_of_lt_of_le huStarPos huStarHi
  have hDeriv : ∀ x ∈ Set.Icc uMin uMax,
      HasDerivAt (multiEosBregman uStar) (1 - uStar / x) x := by
    intro x hx
    have hxPos : 0 < x := lt_of_lt_of_le huMinPos hx.1
    have hDiv : HasDerivAt (fun t : ℝ => t / uStar) (1 / uStar) x :=
      (hasDerivAt_id x).div_const uStar
    have hLog : HasDerivAt (fun t : ℝ => Real.log (t / uStar)) (1 / x) x := by
      have h := hDiv.log (div_pos hxPos huStarPos).ne'
      convert h using 1
      field_simp [hxPos.ne', huStarPos.ne']
    have hB := ((hasDerivAt_id x).sub_const uStar).sub (hLog.const_mul uStar)
    convert hB using 1
    field_simp [hxPos.ne']
  have hSlope : ∀ x y : ℝ, uMin ≤ x → x < y → y ≤ uMax →
      |multiEosBregman uStar y - multiEosBregman uStar x| ≤ (uMax / uMin) * (y - x) := by
    intro x y hxLo hxy hyHi
    have hCont : ContinuousOn (multiEosBregman uStar) (Set.Icc x y) := fun t ht =>
      (hDeriv t ⟨hxLo.trans ht.1, ht.2.trans hyHi⟩).continuousAt.continuousWithinAt
    have hDer : ∀ t ∈ Set.Ioo x y,
        HasDerivAt (multiEosBregman uStar) (1 - uStar / t) t := fun t ht =>
      hDeriv t ⟨hxLo.trans ht.1.le, ht.2.le.trans hyHi⟩
    obtain ⟨c, hcMem, hcEq⟩ := exists_hasDerivAt_eq_slope (multiEosBregman uStar)
      (fun t => 1 - uStar / t) hxy hCont hDer
    have hcPos : 0 < c := lt_of_lt_of_le huMinPos (hxLo.trans hcMem.1.le)
    have hDivLe : uStar / c ≤ uMax / uMin := by
      rw [div_le_div_iff₀ hcPos huMinPos]
      have hcLo : uMin ≤ c := hxLo.trans hcMem.1.le
      nlinarith
    have hRatioGeOne : 1 ≤ uMax / uMin := (one_le_div huMinPos).mpr (huMinPos.le.trans
      (huStarLo.trans huStarHi) |> fun _ => huStarLo.trans huStarHi)
    have hAbsDeriv : |1 - uStar / c| ≤ uMax / uMin := by
      rw [abs_le]
      constructor
      · linarith
      · have : 0 < uStar / c := div_pos huStarPos hcPos
        linarith
    have hDiff : multiEosBregman uStar y - multiEosBregman uStar x = (1 - uStar / c) * (y - x) := by
      have hNe : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
      field_simp [hNe] at hcEq ⊢
      linarith
    rw [hDiff, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
    exact mul_le_mul_of_nonneg_right hAbsDeriv (sub_pos.mpr hxy).le
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_of_pos (sub_pos.mpr hab)]
    exact hSlope a b haLo hab hbHi
  · simp
  · rw [abs_sub_comm (multiEosBregman uStar b), abs_sub_comm b a, abs_of_pos (sub_pos.mpr hba)]
    exact hSlope b a hbLo hba haHi

/-- **Hypocoercive Lyapunov Two-Sided Quadratic Equivalence (`multiEosHypocoerciveEquiv`):**
On `[uMin, uMax]^k` with `‖Γ v‖² ≤ LG ‖v‖²` and small `γ > 0`:
1. `V(z, u)` satisfies two-sided quadratic bounds in `‖z - z*‖²` and `‖u - u*‖²`;
2. `(1/2) V(z, u) ≤ W_γ(z, u) ≤ (3/2) V(z, u)`. -/
theorem multiEosHypocoerciveEquiv {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    {uMin uMax uStarMin uStarMax LG γ : ℝ}
    (hkPos : 0 < k) (huMinPos : 0 < uMin) (hMinLe : uMin ≤ uStarMin) (hMaxGe : uStarMax ≤ uMax)
    (huStarBnd : ∀ i : Fin k, uStarMin ≤ uStar i ∧ uStar i ≤ uStarMax)
    (hOpG : ∀ v : Fin k → ℝ, eucSqNorm (Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (hγ0 : 0 ≤ γ) (hγBnd : γ ^ 2 * LG ≤ uStarMin / (16 * uMax ^ 2))
    (z : Fin m → ℝ) (u : Fin k → ℝ)
    (huBnd : ∀ i : Fin k, uMin ≤ u i ∧ u i ≤ uMax) :
    (1 / 2 : ℝ) * eucSqNorm (z - zStar) +
        (uStarMin / (8 * uMax ^ 2)) * eucSqNorm (u - uStar) ≤
      multiEosHamiltonian zStar uStar z u ∧
    multiEosHamiltonian zStar uStar z u ≤
      (1 / 2 : ℝ) * eucSqNorm (z - zStar) +
        (uStarMax / (8 * uMin ^ 2)) * eucSqNorm (u - uStar) ∧
    (1 / 2 : ℝ) * multiEosHamiltonian zStar uStar z u ≤
      multiEosHypoLyapunov Γ zStar uStar γ z u ∧
    multiEosHypoLyapunov Γ zStar uStar γ z u ≤
      (3 / 2 : ℝ) * multiEosHamiltonian zStar uStar z u := by
  have huStarMinPos : 0 < uStarMin := lt_of_lt_of_le huMinPos hMinLe
  have huMaxPos : 0 < uMax :=
    lt_of_lt_of_le huStarMinPos ((huStarBnd ⟨0, hkPos⟩).1.trans ((huStarBnd ⟨0, hkPos⟩).2.trans hMaxGe))
  have hBregLo : (uStarMin / (8 * uMax ^ 2)) * eucSqNorm (u - uStar) ≤
      (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (u i) := by
    have hTerm : ∀ i : Fin k,
        (uStarMin / (8 * uMax ^ 2)) * (u i - uStar i) ^ 2 ≤
          (1 / 4 : ℝ) * multiEosBregman (uStar i) (u i) := by
      intro i
      have hi := multiEosBregmanTwoSidedQuad huMinPos (hMinLe.trans (huStarBnd i).1)
        ((huStarBnd i).2.trans hMaxGe) (huBnd i).1 (huBnd i).2
      have hCoeff : uStarMin / (8 * uMax ^ 2) ≤ (1 / 4 : ℝ) * (uStar i / (2 * uMax ^ 2)) := by
        have hDen : 0 < 8 * uMax ^ 2 := by positivity
        linarith [div_le_div_of_nonneg_right (huStarBnd i).1 hDen.le,
          show (1 / 4 : ℝ) * (uStar i / (2 * uMax ^ 2)) = uStar i / (8 * uMax ^ 2) by ring]
      calc (uStarMin / (8 * uMax ^ 2)) * (u i - uStar i) ^ 2
          ≤ ((1 / 4 : ℝ) * (uStar i / (2 * uMax ^ 2))) * (u i - uStar i) ^ 2 :=
            mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)
        _ = (1 / 4 : ℝ) * ((uStar i / (2 * uMax ^ 2)) * (u i - uStar i) ^ 2) := by ring
        _ ≤ (1 / 4 : ℝ) * multiEosBregman (uStar i) (u i) :=
            mul_le_mul_of_nonneg_left hi.1 (by norm_num)
    have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hTerm i
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hSum
    simpa [eucSqNorm, eucDot, sq] using hSum
  have hBregHi : (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (u i) ≤
      (uStarMax / (8 * uMin ^ 2)) * eucSqNorm (u - uStar) := by
    have hTerm : ∀ i : Fin k,
        (1 / 4 : ℝ) * multiEosBregman (uStar i) (u i) ≤
          (uStarMax / (8 * uMin ^ 2)) * (u i - uStar i) ^ 2 := by
      intro i
      have hi := multiEosBregmanTwoSidedQuad huMinPos (hMinLe.trans (huStarBnd i).1)
        ((huStarBnd i).2.trans hMaxGe) (huBnd i).1 (huBnd i).2
      have hCoeff : (1 / 4 : ℝ) * (uStar i / (2 * uMin ^ 2)) ≤ uStarMax / (8 * uMin ^ 2) := by
        have hDen : 0 < 8 * uMin ^ 2 := by positivity
        linarith [div_le_div_of_nonneg_right (huStarBnd i).2 hDen.le,
          show (1 / 4 : ℝ) * (uStar i / (2 * uMin ^ 2)) = uStar i / (8 * uMin ^ 2) by ring]
      calc (1 / 4 : ℝ) * multiEosBregman (uStar i) (u i)
          ≤ (1 / 4 : ℝ) * ((uStar i / (2 * uMin ^ 2)) * (u i - uStar i) ^ 2) :=
            mul_le_mul_of_nonneg_left hi.2 (by norm_num)
        _ = ((1 / 4 : ℝ) * (uStar i / (2 * uMin ^ 2))) * (u i - uStar i) ^ 2 := by ring
        _ ≤ (uStarMax / (8 * uMin ^ 2)) * (u i - uStar i) ^ 2 :=
            mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)
    have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hTerm i
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hSum
    simpa [eucSqNorm, eucDot, sq] using hSum
  have hVLo : (1 / 2 : ℝ) * eucSqNorm (z - zStar) +
      (uStarMin / (8 * uMax ^ 2)) * eucSqNorm (u - uStar) ≤
      multiEosHamiltonian zStar uStar z u := by
    unfold multiEosHamiltonian; linarith
  have hVHi : multiEosHamiltonian zStar uStar z u ≤
      (1 / 2 : ℝ) * eucSqNorm (z - zStar) +
        (uStarMax / (8 * uMin ^ 2)) * eucSqNorm (u - uStar) := by
    unfold multiEosHamiltonian; linarith
  have hCrossAbs : |γ * eucDot (Γ.transpose *ᵥ (z - zStar)) (u - uStar)| ≤
      (1 / 2 : ℝ) * multiEosHamiltonian zStar uStar z u := by
    rw [abs_mul, abs_of_nonneg hγ0, ← multiEosEucDotMulVecAdj, eucDotComm]
    have hCS := absEucDotLeMulEucNorm (Γ *ᵥ (u - uStar)) (z - zStar)
    have hNormG : eucNorm (Γ *ᵥ (u - uStar)) ^ 2 ≤ LG * eucSqNorm (u - uStar) := by
      unfold eucNorm; rw [Real.sq_sqrt (eucSqNormNonneg _)]; exact hOpG (u - uStar)
    have hAMGM : 2 * (γ * (eucNorm (Γ *ᵥ (u - uStar)) * eucNorm (z - zStar))) ≤
        (1 / 2 : ℝ) * eucNorm (z - zStar) ^ 2 +
          2 * γ ^ 2 * (eucNorm (Γ *ᵥ (u - uStar)) ^ 2) := by
      have hSq : 0 ≤ (eucNorm (z - zStar) - 2 * γ * eucNorm (Γ *ᵥ (u - uStar))) ^ 2 := sq_nonneg _
      nlinarith [hSq]
    have hZSq : eucNorm (z - zStar) ^ 2 = eucSqNorm (z - zStar) := by
      unfold eucNorm; exact Real.sq_sqrt (eucSqNormNonneg _)
    have hBnd2 : 2 * γ ^ 2 * eucNorm (Γ *ᵥ (u - uStar)) ^ 2 ≤
        (uStarMin / (8 * uMax ^ 2)) * eucSqNorm (u - uStar) := by
      calc 2 * γ ^ 2 * eucNorm (Γ *ᵥ (u - uStar)) ^ 2
          ≤ 2 * γ ^ 2 * (LG * eucSqNorm (u - uStar)) :=
            mul_le_mul_of_nonneg_left hNormG (by positivity)
        _ = (2 * (γ ^ 2 * LG)) * eucSqNorm (u - uStar) := by ring
        _ ≤ (2 * (uStarMin / (16 * uMax ^ 2))) * eucSqNorm (u - uStar) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγBnd (by norm_num))
              (eucSqNormNonneg _)
        _ = (uStarMin / (8 * uMax ^ 2)) * eucSqNorm (u - uStar) := by ring
    have hProdLe : γ * |eucDot (Γ *ᵥ (u - uStar)) (z - zStar)| ≤
        γ * (eucNorm (Γ *ᵥ (u - uStar)) * eucNorm (z - zStar)) :=
      mul_le_mul_of_nonneg_left hCS hγ0
    rw [hZSq] at hAMGM
    linarith
  have hAbsV := abs_le.mp hCrossAbs
  refine ⟨hVLo, hVHi, ?_, ?_⟩
  · unfold multiEosHypoLyapunov; linarith
  · unfold multiEosHypoLyapunov; linarith

/-- Exact 1-step change of `V(z, u)` under `multiEosStep` when `Q` is symmetric, exhibiting the
exact cancellation of `± (η/2) ⟨Γᵀ Δz, Δu⟩` and the appearance of `-(η/2) ⟨Δu, Q Δu⟩`. -/
theorem multiEosHamiltonianStepBound {m k : ℕ} (sys : MultiEosSystem m k)
    (hkPos : 0 < k) (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    (hDriftEq : sys.d = (1 / 2 : ℝ) • (sys.Γ *ᵥ uStar))
    (hZStarEq : sys.Γ.transpose *ᵥ zStar = sys.Q *ᵥ uStar)
    {uMax ρ LG LQ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hOpG : ∀ v : Fin k → ℝ, eucSqNorm (sys.Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (hOpQ : ∀ v : Fin k → ℝ, eucSqNorm (sys.Q *ᵥ v) ≤ LQ ^ 2 * eucSqNorm v)
    (huStarPos : ∀ i : Fin k, 0 < uStar i)
    (huStarMax : ∀ i : Fin k, uStar i ≤ uMax)
    (z : Fin m → ℝ) (u : Fin k → ℝ)
    (huPos : ∀ i : Fin k, 0 < u i)
    (huMax : ∀ i : Fin k, u i ≤ uMax)
    (hStepRho : ∀ i : Fin k, |sys.η * multiEosDelta sys z u i| ≤ ρ) :
    let next := multiEosStep sys (z, u)
    let Δz := z - zStar
    let Δu := u - uStar
    let Cδ : ℝ := uMax + uMax / (1 - ρ)
    multiEosHamiltonian zStar uStar next.1 next.2 -
        multiEosHamiltonian zStar uStar z u ≤
      -(sys.η / 2) * eucDot Δu (sys.Q *ᵥ Δu) +
        sys.η ^ 2 * ((LG / 8 + Cδ * LQ ^ 2 / 2) * eucSqNorm Δu +
          (Cδ / 2) * eucSqNorm (sys.Γ.transpose *ᵥ Δz)) := by
  intro next Δz Δu Cδ
  have huMaxPos : 0 < uMax := lt_of_lt_of_le (huStarPos ⟨0, hkPos⟩) (huStarMax ⟨0, hkPos⟩)
  let δ := multiEosDelta sys z u
  have hDeltaEq : δ = sys.Γ.transpose *ᵥ Δz - sys.Q *ᵥ Δu := by
    ext i
    simp [δ, multiEosDelta, Δz, Δu, Matrix.mulVec_sub, hZStarEq]
  have hStepPos : ∀ i : Fin k, 0 < 1 + sys.η * δ i := fun i => by
    linarith [(abs_le.mp (hStepRho i)).1]
  have hSlow := multiEosSlowEnergyDiff sys zStar uStar hDriftEq z u
  dsimp only at hSlow
  change (1 / 2 : ℝ) * eucSqNorm (next.1 - zStar) - (1 / 2 : ℝ) * eucSqNorm Δz =
    -(sys.η / 2) * eucDot (sys.Γ.transpose *ᵥ Δz) Δu +
      (sys.η ^ 2 / 8) * eucSqNorm (sys.Γ *ᵥ Δu) at hSlow
  have hFast :
      (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (next.2 i) -
          (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (u i) =
        (sys.η / 2) * eucDot δ Δu +
          (1 / 4 : ℝ) * ∑ i : Fin k,
            (u i * (sys.η * δ i) ^ 2 +
              2 * uStar i * (sys.η * δ i - Real.log (1 + sys.η * δ i))) := by
    have hSub : ∑ i : Fin k, multiEosBregman (uStar i) (next.2 i) -
        ∑ i : Fin k, multiEosBregman (uStar i) (u i) =
        ∑ i : Fin k, (multiEosBregman (uStar i) (next.2 i) - multiEosBregman (uStar i) (u i)) :=
      (Finset.sum_sub_distrib _ _).symm
    have hSumEq : ∑ i : Fin k,
        (multiEosBregman (uStar i) (next.2 i) - multiEosBregman (uStar i) (u i)) =
        ∑ i : Fin k, (2 * (sys.η * δ i) * Δu i +
          (u i * (sys.η * δ i) ^ 2 +
            2 * uStar i * (sys.η * δ i - Real.log (1 + sys.η * δ i)))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hNextI : next.2 i = (1 + sys.η * δ i) ^ 2 * u i := rfl
      rw [hNextI]
      have hB := multiEosBregmanStepDiff (huStarPos i) (huPos i) (hStepPos i)
      simp only [Δu, Pi.sub_apply]
      linarith
    have hDotEq : (1 / 4 : ℝ) * ∑ i : Fin k, 2 * (sys.η * δ i) * Δu i =
        (sys.η / 2) * eucDot δ Δu := by
      unfold eucDot
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    calc (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (next.2 i) -
          (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (u i)
        = (1 / 4 : ℝ) * (∑ i : Fin k, multiEosBregman (uStar i) (next.2 i) -
            ∑ i : Fin k, multiEosBregman (uStar i) (u i)) := by ring
      _ = (1 / 4 : ℝ) * ∑ i : Fin k, (2 * (sys.η * δ i) * Δu i +
            (u i * (sys.η * δ i) ^ 2 +
              2 * uStar i * (sys.η * δ i - Real.log (1 + sys.η * δ i)))) := by
            rw [hSub, hSumEq]
      _ = (1 / 4 : ℝ) * ∑ i : Fin k, 2 * (sys.η * δ i) * Δu i +
            (1 / 4 : ℝ) * ∑ i : Fin k, (u i * (sys.η * δ i) ^ 2 +
              2 * uStar i * (sys.η * δ i - Real.log (1 + sys.η * δ i))) := by
            rw [Finset.sum_add_distrib, mul_add]
      _ = (sys.η / 2) * eucDot δ Δu +
            (1 / 4 : ℝ) * ∑ i : Fin k, (u i * (sys.η * δ i) ^ 2 +
              2 * uStar i * (sys.η * δ i - Real.log (1 + sys.η * δ i))) := by
            rw [hDotEq]
  have hCrossCancel : -(sys.η / 2) * eucDot (sys.Γ.transpose *ᵥ Δz) Δu +
      (sys.η / 2) * eucDot δ Δu = -(sys.η / 2) * eucDot Δu (sys.Q *ᵥ Δu) := by
    rw [hDeltaEq, eucDotSubLeft, eucDotComm (sys.Q *ᵥ Δu) Δu]
    ring
  have hLogQuad : ∀ i : Fin k,
      u i * (sys.η * δ i) ^ 2 + 2 * uStar i * (sys.η * δ i - Real.log (1 + sys.η * δ i)) ≤
        (uMax + uMax / (1 - ρ)) * (sys.η * δ i) ^ 2 := by
    intro i
    have hAbs := abs_le.mp (hStepRho i)
    have hL := multiEosLogOneAddGeQuad hρ0 hρ1 hAbs.1 hAbs.2
    have hBnd1 : u i * (sys.η * δ i) ^ 2 ≤ uMax * (sys.η * δ i) ^ 2 :=
      mul_le_mul_of_nonneg_right (huMax i) (sq_nonneg _)
    have hBnd2 : 2 * uStar i * (sys.η * δ i - Real.log (1 + sys.η * δ i)) ≤
        (uMax / (1 - ρ)) * (sys.η * δ i) ^ 2 := by
      have h1 : sys.η * δ i - Real.log (1 + sys.η * δ i) ≤
          (sys.η * δ i) ^ 2 / (2 * (1 - ρ)) := by linarith
      have h2 : 2 * uStar i * (sys.η * δ i - Real.log (1 + sys.η * δ i)) ≤
          2 * uMax * ((sys.η * δ i) ^ 2 / (2 * (1 - ρ))) := by
        calc 2 * uStar i * (sys.η * δ i - Real.log (1 + sys.η * δ i))
            ≤ 2 * uStar i * ((sys.η * δ i) ^ 2 / (2 * (1 - ρ))) :=
              mul_le_mul_of_nonneg_left h1 (by linarith [huStarPos i])
          _ ≤ 2 * uMax * ((sys.η * δ i) ^ 2 / (2 * (1 - ρ))) :=
              mul_le_mul_of_nonneg_right (by linarith [huStarMax i])
                (div_nonneg (sq_nonneg _) (by linarith))
      have hEq : 2 * uMax * ((sys.η * δ i) ^ 2 / (2 * (1 - ρ))) =
          (uMax / (1 - ρ)) * (sys.η * δ i) ^ 2 := by
        field_simp [show 1 - ρ ≠ 0 by linarith]
      linarith
    linarith
  have hSumQuad : (1 / 4 : ℝ) * ∑ i : Fin k,
      (u i * (sys.η * δ i) ^ 2 + 2 * uStar i * (sys.η * δ i - Real.log (1 + sys.η * δ i))) ≤
      (Cδ / 4) * sys.η ^ 2 * eucSqNorm δ := by
    have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hLogQuad i
    rw [← Finset.mul_sum] at hS
    have hSq : ∑ i : Fin k, (sys.η * δ i) ^ 2 = sys.η ^ 2 * eucSqNorm δ := by
      unfold eucSqNorm eucDot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hSq] at hS
    have hC : (Cδ / 4) * sys.η ^ 2 * eucSqNorm δ =
        (1 / 4 : ℝ) * ((uMax + uMax / (1 - ρ)) * (sys.η ^ 2 * eucSqNorm δ)) := by
      dsimp only [Cδ]; ring
    linarith [mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hDeltaSq : eucSqNorm δ ≤
      2 * eucSqNorm (sys.Γ.transpose *ᵥ Δz) + 2 * LQ ^ 2 * eucSqNorm Δu := by
    have h1 : eucSqNorm δ = eucSqNorm (sys.Γ.transpose *ᵥ Δz - sys.Q *ᵥ Δu) := by rw [hDeltaEq]
    have h2 : eucSqNorm (sys.Γ.transpose *ᵥ Δz - sys.Q *ᵥ Δu) ≤
        2 * eucSqNorm (sys.Γ.transpose *ᵥ Δz) + 2 * eucSqNorm (sys.Q *ᵥ Δu) := by
      have hExp : eucSqNorm (sys.Γ.transpose *ᵥ Δz - sys.Q *ᵥ Δu) +
          eucSqNorm (sys.Γ.transpose *ᵥ Δz + sys.Q *ᵥ Δu) =
          2 * eucSqNorm (sys.Γ.transpose *ᵥ Δz) + 2 * eucSqNorm (sys.Q *ᵥ Δu) := by
        unfold eucSqNorm
        rw [eucDotSubLeft, eucDotSubRight, eucDotSubRight,
          eucDotAddLeft, eucDotAddRight, eucDotAddRight]
        ring
      linarith [eucSqNormNonneg (sys.Γ.transpose *ᵥ Δz + sys.Q *ᵥ Δu)]
    linarith [hOpQ Δu]
  have hCδPos : 0 ≤ Cδ :=
    add_nonneg huMaxPos.le (div_nonneg huMaxPos.le (by linarith))
  have hOpGBound := hOpG Δu
  unfold multiEosHamiltonian
  have hVSub : ((1 / 2 : ℝ) * eucSqNorm (next.1 - zStar) +
      (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (next.2 i)) -
      ((1 / 2 : ℝ) * eucSqNorm Δz +
        (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (u i)) =
      ((1 / 2 : ℝ) * eucSqNorm (next.1 - zStar) - (1 / 2 : ℝ) * eucSqNorm Δz) +
      ((1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (next.2 i) -
        (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (u i)) := by ring
  rw [hVSub, hSlow, hFast]
  have h1 : (sys.η ^ 2 / 8) * eucSqNorm (sys.Γ *ᵥ Δu) ≤ (sys.η ^ 2 / 8) * (LG * eucSqNorm Δu) :=
    mul_le_mul_of_nonneg_left hOpGBound (by positivity)
  have h2 : (Cδ / 4) * sys.η ^ 2 * eucSqNorm δ ≤
      (Cδ / 4) * sys.η ^ 2 * (2 * eucSqNorm (sys.Γ.transpose *ᵥ Δz) + 2 * LQ ^ 2 * eucSqNorm Δu) :=
    mul_le_mul_of_nonneg_left hDeltaSq (mul_nonneg (div_nonneg hCδPos (by norm_num)) (sq_nonneg sys.η))
  linarith

/-- One-step bound on the hypocoercive cross-term `-γ (⟨Γᵀ Δz', Δu'⟩ - ⟨Γᵀ Δz, Δu⟩)` under
`multiEosStep`, with explicit `O(γ η²)` remainder bounded via `Mδ`. -/
theorem multiEosCrossTermStepBound {m k : ℕ} (sys : MultiEosSystem m k)
    (hkPos : 0 < k) (hη : 0 < sys.η) (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    (hDriftEq : sys.d = (1 / 2 : ℝ) • (sys.Γ *ᵥ uStar))
    (hZStarEq : sys.Γ.transpose *ᵥ zStar = sys.Q *ᵥ uStar)
    {uMin uMax LG LQ γ ρ Mδ : ℝ}
    (huMinPos : 0 < uMin) (hρ0 : 0 ≤ ρ) (hLGPos : 0 ≤ LG) (hγPos : 0 ≤ γ)
    (hMδPos : 0 ≤ Mδ)
    (hOpG : ∀ v : Fin k → ℝ, eucSqNorm (sys.Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (hOpQ : ∀ v : Fin k → ℝ, eucSqNorm (sys.Q *ᵥ v) ≤ LQ ^ 2 * eucSqNorm v)
    (z : Fin m → ℝ) (u : Fin k → ℝ)
    (huBnd : ∀ i : Fin k, uMin ≤ u i ∧ u i ≤ uMax)
    (hStepRho : ∀ i : Fin k, |sys.η * multiEosDelta sys z u i| ≤ ρ)
    (hDeltaMax : ∀ i : Fin k, |multiEosDelta sys z u i| ≤ Mδ) :
    let next := multiEosStep sys (z, u)
    let Δz := z - zStar
    let Δu := u - uStar
    let gZ := sys.Γ.transpose *ᵥ Δz
    let Ccross : ℝ := uMax * Mδ * (3 / 2 + LQ ^ 2) +
      ((2 + ρ) * uMax / 4) * (LG ^ 2 + 2 + 2 * LQ ^ 2);
    -γ * eucDot (sys.Γ.transpose *ᵥ (next.1 - zStar)) (next.2 - uStar) -
        (-γ * eucDot gZ Δu) ≤
      -(γ * sys.η * uMin) * eucSqNorm gZ +
        γ * sys.η * (LG / 2 + uMax ^ 2 * LQ ^ 2 / uMin) * eucSqNorm Δu +
        γ * sys.η ^ 2 * Ccross * (eucSqNorm gZ + eucSqNorm Δu) := by
  intro next Δz Δu gZ Ccross
  have huMaxPos : 0 < uMax := lt_of_lt_of_le (huMinPos.trans_le (huBnd ⟨0, hkPos⟩).1)
    (huBnd ⟨0, hkPos⟩).2
  let δ := multiEosDelta sys z u
  have hDeltaEq : δ = gZ - sys.Q *ᵥ Δu := by
    ext i
    simp [δ, multiEosDelta, gZ, Δz, Δu, Matrix.mulVec_sub, hZStarEq]
  have hZStep : sys.Γ.transpose *ᵥ (next.1 - zStar) =
      gZ - (sys.η / 2) • ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) := by
    have hZ : next.1 - zStar = Δz - (sys.η / 2) • (sys.Γ *ᵥ Δu) := by
      ext i
      simp [next, multiEosStep, hDriftEq, Δz, Δu, Matrix.mulVec_sub]
      ring
    rw [hZ, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  let uStep : Fin k → ℝ := fun i => next.2 i - u i
  have hUStep : ∀ i : Fin k, uStep i = (2 * sys.η * δ i + (sys.η * δ i) ^ 2) * u i := by
    intro i; simp [uStep, next, multiEosStep, δ]; ring
  have hUDiff : next.2 - uStar = Δu + uStep := by
    ext i; simp [uStep, Δu]
  have hExpand : -γ * eucDot (sys.Γ.transpose *ᵥ (next.1 - zStar)) (next.2 - uStar) -
      (-γ * eucDot gZ Δu) =
      -γ * eucDot gZ uStep + (γ * sys.η / 2) * eucDot ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) Δu +
        (γ * sys.η / 2) * eucDot ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) uStep := by
    rw [hZStep, hUDiff, eucDotSubLeft, eucDotAddRight, eucDotAddRight,
      eucDotSmulLeft, eucDotSmulLeft]
    ring
  have hDeltaSq : eucSqNorm δ ≤ 2 * eucSqNorm gZ + 2 * LQ ^ 2 * eucSqNorm Δu := by
    have h1 : eucSqNorm δ = eucSqNorm (gZ - sys.Q *ᵥ Δu) := by rw [hDeltaEq]
    have h2 : eucSqNorm (gZ - sys.Q *ᵥ Δu) ≤
        2 * eucSqNorm gZ + 2 * eucSqNorm (sys.Q *ᵥ Δu) := by
      have hExp : eucSqNorm (gZ - sys.Q *ᵥ Δu) + eucSqNorm (gZ + sys.Q *ᵥ Δu) =
          2 * eucSqNorm gZ + 2 * eucSqNorm (sys.Q *ᵥ Δu) := by
        unfold eucSqNorm
        rw [eucDotSubLeft, eucDotSubRight, eucDotSubRight,
          eucDotAddLeft, eucDotAddRight, eucDotAddRight]
        ring
      linarith [eucSqNormNonneg (gZ + sys.Q *ᵥ Δu)]
    linarith [hOpQ Δu]
  have hTermA : -γ * eucDot gZ uStep ≤
      -(γ * sys.η * uMin) * eucSqNorm gZ +
        (γ * sys.η * (uMax ^ 2 * LQ ^ 2 / uMin)) * eucSqNorm Δu +
        γ * sys.η ^ 2 * (uMax * Mδ * (3 / 2 + LQ ^ 2)) * (eucSqNorm gZ + eucSqNorm Δu) := by
    have hSplit : -γ * eucDot gZ uStep =
        -2 * γ * sys.η * ∑ i : Fin k, (gZ i) ^ 2 * u i +
        2 * γ * sys.η * ∑ i : Fin k, gZ i * (sys.Q *ᵥ Δu) i * u i +
        (-γ * sys.η ^ 2 * ∑ i : Fin k, gZ i * (δ i) ^ 2 * u i) := by
      unfold eucDot
      have hS : ∑ i : Fin k, gZ i * uStep i =
          2 * sys.η * ∑ i : Fin k, (gZ i) ^ 2 * u i -
          2 * sys.η * ∑ i : Fin k, gZ i * (sys.Q *ᵥ Δu) i * u i +
          sys.η ^ 2 * ∑ i : Fin k, gZ i * (δ i) ^ 2 * u i := by
        have hEach : ∀ i : Fin k, gZ i * uStep i =
            2 * sys.η * ((gZ i) ^ 2 * u i) -
            2 * sys.η * (gZ i * (sys.Q *ᵥ Δu) i * u i) +
            sys.η ^ 2 * (gZ i * (δ i) ^ 2 * u i) := by
          intro i
          rw [hUStep i]
          have hDi : δ i = gZ i - (sys.Q *ᵥ Δu) i := congrFun hDeltaEq i
          calc gZ i * ((2 * sys.η * δ i + (sys.η * δ i) ^ 2) * u i)
              = 2 * sys.η * (gZ i * δ i * u i) + sys.η ^ 2 * (gZ i * (δ i) ^ 2 * u i) := by ring
            _ = 2 * sys.η * (gZ i * (gZ i - (sys.Q *ᵥ Δu) i) * u i) +
                  sys.η ^ 2 * (gZ i * (δ i) ^ 2 * u i) := by rw [hDi]
            _ = 2 * sys.η * ((gZ i) ^ 2 * u i) -
                  2 * sys.η * (gZ i * (sys.Q *ᵥ Δu) i * u i) +
                  sys.η ^ 2 * (gZ i * (δ i) ^ 2 * u i) := by ring
        calc ∑ i : Fin k, gZ i * uStep i
            = ∑ i : Fin k, (2 * sys.η * ((gZ i) ^ 2 * u i) -
                2 * sys.η * (gZ i * (sys.Q *ᵥ Δu) i * u i) +
                sys.η ^ 2 * (gZ i * (δ i) ^ 2 * u i)) :=
              Finset.sum_congr rfl fun i _ => hEach i
          _ = 2 * sys.η * ∑ i : Fin k, (gZ i) ^ 2 * u i -
                2 * sys.η * ∑ i : Fin k, gZ i * (sys.Q *ᵥ Δu) i * u i +
                sys.η ^ 2 * ∑ i : Fin k, gZ i * (δ i) ^ 2 * u i := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hS]; ring
    have hA1 : -2 * γ * sys.η * ∑ i : Fin k, (gZ i) ^ 2 * u i ≤
        -2 * γ * sys.η * uMin * eucSqNorm gZ := by
      have hSumGe : uMin * eucSqNorm gZ ≤ ∑ i : Fin k, (gZ i) ^ 2 * u i := by
        unfold eucSqNorm eucDot
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        calc uMin * (gZ i * gZ i) = (gZ i) ^ 2 * uMin := by ring
          _ ≤ (gZ i) ^ 2 * u i := mul_le_mul_of_nonneg_left (huBnd i).1 (sq_nonneg _)
      nlinarith [mul_nonneg hγPos hη.le]
    have hA2 : 2 * γ * sys.η * ∑ i : Fin k, gZ i * (sys.Q *ᵥ Δu) i * u i ≤
        γ * sys.η * uMin * eucSqNorm gZ +
          (γ * sys.η * (uMax ^ 2 * LQ ^ 2 / uMin)) * eucSqNorm Δu := by
      have hEach : ∀ i : Fin k, 2 * (gZ i * (sys.Q *ᵥ Δu) i * u i) ≤
          uMin * (gZ i) ^ 2 + (uMax ^ 2 / uMin) * ((sys.Q *ᵥ Δu) i) ^ 2 := by
        intro i
        have hAbs1 : gZ i * (sys.Q *ᵥ Δu) i * u i ≤ |gZ i| * |(sys.Q *ᵥ Δu) i| * uMax := by
          calc gZ i * (sys.Q *ᵥ Δu) i * u i
              ≤ |gZ i * (sys.Q *ᵥ Δu) i * u i| := le_abs_self _
            _ = |gZ i| * |(sys.Q *ᵥ Δu) i| * |u i| := by rw [abs_mul, abs_mul]
            _ ≤ |gZ i| * |(sys.Q *ᵥ Δu) i| * uMax := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                rw [abs_of_pos (lt_of_lt_of_le huMinPos (huBnd i).1)]
                exact (huBnd i).2
        have hSq : 0 ≤ (uMin * |gZ i| - uMax * |(sys.Q *ᵥ Δu) i|) ^ 2 := sq_nonneg _
        have hAM : 2 * uMin * (|gZ i| * |(sys.Q *ᵥ Δu) i| * uMax) ≤
            uMin ^ 2 * (gZ i) ^ 2 + uMax ^ 2 * ((sys.Q *ᵥ Δu) i) ^ 2 := by
          have h1 : (gZ i) ^ 2 = |gZ i| ^ 2 := (sq_abs _).symm
          have h2 : ((sys.Q *ᵥ Δu) i) ^ 2 = |(sys.Q *ᵥ Δu) i| ^ 2 := (sq_abs _).symm
          rw [h1, h2]
          linarith
        have hDiv : 2 * (|gZ i| * |(sys.Q *ᵥ Δu) i| * uMax) ≤
            uMin * (gZ i) ^ 2 + (uMax ^ 2 / uMin) * ((sys.Q *ᵥ Δu) i) ^ 2 := by
          have hMul : uMin * (2 * (|gZ i| * |(sys.Q *ᵥ Δu) i| * uMax)) ≤
              uMin * (uMin * (gZ i) ^ 2 + (uMax ^ 2 / uMin) * ((sys.Q *ᵥ Δu) i) ^ 2) := by
            have hEq : uMin * (uMin * (gZ i) ^ 2 + (uMax ^ 2 / uMin) * ((sys.Q *ᵥ Δu) i) ^ 2) =
                uMin ^ 2 * (gZ i) ^ 2 + uMax ^ 2 * ((sys.Q *ᵥ Δu) i) ^ 2 := by
              field_simp [huMinPos.ne']
            linarith [hAM, hEq]
          exact le_of_mul_le_mul_left hMul huMinPos
        linarith
      have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hEach i
      simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hSum
      have hSqG : ∑ i : Fin k, (gZ i) ^ 2 = eucSqNorm gZ := by
        unfold eucSqNorm eucDot; refine Finset.sum_congr rfl fun i _ => by ring
      have hSqQ : ∑ i : Fin k, ((sys.Q *ᵥ Δu) i) ^ 2 = eucSqNorm (sys.Q *ᵥ Δu) := by
        unfold eucSqNorm eucDot; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hSqG, hSqQ] at hSum
      have hScale : γ * sys.η * (2 * ∑ i : Fin k, gZ i * (sys.Q *ᵥ Δu) i * u i) ≤
          γ * sys.η * (uMin * eucSqNorm gZ + (uMax ^ 2 / uMin) * eucSqNorm (sys.Q *ᵥ Δu)) :=
        mul_le_mul_of_nonneg_left hSum (mul_nonneg hγPos hη.le)
      have hOpBnd : (uMax ^ 2 / uMin) * eucSqNorm (sys.Q *ᵥ Δu) ≤
          (uMax ^ 2 * LQ ^ 2 / uMin) * eucSqNorm Δu := by
        have h := mul_le_mul_of_nonneg_left (hOpQ Δu) (div_nonneg (sq_nonneg uMax) huMinPos.le)
        linarith [show (uMax ^ 2 / uMin) * (LQ ^ 2 * eucSqNorm Δu) =
          (uMax ^ 2 * LQ ^ 2 / uMin) * eucSqNorm Δu by ring]
      nlinarith [mul_nonneg hγPos hη.le]
    have hA3 : -γ * sys.η ^ 2 * ∑ i : Fin k, gZ i * (δ i) ^ 2 * u i ≤
        γ * sys.η ^ 2 * (uMax * Mδ * (3 / 2 + LQ ^ 2)) * (eucSqNorm gZ + eucSqNorm Δu) := by
      have hEach : ∀ i : Fin k, -(gZ i * (δ i) ^ 2 * u i) ≤
          uMax * Mδ * ((1 / 2 : ℝ) * (gZ i) ^ 2 + (1 / 2 : ℝ) * (δ i) ^ 2) := by
        intro i
        have hB1 : -(gZ i * (δ i) ^ 2 * u i) ≤ |gZ i| * |δ i| * |δ i| * uMax := by
          calc -(gZ i * (δ i) ^ 2 * u i)
              ≤ |gZ i * (δ i) ^ 2 * u i| := neg_le_abs _
            _ = |gZ i| * |δ i| * |δ i| * |u i| := by
                rw [abs_mul, abs_mul, sq, abs_mul]; ring
            _ ≤ |gZ i| * |δ i| * |δ i| * uMax := by
                refine mul_le_mul_of_nonneg_left ?_
                  (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
                rw [abs_of_pos (lt_of_lt_of_le huMinPos (huBnd i).1)]
                exact (huBnd i).2
        have hB2 : |gZ i| * |δ i| * |δ i| * uMax ≤ uMax * Mδ * (|gZ i| * |δ i|) := by
          calc |gZ i| * |δ i| * |δ i| * uMax
              = uMax * |δ i| * (|gZ i| * |δ i|) := by ring
            _ ≤ uMax * Mδ * (|gZ i| * |δ i|) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hDeltaMax i) huMaxPos.le)
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have hAM : |gZ i| * |δ i| ≤ (1 / 2 : ℝ) * (gZ i) ^ 2 + (1 / 2 : ℝ) * (δ i) ^ 2 := by
          have h1 : (gZ i) ^ 2 = |gZ i| ^ 2 := (sq_abs _).symm
          have h2 : (δ i) ^ 2 = |δ i| ^ 2 := (sq_abs _).symm
          rw [h1, h2]
          linarith [sq_nonneg (|gZ i| - |δ i|)]
        have hB3 := mul_le_mul_of_nonneg_left hAM (mul_nonneg huMaxPos.le hMδPos)
        linarith
      have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hEach i
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hSum
      have hSqG : ∑ i : Fin k, (gZ i) ^ 2 = eucSqNorm gZ := by
        unfold eucSqNorm eucDot; refine Finset.sum_congr rfl fun i _ => by ring
      have hSqD : ∑ i : Fin k, (δ i) ^ 2 = eucSqNorm δ := by
        unfold eucSqNorm eucDot; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hSqG, hSqD] at hSum
      have hD : (1 / 2 : ℝ) * eucSqNorm gZ + (1 / 2 : ℝ) * eucSqNorm δ ≤
          (3 / 2 : ℝ) * eucSqNorm gZ + LQ ^ 2 * eucSqNorm Δu := by linarith [hDeltaSq]
      have hD2 : (3 / 2 : ℝ) * eucSqNorm gZ + LQ ^ 2 * eucSqNorm Δu ≤
          (3 / 2 + LQ ^ 2) * (eucSqNorm gZ + eucSqNorm Δu) := by
        have h1 : 0 ≤ LQ ^ 2 * eucSqNorm gZ := mul_nonneg (sq_nonneg _) (eucSqNormNonneg _)
        have h2 : 0 ≤ (3 / 2 : ℝ) * eucSqNorm Δu := mul_nonneg (by norm_num) (eucSqNormNonneg _)
        linarith
      have hFinal := mul_le_mul_of_nonneg_left (le_trans hSum
        (mul_le_mul_of_nonneg_left (le_trans hD hD2) (mul_nonneg huMaxPos.le hMδPos)))
        (mul_nonneg hγPos (sq_nonneg sys.η))
      linarith [hFinal]
    linarith
  have hTermB : (γ * sys.η / 2) * eucDot ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) Δu ≤
      γ * sys.η * (LG / 2) * eucSqNorm Δu := by
    rw [eucDotComm, ← multiEosEucSqNormMulVecEqGram]
    have h1 := mul_le_mul_of_nonneg_left (hOpG Δu)
      (mul_nonneg hγPos (div_nonneg hη.le (by norm_num : (0 : ℝ) ≤ 2)))
    linarith
  have hTermC : (γ * sys.η / 2) * eucDot ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) uStep ≤
      γ * sys.η ^ 2 * (((2 + ρ) * uMax / 4) * (LG ^ 2 + 2 + 2 * LQ ^ 2)) *
        (eucSqNorm gZ + eucSqNorm Δu) := by
    have hEach : ∀ i : Fin k, ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i * uStep i ≤
        sys.η * ((2 + ρ) * uMax / 2) *
          ((((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i) ^ 2 + (δ i) ^ 2) := by
      intro i
      rw [hUStep i]
      have hAbsFac : |2 + sys.η * δ i| ≤ 2 + ρ := by
        have hTri : |2 + sys.η * δ i| ≤ |(2 : ℝ)| + |sys.η * δ i| := abs_add_le _ _
        linarith [hStepRho i, show |(2 : ℝ)| = 2 by norm_num]
      have hB1 : ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i * ((2 * sys.η * δ i + (sys.η * δ i) ^ 2) * u i) ≤
          sys.η * (2 + ρ) * uMax * (((((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i) * (δ i)) |> abs) := by
        have hEq : ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i * ((2 * sys.η * δ i + (sys.η * δ i) ^ 2) * u i) =
            sys.η * (2 + sys.η * δ i) * u i * (((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i * δ i) := by ring
        rw [hEq]
        calc sys.η * (2 + sys.η * δ i) * u i * (((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i * δ i)
            ≤ |sys.η * (2 + sys.η * δ i) * u i * (((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i * δ i)| :=
              le_abs_self _
          _ = sys.η * |2 + sys.η * δ i| * u i * |((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i * δ i| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hη,
                abs_of_pos (lt_of_lt_of_le huMinPos (huBnd i).1)]
          _ ≤ sys.η * (2 + ρ) * uMax * |((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i * δ i| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              refine mul_le_mul (mul_le_mul_of_nonneg_left hAbsFac hη.le) (huBnd i).2
                (lt_of_lt_of_le huMinPos (huBnd i).1).le
                (mul_nonneg hη.le (by linarith : (0 : ℝ) ≤ 2 + ρ))
      have hAM : |((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i * δ i| ≤
          (1 / 2 : ℝ) * (((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i) ^ 2 + (1 / 2 : ℝ) * (δ i) ^ 2 := by
        rw [abs_mul, ← sq_abs (((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i), ← sq_abs (δ i)]
        linarith [sq_nonneg (|((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i| - |δ i|)]
      have hB2 := mul_le_mul_of_nonneg_left hAM
        (mul_nonneg (mul_nonneg hη.le (by linarith : (0 : ℝ) ≤ 2 + ρ)) huMaxPos.le)
      linarith
    have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hEach i
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hSum
    have hSqG : ∑ i : Fin k, (((sys.Γ.transpose * sys.Γ) *ᵥ Δu) i) ^ 2 =
        eucSqNorm ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) := by
      unfold eucSqNorm eucDot; refine Finset.sum_congr rfl fun i _ => by ring
    have hSqD : ∑ i : Fin k, (δ i) ^ 2 = eucSqNorm δ := by
      unfold eucSqNorm eucDot; refine Finset.sum_congr rfl fun i _ => by ring
    change eucDot ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) uStep ≤ _ at hSum
    rw [hSqG, hSqD] at hSum
    have hGG : eucSqNorm ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) ≤ LG ^ 2 * eucSqNorm Δu := by
      rw [← Matrix.mulVec_mulVec]
      calc eucSqNorm (sys.Γ.transpose *ᵥ (sys.Γ *ᵥ Δu))
          ≤ LG * eucSqNorm (sys.Γ *ᵥ Δu) :=
            multiEosEucSqNormTransposeLe sys.Γ hLGPos hOpG (sys.Γ *ᵥ Δu)
        _ ≤ LG * (LG * eucSqNorm Δu) := mul_le_mul_of_nonneg_left (hOpG Δu) hLGPos
        _ = LG ^ 2 * eucSqNorm Δu := by ring
    have hTot : eucSqNorm ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) + eucSqNorm δ ≤
        (LG ^ 2 + 2 + 2 * LQ ^ 2) * (eucSqNorm gZ + eucSqNorm Δu) := by
      have h1 : 0 ≤ (LG ^ 2 + 2 * LQ ^ 2) * eucSqNorm gZ :=
        mul_nonneg (by positivity) (eucSqNormNonneg _)
      have h2 : 0 ≤ 2 * eucSqNorm Δu := mul_nonneg (by norm_num) (eucSqNormNonneg _)
      linarith [hGG, hDeltaSq]
    have hScale : (γ * sys.η / 2) * eucDot ((sys.Γ.transpose * sys.Γ) *ᵥ Δu) uStep ≤
        (γ * sys.η / 2) * (sys.η * ((2 + ρ) * uMax / 2) *
          ((LG ^ 2 + 2 + 2 * LQ ^ 2) * (eucSqNorm gZ + eucSqNorm Δu))) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hγPos hη.le) (by norm_num : (0 : ℝ) ≤ 2))
      exact le_trans hSum (mul_le_mul_of_nonneg_left hTot
        (mul_nonneg hη.le (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + ρ) huMaxPos.le)
          (by norm_num : (0 : ℝ) ≤ 2))))
    linarith
  rw [hExpand]
  dsimp only [Ccross]
  linarith

/-- Perturbation bound on `W_γ(base + rem) - W_γ(base)` under bounded remainders
`eucNorm rz ≤ eps * η`, `eucNorm ru ≤ eps * η` (`base.2 i, base.2 i + ru i ∈ [uMin, uMax]`). -/
theorem multiEosLyapunovRemBound {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    {uMin uMax uStarMax LG γ : ℝ}
    (hkPos : 0 < k) (huMinPos : 0 < uMin) (hMinLe : ∀ i : Fin k, uMin ≤ uStar i)
    (hMaxGe : ∀ i : Fin k, uStar i ≤ uStarMax) (huStarMaxLe : uStarMax ≤ uMax)
    (hLG : 0 ≤ LG) (hOpG : ∀ v : Fin k → ℝ, eucSqNorm (Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (hγ0 : 0 ≤ γ)
    (bz : Fin m → ℝ) (bu : Fin k → ℝ) (rz : Fin m → ℝ) (ru : Fin k → ℝ)
    (hbuBnd : ∀ i : Fin k, uMin ≤ bu i ∧ bu i ≤ uMax)
    (hruBnd : ∀ i : Fin k, uMin ≤ bu i + ru i ∧ bu i + ru i ≤ uMax)
    {radZ radU η eps : ℝ}
    (hRadZ : eucNorm (bz - zStar) ≤ radZ) (hRadU : eucNorm (bu - uStar) ≤ radU)
    (hEps0 : 0 ≤ eps) (hη0 : 0 ≤ η)
    (hRz : eucNorm rz ≤ eps * η) (hRu : eucNorm ru ≤ eps * η) (hηEps : eps * η ≤ 1) :
    let Ciss : ℝ := radZ + 1 / 2 + Real.sqrt (k : ℝ) * (uMax / (4 * uMin)) +
      γ * Real.sqrt LG * (radU + 1 + radZ)
    multiEosHypoLyapunov Γ zStar uStar γ (bz + rz) (bu + ru) -
        multiEosHypoLyapunov Γ zStar uStar γ bz bu ≤
      η * eps * Ciss := by
  intro Ciss
  have huMaxPos : 0 < uMax :=
    lt_of_lt_of_le (lt_of_lt_of_le huMinPos (hMinLe ⟨0, hkPos⟩))
      ((hMaxGe ⟨0, hkPos⟩).trans huStarMaxLe)
  have hSlow : (1 / 2 : ℝ) * eucSqNorm (bz + rz - zStar) - (1 / 2 : ℝ) * eucSqNorm (bz - zStar) ≤
      η * eps * (radZ + 1 / 2) := by
    have hEq : bz + rz - zStar = (bz - zStar) + rz := by ext i; simp; ring
    rw [hEq]
    unfold eucSqNorm
    rw [eucDotAddLeft, eucDotAddRight, eucDotAddRight, eucDotComm rz (bz - zStar)]
    have hDot : eucDot (bz - zStar) rz ≤ radZ * (eps * η) := by
      calc eucDot (bz - zStar) rz ≤ |eucDot (bz - zStar) rz| := le_abs_self _
        _ ≤ eucNorm (bz - zStar) * eucNorm rz := absEucDotLeMulEucNorm _ _
        _ ≤ radZ * (eps * η) := mul_le_mul hRadZ hRz (Real.sqrt_nonneg _)
            (le_trans (Real.sqrt_nonneg _) hRadZ)
    have hSq : eucDot rz rz ≤ (eps * η) ^ 2 := by
      have hEqSq : eucDot rz rz = eucNorm rz ^ 2 := by
        unfold eucNorm eucSqNorm; exact (Real.sq_sqrt (eucSqNormNonneg _)).symm
      rw [hEqSq]
      have hSqRz : eucNorm rz ^ 2 ≤ (eps * η) ^ 2 :=
        sq_le_sq' (by linarith [eucNormNonneg rz, mul_nonneg hEps0 hη0]) hRz
      exact hSqRz
    have hSq2 : (eps * η) ^ 2 ≤ eps * η := by
      nlinarith only [mul_nonneg hEps0 hη0, hηEps]
    linarith
  have hFast : (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (bu i + ru i) -
      (1 / 4 : ℝ) * ∑ i : Fin k, multiEosBregman (uStar i) (bu i) ≤
      η * eps * (Real.sqrt (k : ℝ) * (uMax / (4 * uMin))) := by
    have hSub : ∑ i : Fin k, multiEosBregman (uStar i) (bu i + ru i) -
        ∑ i : Fin k, multiEosBregman (uStar i) (bu i) ≤
        (uMax / uMin) * ∑ i : Fin k, |ru i| := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hLip := multiEosBregmanLipschitz huMinPos (hMinLe i)
        ((hMaxGe i).trans huStarMaxLe) (hbuBnd i).1 (hbuBnd i).2 (hruBnd i).1 (hruBnd i).2
      have hAbs : multiEosBregman (uStar i) (bu i + ru i) - multiEosBregman (uStar i) (bu i) ≤
          (uMax / uMin) * |ru i| := by
        have h1 := (le_abs_self _).trans hLip
        simpa [add_sub_cancel_left] using h1
      exact hAbs
    have hSumAbs : ∑ i : Fin k, |ru i| ≤ Real.sqrt (k : ℝ) * eucNorm ru := by
      have hDot : ∑ i : Fin k, (1 : ℝ) * |ru i| = eucDot (fun _ => 1) (fun i => |ru i|) := rfl
      have h1 : ∑ i : Fin k, |ru i| ≤ |eucDot (fun _ : Fin k => (1 : ℝ)) (fun i => |ru i|)| := by
        simpa [eucDot] using le_abs_self (∑ i : Fin k, (1 : ℝ) * |ru i|)
      have hCS := h1.trans (absEucDotLeMulEucNorm (fun _ : Fin k => (1 : ℝ)) (fun i => |ru i|))
      have hOnes : eucNorm (fun _ : Fin k => (1 : ℝ)) = Real.sqrt (k : ℝ) := by
        unfold eucNorm eucSqNorm eucDot
        simp
      have hAbsNorm : eucNorm (fun i : Fin k => |ru i|) = eucNorm ru := by
        unfold eucNorm eucSqNorm eucDot
        congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [← sq, sq_abs, sq]
      rw [hOnes, hAbsNorm] at hCS
      exact hCS
    have hBound : (uMax / uMin) * ∑ i : Fin k, |ru i| ≤
        (uMax / uMin) * (Real.sqrt (k : ℝ) * (eps * η)) := by
      refine mul_le_mul_of_nonneg_left (hSumAbs.trans ?_) (div_nonneg huMaxPos.le huMinPos.le)
      exact mul_le_mul_of_nonneg_left hRu (Real.sqrt_nonneg _)
    linarith [hSub, hBound, show (1 / 4 : ℝ) * (uMax / uMin * (Real.sqrt (k : ℝ) * (eps * η))) =
      η * eps * (Real.sqrt (k : ℝ) * (uMax / (4 * uMin))) by ring]
  have hCross : -γ * eucDot (Γ.transpose *ᵥ (bz + rz - zStar)) (bu + ru - uStar) -
      (-γ * eucDot (Γ.transpose *ᵥ (bz - zStar)) (bu - uStar)) ≤
      η * eps * (γ * Real.sqrt LG * (radU + 1 + radZ)) := by
    have hZ : bz + rz - zStar = (bz - zStar) + rz := by ext i; simp; ring
    have hU : bu + ru - uStar = (bu - uStar) + ru := by ext i; simp; ring
    rw [hZ, hU, Matrix.mulVec_add, eucDotAddLeft, eucDotAddRight, eucDotAddRight]
    have h1 : -γ * (eucDot (Γ.transpose *ᵥ (bz - zStar)) ru +
        (eucDot (Γ.transpose *ᵥ rz) (bu - uStar) + eucDot (Γ.transpose *ᵥ rz) ru)) ≤
        γ * (|eucDot (Γ.transpose *ᵥ (bz - zStar)) ru| +
          |eucDot (Γ.transpose *ᵥ rz) (bu - uStar)| +
          |eucDot (Γ.transpose *ᵥ rz) ru|) := by
      have ha1 := neg_le_abs (eucDot (Γ.transpose *ᵥ (bz - zStar)) ru)
      have ha2 := neg_le_abs (eucDot (Γ.transpose *ᵥ rz) (bu - uStar))
      have ha3 := neg_le_abs (eucDot (Γ.transpose *ᵥ rz) ru)
      nlinarith
    have hGTransNorm : ∀ y : Fin m → ℝ, eucNorm (Γ.transpose *ᵥ y) ≤ Real.sqrt LG * eucNorm y := by
      intro y
      have hSq := multiEosEucSqNormTransposeLe Γ hLG hOpG y
      unfold eucNorm
      have hMul : LG * eucSqNorm y = (Real.sqrt LG * eucNorm y) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hLG]
        unfold eucNorm
        rw [Real.sq_sqrt (eucSqNormNonneg y)]
      rw [hMul] at hSq
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hSq⟩
    have hB1 : |eucDot (Γ.transpose *ᵥ (bz - zStar)) ru| ≤ Real.sqrt LG * radZ * (eps * η) := by
      calc |eucDot (Γ.transpose *ᵥ (bz - zStar)) ru|
          ≤ eucNorm (Γ.transpose *ᵥ (bz - zStar)) * eucNorm ru := absEucDotLeMulEucNorm _ _
        _ ≤ (Real.sqrt LG * radZ) * (eps * η) :=
            mul_le_mul (le_trans (hGTransNorm _) (mul_le_mul_of_nonneg_left hRadZ (Real.sqrt_nonneg _)))
              hRu (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) hRadZ))
        _ = Real.sqrt LG * radZ * (eps * η) := by ring
    have hB2 : |eucDot (Γ.transpose *ᵥ rz) (bu - uStar)| ≤ Real.sqrt LG * (eps * η) * radU := by
      calc |eucDot (Γ.transpose *ᵥ rz) (bu - uStar)|
          ≤ eucNorm (Γ.transpose *ᵥ rz) * eucNorm (bu - uStar) := absEucDotLeMulEucNorm _ _
        _ ≤ (Real.sqrt LG * (eps * η)) * radU :=
            mul_le_mul (le_trans (hGTransNorm _) (mul_le_mul_of_nonneg_left hRz (Real.sqrt_nonneg _)))
              hRadU (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hEps0 hη0))
    have hB3 : |eucDot (Γ.transpose *ᵥ rz) ru| ≤ Real.sqrt LG * (eps * η) * 1 := by
      calc |eucDot (Γ.transpose *ᵥ rz) ru|
          ≤ eucNorm (Γ.transpose *ᵥ rz) * eucNorm ru := absEucDotLeMulEucNorm _ _
        _ ≤ (Real.sqrt LG * (eps * η)) * 1 :=
            mul_le_mul (le_trans (hGTransNorm _) (mul_le_mul_of_nonneg_left hRz (Real.sqrt_nonneg _)))
              (hRu.trans hηEps) (Real.sqrt_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hEps0 hη0))
    have hSum3 : γ * (|eucDot (Γ.transpose *ᵥ (bz - zStar)) ru| +
        |eucDot (Γ.transpose *ᵥ rz) (bu - uStar)| +
        |eucDot (Γ.transpose *ᵥ rz) ru|) ≤
        γ * (Real.sqrt LG * radZ * (eps * η) + Real.sqrt LG * (eps * η) * radU +
          Real.sqrt LG * (eps * η) * 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hγ0
    linarith [h1, hSum3, show γ * (Real.sqrt LG * radZ * (eps * η) +
        Real.sqrt LG * (eps * η) * radU + Real.sqrt LG * (eps * η) * 1) =
        η * eps * (γ * Real.sqrt LG * (radU + 1 + radZ)) by ring]
  unfold multiEosHypoLyapunov multiEosHamiltonian
  dsimp only [Ciss]
  simp only [Pi.add_apply]
  linarith [hSlow, hFast, hCross]

/-- Forward-invariant multi-eigenvalue EoS tube predicate:
`z - z* ∈ range(Γ)`, every mode `u_i ∈ [uMin, uMax]`, and `W_γ(z, u) ≤ R`. -/
def MultiEosInTube {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (zStar : Fin m → ℝ) (uStar : Fin k → ℝ) (uMin uMax γ R : ℝ)
    (s : (Fin m → ℝ) × (Fin k → ℝ)) : Prop :=
  MultiEosInRange Γ (s.1 - zStar) ∧
  (∀ i : Fin k, uMin ≤ s.2 i ∧ s.2 i ≤ uMax) ∧
  multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 ≤ R

/-- Explicit maximal tube energy threshold `RMax = u*_{min}^3 / (256 u_{max}^2)`. -/
noncomputable def multiEosTubeRMax (uStarMin uStarMax : ℝ) : ℝ :=
  uStarMin ^ 3 / (256 * (2 * uStarMax) ^ 2)

/-- Explicit uniform excess-sharpness envelope `M_δ` on `MultiEosInTube(..., RMax)`. -/
noncomputable def multiEosTubeMDelta (uStarMin uStarMax LG LQ : ℝ) : ℝ :=
  let uMax := 2 * uStarMax
  let RMax := multiEosTubeRMax uStarMin uStarMax
  Real.sqrt LG * Real.sqrt (4 * RMax) +
    LQ * Real.sqrt (16 * uMax ^ 2 * RMax / uStarMin) + 1

/-- Explicit hypocoercive contraction rate coefficient `c_diss`. -/
noncomputable def multiEosTubeCDiss (uStarMin uStarMax lamMin muQ γ : ℝ) : ℝ :=
  let uMin := uStarMin / 2
  let c0 := min (γ * uMin * lamMin) (muQ / 4)
  let cUp := (3 / 2 : ℝ) * max (1 / 2 : ℝ) (uStarMax / (8 * uMin ^ 2))
  c0 / (2 * cUp)

/-- Explicit discrete step-size threshold `ηMax` for hypocoercive contraction. -/
noncomputable def multiEosTubeEtaMax (uStarMin uStarMax lamMin LG LQ muQ ρ γ : ℝ) : ℝ :=
  let uMin := uStarMin / 2
  let uMax := 2 * uStarMax
  let c0 := min (γ * uMin * lamMin) (muQ / 4)
  let cDiss := multiEosTubeCDiss uStarMin uStarMax lamMin muQ γ
  let Mδ := multiEosTubeMDelta uStarMin uStarMax LG LQ
  let Cδ := uMax + uMax / (1 - ρ)
  let Ccross := uMax * Mδ * (3 / 2 + LQ ^ 2) +
    ((2 + ρ) * uMax / 4) * (LG ^ 2 + 2 + 2 * LQ ^ 2)
  let C2 := max (LG / 8 + Cδ * LQ ^ 2 / 2 + (Cδ / 2) * LG) 0 +
    γ * Ccross * (LG + 1)
  min (ρ / Mδ) (min (uStarMin / (4 * (2 + ρ) * uMax * Mδ))
    (min (1 / (2 * cDiss)) (c0 / (2 * (C2 + 1)))))

/-- Helper: unrolls 1-step hypocoercive contraction into all-horizon geometric convergence. -/
private theorem multiEosDiscreteTrajBound {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (d : Fin m → ℝ) (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    {uStarMin uStarMax LG γ uMin uMax cDiss η R : ℝ}
    (hkPos : 0 < k) (huMinPos : 0 < uMin) (hMinLe : uMin ≤ uStarMin) (hMaxGe : uStarMax ≤ uMax)
    (huStarBnd : ∀ i : Fin k, uStarMin ≤ uStar i ∧ uStar i ≤ uStarMax)
    (hOpG : ∀ v : Fin k → ℝ, eucSqNorm (Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (hγPos : 0 < γ)
    (hγCoercive : γ ^ 2 * LG ≤ uStarMin / (16 * uMax ^ 2))
    (hMainStep :
      let sys : MultiEosSystem m k := ⟨Γ, Q, d, η⟩
      ∀ s : (Fin m → ℝ) × (Fin k → ℝ),
        MultiEosInTube Γ zStar uStar uMin uMax γ R s →
        let next := multiEosStep sys s
        multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2 ≤
          (1 - η * cDiss) * multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 ∧
        0 ≤ 1 - η * cDiss ∧ 1 - η * cDiss < 1 ∧
        MultiEosInTube Γ zStar uStar uMin uMax γ R next)
    (s₀ : (Fin m → ℝ) × (Fin k → ℝ))
    (hs₀ : MultiEosInTube Γ zStar uStar uMin uMax γ R s₀) (t : ℕ) :
    let sys : MultiEosSystem m k := ⟨Γ, Q, d, η⟩
    MultiEosInTube Γ zStar uStar uMin uMax γ R (multiEosTraj sys s₀ t) ∧
    multiEosHamiltonian zStar uStar (multiEosTraj sys s₀ t).1 (multiEosTraj sys s₀ t).2 ≤
      3 * (1 - η * cDiss) ^ t * multiEosHamiltonian zStar uStar s₀.1 s₀.2 := by
  intro sys
  have hTraj : ∀ n : ℕ, MultiEosInTube Γ zStar uStar uMin uMax γ R (multiEosTraj sys s₀ n) ∧
      multiEosHypoLyapunov Γ zStar uStar γ (multiEosTraj sys s₀ n).1
          (multiEosTraj sys s₀ n).2 ≤
        (1 - η * cDiss) ^ n * multiEosHypoLyapunov Γ zStar uStar γ s₀.1 s₀.2 := by
    intro n
    induction n with
    | zero => exact ⟨hs₀, by simp [multiEosTraj]⟩
    | succ n ih =>
      have hStep := hMainStep (multiEosTraj sys s₀ n) ih.1
      refine ⟨hStep.2.2.2, ?_⟩
      change multiEosHypoLyapunov Γ zStar uStar γ
          (multiEosStep sys (multiEosTraj sys s₀ n)).1
          (multiEosStep sys (multiEosTraj sys s₀ n)).2 ≤ _
      calc multiEosHypoLyapunov Γ zStar uStar γ
              (multiEosStep sys (multiEosTraj sys s₀ n)).1
              (multiEosStep sys (multiEosTraj sys s₀ n)).2
          ≤ (1 - η * cDiss) * multiEosHypoLyapunov Γ zStar uStar γ
              (multiEosTraj sys s₀ n).1 (multiEosTraj sys s₀ n).2 := hStep.1
        _ ≤ (1 - η * cDiss) * ((1 - η * cDiss) ^ n *
              multiEosHypoLyapunov Γ zStar uStar γ s₀.1 s₀.2) :=
            mul_le_mul_of_nonneg_left ih.2 hStep.2.1
        _ = (1 - η * cDiss) ^ (n + 1) *
              multiEosHypoLyapunov Γ zStar uStar γ s₀.1 s₀.2 := by ring
  obtain ⟨hInT, hWT⟩ := hTraj t
  have hEqT := multiEosHypocoerciveEquiv Γ zStar uStar hkPos huMinPos hMinLe hMaxGe
    huStarBnd hOpG hγPos.le hγCoercive (multiEosTraj sys s₀ t).1 (multiEosTraj sys s₀ t).2
    hInT.2.1
  have hEq0 := multiEosHypocoerciveEquiv Γ zStar uStar hkPos huMinPos hMinLe hMaxGe
    huStarBnd hOpG hγPos.le hγCoercive s₀.1 s₀.2 hs₀.2.1
  have hRateNonneg : 0 ≤ (1 - η * cDiss) ^ t := pow_nonneg (hMainStep s₀ hs₀).2.1 t
  refine ⟨hInT, ?_⟩
  calc multiEosHamiltonian zStar uStar (multiEosTraj sys s₀ t).1 (multiEosTraj sys s₀ t).2
      ≤ 2 * multiEosHypoLyapunov Γ zStar uStar γ
          (multiEosTraj sys s₀ t).1 (multiEosTraj sys s₀ t).2 := by linarith only [hEqT.2.2.1]
    _ ≤ 2 * ((1 - η * cDiss) ^ t * multiEosHypoLyapunov Γ zStar uStar γ s₀.1 s₀.2) :=
        mul_le_mul_of_nonneg_left hWT (by norm_num : (0 : ℝ) ≤ 2)
    _ ≤ 2 * ((1 - η * cDiss) ^ t * ((3 / 2 : ℝ) * multiEosHamiltonian zStar uStar s₀.1 s₀.2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEq0.2.2.2 hRateNonneg)
          (by norm_num : (0 : ℝ) ≤ 2)
    _ = 3 * (1 - η * cDiss) ^ t * multiEosHamiltonian zStar uStar s₀.1 s₀.2 := by ring

/-- Helper: 1-step hypocoercive contraction and tube forward invariance under unpacked scalar bounds. -/
private theorem multiEosDiscreteMainStep {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (d : Fin m → ℝ) (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    {uStarMin uStarMax lamMin LG LQ muQ ρ γ uMin uMax c0 cUp cDiss RMax radZMax radUMax
      Mδ Cδ Ccross C2 η R : ℝ}
    (hkPos : 0 < k)
    (huStarMinPos : 0 < uStarMin) (huStarMaxPos : 0 < uStarMax)
    (huStarBnd : ∀ i : Fin k, uStarMin ≤ uStar i ∧ uStar i ≤ uStarMax)
    (hDriftEq : d = (1 / 2 : ℝ) • (Γ *ᵥ uStar))
    (hZStarEq : Γ.transpose *ᵥ zStar = Q *ᵥ uStar)
    (hRangeCoercive : ∀ dz : Fin m → ℝ, MultiEosInRange Γ dz →
      lamMin * eucSqNorm dz ≤ eucSqNorm (Γ.transpose *ᵥ dz))
    (hLGPos : 0 < LG) (hOpG : ∀ v : Fin k → ℝ, eucSqNorm (Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (hLQPos : 0 < LQ) (hOpQ : ∀ v : Fin k → ℝ, eucSqNorm (Q *ᵥ v) ≤ LQ ^ 2 * eucSqNorm v)
    (hSoftening : ∀ v : Fin k → ℝ, muQ * eucSqNorm v ≤ eucDot v (Q *ᵥ v))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγPos : 0 < γ)
    (hγCoercive : γ ^ 2 * LG ≤ uStarMin / (16 * uMax ^ 2))
    (hγDiss : γ * (LG + 2 * uMax ^ 2 * LQ ^ 2 / uMin) ≤ muQ / 2)
    (hMinDef : uMin = uStarMin / 2) (hMaxDef : uMax = 2 * uStarMax)
    (hC0Def : c0 = min (γ * uMin * lamMin) (muQ / 4))
    (hCUpDef : cUp = (3 / 2 : ℝ) * max (1 / 2 : ℝ) (uStarMax / (8 * uMin ^ 2)))
    (hcDissDef : cDiss = c0 / (2 * cUp))
    (hRMaxDef : RMax = uStarMin ^ 3 / (256 * uMax ^ 2))
    (hRadZDef : radZMax = Real.sqrt (4 * RMax))
    (hRadUDef : radUMax = Real.sqrt (16 * uMax ^ 2 * RMax / uStarMin))
    (hMδDef : Mδ = Real.sqrt LG * radZMax + LQ * radUMax + 1)
    (hCδDef : Cδ = uMax + uMax / (1 - ρ))
    (hCcrossDef : Ccross = uMax * Mδ * (3 / 2 + LQ ^ 2) +
      ((2 + ρ) * uMax / 4) * (LG ^ 2 + 2 + 2 * LQ ^ 2))
    (hC2Def : C2 = max (LG / 8 + Cδ * LQ ^ 2 / 2 + (Cδ / 2) * LG) 0 + γ * Ccross * (LG + 1))
    (hMδStrict : 0 < Mδ) (hC2Nonneg : 0 ≤ C2) (hcUpPos : 0 < cUp) (hcDissPos : 0 < cDiss)
    (hηPos : 0 < η)
    (hηRho : η ≤ ρ / Mδ) (hηU : η ≤ uStarMin / (4 * (2 + ρ) * uMax * Mδ))
    (hηHalfC : η ≤ 1 / (2 * cDiss)) (hηC2 : η ≤ c0 / (2 * (C2 + 1)))
    (hRLe : R ≤ RMax)
    (s : (Fin m → ℝ) × (Fin k → ℝ))
    (hsIn : MultiEosInTube Γ zStar uStar uMin uMax γ R s) :
    let sys : MultiEosSystem m k := ⟨Γ, Q, d, η⟩
    let next := multiEosStep sys s
    multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2 ≤
      (1 - η * cDiss) * multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 ∧
    0 ≤ 1 - η * cDiss ∧ 1 - η * cDiss < 1 ∧
    MultiEosInTube Γ zStar uStar uMin uMax γ R next := by
  intro sys next
  have huMinPos : 0 < uMin := by rw [hMinDef]; linarith only [huStarMinPos]
  have huMaxPos : 0 < uMax := by rw [hMaxDef]; linarith only [huStarMaxPos]
  have hMinLe : uMin ≤ uStarMin := by rw [hMinDef]; linarith only [huStarMinPos]
  have hMaxGe : uStarMax ≤ uMax := by rw [hMaxDef]; linarith only [huStarMaxPos]
  obtain ⟨hRange, huBnd, hWLeR⟩ := hsIn
  have hEq := multiEosHypocoerciveEquiv Γ zStar uStar hkPos huMinPos hMinLe hMaxGe
    huStarBnd hOpG hγPos.le hγCoercive s.1 s.2 huBnd
  have hVLe2R : multiEosHamiltonian zStar uStar s.1 s.2 ≤ 2 * R := by
    linarith only [hEq.2.2.1, hWLeR]
  have hU : 0 ≤ (uStarMin / (8 * uMax ^ 2)) * eucSqNorm (s.2 - uStar) :=
    mul_nonneg (div_nonneg huStarMinPos.le (by positivity)) (eucSqNormNonneg _)
  have hZSqLe : eucSqNorm (s.1 - zStar) ≤ 4 * R := by linarith only [hEq.1, hU, hVLe2R]
  have hUSqLe : eucSqNorm (s.2 - uStar) ≤ 16 * uMax ^ 2 * R / uStarMin := by
    have h1 : (uStarMin / (8 * uMax ^ 2)) * eucSqNorm (s.2 - uStar) ≤ 2 * R := by
      linarith only [hEq.1, hVLe2R, eucSqNormNonneg (s.1 - zStar)]
    have hMul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * uMax ^ 2 / uStarMin)
    have hEq1 : (8 * uMax ^ 2 / uStarMin) * ((uStarMin / (8 * uMax ^ 2)) * eucSqNorm (s.2 - uStar)) =
        eucSqNorm (s.2 - uStar) := by
      field_simp [huStarMinPos.ne', huMaxPos.ne']
    have hEq2 : (8 * uMax ^ 2 / uStarMin) * (2 * R) = 16 * uMax ^ 2 * R / uStarMin := by ring
    linarith only [hMul, hEq1, hEq2]
  have hZNorm : eucNorm (s.1 - zStar) ≤ radZMax := by
    rw [hRadZDef]
    unfold eucNorm
    exact Real.sqrt_le_sqrt (hZSqLe.trans (by linarith only [hRLe]))
  have hUNorm : eucNorm (s.2 - uStar) ≤ radUMax := by
    rw [hRadUDef]
    unfold eucNorm
    refine Real.sqrt_le_sqrt (hUSqLe.trans ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRLe (by positivity))
      huStarMinPos.le
  have hDeltaMax : ∀ i : Fin k, |multiEosDelta sys s.1 s.2 i| ≤ Mδ := by
    intro i
    let δ := multiEosDelta sys s.1 s.2
    have hDeltaEq : δ = Γ.transpose *ᵥ (s.1 - zStar) - Q *ᵥ (s.2 - uStar) := by
      ext j
      simp [δ, multiEosDelta, sys, Matrix.mulVec_sub, hZStarEq]
    have hCoord : |δ i| ≤ eucNorm δ := by
      have hSq : (δ i) ^ 2 ≤ eucSqNorm δ := by
        unfold eucSqNorm eucDot
        have hSub := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)))
          (f := fun j => δ j * δ j) (fun j _ => mul_self_nonneg (δ j)) (Finset.mem_univ i)
        linarith only [hSub, show δ i * δ i = (δ i) ^ 2 by ring]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hSq
    have hGNorm : eucNorm (Γ.transpose *ᵥ (s.1 - zStar)) ≤ Real.sqrt LG * radZMax := by
      have hSq := multiEosEucSqNormTransposeLe Γ hLGPos.le hOpG (s.1 - zStar)
      have h1 : eucNorm (Γ.transpose *ᵥ (s.1 - zStar)) ≤
          Real.sqrt LG * eucNorm (s.1 - zStar) := by
        unfold eucNorm
        have hM : LG * eucSqNorm (s.1 - zStar) =
            (Real.sqrt LG * Real.sqrt (eucSqNorm (s.1 - zStar))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hLGPos.le, Real.sq_sqrt (eucSqNormNonneg _)]
        rw [hM] at hSq
        exact Real.sqrt_le_iff.mpr
          ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hSq⟩
      exact h1.trans (mul_le_mul_of_nonneg_left hZNorm (Real.sqrt_nonneg _))
    have hQNorm : eucNorm (Q *ᵥ (s.2 - uStar)) ≤ LQ * radUMax := by
      have hSq := hOpQ (s.2 - uStar)
      have h1 : eucNorm (Q *ᵥ (s.2 - uStar)) ≤ LQ * eucNorm (s.2 - uStar) := by
        unfold eucNorm
        have hM : LQ ^ 2 * eucSqNorm (s.2 - uStar) =
            (LQ * Real.sqrt (eucSqNorm (s.2 - uStar))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (eucSqNormNonneg _)]
        rw [hM] at hSq
        exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hLQPos.le (Real.sqrt_nonneg _), hSq⟩
      exact h1.trans (mul_le_mul_of_nonneg_left hUNorm hLQPos.le)
    have hTri : eucNorm δ ≤ eucNorm (Γ.transpose *ᵥ (s.1 - zStar)) +
        eucNorm (Q *ᵥ (s.2 - uStar)) := by
      rw [hDeltaEq]
      exact eucNormSubLe _ _
    change |δ i| ≤ Mδ
    rw [hMδDef]
    linarith only [hCoord, hTri, hGNorm, hQNorm]
  have hStepRho : ∀ i : Fin k, |η * multiEosDelta sys s.1 s.2 i| ≤ ρ := by
    intro i
    rw [abs_mul, abs_of_pos hηPos]
    have h1 : η * |multiEosDelta sys s.1 s.2 i| ≤ η * Mδ :=
      mul_le_mul_of_nonneg_left (hDeltaMax i) hηPos.le
    have h3 : η * Mδ ≤ ρ := by
      have := mul_le_mul_of_nonneg_right hηRho hMδStrict.le
      rwa [div_mul_cancel₀ _ hMδStrict.ne'] at this
    exact h1.trans h3
  have hVStep := multiEosHamiltonianStepBound sys hkPos zStar uStar hDriftEq hZStarEq
    hρ0.le hρ1 hOpG hOpQ (fun i => lt_of_lt_of_le huStarMinPos (huStarBnd i).1)
    (fun i => (huStarBnd i).2.trans hMaxGe) s.1 s.2
    (fun i => lt_of_lt_of_le huMinPos (huBnd i).1) (fun i => (huBnd i).2) hStepRho
  have hCStep := multiEosCrossTermStepBound sys hkPos hηPos zStar uStar hDriftEq hZStarEq
    huMinPos hρ0.le hLGPos.le hγPos.le hMδStrict.le hOpG hOpQ s.1 s.2 huBnd
    hStepRho hDeltaMax
  have hGTransLe : eucSqNorm (Γ.transpose *ᵥ (s.1 - zStar)) ≤ LG * eucSqNorm (s.1 - zStar) :=
    multiEosEucSqNormTransposeLe Γ hLGPos.le hOpG (s.1 - zStar)
  have hSoft := hSoftening (s.2 - uStar)
  have hCoerc := hRangeCoercive (s.1 - zStar) hRange
  have hWStepLin :
      multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2 -
          multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 ≤
        -η * c0 * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) +
          η ^ 2 * C2 * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) := by
    have hWDiff : multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2 -
        multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 =
        (multiEosHamiltonian zStar uStar next.1 next.2 -
          multiEosHamiltonian zStar uStar s.1 s.2) +
        (-γ * eucDot (Γ.transpose *ᵥ (next.1 - zStar)) (next.2 - uStar) -
          (-γ * eucDot (Γ.transpose *ᵥ (s.1 - zStar)) (s.2 - uStar))) := by
      unfold multiEosHypoLyapunov; ring
    have hDissU : -(η / 2) * eucDot (s.2 - uStar) (Q *ᵥ (s.2 - uStar)) +
        γ * η * (LG / 2 + uMax ^ 2 * LQ ^ 2 / uMin) * eucSqNorm (s.2 - uStar) ≤
        -(η * (muQ / 4)) * eucSqNorm (s.2 - uStar) := by
      have h1 : -(η / 2) * eucDot (s.2 - uStar) (Q *ᵥ (s.2 - uStar)) ≤
          -(η / 2) * (muQ * eucSqNorm (s.2 - uStar)) := by
        have hM := mul_le_mul_of_nonneg_left hSoft (by positivity : (0 : ℝ) ≤ η / 2)
        linarith only [hM]
      have h2 : γ * (LG / 2 + uMax ^ 2 * LQ ^ 2 / uMin) ≤ muQ / 4 := by
        have hEq : γ * (LG + 2 * uMax ^ 2 * LQ ^ 2 / uMin) =
            2 * (γ * (LG / 2 + uMax ^ 2 * LQ ^ 2 / uMin)) := by ring
        linarith only [hγDiss, hEq]
      have h2S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hηPos.le)
        (eucSqNormNonneg (s.2 - uStar))
      linarith only [h1, h2S,
        show -(η / 2) * (muQ * eucSqNorm (s.2 - uStar)) + η * (muQ / 4) * eucSqNorm (s.2 - uStar) =
          -(η * (muQ / 4)) * eucSqNorm (s.2 - uStar) by ring,
        show η * (γ * (LG / 2 + uMax ^ 2 * LQ ^ 2 / uMin)) * eucSqNorm (s.2 - uStar) =
          γ * η * (LG / 2 + uMax ^ 2 * LQ ^ 2 / uMin) * eucSqNorm (s.2 - uStar) by ring]
    have hDissZ : -(γ * η * uMin) * eucSqNorm (Γ.transpose *ᵥ (s.1 - zStar)) ≤
        -(η * (γ * uMin * lamMin)) * eucSqNorm (s.1 - zStar) := by
      have hM := mul_le_mul_of_nonneg_left hCoerc (by positivity : (0 : ℝ) ≤ γ * η * uMin)
      linarith only [hM]
    have hQuadV : η ^ 2 * ((LG / 8 + Cδ * LQ ^ 2 / 2) * eucSqNorm (s.2 - uStar) +
        (Cδ / 2) * eucSqNorm (Γ.transpose *ᵥ (s.1 - zStar))) ≤
        η ^ 2 * max (LG / 8 + Cδ * LQ ^ 2 / 2 + (Cδ / 2) * LG) 0 *
          (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) := by
      have hCδPos : 0 ≤ Cδ := by
        rw [hCδDef]
        exact add_nonneg huMaxPos.le (div_nonneg huMaxPos.le (by linarith only [hρ1]))
      have hB1 : (LG / 8 + Cδ * LQ ^ 2 / 2) * eucSqNorm (s.2 - uStar) +
          (Cδ / 2) * eucSqNorm (Γ.transpose *ᵥ (s.1 - zStar)) ≤
          (LG / 8 + Cδ * LQ ^ 2 / 2) * eucSqNorm (s.2 - uStar) +
            (Cδ / 2) * (LG * eucSqNorm (s.1 - zStar)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hGTransLe
          (div_nonneg hCδPos (by norm_num : (0 : ℝ) ≤ 2)))
      have hM := le_max_left (LG / 8 + Cδ * LQ ^ 2 / 2 + (Cδ / 2) * LG) (0 : ℝ)
      have hB2 : (LG / 8 + Cδ * LQ ^ 2 / 2) * eucSqNorm (s.2 - uStar) +
          (Cδ / 2) * (LG * eucSqNorm (s.1 - zStar)) ≤
          max (LG / 8 + Cδ * LQ ^ 2 / 2 + (Cδ / 2) * LG) 0 *
            (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) := by
        have h1 : (Cδ / 2) * LG ≤ max (LG / 8 + Cδ * LQ ^ 2 / 2 + (Cδ / 2) * LG) 0 := by
          linarith only [hM, show (0 : ℝ) ≤ LG / 8 + Cδ * LQ ^ 2 / 2 by positivity]
        have h2 : LG / 8 + Cδ * LQ ^ 2 / 2 ≤
            max (LG / 8 + Cδ * LQ ^ 2 / 2 + (Cδ / 2) * LG) 0 := by
          linarith only [hM, show (0 : ℝ) ≤ (Cδ / 2) * LG by positivity]
        nlinarith only [h1, h2, eucSqNormNonneg (s.1 - zStar), eucSqNormNonneg (s.2 - uStar)]
      exact (mul_le_mul_of_nonneg_left (hB1.trans hB2) (sq_nonneg η)).trans_eq (mul_assoc _ _ _).symm
    have hQuadC : γ * η ^ 2 * Ccross * (eucSqNorm (Γ.transpose *ᵥ (s.1 - zStar)) +
        eucSqNorm (s.2 - uStar)) ≤
        η ^ 2 * (γ * Ccross * (LG + 1)) *
          (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) := by
      have hCcrossPos : 0 ≤ Ccross := by rw [hCcrossDef]; positivity
      have hSum : eucSqNorm (Γ.transpose *ᵥ (s.1 - zStar)) + eucSqNorm (s.2 - uStar) ≤
          (LG + 1) * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) := by
        linarith only [hGTransLe, eucSqNormNonneg (s.1 - zStar),
          mul_nonneg hLGPos.le (eucSqNormNonneg (s.2 - uStar))]
      have hM := mul_le_mul_of_nonneg_left hSum (mul_nonneg (mul_nonneg hγPos.le (sq_nonneg η))
        hCcrossPos)
      linarith only [hM, show γ * η ^ 2 * Ccross * ((LG + 1) * (eucSqNorm (s.1 - zStar) +
        eucSqNorm (s.2 - uStar))) = η ^ 2 * (γ * Ccross * (LG + 1)) *
        (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) by ring]
    have hC0Lin : -(η * (γ * uMin * lamMin)) * eucSqNorm (s.1 - zStar) +
        -(η * (muQ / 4)) * eucSqNorm (s.2 - uStar) ≤
        -η * c0 * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) := by
      have h1 : c0 ≤ γ * uMin * lamMin := by rw [hC0Def]; exact min_le_left _ _
      have h2 : c0 ≤ muQ / 4 := by rw [hC0Def]; exact min_le_right _ _
      have h1M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hηPos.le)
        (eucSqNormNonneg (s.1 - zStar))
      have h2M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hηPos.le)
        (eucSqNormNonneg (s.2 - uStar))
      linarith only [h1M, h2M,
        show -η * c0 * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) =
          -(η * c0) * eucSqNorm (s.1 - zStar) + -(η * c0) * eucSqNorm (s.2 - uStar) by ring]
    change multiEosHamiltonian zStar uStar next.1 next.2 - multiEosHamiltonian zStar uStar s.1 s.2 ≤
      -(η / 2) * eucDot (s.2 - uStar) (Q *ᵥ (s.2 - uStar)) +
        η ^ 2 * ((LG / 8 + (uMax + uMax / (1 - ρ)) * LQ ^ 2 / 2) * eucSqNorm (s.2 - uStar) +
          ((uMax + uMax / (1 - ρ)) / 2) * eucSqNorm (Γ.transpose *ᵥ (s.1 - zStar))) at hVStep
    rw [← hCδDef] at hVStep
    change -γ * eucDot (Γ.transpose *ᵥ (next.1 - zStar)) (next.2 - uStar) -
        (-γ * eucDot (Γ.transpose *ᵥ (s.1 - zStar)) (s.2 - uStar)) ≤
      -(γ * η * uMin) * eucSqNorm (Γ.transpose *ᵥ (s.1 - zStar)) +
        γ * η * (LG / 2 + uMax ^ 2 * LQ ^ 2 / uMin) * eucSqNorm (s.2 - uStar) +
        γ * η ^ 2 * (uMax * Mδ * (3 / 2 + LQ ^ 2) +
          ((2 + ρ) * uMax / 4) * (LG ^ 2 + 2 + 2 * LQ ^ 2)) *
          (eucSqNorm (Γ.transpose *ᵥ (s.1 - zStar)) + eucSqNorm (s.2 - uStar)) at hCStep
    rw [← hCcrossDef] at hCStep
    rw [hC2Def, hWDiff]
    linarith only [hVStep, hCStep, hDissU, hDissZ, hQuadV, hQuadC, hC0Lin]
  have hEtaHalf : η * (C2 + 1) ≤ c0 / 2 := by
    have hMul := mul_le_mul_of_nonneg_right hηC2 (by linarith only [hC2Nonneg] : 0 ≤ C2 + 1)
    have hEqC2 : c0 / (2 * (C2 + 1)) * (C2 + 1) = c0 / 2 := by
      field_simp [show C2 + 1 ≠ 0 by linarith only [hC2Nonneg]]
    linarith only [hMul, hEqC2]
  have hWDrop : multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2 -
      multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 ≤
      -(η * c0 / 2) * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) := by
    have hNormNonneg : 0 ≤ eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar) :=
      add_nonneg (eucSqNormNonneg _) (eucSqNormNonneg _)
    have hCoeff : -η * c0 + η ^ 2 * C2 ≤ -(η * c0 / 2) := by
      have h1 : η ^ 2 * C2 ≤ η ^ 2 * (C2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only []) (sq_nonneg η)
      have h2 : η ^ 2 * (C2 + 1) = η * (η * (C2 + 1)) := by ring
      nlinarith only [h1, h2, hEtaHalf, hηPos]
    nlinarith only [hWStepLin, hCoeff, hNormNonneg]
  have hWUpper : multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 ≤
      cUp * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) := by
    have hVHi := hEq.2.1
    have hWHi := hEq.2.2.2
    have h1 : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) (uStarMax / (8 * uMin ^ 2)) := le_max_left _ _
    have h2 : uStarMax / (8 * uMin ^ 2) ≤ max (1 / 2 : ℝ) (uStarMax / (8 * uMin ^ 2)) :=
      le_max_right _ _
    have hVMax : multiEosHamiltonian zStar uStar s.1 s.2 ≤
        max (1 / 2 : ℝ) (uStarMax / (8 * uMin ^ 2)) *
          (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) := by
      nlinarith only [hVHi, h1, h2, eucSqNormNonneg (s.1 - zStar), eucSqNormNonneg (s.2 - uStar)]
    have h3 : (3 / 2 : ℝ) * multiEosHamiltonian zStar uStar s.1 s.2 ≤
        cUp * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) := by
      rw [hCUpDef]
      linarith only [mul_le_mul_of_nonneg_left hVMax (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    linarith only [hWHi, h3]
  have hContract : multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2 ≤
      (1 - η * cDiss) * multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 := by
    have hStep : -(η * c0 / 2) * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) ≤
        -(η * cDiss) * multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 := by
      have hEqC : η * c0 / 2 = (η * cDiss) * cUp := by
        rw [hcDissDef]; field_simp [hcUpPos.ne']
      have hM := mul_le_mul_of_nonneg_left hWUpper (mul_nonneg hηPos.le hcDissPos.le)
      have hM2 : (η * c0 / 2) * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar)) =
          (η * cDiss) * (cUp * (eucSqNorm (s.1 - zStar) + eucSqNorm (s.2 - uStar))) := by
        rw [hEqC]; ring
      linarith only [hM, hM2]
    linarith only [hWDrop, hStep]
  have hRateLo : 0 ≤ 1 - η * cDiss := by
    have hM : η * cDiss ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hηHalfC hcDissPos.le
      rwa [show 1 / (2 * cDiss) * cDiss = 1 / 2 by field_simp [hcDissPos.ne']] at this
    linarith only [hM]
  have hRateHi : 1 - η * cDiss < 1 := by linarith only [mul_pos hηPos hcDissPos]
  have hNextRange : MultiEosInRange Γ (next.1 - zStar) := by
    have hStepZ : next.1 - zStar = (s.1 - zStar) - (η / 2) • (Γ *ᵥ (s.2 - uStar)) := by
      ext i; simp [next, multiEosStep, sys, hDriftEq, Matrix.mulVec_sub]; ring
    rw [hStepZ]
    exact multiEosInRangeSub Γ hRange
      (multiEosInRangeSmul Γ (η / 2) (multiEosInRangeMulVec Γ (s.2 - uStar)))
  have hNextUBnd : ∀ i : Fin k, uMin ≤ next.2 i ∧ next.2 i ≤ uMax := by
    intro i
    have hUDevSq : (s.2 i - uStar i) ^ 2 ≤ eucSqNorm (s.2 - uStar) := by
      unfold eucSqNorm eucDot
      simp only [Pi.sub_apply]
      have hSub := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)))
        (f := fun j => (s.2 j - uStar j) * (s.2 j - uStar j))
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      linarith only [hSub, show (s.2 i - uStar i) * (s.2 i - uStar i) = (s.2 i - uStar i) ^ 2 by ring]
    have hUDevMax : (s.2 i - uStar i) ^ 2 ≤ (uStarMin / 4) ^ 2 := by
      have hR : 16 * uMax ^ 2 * R / uStarMin ≤ (uStarMin / 4) ^ 2 := by
        have h1 : 16 * uMax ^ 2 * R ≤ 16 * uMax ^ 2 * RMax :=
          mul_le_mul_of_nonneg_left hRLe (by positivity)
        have h2 : 16 * uMax ^ 2 * RMax / uStarMin = uStarMin ^ 2 / 16 := by
          rw [hRMaxDef]; field_simp [huStarMinPos.ne', huMaxPos.ne']; ring
        have h3 : (uStarMin / 4) ^ 2 = uStarMin ^ 2 / 16 := by ring
        linarith only [div_le_div_of_nonneg_right h1 huStarMinPos.le, h2, h3]
      exact hUDevSq.trans (hUSqLe.trans hR)
    have hUDevAbs : |s.2 i - uStar i| ≤ uStarMin / 4 := by
      rw [← Real.sqrt_sq_eq_abs]
      have hSq := Real.sqrt_le_sqrt hUDevMax
      have hRhs : Real.sqrt ((uStarMin / 4) ^ 2) = uStarMin / 4 :=
        Real.sqrt_sq (by linarith only [huStarMinPos])
      rwa [hRhs] at hSq
    have hUStepAbs : |next.2 i - s.2 i| ≤ uStarMin / 4 := by
      have hEqStep : next.2 i - s.2 i = (2 + η * multiEosDelta sys s.1 s.2 i) *
          (η * multiEosDelta sys s.1 s.2 i) * s.2 i := by
        simp [next, multiEosStep]; ring
      rw [hEqStep, abs_mul, abs_mul]
      have h1 : |2 + η * multiEosDelta sys s.1 s.2 i| ≤ 2 + ρ :=
        (abs_add_le _ _).trans (by linarith only [hStepRho i, show |(2 : ℝ)| = 2 by norm_num])
      have h2 : |η * multiEosDelta sys s.1 s.2 i| ≤ η * Mδ := by
        rw [abs_mul, abs_of_pos hηPos]
        exact mul_le_mul_of_nonneg_left (hDeltaMax i) hηPos.le
      have h3 : |s.2 i| ≤ uMax := by
        rw [abs_of_pos (lt_of_lt_of_le huMinPos (huBnd i).1)]
        exact (huBnd i).2
      have hProd : |2 + η * multiEosDelta sys s.1 s.2 i| * |η * multiEosDelta sys s.1 s.2 i| *
          |s.2 i| ≤ (2 + ρ) * (η * Mδ) * uMax := by
        refine mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by linarith only [hρ0])) h3
          (abs_nonneg _) (mul_nonneg (by linarith only [hρ0]) (mul_nonneg hηPos.le hMδStrict.le))
      have hDen : 0 < 4 * (2 + ρ) * uMax * Mδ := by positivity
      have hFin : (2 + ρ) * (η * Mδ) * uMax ≤ uStarMin / 4 := by
        have hM := mul_le_mul_of_nonneg_right hηU hDen.le
        have hEq1 : uStarMin / (4 * (2 + ρ) * uMax * Mδ) * (4 * (2 + ρ) * uMax * Mδ) =
            uStarMin := by field_simp [hDen.ne']
        linarith only [hM, hEq1]
      exact hProd.trans hFin
    have h1 := abs_le.mp hUDevAbs
    have h2 := abs_le.mp hUStepAbs
    have huStarMinLeMax : uStarMin ≤ uStarMax :=
      (huStarBnd ⟨0, hkPos⟩).1.trans (huStarBnd ⟨0, hkPos⟩).2
    constructor
    · have hu1 := (huStarBnd i).1
      rw [hMinDef]; linarith only [h1.1, h2.1, hu1]
    · have hu2 := (huStarBnd i).2
      rw [hMaxDef]; linarith only [h1.2, h2.2, hu2, huStarMinLeMax, huStarMaxPos]
  have hNextWLeR : multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2 ≤ R := by
    have hWNonneg : 0 ≤ multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 := by
      have hVNonneg : 0 ≤ multiEosHamiltonian zStar uStar s.1 s.2 := by
        have hU2 := mul_nonneg (div_nonneg huStarMinPos.le (by positivity : (0 : ℝ) ≤ 8 * uMax ^ 2))
          (eucSqNormNonneg (s.2 - uStar))
        linarith only [hEq.1, eucSqNormNonneg (s.1 - zStar), hU2]
      linarith only [hEq.2.2.1, hVNonneg]
    calc multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2
        ≤ (1 - η * cDiss) * multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 := hContract
      _ ≤ 1 * multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 :=
          mul_le_mul_of_nonneg_right hRateHi.le hWNonneg
      _ ≤ R := by linarith only [hWLeR]
  exact ⟨hContract, hRateLo, hRateHi, hNextRange, hNextUBnd, hNextWLeR⟩

/-- Explicit closed-form constants version of `multiEosDiscreteHypocoerciveContraction`
(local fixed-point stability of the surrogate map `multiEosStep` around `(zStar, uStar)`;
`hQSymm : Q.transpose = Q` is retained as a compatibility hypothesis and is unused in the proof,
which relies only on `hSoftening` and `hOpQ`). -/
theorem multiEosDiscreteHypocoerciveContractionExplicit {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (d : Fin m → ℝ) (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    {uStarMin uStarMax lamMin LG LQ muQ ρ γ : ℝ}
    (hkPos : 0 < k)
    (huStarMinPos : 0 < uStarMin) (huStarBnd : ∀ i : Fin k, uStarMin ≤ uStar i ∧ uStar i ≤ uStarMax)
    (hDriftEq : d = (1 / 2 : ℝ) • (Γ *ᵥ uStar))
    (hZStarEq : Γ.transpose *ᵥ zStar = Q *ᵥ uStar)
    (hQSymm : Q.transpose = Q)
    (hLamPos : 0 < lamMin)
    (hRangeCoercive : ∀ dz : Fin m → ℝ, MultiEosInRange Γ dz →
      lamMin * eucSqNorm dz ≤ eucSqNorm (Γ.transpose *ᵥ dz))
    (hLGPos : 0 < LG) (hOpG : ∀ v : Fin k → ℝ, eucSqNorm (Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (hLQPos : 0 < LQ) (hOpQ : ∀ v : Fin k → ℝ, eucSqNorm (Q *ᵥ v) ≤ LQ ^ 2 * eucSqNorm v)
    (hMuQPos : 0 < muQ) (hSoftening : ∀ v : Fin k → ℝ, muQ * eucSqNorm v ≤ eucDot v (Q *ᵥ v))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγPos : 0 < γ)
    (hγCoercive : γ ^ 2 * LG ≤ uStarMin / (16 * (2 * uStarMax) ^ 2))
    (hγDiss : γ * (LG + 2 * (2 * uStarMax) ^ 2 * LQ ^ 2 / (uStarMin / 2)) ≤ muQ / 2) :
    let uMin := uStarMin / 2
    let uMax := 2 * uStarMax
    let cDiss := multiEosTubeCDiss uStarMin uStarMax lamMin muQ γ
    let ηMax := multiEosTubeEtaMax uStarMin uStarMax lamMin LG LQ muQ ρ γ
    let RMax := multiEosTubeRMax uStarMin uStarMax
    0 < cDiss ∧ 0 < ηMax ∧ 0 < RMax ∧
      ∀ η R : ℝ, 0 < η → η ≤ ηMax → 0 < R → R ≤ RMax →
        let sys : MultiEosSystem m k := ⟨Γ, Q, d, η⟩
        (∀ s : (Fin m → ℝ) × (Fin k → ℝ),
          MultiEosInTube Γ zStar uStar uMin uMax γ R s →
          let next := multiEosStep sys s
          multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2 ≤
            (1 - η * cDiss) * multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 ∧
          0 ≤ 1 - η * cDiss ∧ 1 - η * cDiss < 1 ∧
          MultiEosInTube Γ zStar uStar uMin uMax γ R next) ∧
        (∀ s₀ : (Fin m → ℝ) × (Fin k → ℝ),
          MultiEosInTube Γ zStar uStar uMin uMax γ R s₀ →
          ∀ t : ℕ,
            MultiEosInTube Γ zStar uStar uMin uMax γ R (multiEosTraj sys s₀ t) ∧
            multiEosHamiltonian zStar uStar (multiEosTraj sys s₀ t).1
                (multiEosTraj sys s₀ t).2 ≤
              3 * (1 - η * cDiss) ^ t * multiEosHamiltonian zStar uStar s₀.1 s₀.2) := by
  intro uMin uMax
  let _ := hQSymm
  have huStarMaxPos : 0 < uStarMax :=
    lt_of_lt_of_le huStarMinPos ((huStarBnd ⟨0, hkPos⟩).1.trans (huStarBnd ⟨0, hkPos⟩).2)
  have huMinPos : 0 < uMin := by dsimp only [uMin]; linarith
  have huMaxPos : 0 < uMax := by dsimp only [uMax]; linarith
  have hMinLe : uMin ≤ uStarMin := by dsimp only [uMin]; linarith
  have hMaxGe : uStarMax ≤ uMax := by dsimp only [uMax]; linarith
  let c0 : ℝ := min (γ * uMin * lamMin) (muQ / 4)
  have hc0Pos : 0 < c0 := lt_min (mul_pos (mul_pos hγPos huMinPos) hLamPos) (by linarith)
  let cUp : ℝ := (3 / 2 : ℝ) * max (1 / 2 : ℝ) (uStarMax / (8 * uMin ^ 2))
  have hcUpPos : 0 < cUp := mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  let cDiss : ℝ := c0 / (2 * cUp)
  have hcDissPos : 0 < cDiss := div_pos hc0Pos (by positivity)
  let RMax : ℝ := uStarMin ^ 3 / (256 * uMax ^ 2)
  have hRMaxPos : 0 < RMax := by positivity
  let radZMax : ℝ := Real.sqrt (4 * RMax)
  let radUMax : ℝ := Real.sqrt (16 * uMax ^ 2 * RMax / uStarMin)
  let Mδ : ℝ := Real.sqrt LG * radZMax + LQ * radUMax + 1
  have hMδPos : 0 ≤ Mδ := by
    have h1 := Real.sqrt_nonneg LG
    have h2 := Real.sqrt_nonneg (4 * RMax)
    have h3 := Real.sqrt_nonneg (16 * uMax ^ 2 * RMax / uStarMin)
    dsimp only [Mδ, radZMax, radUMax]
    nlinarith [hLQPos.le]
  let Cδ : ℝ := uMax + uMax / (1 - ρ)
  let Ccross : ℝ := uMax * Mδ * (3 / 2 + LQ ^ 2) +
    ((2 + ρ) * uMax / 4) * (LG ^ 2 + 2 + 2 * LQ ^ 2)
  let C2 : ℝ := max (LG / 8 + Cδ * LQ ^ 2 / 2 + (Cδ / 2) * LG) 0 +
    γ * Ccross * (LG + 1)
  have hC2Nonneg : 0 ≤ C2 := by
    have h1 : 0 ≤ max (LG / 8 + Cδ * LQ ^ 2 / 2 + (Cδ / 2) * LG) 0 := le_max_right _ _
    have hCcross : 0 ≤ Ccross := by
      dsimp only [Ccross]
      positivity
    have h2 : 0 ≤ γ * Ccross * (LG + 1) := by positivity
    linarith
  let ηMax : ℝ := min (ρ / Mδ) (min (uStarMin / (4 * (2 + ρ) * uMax * Mδ))
    (min (1 / (2 * cDiss)) (c0 / (2 * (C2 + 1)))))
  have hMδStrict : 0 < Mδ := by
    dsimp only [Mδ, radZMax, radUMax]
    have h1 := Real.sqrt_nonneg LG
    have h2 := Real.sqrt_nonneg (4 * RMax)
    have h3 := Real.sqrt_nonneg (16 * uMax ^ 2 * RMax / uStarMin)
    nlinarith [hLQPos.le]
  have hηMaxPos : 0 < ηMax := by
    refine lt_min (div_pos hρ0 hMδStrict) (lt_min ?_ (lt_min (div_pos one_pos (by positivity))
      (div_pos hc0Pos (by linarith))))
    have hDen : 0 < 4 * (2 + ρ) * uMax * Mδ := by positivity
    exact div_pos huStarMinPos hDen
  change 0 < cDiss ∧ 0 < ηMax ∧ 0 < RMax ∧ _
  refine ⟨hcDissPos, hηMaxPos, hRMaxPos, ?_⟩
  intro η R hηPos hηLe hRPos hRLe sys
  change R ≤ RMax at hRLe
  have hMainStep : ∀ s : (Fin m → ℝ) × (Fin k → ℝ),
      MultiEosInTube Γ zStar uStar uMin uMax γ R s →
      let next := multiEosStep sys s
      multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2 ≤
        (1 - η * cDiss) * multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 ∧
      0 ≤ 1 - η * cDiss ∧ 1 - η * cDiss < 1 ∧
      MultiEosInTube Γ zStar uStar uMin uMax γ R next := fun s hsIn =>
    multiEosDiscreteMainStep Γ Q d zStar uStar hkPos huStarMinPos huStarMaxPos huStarBnd
      hDriftEq hZStarEq hRangeCoercive hLGPos hOpG hLQPos hOpQ hSoftening hρ0 hρ1
      hγPos hγCoercive hγDiss rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hMδStrict hC2Nonneg hcUpPos hcDissPos hηPos
      (hηLe.trans (min_le_left _ _))
      (hηLe.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hηLe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (hηLe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      hRLe s hsIn
  exact ⟨hMainStep, fun s₀ hs₀ t => multiEosDiscreteTrajBound Γ Q d zStar uStar
    hkPos huMinPos hMinLe hMaxGe huStarBnd hOpG hγPos hγCoercive hMainStep s₀ hs₀ t⟩

/-- **Pillar 3a (`multiEosDiscreteHypocoerciveContraction`):**
Local exponential stability of the fixed point `(zStar, uStar)` (`d = (1/2) Γ u*`, `Γᵀ z* = Q u*`)
of the surrogate map `multiEosStep` in the local tube `MultiEosInTube` (`R ≤ RMax`). Under
quartic coercivity `hSoftening : μ_Q ‖v‖² ≤ ⟨v, Q v⟩`, `hOpQ`, and Gram coercivity `λ_min > 0`
on `range(Γ)`, with `γ > 0` satisfying the coercivity and dissipation conditions (note `hQSymm` is
retained for signature compatibility and is unused in the proof):
there exist explicit positive constants `cDiss > 0`, `ηMax > 0`, and `RMax > 0` such that for
every `0 < η ≤ ηMax` and `0 < R ≤ RMax`, along `multiEosStep` starting in `MultiEosInTube`:
1. One-step strict contraction: `W_γ(z', u') ≤ (1 - η * cDiss) * W_γ(z, u)` with `0 ≤ 1 - η * cDiss < 1`;
2. Forward invariance of `MultiEosInTube`;
3. All-horizon geometric convergence: `V(z_t, u_t) ≤ 3 * (1 - η * cDiss)^t * V(z_0, u_0)` for all `t : ℕ`. -/
@[pillar P2 construction]
theorem multiEosDiscreteHypocoerciveContraction {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (d : Fin m → ℝ) (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    {uStarMin uStarMax lamMin LG LQ muQ ρ γ : ℝ}
    (hkPos : 0 < k)
    (huStarMinPos : 0 < uStarMin) (huStarBnd : ∀ i : Fin k, uStarMin ≤ uStar i ∧ uStar i ≤ uStarMax)
    (hDriftEq : d = (1 / 2 : ℝ) • (Γ *ᵥ uStar))
    (hZStarEq : Γ.transpose *ᵥ zStar = Q *ᵥ uStar)
    (hQSymm : Q.transpose = Q)
    (hLamPos : 0 < lamMin)
    (hRangeCoercive : ∀ dz : Fin m → ℝ, MultiEosInRange Γ dz →
      lamMin * eucSqNorm dz ≤ eucSqNorm (Γ.transpose *ᵥ dz))
    (hLGPos : 0 < LG) (hOpG : ∀ v : Fin k → ℝ, eucSqNorm (Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (hLQPos : 0 < LQ) (hOpQ : ∀ v : Fin k → ℝ, eucSqNorm (Q *ᵥ v) ≤ LQ ^ 2 * eucSqNorm v)
    (hMuQPos : 0 < muQ) (hSoftening : ∀ v : Fin k → ℝ, muQ * eucSqNorm v ≤ eucDot v (Q *ᵥ v))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγPos : 0 < γ)
    (hγCoercive : γ ^ 2 * LG ≤ uStarMin / (16 * (2 * uStarMax) ^ 2))
    (hγDiss : γ * (LG + 2 * (2 * uStarMax) ^ 2 * LQ ^ 2 / (uStarMin / 2)) ≤ muQ / 2) :
    let uMin := uStarMin / 2
    let uMax := 2 * uStarMax
    ∃ cDiss ηMax RMax : ℝ, 0 < cDiss ∧ 0 < ηMax ∧ 0 < RMax ∧
      ∀ η R : ℝ, 0 < η → η ≤ ηMax → 0 < R → R ≤ RMax →
        let sys : MultiEosSystem m k := ⟨Γ, Q, d, η⟩
        (∀ s : (Fin m → ℝ) × (Fin k → ℝ),
          MultiEosInTube Γ zStar uStar uMin uMax γ R s →
          let next := multiEosStep sys s
          multiEosHypoLyapunov Γ zStar uStar γ next.1 next.2 ≤
            (1 - η * cDiss) * multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 ∧
          0 ≤ 1 - η * cDiss ∧ 1 - η * cDiss < 1 ∧
          MultiEosInTube Γ zStar uStar uMin uMax γ R next) ∧
        (∀ s₀ : (Fin m → ℝ) × (Fin k → ℝ),
          MultiEosInTube Γ zStar uStar uMin uMax γ R s₀ →
          ∀ t : ℕ,
            MultiEosInTube Γ zStar uStar uMin uMax γ R (multiEosTraj sys s₀ t) ∧
            multiEosHamiltonian zStar uStar (multiEosTraj sys s₀ t).1
                (multiEosTraj sys s₀ t).2 ≤
              3 * (1 - η * cDiss) ^ t * multiEosHamiltonian zStar uStar s₀.1 s₀.2) := by
  exact ⟨multiEosTubeCDiss uStarMin uStarMax lamMin muQ γ,
    multiEosTubeEtaMax uStarMin uStarMax lamMin LG LQ muQ ρ γ,
    multiEosTubeRMax uStarMin uStarMax,
    multiEosDiscreteHypocoerciveContractionExplicit Γ Q d zStar uStar hkPos huStarMinPos
      huStarBnd hDriftEq hZStarEq hQSymm hLamPos hRangeCoercive hLGPos hOpG hLQPos hOpQ hMuQPos
      hSoftening hρ0 hρ1 hγPos hγCoercive hγDiss⟩

/-- Helper: one-step ISS tube invariance under admissible remainders `(rem.1, rem.2)`. -/
private theorem multiEosIssStepInvariance {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (d : Fin m → ℝ) (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    {uStarMin uStarMax LG LQ ρ γ cDiss RMax Mδ radZ radU Ciss η R eps : ℝ}
    (hkPos : 0 < k)
    (huStarMinPos : 0 < uStarMin) (huStarMaxPos : 0 < uStarMax)
    (huStarBnd : ∀ i : Fin k, uStarMin ≤ uStar i ∧ uStar i ≤ uStarMax)
    (hZStarEq : Γ.transpose *ᵥ zStar = Q *ᵥ uStar)
    (hLGPos : 0 < LG) (hOpG : ∀ v : Fin k → ℝ, eucSqNorm (Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (hLQPos : 0 < LQ) (hOpQ : ∀ v : Fin k → ℝ, eucSqNorm (Q *ᵥ v) ≤ LQ ^ 2 * eucSqNorm v)
    (hρ0 : 0 < ρ)
    (hγPos : 0 < γ) (hγCoercive : γ ^ 2 * LG ≤ uStarMin / (16 * (2 * uStarMax) ^ 2))
    (hRMaxDef : RMax = uStarMin ^ 3 / (256 * (2 * uStarMax) ^ 2))
    (hMδDef : Mδ = Real.sqrt LG * Real.sqrt (4 * RMax) +
      LQ * Real.sqrt (16 * (2 * uStarMax) ^ 2 * RMax / uStarMin) + 1)
    (hRadZDef : radZ = Real.sqrt (4 * RMax))
    (hRadUDef : radU = Real.sqrt (16 * (2 * uStarMax) ^ 2 * RMax / uStarMin))
    (hCissDef : Ciss = radZ + 1 / 2 + Real.sqrt (k : ℝ) * ((2 * uStarMax) / (4 * (uStarMin / 2))) +
      γ * Real.sqrt LG * (radU + 1 + radZ))
    (hMδPos : 0 < Mδ)
    (hηPos : 0 < η)
    (hηRho : η ≤ ρ / Mδ)
    (hηU : η ≤ uStarMin / (8 * (2 + ρ) * (2 * uStarMax) * Mδ))
    (hRLe : R ≤ RMax)
    (hEps0 : 0 ≤ eps) (hIssBound : eps * Ciss ≤ cDiss * R) (hηEps : eps * η ≤ min 1 (uStarMin / 8))
    (s rem : (Fin m → ℝ) × (Fin k → ℝ))
    (hs : MultiEosInTube Γ zStar uStar (uStarMin / 2) (2 * uStarMax) γ R s)
    (hRemRange : MultiEosInRange Γ rem.1)
    (hRz : eucNorm rem.1 ≤ eps * η) (hRu : eucNorm rem.2 ≤ eps * η)
    (hBaseStep :
      let sys : MultiEosSystem m k := ⟨Γ, Q, d, η⟩
      let base := multiEosStep sys s
      multiEosHypoLyapunov Γ zStar uStar γ base.1 base.2 ≤
        (1 - η * cDiss) * multiEosHypoLyapunov Γ zStar uStar γ s.1 s.2 ∧
      0 ≤ 1 - η * cDiss ∧
      MultiEosInTube Γ zStar uStar (uStarMin / 2) (2 * uStarMax) γ R base) :
    let sys : MultiEosSystem m k := ⟨Γ, Q, d, η⟩
    let base := multiEosStep sys s
    MultiEosInTube Γ zStar uStar (uStarMin / 2) (2 * uStarMax) γ R (base.1 + rem.1, base.2 + rem.2) := by
  intro sys base
  let uMin := uStarMin / 2
  let uMax := 2 * uStarMax
  have huMinPos : 0 < uMin := by dsimp only [uMin]; linarith only [huStarMinPos]
  have huMaxPos : 0 < uMax := by dsimp only [uMax]; linarith only [huStarMaxPos]
  have hMinLe : uMin ≤ uStarMin := by dsimp only [uMin]; linarith only [huStarMinPos]
  have hMaxGe : uStarMax ≤ uMax := by dsimp only [uMax]; linarith only [huStarMaxPos]
  have hBaseIn := hBaseStep.2.2
  have hEq := multiEosHypocoerciveEquiv Γ zStar uStar hkPos huMinPos hMinLe hMaxGe
    huStarBnd hOpG hγPos.le hγCoercive base.1 base.2 hBaseIn.2.1
  have hBaseVLe : multiEosHamiltonian zStar uStar base.1 base.2 ≤ 2 * R := by
    linarith only [hEq.2.2.1, hBaseIn.2.2]
  have hBaseZSq : eucSqNorm (base.1 - zStar) ≤ 4 * RMax := by
    have h1 : (1 / 2 : ℝ) * eucSqNorm (base.1 - zStar) ≤ 2 * R := by
      linarith only [hEq.1, hBaseVLe,
        mul_nonneg (div_nonneg huStarMinPos.le (by positivity : (0 : ℝ) ≤ 8 * uMax ^ 2))
          (eucSqNormNonneg (base.2 - uStar))]
    linarith only [h1, hRLe]
  have hBaseUSq : eucSqNorm (base.2 - uStar) ≤ 16 * uMax ^ 2 * RMax / uStarMin := by
    have h1 : (uStarMin / (8 * uMax ^ 2)) * eucSqNorm (base.2 - uStar) ≤ 2 * R := by
      linarith only [hEq.1, hBaseVLe, eucSqNormNonneg (base.1 - zStar)]
    have hMul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * uMax ^ 2 / uStarMin)
    have hEq1 : (8 * uMax ^ 2 / uStarMin) * ((uStarMin / (8 * uMax ^ 2)) *
        eucSqNorm (base.2 - uStar)) = eucSqNorm (base.2 - uStar) := by
      field_simp [huStarMinPos.ne', huMaxPos.ne']
    have hEq2 : (8 * uMax ^ 2 / uStarMin) * (2 * R) = 16 * uMax ^ 2 * R / uStarMin := by ring
    have hR : 16 * uMax ^ 2 * R / uStarMin ≤ 16 * uMax ^ 2 * RMax / uStarMin :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRLe (by positivity)) huStarMinPos.le
    linarith only [hMul, hEq1, hEq2, hR]
  have hBaseRadZ : eucNorm (base.1 - zStar) ≤ radZ := by
    rw [hRadZDef]; unfold eucNorm; exact Real.sqrt_le_sqrt hBaseZSq
  have hBaseRadU : eucNorm (base.2 - uStar) ≤ radU := by
    rw [hRadUDef]; unfold eucNorm; exact Real.sqrt_le_sqrt hBaseUSq
  have hPertUBnd : ∀ i : Fin k, uMin ≤ (base.2 + rem.2) i ∧ (base.2 + rem.2) i ≤ uMax := by
    intro i
    have hsEq := multiEosHypocoerciveEquiv Γ zStar uStar hkPos huMinPos hMinLe hMaxGe
      huStarBnd hOpG hγPos.le hγCoercive s.1 s.2 hs.2.1
    have hsUSq : eucSqNorm (s.2 - uStar) ≤ 16 * uMax ^ 2 * R / uStarMin := by
      have h1 : (uStarMin / (8 * uMax ^ 2)) * eucSqNorm (s.2 - uStar) ≤ 2 * R := by
        linarith only [hsEq.1, hsEq.2.2.1, hs.2.2, eucSqNormNonneg (s.1 - zStar)]
      have hMul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * uMax ^ 2 / uStarMin)
      have hEq1 : (8 * uMax ^ 2 / uStarMin) * ((uStarMin / (8 * uMax ^ 2)) *
          eucSqNorm (s.2 - uStar)) = eucSqNorm (s.2 - uStar) := by
        field_simp [huStarMinPos.ne', huMaxPos.ne']
      have hEq2 : (8 * uMax ^ 2 / uStarMin) * (2 * R) = 16 * uMax ^ 2 * R / uStarMin := by ring
      linarith only [hMul, hEq1, hEq2]
    have hUDevSq : (s.2 i - uStar i) ^ 2 ≤ eucSqNorm (s.2 - uStar) := by
      unfold eucSqNorm eucDot
      simp only [Pi.sub_apply]
      have hSub := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)))
        (f := fun j => (s.2 - uStar) j * (s.2 - uStar) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      simp only [Pi.sub_apply] at hSub
      linarith only [hSub, show (s.2 i - uStar i) * (s.2 i - uStar i) = (s.2 i - uStar i) ^ 2 by ring]
    have hUDevAbs : |s.2 i - uStar i| ≤ uStarMin / 4 := by
      have hR : 16 * uMax ^ 2 * R / uStarMin ≤ (uStarMin / 4) ^ 2 := by
        have h1 : 16 * uMax ^ 2 * R ≤ 16 * uMax ^ 2 * RMax :=
          mul_le_mul_of_nonneg_left hRLe (by positivity)
        have h2 : 16 * uMax ^ 2 * RMax = uStarMin ^ 3 / 16 := by
          rw [hRMaxDef]; dsimp only [uMax]
          field_simp [huStarMaxPos.ne']; ring
        have h3 : (16 * uMax ^ 2 * R) / uStarMin ≤ (uStarMin ^ 3 / 16) / uStarMin :=
          div_le_div_of_nonneg_right (by linarith only [h1, h2]) huStarMinPos.le
        have hEqR : (uStarMin ^ 3 / 16) / uStarMin = (uStarMin / 4) ^ 2 := by
          field_simp [huStarMinPos.ne']; ring
        linarith only [h3, hEqR]
      rw [← Real.sqrt_sq_eq_abs]
      have hSqLe := Real.sqrt_le_sqrt (hUDevSq.trans (hsUSq.trans hR))
      have hRhs : Real.sqrt ((uStarMin / 4) ^ 2) = uStarMin / 4 := Real.sqrt_sq (by linarith only [huStarMinPos])
      rwa [hRhs] at hSqLe
    have hRuCoord : |rem.2 i| ≤ uStarMin / 8 := by
      have h1 : |rem.2 i| ≤ eucNorm rem.2 := by
        have hSq : (rem.2 i) ^ 2 ≤ eucSqNorm rem.2 := by
          unfold eucSqNorm eucDot
          have hSub := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)))
            (f := fun j => rem.2 j * rem.2 j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
          linarith only [hSub, show rem.2 i * rem.2 i = (rem.2 i) ^ 2 by ring]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hSq
      exact h1.trans (hRu.trans (hηEps.trans (min_le_right _ _)))
    have hBaseStepAbs : |base.2 i - s.2 i| ≤ uStarMin / 8 := by
      have hsZSq : eucSqNorm (s.1 - zStar) ≤ 4 * RMax := by
        have h1 : (1 / 2 : ℝ) * eucSqNorm (s.1 - zStar) ≤ 2 * R := by
          linarith only [hsEq.1, hsEq.2.2.1, hs.2.2,
            mul_nonneg (div_nonneg huStarMinPos.le (by positivity : (0 : ℝ) ≤ 8 * uMax ^ 2))
              (eucSqNormNonneg (s.2 - uStar))]
        linarith only [h1, hRLe]
      have hDeltaBnd : |multiEosDelta sys s.1 s.2 i| ≤ Mδ := by
        let δ := multiEosDelta sys s.1 s.2
        have hDeltaEq : δ = Γ.transpose *ᵥ (s.1 - zStar) - Q *ᵥ (s.2 - uStar) := by
          ext j; simp [δ, multiEosDelta, sys, Matrix.mulVec_sub, hZStarEq]
        have hCoord : |δ i| ≤ eucNorm δ := by
          have hSq : (δ i) ^ 2 ≤ eucSqNorm δ := by
            unfold eucSqNorm eucDot
            have hSub := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)))
              (f := fun j => δ j * δ j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
            linarith only [hSub, show δ i * δ i = (δ i) ^ 2 by ring]
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hSq
        have hGZ : eucNorm (Γ.transpose *ᵥ (s.1 - zStar)) ≤
            Real.sqrt LG * Real.sqrt (4 * RMax) := by
          have hSq := multiEosEucSqNormTransposeLe Γ hLGPos.le hOpG (s.1 - zStar)
          unfold eucNorm
          have h1 : Real.sqrt (eucSqNorm (Γ.transpose *ᵥ (s.1 - zStar))) ≤
              Real.sqrt (LG * eucSqNorm (s.1 - zStar)) := Real.sqrt_le_sqrt hSq
          rw [Real.sqrt_mul hLGPos.le] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsZSq) (Real.sqrt_nonneg _))
        have hQU : eucNorm (Q *ᵥ (s.2 - uStar)) ≤
            LQ * Real.sqrt (16 * uMax ^ 2 * RMax / uStarMin) := by
          have hSq := hOpQ (s.2 - uStar)
          unfold eucNorm
          have h1 : Real.sqrt (eucSqNorm (Q *ᵥ (s.2 - uStar))) ≤
              Real.sqrt (LQ ^ 2 * eucSqNorm (s.2 - uStar)) := Real.sqrt_le_sqrt hSq
          rw [Real.sqrt_mul (sq_nonneg LQ), Real.sqrt_sq hLQPos.le] at h1
          have hR : 16 * uMax ^ 2 * R / uStarMin ≤ 16 * uMax ^ 2 * RMax / uStarMin :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRLe (by positivity))
              huStarMinPos.le
          exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsUSq.trans hR)) hLQPos.le)
        have hTri : eucNorm δ ≤ eucNorm (Γ.transpose *ᵥ (s.1 - zStar)) +
            eucNorm (Q *ᵥ (s.2 - uStar)) := by rw [hDeltaEq]; exact eucNormSubLe _ _
        change |δ i| ≤ Mδ
        rw [hMδDef]
        dsimp only [uMax] at hQU
        linarith only [hCoord, hTri, hGZ, hQU]
      have hEtaDelta : |η * multiEosDelta sys s.1 s.2 i| ≤ ρ := by
        rw [abs_mul, abs_of_pos hηPos]
        have h1 : η * |multiEosDelta sys s.1 s.2 i| ≤ η * Mδ :=
          mul_le_mul_of_nonneg_left hDeltaBnd hηPos.le
        have h3 : η * Mδ ≤ ρ := by
          have := mul_le_mul_of_nonneg_right hηRho hMδPos.le
          rwa [div_mul_cancel₀ _ hMδPos.ne'] at this
        exact h1.trans h3
      have hEqStep : base.2 i - s.2 i = (2 + η * multiEosDelta sys s.1 s.2 i) *
          (η * multiEosDelta sys s.1 s.2 i) * s.2 i := by
        simp [base, multiEosStep]; ring
      rw [hEqStep, abs_mul, abs_mul]
      have h1 : |2 + η * multiEosDelta sys s.1 s.2 i| ≤ 2 + ρ :=
        (abs_add_le _ _).trans (by linarith only [hEtaDelta, show |(2 : ℝ)| = 2 by norm_num])
      have h2 : |η * multiEosDelta sys s.1 s.2 i| ≤ η * Mδ := by
        rw [abs_mul, abs_of_pos hηPos]
        exact mul_le_mul_of_nonneg_left hDeltaBnd hηPos.le
      have h3 : |s.2 i| ≤ uMax := by
        rw [abs_of_pos (lt_of_lt_of_le huMinPos (hs.2.1 i).1)]
        exact (hs.2.1 i).2
      have hProd : |2 + η * multiEosDelta sys s.1 s.2 i| * |η * multiEosDelta sys s.1 s.2 i| *
          |s.2 i| ≤ (2 + ρ) * (η * Mδ) * uMax :=
        mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by linarith only [hρ0])) h3
          (abs_nonneg _) (mul_nonneg (by linarith only [hρ0]) (mul_nonneg hηPos.le hMδPos.le))
      have hDen : 0 < 8 * (2 + ρ) * uMax * Mδ := by positivity
      have hFin : (2 + ρ) * (η * Mδ) * uMax ≤ uStarMin / 8 := by
        have hM := mul_le_mul_of_nonneg_right hηU hDen.le
        have hEqD : uStarMin / (8 * (2 + ρ) * uMax * Mδ) * (8 * (2 + ρ) * uMax * Mδ) =
            uStarMin := by field_simp [hDen.ne']
        dsimp only [uMax] at hM hEqD
        linarith only [hM, hEqD]
      exact hProd.trans hFin
    have h1 := abs_le.mp hUDevAbs
    have h2 := abs_le.mp hBaseStepAbs
    have h3 := abs_le.mp hRuCoord
    have huStarMinLeMax : uStarMin ≤ uStarMax :=
      (huStarBnd ⟨0, hkPos⟩).1.trans (huStarBnd ⟨0, hkPos⟩).2
    constructor
    · have huI1 := (huStarBnd i).1
      simp only [Pi.add_apply]; dsimp only [uMin]; linarith only [h1.1, h2.1, h3.1, huI1]
    · have huI2 := (huStarBnd i).2
      simp only [Pi.add_apply]; dsimp only [uMax]
      linarith only [h1.2, h2.2, h3.2, huI2, huStarMinLeMax, huStarMaxPos]
  have hNextRange : MultiEosInRange Γ ((base.1 + rem.1) - zStar) := by
    have hEqR : base.1 + rem.1 - zStar = (base.1 - zStar) + rem.1 := by ext i; simp; ring
    rw [hEqR]
    exact multiEosInRangeAdd Γ hBaseIn.1 hRemRange
  have hRemLyap := multiEosLyapunovRemBound Γ zStar uStar hkPos huMinPos
    (fun i => hMinLe.trans (huStarBnd i).1) (fun i => (huStarBnd i).2) hMaxGe
    hLGPos.le hOpG hγPos.le base.1 base.2 rem.1 rem.2 hBaseIn.2.1 hPertUBnd
    hBaseRadZ hBaseRadU hEps0 hηPos.le hRz hRu (hηEps.trans (min_le_left _ _))
  have hNextWLeR : multiEosHypoLyapunov Γ zStar uStar γ (base.1 + rem.1) (base.2 + rem.2) ≤ R := by
    have hWContract : multiEosHypoLyapunov Γ zStar uStar γ base.1 base.2 ≤
        (1 - η * cDiss) * R :=
      hBaseStep.1.trans (mul_le_mul_of_nonneg_left hs.2.2 hBaseStep.2.1)
    have hRemLin : η * eps * Ciss ≤ η * cDiss * R := by
      nlinarith only [hηPos, hIssBound]
    have hCissEq : radZ + 1 / 2 + Real.sqrt (k : ℝ) * (uMax / (4 * uMin)) +
        γ * Real.sqrt LG * (radU + 1 + radZ) = Ciss := hCissDef.symm
    change multiEosHypoLyapunov Γ zStar uStar γ (base.1 + rem.1) (base.2 + rem.2) -
        multiEosHypoLyapunov Γ zStar uStar γ base.1 base.2 ≤
        η * eps * (radZ + 1 / 2 + Real.sqrt (k : ℝ) * (uMax / (4 * uMin)) +
          γ * Real.sqrt LG * (radU + 1 + radZ)) at hRemLyap
    rw [hCissEq] at hRemLyap
    linarith only [hWContract, hRemLin, hRemLyap]
  exact ⟨hNextRange, hPertUBnd, hNextWLeR⟩

/-- **Pillar 3b (`multiEosIssStabilityTubeViability`):**
Local ISS stability of the fixed point `(zStar, uStar)` of `multiEosPerturbedStep`: under bounded
nonlinear step remainders `(rz, ru)` within the explicit ISS envelope (`eps * Ciss ≤ cDiss * R`
and `rz ∈ range(Γ)`), `MultiEosInTube` is a `Dao.Core.Kernel.Fixpoint.ViabilityCert` and certifies
eternal `ViabilityKernel` for the disturbed process on `ℝ^m × ℝ^k` (note `hQSymm` is retained for
signature compatibility and is unused in the proof). -/
@[pillar P2 construction, refines Dao.Core.Kernel.Fixpoint.kernelIffCert]
theorem multiEosIssStabilityTubeViability {m k : ℕ} (Γ : Matrix (Fin m) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (d : Fin m → ℝ) (zStar : Fin m → ℝ) (uStar : Fin k → ℝ)
    {uStarMin uStarMax lamMin LG LQ muQ ρ γ : ℝ}
    (hkPos : 0 < k)
    (huStarMinPos : 0 < uStarMin) (huStarBnd : ∀ i : Fin k, uStarMin ≤ uStar i ∧ uStar i ≤ uStarMax)
    (hDriftEq : d = (1 / 2 : ℝ) • (Γ *ᵥ uStar))
    (hZStarEq : Γ.transpose *ᵥ zStar = Q *ᵥ uStar)
    (hQSymm : Q.transpose = Q)
    (hLamPos : 0 < lamMin)
    (hRangeCoercive : ∀ dz : Fin m → ℝ, MultiEosInRange Γ dz →
      lamMin * eucSqNorm dz ≤ eucSqNorm (Γ.transpose *ᵥ dz))
    (hLGPos : 0 < LG) (hOpG : ∀ v : Fin k → ℝ, eucSqNorm (Γ *ᵥ v) ≤ LG * eucSqNorm v)
    (hLQPos : 0 < LQ) (hOpQ : ∀ v : Fin k → ℝ, eucSqNorm (Q *ᵥ v) ≤ LQ ^ 2 * eucSqNorm v)
    (hMuQPos : 0 < muQ) (hSoftening : ∀ v : Fin k → ℝ, muQ * eucSqNorm v ≤ eucDot v (Q *ᵥ v))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγPos : 0 < γ)
    (hγCoercive : γ ^ 2 * LG ≤ uStarMin / (16 * (2 * uStarMax) ^ 2))
    (hγDiss : γ * (LG + 2 * (2 * uStarMax) ^ 2 * LQ ^ 2 / (uStarMin / 2)) ≤ muQ / 2) :
    let uMin := uStarMin / 2
    let uMax := 2 * uStarMax
    ∃ cDiss ηMax RMax Ciss : ℝ, 0 < cDiss ∧ 0 < ηMax ∧ 0 < RMax ∧ 0 < Ciss ∧
      ∀ η R eps : ℝ, 0 < η → η ≤ ηMax → 0 < R → R ≤ RMax → 0 ≤ eps →
        eps * Ciss ≤ cDiss * R → eps * η ≤ min 1 (uStarMin / 8) →
        let sys : MultiEosSystem m k := ⟨Γ, Q, d, η⟩
        let adm : ((Fin m → ℝ) × (Fin k → ℝ)) → Prop :=
          fun rem => MultiEosInRange Γ rem.1 ∧ eucNorm rem.1 ≤ eps * η ∧ eucNorm rem.2 ≤ eps * η
        let P := disturbedProcess (multiEosPerturbedStep sys) adm
        let guard : ((Fin m → ℝ) × (Fin k → ℝ)) → Prop :=
          fun s => ∀ i : Fin k, uMin ≤ s.2 i ∧ s.2 i ≤ uMax
        ViabilityCert P guard (MultiEosInTube Γ zStar uStar uMin uMax γ R) ∧
        ∀ s₀ : (Fin m → ℝ) × (Fin k → ℝ),
          MultiEosInTube Γ zStar uStar uMin uMax γ R s₀ →
          ViabilityKernel P guard s₀ := by
  intro uMin uMax
  let cDiss := multiEosTubeCDiss uStarMin uStarMax lamMin muQ γ
  let ηMax := multiEosTubeEtaMax uStarMin uStarMax lamMin LG LQ muQ ρ γ
  let RMax := multiEosTubeRMax uStarMin uStarMax
  let Mδ := multiEosTubeMDelta uStarMin uStarMax LG LQ
  obtain ⟨hcDissPos, hηMaxPos, hRMaxPos, hBase⟩ :=
    multiEosDiscreteHypocoerciveContractionExplicit Γ Q d zStar uStar hkPos huStarMinPos
      huStarBnd hDriftEq hZStarEq hQSymm hLamPos hRangeCoercive hLGPos hOpG hLQPos hOpQ hMuQPos
      hSoftening hρ0 hρ1 hγPos hγCoercive hγDiss
  have huStarMaxPos : 0 < uStarMax :=
    lt_of_lt_of_le huStarMinPos ((huStarBnd ⟨0, hkPos⟩).1.trans (huStarBnd ⟨0, hkPos⟩).2)
  have huMinPos : 0 < uMin := by dsimp only [uMin]; linarith
  have huMaxPos : 0 < uMax := by dsimp only [uMax]; linarith
  have hMinLe : uMin ≤ uStarMin := by dsimp only [uMin]; linarith
  have hMaxGe : uStarMax ≤ uMax := by dsimp only [uMax]; linarith
  let radZ : ℝ := Real.sqrt (4 * RMax)
  let radU : ℝ := Real.sqrt (16 * uMax ^ 2 * RMax / uStarMin)
  let Ciss : ℝ := radZ + 1 / 2 + Real.sqrt (k : ℝ) * (uMax / (4 * uMin)) +
    γ * Real.sqrt LG * (radU + 1 + radZ)
  have hCissPos : 0 < Ciss := by
    have h1 : 0 ≤ radZ := Real.sqrt_nonneg _
    have h2 : 0 ≤ radU := Real.sqrt_nonneg _
    have h3 : 0 ≤ Real.sqrt (k : ℝ) * (uMax / (4 * uMin)) := by positivity
    have h4 : 0 ≤ γ * Real.sqrt LG * (radU + 1 + radZ) := by positivity
    dsimp only [Ciss]
    linarith
  have hMδPos : 0 < Mδ := by
    have h1 := Real.sqrt_nonneg LG
    have h2 := Real.sqrt_nonneg (4 * RMax)
    have h3 := Real.sqrt_nonneg (16 * uMax ^ 2 * RMax / uStarMin)
    dsimp only [Mδ, multiEosTubeMDelta]
    nlinarith [hLQPos.le]
  let ηMax' : ℝ := min ηMax (uStarMin / (8 * (2 + ρ) * uMax * Mδ))
  have hηMax'Pos : 0 < ηMax' := lt_min hηMaxPos (div_pos huStarMinPos (by positivity))
  refine ⟨cDiss, ηMax', RMax, Ciss, hcDissPos, hηMax'Pos, hRMaxPos, hCissPos, ?_⟩
  intro η R eps hηPos hηLe hRPos hRLe hEps0 hIssBound hηEps sys adm P guard
  have hηBase : η ≤ ηMax := hηLe.trans (min_le_left _ _)
  have hηRho : η ≤ ρ / Mδ := hηBase.trans (min_le_left _ _)
  have hηU : η ≤ uStarMin / (8 * (2 + ρ) * uMax * Mδ) := hηLe.trans (min_le_right _ _)
  have hCert : ViabilityCert P guard (MultiEosInTube Γ zStar uStar uMin uMax γ R) := by
    refine ⟨fun s hs => hs.2.1, fun s rem t hStep hs => ?_⟩
    simp only [P, disturbedProcess] at hStep
    obtain ⟨hAdm, rfl⟩ := hStep
    obtain ⟨hRemRange, hRz, hRu⟩ := hAdm
    have hBaseStep := (hBase η R hηPos hηBase hRPos hRLe).1 s hs
    exact multiEosIssStepInvariance Γ Q d zStar uStar hkPos huStarMinPos huStarMaxPos
      huStarBnd hZStarEq hLGPos hOpG hLQPos hOpQ hρ0 hγPos hγCoercive
      rfl rfl rfl rfl rfl hMδPos hηPos hηRho hηU hRLe hEps0 hIssBound hηEps
      s rem hs hRemRange hRz hRu ⟨hBaseStep.1, hBaseStep.2.1, hBaseStep.2.2.2⟩
  exact ⟨hCert, fun s₀ hs₀ => hCert.kernel hs₀⟩

/-! ## Section 5 (Pillar 4): Multi-Mode Cross-Coupling Hardening Escape Wall (`k = 2, m = 2`) -/

/-- Exact energy balance along the invariant diagonal manifold `(z, z), (u, u)` for
`Γ = 1`, `Q = !![q, -c; -c, q]`, `u* = (u*, u*)`, `z* = ((q - c) u*, (q - c) u*)`:
`V(next) - V(s) = η (c - q) Δu² + (η² / 4) Δu² + (1/2) u (η Δδ)² + u* (η Δδ - log(1 + η Δδ))`. -/
theorem multiEosCrossModeDiagStepIdentity (q c uStarVal η z u : ℝ)
    (huStarPos : 0 < uStarVal) (huPos : 0 < u)
    (hStepPos : 0 < 1 + η * (z - (q - c) * u)) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![q, -c; -c, q]
    let uStar : Fin 2 → ℝ := fun _ => uStarVal
    let zStar : Fin 2 → ℝ := fun _ => (q - c) * uStarVal
    let d : Fin 2 → ℝ := fun _ => uStarVal / 2
    let sys : MultiEosSystem 2 2 := ⟨1, Q, d, η⟩
    let s : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ => z, fun _ => u)
    let next := multiEosStep sys s
    let Δz := z - (q - c) * uStarVal
    let Δu := u - uStarVal
    let Δδ := Δz + (c - q) * Δu
    next = (fun _ => z - (η / 2) * Δu, fun _ => (1 + η * Δδ) ^ 2 * u) ∧
    multiEosHamiltonian zStar uStar next.1 next.2 -
        multiEosHamiltonian zStar uStar s.1 s.2 =
      η * (c - q) * Δu ^ 2 + (η ^ 2 / 4) * Δu ^ 2 + (1 / 2 : ℝ) * u * (η * Δδ) ^ 2 +
        uStarVal * (η * Δδ - Real.log (1 + η * Δδ)) := by
  intro Q uStar zStar d sys s next Δz Δu Δδ
  have hQMul : Q *ᵥ s.2 = fun _ => (q - c) * u := by
    ext i; fin_cases i <;> simp [Q, s, Matrix.mulVec, dotProduct] <;> ring
  have hDelta : multiEosDelta sys s.1 s.2 = fun _ => Δδ := by
    ext i
    simp [multiEosDelta, sys, s, hQMul, Δδ, Δz, Δu]
    ring
  have hNext : next = (fun _ => z - (η / 2) * Δu, fun _ => (1 + η * Δδ) ^ 2 * u) := by
    ext i <;> simp [next, multiEosStep, sys, s, d, hDelta, Δu]; ring
  refine ⟨hNext, ?_⟩
  have h1Step : 1 + η * Δδ = 1 + η * (z - (q - c) * u) := by
    dsimp only [Δδ, Δz, Δu]; ring
  have hStepLog : 0 < 1 + η * Δδ := by rwa [h1Step]
  have hDiffSlow : (1 / 2 : ℝ) * eucSqNorm (next.1 - zStar) -
      (1 / 2 : ℝ) * eucSqNorm (s.1 - zStar) =
      -η * Δz * Δu + (η ^ 2 / 4) * Δu ^ 2 := by
    rw [hNext]
    unfold eucSqNorm eucDot
    simp [zStar, s, Δz, Δu]
    ring
  have hBregStep : multiEosBregman uStarVal ((1 + η * Δδ) ^ 2 * u) - multiEosBregman uStarVal u =
      (2 * η * Δδ + (η * Δδ) ^ 2) * u - 2 * uStarVal * Real.log (1 + η * Δδ) := by
    have hMul : ((1 + η * Δδ) ^ 2 * u) / uStarVal = (1 + η * Δδ) ^ 2 * (u / uStarVal) := by ring
    have hLog : Real.log (((1 + η * Δδ) ^ 2 * u) / uStarVal) =
        2 * Real.log (1 + η * Δδ) + Real.log (u / uStarVal) := by
      rw [hMul, Real.log_mul (sq_pos_of_pos hStepLog).ne' (div_pos huPos huStarPos).ne',
        Real.log_pow]
      push_cast
      ring
    unfold multiEosBregman
    rw [hLog]
    ring
  have hDiffFast : (1 / 4 : ℝ) * (∑ i : Fin 2, multiEosBregman (uStar i) (next.2 i) -
      ∑ i : Fin 2, multiEosBregman (uStar i) (s.2 i)) =
      η * Δδ * Δu + (1 / 2 : ℝ) * u * (η * Δδ) ^ 2 +
        uStarVal * (η * Δδ - Real.log (1 + η * Δδ)) := by
    rw [hNext]
    simp only [Fin.sum_univ_two, uStar, s]
    have hE : (1 / 4 : ℝ) * (multiEosBregman uStarVal ((1 + η * Δδ) ^ 2 * u) +
        multiEosBregman uStarVal ((1 + η * Δδ) ^ 2 * u) -
        (multiEosBregman uStarVal u + multiEosBregman uStarVal u)) =
        (1 / 2 : ℝ) * (multiEosBregman uStarVal ((1 + η * Δδ) ^ 2 * u) -
          multiEosBregman uStarVal u) := by ring
    rw [hE, hBregStep]
    dsimp only [Δu]
    ring
  unfold multiEosHamiltonian
  linarith [hDiffSlow, hDiffFast, show -η * Δz * Δu + η * Δδ * Δu = η * (c - q) * Δu ^ 2 by
    dsimp only [Δδ]; ring]

/-- Global elementary lower bound on scalar Bregman divergence for all `u > 0, u* > 0`:
`multiEosBregman u* u ≥ u* * (sqrt(u / u*) - 1)²`. -/
theorem multiEosBregmanGeSqrtSq {uStar u : ℝ} (huStarPos : 0 < uStar) (huPos : 0 < u) :
    uStar * (Real.sqrt (u / uStar) - 1) ^ 2 ≤ multiEosBregman uStar u := by
  let x := Real.sqrt (u / uStar)
  have hxPos : 0 < x := Real.sqrt_pos.mpr (div_pos huPos huStarPos)
  have hxSq : x ^ 2 = u / uStar := Real.sq_sqrt (div_pos huPos huStarPos).le
  have hLog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxPos
  have hLog2 : Real.log (u / uStar) ≤ 2 * (x - 1) := by
    have hEq : u / uStar = x ^ 2 := hxSq.symm
    rw [hEq, Real.log_pow]
    push_cast
    linarith
  have hBreg : multiEosBregman uStar u = uStar * (x ^ 2 - 1 - Real.log (u / uStar)) := by
    unfold multiEosBregman
    have : u = uStar * x ^ 2 := by rw [hxSq]; field_simp [huStarPos.ne']
    rw [this]
    ring
  rw [hBreg]
  refine mul_le_mul_of_nonneg_left ?_ huStarPos.le
  linarith

/-- Helper: per-step Lyapunov gain lower bound along the invariant diagonal manifold. -/
private theorem multiEosCrossModeDiagStepGain (q c uStarVal η zT uT uMinR V0 MCoeff alphaStep epsStep : ℝ)
    (hCross : q < c) (huStarPos : 0 < uStarVal)
    (huMinT : uMinR ≤ uT)
    (hStepPos : 0 < 1 + η * (zT - (q - c) * uT))
    (hηPos : 0 < η) (hAlphaPos : 0 < alphaStep) (hAlphaLe1 : alphaStep ≤ η / (4 * (c - q)))
    (hAlphaLe2 : alphaStep ≤ uMinR * η ^ 2 / 4) (hMCoeffPos : 0 < MCoeff)
    (h1MC : 1 ≤ MCoeff) (h2MC : uStarVal / (4 * uMinR ^ 2) ≤ MCoeff)
    (hEpsDef : epsStep = min alphaStep (η * (c - q) / 2) * (V0 / MCoeff))
    (hV0LeVT : V0 ≤ (zT - (q - c) * uStarVal) ^ 2 + (1 / 2 : ℝ) * multiEosBregman uStarVal uT)
    (hQuad2 : multiEosBregman uStarVal uT ≤ (uStarVal / (2 * uMinR ^ 2)) * (uT - uStarVal) ^ 2) :
    let Δz := zT - (q - c) * uStarVal
    let Δu := uT - uStarVal
    let Δδ := Δz + (c - q) * Δu
    epsStep ≤ η * (c - q) * Δu ^ 2 + (η ^ 2 / 4) * Δu ^ 2 +
      (1 / 2 : ℝ) * uT * (η * Δδ) ^ 2 + uStarVal * (η * Δδ - Real.log (1 + η * Δδ)) := by
  intro Δz Δu Δδ
  have hVUpper : V0 ≤ MCoeff * (Δz ^ 2 + Δu ^ 2) := by
    have hB : (1 / 2 : ℝ) * multiEosBregman uStarVal uT ≤
        (uStarVal / (4 * uMinR ^ 2)) * Δu ^ 2 := by
      have hQ : multiEosBregman uStarVal uT ≤ (uStarVal / (2 * uMinR ^ 2)) * Δu ^ 2 := hQuad2
      have hHalf : (1 / 2 : ℝ) * ((uStarVal / (2 * uMinR ^ 2)) * Δu ^ 2) =
          (uStarVal / (4 * uMinR ^ 2)) * Δu ^ 2 := by ring
      linarith only [hQ, hHalf]
    have hVLeM : Δz ^ 2 + (1 / 2 : ℝ) * multiEosBregman uStarVal uT ≤ MCoeff * (Δz ^ 2 + Δu ^ 2) := by
      nlinarith only [hB, h1MC, h2MC, sq_nonneg Δz, sq_nonneg Δu]
    linarith only [hV0LeVT, hVLeM]
  have hDZSq : Δz ^ 2 ≤ 2 * Δδ ^ 2 + 2 * (c - q) ^ 2 * Δu ^ 2 := by
    have hEq : Δz = Δδ - (c - q) * Δu := by dsimp only [Δδ]; ring
    rw [hEq]
    nlinarith only [sq_nonneg (Δδ + (c - q) * Δu)]
  have hLogNonneg : 0 ≤ η * Δδ - Real.log (1 + η * Δδ) := by
    have hL : Real.log (1 + η * Δδ) ≤ 1 + η * Δδ - 1 := by
      apply Real.log_le_sub_one_of_pos
      dsimp only [Δδ, Δz, Δu]; linarith only [hStepPos]
    linarith only [hL]
  have hQuadNonneg : 0 ≤ (η ^ 2 / 4) * Δu ^ 2 + uStarVal * (η * Δδ - Real.log (1 + η * Δδ)) :=
    add_nonneg (by positivity) (mul_nonneg huStarPos.le hLogNonneg)
  have hAlphaDZ : alphaStep * Δz ^ 2 ≤
      (η * (c - q) / 2) * Δu ^ 2 + (1 / 2 : ℝ) * uMinR * (η * Δδ) ^ 2 := by
    have hA1 : alphaStep * (2 * (c - q) ^ 2) ≤ η * (c - q) / 2 := by
      have hM := mul_le_mul_of_nonneg_right hAlphaLe1 (by positivity : 0 ≤ 2 * (c - q) ^ 2)
      have hEq : η / (4 * (c - q)) * (2 * (c - q) ^ 2) = η * (c - q) / 2 := by
        field_simp [(sub_pos.mpr hCross).ne']; ring
      linarith only [hM, hEq]
    have hA2 : alphaStep * 2 ≤ (1 / 2 : ℝ) * uMinR * η ^ 2 := by linarith only [hAlphaLe2]
    calc alphaStep * Δz ^ 2
        ≤ alphaStep * (2 * Δδ ^ 2 + 2 * (c - q) ^ 2 * Δu ^ 2) :=
          mul_le_mul_of_nonneg_left hDZSq hAlphaPos.le
      _ = (alphaStep * 2) * Δδ ^ 2 + (alphaStep * (2 * (c - q) ^ 2)) * Δu ^ 2 := by ring
      _ ≤ ((1 / 2 : ℝ) * uMinR * η ^ 2) * Δδ ^ 2 + (η * (c - q) / 2) * Δu ^ 2 := by
          nlinarith only [hA1, hA2, sq_nonneg Δδ, sq_nonneg Δu]
      _ = (η * (c - q) / 2) * Δu ^ 2 + (1 / 2 : ℝ) * uMinR * (η * Δδ) ^ 2 := by ring
  have hUMinDrop : (1 / 2 : ℝ) * uMinR * (η * Δδ) ^ 2 ≤ (1 / 2 : ℝ) * uT * (η * Δδ) ^ 2 := by
    nlinarith only [sq_nonneg (η * Δδ), huMinT]
  have hMinTot : epsStep ≤ min alphaStep (η * (c - q) / 2) * (Δz ^ 2 + Δu ^ 2) := by
    have hS : V0 / MCoeff ≤ Δz ^ 2 + Δu ^ 2 := by
      rw [div_le_iff₀ hMCoeffPos]; linarith only [hVUpper]
    rw [hEpsDef]
    exact mul_le_mul_of_nonneg_left hS (le_min hAlphaPos.le (by nlinarith only [hηPos, hCross]))
  have hSplit : min alphaStep (η * (c - q) / 2) * (Δz ^ 2 + Δu ^ 2) ≤
      alphaStep * Δz ^ 2 + (η * (c - q) / 2) * Δu ^ 2 := by
    have h1 : min alphaStep (η * (c - q) / 2) ≤ alphaStep := min_le_left _ _
    have h2 : min alphaStep (η * (c - q) / 2) ≤ η * (c - q) / 2 := min_le_right _ _
    nlinarith only [h1, h2, sq_nonneg Δz, sq_nonneg Δu]
  linarith only [hMinTot, hSplit, hAlphaDZ, hUMinDrop, hQuadNonneg]

/-- Helper: finite-time escape from every positive bounded tube `K_R` along `z₀ = z₁, u₀ = u₁`. -/
private theorem multiEosCrossModeDiagTubeEscape (q c uStarVal : ℝ)
    (hCross : q < c) (huStarPos : 0 < uStarVal)
    (R : ℝ) (hR0 : 0 ≤ R) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![q, -c; -c, q]
    let uStar : Fin 2 → ℝ := fun _ => uStarVal
    let zStar : Fin 2 → ℝ := fun _ => (q - c) * uStarVal
    let d : Fin 2 → ℝ := fun _ => uStarVal / 2
    ∃ ηCap : ℝ, 0 < ηCap ∧ ∀ η : ℝ, 0 < η → η ≤ ηCap →
      let sys : MultiEosSystem 2 2 := ⟨1, Q, d, η⟩
      let P : Process ((Fin 2 → ℝ) × (Fin 2 → ℝ)) Unit :=
        detProcess (multiEosStep sys)
      let guard : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Prop :=
        fun s => (∀ i : Fin 2, 0 < s.2 i) ∧ multiEosHamiltonian zStar uStar s.1 s.2 ≤ R
      (∀ s₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        s₀.1 0 = s₀.1 1 → s₀.2 0 = s₀.2 1 →
        (∀ i : Fin 2, 0 < s₀.2 i) →
        (s₀.1 0 ≠ (q - c) * uStarVal ∨ s₀.2 0 ≠ uStarVal) →
        ¬ ViabilityKernel P guard s₀) := by
  intro Q uStar zStar d
  let uMaxR := uStarVal * (1 + Real.sqrt (4 * R / uStarVal)) ^ 2
  let uMinR := uStarVal * Real.exp (-((2 * R + uStarVal) / uStarVal))
  have huMinRPos : 0 < uMinR := mul_pos huStarPos (Real.exp_pos _)
  have huMinRLe : uMinR ≤ uStarVal := by
    have hArg : -((2 * R + uStarVal) / uStarVal) ≤ 0 := by
      rw [neg_nonpos]; exact div_nonneg (by linarith) huStarPos.le
    have hExp : Real.exp (-((2 * R + uStarVal) / uStarVal)) ≤ 1 := Real.exp_le_one_iff.mpr hArg
    dsimp only [uMinR]
    nlinarith
  have huMaxRGe : uStarVal ≤ uMaxR := by
    have h1 : 1 ≤ (1 + Real.sqrt (4 * R / uStarVal)) ^ 2 := by
      have hs := Real.sqrt_nonneg (4 * R / uStarVal)
      nlinarith
    dsimp only [uMaxR]
    nlinarith
  let rMax := Real.sqrt R + (c - q) * (uMaxR + uStarVal) + 1
  let ηCap := 1 / (2 * rMax)
  have hrMaxPos : 0 < rMax := by
    have h1 := Real.sqrt_nonneg R
    have h2 := Real.sqrt_nonneg (4 * R / uStarVal)
    dsimp only [rMax, uMaxR]
    have h3 : 0 ≤ uStarVal * (1 + Real.sqrt (4 * R / uStarVal)) ^ 2 + uStarVal := by positivity
    have h4 : 0 ≤ (c - q) * (uStarVal * (1 + Real.sqrt (4 * R / uStarVal)) ^ 2 + uStarVal) :=
      mul_nonneg (by linarith) h3
    linarith
  refine ⟨ηCap, div_pos one_pos (by linarith), ?_⟩
  intro η hηPos hηLe sys P guard s₀ hzEq₀ huEq₀ huPos₀ hOff₀
  have hV0Pos : 0 < multiEosHamiltonian zStar uStar s₀.1 s₀.2 := by
    have hSlow0 : (1 / 2 : ℝ) * eucSqNorm (s₀.1 - zStar) = (s₀.1 0 - (q - c) * uStarVal) ^ 2 := by
      unfold eucSqNorm eucDot
      simp [hzEq₀, zStar]
      ring
    have hFast0 : (1 / 4 : ℝ) * ∑ i : Fin 2, multiEosBregman (uStar i) (s₀.2 i) =
        (1 / 2 : ℝ) * multiEosBregman uStarVal (s₀.2 0) := by
      simp only [Fin.sum_univ_two, huEq₀, uStar]; ring
    have hBreg0Nonneg : 0 ≤ multiEosBregman uStarVal (s₀.2 0) := by
      have h := multiEosBregmanGeSqrtSq huStarPos (huPos₀ 0)
      have hSq : 0 ≤ uStarVal * (Real.sqrt (s₀.2 0 / uStarVal) - 1) ^ 2 :=
        mul_nonneg huStarPos.le (sq_nonneg _)
      linarith
    unfold multiEosHamiltonian
    rw [hSlow0, hFast0]
    rcases hOff₀ with hzNe | huNe
    · have hS : 0 < (s₀.1 0 - (q - c) * uStarVal) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hzNe)
      linarith
    · have hNeSqrt : Real.sqrt (s₀.2 0 / uStarVal) ≠ 1 := by
        intro hEq
        have hSq := congrArg (fun x => x ^ 2) hEq
        dsimp only at hSq
        rw [Real.sq_sqrt (div_pos (huPos₀ 0) huStarPos).le, one_pow] at hSq
        have : s₀.2 0 = uStarVal := (div_eq_one_iff_eq huStarPos.ne').mp hSq
        exact huNe this
      have hBPos : 0 < multiEosBregman uStarVal (s₀.2 0) := by
        have h := multiEosBregmanGeSqrtSq huStarPos (huPos₀ 0)
        have hSq : 0 < uStarVal * (Real.sqrt (s₀.2 0 / uStarVal) - 1) ^ 2 :=
          mul_pos huStarPos (sq_pos_of_ne_zero (sub_ne_zero.mpr hNeSqrt))
        linarith
      linarith [sq_nonneg (s₀.1 0 - (q - c) * uStarVal)]
  set V0 := multiEosHamiltonian zStar uStar s₀.1 s₀.2
  let MCoeff := max (1 : ℝ) (uStarVal / (4 * uMinR ^ 2))
  have hMCoeffPos : 0 < MCoeff := lt_of_lt_of_le one_pos (le_max_left _ _)
  let alphaStep := min (η / (4 * (c - q))) (uMinR * η ^ 2 / 4)
  have hAlphaPos : 0 < alphaStep :=
    lt_min (div_pos hηPos (by linarith)) (by positivity)
  let epsStep := min alphaStep (η * (c - q) / 2) * (V0 / MCoeff)
  have hEpsPos : 0 < epsStep :=
    mul_pos (lt_min hAlphaPos (by linarith [mul_pos hηPos (by linarith : 0 < c - q)]))
      (div_pos hV0Pos hMCoeffPos)
  let T : ℕ := Nat.ceil (R / epsStep) + 1
  have hTBig : R < (T : ℝ) * epsStep := by
    have hCeil : R / epsStep ≤ (Nat.ceil (R / epsStep) : ℝ) := Nat.le_ceil (R / epsStep)
    have hGt : R / epsStep < (T : ℝ) := by
      dsimp only [T]; push_cast; linarith
    exact (div_lt_iff₀ hEpsPos).mp hGt
  let energy (s : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := multiEosHamiltonian zStar uStar s.1 s.2
  let diag (s : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := s.1 0 = s.1 1 ∧ s.2 0 = s.2 1
  apply Dao.Core.Dissipation.StorageEscape.boundedStorageNotViable (P := P) realOrderedScale guard
    energy diag (multiEosTraj sys s₀) (fun t => V0 + (t : ℝ) * epsStep) (fun v => v + epsStep) R T
    (fun _ _ => Reach.ofStep (a := ()) rfl)
    ⟨⟨hzEq₀, huEq₀⟩, by change V0 + (0 : ℕ) * epsStep ≤ V0; simp⟩
    (fun h => add_le_add h le_rfl) (fun _ => by push_cast; ring) ?_
    (fun _ _ h => h.2) (by change ¬ V0 + (T : ℝ) * epsStep ≤ R; linarith)
  intro t _ hGuardT ⟨hzEqT, huEqT⟩ hVTGe
  change V0 + (t : ℝ) * epsStep ≤
    multiEosHamiltonian zStar uStar (multiEosTraj sys s₀ t).1 (multiEosTraj sys s₀ t).2 at hVTGe
  set sT := multiEosTraj sys s₀ t
  set zT := sT.1 0
  set uT := sT.2 0
  have hsTEq : sT = (fun _ => zT, fun _ => uT) := by
    ext i <;> fin_cases i <;> simp [zT, uT, hzEqT, huEqT]
  have huTPos : 0 < uT := hGuardT.1 0
  have hVTLe : multiEosHamiltonian zStar uStar sT.1 sT.2 ≤ R := hGuardT.2
  have hSlowT : (1 / 2 : ℝ) * eucSqNorm (sT.1 - zStar) = (zT - (q - c) * uStarVal) ^ 2 := by
    rw [hsTEq]; unfold eucSqNorm eucDot; simp [zStar]; ring
  have hFastT : (1 / 4 : ℝ) * ∑ i : Fin 2, multiEosBregman (uStar i) (sT.2 i) =
      (1 / 2 : ℝ) * multiEosBregman uStarVal uT := by
    rw [hsTEq]; simp only [Fin.sum_univ_two, uStar]; ring
  have hVEqT : multiEosHamiltonian zStar uStar sT.1 sT.2 =
      (zT - (q - c) * uStarVal) ^ 2 + (1 / 2 : ℝ) * multiEosBregman uStarVal uT := by
    unfold multiEosHamiltonian; linarith only [hSlowT, hFastT]
  have hBregTNonneg : 0 ≤ multiEosBregman uStarVal uT := by
    have h := multiEosBregmanGeSqrtSq huStarPos huTPos
    have hSq : 0 ≤ uStarVal * (Real.sqrt (uT / uStarVal) - 1) ^ 2 :=
      mul_nonneg huStarPos.le (sq_nonneg _)
    linarith only [h, hSq]
  have hZAbs : |zT - (q - c) * uStarVal| ≤ Real.sqrt R := by
    have hZSq : (zT - (q - c) * uStarVal) ^ 2 ≤ R := by linarith only [hVEqT, hVTLe, hBregTNonneg]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hZSq
  have huMaxT : uT ≤ uMaxR := by
    have hBLe : multiEosBregman uStarVal uT ≤ 2 * R := by
      linarith only [hVEqT, hVTLe, sq_nonneg (zT - (q - c) * uStarVal)]
    have h1 : uStarVal * (Real.sqrt (uT / uStarVal) - 1) ^ 2 ≤ 4 * R := by
      have := multiEosBregmanGeSqrtSq huStarPos huTPos; linarith only [hBLe, this, hR0]
    have h2 : (Real.sqrt (uT / uStarVal) - 1) ^ 2 ≤ 4 * R / uStarVal := by
      rw [le_div_iff₀ huStarPos]; linarith only [h1]
    have h3 : Real.sqrt (uT / uStarVal) - 1 ≤ Real.sqrt (4 * R / uStarVal) := by
      have ha := le_abs_self (Real.sqrt (uT / uStarVal) - 1)
      rw [← Real.sqrt_sq_eq_abs] at ha
      exact ha.trans (Real.sqrt_le_sqrt h2)
    have h4 : Real.sqrt (uT / uStarVal) ≤ 1 + Real.sqrt (4 * R / uStarVal) := by linarith only [h3]
    have h5 : (Real.sqrt (uT / uStarVal)) ^ 2 ≤ (1 + Real.sqrt (4 * R / uStarVal)) ^ 2 :=
      sq_le_sq' (by linarith only [Real.sqrt_nonneg (uT / uStarVal), Real.sqrt_nonneg (4 * R / uStarVal), h4]) h4
    rw [Real.sq_sqrt (div_pos huTPos huStarPos).le] at h5
    dsimp only [uMaxR]
    rw [div_le_iff₀ huStarPos] at h5
    linarith only [h5]
  have huMinT : uMinR ≤ uT := by
    have hBLe : multiEosBregman uStarVal uT ≤ 2 * R := by
      linarith only [hVEqT, hVTLe, sq_nonneg (zT - (q - c) * uStarVal)]
    have hLogNeg : uStarVal * Real.log (uStarVal / uT) ≤ 2 * R + uStarVal := by
      have hInv : Real.log (uStarVal / uT) = -Real.log (uT / uStarVal) := by
        rw [Real.log_div huStarPos.ne' huTPos.ne', Real.log_div huTPos.ne' huStarPos.ne']; ring
      unfold multiEosBregman at hBLe
      linarith only [hBLe, huTPos,
        show uStarVal * Real.log (uStarVal / uT) = - (uStarVal * Real.log (uT / uStarVal)) by
          rw [hInv]; ring]
    have hLogLe : Real.log (uStarVal / uT) ≤ (2 * R + uStarVal) / uStarVal := by
      rw [le_div_iff₀ huStarPos]; linarith only [hLogNeg]
    have hExp : uStarVal / uT ≤ Real.exp ((2 * R + uStarVal) / uStarVal) := by
      calc uStarVal / uT = Real.exp (Real.log (uStarVal / uT)) :=
            (Real.exp_log (div_pos huStarPos huTPos)).symm
        _ ≤ Real.exp ((2 * R + uStarVal) / uStarVal) := Real.exp_le_exp.mpr hLogLe
    have hProd : uStarVal ≤ uT * Real.exp ((2 * R + uStarVal) / uStarVal) := by
      rw [div_le_iff₀ huTPos, mul_comm] at hExp
      exact hExp
    have hMulExp := mul_le_mul_of_nonneg_right hProd (Real.exp_pos (-((2 * R + uStarVal) / uStarVal))).le
    have hCancel : Real.exp ((2 * R + uStarVal) / uStarVal) *
        Real.exp (-((2 * R + uStarVal) / uStarVal)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_assoc, hCancel, mul_one] at hMulExp
    exact hMulExp
  have hStepPos : 0 < 1 + η * (zT - (q - c) * uT) := by
    have hDeltaAbs : |zT - (q - c) * uT| ≤ rMax := by
      have hEq : zT - (q - c) * uT = (zT - (q - c) * uStarVal) + (c - q) * (uT - uStarVal) := by
        ring
      have hUAbs : |uT - uStarVal| ≤ uMaxR + uStarVal :=
        (abs_sub _ _).trans (by rw [abs_of_pos huTPos, abs_of_pos huStarPos]; linarith only [huMaxT])
      calc |zT - (q - c) * uT|
          ≤ |zT - (q - c) * uStarVal| + |(c - q) * (uT - uStarVal)| := by rw [hEq]; exact abs_add_le _ _
        _ = |zT - (q - c) * uStarVal| + (c - q) * |uT - uStarVal| := by
            rw [abs_mul, abs_of_pos (sub_pos.mpr hCross)]
        _ ≤ Real.sqrt R + (c - q) * (uMaxR + uStarVal) :=
            add_le_add hZAbs (mul_le_mul_of_nonneg_left hUAbs (sub_nonneg.mpr hCross.le))
        _ ≤ rMax := by dsimp only [rMax]; linarith only []
    have hEtaDelta : |η * (zT - (q - c) * uT)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hηPos]
      have h1 : η * |zT - (q - c) * uT| ≤ ηCap * rMax :=
        mul_le_mul hηLe hDeltaAbs (abs_nonneg _) (div_pos one_pos (by linarith only [hrMaxPos])).le
      have h2 : ηCap * rMax = 1 / 2 := by dsimp only [ηCap]; field_simp [hrMaxPos.ne']
      linarith only [h1, h2]
    linarith only [(abs_le.mp hEtaDelta).1]
  have hId := multiEosCrossModeDiagStepIdentity q c uStarVal η zT uT huStarPos huTPos hStepPos
  dsimp only at hId
  have hNextEq : multiEosTraj sys s₀ (t + 1) =
      (fun _ => zT - (η / 2) * (uT - uStarVal),
       fun _ => (1 + η * ((zT - (q - c) * uStarVal) + (c - q) * (uT - uStarVal))) ^ 2 * uT) := by
    change multiEosStep sys sT = _
    rw [hsTEq]
    exact hId.1
  refine ⟨by rw [hNextEq]; exact ⟨rfl, rfl⟩, ?_⟩
  have hQuad := multiEosBregmanTwoSidedQuad huMinRPos huMinRLe huMaxRGe huMinT huMaxT
  have hV0LeVT : V0 ≤ (zT - (q - c) * uStarVal) ^ 2 + (1 / 2 : ℝ) * multiEosBregman uStarVal uT := by
    have hGe0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hEpsPos.le
    linarith only [hVTGe, hVEqT, hGe0]
  have hGain := multiEosCrossModeDiagStepGain q c uStarVal η zT uT uMinR V0 MCoeff alphaStep epsStep
    hCross huStarPos huMinT hStepPos hηPos hAlphaPos (min_le_left _ _) (min_le_right _ _)
    hMCoeffPos (le_max_left _ _) (le_max_right _ _) rfl hV0LeVT hQuad.2
  dsimp only at hGain
  have hStepGain : epsStep ≤
      multiEosHamiltonian zStar uStar (multiEosTraj sys s₀ (t + 1)).1
        (multiEosTraj sys s₀ (t + 1)).2 -
      multiEosHamiltonian zStar uStar sT.1 sT.2 := by
    change epsStep ≤ multiEosHamiltonian zStar uStar (multiEosStep sys sT).1
      (multiEosStep sys sT).2 - multiEosHamiltonian zStar uStar sT.1 sT.2
    rw [hsTEq, hId.2]
    exact hGain
  change multiEosHamiltonian zStar uStar sT.1 sT.2 + epsStep ≤
    multiEosHamiltonian zStar uStar (multiEosTraj sys s₀ (t + 1)).1 (multiEosTraj sys s₀ (t + 1)).2
  linarith only [hStepGain]

/-- **Pillar 4 (`multiEosCrossModeHardeningEscapeWall`):**
Exhibits a concrete `k = 2, m = 2` system with symmetric quartic matrix `Q = !![q, -c; -c, q]`
where every 1D single-mode slice has strictly positive quartic softening `q > 0`, yet for `c > q`:
1. Every 1D coordinate slice `e_iᵀ Q e_i = q > 0`, while the diagonal cross-coupling mode satisfies
   `vᵀ Q v = 2 (q - c) < 0`.
2. Along the invariant diagonal manifold `z₀ = z₁, u₀ = u₁` (`u > 0`, `1 + η δ > 0`, off
   equilibrium), the discrete Hamiltonian grows strictly `V(next) > V(s)` for EVERY `η > 0`.
3. For every tube radius `R > 0`, every off-equilibrium diagonal state `s₀` inside the positive
   bounded tube `K_R := {s | (∀ i, 0 < s.2 i) ∧ V(s) ≤ R}`, and every sufficiently small `η > 0`,
   the trajectory escapes `K_R` in finite time — refuting `ViabilityKernel` (and hence any
   `Dao.Core.Kernel.Fixpoint.ViabilityCert` containing `s₀`). -/
@[pillar P4 obstruction, refines Dao.Analysis.Dynamics.twoTimescaleDecouplingBound]
theorem multiEosCrossModeHardeningEscapeWall (q c uStarVal : ℝ)
    (hqPos : 0 < q) (hCross : q < c) (huStarPos : 0 < uStarVal) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![q, -c; -c, q]
    let uStar : Fin 2 → ℝ := fun _ => uStarVal
    let zStar : Fin 2 → ℝ := fun _ => (q - c) * uStarVal
    let d : Fin 2 → ℝ := fun _ => uStarVal / 2
    (∀ i : Fin 2, eucDot (Pi.single i (1 : ℝ)) (Q *ᵥ Pi.single i (1 : ℝ)) = q ∧ 0 < q) ∧
    eucDot (fun _ : Fin 2 => (1 : ℝ)) (Q *ᵥ (fun _ : Fin 2 => (1 : ℝ))) = 2 * (q - c) ∧
    (∀ η z u : ℝ, 0 < η → 0 < u → 0 < 1 + η * (z - (q - c) * u) →
      (z ≠ (q - c) * uStarVal ∨ u ≠ uStarVal) →
      let sys : MultiEosSystem 2 2 := ⟨1, Q, d, η⟩
      let s : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ => z, fun _ => u)
      multiEosHamiltonian zStar uStar s.1 s.2 <
        multiEosHamiltonian zStar uStar (multiEosStep sys s).1 (multiEosStep sys s).2) ∧
    (∀ R : ℝ, 0 ≤ R →
      ∃ ηCap : ℝ, 0 < ηCap ∧ ∀ η : ℝ, 0 < η → η ≤ ηCap →
        let sys : MultiEosSystem 2 2 := ⟨1, Q, d, η⟩
        let P : Process ((Fin 2 → ℝ) × (Fin 2 → ℝ)) Unit :=
          detProcess (multiEosStep sys)
        let guard : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Prop :=
          fun s => (∀ i : Fin 2, 0 < s.2 i) ∧ multiEosHamiltonian zStar uStar s.1 s.2 ≤ R
        (∀ s₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ),
          s₀.1 0 = s₀.1 1 → s₀.2 0 = s₀.2 1 →
          (∀ i : Fin 2, 0 < s₀.2 i) →
          (s₀.1 0 ≠ (q - c) * uStarVal ∨ s₀.2 0 ≠ uStarVal) →
          ¬ ViabilityKernel P guard s₀)) := by
  intro Q uStar zStar d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      exact ⟨by unfold eucDot; simp [Q, Matrix.mulVec, dotProduct], hqPos⟩
  · unfold eucDot; simp [Q, Matrix.mulVec, dotProduct]; ring
  · intro η z u hηPos huPos hStepPos hOff sys s
    have hId := multiEosCrossModeDiagStepIdentity q c uStarVal η z u huStarPos huPos hStepPos
    dsimp only at hId
    rw [← sub_pos]
    change 0 < multiEosHamiltonian zStar uStar (multiEosStep sys s).1 (multiEosStep sys s).2 -
      multiEosHamiltonian zStar uStar s.1 s.2
    rw [hId.2]
    set Δz := z - (q - c) * uStarVal
    set Δu := u - uStarVal
    set Δδ := Δz + (c - q) * Δu
    have h1 : 0 ≤ η * (c - q) * Δu ^ 2 := mul_nonneg (mul_nonneg hηPos.le (by linarith)) (sq_nonneg _)
    have h2 : 0 ≤ (η ^ 2 / 4) * Δu ^ 2 := by positivity
    have h3 : 0 ≤ (1 / 2 : ℝ) * u * (η * Δδ) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hLogNonneg : 0 ≤ η * Δδ - Real.log (1 + η * Δδ) := by
      have hL : Real.log (1 + η * Δδ) ≤ 1 + η * Δδ - 1 := by
        apply Real.log_le_sub_one_of_pos
        dsimp only [Δδ, Δz, Δu]; linarith
      linarith
    have h4 : 0 ≤ uStarVal * (η * Δδ - Real.log (1 + η * Δδ)) :=
      mul_nonneg huStarPos.le hLogNonneg
    rcases hOff with hzNe | huNe
    · have hNz : Δz ≠ 0 := sub_ne_zero.mpr hzNe
      by_cases hDu0 : Δu = 0
      · have hDd : Δδ ≠ 0 := by
          dsimp only [Δδ]
          rw [hDu0, mul_zero, add_zero]
          exact hNz
        have h3Pos : 0 < (1 / 2 : ℝ) * u * (η * Δδ) ^ 2 :=
          mul_pos (by positivity) (sq_pos_of_ne_zero (mul_ne_zero hηPos.ne' hDd))
        linarith
      · have h1Pos : 0 < η * (c - q) * Δu ^ 2 :=
          mul_pos (mul_pos hηPos (by linarith)) (sq_pos_of_ne_zero hDu0)
        linarith
    · have hDu0 : Δu ≠ 0 := sub_ne_zero.mpr huNe
      have h1Pos : 0 < η * (c - q) * Δu ^ 2 :=
        mul_pos (mul_pos hηPos (by linarith)) (sq_pos_of_ne_zero hDu0)
      linarith
  · exact fun R hR0 => multiEosCrossModeDiagTubeEscape q c uStarVal hCross huStarPos R hR0

/-! ## Section 6 (Pillar 5): Permanent Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- Finite-prefix extractor for multi-eigenvalue EoS sharpness/mode trajectories over steps `0 .. T`. -/
def multiEosAuditPrefix (T : ℕ) (tr : ℕ → ℝ) : Fin (T + 1) → ℝ :=
  fun i => tr i.1

/-- **Model-World Boundary (`验 ⊭`, `multiEosFinitePrefixNeverCertifies`):**
`Dao.Core.Kernel.FiniteLog` specialization on real-valued sequences: no finite prefix (`T + 1` steps)
certifies eternal tube confinement. -/
theorem multiEosFinitePrefixNeverCertifies (T : ℕ)
    {bound safeVal badVal : ℝ} (hSafe : safeVal ≤ bound) (hBad : bound < badVal) :
    let trSafe : ℕ → ℝ := fun _ => safeVal
    let trJump : ℕ → ℝ := fun t => if t ≤ T then safeVal else badVal
    multiEosAuditPrefix T trSafe = multiEosAuditPrefix T trJump ∧
    ((∀ t, trSafe t ≤ bound) ∧ ¬ (∀ t, trJump t ≤ bound)) ∧
    (∀ cert : (ℕ → ℝ) → Prop,
      Closed (fun a b => multiEosAuditPrefix T a = multiEosAuditPrefix T b) cert →
      ¬ ((∀ tr, (∀ t, tr t ≤ bound) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t ≤ bound))) ∧
    (∀ refutes : (Fin (T + 1) → ℝ) → Bool,
      (∀ tr, (∀ t, tr t ≤ bound) → refutes (multiEosAuditPrefix T tr) = false) →
      refutes (multiEosAuditPrefix T trJump) = false) := by
  intro trSafe trJump
  have hAgree : multiEosAuditPrefix T trSafe = multiEosAuditPrefix T trJump := by
    funext i
    simp only [multiEosAuditPrefix, trSafe, trJump, Nat.le_of_lt_succ i.isLt, ↓reduceIte]
  have hYes : ∀ t, trSafe t ≤ bound := fun _ => hSafe
  have hNo : ¬ (∀ t, trJump t ≤ bound) := by
    intro hAll
    have h1 := hAll (T + 1)
    have hNotLe : ¬ (T + 1 ≤ T) := Nat.not_succ_le_self T
    simp only [trJump, hNotLe, ↓reduceIte] at h1
    linarith
  have hSplit : Dao.Core.Kernel.FiniteLog.PrefixSplit (fun _ => multiEosAuditPrefix T)
      (fun _ => True) (fun tr => ∀ t, tr t ≤ bound) T :=
    ⟨trSafe, trJump, trivial, trivial, hAgree, hYes, hNo⟩
  refine ⟨hAgree, ⟨hYes, hNo⟩, ?_, ?_⟩
  · intro cert hClosed ⟨hComp, hSound⟩
    exact Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert hSplit cert hClosed
      ⟨fun x _ => hComp x, fun x _ => hSound x⟩
  · intro refutes hSound
    exact Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate (prefixOf := fun _ => multiEosAuditPrefix T)
      (D := fun _ => True) (T := T) trivial hYes hAgree refutes fun tr _ ht => hSound tr ht

/-- Satisfiable joint multi-eigenvalue EoS structural law `(η, μ_Q, λ_min, γ)` independent of
normative evaluation `v : Bool`. -/
def MultiEosStructuralLaw (p : ℝ × ℝ × ℝ × ℝ) (_v : Bool) : Prop :=
  let (η, muQ, lamMin, γ) := p
  0 < η ∧ 0 < muQ ∧ 0 < lamMin ∧ 0 < γ

/-- **Law-Norm Boundary (`独 ⊭`, `multiEosDynamicsNotEntailsNormative`):**
`Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` specialization for `MultiEosStructuralLaw`. -/
theorem multiEosDynamicsNotEntailsNormative :
    ParamIndep MultiEosStructuralLaw ∧
    ¬ (∀ p v, MultiEosStructuralLaw p v → v = true) := by
  have hInd : ParamIndep MultiEosStructuralLaw := fun _ _ _ h => h
  let p0 : ℝ × ℝ × ℝ × ℝ := (1, 1, 1, 1)
  have hHolds : MultiEosStructuralLaw p0 false :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact ⟨hInd, hInd.cannotEntail hHolds (v₀ := false) (fun h => Bool.noConfusion h)⟩

end Dao.Learning.MultiEigenvalueEoS
