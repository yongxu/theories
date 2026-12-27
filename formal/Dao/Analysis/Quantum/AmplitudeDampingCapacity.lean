import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Core.Kernel.FiniteLog
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Qubit Generalized Amplitude Damping: Single-Shot Bloch Trace Distance, Equatorial Separation & Full-Damping Collapse (not Holevo Capacity)

**Main theorem.** `gadEquatorialBeatsZBasis`: under a qubit generalized amplitude damping (GAD)
channel `gadMap γ p`, antipodal equatorial coherence states (`xPlus`, `xMinus`) retain exact
post-channel trace distance `√(1 - γ)`, computational-basis states (`zPlus`, `zMinus`) retain
exact post-channel trace distance `1 - γ`, equatorial encoding strictly outperforms
computational-basis encoding for every nontrivial damping `0 < γ < 1`, and both coincide at the
endpoints (`1` at `γ = 0`, `0` at `γ = 1`).

Proved inside this model:
1. **Qubit Bloch Ball & Generalized Amplitude Damping Channel (`BlochVec`, `IsBlochState`,
   `blochTraceDist`, `gadMap`, `gadIter`):**
   - Represents qubit states by Bloch vectors `r : Fin 3 → ℝ` with `eucSqNorm r ≤ 1` and trace
     distance `blochTraceDist r₁ r₂ = (1 / 2) * eucNorm (r₁ - r₂)`.
   - `gadPreservesBlochBall`: for `0 ≤ γ ≤ 1` and `0 ≤ p ≤ 1`, `gadMap γ p` maps the Bloch ball
     into itself via the exact convex-combination identity on the `z`-coordinate.
   - `gadThermalFixedPoint` and `gadFixedPointUnique`: `thermalFixedVec p = ![0, 0, 2 * p - 1]`
     is a fixed point of `gadMap γ p` for all `γ, p`, and the unique fixed point whenever
     `0 < γ ≤ 1`.
   - `gadCompose`, `gadIterFormula`, and `gadIterEqSingleStep`: closed-form one-parameter
     semigroup composition and `L`-step iteration formula by induction on `L : ℕ`.
2. **Exact Contraction, Iterated Thermalization & Full-Damping `PrefixSplit`
   (`gadTraceDistContraction`, `gadIteratedThermalization`, `gadFullDampingPrefixSplit`):**
   - `gadDiffSqNormDeficit`: exact decomposition of post-channel squared separation into the
     equatorial envelope `(1 - γ) * eucSqNorm (r₁ - r₂)` minus the longitudinal deficit
     `γ * (1 - γ) * (r₁ 2 - r₂ 2) ^ 2`.
   - `gadTraceDistContraction` and `gadTraceDistLowerBound`: two-sided universal contraction bounds
     `(1 - γ) * blochTraceDist r₁ r₂ ≤ blochTraceDist (gadMap γ p r₁) (gadMap γ p r₂) ≤ √(1 - γ) * blochTraceDist r₁ r₂`.
   - `gadStrictContractionOfNonzeroZDiff`: any pair with `r₁ 2 ≠ r₂ 2` suffers strictly stronger
     contraction than `√(1 - γ)` whenever `0 < γ < 1`.
   - `gadIteratedThermalization`: `L`-hop pairwise contraction and convergence to
     `thermalFixedVec p` at rate `√((1 - γ) ^ L)`.
   - `gadMapInjective` and `gadPartialDampingNoPrefixSplit`: for `γ < 1`, `gadMap γ p` is
     injective on exact Bloch vectors (no `PrefixSplit` on noiseless exact output states).
   - `gadFullDampingPrefixSplit`: at `γ = 1`, every input collapses to `thermalFixedVec p`,
     trace distance vanishes identically, and `zPlus` vs. `zMinus` yields an exact
     `Dao.Core.Kernel.FiniteLog.PrefixSplit` that blinds every `SoundAlarm` and refutes
     `ExactPrefixCert` on post-channel outputs.
3. **Equatorial Coherence vs. Computational-Basis Separation (`gadEquatorialBeatsZBasis`,
   `gadIterEquatorialBeatsZBasis`, `gadEquatorialAttainsTraceDistMax`):**
   - Exact post-channel trace distances `√(1 - γ)` for any unit equatorial antipodal pair
     (in particular `xPlus`, `xMinus` and `yPlus`, `yMinus`) versus `1 - γ` for `zPlus`, `zMinus`,
     with `L`-hop extensions `√((1 - γ) ^ L)` versus `(1 - γ) ^ L`.
   - Strict equatorial advantage `1 - γ < √(1 - γ)` for all `0 < γ < 1`, and
     `(1 - γ) ^ L < √((1 - γ) ^ L)` for all `L ≥ 1`.
   - Global trace-distance optimality: `xPlus, xMinus` attain the maximum possible post-channel
     trace distance over all pairs of Bloch states at every hop count `L`.

Source -> Transformation -> Cost ledger:
- **Source of distinguishability:** Initial separation `blochTraceDist r₁ r₂` inside the Bloch
  ball (`eucSqNorm r ≤ 1`), split between equatorial coherence (`r 0, r 1`) and longitudinal
  computational-basis population (`r 2`); the thermal bath supplies `p ∈ [0, 1]` fixing the
  equilibrium vector `![0, 0, 2 * p - 1]`.
- **Transformation:** `gadMap γ p` scales equatorial coordinates by `√(1 - γ)` and longitudinal
  coordinates by `1 - γ` while translating along `z` by `γ * (2 * p - 1)`. Because the translation
  cancels in output differences (`gadTraceDistIndepOfThermalParam`), single-shot trace distance
  depends only on the anisotropic linear contraction `(√(1 - γ), √(1 - γ), 1 - γ)`.
- **Cost & scope limits:** Every nonzero `z`-axis separation pays an extra longitudinal decay
  factor (`1 - γ` instead of `√(1 - γ)`), compounding as `(1 - γ) ^ L` vs. `√((1 - γ) ^ L)` across
  `L` hops; at `γ = 1`, all input information is erased into a `FiniteLog.PrefixSplit`.
  Scope boundary: this module formalizes qubit Bloch-ball trace-distance distinguishability
  (single-shot symmetric binary discrimination) and exact-output prefix splits, rather than the
  asymptotic Holevo / classical channel capacity `χ(Φ)` (which for `p ≠ 1 / 2` depends on the
  thermal shift `γ * (2 * p - 1)` through the von Neumann entropy of non-centered output mixtures).
-/

namespace Dao.Analysis.Quantum.AmplitudeDampingCapacity

open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Core.Kernel.FiniteLog

/-! ## 1. Qubit Bloch Ball & Generalized Amplitude Damping Channel -/

/-- A 3-component real Bloch vector `r = (r_x, r_y, r_z)` representing a qubit state
`ρ(r) = (1 / 2) * (I + r_x σ_x + r_y σ_y + r_z σ_z)`. -/
abbrev BlochVec : Type := Fin 3 → ℝ

/-- A Bloch vector lies in the closed unit Bloch ball iff its squared Euclidean norm is at most `1`. -/
def IsBlochState (r : BlochVec) : Prop :=
  eucSqNorm r ≤ 1

/-- Qubit trace distance expressed in Bloch coordinates: `(1 / 2) * ‖r₁ - r₂‖₂`. -/
noncomputable def blochTraceDist (r₁ r₂ : BlochVec) : ℝ :=
  (1 / 2) * eucNorm (r₁ - r₂)

/-- Coordinate expansion of `eucSqNorm` on `Fin 3 → ℝ`. -/
theorem eucSqNormFin3 (r : BlochVec) :
    eucSqNorm r = (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2 := by
  simp [eucSqNorm, eucDot, Fin.sum_univ_three, sq]

theorem blochTraceDistNonneg (r₁ r₂ : BlochVec) :
    0 ≤ blochTraceDist r₁ r₂ := by
  unfold blochTraceDist
  exact mul_nonneg (by norm_num) (eucNormNonneg _)

theorem blochTraceDistSelf (r : BlochVec) :
    blochTraceDist r r = 0 := by
  simp [blochTraceDist, eucNormZero]

theorem blochTraceDistSymm (r₁ r₂ : BlochVec) :
    blochTraceDist r₁ r₂ = blochTraceDist r₂ r₁ := by
  simp [blochTraceDist, eucNormSubComm]

theorem blochTraceDistEqZeroIff (r₁ r₂ : BlochVec) :
    blochTraceDist r₁ r₂ = 0 ↔ r₁ = r₂ := by
  unfold blochTraceDist
  constructor
  · intro h
    have hnorm : eucNorm (r₁ - r₂) = 0 := by linarith
    exact sub_eq_zero.mp ((eucNormEqZeroIff (r₁ - r₂)).mp hnorm)
  · intro h
    subst h
    simp [eucNormZero]

theorem blochTraceDistTriangle (r₁ r₂ r₃ : BlochVec) :
    blochTraceDist r₁ r₃ ≤ blochTraceDist r₁ r₂ + blochTraceDist r₂ r₃ := by
  unfold blochTraceDist
  have hsub : r₁ - r₃ = (r₁ - r₂) + (r₂ - r₃) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsub]
  have htri := eucNormAddLe (r₁ - r₂) (r₂ - r₃)
  linarith

theorem eucNormLeOneOfIsBlochState {r : BlochVec} (hr : IsBlochState r) :
    eucNorm r ≤ 1 := by
  unfold eucNorm
  calc
    Real.sqrt (eucSqNorm r) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hr
    _ = 1 := Real.sqrt_one

theorem blochTraceDistLeOne {r₁ r₂ : BlochVec}
    (h₁ : IsBlochState r₁) (h₂ : IsBlochState r₂) :
    blochTraceDist r₁ r₂ ≤ 1 := by
  unfold blochTraceDist
  have htri : eucNorm (r₁ - r₂) ≤ eucNorm r₁ + eucNorm r₂ := eucNormSubLe r₁ r₂
  have hn1 : eucNorm r₁ ≤ 1 := eucNormLeOneOfIsBlochState h₁
  have hn2 : eucNorm r₂ ≤ 1 := eucNormLeOneOfIsBlochState h₂
  linarith

/-- Thermal equilibrium fixed point `![0, 0, 2 * p - 1]` of the GAD channel with excited-state
weight `p ∈ [0, 1]`. -/
def thermalFixedVec (p : ℝ) : BlochVec :=
  ![0, 0, 2 * p - 1]

/-- Equatorial `+X` pure state `|+⟩⟨+|`. -/
def xPlus : BlochVec := ![1, 0, 0]

/-- Equatorial `-X` pure state `|-⟩⟨-|`. -/
def xMinus : BlochVec := ![-1, 0, 0]

/-- Equatorial `+Y` pure state. -/
def yPlus : BlochVec := ![0, 1, 0]

/-- Equatorial `-Y` pure state. -/
def yMinus : BlochVec := ![0, -1, 0]

/-- Computational-basis `|0⟩⟨0|` (`+Z`) pure state. -/
def zPlus : BlochVec := ![0, 0, 1]

/-- Computational-basis `|1⟩⟨1|` (`-Z`) pure state. -/
def zMinus : BlochVec := ![0, 0, -1]

theorem thermalFixedVecIsBlochState {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsBlochState (thermalFixedVec p) := by
  unfold IsBlochState
  rw [eucSqNormFin3]
  have h0 : thermalFixedVec p 0 = 0 := rfl
  have h1 : thermalFixedVec p 1 = 0 := rfl
  have h2 : thermalFixedVec p 2 = 2 * p - 1 := rfl
  rw [h0, h1, h2]
  nlinarith

theorem xPlusIsBlochState : IsBlochState xPlus := by
  unfold IsBlochState
  rw [eucSqNormFin3]
  simp [xPlus]

theorem xMinusIsBlochState : IsBlochState xMinus := by
  unfold IsBlochState
  rw [eucSqNormFin3]
  simp [xMinus]

theorem yPlusIsBlochState : IsBlochState yPlus := by
  unfold IsBlochState
  rw [eucSqNormFin3]
  simp [yPlus]

theorem yMinusIsBlochState : IsBlochState yMinus := by
  unfold IsBlochState
  rw [eucSqNormFin3]
  simp [yMinus]

theorem zPlusIsBlochState : IsBlochState zPlus := by
  unfold IsBlochState
  rw [eucSqNormFin3]
  simp [zPlus]

theorem zMinusIsBlochState : IsBlochState zMinus := by
  unfold IsBlochState
  rw [eucSqNormFin3]
  simp [zMinus]

theorem zPlusNeZMinus : zPlus ≠ zMinus := by
  intro h
  have h2 := congrFun h 2
  simp [zPlus, zMinus] at h2
  norm_num at h2

/-- Generalized amplitude damping (GAD) affine Bloch map with damping rate `γ ∈ [0, 1]` and
thermal parameter `p ∈ [0, 1]`. -/
noncomputable def gadMap (γ p : ℝ) (r : BlochVec) : BlochVec :=
  ![Real.sqrt (1 - γ) * r 0, Real.sqrt (1 - γ) * r 1, (1 - γ) * r 2 + γ * (2 * p - 1)]

private theorem blochVecExt {u v : BlochVec}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[simp] private theorem gadMapApplyZero (γ p : ℝ) (r : BlochVec) :
    gadMap γ p r 0 = Real.sqrt (1 - γ) * r 0 := rfl

@[simp] private theorem gadMapApplyOne (γ p : ℝ) (r : BlochVec) :
    gadMap γ p r 1 = Real.sqrt (1 - γ) * r 1 := rfl

@[simp] private theorem gadMapApplyTwo (γ p : ℝ) (r : BlochVec) :
    gadMap γ p r 2 = (1 - γ) * r 2 + γ * (2 * p - 1) := rfl

/-- `L`-step iteration of the generalized amplitude damping channel. -/
noncomputable def gadIter (γ p : ℝ) : ℕ → BlochVec → BlochVec
  | 0, r => r
  | L + 1, r => gadMap γ p (gadIter γ p L r)

theorem gadMapZero (p : ℝ) (r : BlochVec) :
    gadMap 0 p r = r := by
  apply blochVecExt <;> simp

theorem gadMapOne (p : ℝ) (r : BlochVec) :
    gadMap 1 p r = thermalFixedVec p := by
  apply blochVecExt <;> simp [thermalFixedVec]

/-- The GAD affine map preserves the closed unit Bloch ball for all `0 ≤ γ ≤ 1` and `0 ≤ p ≤ 1`. -/
theorem gadPreservesBlochBall {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {r : BlochVec} (hr : IsBlochState r) :
    IsBlochState (gadMap γ p r) := by
  unfold IsBlochState at hr ⊢
  rw [eucSqNormFin3] at hr ⊢
  rw [gadMapApplyZero, gadMapApplyOne, gadMapApplyTwo]
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hsq0 : (Real.sqrt (1 - γ) * r 0) ^ 2 = (1 - γ) * (r 0) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1γ]
  have hsq1 : (Real.sqrt (1 - γ) * r 1) ^ 2 = (1 - γ) * (r 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1γ]
  have hconv : ((1 - γ) * r 2 + γ * (2 * p - 1)) ^ 2 ≤
      (1 - γ) * (r 2) ^ 2 + γ * (2 * p - 1) ^ 2 := by
    have hdiff :
        (1 - γ) * (r 2) ^ 2 + γ * (2 * p - 1) ^ 2 -
            ((1 - γ) * r 2 + γ * (2 * p - 1)) ^ 2 =
          γ * (1 - γ) * (r 2 - (2 * p - 1)) ^ 2 := by ring
    have hnonneg : 0 ≤ γ * (1 - γ) * (r 2 - (2 * p - 1)) ^ 2 := by positivity
    linarith
  have hp2 : (2 * p - 1) ^ 2 ≤ 1 := by nlinarith
  rw [hsq0, hsq1]
  nlinarith

/-- The thermal vector `![0, 0, 2 * p - 1]` is an exact fixed point of `gadMap γ p`. -/
theorem gadThermalFixedPoint (γ p : ℝ) :
    gadMap γ p (thermalFixedVec p) = thermalFixedVec p := by
  apply blochVecExt
  · simp [thermalFixedVec]
  · simp [thermalFixedVec]
  · simp [thermalFixedVec]
    ring

/-- For any nontrivial damping `0 < γ ≤ 1`, `thermalFixedVec p` is the unique fixed point of
`gadMap γ p`. -/
theorem gadFixedPointUnique {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {r : BlochVec} (hfix : gadMap γ p r = r) :
    r = thermalFixedVec p := by
  have hsqrtLt : Real.sqrt (1 - γ) < 1 := by
    calc
      Real.sqrt (1 - γ) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have hne : Real.sqrt (1 - γ) - 1 ≠ 0 := by linarith
  have h0 : r 0 = 0 := by
    have := congrFun hfix 0
    rw [gadMapApplyZero] at this
    have hmul : (Real.sqrt (1 - γ) - 1) * r 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have h1 : r 1 = 0 := by
    have := congrFun hfix 1
    rw [gadMapApplyOne] at this
    have hmul : (Real.sqrt (1 - γ) - 1) * r 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have h2 : r 2 = 2 * p - 1 := by
    have := congrFun hfix 2
    rw [gadMapApplyTwo] at this
    have hmul : γ * (r 2 - (2 * p - 1)) = 0 := by linarith
    have hsub := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hγ0)
    linarith
  apply blochVecExt
  · simpa [thermalFixedVec] using h0
  · simpa [thermalFixedVec] using h1
  · simpa [thermalFixedVec] using h2

/-- Semigroup composition law for two GAD channels sharing the same thermal parameter `p`. -/
theorem gadCompose {γ₁ γ₂ p : ℝ} (h2 : γ₂ ≤ 1) (r : BlochVec) :
    gadMap γ₂ p (gadMap γ₁ p r) = gadMap (1 - (1 - γ₁) * (1 - γ₂)) p r := by
  have h2nonneg : 0 ≤ 1 - γ₂ := by linarith
  have hsub : 1 - (1 - (1 - γ₁) * (1 - γ₂)) = (1 - γ₁) * (1 - γ₂) := by ring
  apply blochVecExt
  · simp only [gadMapApplyZero, hsub]
    rw [← mul_assoc, ← Real.sqrt_mul h2nonneg, mul_comm (1 - γ₂) (1 - γ₁)]
  · simp only [gadMapApplyOne, hsub]
    rw [← mul_assoc, ← Real.sqrt_mul h2nonneg, mul_comm (1 - γ₂) (1 - γ₁)]
  · simp only [gadMapApplyTwo]
    ring

/-- Explicit closed-form `L`-step iteration formula for `gadIter`, proved by induction on `L`. -/
theorem gadIterFormula {γ p : ℝ} (hγ1 : γ ≤ 1) (L : ℕ) (r : BlochVec) :
    gadIter γ p L r =
      ![Real.sqrt ((1 - γ) ^ L) * r 0,
        Real.sqrt ((1 - γ) ^ L) * r 1,
        (1 - γ) ^ L * r 2 + (1 - (1 - γ) ^ L) * (2 * p - 1)] := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  induction L with
  | zero =>
    apply blochVecExt <;> simp [gadIter]
  | succ L ih =>
    rw [gadIter, ih]
    apply blochVecExt
    · change Real.sqrt (1 - γ) * (Real.sqrt ((1 - γ) ^ L) * r 0) =
          Real.sqrt ((1 - γ) ^ (L + 1)) * r 0
      rw [← mul_assoc, ← Real.sqrt_mul h1γ, ← pow_succ']
    · change Real.sqrt (1 - γ) * (Real.sqrt ((1 - γ) ^ L) * r 1) =
          Real.sqrt ((1 - γ) ^ (L + 1)) * r 1
      rw [← mul_assoc, ← Real.sqrt_mul h1γ, ← pow_succ']
    · change (1 - γ) * ((1 - γ) ^ L * r 2 + (1 - (1 - γ) ^ L) * (2 * p - 1)) +
          γ * (2 * p - 1) =
          (1 - γ) ^ (L + 1) * r 2 + (1 - (1 - γ) ^ (L + 1)) * (2 * p - 1)
      rw [pow_succ']
      ring

/-- Every `L`-step GAD iteration equals a single GAD channel with effective damping
`1 - (1 - γ) ^ L`. -/
theorem gadIterEqSingleStep {γ p : ℝ} (hγ1 : γ ≤ 1) (L : ℕ) (r : BlochVec) :
    gadIter γ p L r = gadMap (1 - (1 - γ) ^ L) p r := by
  rw [gadIterFormula hγ1 L r]
  have hsub : 1 - (1 - (1 - γ) ^ L) = (1 - γ) ^ L := by ring
  apply blochVecExt
  · change Real.sqrt ((1 - γ) ^ L) * r 0 = Real.sqrt (1 - (1 - (1 - γ) ^ L)) * r 0
    rw [hsub]
  · change Real.sqrt ((1 - γ) ^ L) * r 1 = Real.sqrt (1 - (1 - (1 - γ) ^ L)) * r 1
    rw [hsub]
  · change (1 - γ) ^ L * r 2 + (1 - (1 - γ) ^ L) * (2 * p - 1) =
        (1 - (1 - (1 - γ) ^ L)) * r 2 + (1 - (1 - γ) ^ L) * (2 * p - 1)
    rw [hsub]

theorem gadIterPreservesBlochBall {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) {r : BlochVec} (hr : IsBlochState r) :
    IsBlochState (gadIter γ p L r) := by
  induction L with
  | zero => exact hr
  | succ L ih => exact gadPreservesBlochBall hγ0 hγ1 hp0 hp1 ih

theorem gadIterThermalFixedPoint (γ p : ℝ) (L : ℕ) :
    gadIter γ p L (thermalFixedVec p) = thermalFixedVec p := by
  induction L with
  | zero => rfl
  | succ L ih => rw [gadIter, ih, gadThermalFixedPoint]

/-! ## 2. Exact Contraction, Iterated Thermalization & Full-Damping `PrefixSplit` -/

/-- Exact post-channel squared Euclidean separation between two Bloch vectors. -/
theorem gadDiffSqNormEq {γ p : ℝ} (hγ1 : γ ≤ 1) (r₁ r₂ : BlochVec) :
    eucSqNorm (gadMap γ p r₁ - gadMap γ p r₂) =
      (1 - γ) * ((r₁ 0 - r₂ 0) ^ 2 + (r₁ 1 - r₂ 1) ^ 2) +
        (1 - γ) ^ 2 * (r₁ 2 - r₂ 2) ^ 2 := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  rw [eucSqNormFin3]
  simp only [Pi.sub_apply, gadMapApplyZero, gadMapApplyOne, gadMapApplyTwo]
  have h0 : (Real.sqrt (1 - γ) * r₁ 0 - Real.sqrt (1 - γ) * r₂ 0) ^ 2 =
      (1 - γ) * (r₁ 0 - r₂ 0) ^ 2 := by
    rw [← mul_sub, mul_pow, Real.sq_sqrt h1γ]
  have h1 : (Real.sqrt (1 - γ) * r₁ 1 - Real.sqrt (1 - γ) * r₂ 1) ^ 2 =
      (1 - γ) * (r₁ 1 - r₂ 1) ^ 2 := by
    rw [← mul_sub, mul_pow, Real.sq_sqrt h1γ]
  have h2 : ((1 - γ) * r₁ 2 + γ * (2 * p - 1) - ((1 - γ) * r₂ 2 + γ * (2 * p - 1))) ^ 2 =
      (1 - γ) ^ 2 * (r₁ 2 - r₂ 2) ^ 2 := by ring
  rw [h0, h1, h2]
  ring

/-- Exact deficit identity showing that every nonzero longitudinal separation `r₁ 2 - r₂ 2`
loses an additional `γ * (1 - γ) * (r₁ 2 - r₂ 2) ^ 2` relative to the equatorial contraction
envelope `(1 - γ) * eucSqNorm (r₁ - r₂)`. -/
theorem gadDiffSqNormDeficit {γ p : ℝ} (hγ1 : γ ≤ 1) (r₁ r₂ : BlochVec) :
    eucSqNorm (gadMap γ p r₁ - gadMap γ p r₂) =
      (1 - γ) * eucSqNorm (r₁ - r₂) - γ * (1 - γ) * (r₁ 2 - r₂ 2) ^ 2 := by
  rw [gadDiffSqNormEq hγ1 r₁ r₂, eucSqNormFin3]
  simp only [Pi.sub_apply]
  ring

/-- Post-channel trace distance between any two Bloch vectors is independent of the thermal
equilibrium parameter `p`, because the `z`-translation cancels in output differences. -/
theorem gadTraceDistIndepOfThermalParam (γ p₁ p₂ : ℝ) (r₁ r₂ : BlochVec) :
    blochTraceDist (gadMap γ p₁ r₁) (gadMap γ p₁ r₂) =
      blochTraceDist (gadMap γ p₂ r₁) (gadMap γ p₂ r₂) := by
  have hdiff : gadMap γ p₁ r₁ - gadMap γ p₁ r₂ = gadMap γ p₂ r₁ - gadMap γ p₂ r₂ := by
    ext i
    fin_cases i <;> simp [gadMap]
  simp [blochTraceDist, hdiff]

/-- Universal single-hop trace-distance contraction of the GAD channel: every pair of Bloch
vectors contracts by at least `√(1 - γ)`. -/
theorem gadTraceDistContraction {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (r₁ r₂ : BlochVec) :
    blochTraceDist (gadMap γ p r₁) (gadMap γ p r₂) ≤
      Real.sqrt (1 - γ) * blochTraceDist r₁ r₂ := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hsq : eucSqNorm (gadMap γ p r₁ - gadMap γ p r₂) ≤
      (1 - γ) * eucSqNorm (r₁ - r₂) := by
    rw [gadDiffSqNormDeficit hγ1 r₁ r₂]
    have hdef : 0 ≤ γ * (1 - γ) * (r₁ 2 - r₂ 2) ^ 2 := by positivity
    linarith
  have hsqrt : eucNorm (gadMap γ p r₁ - gadMap γ p r₂) ≤
      Real.sqrt (1 - γ) * eucNorm (r₁ - r₂) := by
    unfold eucNorm
    calc
      Real.sqrt (eucSqNorm (gadMap γ p r₁ - gadMap γ p r₂))
          ≤ Real.sqrt ((1 - γ) * eucSqNorm (r₁ - r₂)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 - γ) * Real.sqrt (eucSqNorm (r₁ - r₂)) := Real.sqrt_mul h1γ _
  unfold blochTraceDist
  linarith

/-- Complementary universal lower bound on single-hop trace-distance contraction: no pair of Bloch
vectors contracts faster than `1 - γ`. -/
theorem gadTraceDistLowerBound {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (r₁ r₂ : BlochVec) :
    (1 - γ) * blochTraceDist r₁ r₂ ≤
      blochTraceDist (gadMap γ p r₁) (gadMap γ p r₂) := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hsq : (1 - γ) ^ 2 * eucSqNorm (r₁ - r₂) ≤
      eucSqNorm (gadMap γ p r₁ - gadMap γ p r₂) := by
    rw [gadDiffSqNormEq hγ1 r₁ r₂, eucSqNormFin3]
    simp only [Pi.sub_apply]
    have hxy : 0 ≤ (r₁ 0 - r₂ 0) ^ 2 + (r₁ 1 - r₂ 1) ^ 2 := by positivity
    have hcoef : (1 - γ) ^ 2 ≤ 1 - γ := by nlinarith
    nlinarith
  have hsqrt : (1 - γ) * eucNorm (r₁ - r₂) ≤
      eucNorm (gadMap γ p r₁ - gadMap γ p r₂) := by
    unfold eucNorm
    calc
      (1 - γ) * Real.sqrt (eucSqNorm (r₁ - r₂))
          = Real.sqrt ((1 - γ) ^ 2) * Real.sqrt (eucSqNorm (r₁ - r₂)) := by
              rw [Real.sqrt_sq h1γ]
      _ = Real.sqrt ((1 - γ) ^ 2 * eucSqNorm (r₁ - r₂)) := by
              rw [← Real.sqrt_mul (sq_nonneg (1 - γ))]
      _ ≤ Real.sqrt (eucSqNorm (gadMap γ p r₁ - gadMap γ p r₂)) := Real.sqrt_le_sqrt hsq
  unfold blochTraceDist
  linarith

/-- Strict contraction below the equatorial ceiling `√(1 - γ)` whenever `0 < γ < 1` and the two
input states differ along the longitudinal `z`-axis. -/
theorem gadStrictContractionOfNonzeroZDiff {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {r₁ r₂ : BlochVec} (hz : r₁ 2 ≠ r₂ 2) :
    blochTraceDist (gadMap γ p r₁) (gadMap γ p r₂) <
      Real.sqrt (1 - γ) * blochTraceDist r₁ r₂ := by
  have h1γ : 0 < 1 - γ := by linarith
  have hzsq : 0 < (r₁ 2 - r₂ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz)
  have hdef : 0 < γ * (1 - γ) * (r₁ 2 - r₂ 2) ^ 2 := by positivity
  have hsq : eucSqNorm (gadMap γ p r₁ - gadMap γ p r₂) <
      (1 - γ) * eucSqNorm (r₁ - r₂) := by
    rw [gadDiffSqNormDeficit (le_of_lt hγ1) r₁ r₂]
    linarith
  have hsqrt : eucNorm (gadMap γ p r₁ - gadMap γ p r₂) <
      Real.sqrt (1 - γ) * eucNorm (r₁ - r₂) := by
    unfold eucNorm
    calc
      Real.sqrt (eucSqNorm (gadMap γ p r₁ - gadMap γ p r₂))
          < Real.sqrt ((1 - γ) * eucSqNorm (r₁ - r₂)) :=
            Real.sqrt_lt_sqrt (eucSqNormNonneg _) hsq
      _ = Real.sqrt (1 - γ) * Real.sqrt (eucSqNorm (r₁ - r₂)) :=
            Real.sqrt_mul (le_of_lt h1γ) _
  unfold blochTraceDist
  linarith

/-- Pairwise trace-distance contraction across `L` hops of the GAD channel. -/
theorem gadIterPairwiseContraction {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) (r₁ r₂ : BlochVec) :
    blochTraceDist (gadIter γ p L r₁) (gadIter γ p L r₂) ≤
      Real.sqrt ((1 - γ) ^ L) * blochTraceDist r₁ r₂ := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hpow0 : 0 ≤ (1 - γ) ^ L := pow_nonneg h1γ L
  have hpow1 : (1 - γ) ^ L ≤ 1 := pow_le_one₀ h1γ (by linarith)
  rw [gadIterEqSingleStep hγ1 L r₁, gadIterEqSingleStep hγ1 L r₂]
  have hc := gadTraceDistContraction (γ := 1 - (1 - γ) ^ L) (p := p)
    (by linarith) (by linarith) r₁ r₂
  have hsub : 1 - (1 - (1 - γ) ^ L) = (1 - γ) ^ L := by ring
  simpa only [hsub] using hc

/-- Convergence of an arbitrary Bloch vector to the thermal fixed point `![0, 0, 2 * p - 1]`
across `L` hops of the GAD channel. -/
theorem gadIterToThermalBound {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) (r : BlochVec) :
    blochTraceDist (gadIter γ p L r) (thermalFixedVec p) ≤
      Real.sqrt ((1 - γ) ^ L) * blochTraceDist r (thermalFixedVec p) := by
  have hc := gadIterPairwiseContraction (p := p) hγ0 hγ1 L r (thermalFixedVec p)
  rwa [gadIterThermalFixedPoint] at hc

/-- Combined `L`-hop iterated thermalization bound: pairwise contraction and exponential
convergence to the thermal fixed point `![0, 0, 2 * p - 1]`. -/
theorem gadIteratedThermalization {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) (r₁ r₂ r : BlochVec) :
    blochTraceDist (gadIter γ p L r₁) (gadIter γ p L r₂) ≤
        Real.sqrt ((1 - γ) ^ L) * blochTraceDist r₁ r₂ ∧
      blochTraceDist (gadIter γ p L r) (thermalFixedVec p) ≤
        Real.sqrt ((1 - γ) ^ L) * blochTraceDist r (thermalFixedVec p) :=
  ⟨gadIterPairwiseContraction hγ0 hγ1 L r₁ r₂, gadIterToThermalBound hγ0 hγ1 L r⟩

/-- For partial damping `γ < 1`, `gadMap γ p` is injective on exact Bloch vectors. -/
theorem gadMapInjective {γ p : ℝ} (hγ1 : γ < 1) :
    Function.Injective (gadMap γ p) := by
  intro r₁ r₂ h
  have h1γ : 0 < 1 - γ := by linarith
  have hsqrt : Real.sqrt (1 - γ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1γ)
  have h1γne : 1 - γ ≠ 0 := ne_of_gt h1γ
  apply blochVecExt
  · have h0 := congrFun h 0
    rw [gadMapApplyZero, gadMapApplyZero] at h0
    exact mul_left_cancel₀ hsqrt h0
  · have h1 := congrFun h 1
    rw [gadMapApplyOne, gadMapApplyOne] at h1
    exact mul_left_cancel₀ hsqrt h1
  · have h2 := congrFun h 2
    rw [gadMapApplyTwo, gadMapApplyTwo] at h2
    have hmul : (1 - γ) * r₁ 2 = (1 - γ) * r₂ 2 := by linarith
    exact mul_left_cancel₀ h1γne hmul

/-- Contrast to full damping: for `γ < 1`, noiseless exact Bloch-vector observation has no
`FiniteLog.PrefixSplit` for any predicate `P`, even though single-shot trace-distance
distinguishability shrinks by `√(1 - γ)`. -/
theorem gadPartialDampingNoPrefixSplit {γ p : ℝ} (hγ1 : γ < 1)
    (P : BlochVec → Prop) (T : Nat) :
    ¬ PrefixSplit (fun _ r => gadMap γ p r) IsBlochState P T := by
  rintro ⟨g, b, _, _, hEq, hPg, hNotPb⟩
  exact hNotPb (gadMapInjective hγ1 hEq ▸ hPg)

/-- At full damping `γ = 1`, post-channel trace distance vanishes identically. -/
theorem gadFullDampingTraceDistZero (p : ℝ) (r₁ r₂ : BlochVec) :
    blochTraceDist (gadMap 1 p r₁) (gadMap 1 p r₂) = 0 := by
  rw [gadMapOne, gadMapOne, blochTraceDistSelf]

/-- Full-damping collapse (`γ = 1`): every input maps to `thermalFixedVec p`, trace distance
vanishes, and `zPlus` vs. `zMinus` forms an exact `Dao.Core.Kernel.FiniteLog.PrefixSplit`
that blinds every `SoundAlarm` on post-channel outputs and refutes `ExactPrefixCert`. -/
theorem gadFullDampingPrefixSplit (p : ℝ) (T : Nat) :
    (∀ r : BlochVec, gadMap 1 p r = thermalFixedVec p) ∧
      (∀ r₁ r₂ : BlochVec, blochTraceDist (gadMap 1 p r₁) (gadMap 1 p r₂) = 0) ∧
      PrefixSplit (fun _ r => gadMap 1 p r) IsBlochState (fun r => r = zPlus) T ∧
      (∀ alarm : BlochVec → Bool,
        SoundAlarm (fun _ r => gadMap 1 p r) IsBlochState (fun r => r = zPlus) T alarm →
          alarm (gadMap 1 p zMinus) = false) ∧
      ¬ ExactPrefixCert (fun _ r => gadMap 1 p r) IsBlochState (fun r => r = zPlus) T := by
  have hsplit : PrefixSplit (fun _ r => gadMap 1 p r) IsBlochState (fun r => r = zPlus) T := by
    refine ⟨zPlus, zMinus, zPlusIsBlochState, zMinusIsBlochState, ?_, rfl, ?_⟩
    · dsimp only
      rw [gadMapOne, gadMapOne]
    · exact fun h => zPlusNeZMinus h.symm
  refine ⟨gadMapOne p, gadFullDampingTraceDistZero p, hsplit, ?_, splitRefutesExactCert hsplit⟩
  intro alarm hsound
  exact soundAlarmPassesMate (prefixOf := fun _ r => gadMap 1 p r) (D := IsBlochState)
    (Safe := fun r => r = zPlus) (T := T) zPlusIsBlochState rfl
    (by dsimp only; rw [gadMapOne, gadMapOne]) alarm hsound

/-! ## 3. Equatorial Coherence vs. Computational-Basis Separation -/

/-- Any unit equatorial antipodal pair `(r, -r)` with `r 2 = 0` and `eucSqNorm r = 1` attains
exact post-channel trace distance `√(1 - γ)`. -/
theorem gadEquatorialAntipodalTraceDist {γ p : ℝ} (hγ1 : γ ≤ 1) {r : BlochVec}
    (hr : eucSqNorm r = 1) (hz : r 2 = 0) :
    blochTraceDist (gadMap γ p r) (gadMap γ p (-r)) = Real.sqrt (1 - γ) := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hxy : (r 0) ^ 2 + (r 1) ^ 2 = 1 := by
    rw [eucSqNormFin3, hz] at hr
    linarith
  have hsq : eucSqNorm (gadMap γ p r - gadMap γ p (-r)) = 4 * (1 - γ) := by
    rw [gadDiffSqNormEq hγ1 r (-r)]
    simp only [Pi.neg_apply, hz, neg_zero, sub_zero, sub_neg_eq_add]
    have hsum : (r 0 + r 0) ^ 2 + (r 1 + r 1) ^ 2 = 4 * ((r 0) ^ 2 + (r 1) ^ 2) := by ring
    rw [hsum, hxy]
    ring
  unfold blochTraceDist eucNorm
  rw [hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  ring

/-- Exact post-channel trace distance for antipodal equatorial states `xPlus`, `xMinus`. -/
theorem gadEquatorialTraceDist {γ p : ℝ} (hγ1 : γ ≤ 1) :
    blochTraceDist (gadMap γ p xPlus) (gadMap γ p xMinus) = Real.sqrt (1 - γ) := by
  have hneg : xMinus = -xPlus := by
    ext i
    fin_cases i <;> simp [xPlus, xMinus]
  rw [hneg]
  exact gadEquatorialAntipodalTraceDist hγ1
    (by rw [eucSqNormFin3]; simp [xPlus]) (by simp [xPlus])

/-- Exact post-channel trace distance for antipodal equatorial states `yPlus`, `yMinus`. -/
theorem gadEquatorialYTraceDist {γ p : ℝ} (hγ1 : γ ≤ 1) :
    blochTraceDist (gadMap γ p yPlus) (gadMap γ p yMinus) = Real.sqrt (1 - γ) := by
  have hneg : yMinus = -yPlus := by
    ext i
    fin_cases i <;> simp [yPlus, yMinus]
  rw [hneg]
  exact gadEquatorialAntipodalTraceDist hγ1
    (by rw [eucSqNormFin3]; simp [yPlus]) (by simp [yPlus])

/-- Exact post-channel trace distance for computational-basis states `zPlus`, `zMinus`. -/
theorem gadZBasisTraceDist {γ p : ℝ} (hγ1 : γ ≤ 1) :
    blochTraceDist (gadMap γ p zPlus) (gadMap γ p zMinus) = 1 - γ := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hsq : eucSqNorm (gadMap γ p zPlus - gadMap γ p zMinus) = (2 * (1 - γ)) ^ 2 := by
    rw [gadDiffSqNormEq hγ1 zPlus zMinus]
    simp [zPlus, zMinus]
    ring
  unfold blochTraceDist eucNorm
  rw [hsq, Real.sqrt_sq (by linarith)]
  ring

/-- Exact `L`-hop trace distance for equatorial states `xPlus`, `xMinus`. -/
theorem gadIterEquatorialTraceDist {γ p : ℝ} (hγ1 : γ ≤ 1) (L : ℕ) :
    blochTraceDist (gadIter γ p L xPlus) (gadIter γ p L xMinus) = Real.sqrt ((1 - γ) ^ L) := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hpow0 : 0 ≤ (1 - γ) ^ L := pow_nonneg h1γ L
  rw [gadIterEqSingleStep hγ1 L xPlus, gadIterEqSingleStep hγ1 L xMinus]
  have h := gadEquatorialTraceDist (γ := 1 - (1 - γ) ^ L) (p := p) (by linarith)
  have hsub : 1 - (1 - (1 - γ) ^ L) = (1 - γ) ^ L := by ring
  simpa only [hsub] using h

/-- Exact `L`-hop trace distance for computational-basis states `zPlus`, `zMinus`. -/
theorem gadIterZBasisTraceDist {γ p : ℝ} (hγ1 : γ ≤ 1) (L : ℕ) :
    blochTraceDist (gadIter γ p L zPlus) (gadIter γ p L zMinus) = (1 - γ) ^ L := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hpow0 : 0 ≤ (1 - γ) ^ L := pow_nonneg h1γ L
  rw [gadIterEqSingleStep hγ1 L zPlus, gadIterEqSingleStep hγ1 L zMinus]
  have h := gadZBasisTraceDist (γ := 1 - (1 - γ) ^ L) (p := p) (by linarith)
  have hsub : 1 - (1 - (1 - γ) ^ L) = (1 - γ) ^ L := by ring
  simpa only [hsub] using h

/-- Core scalar separation: `1 - γ < √(1 - γ)` for every `0 < γ < 1`. -/
theorem oneSubLtSqrtOneSub {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 - γ < Real.sqrt (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hsq : (1 - γ) ^ 2 < 1 - γ := by nlinarith
  calc
    1 - γ = Real.sqrt ((1 - γ) ^ 2) := (Real.sqrt_sq (le_of_lt h1γ)).symm
    _ < Real.sqrt (1 - γ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Iterated scalar separation: `(1 - γ) ^ L < √((1 - γ) ^ L)` for every `0 < γ < 1` and
`L ≥ 1`. -/
theorem powOneSubLtSqrtPow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {L : ℕ} (hL : 1 ≤ L) :
    (1 - γ) ^ L < Real.sqrt ((1 - γ) ^ L) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hpow0 : 0 < (1 - γ) ^ L := pow_pos h1γ L
  have hpow1 : (1 - γ) ^ L < 1 := pow_lt_one₀ (le_of_lt h1γ) (by linarith) (by omega)
  have hsq : ((1 - γ) ^ L) ^ 2 < (1 - γ) ^ L := by nlinarith
  calc
    (1 - γ) ^ L = Real.sqrt (((1 - γ) ^ L) ^ 2) := (Real.sqrt_sq (le_of_lt hpow0)).symm
    _ < Real.sqrt ((1 - γ) ^ L) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- **Equatorial coherence vs. computational-basis separation.** Under `gadMap γ p`:
1. Exact trace distances are `√(1 - γ)` for `(xPlus, xMinus)` and `1 - γ` for `(zPlus, zMinus)`.
2. For every nontrivial damping `0 < γ < 1`, equatorial encoding strictly outperforms
   computational-basis encoding (`1 - γ < √(1 - γ)`).
3. At `γ = 0` both equal `1`, and at `γ = 1` both collapse to `0`. -/
theorem gadEquatorialBeatsZBasis (p : ℝ) :
    (∀ γ, 0 ≤ γ → γ ≤ 1 →
      blochTraceDist (gadMap γ p xPlus) (gadMap γ p xMinus) = Real.sqrt (1 - γ) ∧
        blochTraceDist (gadMap γ p zPlus) (gadMap γ p zMinus) = 1 - γ) ∧
      (∀ γ, 0 < γ → γ < 1 →
        blochTraceDist (gadMap γ p zPlus) (gadMap γ p zMinus) <
          blochTraceDist (gadMap γ p xPlus) (gadMap γ p xMinus)) ∧
      (blochTraceDist (gadMap 0 p xPlus) (gadMap 0 p xMinus) = 1 ∧
        blochTraceDist (gadMap 0 p zPlus) (gadMap 0 p zMinus) = 1) ∧
      (blochTraceDist (gadMap 1 p xPlus) (gadMap 1 p xMinus) = 0 ∧
        blochTraceDist (gadMap 1 p zPlus) (gadMap 1 p zMinus) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ _ hγ1
    exact ⟨gadEquatorialTraceDist hγ1, gadZBasisTraceDist hγ1⟩
  · intro γ hγ0 hγ1
    rw [gadZBasisTraceDist (le_of_lt hγ1), gadEquatorialTraceDist (le_of_lt hγ1)]
    exact oneSubLtSqrtOneSub hγ0 hγ1
  · constructor
    · rw [gadEquatorialTraceDist (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num
    · rw [gadZBasisTraceDist (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num
  · constructor
    · rw [gadEquatorialTraceDist (le_refl 1)]
      norm_num
    · rw [gadZBasisTraceDist (le_refl 1)]
      norm_num

/-- Multi-hop equatorial vs. computational-basis separation: for every `0 < γ < 1` and `L ≥ 1`,
equatorial encoding retains strictly larger trace distance `(1 - γ) ^ L < √((1 - γ) ^ L)`. -/
theorem gadIterEquatorialBeatsZBasis {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {L : ℕ} (hL : 1 ≤ L) :
    blochTraceDist (gadIter γ p L zPlus) (gadIter γ p L zMinus) <
      blochTraceDist (gadIter γ p L xPlus) (gadIter γ p L xMinus) := by
  rw [gadIterZBasisTraceDist (le_of_lt hγ1) L, gadIterEquatorialTraceDist (le_of_lt hγ1) L]
  exact powOneSubLtSqrtPow hγ0 hγ1 hL

/-- Global optimality of antipodal equatorial encoding: `(xPlus, xMinus)` attains the maximum
possible single-hop post-channel trace distance over all pairs of qubit Bloch states. -/
theorem gadEquatorialAttainsTraceDistMax {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {r₁ r₂ : BlochVec} (h₁ : IsBlochState r₁) (h₂ : IsBlochState r₂) :
    blochTraceDist (gadMap γ p r₁) (gadMap γ p r₂) ≤
      blochTraceDist (gadMap γ p xPlus) (gadMap γ p xMinus) := by
  rw [gadEquatorialTraceDist hγ1]
  calc
    blochTraceDist (gadMap γ p r₁) (gadMap γ p r₂)
        ≤ Real.sqrt (1 - γ) * blochTraceDist r₁ r₂ := gadTraceDistContraction hγ0 hγ1 r₁ r₂
    _ ≤ Real.sqrt (1 - γ) * 1 :=
        mul_le_mul_of_nonneg_left (blochTraceDistLeOne h₁ h₂) (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 - γ) := mul_one _

/-- Multi-hop global optimality of antipodal equatorial encoding across `L` hops. -/
theorem gadIterEquatorialAttainsTraceDistMax {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) {r₁ r₂ : BlochVec} (h₁ : IsBlochState r₁) (h₂ : IsBlochState r₂) :
    blochTraceDist (gadIter γ p L r₁) (gadIter γ p L r₂) ≤
      blochTraceDist (gadIter γ p L xPlus) (gadIter γ p L xMinus) := by
  rw [gadIterEquatorialTraceDist hγ1 L]
  calc
    blochTraceDist (gadIter γ p L r₁) (gadIter γ p L r₂)
        ≤ Real.sqrt ((1 - γ) ^ L) * blochTraceDist r₁ r₂ :=
          gadIterPairwiseContraction hγ0 hγ1 L r₁ r₂
    _ ≤ Real.sqrt ((1 - γ) ^ L) * 1 :=
        mul_le_mul_of_nonneg_left (blochTraceDistLeOne h₁ h₂) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 - γ) ^ L) := mul_one _

end Dao.Analysis.Quantum.AmplitudeDampingCapacity
