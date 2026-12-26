import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unfolding
import Dao.Core.Meta
import Dao.Analysis.Dynamics.ContractionAndTracking
import Dao.Analysis.Dynamics.DescentAndInvariance
import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Geometry.EuclideanProjection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Residual Streams, RMSNorm, AdamW and Edge of Stability

**Main theorem.** `preRmsNormSphereInvariance`: any positive `0`-homogeneous functional has radial-orthogonal gradient, yielding spherical equilibrium under normalized gradient updates.

**Main theorem.** `edgeOfStabilityInstabilityWall`: on the quadratic objective with `η > 2 / β`, gradient descent diverges geometrically, while `0 < η < 2 / L` yields smooth descent.

Mathlib domain module
distilling residual stream normalization, optimizer spherical equilibria, edge-of-stability walls,
and two-timescale plasticity bounds directly onto `Dao.Core` and `Dao.Analysis`:

1. `preRmsNormSphereInvariance` (refines
   `Dao.Analysis.Dynamics.DescentAndInvariance.sphereNormInvariance`):
   positive `0`-homogeneity of `rmsNormalize`, exact `√d` sphere projection (`0 < d, x ≠ 0`),
   and radial orthogonality `eucDot g w = 0` via `zeroHomogeneousScaleInvariant`.
2. `biasedQuadAndPreNormNotHomogeneous` (`@[pillar P2 obstruction]`):
   for `bias ≠ 0`, `biasedQuadObj` is not scale invariant, and its gradient is not orthogonal to `w`
   at one point. The proof never uses `bias ≠ 0`, so the bias is not shown to be the cause. A
   Pre-RMSNorm residual block whose branch is nonzero at some `x ≠ 0` is not positively homogeneous
   of any degree `L > 0` at that `x`.
3. `multilayerRmsNormEnvelope`:
   multi-layer Pre-RMSNorm residual stack additive norm band vs. unbounded step / exponential
   unnormalized blowup / contractive collapse.
4. `adamwSphericalEquilibrium` (compatibility alias for
   `Dao.Analysis.Dynamics.DescentAndInvariance.sphereNormInvariance`):
   unique spherical radius equilibrium `sStar` and angular step `√(η * lam * (2 - η * lam))` vs.
   zero-damping (`lam = 0`) norm inflation.
5. `edgeOfStabilityInstabilityWall` (refines
   `Dao.Analysis.Dynamics.DescentAndInvariance.overshootInstabilityWall`):
   instantiates `overshootInstabilityWall` (`η > 2 / β` geometric divergence on `quadObj`),
   an exact period-2 orbit from one chosen start when `2 / η < a`, with constant positive loss, and
   smooth descent regime `0 < η < 2 / L` via `smoothStepDescent`.
6. `twoTimescaleRetentionTube` (compatibility alias for
   `Dao.Analysis.Dynamics.ContractionAndTracking.twoTimescaleDecouplingBound`):
   fast/slow plasticity tracking vs. frozen-retention drift escape, paired with
   `twoTimescaleDisturbedPrefixEscapeWall` (`验 ⊭`, via `Dao.Core.Kernel.FiniteLog`).
-/

namespace Dao.Learning.Neural.ResidualAndNorm

open scoped BigOperators Topology
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Dynamics.DescentAndInvariance
open Dao.Analysis.Dynamics.ContractionAndTracking

/-! ## §1. Pre-RMSNorm Sphere Invariance & Non-Homogeneity Wall -/

/-- Explicit Pre-RMSNorm residual block `x ↦ x + g (rmsNormalize x)`. -/
noncomputable def preRmsNormBlock {d : ℕ} (g : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) : Fin d → ℝ :=
  x + g (rmsNormalize x)

/-- **`P2` Pre-RMSNorm Sphere Invariance (`preRmsNormSphereInvariance`):**
positive `0`-homogeneity of `rmsNormalize`, exact `eucNorm (rmsNormalize x) = √d` sphere
projection (`0 < d`, `x ≠ 0`), and radial orthogonality `eucDot g w = 0` via
`Dao.Analysis.Dynamics.ContractionAndTracking.zeroHomogeneousScaleInvariant`, paired with Pythagorean recursion from
`Dao.Analysis.Dynamics.DescentAndInvariance.sphereNormInvariance`. -/
@[pillar P2 construction, refines Dao.Analysis.Dynamics.DescentAndInvariance.sphereNormInvariance]
theorem preRmsNormSphereInvariance {d : ℕ}
    (Φ : (Fin d → ℝ) → ℝ) (w g : Fin d → ℝ)
    (hScale : ∀ c : ℝ, 0 < c → Φ (c • w) = Φ w)
    (hDeriv : HasDerivAt (fun c : ℝ => Φ (c • w)) (eucDot g w) 1)
    (η lam : ℝ) :
    eucDot g w = 0 ∧
    (∀ (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (c : ℝ),
      0 < c → F (rmsNormalize (c • x)) = F (rmsNormalize x)) ∧
    (0 < d → w ≠ 0 → eucNorm (rmsNormalize w) = Real.sqrt (d : ℝ)) ∧
    (eucSqNorm ((1 - η * lam) • w - η • g) =
      (1 - η * lam) ^ 2 * eucSqNorm w + η ^ 2 * eucSqNorm g) := by
  obtain ⟨hOrth, hHom, hSphere⟩ := zeroHomogeneousScaleInvariant Φ w g hScale hDeriv
  have hPyth := (sphereNormInvariance η lam w g hOrth).1
  exact ⟨hOrth, hHom, hSphere, hPyth⟩

/-- Biased 1D quadratic objective `w ↦ (1 / 2) * (w 0 + bias)^2`. -/
noncomputable def biasedQuadObj (bias : ℝ) (w : Fin 1 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (w 0 + bias) ^ 2

/-- Gradient of `biasedQuadObj bias` at `w`. -/
def biasedQuadGrad (bias : ℝ) (w : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ => w 0 + bias

/-- **`P2` Non-Homogeneity Breaks Scale Invariance (`biasedQuadAndPreNormNotHomogeneous`):**
1. At `w := ![|bias| + 1]`, `biasedQuadObj bias` is not positively `0`-homogeneous and the radial
   inner product `eucDot (biasedQuadGrad bias w) w` is not zero. The premise `_hBias` is unused:
   this holds for `bias = 0` too, so the bias is not shown to be the cause.
2. Any Pre-RMSNorm residual block `preRmsNormBlock g` with `x ≠ 0` and `g (rmsNormalize x) ≠ 0`
   breaks positive `L`-homogeneity for every `L > 0`. -/
@[pillar P2 obstruction]
theorem biasedQuadAndPreNormNotHomogeneous {bias : ℝ} (_hBias : bias ≠ 0) :
    (let w : Fin 1 → ℝ := fun _ => |bias| + 1
     ¬ (∀ c : ℝ, 0 < c → biasedQuadObj bias (c • w) = biasedQuadObj bias w) ∧
     HasDerivAt (fun c : ℝ => biasedQuadObj bias (c • w))
       (eucDot (biasedQuadGrad bias w) w) 1 ∧
     eucDot (biasedQuadGrad bias w) w ≠ 0) ∧
    (∀ {d : ℕ} (g : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ),
      x ≠ 0 → g (rmsNormalize x) ≠ 0 →
      ¬ ∃ L : ℝ, 0 < L ∧ ∀ c : ℝ, 0 < c →
        preRmsNormBlock g (c • x) = c ^ L • preRmsNormBlock g x) := by
  refine ⟨?_, ?_⟩
  · intro w
    have hwPos : 0 < w 0 := by
      dsimp [w]
      linarith [abs_nonneg bias]
    have hSumPos : 0 < w 0 + bias := by
      dsimp [w]
      have h1 : -|bias| ≤ bias := neg_abs_le bias
      linarith
    have hDotEq : eucDot (biasedQuadGrad bias w) w = (w 0 + bias) * w 0 := by
      unfold eucDot biasedQuadGrad
      rw [Fin.sum_univ_one]
    have hDotNe : eucDot (biasedQuadGrad bias w) w ≠ 0 := by
      rw [hDotEq]
      exact mul_ne_zero hSumPos.ne' hwPos.ne'
    have hDeriv : HasDerivAt (fun c : ℝ => biasedQuadObj bias (c • w))
        (eucDot (biasedQuadGrad bias w) w) 1 := by
      have hFun : (fun c : ℝ => biasedQuadObj bias (c • w)) =
          fun c : ℝ => (1 / 2 : ℝ) * (c * w 0 + bias) ^ 2 := by
        funext c
        simp [biasedQuadObj, Pi.smul_apply, smul_eq_mul]
      rw [hFun, hDotEq]
      have hLin : HasDerivAt (fun c : ℝ => c * w 0 + bias) (w 0) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).mul_const (w 0)).add_const bias
      have hSq := (hLin.pow 2).const_mul (1 / 2 : ℝ)
      convert hSq using 1
      simp only [Nat.reduceSub, pow_one]
      ring
    have hNotHom : ¬ (∀ c : ℝ, 0 < c → biasedQuadObj bias (c • w) = biasedQuadObj bias w) := by
      intro hScale
      have hOrth := (zeroHomogeneousScaleInvariant (biasedQuadObj bias) w
        (biasedQuadGrad bias w) hScale hDeriv).1
      exact hDotNe hOrth
    exact ⟨hNotHom, hDeriv, hDotNe⟩
  · intro d g x hx hg
    rintro ⟨L, _, hHom⟩
    let y := g (rmsNormalize x)
    have hScale : ∀ c : ℝ, 0 < c → c • x + y = c ^ L • (x + y) := by
      intro c hc
      have hEq := hHom c hc
      unfold preRmsNormBlock at hEq
      rw [rmsNormalizeScaleInvariant x hc] at hEq
      exact hEq
    have h2 : (2 : ℝ) • x + y = (2 : ℝ) ^ L • (x + y) := hScale 2 (by norm_num)
    have h4 : (4 : ℝ) • x + y = (4 : ℝ) ^ L • (x + y) := hScale 4 (by norm_num)
    have h8 : (8 : ℝ) • x + y = (8 : ℝ) ^ L • (x + y) := hScale 8 (by norm_num)
    let α : ℝ := (2 : ℝ) ^ L
    have h4α : (4 : ℝ) ^ L = α * α := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    have h8α : (8 : ℝ) ^ L = α * (α * α) := by
      rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), h4α]
    have h2x : (2 : ℝ) • x = (α * α - α) • (x + y) := by
      ext i
      have h2i := congrFun h2 i
      have h4i := congrFun h4 i
      rw [h4α] at h4i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2i h4i ⊢
      linarith
    have h4x : (4 : ℝ) • x = (2 * α) • x := by
      ext i
      have h4i := congrFun h4 i
      have h8i := congrFun h8 i
      have h2xi := congrFun h2x i
      rw [h4α] at h4i
      rw [h8α] at h8i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4i h8i h2xi ⊢
      have hDiff : (4 : ℝ) * x i = α * ((α * α - α) * (x i + y i)) := by
        calc
          (4 : ℝ) * x i = (8 * x i + y i) - (4 * x i + y i) := by ring
          _ = α * (α * α) * (x i + y i) - (α * α) * (x i + y i) := by rw [h8i, h4i]
          _ = α * ((α * α - α) * (x i + y i)) := by ring
      rw [← h2xi] at hDiff
      linarith
    have hα2 : α = 2 := by
      have hEx : ∃ i : Fin d, x i ≠ 0 := by
        by_contra hAll
        apply hx
        ext i
        by_contra hi
        exact hAll ⟨i, hi⟩
      obtain ⟨i₀, hi₀⟩ := hEx
      have h4xi := congrFun h4x i₀
      simp only [Pi.smul_apply, smul_eq_mul] at h4xi
      have hZero : (4 - 2 * α) * x i₀ = 0 := by linarith
      rcases mul_eq_zero.mp hZero with h42 | hxi
      · linarith
      · exact False.elim (hi₀ hxi)
    apply hg
    ext i
    have h2i := congrFun h2 i
    rw [show (2 : ℝ) ^ L = 2 from hα2] at h2i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2i ⊢
    linarith

/-! ## §2. Multi-Layer Pre-RMSNorm Residual Norm Envelope -/

/-- Recursive `L`-layer Pre-RMSNorm residual stack `h_{k+1} = h_k + f_k (rmsNormalize h_k)`. -/
noncomputable def preRmsStack {L d : ℕ}
    (f : Fin L → (Fin d → ℝ) → (Fin d → ℝ)) :
    ℕ → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, x => x
  | k + 1, x =>
    if hk : k < L then
      preRmsNormBlock (f ⟨k, hk⟩) (preRmsStack f k x)
    else
      preRmsStack f k x

/-- Recursive prefix sum of per-layer sublayer norm bounds `B : Fin L → ℝ`. -/
def branchBoundPrefixSum {L : ℕ} (B : Fin L → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => branchBoundPrefixSum B k + if hk : k < L then B ⟨k, hk⟩ else 0

private theorem branchBoundPrefixSumEq {L : ℕ} (B : Fin L → ℝ) :
    ∀ m : ℕ, (hm : m ≤ L) →
      branchBoundPrefixSum B m = ∑ k : Fin m, B ⟨k.1, lt_of_lt_of_le k.2 hm⟩
  | 0, _ => by simp [branchBoundPrefixSum]
  | m + 1, hm => by
    have hmLt : m < L := hm
    simp only [branchBoundPrefixSum, dif_pos hmLt, Fin.sum_univ_castSucc, Fin.val_castSucc,
      Fin.val_last]
    rw [branchBoundPrefixSumEq B m (Nat.le_of_lt hmLt)]

private theorem preRmsStackStepBand {L d : ℕ}
    (f : Fin L → (Fin d → ℝ) → (Fin d → ℝ)) (B : Fin L → ℝ)
    (hBound : ∀ ℓ : Fin L, ∀ u : Fin d → ℝ, eucNorm (f ℓ (rmsNormalize u)) ≤ B ℓ)
    (x : Fin d → ℝ) :
    ∀ m : ℕ,
      eucNorm x - branchBoundPrefixSum B m ≤ eucNorm (preRmsStack f m x) ∧
      eucNorm (preRmsStack f m x) ≤ eucNorm x + branchBoundPrefixSum B m
  | 0 => by
    simp only [preRmsStack, branchBoundPrefixSum, sub_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩
  | m + 1 => by
    have ih := preRmsStackStepBand f B hBound x m
    by_cases hm : m < L
    · simp only [preRmsStack, branchBoundPrefixSum, dif_pos hm]
      set h := preRmsStack f m x
      set g := f ⟨m, hm⟩ (rmsNormalize h)
      have hg : eucNorm g ≤ B ⟨m, hm⟩ := hBound ⟨m, hm⟩ h
      have hUpper : eucNorm (h + g) ≤ eucNorm h + eucNorm g := eucNormAddLe h g
      have hLower : eucNorm h ≤ eucNorm (h + g) + eucNorm g := by
        have hEq : h = (h + g) - g := (add_sub_cancel_right h g).symm
        calc eucNorm h = eucNorm ((h + g) - g) := congrArg eucNorm hEq
          _ ≤ eucNorm (h + g) + eucNorm g := eucNormSubLe (h + g) g
      change eucNorm x - (branchBoundPrefixSum B m + B ⟨m, hm⟩) ≤ eucNorm (h + g) ∧
        eucNorm (h + g) ≤ eucNorm x + (branchBoundPrefixSum B m + B ⟨m, hm⟩)
      exact ⟨by linarith [ih.1, hLower, hg], by linarith [ih.2, hUpper, hg]⟩
    · simp only [preRmsStack, branchBoundPrefixSum, dif_neg hm, add_zero]
      exact ih

/-- Recursive `L`-step iteration of a map `step : α → α`. -/
def iterEndo {α : Type*} (step : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => step (iterEndo step k x)

/-- **Multi-Layer Pre-RMSNorm Envelope vs. Unbounded Blowup (`multilayerRmsNormEnvelope`):**
1. Pre-RMSNorm maps nonzero vectors (`0 < d`) onto radius `√d`, keeps `L`-layer residual stacks
   inside `[‖x‖₂ - ∑ B_ℓ, ‖x‖₂ + ∑ B_ℓ]`, and stays strictly bounded away from `0` whenever
   `∑ B_ℓ ≤ Λ < ‖x‖₂`.
2. Without sublayer bounds or normalization, a single unbounded block escapes `r_max` or collapses
   below `r_min`, unnormalized positive linear residuals explode past every `R`, and pure
   non-residual contractions decay below every `ε > 0`. -/
theorem multilayerRmsNormEnvelope {L d : ℕ} (hd : 0 < d)
    (f : Fin L → (Fin d → ℝ) → (Fin d → ℝ)) (B : Fin L → ℝ) {Λ : ℝ}
    (hBound : ∀ ℓ : Fin L, ∀ u : Fin d → ℝ, eucNorm (f ℓ (rmsNormalize u)) ≤ B ℓ)
    (hSum : (∑ ℓ : Fin L, B ℓ) ≤ Λ)
    (x : Fin d → ℝ) (hx : x ≠ 0) (hNonCollapse : Λ < eucNorm x)
    (rMin rMax R ε : ℝ) (hrMin : 0 < rMin) (hε : 0 < ε) :
    (eucNorm (rmsNormalize x) = Real.sqrt (d : ℝ) ∧
      eucNorm x - ∑ ℓ : Fin L, B ℓ ≤ eucNorm (preRmsStack f L x) ∧
      eucNorm (preRmsStack f L x) ≤ eucNorm x + ∑ ℓ : Fin L, B ℓ ∧
      0 < eucNorm x - Λ ∧
      eucNorm x - Λ ≤ eucNorm (preRmsStack f L x) ∧
      eucNorm (preRmsStack f L x) ≤ eucNorm x + Λ) ∧
    (∃ fBlow fZero : (Fin d → ℝ) → (Fin d → ℝ),
      rMax < eucNorm (preRmsNormBlock fBlow x) ∧
      eucNorm (preRmsNormBlock fZero x) < rMin) ∧
    (∀ β : ℝ, 0 < β → ∃ K : ℕ,
      R < eucNorm (iterEndo (fun h : Fin d → ℝ => h + β • h) K x)) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ K : ℕ,
      eucNorm (iterEndo (fun h : Fin d → ℝ => γ • h) K x) < ε) := by
  have hBand := preRmsStackStepBand f B hBound x L
  have hSumEq : branchBoundPrefixSum B L = ∑ ℓ : Fin L, B ℓ := by
    have h := branchBoundPrefixSumEq B L (le_refl L)
    exact h.trans (Finset.sum_congr rfl fun _ _ => rfl)
  rw [hSumEq] at hBand
  have hxNormPos : 0 < eucNorm x := eucNormPosOfNeZero hx
  let e0 : Fin d → ℝ := fun i => if i.1 = 0 then 1 else 0
  have he0Norm : eucNorm e0 = 1 := by
    dsimp only [e0]
    unfold eucNorm eucSqNorm eucDot
    have hsum : ∑ i : Fin d, (if i.1 = 0 then (1 : ℝ) else 0) *
        (if i.1 = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum, Real.sqrt_one]
  let cBig : ℝ := |rMax| + eucNorm x + 1
  have hcNn : 0 ≤ cBig := by positivity
  let fBlow : (Fin d → ℝ) → (Fin d → ℝ) := fun _ => cBig • e0
  let fZero : (Fin d → ℝ) → (Fin d → ℝ) := fun _ => -x
  have hBlow : rMax < eucNorm (preRmsNormBlock fBlow x) := by
    unfold preRmsNormBlock
    dsimp only [fBlow]
    have hTri : eucNorm (cBig • e0) ≤ eucNorm (x + cBig • e0) + eucNorm x := by
      have hEq : cBig • e0 = (x + cBig • e0) - x := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
      calc eucNorm (cBig • e0) = eucNorm ((x + cBig • e0) - x) := congrArg eucNorm hEq
        _ ≤ eucNorm (x + cBig • e0) + eucNorm x := eucNormSubLe _ _
    rw [eucNormSmul, abs_of_nonneg hcNn, he0Norm, mul_one] at hTri
    have hrm : rMax ≤ |rMax| := le_abs_self rMax
    linarith
  have hZero : eucNorm (preRmsNormBlock fZero x) < rMin := by
    unfold preRmsNormBlock
    dsimp only [fZero]
    have hEq : x + (-x) = (0 : Fin d → ℝ) := by
      ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; ring
    rw [hEq, eucNormZero]
    exact hrMin
  have hExp : ∀ β : ℝ, 0 < β → ∃ K : ℕ,
      R < eucNorm (iterEndo (fun h : Fin d → ℝ => h + β • h) K x) := by
    intro β hβ
    have hIter : ∀ K : ℕ, iterEndo (fun h : Fin d → ℝ => h + β • h) K x = (1 + β) ^ K • x := by
      intro K
      induction K with
      | zero => simp [iterEndo]
      | succ k ih =>
        dsimp only [iterEndo]
        rw [ih]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [pow_succ]
        ring
    have hBern : ∀ K : ℕ, 1 + (K : ℝ) * β ≤ (1 + β) ^ K := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have hMul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + β)
        have hNonneg : 0 ≤ (k : ℝ) * (β * β) := mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hβ.le hβ.le)
        push_cast
        nlinarith
    obtain ⟨K, hK⟩ := exists_nat_gt ((R / eucNorm x - 1) / β)
    have hMul : R / eucNorm x - 1 < (K : ℝ) * β := (div_lt_iff₀ hβ).mp hK
    have hPow : R / eucNorm x < (1 + β) ^ K := lt_of_lt_of_le (by linarith) (hBern K)
    have hR : R < (1 + β) ^ K * eucNorm x := (div_lt_iff₀ hxNormPos).mp hPow
    refine ⟨K, ?_⟩
    rw [hIter K, eucNormSmul, abs_of_nonneg (pow_nonneg (by linarith) K)]
    exact hR
  have hCol : ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ K : ℕ,
      eucNorm (iterEndo (fun h : Fin d → ℝ => γ • h) K x) < ε := by
    intro γ hγ0 hγ1
    have hIter : ∀ K : ℕ, iterEndo (fun h : Fin d → ℝ => γ • h) K x = γ ^ K • x := by
      intro K
      induction K with
      | zero => simp [iterEndo]
      | succ k ih =>
        dsimp only [iterEndo]
        rw [ih]
        ext i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [pow_succ]
        ring
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hxNormPos) hγ1
    have hMul : γ ^ K * eucNorm x < ε := (lt_div_iff₀ hxNormPos).mp hK
    refine ⟨K, ?_⟩
    rw [hIter K, eucNormSmul, abs_of_nonneg (pow_nonneg hγ0 K)]
    exact hMul
  refine ⟨⟨(rmsNormalizeNormEqSqrtDim hd hx).2, hBand.1, hBand.2,
      sub_pos.mpr hNonCollapse, by linarith [hBand.1, hSum], by linarith [hBand.2, hSum]⟩,
    ⟨fBlow, fZero, hBlow, hZero⟩, hExp, hCol⟩

/-! ## §3. AdamW Spherical Rotational Equilibrium -/

/-- **AdamW Spherical Equilibrium (`adamwSphericalEquilibrium`):**
1-line compatibility alias for `Dao.Analysis.Dynamics.DescentAndInvariance.sphereNormInvariance`. -/
theorem adamwSphericalEquilibrium {d : ℕ} (η lam : ℝ) (w g : Fin d → ℝ)
    (hOrth : eucDot g w = 0) :
    (eucSqNorm ((1 - η * lam) • w - η • g) =
      (1 - η * lam) ^ 2 * eucSqNorm w + η ^ 2 * eucSqNorm g) ∧
    (eucSqNorm (w - η • g) = eucSqNorm w + η ^ 2 * eucSqNorm g ∧
      (η ≠ 0 → g ≠ 0 → eucSqNorm w < eucSqNorm (w - η • g))) ∧
    (∀ gTilde : ℝ, 0 < η → 0 < lam → η * lam < 1 → 0 < gTilde →
      let κ : ℝ := η * lam * (2 - η * lam)
      let sStar : ℝ := η * gTilde / Real.sqrt κ
      let stepMap : ℝ → ℝ := fun s => (1 - η * lam) ^ 2 * s + η ^ 2 * gTilde ^ 2 / s
      0 < κ ∧ 0 < sStar ∧ stepMap sStar = sStar ∧
      (∀ s : ℝ, 0 < s → (stepMap s = s ↔ s = sStar)) ∧
      (∀ s : ℝ, 0 < s → s < sStar → s < stepMap s) ∧
      (∀ s : ℝ, sStar < s → stepMap s < s) ∧
      (η * gTilde / sStar = Real.sqrt κ)) ∧
    (∀ c : ℝ, 0 < η → 0 < lam → η * lam < 1 → 0 < c →
      let κ : ℝ := η * lam * (2 - η * lam)
      let sStarNorm : ℝ := η ^ 2 * c ^ 2 / κ
      let constStepMap : ℝ → ℝ := fun s => (1 - η * lam) ^ 2 * s + η ^ 2 * c ^ 2
      0 < sStarNorm ∧ constStepMap sStarNorm = sStarNorm ∧
      (∀ s : ℝ, constStepMap s - sStarNorm = (1 - η * lam) ^ 2 * (s - sStarNorm)) ∧
      (η * c / Real.sqrt sStarNorm = Real.sqrt κ)) :=
  sphereNormInvariance η lam w g hOrth

/-! ## §4. Edge-of-Stability Instability Wall, a Period-2 Orbit & Smooth Descent -/

/-- Non-homogeneous softening potential `softLoss a c x = (a / 2) * log (1 + (x - c)^2)`. -/
noncomputable def softLoss (a c x : ℝ) : ℝ :=
  (a / 2 : ℝ) * Real.log (1 + (x - c) ^ 2)

/-- First derivative `softGrad a c x = a * (x - c) / (1 + (x - c)^2)`. -/
noncomputable def softGrad (a c x : ℝ) : ℝ :=
  a * (x - c) / (1 + (x - c) ^ 2)

/-- Gradient-descent step `x - η * softGrad a c x` on `softLoss a c`. -/
noncomputable def softStep (η a c x : ℝ) : ℝ :=
  x - η * softGrad a c x

/-- Iterated gradient-descent trajectory on `softLoss a c`. -/
noncomputable def softGdIter (η a c : ℝ) : ℕ → ℝ → ℝ
  | 0, x₀ => x₀
  | t + 1, x₀ => softStep η a c (softGdIter η a c t x₀)

theorem softLossHasDerivAt (a c x : ℝ) :
    HasDerivAt (softLoss a c) (softGrad a c x) x := by
  have hSq : HasDerivAt (fun y : ℝ => (y - c) ^ 2) (2 * (x - c) ^ (2 - 1) * 1) x :=
    ((hasDerivAt_id x).sub_const c).fun_pow 2
  have hInner : HasDerivAt (fun y : ℝ => 1 + (y - c) ^ 2) (2 * (x - c)) x := by
    convert hSq.const_add 1 using 1
    simp only [Nat.reduceSub, pow_one]
    ring
  have hDenPos : 0 < 1 + (x - c) ^ 2 := by positivity
  have hLog := (hInner.log hDenPos.ne').const_mul (a / 2 : ℝ)
  convert hLog using 1
  unfold softGrad
  ring

private theorem softExactPeriod2Orbit {η a c : ℝ} (hη : 0 < η) (hThresh : 2 / η < a) :
    let r := Real.sqrt (η * a / 2 - 1)
    0 < r ∧ softStep η a c (c + r) = c - r ∧ softStep η a c (c - r) = c + r := by
  intro r
  have hTwoLt : 2 < η * a := by
    have h := (div_lt_iff₀ hη).mp hThresh
    linarith [mul_comm a η]
  have hRadPos : 0 < η * a / 2 - 1 := by linarith
  have hrPos : 0 < r := Real.sqrt_pos.mpr hRadPos
  have hrSq : r ^ 2 = η * a / 2 - 1 := Real.sq_sqrt hRadPos.le
  have hOnePlus : 1 + r ^ 2 = η * a / 2 := by linarith
  have hNe : η * a ≠ 0 := by linarith
  have hηNe : η ≠ 0 := hη.ne'
  have haNe : a ≠ 0 := right_ne_zero_of_mul hNe
  refine ⟨hrPos, ?_, ?_⟩
  · unfold softStep softGrad
    rw [add_sub_cancel_left, hOnePlus]
    field_simp [hηNe, haNe]
    ring
  · unfold softStep softGrad
    rw [sub_sub_cancel_left, neg_sq, hOnePlus]
    field_simp [hηNe, haNe]
    ring

private theorem softPeriod2OrbitParity {η a c : ℝ} (hη : 0 < η) (hLo : 2 / η < a) (t : ℕ) :
    let r := Real.sqrt (η * a / 2 - 1)
    softGdIter η a c t (c + r) = if t % 2 = 0 then c + r else c - r := by
  intro r
  obtain ⟨_, hPlus, hMinus⟩ := softExactPeriod2Orbit (c := c) hη hLo
  induction t with
  | zero => simp [softGdIter]
  | succ k ih =>
    change softStep η a c (softGdIter η a c k (c + r)) = _
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one k with hEven | hOdd
    · have hSuccMod : (k + 1) % 2 ≠ 0 := by omega
      rw [if_pos hEven, if_neg hSuccMod]
      exact hPlus
    · have hKNe : k % 2 ≠ 0 := by omega
      have hSuccMod : (k + 1) % 2 = 0 := by omega
      rw [if_neg hKNe, if_pos hSuccMod]
      exact hMinus

/-- **`P2` Edge-of-Stability Instability Wall (`edgeOfStabilityInstabilityWall`):**
1. **Quadratic overshoot divergence:** instantiates `Dao.Analysis.Dynamics.DescentAndInvariance.overshootInstabilityWall`
   for `0 < β` and `2 / β < η` on `quadObj β`.
2. **Non-homogeneous period-2 trap:** for `0 < η`, `2 / η < a`, `softGdIter` initialized at
   `c + √(η * a / 2 - 1)` enters an exact period-2 orbit `c ± √(η * a / 2 - 1)` trapping
   strictly positive loss `(a / 2) * log (η * a / 2) > 0` forever.
3. **Smooth descent regime:** for `0 < η < 2 / L` (`0 < L`), `Dao.Analysis.Dynamics.ContractionAndTracking.smoothStepDescent`
   guarantees `f (gradStep g η w) ≤ f w - η * (1 - L * η / 2) * eucSqNorm (g w)` with positive
   step coefficient `0 < η * (1 - L * η / 2)`. -/
@[pillar P2 obstruction, refines Dao.Analysis.Dynamics.DescentAndInvariance.overshootInstabilityWall]
theorem edgeOfStabilityInstabilityWall :
    (∀ {β η : ℝ}, 0 < β → 2 / β < η →
      let w₀ : Fin 1 → ℝ := fun _ => 1
      let iter : ℕ → Fin 1 → ℝ := fun T => Nat.rec w₀ (fun _ w => gradStep (quadGrad β) η w) T
      ConvexOn ℝ Set.univ (quadObj β) ∧
      isDiffGrad (quadObj β) (quadGrad β) ∧
      isBetaSmooth β (quadGrad β) ∧
      1 < |η * β - 1| ∧
      (∀ T : ℕ, eucNorm (iter T) = |η * β - 1| ^ T) ∧
      Filter.Tendsto (fun T : ℕ => eucNorm (iter T)) Filter.atTop Filter.atTop) ∧
    (∀ {η a c : ℝ}, 0 < η → 2 / η < a →
      let r := Real.sqrt (η * a / 2 - 1)
      let x₀ := c + r
      0 < r ∧
      0 < (a / 2 : ℝ) * Real.log (η * a / 2) ∧
      (∀ t : ℕ, softGdIter η a c t x₀ = if t % 2 = 0 then c + r else c - r) ∧
      (∀ t : ℕ, softLoss a c (softGdIter η a c t x₀) = (a / 2 : ℝ) * Real.log (η * a / 2))) ∧
    (∀ {d : ℕ} {L η : ℝ} {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)},
      0 < L → 0 < η → η < 2 / L →
      isDiffGrad f g → isBetaSmooth L g →
      0 < η * (1 - L * η / 2) ∧
      ∀ w : Fin d → ℝ, f (gradStep g η w) ≤ f w - η * (1 - L * η / 2) * eucSqNorm (g w)) := by
  refine ⟨fun hBeta hEta => overshootInstabilityWall hBeta hEta, ?_, ?_⟩
  · intro η a c hη hLo r x₀
    have hTwoLt : 2 < η * a := by
      have h := (div_lt_iff₀ hη).mp hLo
      linarith [mul_comm a η]
    have hRadNonneg : 0 ≤ η * a / 2 - 1 := by linarith
    have hHalfPos : 0 < a / 2 := by
      have hTwoDivPos : 0 < 2 / η := div_pos (by norm_num) hη
      linarith
    have hLossPos : 0 < (a / 2 : ℝ) * Real.log (η * a / 2) :=
      mul_pos hHalfPos (Real.log_pos (by linarith))
    have hOrb := softExactPeriod2Orbit (c := c) hη hLo
    refine ⟨hOrb.1, hLossPos, fun t => softPeriod2OrbitParity hη hLo t, fun t => ?_⟩
    have hParity := softPeriod2OrbitParity (c := c) hη hLo t
    have hSq : (softGdIter η a c t x₀ - c) ^ 2 = η * a / 2 - 1 := by
      dsimp only [x₀]
      rw [hParity]
      split_ifs
      · rw [add_sub_cancel_left]
        exact Real.sq_sqrt hRadNonneg
      · rw [sub_sub_cancel_left, neg_sq]
        exact Real.sq_sqrt hRadNonneg
    unfold softLoss
    rw [hSq, show 1 + (η * a / 2 - 1) = η * a / 2 by ring]
  · intro d L η f g hL hη hEtaLt hDiff hSmooth
    have hMul : L * η < 2 := by
      have h := (lt_div_iff₀ hL).mp hEtaLt
      linarith [mul_comm L η]
    have hCoeff : 0 < η * (1 - L * η / 2) := mul_pos hη (by linarith)
    exact ⟨hCoeff, (smoothStepDescent hDiff hSmooth).2.1 η⟩

/-! ## §5. Two-Timescale Retention Tube & a Late Escape That Prefixes Miss (`验 ⊭`) -/

/-- **Two-Timescale Plasticity Retention Tube (`twoTimescaleRetentionTube`):**
1-line compatibility alias for `Dao.Analysis.Dynamics.ContractionAndTracking.twoTimescaleDecouplingBound`. -/
theorem twoTimescaleRetentionTube :
    (∀ {αFast βFeedback ε coupling lam vFast vSlow q bFast Δ R : ℝ},
      0 ≤ vFast → 0 ≤ vSlow → 0 ≤ ε → 0 ≤ q → q < 1 →
      vFast * |αFast| + vSlow * (ε * |coupling|) ≤ q * vFast →
      vFast * |βFeedback| + vSlow * |lam| ≤ q * vSlow →
      (vFast * bFast + vSlow * Δ) / (1 - q) ≤ R →
      let proc := disturbedProcess (dualTrackingStep αFast βFeedback ε coupling lam)
        (fun u : ℝ × ℝ => |u.1| ≤ bFast ∧ |u.2| ≤ Δ)
      let guard := fun s : DualTrackingState => dualTrackingEnergy vFast vSlow s ≤ R
      ViabilityCert proc guard guard ∧
      (∀ s, guard s → ViabilityKernel proc guard s ∧
        Gfp (guardBoxOp (stepRel proc) guard) s)) ∧
    (∀ {αFast βFeedback Δ : ℝ}, 0 < Δ →
      ∀ (s₀ : DualTrackingState) (R : ℝ),
      (∃ t : ℕ,
        R < |(historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ (fun _ => (0, Δ)) t).2.1 -
             (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ (fun _ => (0, Δ)) t).2.2|) ∧
      ¬ ViabilityKernel
        (disturbedProcess (dualTrackingStep αFast βFeedback 0 0 1)
          (fun u : ℝ × ℝ => |u.1| ≤ 0 ∧ |u.2| ≤ Δ))
        (fun s : DualTrackingState => |s.2.1 - s.2.2| ≤ R) s₀) :=
  twoTimescaleDecouplingBound

/-- **Two-Timescale Disturbed Prefix Escape Wall (`twoTimescaleDisturbedPrefixEscapeWall`, `验 ⊭`):**
Under the frozen-retention dynamics `dualTrackingStep αFast βFeedback 0 0 1` with admissible
disturbance set `|u.1| ≤ 0 ∧ |u.2| ≤ Δ` (`0 < Δ`) starting from equilibrium `s₀ = (0, (0, 0))`,
the zero-disturbance schedule `uSafe t = (0, 0)` and the late-drift schedule
`uLate t = if t < N then (0, 0) else (0, Δ)` are both admissible and generate identical state
trajectories on `0 .. N`. Yet `uSafe` stays within `|slow - target| ≤ R` forever, while `uLate`
escapes past `R` in finite time via `twoTimescaleRetentionTube.2`. Hence every sound finite-prefix
alarm passes `trLate` and no prefix-closed certificate is both complete and sound. -/
theorem twoTimescaleDisturbedPrefixEscapeWall (αFast βFeedback Δ R : ℝ)
    (hΔ : 0 < Δ) (hR : 0 ≤ R) (N : ℕ) :
    let step := dualTrackingStep αFast βFeedback 0 0 1
    let adm : ℝ × ℝ → Prop := fun u => |u.1| ≤ 0 ∧ |u.2| ≤ Δ
    let s₀ : DualTrackingState := (0, (0, 0))
    let uSafe : ℕ → ℝ × ℝ := fun _ => (0, 0)
    let uLate : ℕ → ℝ × ℝ := fun t => if t < N then (0, 0) else (0, Δ)
    let trSafe := historyState step s₀ uSafe
    let trLate := historyState step s₀ uLate
    let isAdmTraj : (ℕ → DualTrackingState) → Prop :=
      fun tr => ∃ u : ℕ → ℝ × ℝ, (∀ t, adm (u t)) ∧ tr = historyState step s₀ u
    let prefixObs : ℕ → (ℕ → DualTrackingState) → (Fin (N + 1) → DualTrackingState) :=
      fun _ tr i => tr i.val
    let withinBand : (ℕ → DualTrackingState) → Prop :=
      fun tr => ∀ t : ℕ, |(tr t).2.1 - (tr t).2.2| ≤ R
    (∀ t, adm (uSafe t)) ∧ (∀ t, adm (uLate t)) ∧
    (∀ t ≤ N, trSafe t = trLate t) ∧
    prefixObs N trSafe = prefixObs N trLate ∧
    withinBand trSafe ∧
    (∃ tEsc : ℕ, R < |(trLate tEsc).2.1 - (trLate tEsc).2.2|) ∧
    (∀ alarm : (Fin (N + 1) → DualTrackingState) → Bool,
      Dao.Core.Kernel.FiniteLog.SoundAlarm prefixObs isAdmTraj withinBand N alarm →
      alarm (prefixObs N trLate) = false) ∧
    (∀ cert : (ℕ → DualTrackingState) → Prop,
      Closed (fun a b => prefixObs N a = prefixObs N b) cert →
      ¬ ((∀ tr, isAdmTraj tr → withinBand tr → cert tr) ∧
         (∀ tr, isAdmTraj tr → cert tr → withinBand tr))) := by
  intro step adm s₀ uSafe uLate trSafe trLate isAdmTraj prefixObs withinBand
  have hAdmUSafe : ∀ t, adm (uSafe t) := fun _ => ⟨by simp [uSafe], by simp [uSafe, hΔ.le]⟩
  have hAdmULate : ∀ t, adm (uLate t) := by
    intro t
    dsimp only [adm, uLate]
    split_ifs
    · exact ⟨by simp, by simp [hΔ.le]⟩
    · exact ⟨by simp, by simp [abs_of_pos hΔ]⟩
  have hSafeConst : ∀ t : ℕ, trSafe t = s₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show step (trSafe k) (uSafe k) = s₀
      rw [ih]
      simp [step, dualTrackingStep, s₀, uSafe]
  have hPrefixState : ∀ t ≤ N, trSafe t = trLate t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ k ih =>
      show step (trSafe k) (uSafe k) = step (trLate k) (uLate k)
      have hkLt : k < N := by omega
      have huEq : uSafe k = uLate k := by simp [uSafe, uLate, hkLt]
      rw [ih (Nat.le_of_lt hkLt), huEq]
  have hAgree : prefixObs N trSafe = prefixObs N trLate := by
    funext i
    exact hPrefixState i.val (Nat.le_of_lt_succ i.isLt)
  have hSafe : withinBand trSafe := fun t => by
    rw [hSafeConst t]
    simp [s₀, hR]
  have hShift : ∀ k : ℕ, trLate (N + k) = historyState step (trLate N) (fun _ => (0, Δ)) k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      have hEqIdx : N + (m + 1) = (N + m) + 1 := by omega
      rw [hEqIdx]
      show step (trLate (N + m)) (uLate (N + m)) =
        step (historyState step (trLate N) (fun _ => (0, Δ)) m) (0, Δ)
      have hNotLt : ¬ (N + m < N) := by omega
      have huEq : uLate (N + m) = (0, Δ) := by simp [uLate, hNotLt]
      rw [huEq, ih]
  obtain ⟨kEsc, hkEsc⟩ := (twoTimescaleRetentionTube.2 hΔ (trLate N) R).1
  have hEsc : ∃ tEsc : ℕ, R < |(trLate tEsc).2.1 - (trLate tEsc).2.2| :=
    ⟨N + kEsc, by rwa [hShift kEsc]⟩
  have hNotSafe : ¬ withinBand trLate := by
    intro hAll
    obtain ⟨tEsc, htEsc⟩ := hEsc
    exact not_lt_of_ge (hAll tEsc) htEsc
  have hAdmSafe : isAdmTraj trSafe := ⟨uSafe, hAdmUSafe, rfl⟩
  have hAdmLate : isAdmTraj trLate := ⟨uLate, hAdmULate, rfl⟩
  have hSplit : Dao.Core.Kernel.FiniteLog.PrefixSplit prefixObs isAdmTraj withinBand N :=
    ⟨trSafe, trLate, hAdmSafe, hAdmLate, hAgree, hSafe, hNotSafe⟩
  refine ⟨hAdmUSafe, hAdmULate, hPrefixState, hAgree, hSafe, hEsc, ?_, ?_⟩
  · intro alarm hSound
    exact Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate hAdmSafe hSafe hAgree alarm hSound
  · intro cert hClosed ⟨hComp, hSound⟩
    exact Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert hSplit cert hClosed ⟨hComp, hSound⟩

end Dao.Learning.Neural.ResidualAndNorm
