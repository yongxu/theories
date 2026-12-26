import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Observation
import Dao.Core.Meta
import Dao.Analysis.Geometry.BaseNorm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Finite Probability, Divergences, Donsker–Varadhan Duality & Observational Obstructions

**Main theorem.** `klDivNonneg`: under support inclusion `AbsCont p q`, finite Kullback–Leibler divergence `klDiv p q` is nonnegative.

Rank-1 Mathlib probability substrate over finite types:
1. Finite probability laws (`FinDist`), Markov kernels (`FinKernel`), pushforwards (`pushMap`,
   `pushKernel`), total variation distance (`tvDist`), Dobrushin contraction, and data processing
   (`tvDistDpi`).
2. Kullback–Leibler divergence (`klDiv`, `binaryKl`), Gibbs nonnegativity (`klDivNonneg`),
   equality characterization (`klDivEqZeroIff`), and KL data processing (`klDivDpi`).
3. Exponential tilt (`tiltedLaw`), cumulant functional (`riskSensitiveValue`), variational
   objective (`dvObjective`), exact identity (`dvIdentity`), and Donsker–Varadhan bound
   (`donskerVaradhanBound`).
4. Observational blindness and fiber-split obstructions (`zeroTvFiberSplitFloor` and
   `parityZeroLinearCorrelation`), refining `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`.
-/

namespace Dao.Analysis.Probability.Divergences

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Observation

/-! ## 1. Finite Distributions, Kernels & Total Variation Distance -/

/-- Probability distribution on a finite type `α` with nonnegative weights summing to `1`. -/
structure FinDist (α : Type*) [Fintype α] where
  w : α → ℝ
  nonneg : ∀ a, 0 ≤ w a
  sumEqOne : ∑ a, w a = 1

/-- Extensionality for finite probability distributions. -/
theorem FinDist.ext {α : Type*} [Fintype α] {μ ν : FinDist α} (h : ∀ a, μ.w a = ν.w a) :
    μ = ν := by
  cases μ
  cases ν
  congr 1
  exact funext h

/-- Point-mass (Dirac) distribution concentrated at `a₀ : α`. -/
noncomputable def diracDist {α : Type*} [Fintype α] (a₀ : α) : FinDist α where
  w a := if a = a₀ then 1 else 0
  nonneg a := by split_ifs <;> norm_num
  sumEqOne := by simp

/-- Pushforward distribution `f_* μ` along a total map `f : α → β`. -/
noncomputable def pushMap {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (μ : FinDist α) : FinDist β where
  w b := ∑ a : α, if f a = b then μ.w a else 0
  nonneg b := Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact μ.nonneg a
    · exact le_rfl
  sumEqOne := by
    rw [Finset.sum_comm]
    calc ∑ a : α, ∑ b : β, (if f a = b then μ.w a else 0)
        = ∑ a : α, μ.w a := Finset.sum_congr rfl fun a _ => by simp
      _ = 1 := μ.sumEqOne

/-- Pushforward along `id` is the identity on distributions. -/
theorem pushMapId {α : Type*} [Fintype α] (μ : FinDist α) : pushMap id μ = μ := by
  refine FinDist.ext fun a => ?_
  dsimp only [pushMap, id]
  exact (Finset.sum_eq_single a (fun _ _ hne => if_neg hne)
    (fun h => absurd (Finset.mem_univ a) h)).trans (if_pos rfl)

/-- Pushforward preserves function composition. -/
theorem pushMapComp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (g : β → γ) (f : α → β) (μ : FinDist α) :
    pushMap (g ∘ f) μ = pushMap g (pushMap f μ) := by
  refine FinDist.ext fun c => ?_
  dsimp only [pushMap, Function.comp]
  calc ∑ a : α, (if g (f a) = c then μ.w a else 0)
      = ∑ a : α, ∑ b : β, (if f a = b then (if g b = c then μ.w a else 0) else 0) :=
        Finset.sum_congr rfl fun a _ => by
          have h1 : (∑ b : β, if f a = b then (if g b = c then μ.w a else 0) else 0) =
              if g (f a) = c then μ.w a else 0 := by simp
          exact h1.symm
    _ = ∑ b : β, ∑ a : α, (if f a = b then (if g b = c then μ.w a else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ b : β, if g b = c then (∑ a : α, if f a = b then μ.w a else 0) else 0 :=
        Finset.sum_congr rfl fun b _ => by
          split_ifs with hg
          · rfl
          · simp

/-- Pushforward of a Dirac point mass equals the Dirac mass at the image point. -/
theorem pushMapDirac {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (a₀ : α) :
    pushMap f (diracDist a₀) = diracDist (f a₀) := by
  refine FinDist.ext fun b => ?_
  dsimp only [pushMap, diracDist]
  rw [Finset.sum_eq_single a₀]
  · by_cases h : f a₀ = b
    · rw [if_pos h, if_pos rfl, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · intro a _ hne
    rw [if_neg hne, ite_self]
  · intro hMem
    exact absurd (Finset.mem_univ a₀) hMem

/-- Change-of-variables identity for expectations under `pushMap`. -/
theorem sumPushMapMul {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (μ : FinDist α) (g : β → ℝ) :
    ∑ b : β, (pushMap f μ).w b * g b = ∑ a : α, μ.w a * g (f a) := by
  dsimp only [pushMap]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

/-- Finite Markov transition kernel `α → Δ(β)`. -/
def FinKernel (α β : Type*) [Fintype β] : Type _ :=
  α → FinDist β

/-- Pushforward of a distribution `μ : FinDist α` through a Markov kernel `K : FinKernel α β`. -/
noncomputable def pushKernel {α β : Type*} [Fintype α] [Fintype β]
    (K : FinKernel α β) (μ : FinDist α) : FinDist β where
  w b := ∑ a : α, μ.w a * (K a).w b
  nonneg b := Finset.sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) ((K a).nonneg b)
  sumEqOne := by
    rw [Finset.sum_comm]
    calc ∑ a : α, ∑ b : β, μ.w a * (K a).w b
        = ∑ a : α, μ.w a * (∑ b : β, (K a).w b) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a : α, μ.w a := Finset.sum_congr rfl fun a _ => by rw [(K a).sumEqOne, mul_one]
      _ = 1 := μ.sumEqOne

/-- Deterministic map pushforward coincides with kernel pushforward along `a ↦ diracDist (f a)`. -/
theorem pushMapEqPushKernelDirac {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (μ : FinDist α) :
    pushMap f μ = pushKernel (fun a => diracDist (f a)) μ := by
  refine FinDist.ext fun b => ?_
  dsimp only [pushMap, pushKernel, diracDist]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b
  · rw [if_pos h, if_pos h.symm, mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

/-- Sequential composition of two finite Markov kernels. -/
noncomputable def compKernel {α β γ : Type*} [Fintype β] [Fintype γ]
    (K₁ : FinKernel α β) (K₂ : FinKernel β γ) : FinKernel α γ :=
  fun a => pushKernel K₂ (K₁ a)

/-- Iterated `n`-step distribution under a homogeneous Markov kernel `K : FinKernel α α`. -/
noncomputable def iterKernel {α : Type*} [Fintype α] (K : FinKernel α α) :
    ℕ → FinDist α → FinDist α
  | 0, μ => μ
  | n + 1, μ => pushKernel K (iterKernel K n μ)

/-- Independent product distribution `μ₁ ⊗ μ₂` on `α × β`. -/
noncomputable def prodDist {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) : FinDist (α × β) where
  w ab := μ₁.w ab.1 * μ₂.w ab.2
  nonneg ab := mul_nonneg (μ₁.nonneg ab.1) (μ₂.nonneg ab.2)
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    calc ∑ a : α, ∑ b : β, μ₁.w a * μ₂.w b
        = ∑ a : α, μ₁.w a * (∑ b : β, μ₂.w b) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by simp [μ₂.sumEqOne, μ₁.sumEqOne]

/-- Independent tensor product kernel `(K₁ ⊗ K₂)(a₁, a₂) = K₁(a₁) ⊗ K₂(a₂)`. -/
noncomputable def tensorKernel {α₁ α₂ β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (K₁ : FinKernel α₁ β₁) (K₂ : FinKernel α₂ β₂) : FinKernel (α₁ × α₂) (β₁ × β₂) :=
  fun a => prodDist (K₁ a.1) (K₂ a.2)

/-- Normalized total variation distance `(1 / 2) * ∑ a, |μ.w a - ν.w a|`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (μ ν : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |μ.w a - ν.w a|

/-- Total variation distance is nonnegative. -/
theorem tvDistNonneg {α : Type*} [Fintype α] (μ ν : FinDist α) : 0 ≤ tvDist μ ν := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Total variation distance from a distribution to itself is `0`. -/
theorem tvDistSelf {α : Type*} [Fintype α] (μ : FinDist α) : tvDist μ μ = 0 := by
  unfold tvDist
  simp

/-- Symmetry of total variation distance. -/
theorem tvDistSymm {α : Type*} [Fintype α] (μ ν : FinDist α) : tvDist μ ν = tvDist ν μ := by
  unfold tvDist
  congr 1
  exact Finset.sum_congr rfl fun a _ => abs_sub_comm (μ.w a) (ν.w a)

/-- Total variation distance vanishes if and only if the distributions are equal. -/
theorem tvDistEqZeroIff {α : Type*} [Fintype α] (μ ν : FinDist α) :
    tvDist μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hT0
    have hSum0 : ∑ a : α, |μ.w a - ν.w a| = 0 := by
      unfold tvDist at hT0
      linarith
    exact FinDist.ext fun a => sub_eq_zero.mp (abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hSum0 a (Finset.mem_univ a)))
  · rintro rfl
    exact tvDistSelf μ

/-- Triangle inequality for total variation distance. -/
theorem tvDistTriangle {α : Type*} [Fintype α] (μ ρ ν : FinDist α) :
    tvDist μ ν ≤ tvDist μ ρ + tvDist ρ ν := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  exact abs_sub_le (μ.w a) (ρ.w a) (ν.w a)

/-- Total variation distance between any two distributions is at most `1`. -/
theorem tvDistLeOne {α : Type*} [Fintype α] (μ ν : FinDist α) : tvDist μ ν ≤ 1 := by
  unfold tvDist
  have hSum : ∑ a : α, |μ.w a - ν.w a| ≤ ∑ a : α, (μ.w a + ν.w a) := by
    refine Finset.sum_le_sum fun a _ => ?_
    exact (abs_sub (μ.w a) (ν.w a)).trans_eq (by
      rw [abs_of_nonneg (μ.nonneg a), abs_of_nonneg (ν.nonneg a)])
  rw [Finset.sum_add_distrib, μ.sumEqOne, ν.sumEqOne] at hSum
  linarith

/-- Total variation data-processing inequality under deterministic map pushforward. -/
theorem tvDistPushMapLe {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (μ ν : FinDist α) :
    tvDist (pushMap f μ) (pushMap f ν) ≤ tvDist μ ν := by
  unfold tvDist pushMap
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ b : β, |(∑ a : α, if f a = b then μ.w a else 0) - (∑ a : α, if f a = b then ν.w a else 0)|
      = ∑ b : β, |∑ a : α, (if f a = b then μ.w a - ν.w a else 0)| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ b : β, ∑ a : α, |if f a = b then μ.w a - ν.w a else 0| :=
        Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, ∑ b : β, (if f a = b then |μ.w a - ν.w a| else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp
    _ = ∑ a : α, |μ.w a - ν.w a| :=
        Finset.sum_congr rfl fun a _ => by simp

/-- Generalized Dobrushin contraction for `pushKernel`: if every pair of rows satisfies
`tvDist (K a) (K a') ≤ ρ`, then `tvDist (pushKernel K μ) (pushKernel K ν) ≤ ρ * tvDist μ ν`. -/
theorem tvDistPushKernelDobrushin {α β : Type*} [Fintype α] [Fintype β]
    (K : FinKernel α β) {ρ : ℝ} (hρ : ∀ a a', tvDist (K a) (K a') ≤ ρ) (μ ν : FinDist α) :
    tvDist (pushKernel K μ) (pushKernel K ν) ≤ ρ * tvDist μ ν := by
  by_cases hT0 : tvDist μ ν = 0
  · have hEq : μ = ν := (tvDistEqZeroIff μ ν).mp hT0
    rw [hT0, mul_zero, hEq, tvDistSelf]
  · have hT : 0 < tvDist μ ν := lt_of_le_of_ne (tvDistNonneg μ ν) (Ne.symm hT0)
    let posPart : α → ℝ := fun a => max (μ.w a - ν.w a) 0
    let negPart : α → ℝ := fun a => max (ν.w a - μ.w a) 0
    have hp0 : ∀ a, 0 ≤ posPart a := fun _ => le_max_right _ _
    have hn0 : ∀ a, 0 ≤ negPart a := fun _ => le_max_right _ _
    have hDec : ∀ a, posPart a - negPart a = μ.w a - ν.w a ∧
        posPart a + negPart a = |μ.w a - ν.w a| := fun a => by
      rcases le_total (μ.w a) (ν.w a) with h | h
      · rw [show posPart a = 0 from max_eq_right (sub_nonpos.mpr h),
          show negPart a = ν.w a - μ.w a from max_eq_left (sub_nonneg.mpr h),
          abs_of_nonpos (sub_nonpos.mpr h)]
        constructor <;> ring
      · rw [show posPart a = μ.w a - ν.w a from max_eq_left (sub_nonneg.mpr h),
          show negPart a = 0 from max_eq_right (sub_nonpos.mpr h),
          abs_of_nonneg (sub_nonneg.mpr h)]
        constructor <;> ring
    have hsSub : ∑ a, posPart a - ∑ a, negPart a = 0 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun a _ => (hDec a).1,
        Finset.sum_sub_distrib, μ.sumEqOne, ν.sumEqOne, sub_self]
    have hsAdd : ∑ a, posPart a + ∑ a, negPart a = 2 * tvDist μ ν := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => (hDec a).2]
      unfold tvDist
      ring
    have hsp : ∑ a, posPart a = tvDist μ ν := by linarith
    have hsn : ∑ a, negPart a = tvDist μ ν := by linarith
    have hStepB : ∀ b : β, tvDist μ ν * ((pushKernel K μ).w b - (pushKernel K ν).w b) =
        ∑ a : α, ∑ a' : α, posPart a * negPart a' * ((K a).w b - (K a').w b) := fun b => by
      have h1 : ∑ a : α, ∑ a' : α, posPart a * negPart a' * ((K a).w b - (K a').w b) =
          (∑ a : α, posPart a * (K a).w b) * (∑ a' : α, negPart a') -
            (∑ a : α, posPart a) * (∑ a' : α, negPart a' * (K a').w b) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have h2 : (pushKernel K μ).w b - (pushKernel K ν).w b =
          (∑ a : α, posPart a * (K a).w b) - (∑ a' : α, negPart a' * (K a').w b) := by
        dsimp only [pushKernel]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by
          have ha := (hDec a).1
          calc μ.w a * (K a).w b - ν.w a * (K a).w b
              = (posPart a - negPart a) * (K a).w b := by rw [ha]; ring
            _ = posPart a * (K a).w b - negPart a * (K a).w b := by ring
      rw [h1, hsp, hsn, h2]
      ring
    have hBound : tvDist μ ν * tvDist (pushKernel K μ) (pushKernel K ν) ≤
        tvDist μ ν * (ρ * tvDist μ ν) :=
      calc tvDist μ ν * tvDist (pushKernel K μ) (pushKernel K ν)
          = (1 / 2 : ℝ) * ∑ b : β, |tvDist μ ν * ((pushKernel K μ).w b - (pushKernel K ν).w b)| := by
            conv_lhs => rhs; unfold tvDist
            rw [← mul_assoc, mul_comm (tvDist μ ν) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun b _ => by rw [abs_mul, abs_of_pos hT]
        _ ≤ (1 / 2 : ℝ) * ∑ b : β, ∑ a : α, ∑ a' : α,
              posPart a * negPart a' * |(K a).w b - (K a').w b| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by norm_num)
            rw [hStepB b]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a' _ => by
                rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 a) (hn0 a'))]))
        _ = ∑ a : α, ∑ a' : α, posPart a * negPart a' * tvDist (K a) (K a') := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => ?_
            unfold tvDist
            rw [← Finset.mul_sum]
            ring
        _ ≤ ∑ a : α, ∑ a' : α, posPart a * negPart a' * ρ :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ =>
              mul_le_mul_of_nonneg_left (hρ a a') (mul_nonneg (hp0 a) (hn0 a'))
        _ = tvDist μ ν * (ρ * tvDist μ ν) := by
            rw [show (∑ a : α, ∑ a' : α, posPart a * negPart a' * ρ) =
                (∑ a : α, posPart a) * ((∑ a' : α, negPart a') * ρ) by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun a' _ => by ring, hsp, hsn]
            ring
    exact le_of_mul_le_mul_left hBound hT

/-- Embed a finite distribution `FinDist α` as a normalized state in `simplexBaseNormSpace α`. -/
def FinDist.toSimplexState {α : Type*} [Fintype α] (μ : FinDist α) :
    Dao.Analysis.Geometry.BaseNorm.State (Dao.Analysis.Geometry.BaseNorm.simplexBaseNormSpace α) where
  val := μ.w
  pos := μ.nonneg
  unitOne := μ.sumEqOne

/-- `tvDist` on `FinDist α` equals `baseDist` on `simplexBaseNormSpace α`. -/
theorem tvDistEqSimplexBaseDist {α : Type*} [Fintype α] (μ ν : FinDist α) :
    tvDist μ ν = (Dao.Analysis.Geometry.BaseNorm.simplexBaseNormSpace α).baseDist μ.w ν.w := by
  unfold tvDist Dao.Analysis.Geometry.BaseNorm.BaseNormSpace.baseDist
  rw [Dao.Analysis.Geometry.BaseNorm.simplexBaseSeminormEqL1]
  rfl

/-- Any Markov kernel `K : FinKernel α β` induces a `PositiveUnitMap` between simplex base-norm spaces. -/
def pushKernelPositiveUnitMap {α β : Type*} [Fintype α] [Fintype β]
    (K : FinKernel α β) :
    Dao.Analysis.Geometry.BaseNorm.PositiveUnitMap
      (Dao.Analysis.Geometry.BaseNorm.simplexBaseNormSpace α)
      (Dao.Analysis.Geometry.BaseNorm.simplexBaseNormSpace β) where
  map :=
    { toFun := fun f b => ∑ a : α, f a * (K a).w b
      map_add' := fun f g => by
        ext b
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext b
        simp [mul_assoc, Finset.mul_sum] }
  mapsCone := fun hf b => Finset.sum_nonneg fun a _ => mul_nonneg (hf a) ((K a).nonneg b)
  preservesTrace := fun f => by
    change (∑ b : β, ∑ a : α, f a * (K a).w b) = ∑ a : α, f a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, (K a).sumEqOne, mul_one]

/-- **Total Variation Data-Processing Inequality (`tvDistDpi`, P2 construction):**
pushforward through any finite Markov kernel cannot increase total variation distance, derived
directly from `Dao.Analysis.Geometry.BaseNorm.baseDistDpi` (see also `baseSeminormDpi` and
`Dao.Core.Dissipation.QuasiMetric.IsScaleDPI`). -/
@[pillar P2 construction, analogous_to Dao.Core.Dissipation.QuasiMetric.dpiScaleComp]
theorem tvDistDpi {α β : Type*} [Fintype α] [Fintype β]
    (K : FinKernel α β) (μ ν : FinDist α) :
    tvDist (pushKernel K μ) (pushKernel K ν) ≤ tvDist μ ν := by
  rw [tvDistEqSimplexBaseDist, tvDistEqSimplexBaseDist]
  exact Dao.Analysis.Geometry.BaseNorm.baseDistDpi (pushKernelPositiveUnitMap K)
    μ.toSimplexState ν.toSimplexState

/-- One-step kernel perturbation bound in total variation. -/
theorem tvDistPushKernelStep {α β : Type*} [Fintype α] [Fintype β]
    (K L : FinKernel α β) {ε : ℝ} (hε : ∀ a, tvDist (K a) (L a) ≤ ε)
    (μ ν : FinDist α) :
    tvDist (pushKernel K μ) (pushKernel L ν) ≤ tvDist μ ν + ε := by
  unfold tvDist pushKernel
  have hStep : ∀ b : β,
      |∑ a : α, μ.w a * (K a).w b - ∑ a : α, ν.w a * (L a).w b| ≤
      (∑ a : α, |μ.w a - ν.w a| * (K a).w b) + ∑ a : α, ν.w a * |(K a).w b - (L a).w b| := by
    intro b
    have hEq : (∑ a : α, μ.w a * (K a).w b) - (∑ a : α, ν.w a * (L a).w b) =
        (∑ a : α, (μ.w a - ν.w a) * (K a).w b) + ∑ a : α, ν.w a * ((K a).w b - (L a).w b) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hEq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul, abs_of_nonneg ((K a).nonneg b)]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul, abs_of_nonneg (ν.nonneg a)]
  have hSum : (∑ b : β, |∑ a : α, μ.w a * (K a).w b - ∑ a : α, ν.w a * (L a).w b|) ≤
      (∑ a : α, |μ.w a - ν.w a|) + ∑ a : α, ν.w a * ∑ b : β, |(K a).w b - (L a).w b| := by
    calc ∑ b : β, |∑ a : α, μ.w a * (K a).w b - ∑ a : α, ν.w a * (L a).w b|
        ≤ ∑ b : β, ((∑ a : α, |μ.w a - ν.w a| * (K a).w b) +
            ∑ a : α, ν.w a * |(K a).w b - (L a).w b|) := Finset.sum_le_sum fun b _ => hStep b
      _ = (∑ b : β, ∑ a : α, |μ.w a - ν.w a| * (K a).w b) +
            (∑ b : β, ∑ a : α, ν.w a * |(K a).w b - (L a).w b|) := Finset.sum_add_distrib
      _ = (∑ a : α, |μ.w a - ν.w a| * ∑ b : β, (K a).w b) +
            (∑ a : α, ν.w a * ∑ b : β, |(K a).w b - (L a).w b|) := by
          congr 1
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ a : α, |μ.w a - ν.w a|) + ∑ a : α, ν.w a * ∑ b : β, |(K a).w b - (L a).w b| := by
          congr 1
          exact Finset.sum_congr rfl fun a _ => by rw [(K a).sumEqOne, mul_one]
  have hBound2 : (1 / 2 : ℝ) * (∑ a : α, ν.w a * ∑ b : β, |(K a).w b - (L a).w b|) ≤ ε := by
    calc (1 / 2 : ℝ) * (∑ a : α, ν.w a * ∑ b : β, |(K a).w b - (L a).w b|)
        = ∑ a : α, ν.w a * ((1 / 2 : ℝ) * ∑ b : β, |(K a).w b - (L a).w b|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a : α, ν.w a * ε :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hε a) (ν.nonneg a)
      _ = ε := by rw [← Finset.sum_mul, ν.sumEqOne, one_mul]
  have h1 : (1 / 2 : ℝ) * ∑ b : β, |∑ a : α, μ.w a * (K a).w b - ∑ a : α, ν.w a * (L a).w b| ≤
      (1 / 2 : ℝ) * ((∑ a : α, |μ.w a - ν.w a|) +
        ∑ a : α, ν.w a * ∑ b : β, |(K a).w b - (L a).w b|) :=
    mul_le_mul_of_nonneg_left hSum (by norm_num)
  linarith [h1, hBound2]

/-- Multi-step TV error accumulation under perturbed kernels. -/
theorem tvDistIterKernelBound {α : Type*} [Fintype α]
    (K L : FinKernel α α) {ε : ℝ} (hε : ∀ a, tvDist (K a) (L a) ≤ ε) :
    ∀ (n : ℕ) (μ₀ ν₀ : FinDist α),
      tvDist (iterKernel K n μ₀) (iterKernel L n ν₀) ≤ tvDist μ₀ ν₀ + (n : ℝ) * ε
  | 0, μ₀, ν₀ => by simp [iterKernel]
  | n + 1, μ₀, ν₀ => by
    have ih := tvDistIterKernelBound K L hε n μ₀ ν₀
    have hStep := tvDistPushKernelStep K L hε (iterKernel K n μ₀) (iterKernel L n ν₀)
    dsimp only [iterKernel]
    push_cast
    linarith

/-- Product distribution total variation is subadditive. -/
theorem tvDistProdDistLe {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ ν₁ : FinDist α) (μ₂ ν₂ : FinDist β) :
    tvDist (prodDist μ₁ μ₂) (prodDist ν₁ ν₂) ≤ tvDist μ₁ ν₁ + tvDist μ₂ ν₂ := by
  refine (tvDistTriangle (prodDist μ₁ μ₂) (prodDist ν₁ μ₂) (prodDist ν₁ ν₂)).trans ?_
  have h1 : tvDist (prodDist μ₁ μ₂) (prodDist ν₁ μ₂) = tvDist μ₁ ν₁ := by
    unfold tvDist prodDist
    congr 1
    rw [Fintype.sum_prod_type]
    calc ∑ a : α, ∑ b : β, |μ₁.w a * μ₂.w b - ν₁.w a * μ₂.w b|
        = ∑ a : α, |μ₁.w a - ν₁.w a| * ∑ b : β, μ₂.w b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [show μ₁.w a * μ₂.w b - ν₁.w a * μ₂.w b = (μ₁.w a - ν₁.w a) * μ₂.w b by ring]
          rw [abs_mul, abs_of_nonneg (μ₂.nonneg b)]
      _ = ∑ a : α, |μ₁.w a - ν₁.w a| := by simp [μ₂.sumEqOne]
  have h2 : tvDist (prodDist ν₁ μ₂) (prodDist ν₁ ν₂) = tvDist μ₂ ν₂ := by
    unfold tvDist prodDist
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ b : β, ∑ a : α, |ν₁.w a * μ₂.w b - ν₁.w a * ν₂.w b|
        = ∑ b : β, |μ₂.w b - ν₂.w b| * ∑ a : α, ν₁.w a := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [show ν₁.w a * μ₂.w b - ν₁.w a * ν₂.w b = (μ₂.w b - ν₂.w b) * ν₁.w a by ring]
          rw [abs_mul, abs_of_nonneg (ν₁.nonneg a)]
      _ = ∑ b : β, |μ₂.w b - ν₂.w b| := by simp [ν₁.sumEqOne]
  rw [h1, h2]

/-- Any real additive `OrderedScale` induces a `Dao.Core.Dissipation.QuasiMetric.QuasiDist` from `tvDist`. -/
noncomputable def tvQuasiDist (M : Dao.Core.Dissipation.OrderedScale.OrderedScale ℝ)
    (hZero : M.zero = 0) (hAdd : M.add = (· + ·)) (hLe : M.le = (· ≤ ·))
    (α : Type*) [Fintype α] : Dao.Core.Dissipation.QuasiMetric.QuasiDist M (FinDist α) where
  d := tvDist
  refl μ := (tvDistSelf μ).trans hZero.symm
  tri μ ρ ν := by
    rw [hLe, hAdd]
    exact tvDistTriangle μ ρ ν

/-- Kernel pushforward satisfies `Dao.Core.Dissipation.QuasiMetric.IsScaleDPI` with respect to `tvQuasiDist`. -/
theorem tvDistIsScaleDpi (M : Dao.Core.Dissipation.OrderedScale.OrderedScale ℝ)
    (hZero : M.zero = 0) (hAdd : M.add = (· + ·)) (hLe : M.le = (· ≤ ·))
    {α β : Type*} [Fintype α] [Fintype β] (K : FinKernel α β) :
    Dao.Core.Dissipation.QuasiMetric.IsScaleDPI
      (tvQuasiDist M hZero hAdd hLe α) (tvQuasiDist M hZero hAdd hLe β) (pushKernel K) := by
  intro μ ν
  rw [hLe]
  exact tvDistDpi K μ ν

/-- Over `realOrderedScale`, `IsScaleDPI` for `tvQuasiDist` is directly `baseDistDpi`. -/
theorem tvDistIsScaleDpiReal {α β : Type*} [Fintype α] [Fintype β] (K : FinKernel α β) :
    Dao.Core.Dissipation.QuasiMetric.IsScaleDPI
      (tvQuasiDist Dao.Analysis.Geometry.BaseNorm.realOrderedScale rfl rfl rfl α)
      (tvQuasiDist Dao.Analysis.Geometry.BaseNorm.realOrderedScale rfl rfl rfl β)
      (pushKernel K) := by
  intro μ ν
  change tvDist (pushKernel K μ) (pushKernel K ν) ≤ tvDist μ ν
  rw [tvDistEqSimplexBaseDist, tvDistEqSimplexBaseDist]
  exact Dao.Analysis.Geometry.BaseNorm.baseDistDpi (pushKernelPositiveUnitMap K)
    μ.toSimplexState ν.toSimplexState

/-! ## 2. Kullback–Leibler Divergence & Binary Relative Entropy -/

/-- Generalized finite-set Kullback–Leibler sum `∑ i ∈ s, p i * (Real.log (p i) - Real.log (q i))`.
Because Mathlib defines `Real.log 0 = 0`, a term with `p i > 0, q i = 0` evaluates to
`p i * Real.log (p i)`, zero for a point mass. Relative-entropy inequalities require explicit support
inclusion (`∀ i ∈ s, q i = 0 → p i = 0`). -/
noncomputable def klDivFinset {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * (Real.log (p i) - Real.log (q i))

/-- Finite Kullback–Leibler sum `D_KL(p ‖ q)` using Mathlib's total real logarithm (`Real.log 0 = 0`).
In particular, mutually singular point masses (such as `diracDist true` and `diracDist false`)
evaluate to `0` here rather than `+∞`; genuine divergence properties (`klDivNonneg`,
`klDivEqZeroIff`, `klDivDpi`) require the explicit absolute-continuity hypothesis `AbsCont p q`
(`∀ a, q.w a = 0 → p.w a = 0`). -/
noncomputable def klDiv {α : Type*} [Fintype α] (p q : FinDist α) : ℝ :=
  klDivFinset Finset.univ p.w q.w

/-- Absolute continuity `p ≪ q`: whenever `q.w a = 0`, `p.w a = 0`. -/
def AbsCont {α : Type*} [Fintype α] (p q : FinDist α) : Prop :=
  ∀ a, q.w a = 0 → p.w a = 0

/-- Full support predicate: every outcome receives strictly positive probability. -/
def IsFullSupport {α : Type*} [Fintype α] (π : FinDist α) : Prop :=
  ∀ a, 0 < π.w a

/-- Every distribution is absolutely continuous with respect to any full-support distribution. -/
theorem IsFullSupport.absCont {α : Type*} [Fintype α] {π : FinDist α}
    (hπ : IsFullSupport π) (q : FinDist α) : AbsCont q π :=
  fun a hZero => absurd hZero (hπ a).ne'

theorem klDivFinsetCongr {ι : Type*} (s : Finset ι) {p₁ p₂ q₁ q₂ : ι → ℝ}
    (hp : ∀ i ∈ s, p₁ i = p₂ i) (hq : ∀ i ∈ s, q₁ i = q₂ i) :
    klDivFinset s p₁ q₁ = klDivFinset s p₂ q₂ :=
  Finset.sum_congr rfl fun i hi => by rw [hp i hi, hq i hi]

theorem klDivFinsetSelf {ι : Type*} (s : Finset ι) (p : ι → ℝ) :
    klDivFinset s p p = 0 := by
  simp [klDivFinset]

/-- Self-divergence `D_KL(p ‖ p)` vanishes identically. -/
theorem klDivSelf {α : Type*} [Fintype α] (p : FinDist α) : klDiv p p = 0 :=
  klDivFinsetSelf Finset.univ p.w

theorem klTermLe {pi qi : ℝ} (hp : 0 ≤ pi) (hq : 0 ≤ qi) (hAc : qi = 0 → pi = 0) :
    pi * (Real.log qi - Real.log pi) ≤ qi - pi := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, zero_mul, sub_zero]
    exact hq
  · have hqi : 0 < qi := lt_of_le_of_ne hq (fun e => absurd (hAc e.symm) h.ne')
    have hLog : Real.log qi - Real.log pi = Real.log (qi / pi) :=
      (Real.log_div hqi.ne' h.ne').symm
    rw [hLog]
    calc pi * Real.log (qi / pi)
        ≤ pi * (qi / pi - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hqi h)) h.le
      _ = qi - pi := by field_simp [h.ne']

theorem klTermEqIff {pi qi : ℝ} (hp : 0 ≤ pi) (hq : 0 ≤ qi) (hAc : qi = 0 → pi = 0) :
    pi * (Real.log qi - Real.log pi) = qi - pi ↔ pi = qi := by
  rcases hq.eq_or_lt with h0 | hPos
  · rw [hAc h0.symm, ← h0]
    simp
  · constructor
    · intro h
      rcases hp.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, sub_zero] at h
        exact absurd h.symm hPos.ne'
      · by_contra hNe
        have hDivNe : qi / pi ≠ 1 := fun h1 => hNe ((div_eq_one_iff_eq h0.ne').mp h1).symm
        have hLt := Real.log_lt_sub_one_of_pos (div_pos hPos h0) hDivNe
        have hLog : Real.log qi - Real.log pi = Real.log (qi / pi) :=
          (Real.log_div hPos.ne' h0.ne').symm
        rw [hLog] at h
        have hm : pi * Real.log (qi / pi) < pi * (qi / pi - 1) := mul_lt_mul_of_pos_left hLt h0
        have he : pi * (qi / pi - 1) = qi - pi := by field_simp [h0.ne']
        linarith
    · intro h
      rw [h, sub_self, mul_zero, sub_self]

/-- Nonnegativity of `klDivFinset` for nonnegative normalized weights with support inclusion. -/
theorem klDivFinsetNonneg {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∑ i ∈ s, q i = 1)
    (hAc : ∀ i ∈ s, q i = 0 → p i = 0) : 0 ≤ klDivFinset s p q := by
  have hKey : ∑ i ∈ s, p i * (Real.log (q i) - Real.log (p i)) ≤ ∑ i ∈ s, (q i - p i) :=
    Finset.sum_le_sum fun i hi => klTermLe (hp i hi) (hq i hi) (hAc i hi)
  have hL : ∑ i ∈ s, p i * (Real.log (q i) - Real.log (p i)) = -klDivFinset s p q := by
    unfold klDivFinset
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hR : ∑ i ∈ s, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
  linarith

/-- Equality characterization for `klDivFinset`: zero iff `p` and `q` agree on `s`. -/
theorem klDivFinsetEqZeroIff {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∑ i ∈ s, q i = 1)
    (hAc : ∀ i ∈ s, q i = 0 → p i = 0) :
    klDivFinset s p q = 0 ↔ ∀ i ∈ s, p i = q i := by
  have hLe : ∀ i ∈ s, p i * (Real.log (q i) - Real.log (p i)) ≤ q i - p i :=
    fun i hi => klTermLe (hp i hi) (hq i hi) (hAc i hi)
  have hL : ∑ i ∈ s, p i * (Real.log (q i) - Real.log (p i)) = -klDivFinset s p q := by
    unfold klDivFinset
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hR : ∑ i ∈ s, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
  have hSums : (∑ i ∈ s, p i * (Real.log (q i) - Real.log (p i)) = ∑ i ∈ s, (q i - p i)) ↔
      klDivFinset s p q = 0 := by
    rw [hL, hR]
    constructor <;> intro h <;> linarith
  rw [← hSums, Finset.sum_eq_sum_iff_of_le hLe]
  exact forall₂_congr fun i hi => klTermEqIff (hp i hi) (hq i hi) (hAc i hi)

/-- Gibbs' inequality: `0 ≤ klDiv p q` whenever `p ≪ q`. -/
theorem klDivNonneg {α : Type*} [Fintype α] (p q : FinDist α) (hAc : AbsCont p q) :
    0 ≤ klDiv p q :=
  klDivFinsetNonneg Finset.univ p.w q.w
    (fun a _ => p.nonneg a) p.sumEqOne
    (fun a _ => q.nonneg a) q.sumEqOne
    (fun a _ => hAc a)

/-- Equality characterization for `klDiv`: under `p ≪ q`, `klDiv p q = 0 ↔ p = q`. -/
theorem klDivEqZeroIff {α : Type*} [Fintype α] (p q : FinDist α) (hAc : AbsCont p q) :
    klDiv p q = 0 ↔ p = q := by
  unfold klDiv
  rw [klDivFinsetEqZeroIff Finset.univ p.w q.w
    (fun a _ => p.nonneg a) p.sumEqOne
    (fun a _ => q.nonneg a) q.sumEqOne
    (fun a _ => hAc a)]
  exact ⟨fun h => FinDist.ext fun a => h a (Finset.mem_univ a), fun h a _ => h ▸ rfl⟩

/-- Bernoulli weight function on `Bool` (`true ↦ p`, `false ↦ 1 - p`). -/
def bernWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

theorem bernWeightNonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernWeight p b := by
  cases b <;> simp [bernWeight] <;> linarith

theorem sumBernWeight (p : ℝ) : ∑ b : Bool, bernWeight p b = 1 := by
  simp [bernWeight]

/-- Bernoulli distribution on `Bool` with parameter `p ∈ [0, 1]`. -/
def bernDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  w := bernWeight p
  nonneg := bernWeightNonneg hp0 hp1
  sumEqOne := sumBernWeight p

/-- Binary relative entropy `d(p ‖ q) = p log(p/q) + (1 - p) log((1 - p)/(1 - q))`. -/
noncomputable def binaryKl (p q : ℝ) : ℝ :=
  klDivFinset Finset.univ (bernWeight p) (bernWeight q)

theorem binaryKlEqSub (p q : ℝ) :
    binaryKl p q =
      p * (Real.log p - Real.log q) + (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) := by
  unfold binaryKl klDivFinset
  simp [bernWeight]

theorem binaryKlEqLogDiv {p q : ℝ} (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    binaryKl p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  rw [binaryKlEqSub]
  have t1 : p * (Real.log p - Real.log q) = p * Real.log (p / q) := by
    by_cases hp : p = 0
    · simp [hp]
    · have hq : q ≠ 0 := fun hq0 => hp (h0 hq0)
      rw [Real.log_div hp hq]
  have t2 : (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) =
      (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    by_cases hp : 1 - p = 0
    · simp [hp]
    · have hq : 1 - q ≠ 0 := fun hq0 => hp (by have := h1 (by linarith); linarith)
      rw [Real.log_div hp hq]
  rw [t1, t2]

/-- Nonnegativity of binary relative entropy on `[0, 1]`. -/
theorem binaryKlNonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    0 ≤ binaryKl p q := by
  refine klDivFinsetNonneg Finset.univ (bernWeight p) (bernWeight q)
    (fun b _ => bernWeightNonneg hp0 hp1 b) (sumBernWeight p)
    (fun b _ => bernWeightNonneg hq0 hq1 b) (sumBernWeight q) ?_
  intro b _ hb
  cases b
  · simp only [bernWeight, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    have hqEq : q = 1 := by linarith
    have hpEq : p = 1 := h1 hqEq
    linarith
  · simp only [bernWeight, ↓reduceIte] at hb ⊢
    exact h0 hb

/-- Equality characterization for binary relative entropy: `binaryKl p q = 0 ↔ p = q`. -/
theorem binaryKlEqZeroIff {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    binaryKl p q = 0 ↔ p = q := by
  unfold binaryKl
  have hAc : ∀ b ∈ (Finset.univ : Finset Bool), bernWeight q b = 0 → bernWeight p b = 0 := by
    intro b _ hb
    cases b
    · simp only [bernWeight, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      have hqEq : q = 1 := by linarith
      have hpEq : p = 1 := h1 hqEq
      linarith
    · simp only [bernWeight, ↓reduceIte] at hb ⊢
      exact h0 hb
  rw [klDivFinsetEqZeroIff Finset.univ (bernWeight p) (bernWeight q)
    (fun b _ => bernWeightNonneg hp0 hp1 b) (sumBernWeight p)
    (fun b _ => bernWeightNonneg hq0 hq1 b) (sumBernWeight q) hAc]
  constructor
  · intro h
    simpa [bernWeight] using h true (Finset.mem_univ true)
  · intro h b _
    rw [h]

/-! ## 3. Donsker–Varadhan Variational Bound & Relative-Entropy DPI -/

/-- Partition function `Z(β) = ∑ a, π.w a * exp (β * f a)`. -/
noncomputable def partitionFn {α : Type*} [Fintype α]
    (π : FinDist α) (f : α → ℝ) (β : ℝ) : ℝ :=
  ∑ a : α, π.w a * Real.exp (β * f a)

/-- The partition function of any finite probability distribution is strictly positive. -/
theorem partitionFnPos {α : Type*} [Fintype α]
    (π : FinDist α) (f : α → ℝ) (β : ℝ) :
    0 < partitionFn π f β := by
  have hNe : (Finset.univ.filter (fun a : α => π.w a ≠ 0)).Nonempty := by
    refine Finset.nonempty_of_sum_ne_zero (f := π.w) ?_
    rw [Finset.sum_filter_ne_zero, π.sumEqOne]
    exact one_ne_zero
  obtain ⟨a₀, ha₀⟩ := hNe
  have hπPos : 0 < π.w a₀ :=
    lt_of_le_of_ne (π.nonneg a₀) (Ne.symm (Finset.mem_filter.mp ha₀).2)
  have hTermPos : 0 < π.w a₀ * Real.exp (β * f a₀) :=
    mul_pos hπPos (Real.exp_pos _)
  have hNonneg : ∀ a ∈ Finset.univ, 0 ≤ π.w a * Real.exp (β * f a) :=
    fun a _ => mul_nonneg (π.nonneg a) (Real.exp_pos _).le
  exact lt_of_lt_of_le hTermPos (Finset.single_le_sum hNonneg (Finset.mem_univ a₀))

/-- Exponentially tilted Gibbs/Boltzmann distribution `π_β(a) = π(a) exp(β f(a)) / Z(β)`. -/
noncomputable def tiltedLaw {α : Type*} [Fintype α]
    (π : FinDist α) (f : α → ℝ) (β : ℝ) : FinDist α where
  w a := (π.w a * Real.exp (β * f a)) / partitionFn π f β
  nonneg a := div_nonneg (mul_nonneg (π.nonneg a) (Real.exp_pos _).le)
    (partitionFnPos π f β).le
  sumEqOne := by
    rw [← Finset.sum_div]
    exact div_self (partitionFnPos π f β).ne'

/-- Risk-sensitive certainty equivalent `(1 / β) * log Z(β)`. -/
noncomputable def riskSensitiveValue {α : Type*} [Fintype α]
    (π : FinDist α) (f : α → ℝ) (β : ℝ) : ℝ :=
  (1 / β) * Real.log (partitionFn π f β)

/-- Donsker–Varadhan variational objective `E_q[f] - (1 / β) * D_KL(q ‖ π)`. -/
noncomputable def dvObjective {α : Type*} [Fintype α]
    (π : FinDist α) (f : α → ℝ) (β : ℝ) (q : FinDist α) : ℝ :=
  (∑ a : α, q.w a * f a) - (1 / β) * klDiv q π

/-- Tilting preserves full support. -/
theorem tiltedLawFullSupport {α : Type*} [Fintype α]
    {π : FinDist α} (hπ : IsFullSupport π) (f : α → ℝ) (β : ℝ) :
    IsFullSupport (tiltedLaw π f β) :=
  fun a => div_pos (mul_pos (hπ a) (Real.exp_pos _)) (partitionFnPos π f β)

/-- Absolute continuity with respect to `π` transfers to `tiltedLaw π f β`. -/
theorem absContTiltedLaw {α : Type*} [Fintype α]
    {π q : FinDist α} (hq : AbsCont q π) (f : α → ℝ) (β : ℝ) :
    AbsCont q (tiltedLaw π f β) := by
  intro a hZero
  dsimp only [tiltedLaw] at hZero
  have hZ : 0 < partitionFn π f β := partitionFnPos π f β
  have hNum : π.w a * Real.exp (β * f a) = 0 := (div_eq_zero_iff.mp hZero).resolve_right hZ.ne'
  have hπZero : π.w a = 0 := (mul_eq_zero.mp hNum).resolve_right (Real.exp_pos _).ne'
  exact hq a hπZero

/-- **Exact Gibbs Variational Identity (`dvIdentity`):**
for `β > 0` and `q ≪ π`, `dvObjective π f β q = riskSensitiveValue π f β - (1 / β) * klDiv q (tiltedLaw π f β)`. -/
theorem dvIdentity {α : Type*} [Fintype α]
    (π q : FinDist α) (f : α → ℝ) {β : ℝ} (hβ : 0 < β) (hq : AbsCont q π) :
    dvObjective π f β q =
      riskSensitiveValue π f β - (1 / β) * klDiv q (tiltedLaw π f β) := by
  have hZ : 0 < partitionFn π f β := partitionFnPos π f β
  have hβ0 : β ≠ 0 := hβ.ne'
  have hTerm : ∀ a ∈ (Finset.univ : Finset α),
      q.w a * (Real.log (q.w a) - Real.log ((tiltedLaw π f β).w a)) =
        q.w a * (Real.log (q.w a) - Real.log (π.w a)) - β * (q.w a * f a) +
          q.w a * Real.log (partitionFn π f β) := by
    intro a _
    by_cases hqa : q.w a = 0
    · rw [hqa]
      ring
    · have hπNe : π.w a ≠ 0 := fun hZero => hqa (hq a hZero)
      have hπPos : 0 < π.w a := lt_of_le_of_ne (π.nonneg a) (Ne.symm hπNe)
      have hLogTilt : Real.log ((tiltedLaw π f β).w a) =
          Real.log (π.w a) + β * f a - Real.log (partitionFn π f β) := by
        dsimp only [tiltedLaw]
        rw [Real.log_div (mul_pos hπPos (Real.exp_pos _)).ne' hZ.ne',
          Real.log_mul hπPos.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hLogTilt]
      ring
  have hDiv : klDiv q (tiltedLaw π f β) =
      klDiv q π - β * (∑ a : α, q.w a * f a) + Real.log (partitionFn π f β) := by
    unfold klDiv klDivFinset
    rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, q.sumEqOne, one_mul]
  rw [hDiv]
  unfold riskSensitiveValue dvObjective
  field_simp [hβ0]
  ring

/-- Variational objective is bounded above by `riskSensitiveValue`. -/
theorem dvObjectiveLeRiskSensitive {α : Type*} [Fintype α]
    (π q : FinDist α) (f : α → ℝ) {β : ℝ} (hβ : 0 < β) (hq : AbsCont q π) :
    dvObjective π f β q ≤ riskSensitiveValue π f β := by
  have hId := dvIdentity π q f hβ hq
  have hKl : 0 ≤ klDiv q (tiltedLaw π f β) :=
    klDivNonneg q (tiltedLaw π f β) (absContTiltedLaw hq f β)
  have hProd : 0 ≤ (1 / β) * klDiv q (tiltedLaw π f β) :=
    mul_nonneg (one_div_nonneg.mpr hβ.le) hKl
  linarith

/-- **Donsker–Varadhan Variational Bound (`donskerVaradhanBound`, P2 construction):**
for `β > 0` and `q ≪ π`, `E_q[f] ≤ (1 / β) * log E_π[exp(β f)] + (1 / β) * D_KL(q ‖ π)`. -/
@[pillar P2 construction]
theorem donskerVaradhanBound {α : Type*} [Fintype α]
    (π q : FinDist α) (f : α → ℝ) {β : ℝ} (hβ : 0 < β) (hq : AbsCont q π) :
    ∑ a : α, q.w a * f a ≤ riskSensitiveValue π f β + (1 / β) * klDiv q π := by
  have hLe := dvObjectiveLeRiskSensitive π q f hβ hq
  unfold dvObjective at hLe
  linarith

/-- Attainment of the Donsker–Varadhan bound at the Gibbs tilt `tiltedLaw π f β`. -/
theorem donskerVaradhanAttained {α : Type*} [Fintype α]
    (π : FinDist α) (f : α → ℝ) {β : ℝ} (hβ : 0 < β) :
    dvObjective π f β (tiltedLaw π f β) = riskSensitiveValue π f β ∧
    ∑ a : α, (tiltedLaw π f β).w a * f a =
      riskSensitiveValue π f β + (1 / β) * klDiv (tiltedLaw π f β) π := by
  have hTiltAc : AbsCont (tiltedLaw π f β) π := by
    intro a hZero
    dsimp only [tiltedLaw]
    rw [hZero, zero_mul, zero_div]
  have hId := dvIdentity π (tiltedLaw π f β) f hβ hTiltAc
  rw [klDivSelf, mul_zero, sub_zero] at hId
  refine ⟨hId, ?_⟩
  unfold dvObjective at hId
  linarith

/-- Unique maximizer characterization for `dvObjective`: equality holds iff `q = tiltedLaw π f β`. -/
theorem dvObjectiveEqRiskSensitiveIff {α : Type*} [Fintype α]
    (π q : FinDist α) (f : α → ℝ) {β : ℝ} (hβ : 0 < β) (hq : AbsCont q π) :
    dvObjective π f β q = riskSensitiveValue π f β ↔ q = tiltedLaw π f β := by
  have hId := dvIdentity π q f hβ hq
  have hKlZero := klDivEqZeroIff q (tiltedLaw π f β) (absContTiltedLaw hq f β)
  have hInvNe : (1 / β : ℝ) ≠ 0 := one_div_ne_zero hβ.ne'
  rw [← hKlZero]
  constructor
  · intro hEq
    have hZero : (1 / β) * klDiv q (tiltedLaw π f β) = 0 := by linarith
    exact (mul_eq_zero.mp hZero).resolve_left hInvNe
  · intro hZero
    rw [hZero, mul_zero] at hId
    linarith

/-- The prior expectation never exceeds `riskSensitiveValue`. -/
theorem expectedLeRiskSensitiveValue {α : Type*} [Fintype α]
    (π : FinDist α) (f : α → ℝ) {β : ℝ} (hβ : 0 < β) :
    ∑ a : α, π.w a * f a ≤ riskSensitiveValue π f β := by
  have hLe := dvObjectiveLeRiskSensitive π π f hβ (fun _ h => h)
  unfold dvObjective at hLe
  rw [klDivSelf, mul_zero, sub_zero] at hLe
  exact hLe

/-- Monotonicity of `riskSensitiveValue` in inverse temperature `β > 0`. -/
theorem riskSensitiveValueMono {α : Type*} [Fintype α]
    (π : FinDist α) (f : α → ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) :
    riskSensitiveValue π f β₁ ≤ riskSensitiveValue π f β₂ := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hLe
  let q₁ := tiltedLaw π f β₁
  have hq₁ : AbsCont q₁ π := by
    intro a hZero
    dsimp only [q₁, tiltedLaw]
    rw [hZero, zero_mul, zero_div]
  have hKlNonneg : 0 ≤ klDiv q₁ π := klDivNonneg q₁ π hq₁
  have hInvLe : 1 / β₂ ≤ 1 / β₁ := one_div_le_one_div_of_le hβ₁ hLe
  have hPenLe : (1 / β₂) * klDiv q₁ π ≤ (1 / β₁) * klDiv q₁ π :=
    mul_le_mul_of_nonneg_right hInvLe hKlNonneg
  have hEq₁ : dvObjective π f β₁ q₁ = riskSensitiveValue π f β₁ :=
    (donskerVaradhanAttained π f hβ₁).1
  have hLe₂ : dvObjective π f β₂ q₁ ≤ riskSensitiveValue π f β₂ :=
    dvObjectiveLeRiskSensitive π q₁ f hβ₂ hq₁
  unfold dvObjective at hEq₁ hLe₂
  linarith

/-- Worst-case supremum upper bound for `riskSensitiveValue`. -/
theorem riskSensitiveValueLeSup {α : Type*} [Fintype α] [Nonempty α]
    (π : FinDist α) (f : α → ℝ) {β : ℝ} (hβ : 0 < β) :
    riskSensitiveValue π f β ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  have hZPos : 0 < partitionFn π f β := partitionFnPos π f β
  set mVal : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hZLe : partitionFn π f β ≤ Real.exp (β * mVal) := by
    calc partitionFn π f β
        = ∑ a : α, π.w a * Real.exp (β * f a) := rfl
      _ ≤ ∑ a : α, π.w a * Real.exp (β * mVal) := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (π.nonneg a)
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ a)) hβ.le)
      _ = (∑ a : α, π.w a) * Real.exp (β * mVal) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (β * mVal) := by rw [π.sumEqOne, one_mul]
  have hLogLe : Real.log (partitionFn π f β) ≤ β * mVal := by
    have h := Real.log_le_log hZPos hZLe
    rwa [Real.log_exp] at h
  have hScaled := mul_le_mul_of_nonneg_left hLogLe (one_div_nonneg.mpr hβ.le)
  have hEq : (1 / β) * (β * mVal) = mVal := by
    have hβ0 : β ≠ 0 := hβ.ne'
    field_simp [hβ0]
  rw [hEq] at hScaled
  exact hScaled

/-! ### Relative Entropy Data-Processing Inequality (via Donsker–Varadhan) -/

def IsSimplexOn {ι : Type*} (S : Finset ι) (q : ι → ℝ) : Prop :=
  (∀ i ∈ S, 0 ≤ q i) ∧ ∑ i ∈ S, q i = 1

def IsFullSupportOn {ι : Type*} (S : Finset ι) (π : ι → ℝ) : Prop :=
  (∀ i ∈ S, 0 < π i) ∧ ∑ i ∈ S, π i = 1

theorem dvFinsetLe {ι : Type*} (S : Finset ι) (π q f : ι → ℝ)
    (hπ : IsFullSupportOn S π) (hq : IsSimplexOn S q) :
    (∑ i ∈ S, q i * f i) - Real.log (∑ i ∈ S, π i * Real.exp (f i)) ≤
      klDivFinset S q π := by
  have hSNe : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hSum := hq.2
    rw [hEmpty, Finset.sum_empty] at hSum
    norm_num at hSum
  obtain ⟨i₀, hi₀⟩ := hSNe
  let Z : ℝ := ∑ i ∈ S, π i * Real.exp (f i)
  have hZPos : 0 < Z := by
    have hNonneg : ∀ i ∈ S, 0 ≤ π i * Real.exp (f i) :=
      fun i hi => mul_nonneg (hπ.1 i hi).le (Real.exp_pos _).le
    exact lt_of_lt_of_le (mul_pos (hπ.1 i₀ hi₀) (Real.exp_pos _)) (Finset.single_le_sum hNonneg hi₀)
  let r : ι → ℝ := fun i => (π i * Real.exp (f i)) / Z
  have hrPos : ∀ i ∈ S, 0 < r i :=
    fun i hi => div_pos (mul_pos (hπ.1 i hi) (Real.exp_pos _)) hZPos
  have hrSum : ∑ i ∈ S, r i = 1 := by
    dsimp only [r]
    rw [← Finset.sum_div]
    exact div_self hZPos.ne'
  have hKlNonneg : 0 ≤ klDivFinset S q r :=
    klDivFinsetNonneg S q r hq.1 hq.2 (fun i hi => (hrPos i hi).le) hrSum
      (fun i hi hZero => absurd hZero (hrPos i hi).ne')
  have hTerm : ∀ i ∈ S, q i * (Real.log (q i) - Real.log (r i)) =
      q i * (Real.log (q i) - Real.log (π i)) - q i * f i + q i * Real.log Z := by
    intro i hi
    have hLogR : Real.log (r i) = Real.log (π i) + f i - Real.log Z := by
      dsimp only [r]
      rw [Real.log_div (mul_pos (hπ.1 i hi) (Real.exp_pos _)).ne' hZPos.ne',
        Real.log_mul (hπ.1 i hi).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hLogR]
    ring
  have hId : klDivFinset S q r =
      klDivFinset S q π - (∑ i ∈ S, q i * f i) + Real.log Z := by
    unfold klDivFinset
    rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hq.2, one_mul]
  dsimp only [Z] at hId
  linarith

noncomputable def pushWeights {α β : Type*} (S : Finset α) (f : α → β) (a : α → ℝ)
    (b : β) : ℝ :=
  ∑ x ∈ S.filter (fun x => f x = b), a x

theorem sumMulCompEqSumPush {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) (a : α → ℝ) (h : β → ℝ) :
    ∑ x ∈ S, a x * h (f x) = ∑ b ∈ T, pushWeights S f a b * h b := by
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold pushWeights
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

theorem sumPushWeights {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) (a : α → ℝ) :
    ∑ b ∈ T, pushWeights S f a b = ∑ x ∈ S, a x :=
  Finset.sum_fiberwise_of_maps_to hf a

theorem lePushWeightsSelf {α β : Type*} {S : Finset α} {f : α → β} {a : α → ℝ}
    (ha : ∀ x ∈ S, 0 ≤ a x) {x : α} (hx : x ∈ S) : a x ≤ pushWeights S f a (f x) :=
  Finset.single_le_sum (f := a) (fun y hy => ha y (Finset.mem_filter.mp hy).1)
    (Finset.mem_filter.mpr ⟨hx, rfl⟩)

theorem klDivFinsetPushLeOfPos {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) (π q : α → ℝ)
    (hπ : IsFullSupportOn S π) (hq : IsSimplexOn S q)
    (hPos : ∀ x ∈ S, 0 < pushWeights S f q (f x)) :
    klDivFinset T (pushWeights S f q) (pushWeights S f π) ≤ klDivFinset S q π := by
  let L : β → ℝ := fun b => Real.log (pushWeights S f q b) - Real.log (pushWeights S f π b)
  have hDV := dvFinsetLe S π q (fun x => L (f x)) hπ hq
  have hExp : ∑ x ∈ S, q x * L (f x) =
      klDivFinset T (pushWeights S f q) (pushWeights S f π) := by
    rw [sumMulCompEqSumPush S T f hf q L]
    rfl
  have hZ : ∑ x ∈ S, π x * Real.exp (L (f x)) = 1 := by
    rw [sumMulCompEqSumPush S T f hf π (fun b => Real.exp (L b))]
    refine Eq.trans ?_ ((sumPushWeights S T f hf q).trans hq.2)
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases (S.filter (fun x => f x = b)).eq_empty_or_nonempty with hE | ⟨x, hx⟩
    · have h1 : pushWeights S f π b = 0 := by unfold pushWeights; rw [hE, Finset.sum_empty]
      have h2 : pushWeights S f q b = 0 := by unfold pushWeights; rw [hE, Finset.sum_empty]
      rw [h1, h2, zero_mul]
    · obtain ⟨hxS, hfx⟩ := Finset.mem_filter.mp hx
      have hp : 0 < pushWeights S f π b :=
        Finset.sum_pos (fun y hy => hπ.1 y (Finset.mem_filter.mp hy).1) ⟨x, hx⟩
      have hqb : 0 < pushWeights S f q b := hfx ▸ hPos x hxS
      dsimp only [L]
      rw [Real.exp_sub, Real.exp_log hqb, Real.exp_log hp, ← mul_div_assoc,
        mul_div_cancel_left₀ _ hp.ne']
  rw [hExp, hZ, Real.log_one, sub_zero] at hDV
  exact hDV

theorem klDivFinsetDivConst {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {c : ℝ}
    (hb : ∀ i ∈ s, b i ≠ 0) (hc : c ≠ 0) (ha : ∑ i ∈ s, a i = 1) :
    klDivFinset s a (fun i => b i / c) = klDivFinset s a b + Real.log c := by
  unfold klDivFinset
  have hTerm : ∀ i ∈ s, a i * (Real.log (a i) - Real.log (b i / c)) =
      a i * (Real.log (a i) - Real.log (b i)) + a i * Real.log c := by
    intro i hi
    rw [Real.log_div (hb i hi) hc]
    ring
  rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, ha, one_mul]

theorem klDivFinsetFilterNeZero {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (p : ι → Prop)
    [DecidablePred p] (hp : ∀ i ∈ s, a i ≠ 0 → p i) :
    klDivFinset (s.filter p) a b = klDivFinset s a b := by
  unfold klDivFinset
  refine Finset.sum_filter_of_ne fun i hi hNe => ?_
  exact hp i hi (fun h0 => hNe (by rw [h0, zero_mul]))

theorem klDivFinsetPushLe {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) (π q : α → ℝ)
    (hπ : IsFullSupportOn S π) (hq : IsSimplexOn S q) :
    klDivFinset T (pushWeights S f q) (pushWeights S f π) ≤ klDivFinset S q π := by
  set pq := pushWeights S f q with hpq
  set pp := pushWeights S f π with hpp
  set S' := S.filter (fun x => pq (f x) ≠ 0) with hS'
  set T' := T.filter (fun b => pq b ≠ 0) with hT'
  have hqOff : ∀ x ∈ S, q x ≠ 0 → pq (f x) ≠ 0 := by
    intro x hx hNe h0
    have hLe : q x ≤ pq (f x) := lePushWeightsSelf hq.1 hx
    exact hNe (le_antisymm (h0 ▸ hLe) (hq.1 x hx))
  have hqS' : ∑ x ∈ S', q x = 1 := (Finset.sum_filter_of_ne hqOff).trans hq.2
  have hFib : ∀ b, pq b ≠ 0 → S'.filter (fun x => f x = b) = S.filter (fun x => f x = b) := by
    intro b hb
    rw [hS', Finset.filter_filter]
    refine Finset.filter_congr fun x _ => ?_
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
  have hPushCut : ∀ (a : α → ℝ) b, pq b ≠ 0 → pushWeights S' f a b = pushWeights S f a b := by
    intro a b hb
    unfold pushWeights
    rw [hFib b hb]
  set c := ∑ x ∈ S', π x with hc
  have hS'Ne : S'.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hqS']; exact one_ne_zero)
  have hcPos : 0 < c := Finset.sum_pos (fun x hx => hπ.1 x (Finset.mem_filter.mp hx).1) hS'Ne
  have hπ' : IsFullSupportOn S' (fun x => π x / c) := by
    refine ⟨fun x hx => div_pos (hπ.1 x (Finset.mem_filter.mp hx).1) hcPos, ?_⟩
    rw [← Finset.sum_div, ← hc]
    exact div_self hcPos.ne'
  have hq' : IsSimplexOn S' q := ⟨fun x hx => hq.1 x (Finset.mem_filter.mp hx).1, hqS'⟩
  have hf' : ∀ x ∈ S', f x ∈ T' := by
    intro x hx
    obtain ⟨hxS, hNe⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hf x hxS, hNe⟩
  have hPos' : ∀ x ∈ S', 0 < pushWeights S' f q (f x) := by
    intro x hx
    obtain ⟨_, hNe⟩ := Finset.mem_filter.mp hx
    rw [hPushCut q (f x) hNe]
    exact lt_of_le_of_ne (Finset.sum_nonneg (fun y hy => hq.1 y (Finset.mem_filter.mp hy).1))
      (Ne.symm hNe)
  have hCut := klDivFinsetPushLeOfPos S' T' f hf' (fun x => π x / c) q hπ' hq' hPos'
  have hppPos : ∀ b ∈ T', pp b ≠ 0 := by
    intro b hb
    have hNe : pq b ≠ 0 := (Finset.mem_filter.mp hb).2
    obtain ⟨x, hx⟩ := Finset.nonempty_of_sum_ne_zero hNe
    exact (Finset.sum_pos (fun y hy => hπ.1 y (Finset.mem_filter.mp hy).1) ⟨x, hx⟩).ne'
  have hpqT' : ∑ b ∈ T', pq b = 1 :=
    (Finset.sum_filter_ne_zero T).trans ((sumPushWeights S T f hf q).trans hq.2)
  have hLeft : klDivFinset T' (pushWeights S' f q) (pushWeights S' f (fun x => π x / c)) =
      klDivFinset T pq pp + Real.log c := by
    have hCongr : klDivFinset T' (pushWeights S' f q) (pushWeights S' f (fun x => π x / c)) =
        klDivFinset T' pq (fun b => pp b / c) := by
      unfold klDivFinset
      refine Finset.sum_congr rfl fun b hb => ?_
      have hNe : pq b ≠ 0 := (Finset.mem_filter.mp hb).2
      have hPi : pushWeights S' f (fun x => π x / c) b = pp b / c := by
        rw [hPushCut _ b hNe, hpp]
        unfold pushWeights
        exact (Finset.sum_div _ _ _).symm
      rw [hPi, hPushCut q b hNe]
    have hT'Filter : klDivFinset T' pq pp = klDivFinset T pq pp := by
      rw [hT']
      exact klDivFinsetFilterNeZero T pq pp (fun b => pq b ≠ 0) (fun _ _ h => h)
    rw [hCongr, klDivFinsetDivConst T' pq pp hppPos hcPos.ne' hpqT', hT'Filter]
  have hRight : klDivFinset S' q (fun x => π x / c) = klDivFinset S q π + Real.log c := by
    have hS'Filter : klDivFinset S' q π = klDivFinset S q π := by
      rw [hS']
      exact klDivFinsetFilterNeZero S q π (fun x => pq (f x) ≠ 0) hqOff
    rw [klDivFinsetDivConst S' q π (fun x hx => (hπ.1 x (Finset.mem_filter.mp hx).1).ne')
      hcPos.ne' hqS', hS'Filter]
  rw [hLeft, hRight] at hCut
  linarith

/-- KL data-processing inequality for finite-set row-stochastic kernels. -/
theorem klDivFinsetKPushLe {α β : Type*} (S : Finset α) (T : Finset β)
    (K : α → β → ℝ) (hKNonneg : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ K x y)
    (hKRow : ∀ x ∈ S, ∑ y ∈ T, K x y = 1) (π q : α → ℝ)
    (hπ : IsFullSupportOn S π) (hq : IsSimplexOn S q) :
    klDivFinset T (fun y => ∑ x ∈ S, q x * K x y) (fun y => ∑ x ∈ S, π x * K x y) ≤
      klDivFinset S q π := by
  set P := (S ×ˢ T).filter (fun p => K p.1 p.2 ≠ 0)
  let joint : (α → ℝ) → α × β → ℝ := fun a p => a p.1 * K p.1 p.2
  have hSumP : ∀ g : α × β → ℝ, (∀ p ∈ S ×ˢ T, K p.1 p.2 = 0 → g p = 0) →
      ∑ p ∈ P, g p = ∑ x ∈ S, ∑ y ∈ T, g (x, y) := by
    intro g hg
    exact (Finset.sum_filter_of_ne (p := fun p : α × β => K p.1 p.2 ≠ 0)
      (fun p hp hNe h0 => hNe (hg p hp h0))).trans (Finset.sum_product S T g)
  have hJointSum : ∀ a : α → ℝ, ∑ p ∈ P, joint a p = ∑ x ∈ S, a x := by
    intro a
    rw [hSumP (joint a) (fun p _ h0 => by simp only [joint, h0, mul_zero])]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [joint]
    rw [← Finset.mul_sum, hKRow x hx, mul_one]
  have hπP : IsFullSupportOn P (joint π) := by
    refine ⟨fun p hp => ?_, (hJointSum π).trans hπ.2⟩
    obtain ⟨hpST, hNe⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpST
    exact mul_pos (hπ.1 _ hx) (lt_of_le_of_ne (hKNonneg _ hx _ hy) (Ne.symm hNe))
  have hqP : IsSimplexOn P (joint q) := by
    refine ⟨fun p hp => ?_, (hJointSum q).trans hq.2⟩
    obtain ⟨hpST, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpST
    exact mul_nonneg (hq.1 _ hx) (hKNonneg _ hx _ hy)
  have hMaps : ∀ p ∈ P, p.2 ∈ T :=
    fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hDPI := klDivFinsetPushLe P T Prod.snd hMaps (joint π) (joint q) hπP hqP
  have hPush : ∀ a : α → ℝ, ∀ y ∈ T,
      pushWeights P Prod.snd (joint a) y = ∑ x ∈ S, a x * K x y := by
    intro a y hy
    unfold pushWeights
    rw [Finset.sum_filter, hSumP (fun p => if p.2 = y then joint a p else 0)
      (fun p _ h0 => by simp only [joint, h0, mul_zero, ite_self])]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [if_pos rfl]
    · intro y' _ hne
      rw [if_neg hne]
    · intro hMem
      exact absurd hy hMem
  have hLeft : klDivFinset T (pushWeights P Prod.snd (joint q)) (pushWeights P Prod.snd (joint π)) =
      klDivFinset T (fun y => ∑ x ∈ S, q x * K x y) (fun y => ∑ x ∈ S, π x * K x y) := by
    unfold klDivFinset
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hPush q y hy, hPush π y hy]
  have hRight : klDivFinset P (joint q) (joint π) = klDivFinset S q π := by
    unfold klDivFinset
    have hTerm : ∀ p ∈ P, joint q p * (Real.log (joint q p) - Real.log (joint π p)) =
        K p.1 p.2 * (q p.1 * (Real.log (q p.1) - Real.log (π p.1))) := by
      intro p hp
      obtain ⟨hpST, hNe⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, _⟩ := Finset.mem_product.mp hpST
      simp only [joint]
      by_cases hq0 : q p.1 = 0
      · rw [hq0]
        ring
      · rw [Real.log_mul hq0 hNe, Real.log_mul (hπ.1 _ hx).ne' hNe]
        ring
    rw [Finset.sum_congr rfl hTerm,
      hSumP (fun p => K p.1 p.2 * (q p.1 * (Real.log (q p.1) - Real.log (π p.1))))
        (fun p _ h0 => by simp only [h0, zero_mul])]
    refine Finset.sum_congr rfl fun x hx => ?_
    show ∑ y ∈ T, K x y * (q x * (Real.log (q x) - Real.log (π x))) = _
    rw [← Finset.sum_mul, hKRow x hx, one_mul]
  rw [hLeft, hRight] at hDPI
  exact hDPI

/-- KL data-processing inequality under Markov kernel pushforward. -/
theorem klDivDpi {α β : Type*} [Fintype α] [Fintype β]
    (K : FinKernel α β) (p q : FinDist α) (hAc : AbsCont p q) :
    klDiv (pushKernel K p) (pushKernel K q) ≤ klDiv p q := by
  set S : Finset α := Finset.univ.filter (fun a : α => q.w a ≠ 0)
  have hqFull : IsFullSupportOn S q.w := by
    refine ⟨fun a ha => lt_of_le_of_ne (q.nonneg a) (Ne.symm (Finset.mem_filter.mp ha).2), ?_⟩
    rw [Finset.sum_filter_ne_zero]
    exact q.sumEqOne
  have hpSimplex : IsSimplexOn S p.w := by
    refine ⟨fun a _ => p.nonneg a, ?_⟩
    dsimp only [S]
    rw [Finset.sum_filter_of_ne (p := fun a => q.w a ≠ 0) (fun a _ hpa hqa => hpa (hAc a hqa))]
    exact p.sumEqOne
  have hDPI := klDivFinsetKPushLe S Finset.univ (fun a b => (K a).w b)
    (fun a _ b _ => (K a).nonneg b) (fun a _ => (K a).sumEqOne) q.w p.w hqFull hpSimplex
  have hPushP : ∀ b : β, (∑ a ∈ S, p.w a * (K a).w b) = (pushKernel K p).w b := fun b => by
    dsimp only [pushKernel, S]
    refine Finset.sum_filter_of_ne fun a _ hNe hqa => ?_
    exact hNe (by rw [hAc a hqa, zero_mul])
  have hPushQ : ∀ b : β, (∑ a ∈ S, q.w a * (K a).w b) = (pushKernel K q).w b := fun b => by
    dsimp only [pushKernel, S]
    refine Finset.sum_filter_of_ne fun a _ hNe hqa => ?_
    exact hNe (by rw [hqa, zero_mul])
  have hLeft : klDivFinset Finset.univ (fun b => ∑ a ∈ S, p.w a * (K a).w b)
      (fun b => ∑ a ∈ S, q.w a * (K a).w b) = klDiv (pushKernel K p) (pushKernel K q) :=
    klDivFinsetCongr Finset.univ (fun b _ => hPushP b) (fun b _ => hPushQ b)
  have hRight : klDivFinset S p.w q.w = klDiv p q := by
    unfold klDiv
    dsimp only [S]
    exact klDivFinsetFilterNeZero Finset.univ p.w q.w (fun a => q.w a ≠ 0)
      (fun a _ hpa hqa => hpa (hAc a hqa))
  rw [hLeft, hRight] at hDPI
  exact hDPI

/-- KL data-processing inequality under deterministic map pushforward. -/
theorem klDivPushMapLe {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (p q : FinDist α) (hAc : AbsCont p q) :
    klDiv (pushMap f p) (pushMap f q) ≤ klDiv p q := by
  rw [pushMapEqPushKernelDirac f p, pushMapEqPushKernelDirac f q]
  exact klDivDpi (fun a => diracDist (f a)) p q hAc

/-- Finite log-sum inequality derived directly from `klDivFinsetNonneg`. -/
theorem logSumIneq {ι : Type*} (s : Finset ι) (q p : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsupp : ∀ i ∈ s, p i = 0 → q i = 0) :
    (∑ i ∈ s, q i) * (Real.log (∑ i ∈ s, q i) - Real.log (∑ i ∈ s, p i)) ≤
      ∑ i ∈ s, q i * (Real.log (q i) - Real.log (p i)) := by
  set Q : ℝ := ∑ i ∈ s, q i
  set P : ℝ := ∑ i ∈ s, p i
  have hQnonneg : 0 ≤ Q := Finset.sum_nonneg hq
  have hPnonneg : 0 ≤ P := Finset.sum_nonneg hp
  rcases eq_or_lt_of_le hQnonneg with hQ0 | hQpos
  · have hqzero : ∀ i ∈ s, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).mp hQ0.symm
    rw [← hQ0, zero_mul]
    have hsum0 : ∑ i ∈ s, q i * (Real.log (q i) - Real.log (p i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hqzero i hi, zero_mul]
    rw [hsum0]
  · have hPpos : 0 < P := by
      refine lt_of_le_of_ne hPnonneg fun hP0 => ?_
      have hpzero : ∀ i ∈ s, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hP0.symm
      have hqzero : ∀ i ∈ s, q i = 0 := fun i hi => hsupp i hi (hpzero i hi)
      have hQzero : Q = 0 := Finset.sum_eq_zero hqzero
      linarith
    let qhat : ι → ℝ := fun i => q i / Q
    let phat : ι → ℝ := fun i => p i / P
    have hqhatNonneg : ∀ i ∈ s, 0 ≤ qhat i := fun i hi => div_nonneg (hq i hi) hQpos.le
    have hphatNonneg : ∀ i ∈ s, 0 ≤ phat i := fun i hi => div_nonneg (hp i hi) hPpos.le
    have hqhatSum : ∑ i ∈ s, qhat i = 1 := by
      simp only [qhat]
      rw [← Finset.sum_div]
      exact div_self hQpos.ne'
    have hphatSum : ∑ i ∈ s, phat i = 1 := by
      simp only [phat]
      rw [← Finset.sum_div]
      exact div_self hPpos.ne'
    have hAc : ∀ i ∈ s, phat i = 0 → qhat i = 0 := fun i hi hpi0 => by
      have hp0 : p i = 0 := (div_eq_zero_iff.mp hpi0).resolve_right hPpos.ne'
      simp only [qhat, hsupp i hi hp0, zero_div]
    have hKlNonneg := klDivFinsetNonneg s qhat phat hqhatNonneg hqhatSum hphatNonneg hphatSum hAc
    have hScaled : 0 ≤ Q * klDivFinset s qhat phat := mul_nonneg hQpos.le hKlNonneg
    have hRewrite :
        Q * klDivFinset s qhat phat =
          (∑ i ∈ s, q i * (Real.log (q i) - Real.log (p i))) -
            Q * (Real.log Q - Real.log P) := by
      unfold klDivFinset
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ s,
          Q * (qhat i * (Real.log (qhat i) - Real.log (phat i))) =
            q i * (Real.log (q i) - Real.log (p i)) - q i * (Real.log Q - Real.log P) := by
        intro i hi
        by_cases hqi : q i = 0
        · simp [qhat, hqi]
        · have hpi : p i ≠ 0 := fun hp0 => hqi (hsupp i hi hp0)
          simp only [qhat, phat]
          rw [Real.log_div hqi hQpos.ne', Real.log_div hpi hPpos.ne']
          field_simp [hQpos.ne']
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hRewrite] at hScaled
    linarith

/-- Convex mixture predicate `P = (1 - w) * B + w * Q` on finite distributions. -/
def Mixed {Ω : Type*} [Fintype Ω] (w : ℝ) (B Q P : FinDist Ω) : Prop :=
  ∀ o, P.w o = (1 - w) * B.w o + w * Q.w o

/-- Mixing with a shared baseline `B` at weight `0 < w ≤ 1` preserves absolute continuity. -/
theorem mixedAc {Ω : Type*} [Fintype Ω] {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {B Q₁ Q₀ P₁ P₀ : FinDist Ω} (h₁ : Mixed w B Q₁ P₁) (h₀ : Mixed w B Q₀ P₀)
    (hQ : AbsCont Q₁ Q₀) : AbsCont P₁ P₀ := by
  intro o ho
  rw [h₀ o] at ho
  have hb := mul_nonneg (sub_nonneg.mpr hw1) (B.nonneg o)
  have hq := mul_nonneg hw.le (Q₀.nonneg o)
  have z : w * Q₀.w o = 0 := by linarith
  rw [h₁ o, hQ o ((mul_eq_zero.mp z).resolve_left hw.ne'), mul_zero, add_zero]
  linarith

/-- **Mixture KL Attenuation (`mixedKl`):**
mixing two distributions `Q₁ ≪ Q₀` with a shared baseline `B` at weight `w ∈ (0, 1]` attenuates KL
divergence linearly by `w`: `klDiv P₁ P₀ ≤ w * klDiv Q₁ Q₀` (derived via `logSumIneq`). -/
theorem mixedKl {Ω : Type*} [Fintype Ω] {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {B Q₁ Q₀ P₁ P₀ : FinDist Ω} (h₁ : Mixed w B Q₁ P₁) (h₀ : Mixed w B Q₀ P₀)
    (hQ : AbsCont Q₁ Q₀) : klDiv P₁ P₀ ≤ w * klDiv Q₁ Q₀ := by
  unfold klDiv klDivFinset
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  let b := (1 - w) * B.w o
  let u : Bool → ℝ := fun i => if i then w * Q₁.w o else b
  let v : Bool → ℝ := fun i => if i then w * Q₀.w o else b
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hw1) (B.nonneg o)
  have hu : ∀ i ∈ Finset.univ, 0 ≤ u i := by
    intro i _
    cases i
    · exact hb
    · exact mul_nonneg hw.le (Q₁.nonneg o)
  have hv : ∀ i ∈ Finset.univ, 0 ≤ v i := by
    intro i _
    cases i
    · exact hb
    · exact mul_nonneg hw.le (Q₀.nonneg o)
  have hs : ∀ i ∈ Finset.univ, v i = 0 → u i = 0 := by
    intro i _ hi
    cases i
    · exact hi
    · exact mul_eq_zero.mpr (Or.inr (hQ o ((mul_eq_zero.mp hi).resolve_left hw.ne')))
  have h := logSumIneq Finset.univ u v hu hv hs
  simp [u, v, add_comm] at h
  rw [h₁ o, h₀ o]
  change (b + w * Q₁.w o) * _ ≤ _
  calc
    _ ≤ (w * Q₁.w o) * (Real.log (w * Q₁.w o) - Real.log (w * Q₀.w o)) := by
      simpa only [add_comm] using h
    _ = _ := by
      by_cases hz : Q₁.w o = 0
      · simp [hz]
      · have hz₀ : Q₀.w o ≠ 0 := fun e => hz (hQ o e)
        rw [Real.log_mul hw.ne' hz, Real.log_mul hw.ne' hz₀]
        ring

/-! ## 4. Observational Blindness & Zero-TV Fiber-Split Floor -/

/-- Support restriction of a law on `Bool × Bool` to the diagonal `{(false,false), (true,true)}`. -/
def diagSupport (ν : FinDist (Bool × Bool)) : Prop :=
  ν.w (false, true) = 0 ∧ ν.w (true, false) = 0

/-- Any diagonal distribution on `Bool × Bool` has identical first and second marginals. -/
theorem diagSupportFstEqSnd {ν : FinDist (Bool × Bool)} (h : diagSupport ν) :
    pushMap Prod.fst ν = pushMap Prod.snd ν := by
  refine FinDist.ext fun b => ?_
  dsimp only [pushMap]
  cases b <;> simp [Fintype.sum_prod_type, h.1, h.2]

/-- Uniform `(1 / 2, 1 / 2)` distribution on `Bool`. -/
noncomputable def fairBool : FinDist Bool where
  w _ := (1 / 2 : ℝ)
  nonneg _ := by norm_num
  sumEqOne := by simp

/-- Uniform `(1 / 4, 1 / 4, 1 / 4, 1 / 4)` distribution on `Bool × Bool`. -/
noncomputable def uniformPairBool : FinDist (Bool × Bool) where
  w _ := (1 / 4 : ℝ)
  nonneg _ := by norm_num
  sumEqOne := by norm_num

/-- Diagonal lift of any law on `Bool` onto `Bool × Bool`. -/
noncomputable def diagLift (p : FinDist Bool) : FinDist (Bool × Bool) where
  w uv := if uv.1 = uv.2 then p.w uv.1 else 0
  nonneg uv := by
    split_ifs
    · exact p.nonneg uv.1
    · exact le_rfl
  sumEqOne := by
    have h := p.sumEqOne
    simp [Fintype.sum_prod_type] at h ⊢
    linarith

/-- Any fiber split of `{0, 1}`-valued target across an observation map forces readout error `≥ 1 / 2`. -/
theorem fiberSplitReadoutFloor {α Obs : Type*} (obs : α → Obs) (h : α → ℝ) (readout : Obs → ℝ)
    {γ : ℝ} (x₁ x₂ : α) (hObs : obs x₁ = obs x₂) (h1 : h x₁ = 0) (h2 : h x₂ = 1)
    (hγ : ∀ x, |h x - readout (obs x)| ≤ γ) : (1 / 2 : ℝ) ≤ γ := by
  have d1 := hγ x₁
  have d2 := hγ x₂
  rw [h1, hObs] at d1
  rw [h2] at d2
  have hTri : (1 : ℝ) ≤ |0 - readout (obs x₂)| + |1 - readout (obs x₂)| :=
    calc (1 : ℝ) = |(1 - readout (obs x₂)) - (0 - readout (obs x₂))| := by norm_num
      _ ≤ |1 - readout (obs x₂)| + |0 - readout (obs x₂)| := abs_sub _ _
      _ = |0 - readout (obs x₂)| + |1 - readout (obs x₂)| := add_comm _ _
  linarith

/-- General zero-TV indistinguishability and `Closed` refutation from any `FiberSplit`. -/
theorem zeroTvReadoutSplitGeneral {α Obs : Type*} [Fintype α] [Fintype Obs]
    (obs : α → Obs) (target : α → Prop) (hSplit : FiberSplit obs target) :
    (∃ μ₁ μ₂ : FinDist α,
      tvDist (pushMap obs μ₁) (pushMap obs μ₂) = 0 ∧
      (∑ x : α, μ₁.w x * (if target x then (1 : ℝ) else 0)) ≠
        (∑ x : α, μ₂.w x * (if target x then (1 : ℝ) else 0))) ∧
    (∀ readout : Obs → ℝ, ∀ γ : ℝ,
      (∀ x, |(if target x then (1 : ℝ) else 0) - readout (obs x)| ≤ γ) → (1 / 2 : ℝ) ≤ γ) ∧
    ¬ Closed (fun x y => obs x = obs y) target ∧
    (∀ cert : α → Prop,
      Closed (fun x y => obs x = obs y) cert →
      ¬ ((∀ x, target x → cert x) ∧ (∀ x, cert x → target x))) := by
  rcases hSplit with ⟨x₁, x₂, hObs, hYes, hNo⟩
  have noExact := fun cert hClosed =>
    (agreeRefutesClosedCert (Agree := fun x y => obs x = obs y) (PropU := target)
      hObs hYes hNo cert hClosed).2.2
  refine ⟨⟨diracDist x₁, diracDist x₂, ?_, ?_⟩, ?_, notClosedOfFiberSplit
    ⟨x₁, x₂, hObs, hYes, hNo⟩, noExact⟩
  · rw [pushMapDirac, pushMapDirac, hObs, tvDistSelf]
  · have hSum1 : ∑ x : α, (diracDist x₁).w x * (if target x then (1 : ℝ) else 0) = 1 := by
      dsimp only [diracDist]
      rw [Finset.sum_eq_single x₁]
      · rw [if_pos rfl, one_mul, if_pos hYes]
      · intro x _ hne
        rw [if_neg hne, zero_mul]
      · intro hMem
        exact absurd (Finset.mem_univ x₁) hMem
    have hSum2 : ∑ x : α, (diracDist x₂).w x * (if target x then (1 : ℝ) else 0) = 0 := by
      dsimp only [diracDist]
      rw [Finset.sum_eq_single x₂]
      · rw [if_pos rfl, one_mul, if_neg hNo]
      · intro x _ hne
        rw [if_neg hne, zero_mul]
      · intro hMem
        exact absurd (Finset.mem_univ x₂) hMem
    rw [hSum1, hSum2]
    norm_num
  · intro readout γ hγ
    apply le_of_not_gt
    intro hlt
    let cert := fun x => (1 / 2 : ℝ) < readout (obs x)
    have hClosed : Closed (fun x y => obs x = obs y) cert :=
      fun _ hx _ hxy => (congrArg (fun o => (1 / 2 : ℝ) < readout o) hxy).mp hx
    apply noExact cert hClosed
    constructor
    · intro x hx
      have h := (abs_le.mp (hγ x)).2
      rw [if_pos hx] at h
      change 1 / 2 < readout (obs x)
      linarith
    · intro x hx
      by_contra hno
      have h := (abs_le.mp (hγ x)).1
      rw [if_neg hno] at h
      change 1 / 2 < readout (obs x) at hx
      linarith

/-- **Zero-TV Fiber-Split Floor (`zeroTvFiberSplitFloor`, P1 obstruction):**
on `Bool × Bool` with non-constant projection `obs := Prod.fst` and diagonal target
`target x := (x.1 = x.2)`, the diagonal lift `μ₁ := diagLift fairBool` and uniform law
`μ₂ := uniformPairBool` have identical `obs`-marginal (`tvDist = 0`), yet separate in total
variation by the sharp `1 / 2` gap, differ in target expectation, force `1 / 2` readout error,
and yield `FiberSplit obs target` refuting any `obs`-closed certificate via
`Dao.Core.Kernel.Observation.agreeRefutesClosedCert`. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem zeroTvFiberSplitFloor :
    let obs : Bool × Bool → Bool := Prod.fst
    let target : Bool × Bool → Prop := fun x => x.1 = x.2
    let targetInd : Bool × Bool → ℝ := fun x => if x.1 = x.2 then 1 else 0
    let μ₁ : FinDist (Bool × Bool) := diagLift fairBool
    let μ₂ : FinDist (Bool × Bool) := uniformPairBool
    (∃ a b, obs a ≠ obs b) ∧
    tvDist (pushMap obs μ₁) (pushMap obs μ₂) = 0 ∧
    tvDist μ₁ μ₂ = (1 / 2 : ℝ) ∧
    (∀ ν : FinDist (Bool × Bool), diagSupport ν → (1 / 2 : ℝ) ≤ tvDist ν μ₂) ∧
    (∑ x : Bool × Bool, μ₁.w x * targetInd x) ≠ (∑ x : Bool × Bool, μ₂.w x * targetInd x) ∧
    (∀ readout : Bool → ℝ, ∀ γ : ℝ,
      (∀ x, |targetInd x - readout (obs x)| ≤ γ) → (1 / 2 : ℝ) ≤ γ) ∧
    FiberSplit obs target ∧
    ¬ Closed (fun x y => obs x = obs y) target ∧
    (∀ cert : Bool × Bool → Prop,
      Closed (fun x y => obs x = obs y) cert →
      ¬ ((∀ x, target x → cert x) ∧ (∀ x, cert x → target x))) := by
  intro obs target targetInd μ₁ μ₂
  have hNonConst : ∃ a b, obs a ≠ obs b := ⟨(false, false), (true, false), by decide⟩
  have hFst1 : pushMap obs μ₁ = fairBool := by
    refine FinDist.ext fun b => ?_
    cases b <;> simp [obs, μ₁, pushMap, diagLift, fairBool, Fintype.sum_prod_type]
  have hFst2 : pushMap obs μ₂ = fairBool := by
    refine FinDist.ext fun b => ?_
    cases b <;> simp [obs, μ₂, pushMap, uniformPairBool, fairBool, Fintype.sum_prod_type] <;>
      norm_num
  have hZeroTv : tvDist (pushMap obs μ₁) (pushMap obs μ₂) = 0 := by
    rw [hFst1, hFst2, tvDistSelf]
  have hExactHalf : tvDist μ₁ μ₂ = (1 / 2 : ℝ) := by
    unfold tvDist μ₁ μ₂ diagLift fairBool uniformPairBool
    simp [Fintype.sum_prod_type]
    norm_num
  have hDiagFloor : ∀ ν : FinDist (Bool × Bool), diagSupport ν → (1 / 2 : ℝ) ≤ tvDist ν μ₂ := by
    intro ν hDiag
    unfold tvDist μ₂ uniformPairBool
    have hSum : ν.w (false, false) + ν.w (true, true) = 1 := by
      have hs := ν.sumEqOne
      simp [Fintype.sum_prod_type, hDiag.1, hDiag.2] at hs
      linarith
    have hExpand : (∑ uv : Bool × Bool, |ν.w uv - (1 / 4 : ℝ)|) =
        |ν.w (false, false) - 1 / 4| + |ν.w (false, true) - 1 / 4| +
          |ν.w (true, false) - 1 / 4| + |ν.w (true, true) - 1 / 4| := by
      simp [Fintype.sum_prod_type]
      ring
    rw [hExpand, hDiag.1, hDiag.2]
    norm_num
    have h1 : ν.w (false, false) - 1 / 4 ≤ |ν.w (false, false) - 1 / 4| := le_abs_self _
    have h2 : ν.w (true, true) - 1 / 4 ≤ |ν.w (true, true) - 1 / 4| := le_abs_self _
    linarith
  have hExpDiff :
      (∑ x : Bool × Bool, μ₁.w x * targetInd x) ≠ (∑ x : Bool × Bool, μ₂.w x * targetInd x) := by
    have hE1 : ∑ x : Bool × Bool, μ₁.w x * targetInd x = 1 := by
      simp [μ₁, targetInd, diagLift, fairBool, Fintype.sum_prod_type]
    have hE2 : ∑ x : Bool × Bool, μ₂.w x * targetInd x = (1 / 2 : ℝ) := by
      simp [μ₂, targetInd, uniformPairBool, Fintype.sum_prod_type]
      norm_num
    rw [hE1, hE2]
    norm_num
  have hReadout : ∀ readout : Bool → ℝ, ∀ γ : ℝ,
      (∀ x, |targetInd x - readout (obs x)| ≤ γ) → (1 / 2 : ℝ) ≤ γ := fun readout γ hγ =>
    fiberSplitReadoutFloor obs targetInd readout (true, false) (true, true)
      rfl (by simp [targetInd]) (by simp [targetInd]) hγ
  have hSplit : FiberSplit obs target := ⟨(true, true), (true, false), rfl, rfl, by decide⟩
  have hNotClosed : ¬ Closed (fun x y => obs x = obs y) target := notClosedOfFiberSplit hSplit
  have hRefute : ∀ cert : Bool × Bool → Prop,
      Closed (fun x y => obs x = obs y) cert →
      ¬ ((∀ x, target x → cert x) ∧ (∀ x, cert x → target x)) := fun cert hClosed =>
    (agreeRefutesClosedCert (Agree := fun x y => obs x = obs y) (PropU := target)
      (u₁ := (true, true)) (u₂ := (true, false)) rfl rfl (by decide) cert hClosed).2.2
  exact ⟨hNonConst, hZeroTv, hExactHalf, hDiagFloor, hExpDiff, hReadout, hSplit, hNotClosed, hRefute⟩

/-- Any `FiberSplit obs target` is a `Kernel.FiniteLog.PrefixSplit` at `prefixOf := fun _ => obs`
with unrestricted domain `D := fun _ => True`. -/
theorem fiberSplitIffPrefixSplit {α Obs : Type*} (obs : α → Obs) (target : α → Prop) (T : ℕ) :
    FiberSplit obs target ↔
      Dao.Core.Kernel.FiniteLog.PrefixSplit (fun _ => obs) (fun _ => True) target T :=
  ⟨fun ⟨g, b, hEq, hg, hb⟩ => ⟨g, b, trivial, trivial, hEq, hg, hb⟩,
   fun ⟨g, b, _, _, hEq, hg, hb⟩ => ⟨g, b, hEq, hg, hb⟩⟩

/-- Connect any `FiberSplit obs target` (and hence `zeroTvReadoutSplitGeneral`) directly to
`Kernel.FiniteLog.PrefixSplit`, `Kernel.Observation.Closed` refutation, and sound alarm silence. -/
theorem zeroTvReadoutSplitPrefixSplit {α Obs : Type*}
    (obs : α → Obs) (target : α → Prop) (hSplit : FiberSplit obs target) (T : ℕ) :
    Dao.Core.Kernel.FiniteLog.PrefixSplit (fun _ => obs) (fun _ => True) target T ∧
    (∀ cert : α → Prop,
      Closed (fun x y => obs x = obs y) cert →
      ¬ ((∀ x, target x → cert x) ∧ (∀ x, cert x → target x))) ∧
    ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert (fun _ => obs) (fun _ => True) target T ∧
    (∀ alarm : Obs → Bool,
      Dao.Core.Kernel.FiniteLog.SoundAlarm (fun _ => obs) (fun _ => True) target T alarm →
      ∃ b : α, ¬ target b ∧ alarm (obs b) = false) := by
  have hp : Dao.Core.Kernel.FiniteLog.PrefixSplit (fun _ => obs) (fun _ => True) target T :=
    (fiberSplitIffPrefixSplit obs target T).mp hSplit
  refine ⟨hp, fun cert hClosed ⟨hComp, hSound⟩ =>
    Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert hp cert hClosed
      ⟨fun x _ => hComp x, fun x _ => hSound x⟩,
    Dao.Core.Kernel.FiniteLog.splitRefutesExactCert hp, fun alarm hSound => ?_⟩
  obtain ⟨b, _, hNot, hSilent⟩ := Dao.Core.Kernel.FiniteLog.splitPassesBad hp alarm hSound
  exact ⟨b, hNot, hSilent⟩

/-- Direct bridge from `zeroTvFiberSplitFloor` to `Kernel.FiniteLog.PrefixSplit` and
`Kernel.Observation.Closed`. -/
theorem zeroTvFiberSplitFloorPrefixSplit (T : ℕ) :
    let obs : Bool × Bool → Bool := Prod.fst
    let target : Bool × Bool → Prop := fun x => x.1 = x.2
    Dao.Core.Kernel.FiniteLog.PrefixSplit (fun _ => obs) (fun _ => True) target T ∧
    ¬ Closed (fun x y => obs x = obs y) target ∧
    (∀ cert : Bool × Bool → Prop,
      Closed (fun x y => obs x = obs y) cert →
      ¬ ((∀ x, target x → cert x) ∧ (∀ x, cert x → target x))) ∧
    (∀ alarm : Bool → Bool,
      Dao.Core.Kernel.FiniteLog.SoundAlarm (fun _ => obs) (fun _ => True) target T alarm →
      ∃ b : Bool × Bool, ¬ target b ∧ alarm (obs b) = false) := by
  intro obs target
  have hFloor := zeroTvFiberSplitFloor
  have hSplit : FiberSplit obs target := hFloor.2.2.2.2.2.2.1
  have hBridge := zeroTvReadoutSplitPrefixSplit obs target hSplit T
  exact ⟨hBridge.1, hFloor.2.2.2.2.2.2.2.1, hBridge.2.1, hBridge.2.2.2⟩

/-! ## 5. Boolean Hypercube Walsh Orthogonality & Parity Linear-Correlation Obstruction -/

/-- Bipolar bit sign `false ↦ +1`, `true ↦ -1`. -/
def bitSign (b : Bool) : ℝ :=
  if b then (-1 : ℝ) else 1

/-- Boolean hypercube Walsh parity character `χ_S(x) = ∏ i ∈ S, bitSign (x i)`. -/
def walshParity {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

/-- Uniform expectation `(1 / 2^n) * ∑ x : Fin n → Bool, f x` over the Boolean hypercube. -/
noncomputable def boolMean {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, f x

/-- Pointwise squaring identity `(χ_S(x))^2 = 1`. -/
theorem walshParitySq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshParity S x * walshParity S x = 1 := by
  unfold walshParity
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  cases x i <;> simp [bitSign]

/-- Every Walsh parity value lies in `{1, -1}`. -/
theorem walshParityEqOneOrNegOne {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshParity S x = 1 ∨ walshParity S x = -1 := by
  have hSq := walshParitySq S x
  have hProd : (walshParity S x - 1) * (walshParity S x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hProd with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Exact Walsh–Fourier orthogonality on `Fin n → Bool` for arbitrary `n : ℕ`. -/
theorem walshParityOrthogonal {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshParity S x * walshParity T x =
      if S = T then (2 : ℝ) ^ n else 0 := by
  by_cases hST : S = T
  · subst hST
    rw [if_pos rfl]
    simp only [walshParitySq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [if_neg hST]
    have hDiff : ∃ i₀ : Fin n, (i₀ ∈ S ∧ i₀ ∉ T) ∨ (i₀ ∈ T ∧ i₀ ∉ S) := by
      by_contra hAll
      push Not at hAll
      apply hST
      ext i
      exact ⟨fun hiS => (hAll i).1 hiS, fun hiT => (hAll i).2 hiT⟩
    obtain ⟨i₀, hi₀⟩ := hDiff
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => Function.update x i₀ (!(x i₀))
        invFun := fun x => Function.update x i₀ (!(x i₀))
        left_inv := fun x => by
          funext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [Function.update, hj]
        right_inv := fun x => by
          funext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [Function.update, hj] }
    have hFlipSign : ∀ (U : Finset (Fin n)) (x : Fin n → Bool),
        walshParity U (flip x) = (if i₀ ∈ U then -1 else 1) * walshParity U x := by
      intro U x
      by_cases hMem : i₀ ∈ U
      · simp only [hMem, ↓reduceIte]
        unfold walshParity
        rw [← Finset.mul_prod_erase U _ hMem, ← Finset.mul_prod_erase U _ hMem]
        have hRest : ∏ i ∈ U.erase i₀, bitSign (flip x i) =
            ∏ i ∈ U.erase i₀, bitSign (x i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hNeI : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [flip, Function.update, hNeI]
        rw [hRest]
        have hAt : bitSign (flip x i₀) = -bitSign (x i₀) := by
          cases hxi : x i₀ <;> simp [flip, hxi, bitSign]
        rw [hAt]
        ring
      · simp only [hMem, ↓reduceIte, one_mul]
        unfold walshParity
        refine Finset.prod_congr rfl fun i hi => ?_
        have hNeI : i ≠ i₀ := fun hEq => hMem (hEq ▸ hi)
        simp [flip, Function.update, hNeI]
    have hFlipNeg : ∀ x : Fin n → Bool,
        walshParity S (flip x) * walshParity T (flip x) = -(walshParity S x * walshParity T x) := by
      intro x
      rw [hFlipSign S x, hFlipSign T x]
      rcases hi₀ with ⟨hS, hT⟩ | ⟨hT, hS⟩
      · simp only [hS, hT, ↓reduceIte]; ring
      · simp only [hS, hT, ↓reduceIte]; ring
    have hEq := Equiv.sum_comp flip (fun x => walshParity S x * walshParity T x)
    have hNeg : ∑ x : Fin n → Bool, walshParity S (flip x) * walshParity T (flip x) =
        -(∑ x : Fin n → Bool, walshParity S x * walshParity T x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => hFlipNeg x
    linarith

/-- Orthonormality of Walsh parity characters under `boolMean`. -/
theorem boolMeanWalshOrthonormal {n : ℕ} (S T : Finset (Fin n)) :
    boolMean (fun x => walshParity S x * walshParity S x) = 1 ∧
    (S ≠ T → boolMean (fun x => walshParity S x * walshParity T x) = 0) := by
  unfold boolMean
  have h2Pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨?_, fun hNe => ?_⟩
  · rw [walshParityOrthogonal S S, if_pos rfl]
    field_simp [h2Pos.ne']
  · rw [walshParityOrthogonal S T, if_neg hNe, mul_zero]

/-- Any degree-`< |S|` observable has zero correlation with `walshParity S` and MSE `≥ 1`. -/
theorem lowDegreeZeroCorrelation {n k : ℕ} (S : Finset (Fin n)) (hCard : S.card = k)
    (α : Finset (Fin n) → ℝ) :
    let lowDeg := Finset.univ.filter (fun T : Finset (Fin n) => T.card < k)
    let pred : (Fin n → Bool) → ℝ := fun x => ∑ T ∈ lowDeg, α T * walshParity T x
    (∀ T : Finset (Fin n), T.card < k →
      boolMean (fun x => walshParity S x * walshParity T x) = 0) ∧
    boolMean (fun x => pred x * walshParity S x) = 0 ∧
    boolMean (fun x => (pred x - walshParity S x) ^ 2) =
      boolMean (fun x => (pred x) ^ 2) + 1 ∧
    1 ≤ boolMean (fun x => (pred x - walshParity S x) ^ 2) := by
  intro lowDeg pred
  have hEach : ∀ T : Finset (Fin n), T.card < k →
      boolMean (fun x => walshParity S x * walshParity T x) = 0 := by
    intro T hT
    have hNe : S ≠ T := fun hEq => by subst hEq; omega
    exact (boolMeanWalshOrthonormal S T).2 hNe
  have hOrthPred : boolMean (fun x => pred x * walshParity S x) = 0 := by
    unfold boolMean
    have hSwap : ∑ x : Fin n → Bool, pred x * walshParity S x =
        ∑ T ∈ lowDeg, α T * ∑ x : Fin n → Bool, walshParity S x * walshParity T x := by
      calc ∑ x : Fin n → Bool, pred x * walshParity S x
          = ∑ x : Fin n → Bool, ∑ T ∈ lowDeg, α T * (walshParity S x * walshParity T x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [pred]
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun T _ => by ring
        _ = ∑ T ∈ lowDeg, ∑ x : Fin n → Bool, α T * (walshParity S x * walshParity T x) :=
            Finset.sum_comm
        _ = ∑ T ∈ lowDeg, α T * ∑ x : Fin n → Bool, walshParity S x * walshParity T x :=
            Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
    rw [hSwap]
    have hZero : ∀ T ∈ lowDeg, ∑ x : Fin n → Bool, walshParity S x * walshParity T x = 0 := by
      intro T hT
      have hNe : S ≠ T := by
        have hLt : T.card < k := (Finset.mem_filter.mp hT).2
        intro hEq
        subst hEq
        omega
      rw [walshParityOrthogonal S T, if_neg hNe]
    have hTot : ∑ T ∈ lowDeg, α T * ∑ x : Fin n → Bool, walshParity S x * walshParity T x = 0 :=
      Finset.sum_eq_zero fun T hT => by rw [hZero T hT, mul_zero]
    rw [hTot, mul_zero]
  have hMse : boolMean (fun x => (pred x - walshParity S x) ^ 2) =
      boolMean (fun x => (pred x) ^ 2) + 1 := by
    have hSq1 := (boolMeanWalshOrthonormal S S).1
    have hExpand : boolMean (fun x => (pred x - walshParity S x) ^ 2) =
        boolMean (fun x => (pred x) ^ 2) -
          2 * boolMean (fun x => pred x * walshParity S x) +
          boolMean (fun x => walshParity S x * walshParity S x) := by
      unfold boolMean
      rw [show 2 * (1 / (2 : ℝ) ^ n * ∑ x : Fin n → Bool, pred x * walshParity S x) =
          1 / (2 : ℝ) ^ n * ∑ x : Fin n → Bool, 2 * (pred x * walshParity S x) by
          rw [← Finset.mul_sum]; ring]
      rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hExpand, hOrthPred, hSq1]
    ring
  have hNonneg : 0 ≤ boolMean (fun x => (pred x) ^ 2) := by
    unfold boolMean
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨hEach, hOrthPred, hMse, by linarith⟩

/-- Degree-`≤ 1` affine linear functionals have zero correlation with full parity for `n ≥ 2`. -/
theorem degreeOneZeroFullParityCorrelation {n : ℕ} (hn : 2 ≤ n)
    (c₀ : ℝ) (c : Fin n → ℝ) :
    boolMean (fun x => (c₀ + ∑ i : Fin n, c i * bitSign (x i)) * walshParity Finset.univ x) = 0 := by
  have hUnivNeEmpty : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
    intro hEq
    have hCard : (Finset.univ : Finset (Fin n)).card = 0 := by rw [hEq, Finset.card_empty]
    rw [Finset.card_univ, Fintype.card_fin] at hCard
    omega
  have hUnivNeSingle : ∀ i : Fin n, (Finset.univ : Finset (Fin n)) ≠ {i} := by
    intro i hEq
    have hCard : (Finset.univ : Finset (Fin n)).card = 1 := by rw [hEq, Finset.card_singleton]
    rw [Finset.card_univ, Fintype.card_fin] at hCard
    omega
  have hEmptySum : ∑ x : Fin n → Bool, walshParity Finset.univ x = 0 := by
    have h0 := walshParityOrthogonal (n := n) Finset.univ ∅
    rw [if_neg hUnivNeEmpty] at h0
    simpa [walshParity] using h0
  have hSingleSum : ∀ i : Fin n,
      ∑ x : Fin n → Bool, bitSign (x i) * walshParity Finset.univ x = 0 := by
    intro i
    have hi := walshParityOrthogonal (n := n) Finset.univ {i}
    rw [if_neg (hUnivNeSingle i)] at hi
    have hEq : ∑ x : Fin n → Bool, bitSign (x i) * walshParity Finset.univ x =
        ∑ x : Fin n → Bool, walshParity Finset.univ x * walshParity ({i} : Finset (Fin n)) x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [walshParity, mul_comm]
    rw [hEq, hi]
  unfold boolMean
  have hSum : ∑ x : Fin n → Bool,
      (c₀ + ∑ i : Fin n, c i * bitSign (x i)) * walshParity Finset.univ x = 0 := by
    calc ∑ x : Fin n → Bool, (c₀ + ∑ i : Fin n, c i * bitSign (x i)) * walshParity Finset.univ x
        = ∑ x : Fin n → Bool, (c₀ * walshParity Finset.univ x +
            ∑ i : Fin n, c i * (bitSign (x i) * walshParity Finset.univ x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [add_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = c₀ * (∑ x : Fin n → Bool, walshParity Finset.univ x) +
            ∑ i : Fin n, c i * (∑ x : Fin n → Bool, bitSign (x i) * walshParity Finset.univ x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
          rw [hEmptySum, mul_zero, zero_add]
          exact Finset.sum_eq_zero fun i _ => by rw [hSingleSum i, mul_zero]
  rw [hSum, mul_zero]

/-- Uniform distribution over the positive-parity sub-ensemble `{x | walshParity univ x = 1}`. -/
noncomputable def posParityDist (n : ℕ) (hn : 1 ≤ n) : FinDist (Fin n → Bool) where
  w x := (1 + walshParity Finset.univ x) / (2 : ℝ) ^ n
  nonneg x := by
    have hSign := walshParityEqOneOrNegOne (n := n) Finset.univ x
    have hNum : 0 ≤ 1 + walshParity Finset.univ x := by
      rcases hSign with h | h <;> linarith
    exact div_nonneg hNum (by positivity)
  sumEqOne := by
    have hUnivNeEmpty : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
      intro hEq
      have hCard : (Finset.univ : Finset (Fin n)).card = 0 := by rw [hEq, Finset.card_empty]
      rw [Finset.card_univ, Fintype.card_fin] at hCard
      omega
    have hEmptySum : ∑ x : Fin n → Bool, walshParity Finset.univ x = 0 := by
      have h0 := walshParityOrthogonal (n := n) Finset.univ ∅
      rw [if_neg hUnivNeEmpty] at h0
      simpa [walshParity] using h0
    rw [← Finset.sum_div, Finset.sum_add_distrib, hEmptySum, add_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have h2Pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact div_self h2Pos.ne'

/-- Uniform distribution over the negative-parity sub-ensemble `{x | walshParity univ x = -1}`. -/
noncomputable def negParityDist (n : ℕ) (hn : 1 ≤ n) : FinDist (Fin n → Bool) where
  w x := (1 - walshParity Finset.univ x) / (2 : ℝ) ^ n
  nonneg x := by
    have hSign := walshParityEqOneOrNegOne (n := n) Finset.univ x
    have hNum : 0 ≤ 1 - walshParity Finset.univ x := by
      rcases hSign with h | h <;> linarith
    exact div_nonneg hNum (by positivity)
  sumEqOne := by
    have hUnivNeEmpty : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
      intro hEq
      have hCard : (Finset.univ : Finset (Fin n)).card = 0 := by rw [hEq, Finset.card_empty]
      rw [Finset.card_univ, Fintype.card_fin] at hCard
      omega
    have hEmptySum : ∑ x : Fin n → Bool, walshParity Finset.univ x = 0 := by
      have h0 := walshParityOrthogonal (n := n) Finset.univ ∅
      rw [if_neg hUnivNeEmpty] at h0
      simpa [walshParity] using h0
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hEmptySum, sub_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have h2Pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact div_self h2Pos.ne'

/-- **Parity Zero Linear-Correlation Obstruction (`parityZeroLinearCorrelation`, P1 obstruction):**
for any `n ≥ 3`:
1. Walsh parity characters are orthogonal across all subsets `S, T ⊆ Fin n`.
2. Every affine linear functional (in bipolar `{+1, -1}` or binary `{0, 1}` coordinates) has
   identically zero correlation with full `n`-bit parity `walshParity Finset.univ`.
3. The positive- and negative-parity sub-ensembles `posParityDist` and `negParityDist` are
   completely disjoint (`tvDist = 1`), yet share identical zero-mean linear projections and single-bit
   marginals (`tvDist = 0`), yielding a `FiberSplit` refuting any linearly-closed parity
   certificate via `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`.
4. At the state level, every single coordinate projection admits a `FiberSplit` on full parity. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem parityZeroLinearCorrelation {n : ℕ} (hn : 3 ≤ n) :
    (∀ S T : Finset (Fin n),
      ∑ x : Fin n → Bool, walshParity S x * walshParity T x =
        if S = T then (2 : ℝ) ^ n else 0) ∧
    (∀ (c₀ : ℝ) (c : Fin n → ℝ),
      boolMean (fun x => (c₀ + ∑ i : Fin n, c i * bitSign (x i)) *
        walshParity Finset.univ x) = 0) ∧
    (∀ (c₀ : ℝ) (c : Fin n → ℝ),
      boolMean (fun x => (c₀ + ∑ i : Fin n, c i * (if x i then (1 : ℝ) else 0)) *
        walshParity Finset.univ x) = 0) ∧
    (let obsLin : FinDist (Fin n → Bool) → (Fin n → ℝ) :=
      fun μ i => ∑ x : Fin n → Bool, μ.w x * bitSign (x i)
     let targetDist : FinDist (Fin n → Bool) → Prop :=
      fun μ => ∑ x : Fin n → Bool, μ.w x * walshParity Finset.univ x = 1
     let μPos := posParityDist n (by omega)
     let μNeg := negParityDist n (by omega)
     obsLin μPos = obsLin μNeg ∧
     tvDist μPos μNeg = 1 ∧
     (∀ i : Fin n,
       tvDist (pushMap (fun x => x i) μPos) (pushMap (fun x => x i) μNeg) = 0) ∧
     FiberSplit obsLin targetDist ∧
     ¬ Closed (fun μ₁ μ₂ => obsLin μ₁ = obsLin μ₂) targetDist ∧
     (∀ cert : FinDist (Fin n → Bool) → Prop,
       Closed (fun μ₁ μ₂ => obsLin μ₁ = obsLin μ₂) cert →
       ¬ ((∀ μ, targetDist μ → cert μ) ∧ (∀ μ, cert μ → targetDist μ)))) ∧
    (∀ i : Fin n,
      let obsBit : (Fin n → Bool) → Bool := fun x => x i
      let targetBit : (Fin n → Bool) → Prop := fun x => walshParity Finset.univ x = 1
      FiberSplit obsBit targetBit ∧
      ¬ Closed (fun x y => obsBit x = obsBit y) targetBit ∧
      (∀ cert : (Fin n → Bool) → Prop,
        Closed (fun x y => obsBit x = obsBit y) cert →
        ¬ ((∀ x, targetBit x → cert x) ∧ (∀ x, cert x → targetBit x)))) := by
  have hn2 : 2 ≤ n := by omega
  have h2Pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hRawZero : ∀ (c₀ : ℝ) (c : Fin n → ℝ),
      boolMean (fun x => (c₀ + ∑ i : Fin n, c i * (if x i then (1 : ℝ) else 0)) *
        walshParity Finset.univ x) = 0 := by
    intro c₀ c
    have hConv : ∀ x : Fin n → Bool,
        (c₀ + ∑ i : Fin n, c i * (if x i then (1 : ℝ) else 0)) * walshParity Finset.univ x =
        ((c₀ + ∑ i : Fin n, c i / 2) +
          ∑ i : Fin n, (-c i / 2) * bitSign (x i)) * walshParity Finset.univ x := by
      intro x
      have hBit : ∀ i : Fin n,
          c i * (if x i then (1 : ℝ) else 0) = c i / 2 + (-c i / 2) * bitSign (x i) := by
        intro i
        cases x i <;> simp [bitSign] <;> ring
      rw [Finset.sum_congr rfl fun i _ => hBit i, Finset.sum_add_distrib]
      ring
    have hGoal := degreeOneZeroFullParityCorrelation hn2
      (c₀ + ∑ i : Fin n, c i / 2) (fun i => -c i / 2)
    unfold boolMean at hGoal ⊢
    rw [Finset.sum_congr rfl fun x _ => hConv x]
    exact hGoal
  refine ⟨walshParityOrthogonal, degreeOneZeroFullParityCorrelation hn2, hRawZero, ?_, ?_⟩
  · intro obsLin targetDist μPos μNeg
    have hUnivNeEmpty : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
      intro hEq
      have hCard : (Finset.univ : Finset (Fin n)).card = 0 := by rw [hEq, Finset.card_empty]
      rw [Finset.card_univ, Fintype.card_fin] at hCard
      omega
    have hEmptySum : ∑ x : Fin n → Bool, walshParity Finset.univ x = 0 := by
      have h0 := walshParityOrthogonal (n := n) Finset.univ ∅
      rw [if_neg hUnivNeEmpty] at h0
      simpa [walshParity] using h0
    have hObsEq : obsLin μPos = obsLin μNeg := by
      funext i
      have hDiff : obsLin μPos i - obsLin μNeg i = 0 := by
        dsimp only [obsLin, μPos, μNeg, posParityDist, negParityDist]
        rw [← Finset.sum_sub_distrib]
        have hTerm : ∀ x : Fin n → Bool,
            ((1 + walshParity Finset.univ x) / (2 : ℝ) ^ n * bitSign (x i) -
              (1 - walshParity Finset.univ x) / (2 : ℝ) ^ n * bitSign (x i)) =
              2 * ((1 / (2 : ℝ) ^ n) * (bitSign (x i) * walshParity Finset.univ x)) := by
          intro x
          ring
        rw [Finset.sum_congr rfl fun x _ => hTerm x, ← Finset.mul_sum, ← Finset.mul_sum]
        have hZero := degreeOneZeroFullParityCorrelation hn2 0 (fun j => if j = i then 1 else 0)
        unfold boolMean at hZero
        have hSingle : ∀ x : Fin n → Bool,
            bitSign (x i) * walshParity Finset.univ x =
              (0 + ∑ j : Fin n, (if j = i then (1 : ℝ) else 0) * bitSign (x j)) *
                walshParity Finset.univ x := by
          intro x
          congr 1
          rw [zero_add, Finset.sum_eq_single i]
          · rw [if_pos rfl, one_mul]
          · intro j _ hne
            rw [if_neg hne, zero_mul]
          · intro hMem
            exact absurd (Finset.mem_univ i) hMem
        have hMeanZero : (1 / (2 : ℝ) ^ n) *
            ∑ x : Fin n → Bool, bitSign (x i) * walshParity Finset.univ x = 0 := by
          rw [Finset.sum_congr rfl fun x _ => hSingle x]
          exact hZero
        rw [hMeanZero, mul_zero]
      linarith
    have hTvOne : tvDist μPos μNeg = 1 := by
      unfold tvDist μPos μNeg posParityDist negParityDist
      have hAbs : ∀ x : Fin n → Bool,
          |(1 + walshParity Finset.univ x) / (2 : ℝ) ^ n -
            (1 - walshParity Finset.univ x) / (2 : ℝ) ^ n| = 2 / (2 : ℝ) ^ n := by
        intro x
        have hEq : (1 + walshParity Finset.univ x) / (2 : ℝ) ^ n -
            (1 - walshParity Finset.univ x) / (2 : ℝ) ^ n =
            (2 / (2 : ℝ) ^ n) * walshParity Finset.univ x := by ring
        rw [hEq, abs_mul, abs_of_nonneg (by positivity)]
        rcases walshParityEqOneOrNegOne (n := n) Finset.univ x with h1 | h1
        · rw [h1, abs_one, mul_one]
        · rw [h1, abs_neg, abs_one, mul_one]
      rw [Finset.sum_congr rfl fun x _ => hAbs x]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h2Pos.ne']
    have hMargZero : ∀ i : Fin n,
        tvDist (pushMap (fun x => x i) μPos) (pushMap (fun x => x i) μNeg) = 0 := by
      intro i
      have hPushEq : pushMap (fun x => x i) μPos = pushMap (fun x => x i) μNeg := by
        refine FinDist.ext fun b => ?_
        have hDiff : (pushMap (fun x => x i) μPos).w b -
            (pushMap (fun x => x i) μNeg).w b = 0 := by
          dsimp only [pushMap, μPos, μNeg, posParityDist, negParityDist]
          rw [← Finset.sum_sub_distrib]
          trans 2 * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
              (if x i = b then (1 : ℝ) else 0) * walshParity Finset.univ x)
          · rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hxi : x i = b
            · simp [hxi]; ring
            · simp [hxi]
          have hIndZero : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
              (if x i = b then (1 : ℝ) else 0) * walshParity Finset.univ x = 0 := by
            cases b
            · have hConv : ∀ x : Fin n → Bool,
                  (if x i = false then (1 : ℝ) else 0) * walshParity Finset.univ x =
                    ((1 / 2 : ℝ) + ∑ j : Fin n,
                      (if j = i then (1 / 2 : ℝ) else 0) * bitSign (x j)) *
                      walshParity Finset.univ x := by
                intro x
                congr 1
                have hSingle : (∑ j : Fin n, (if j = i then (1 / 2 : ℝ) else 0) * bitSign (x j)) =
                    (1 / 2 : ℝ) * bitSign (x i) := by
                  rw [Finset.sum_eq_single i]
                  · rw [if_pos rfl]
                  · intro j _ hne
                    rw [if_neg hne, zero_mul]
                  · intro hMem
                    exact absurd (Finset.mem_univ i) hMem
                rw [hSingle]
                cases x i
                · simp [bitSign]; linarith
                · simp [bitSign]
              have hGoal := degreeOneZeroFullParityCorrelation hn2
                (1 / 2 : ℝ) (fun j => if j = i then (1 / 2 : ℝ) else 0)
              unfold boolMean at hGoal
              rw [Finset.sum_congr rfl fun x _ => hConv x]
              exact hGoal
            · have hConv : ∀ x : Fin n → Bool,
                  (if x i = true then (1 : ℝ) else 0) * walshParity Finset.univ x =
                    ((1 / 2 : ℝ) + ∑ j : Fin n,
                      (if j = i then (-1 / 2 : ℝ) else 0) * bitSign (x j)) *
                      walshParity Finset.univ x := by
                intro x
                congr 1
                have hSingle : (∑ j : Fin n, (if j = i then (-1 / 2 : ℝ) else 0) * bitSign (x j)) =
                    (-1 / 2 : ℝ) * bitSign (x i) := by
                  rw [Finset.sum_eq_single i]
                  · rw [if_pos rfl]
                  · intro j _ hne
                    rw [if_neg hne, zero_mul]
                  · intro hMem
                    exact absurd (Finset.mem_univ i) hMem
                rw [hSingle]
                cases x i
                · simp [bitSign]; linarith
                · simp [bitSign]; linarith
              have hGoal := degreeOneZeroFullParityCorrelation hn2
                (1 / 2 : ℝ) (fun j => if j = i then (-1 / 2 : ℝ) else 0)
              unfold boolMean at hGoal
              rw [Finset.sum_congr rfl fun x _ => hConv x]
              exact hGoal
          rw [hIndZero, mul_zero]
        linarith
      rw [hPushEq, tvDistSelf]
    have hYes : targetDist μPos := by
      dsimp only [targetDist, μPos, posParityDist]
      have hTerm : ∀ x : Fin n → Bool,
          (1 + walshParity Finset.univ x) / (2 : ℝ) ^ n * walshParity Finset.univ x =
            (walshParity Finset.univ x + walshParity Finset.univ x * walshParity Finset.univ x) /
              (2 : ℝ) ^ n := by
        intro x
        ring
      rw [Finset.sum_congr rfl fun x _ => hTerm x, ← Finset.sum_div, Finset.sum_add_distrib,
        hEmptySum, zero_add, walshParityOrthogonal Finset.univ Finset.univ, if_pos rfl]
      exact div_self h2Pos.ne'
    have hNo : ¬ targetDist μNeg := by
      dsimp only [targetDist, μNeg, negParityDist]
      have hTerm : ∀ x : Fin n → Bool,
          (1 - walshParity Finset.univ x) / (2 : ℝ) ^ n * walshParity Finset.univ x =
            (walshParity Finset.univ x - walshParity Finset.univ x * walshParity Finset.univ x) /
              (2 : ℝ) ^ n := by
        intro x
        ring
      rw [Finset.sum_congr rfl fun x _ => hTerm x, ← Finset.sum_div, Finset.sum_sub_distrib,
        hEmptySum, zero_sub, walshParityOrthogonal Finset.univ Finset.univ, if_pos rfl]
      have hNegOne : -((2 : ℝ) ^ n) / (2 : ℝ) ^ n = -1 := by
        rw [neg_div, div_self h2Pos.ne']
      rw [hNegOne]
      norm_num
    have hSplit : FiberSplit obsLin targetDist := ⟨μPos, μNeg, hObsEq, hYes, hNo⟩
    have hNotClosed : ¬ Closed (fun μ₁ μ₂ => obsLin μ₁ = obsLin μ₂) targetDist :=
      notClosedOfFiberSplit hSplit
    have hRefute : ∀ cert : FinDist (Fin n → Bool) → Prop,
        Closed (fun μ₁ μ₂ => obsLin μ₁ = obsLin μ₂) cert →
        ¬ ((∀ μ, targetDist μ → cert μ) ∧ (∀ μ, cert μ → targetDist μ)) := fun cert hClosed =>
      (agreeRefutesClosedCert (Agree := fun μ₁ μ₂ => obsLin μ₁ = obsLin μ₂)
        (PropU := targetDist) hObsEq hYes hNo cert hClosed).2.2
    exact ⟨hObsEq, hTvOne, hMargZero, hSplit, hNotClosed, hRefute⟩
  · intro i obsBit targetBit
    let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hjNe : j ≠ i := by
      intro hEq
      have hVal : j.val = i.val := congrArg Fin.val hEq
      dsimp only [j] at hVal
      split_ifs at hVal with hi0 <;> simp at hVal <;> omega
    let x₁ : Fin n → Bool := fun _ => false
    let x₂ : Fin n → Bool := fun k => if k = j then true else false
    have hObs : obsBit x₁ = obsBit x₂ := by
      dsimp only [obsBit, x₁, x₂]
      rw [if_neg hjNe.symm]
    have hYes : targetBit x₁ := by
      dsimp only [targetBit, walshParity, x₁]
      exact Finset.prod_eq_one fun _ _ => rfl
    have hNo : ¬ targetBit x₂ := by
      dsimp only [targetBit, walshParity]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hAtJ : bitSign (x₂ j) = -1 := by simp [x₂, bitSign]
      have hRest : ∏ k ∈ Finset.univ.erase j, bitSign (x₂ k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hNeK : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [x₂, hNeK, bitSign]
      rw [hAtJ, hRest, mul_one]
      norm_num
    have hSplit : FiberSplit obsBit targetBit := ⟨x₁, x₂, hObs, hYes, hNo⟩
    have hNotClosed : ¬ Closed (fun x y => obsBit x = obsBit y) targetBit :=
      notClosedOfFiberSplit hSplit
    have hRefute : ∀ cert : (Fin n → Bool) → Prop,
        Closed (fun x y => obsBit x = obsBit y) cert →
        ¬ ((∀ x, targetBit x → cert x) ∧ (∀ x, cert x → targetBit x)) := fun cert hClosed =>
      (agreeRefutesClosedCert (Agree := fun x y => obsBit x = obsBit y)
        (PropU := targetBit) hObs hYes hNo cert hClosed).2.2
    exact ⟨hSplit, hNotClosed, hRefute⟩

end Dao.Analysis.Probability.Divergences
