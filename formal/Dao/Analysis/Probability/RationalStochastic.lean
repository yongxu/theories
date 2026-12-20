import Dao.Core.Meta
import Dao.Analysis.Decision.SequentialDetection
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Quotients.QuantitativeLift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Rational Stochastic Slice, Independent Tensor Separation & Bayesian Recovery (`Dao.Analysis.RationalStochasticSlice`)

Rank-1 Mathlib stochastic substrate (`0 sorryAx`, standard axioms `[propext, Classical.choice,
Quot.sound]` only, domain-free) formalizing the exact-rational finite stochastic slice (`F5`) and
its soundness homomorphism into `Dao.Analysis.{Probability,Synthesis,QuantitativeLift}`:

1. **Strict Separation of Convex Mixing and Independent Tensor Products (`convexMixDist`,
   `marginalFst`, `marginalSnd`, `IsIndependentProduct`, `corrCoinJointDist`,
   `corrJointNotIndependentProduct`, `corrJointTvToProductEqHalf`,
   `tensorKernelPreservesIndependence`):**
   Proves that convex mixing preserves finite probability laws, that the correlated diagonal coin
   law `corrCoinJointDist` has fair marginals yet is not an independent product and stands at
   exact total-variation distance `1 / 2` from the product of its marginals, and that independent
   tensor kernels preserve independent product laws.
2. **Exact-Rational `F5` Homomorphism Soundness & Classical Bayesian Recovery (`RatFinDist`,
   `RatFinKernel`, `ratToRealDist`, `ratPushMapSound`, `ratPushKernelSound`, `ratProdDistSound`,
   `ratTvDistSound`, `ratIndependentCheckIff`, `ratEpsQuotientCheckSound`,
   `ratSupermartingaleCheckSound`, `ratSupermartingaleVilleBound`, `ratBayesRecover`,
   `ratBayesRecoverSound`):**
   Establishes zero-floating-point rational finite distributions and Markov kernels, proves exact
   commutation with real pushforwards, kernel composition, product laws, and total variation,
   bridges decidable `Bool` checkers for independence, `ε`-approximate quotients, and finite-state
   supermartingales into `QuantitativeLift.epsQuotientTStepTvBound` and
   `Synthesis.anytimeVilleInequality`, and formalizes exact rational Bayesian inversion
   (`ratBayesRecover`, the commutative diagonal specialization of Petz recovery) together with
   exact prior reconstruction and total-variation contraction.

Boundary note: classical Bayesian inversion `ratBayesRecover` and classical total-variation /
Pinsker–KL recovery inequalities belong strictly to the commutative diagonal layer. On the
non-commutative quantum CPTP operator layer, naive classical Pinsker–KL recovery bounds fail
(witnessed on a `2 × 2` Z-dephasing channel with residual violation `+0.022164`), so
non-commutative recovery requires dedicated operator-layer bounds (such as Barnum–Knill or
quantum `χ²₁`) rather than transferring classical Pinsker–KL inequalities.
-/

namespace Dao.Analysis.Probability.RationalStochastic

open scoped BigOperators
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Decision.SequentialDetection
open Dao.Analysis.Quotients.QuantitativeLift

/-! ## 1. Convex Mixing and Strict Separation of Independent Product vs. Correlated Coupling -/

section RealMixtureAndProduct

open Classical

/-- Convex mixture `p * μ + (1 - p) * ν` of two finite probability distributions for `p ∈ [0, 1]`. -/
noncomputable def convexMixDist {α : Type*} [Fintype α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ ν : FinDist α) : FinDist α where
  w a := p * μ.w a + (1 - p) * ν.w a
  nonneg a := add_nonneg (mul_nonneg hp0 (μ.nonneg a))
    (mul_nonneg (sub_nonneg.mpr hp1) (ν.nonneg a))
  sumEqOne := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.sumEqOne, ν.sumEqOne]
    ring

/-- First marginal of a joint distribution `μ` on `α × β`. -/
noncomputable def marginalFst {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist (α × β)) : FinDist α :=
  pushMap Prod.fst μ

/-- Second marginal of a joint distribution `μ` on `α × β`. -/
noncomputable def marginalSnd {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist (α × β)) : FinDist β :=
  pushMap Prod.snd μ

/-- Coordinate formula for the first marginal `(marginalFst μ).w a = ∑ b, μ.w (a, b)`. -/
theorem marginalFstWeight {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist (α × β)) (a : α) :
    (marginalFst μ).w a = ∑ b : β, μ.w (a, b) := by
  dsimp only [marginalFst, pushMap]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha']
  · intro hMem
    exact absurd (Finset.mem_univ a) hMem

/-- Coordinate formula for the second marginal `(marginalSnd μ).w b = ∑ a, μ.w (a, b)`. -/
theorem marginalSndWeight {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist (α × β)) (b : β) :
    (marginalSnd μ).w b = ∑ a : α, μ.w (a, b) := by
  dsimp only [marginalSnd, pushMap]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [hb']
  · intro hMem
    exact absurd (Finset.mem_univ b) hMem

/-- First marginal of an independent product distribution `μ₁ ⊗ μ₂` recovers `μ₁`. -/
theorem marginalFstProdDist {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) :
    marginalFst (prodDist μ₁ μ₂) = μ₁ := by
  refine FinDist.ext fun a => ?_
  rw [marginalFstWeight]
  dsimp only [prodDist]
  rw [← Finset.mul_sum, μ₂.sumEqOne, mul_one]

/-- Second marginal of an independent product distribution `μ₁ ⊗ μ₂` recovers `μ₂`. -/
theorem marginalSndProdDist {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) :
    marginalSnd (prodDist μ₁ μ₂) = μ₂ := by
  refine FinDist.ext fun b => ?_
  rw [marginalSndWeight]
  dsimp only [prodDist]
  rw [← Finset.sum_mul, μ₁.sumEqOne, one_mul]

/-- A joint distribution `μ` on `α × β` is an independent product when it equals the tensor
product of its two marginals. -/
def IsIndependentProduct {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist (α × β)) : Prop :=
  μ = prodDist (marginalFst μ) (marginalSnd μ)

/-- `IsIndependentProduct μ` holds iff `μ = prodDist μ₁ μ₂` for some pair of factor laws. -/
theorem isIndependentProductIffExists {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist (α × β)) :
    IsIndependentProduct μ ↔ ∃ (μ₁ : FinDist α) (μ₂ : FinDist β), μ = prodDist μ₁ μ₂ := by
  constructor
  · intro h
    exact ⟨marginalFst μ, marginalSnd μ, h⟩
  · rintro ⟨μ₁, μ₂, rfl⟩
    unfold IsIndependentProduct
    rw [marginalFstProdDist, marginalSndProdDist]

/-- Correlated fair-coin joint distribution `(1/2) δ_(true, true) + (1/2) δ_(false, false)`,
reusing `Dao.Analysis.Probability.Divergences.diagLift fairBool`. -/
noncomputable def corrCoinJointDist : FinDist (Bool × Bool) :=
  diagLift fairBool

/-- First marginal of `corrCoinJointDist` is the fair coin `fairBool`. -/
theorem corrCoinJointDistMarginalFst : marginalFst corrCoinJointDist = fairBool := by
  refine FinDist.ext fun a => ?_
  rw [marginalFstWeight, Fintype.sum_bool]
  cases a <;> simp [corrCoinJointDist, diagLift, fairBool]

/-- Second marginal of `corrCoinJointDist` is the fair coin `fairBool`. -/
theorem corrCoinJointDistMarginalSnd : marginalSnd corrCoinJointDist = fairBool := by
  refine FinDist.ext fun b => ?_
  rw [marginalSndWeight, Fintype.sum_bool]
  cases b <;> simp [corrCoinJointDist, diagLift, fairBool]

/-- **Correlated Joint Law Is Not an Independent Product (`corrJointNotIndependentProduct`,
P1 obstruction):** `corrCoinJointDist` cannot factor as the product of its marginals. -/
@[pillar P1 obstruction]
theorem corrJointNotIndependentProduct : ¬ IsIndependentProduct corrCoinJointDist := by
  intro hInd
  unfold IsIndependentProduct at hInd
  rw [corrCoinJointDistMarginalFst, corrCoinJointDistMarginalSnd] at hInd
  have hEval := congrArg (fun d : FinDist (Bool × Bool) => d.w (true, false)) hInd
  dsimp only [corrCoinJointDist, diagLift, prodDist, fairBool] at hEval
  rw [if_neg (by decide : true ≠ false)] at hEval
  norm_num at hEval

/-- **Exact Total-Variation Separation (`corrJointTvToProductEqHalf`):**
the correlated diagonal coin stands at exact total-variation distance `1 / 2` from the independent
product of its marginals, reusing `zeroTvFiberSplitFloor`. -/
theorem corrJointTvToProductEqHalf :
    tvDist corrCoinJointDist
      (prodDist (marginalFst corrCoinJointDist) (marginalSnd corrCoinJointDist)) = (1 / 2 : ℝ) := by
  rw [corrCoinJointDistMarginalFst, corrCoinJointDistMarginalSnd]
  have hProd : prodDist fairBool fairBool = uniformPairBool := by
    refine FinDist.ext fun _ => ?_
    dsimp only [prodDist, fairBool, uniformPairBool]
    norm_num
  rw [hProd]
  exact zeroTvFiberSplitFloor.2.2.1

/-- **Tensor Kernels Preserve Independent Products (`tensorKernelPreservesIndependence`):**
pushing `μ₁ ⊗ μ₂` through `K₁ ⊗ K₂` equals `(K₁_* μ₁) ⊗ (K₂_* μ₂)`. -/
theorem tensorKernelPreservesIndependence
    {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (K₁ : FinKernel α₁ β₁) (K₂ : FinKernel α₂ β₂)
    (μ₁ : FinDist α₁) (μ₂ : FinDist α₂) :
    pushKernel (tensorKernel K₁ K₂) (prodDist μ₁ μ₂) =
      prodDist (pushKernel K₁ μ₁) (pushKernel K₂ μ₂) := by
  refine FinDist.ext fun b => ?_
  obtain ⟨b₁, b₂⟩ := b
  dsimp only [pushKernel, tensorKernel, prodDist]
  rw [Fintype.sum_prod_type]
  calc ∑ a₁ : α₁, ∑ a₂ : α₂, (μ₁.w a₁ * μ₂.w a₂) * ((K₁ a₁).w b₁ * (K₂ a₂).w b₂)
      = ∑ a₁ : α₁, (μ₁.w a₁ * (K₁ a₁).w b₁) * (∑ a₂ : α₂, μ₂.w a₂ * (K₂ a₂).w b₂) := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => by ring
    _ = (∑ a₁ : α₁, μ₁.w a₁ * (K₁ a₁).w b₁) * (∑ a₂ : α₂, μ₂.w a₂ * (K₂ a₂).w b₂) :=
        (Finset.sum_mul _ _ _).symm

/-- Corollary: pushing any `IsIndependentProduct` law through `tensorKernel K₁ K₂` stays an
independent product. -/
theorem tensorKernelPreservesIsIndependentProduct
    {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (K₁ : FinKernel α₁ β₁) (K₂ : FinKernel α₂ β₂)
    {μ : FinDist (α₁ × α₂)} (hInd : IsIndependentProduct μ) :
    IsIndependentProduct (pushKernel (tensorKernel K₁ K₂) μ) := by
  rw [hInd, tensorKernelPreservesIndependence]
  exact (isIndependentProductIffExists _).mpr
    ⟨pushKernel K₁ (marginalFst μ), pushKernel K₂ (marginalSnd μ), rfl⟩

end RealMixtureAndProduct

/-! ## 2. Exact-Rational `F5` Homomorphism Soundness & Rational Bayesian Recovery -/

private theorem ratCastSum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ((∑ i ∈ s, f i : ℚ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Rat.cast_add, ih]

/-- Exact rational finite probability distribution (`F5` zero-floating-point carrier). -/
structure RatFinDist (α : Type*) [Fintype α] where
  w : α → ℚ
  nonneg : ∀ a, 0 ≤ w a
  sumEqOne : ∑ a : α, w a = 1

/-- Extensionality for exact rational finite distributions. -/
theorem RatFinDist.ext {α : Type*} [Fintype α] {μ ν : RatFinDist α}
    (h : ∀ a, μ.w a = ν.w a) : μ = ν := by
  cases μ
  cases ν
  congr 1
  exact funext h

/-- Exact rational finite Markov transition kernel `α → Δ_ℚ(β)`. -/
def RatFinKernel (α β : Type*) [Fintype β] : Type _ :=
  α → RatFinDist β

/-- Order-preserving homomorphism embedding `RatFinDist α` into real `FinDist α`. -/
noncomputable def ratToRealDist {α : Type*} [Fintype α] (μ : RatFinDist α) : FinDist α where
  w a := (μ.w a : ℝ)
  nonneg a := Rat.cast_nonneg.mpr (μ.nonneg a)
  sumEqOne := by
    rw [← ratCastSum, μ.sumEqOne, Rat.cast_one]

/-- Homomorphism embedding `RatFinKernel α β` into real `FinKernel α β`. -/
noncomputable def ratToRealKernel {α β : Type*} [Fintype β]
    (K : RatFinKernel α β) : FinKernel α β :=
  fun a => ratToRealDist (K a)

/-- `ratToRealDist` is injective. -/
theorem ratToRealDistInjective {α : Type*} [Fintype α] {μ ν : RatFinDist α}
    (h : ratToRealDist μ = ratToRealDist ν) : μ = ν := by
  refine RatFinDist.ext fun a => ?_
  have hw : (μ.w a : ℝ) = (ν.w a : ℝ) := congrArg (fun d : FinDist α => d.w a) h
  exact (Rat.cast_strictMono (K := ℝ)).injective hw

/-- Computable rational pushforward along a deterministic map `f : α → β`. -/
def ratPushMap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (μ : RatFinDist α) : RatFinDist β where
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

/-- `ratPushMap` commutes strictly with `ratToRealDist` and `Probability.pushMap`. -/
theorem ratPushMapSound {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (μ : RatFinDist α) :
    ratToRealDist (ratPushMap f μ) = pushMap f (ratToRealDist μ) := by
  refine FinDist.ext fun b => ?_
  dsimp only [ratToRealDist, ratPushMap, pushMap]
  rw [ratCastSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Rat.cast_zero]

/-- Computable rational Chapman–Kolmogorov kernel pushforward. -/
def ratPushKernel {α β : Type*} [Fintype α] [Fintype β]
    (K : RatFinKernel α β) (μ : RatFinDist α) : RatFinDist β where
  w b := ∑ a : α, μ.w a * (K a).w b
  nonneg b := Finset.sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) ((K a).nonneg b)
  sumEqOne := by
    rw [Finset.sum_comm]
    calc ∑ a : α, ∑ b : β, μ.w a * (K a).w b
        = ∑ a : α, μ.w a * (∑ b : β, (K a).w b) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a : α, μ.w a := Finset.sum_congr rfl fun a _ => by rw [(K a).sumEqOne, mul_one]
      _ = 1 := μ.sumEqOne

/-- **`F5` Kernel Pushforward Homomorphism (`ratPushKernelSound`):**
rational kernel pushforward commutes strictly with `ratToRealDist`. -/
theorem ratPushKernelSound {α β : Type*} [Fintype α] [Fintype β]
    (K : RatFinKernel α β) (μ : RatFinDist α) :
    ratToRealDist (ratPushKernel K μ) = pushKernel (ratToRealKernel K) (ratToRealDist μ) := by
  refine FinDist.ext fun b => ?_
  dsimp only [ratToRealDist, ratToRealKernel, ratPushKernel, pushKernel]
  rw [ratCastSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Rat.cast_mul]

/-- Computable rational independent product distribution `μ₁ ⊗ μ₂`. -/
def ratProdDist {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : RatFinDist α) (μ₂ : RatFinDist β) : RatFinDist (α × β) where
  w ab := μ₁.w ab.1 * μ₂.w ab.2
  nonneg ab := mul_nonneg (μ₁.nonneg ab.1) (μ₂.nonneg ab.2)
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    calc ∑ a : α, ∑ b : β, μ₁.w a * μ₂.w b
        = ∑ a : α, μ₁.w a * (∑ b : β, μ₂.w b) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by simp [μ₂.sumEqOne, μ₁.sumEqOne]

/-- Computable rational independent tensor kernel `K₁ ⊗ K₂`. -/
def ratTensorKernel {α₁ α₂ β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (K₁ : RatFinKernel α₁ β₁) (K₂ : RatFinKernel α₂ β₂) :
    RatFinKernel (α₁ × α₂) (β₁ × β₂) :=
  fun a => ratProdDist (K₁ a.1) (K₂ a.2)

/-- **`F5` Product Distribution Homomorphism (`ratProdDistSound`):**
rational product distribution commutes strictly with `ratToRealDist` and `Probability.prodDist`. -/
theorem ratProdDistSound {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : RatFinDist α) (μ₂ : RatFinDist β) :
    ratToRealDist (ratProdDist μ₁ μ₂) = prodDist (ratToRealDist μ₁) (ratToRealDist μ₂) := by
  refine FinDist.ext fun ab => ?_
  dsimp only [ratToRealDist, ratProdDist, prodDist]
  exact Rat.cast_mul (μ₁.w ab.1) (μ₂.w ab.2)

/-- `ratTensorKernel` commutes strictly with `ratToRealKernel` and `Probability.tensorKernel`. -/
theorem ratTensorKernelSound {α₁ α₂ β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (K₁ : RatFinKernel α₁ β₁) (K₂ : RatFinKernel α₂ β₂) :
    ratToRealKernel (ratTensorKernel K₁ K₂) =
      tensorKernel (ratToRealKernel K₁) (ratToRealKernel K₂) := by
  funext a
  exact ratProdDistSound (K₁ a.1) (K₂ a.2)

/-- Exact rational total-variation distance `(1 / 2) * ∑ a, |μ.w a - ν.w a|`. -/
def ratTvDist {α : Type*} [Fintype α] (μ ν : RatFinDist α) : ℚ :=
  (1 / 2 : ℚ) * ∑ a : α, |μ.w a - ν.w a|

/-- **`F5` Total-Variation Homomorphism (`ratTvDistSound`):**
casting `ratTvDist μ ν` to `ℝ` equals `Probability.tvDist` on the embedded real distributions. -/
theorem ratTvDistSound {α : Type*} [Fintype α] (μ ν : RatFinDist α) :
    (ratTvDist μ ν : ℝ) = tvDist (ratToRealDist μ) (ratToRealDist ν) := by
  dsimp only [ratTvDist, tvDist, ratToRealDist]
  have hHalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [Rat.cast_mul, hHalf, ratCastSum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Rat.cast_abs, Rat.cast_sub]

/-- Computable rational first marginal. -/
def ratMarginalFst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (μ : RatFinDist (α × β)) : RatFinDist α :=
  ratPushMap Prod.fst μ

/-- Computable rational second marginal. -/
def ratMarginalSnd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : RatFinDist (α × β)) : RatFinDist β :=
  ratPushMap Prod.snd μ

/-- Computable `F5` independence checker via exact rational cross-multiplication. -/
def checkRatIndependent {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : RatFinDist (α × β)) : Bool :=
  decide (∀ p : α × β, μ.w p = (ratMarginalFst μ).w p.1 * (ratMarginalSnd μ).w p.2)

/-- Exact soundness and completeness of `checkRatIndependent` against `IsIndependentProduct`. -/
theorem ratIndependentCheckIff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : RatFinDist (α × β)) :
    checkRatIndependent μ = true ↔ IsIndependentProduct (ratToRealDist μ) := by
  unfold checkRatIndependent IsIndependentProduct
  rw [decide_eq_true_iff]
  have hFst : marginalFst (ratToRealDist μ) = ratToRealDist (ratMarginalFst μ) :=
    (ratPushMapSound Prod.fst μ).symm
  have hSnd : marginalSnd (ratToRealDist μ) = ratToRealDist (ratMarginalSnd μ) :=
    (ratPushMapSound Prod.snd μ).symm
  rw [hFst, hSnd, ← ratProdDistSound]
  constructor
  · intro h
    refine FinDist.ext fun p => ?_
    dsimp only [ratToRealDist, ratProdDist]
    exact congrArg (fun q : ℚ => (q : ℝ)) (h p)
  · intro h p
    exact congrArg (fun d : RatFinDist (α × β) => d.w p) (ratToRealDistInjective h)

/-- Exact rational correlated fair-coin witness in `F5`. -/
def ratCorrCoinJointDist : RatFinDist (Bool × Bool) where
  w p := if p.1 = p.2 then (1 / 2 : ℚ) else 0
  nonneg p := by
    split_ifs <;> norm_num
  sumEqOne := by
    simp [Fintype.sum_prod_type]

/-- `ratCorrCoinJointDist` embeds to `corrCoinJointDist`. -/
theorem ratCorrCoinJointDistSound :
    ratToRealDist ratCorrCoinJointDist = corrCoinJointDist := by
  refine FinDist.ext fun p => ?_
  dsimp only [ratToRealDist, ratCorrCoinJointDist, corrCoinJointDist, diagLift, fairBool]
  by_cases h : p.1 = p.2
  · rw [if_pos h, if_pos h]
    norm_num
  · rw [if_neg h, if_neg h, Rat.cast_zero]

/-- Computable `F5` refutation witness: `checkRatIndependent` returns `false` on the correlated
coin, and its exact rational TV distance to the product of its marginals is `1 / 2`. -/
theorem ratCorrCoinWitness :
    checkRatIndependent ratCorrCoinJointDist = false ∧
    ratTvDist ratCorrCoinJointDist
      (ratProdDist (ratMarginalFst ratCorrCoinJointDist)
        (ratMarginalSnd ratCorrCoinJointDist)) = (1 / 2 : ℚ) := by
  constructor
  · cases h : checkRatIndependent ratCorrCoinJointDist with
    | false => rfl
    | true =>
      have hInd := (ratIndependentCheckIff ratCorrCoinJointDist).mp h
      rw [ratCorrCoinJointDistSound] at hInd
      exact False.elim (corrJointNotIndependentProduct hInd)
  · apply (Rat.cast_strictMono (K := ℝ)).injective
    unfold ratMarginalFst ratMarginalSnd
    rw [ratTvDistSound, ratProdDistSound, ratPushMapSound, ratPushMapSound,
      ratCorrCoinJointDistSound]
    have hHalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hHalf]
    exact corrJointTvToProductEqHalf

/-- Computable `F5` checker for rational `ε`-approximate stochastic quotients. -/
def checkRatEpsQuotient {S Q Act : Type*} [Fintype S] [Fintype Q] [Fintype Act] [DecidableEq Q]
    (q : S → Q) (K : S → Act → RatFinDist S) (KBar : Q → Act → RatFinDist Q) (ε : ℚ) : Bool :=
  decide (∀ s : S, ∀ a : Act, ratTvDist (ratPushMap q (K s a)) (KBar (q s) a) ≤ ε)

/-- **`F5` `ε`-Quotient Checker Soundness (`ratEpsQuotientCheckSound`, P3 construction):**
when `checkRatEpsQuotient` returns `true`, the embedded real kernels satisfy
`QuantitativeLift.IsEpsApproxQuotient` and therefore obey the `T`-step rollout TV bound `T * ε`. -/
@[pillar P3 construction]
theorem ratEpsQuotientCheckSound {S Q Act : Type*} [Fintype S] [Fintype Q] [Fintype Act]
    [DecidableEq Q]
    (q : S → Q) (K : S → Act → RatFinDist S) (KBar : Q → Act → RatFinDist Q) (ε : ℚ)
    (hOk : checkRatEpsQuotient q K KBar ε = true) :
    IsEpsApproxQuotient q (fun s a => ratToRealDist (K s a))
      (fun z a => ratToRealDist (KBar z a)) (ε : ℝ) ∧
    ∀ (a : Act) (p₀ : RatFinDist S) (T : ℕ),
      tvDist (pushMap q (iterKernel (fun s => ratToRealDist (K s a)) T (ratToRealDist p₀)))
        (iterKernel (fun z => ratToRealDist (KBar z a)) T (pushMap q (ratToRealDist p₀))) ≤
        (T : ℝ) * (ε : ℝ) := by
  unfold checkRatEpsQuotient at hOk
  have hRat : ∀ s a, ratTvDist (ratPushMap q (K s a)) (KBar (q s) a) ≤ ε :=
    decide_eq_true_iff.mp hOk
  have hEps : IsEpsApproxQuotient q (fun s a => ratToRealDist (K s a))
      (fun z a => ratToRealDist (KBar z a)) (ε : ℝ) := by
    intro s a
    rw [← ratPushMapSound q (K s a), ← ratTvDistSound]
    exact Rat.cast_le.mpr (hRat s a)
  exact ⟨hEps, fun a p₀ T => epsQuotientTStepTvBound q _ _ hEps a (ratToRealDist p₀) T⟩

/-- Computable `F5` checker for a nonnegative finite-state rational Markov supermartingale. -/
def checkRatSupermartingale {S : Type*} [Fintype S]
    (K : RatFinKernel S S) (V : S → ℚ) : Bool :=
  decide ((∀ s : S, 0 ≤ V s) ∧ (∀ s : S, ∑ s' : S, (K s).w s' * V s' ≤ V s))

/-- Lift a finite-state Markov kernel `K` from initial state `s₀` to a history-indexed kernel. -/
noncomputable def markovHistoryKernel {S : Type*} [Fintype S]
    (K : FinKernel S S) (s₀ : S) : List S → FinDist S
  | [] => K s₀
  | s :: _ => K s

/-- Lift a state potential `V` from initial state `s₀` to a history-indexed adapted process. -/
def markovHistoryProcess {S : Type*} (V : S → ℝ) (s₀ : S) : List S → ℝ
  | [] => V s₀
  | s :: _ => V s

/-- **`F5` Supermartingale Checker Soundness (`ratSupermartingaleCheckSound`, P2 construction):**
when `checkRatSupermartingale K V` returns `true`, `V` casts to a real nonnegative Markov
supermartingale and induces a `Synthesis.IsNonnegSupermartingale` from every initial state `s₀`. -/
@[pillar P2 construction]
theorem ratSupermartingaleCheckSound {S : Type*} [Fintype S]
    (K : RatFinKernel S S) (V : S → ℚ)
    (hOk : checkRatSupermartingale K V = true) :
    (∀ s : S, 0 ≤ (V s : ℝ)) ∧
    (∀ s : S, ∑ s' : S, (ratToRealKernel K s).w s' * (V s' : ℝ) ≤ (V s : ℝ)) ∧
    (∀ s₀ : S,
      IsNonnegSupermartingale
        (markovHistoryKernel (ratToRealKernel K) s₀)
        (markovHistoryProcess (fun s => (V s : ℝ)) s₀)) := by
  unfold checkRatSupermartingale at hOk
  obtain ⟨hNonneg, hStep⟩ := decide_eq_true_iff.mp hOk
  have hNonnegR : ∀ s : S, 0 ≤ (V s : ℝ) := fun s => Rat.cast_nonneg.mpr (hNonneg s)
  have hStepR : ∀ s : S, ∑ s' : S, (ratToRealKernel K s).w s' * (V s' : ℝ) ≤ (V s : ℝ) := by
    intro s
    have hEq : ∑ s' : S, (ratToRealKernel K s).w s' * (V s' : ℝ) =
        ((∑ s' : S, (K s).w s' * V s' : ℚ) : ℝ) := by
      rw [ratCastSum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      dsimp only [ratToRealKernel, ratToRealDist]
      exact (Rat.cast_mul ((K s).w s') (V s')).symm
    rw [hEq]
    exact Rat.cast_le.mpr (hStep s)
  refine ⟨hNonnegR, hStepR, fun s₀ => ⟨?_, ?_⟩⟩
  · intro h
    cases h with
    | nil => exact hNonnegR s₀
    | cons s _ => exact hNonnegR s
  · intro h
    cases h with
    | nil => exact hStepR s₀
    | cons s _ => exact hStepR s

/-- Anytime-valid Ville crossing bound induced directly by `checkRatSupermartingale`. -/
theorem ratSupermartingaleVilleBound {S : Type*} [Fintype S]
    (K : RatFinKernel S S) (V : S → ℚ)
    (hOk : checkRatSupermartingale K V = true)
    (s₀ : S) (hInit : V s₀ ≤ 1) {α : ℝ} (hα : 0 < α) (T : ℕ) :
    treeProb (markovHistoryKernel (ratToRealKernel K) s₀)
      (crossed (markovHistoryProcess (fun s => (V s : ℝ)) s₀) (1 / α)) [] T ≤ α := by
  have hSm := (ratSupermartingaleCheckSound K V hOk).2.2 s₀
  have hInitR : markovHistoryProcess (fun s => (V s : ℝ)) s₀ [] ≤ 1 := by
    change (V s₀ : ℝ) ≤ (1 : ℝ)
    rw [← Rat.cast_one]
    exact Rat.cast_le.mpr hInit
  exact anytimeVilleInequality _ _ hα hSm hInitR T

/-- **Exact Rational Bayesian Recovery (`ratBayesRecover`):**
computable classical Bayesian inversion (commutative diagonal Petz recovery kernel)
`R_{π, K} : Y → Δ_ℚ(X)` associated with rational prior `π` and forward kernel `K`, falling back to
`π` on zero-probability outcomes.

Note: this exact rational recovery formula and its classical total-variation contraction belong to
the commutative diagonal layer; non-commutative quantum CPTP recovery cannot naively import
classical Pinsker–KL bounds (see the module header boundary note). -/
def ratBayesRecover {X Y : Type*} [Fintype X] [Fintype Y]
    (π : RatFinDist X) (K : RatFinKernel X Y) : RatFinKernel Y X :=
  fun y =>
    if hZero : (ratPushKernel K π).w y = 0 then
      π
    else
      { w := fun x => (π.w x * (K x).w y) / (ratPushKernel K π).w y
        nonneg := fun x =>
          div_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y))
            ((ratPushKernel K π).nonneg y)
        sumEqOne := by
          rw [← Finset.sum_div]
          exact div_self hZero }

/-- Exact rational Bayes joint identity (detailed balance):
`(K_* π)(y) * R_{π, K}(y)(x) = π(x) * K(x, y)` for all `x, y`, including zero-mass outcomes. -/
theorem ratBayesRecoverJointIdentity {X Y : Type*} [Fintype X] [Fintype Y]
    (π : RatFinDist X) (K : RatFinKernel X Y) (x : X) (y : Y) :
    (ratPushKernel K π).w y * (ratBayesRecover π K y).w x = π.w x * (K x).w y := by
  by_cases hZero : (ratPushKernel K π).w y = 0
  · simp only [ratBayesRecover, dif_pos hZero]
    rw [hZero, zero_mul]
    have hSumZero : ∑ x' ∈ (Finset.univ : Finset X), π.w x' * (K x').w y = 0 := hZero
    have hNonneg : ∀ x' ∈ (Finset.univ : Finset X), (0 : ℚ) ≤ π.w x' * (K x').w y :=
      fun x' _ => mul_nonneg (π.nonneg x') ((K x').nonneg y)
    have hAllZero : ∀ x' ∈ (Finset.univ : Finset X), π.w x' * (K x').w y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSumZero
    exact (hAllZero x (Finset.mem_univ x)).symm
  · simp only [ratBayesRecover, dif_neg hZero]
    exact mul_div_cancel₀ (π.w x * (K x).w y) hZero

/-- Exact rational prior reconstruction: `R_{π, K} (K_* π) = π` identically in `Δ_ℚ(X)`. -/
theorem ratBayesRecoverPriorFixed {X Y : Type*} [Fintype X] [Fintype Y]
    (π : RatFinDist X) (K : RatFinKernel X Y) :
    ratPushKernel (ratBayesRecover π K) (ratPushKernel K π) = π := by
  refine RatFinDist.ext fun x => ?_
  dsimp only [ratPushKernel]
  calc ∑ y : Y, (ratPushKernel K π).w y * (ratBayesRecover π K y).w x
      = ∑ y : Y, π.w x * (K x).w y :=
        Finset.sum_congr rfl fun y _ => ratBayesRecoverJointIdentity π K x y
    _ = π.w x * ∑ y : Y, (K x).w y := (Finset.mul_sum _ _ _).symm
    _ = π.w x := by rw [(K x).sumEqOne, mul_one]

/-- **`F5` Rational Bayesian Recovery Soundness (`ratBayesRecoverSound`, P2 construction):**
after embedding into `FinDist`, `ratBayesRecover π K` satisfies exact real Bayes detailed balance,
reconstructs `ratToRealDist π` exactly from `pushKernel K π`, and contracts total-variation error
against the reference prior via `tvDistDpi`. -/
@[pillar P2 construction]
theorem ratBayesRecoverSound {X Y : Type*} [Fintype X] [Fintype Y]
    (π : RatFinDist X) (K : RatFinKernel X Y) :
    (∀ x y,
      (pushKernel (ratToRealKernel K) (ratToRealDist π)).w y *
        (ratToRealKernel (ratBayesRecover π K) y).w x =
      (ratToRealDist π).w x * (ratToRealKernel K x).w y) ∧
    pushKernel (ratToRealKernel (ratBayesRecover π K))
        (pushKernel (ratToRealKernel K) (ratToRealDist π)) = ratToRealDist π ∧
    (∀ μ : RatFinDist X,
      tvDist
        (pushKernel (ratToRealKernel (ratBayesRecover π K))
          (pushKernel (ratToRealKernel K) (ratToRealDist μ)))
        (ratToRealDist π) ≤
      tvDist
        (pushKernel (ratToRealKernel K) (ratToRealDist μ))
        (pushKernel (ratToRealKernel K) (ratToRealDist π))) := by
  have hJoint : ∀ x y,
      (pushKernel (ratToRealKernel K) (ratToRealDist π)).w y *
        (ratToRealKernel (ratBayesRecover π K) y).w x =
      (ratToRealDist π).w x * (ratToRealKernel K x).w y := by
    intro x y
    rw [← ratPushKernelSound K π]
    dsimp only [ratToRealKernel, ratToRealDist]
    rw [← Rat.cast_mul, ← Rat.cast_mul, ratBayesRecoverJointIdentity π K x y]
  have hFixed : pushKernel (ratToRealKernel (ratBayesRecover π K))
      (pushKernel (ratToRealKernel K) (ratToRealDist π)) = ratToRealDist π := by
    rw [← ratPushKernelSound K π,
      ← ratPushKernelSound (ratBayesRecover π K) (ratPushKernel K π),
      ratBayesRecoverPriorFixed π K]
  refine ⟨hJoint, hFixed, fun μ => ?_⟩
  have hDpi := tvDistDpi (ratToRealKernel (ratBayesRecover π K))
    (pushKernel (ratToRealKernel K) (ratToRealDist μ))
    (pushKernel (ratToRealKernel K) (ratToRealDist π))
  rwa [hFixed] at hDpi

end Dao.Analysis.Probability.RationalStochastic
