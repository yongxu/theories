import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.DonskerVaradhan
import OperationalSpace.Models.ClassicalL2

/-!
# Open Frontier 5 (`OF5`): Dimension-Free Base-Norm DPI, Infinite-Dimensional `ℓ¹(ℕ)` Witness, & Quantitative Classical Petz `ε`-Recovery

Open Question 5 (`OF5`), 2 December 2026. Extends Core Kernel II (`OperationalSpace.Base`,
`OperationalSpace.Classicality`, `OperationalSpace.DonskerVaradhan`, `OperationalSpace.Models.ClassicalL2`)
beyond finite-dimensional Type I / `Fintype` settings and beyond brittle zero-loss equality:

1. **Dimension-Free Base-Norm & Dual Order-Unit DPI (Zero `[Fintype]`):**
   - `PositiveContractiveMap`, `OperationalChannel.toPositiveContractiveMap`, `general_baseNorm_dpi`,
     `general_baseDist_dpi`: any positive unit-nonincreasing linear map `Φ : V₁ →ₗ[ℝ] V₂` between
     arbitrary real `BaseNormSpace`s contracts `baseNorm` and `baseDist` without `[Fintype]`.
   - `OrderUnitElement`, `OrderUnitElement.orderUnitNorm`, `OrderUnitElement.pullback`,
     `dual_orderUnit_contraction_dpi`, `abs_eval_le_orderUnitNorm_baseNorm`: dual order-unit
     functionals pull back contractively (`‖a ∘ Φ‖_u ≤ ‖a‖_u`) and pair continuously with
     `baseNorm` (`|a(x)| ≤ ‖a‖_u * baseNorm x`).
2. **Genuine Infinite-Dimensional `ℓ¹(ℕ)` Operational Witness (Not Finite-Support-Only):**
   - `l1StateSpace` (`L1Seq := ℓ¹(ℕ, ℝ)`): concrete `BaseNormSpace` of summable real sequences
     (`Summable (fun n : ℕ => |f n|)`), with `l1_baseNorm_eq_tsum`, `l1_baseNorm_eq_lp_norm`,
     and `l1_isSeparated`.
   - `l1BasisVec_linearIndependent`, `l1BaseNormSpace_infinite_dim`: `L1Seq` admits no injective
     linear map into any finite-dimensional `Fin N → ℝ`.
   - `geometricState`: explicit state `n ↦ (1 / 2) ^ (n + 1)` with infinite support
     (`Set.Infinite { n : ℕ | geometricState.val n ≠ 0 }`).
   - `NatMarkovKernel`, `NatMarkovKernel.toChannel`, `l1_nat_infinite_dim_operational_dpi`:
     trace-preserving positive Markov kernels on `ℕ` act as `OperationalChannel`s on all of
     `ℓ¹(ℕ)` via Fubini/Tonelli (`summable_prod_of_nonneg` + `Summable.tsum_comm'`) and satisfy
     exact infinite-dimensional base-distance DPI.
3. **Bayesian Transpose / Classical Petz Recovery & Quantitative `ε`-Stability:**
   - `petzBayesKernel`, `petzBayesChannel`, `petzBayesRecovery`: classical Bayesian transpose
     channel relative to a full-support prior `π` (`IsFullSupportPrior Finset.univ π.w`).
   - `petzBayesRecovery_fixes_prior`, `IsSufficientFor`, `petzBayesRecovery_exact_on_sufficient`:
     exact recovery `R(T(p)) = p` when `T` is sufficient / preserves likelihood ratios on fibers.
   - `classical_pinsker_divergence`, `petz_kl_chain_ineq`, `petz_approximate_recovery_bound`,
     `chi2_bounds_l1_sq`: quantitative `L¹` and `tvDist` recovery bounds
     `‖p - R(T(p))‖₁ ≤ Real.sqrt (2 * ε)` and `tvDist p (R(T(p))) ≤ Real.sqrt (ε / 2)` when
     relative-entropy pass-through loss is at most `ε ≥ 0`, plus `χ²` Cauchy–Schwarz control.
   - `epsilon_passthrough_stability`: quantitative `ε`-pass-through distinguishability floor
     `baseDist p q - Real.sqrt (2 * ε) ≤ baseDist (T p) (T q)`.

## Remaining Mathlib Frontier Wall (`OF5`)

What is **not** formalized here (remaining Mathlib frontier, with zero axioms smuggled):
- Note that the pinned Mathlib checkout already includes `WStarAlgebra`
  (`Mathlib.Analysis.VonNeumannAlgebra.Basic`) and generic continuous functional calculus
  `CFC.log_monotoneOn` (`Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order`).
- Still missing from this formalization (requiring non-commutative operator-algebraic machinery
  and remaining outside the suite): Tomita–Takesaki / Haagerup modular automorphism theory (`Δ^{it}`),
  Lieb's concavity theorem, semifinite von Neumann Umegaki relative-entropy DPI on general `B(H)` /
  Type II–III algebras, and the universal JRSWW rotated Petz recovery bound
  `D(ρ ‖ σ) - D(Φ(ρ) ‖ Φ(σ)) ≥ -2 log F(ρ, R_{σ,Φ}(Φ(ρ)))`.
  Note also that Section 3 (classical Bayesian / Petz `ε`-recovery) operates over finite
  `[Fintype X] [Fintype Y]` spaces with full-support priors, whereas Sections 1–2 establish
  genuine infinite-dimensional base-norm and `ℓ¹(ℕ)` Markov operational DPI without `[Fintype]`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, and depend only on Lean's three
standard axioms (`Classical.choice`, `Quot.sound`, `propext`) via Mathlib.
-/

namespace OpenFrontier.InfiniteDimAndRecovery

open scoped BigOperators ENNReal NNReal
open OperationalSpace
open OperationalSpace.DonskerVaradhan
open OperationalSpace.Models.ClassicalL2

universe u v w

/-! ## Section 1: Dimension-Free Base-Norm DPI & Dual Order-Unit Contraction (No `[Fintype]`) -/

/-- Positive unit-nonincreasing (sub-unital / trace-nonincreasing) linear map between arbitrary
`BaseNormSpace`s, with no `[Fintype]` or finite-dimensionality assumption. -/
structure PositiveContractiveMap {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (B₁ : BaseNormSpace V₁) (B₂ : BaseNormSpace V₂) where
  map : V₁ →ₗ[ℝ] V₂
  maps_pos : ∀ {x : V₁}, B₁.Pos x → B₂.Pos (map x)
  unit_le : ∀ {x : V₁}, B₁.Pos x → B₂.unit (map x) ≤ B₁.unit x

/-- Identity positive contractive map. -/
def PositiveContractiveMap.id {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : PositiveContractiveMap B B where
  map := LinearMap.id
  maps_pos := fun h => h
  unit_le := fun _ => le_rfl

/-- Sequential composition of positive contractive maps. -/
def PositiveContractiveMap.comp {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₃] [Module ℝ V₃]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₃ : BaseNormSpace V₃}
    (Ψ : PositiveContractiveMap B₂ B₃) (Φ : PositiveContractiveMap B₁ B₂) :
    PositiveContractiveMap B₁ B₃ where
  map := Ψ.map.comp Φ.map
  maps_pos := fun h => Ψ.maps_pos (Φ.maps_pos h)
  unit_le := fun h => (Ψ.unit_le (Φ.maps_pos h)).trans (Φ.unit_le h)

/-- Every unit-preserving `OperationalChannel` is a `PositiveContractiveMap`. -/
def OperationalChannel.toPositiveContractiveMap {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : OperationalChannel B₁ B₂) : PositiveContractiveMap B₁ B₂ where
  map := Φ.map
  maps_pos := Φ.maps_pos
  unit_le := fun {x} _ => le_of_eq (Φ.preserves_unit x)

/-- **Dimension-Free Base-Norm DPI (`general_baseNorm_dpi`):**
Every positive unit-nonincreasing linear map between arbitrary (possibly infinite-dimensional)
`BaseNormSpace`s contracts the intrinsic split base-norm, with zero `[Fintype]` hypothesis. -/
theorem general_baseNorm_dpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveContractiveMap B₁ B₂) (x : V₁) :
    B₂.baseNorm (Φ.map x) ≤ B₁.baseNorm x := by
  refine B₁.le_baseNorm fun p q hp hq hEq => ?_
  have hmap : Φ.map x = Φ.map p - Φ.map q := by rw [hEq, map_sub]
  have hle := B₂.baseNorm_le_of_split (Φ.maps_pos hp) (Φ.maps_pos hq) hmap
  exact hle.trans (add_le_add (Φ.unit_le hp) (Φ.unit_le hq))

/-- **Dimension-Free Base-Distance DPI (`general_baseDist_dpi`):**
Every positive unit-nonincreasing linear map contracts `baseDist` across arbitrary carriers. -/
theorem general_baseDist_dpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveContractiveMap B₁ B₂) (x y : V₁) :
    B₂.baseDist (Φ.map x) (Φ.map y) ≤ B₁.baseDist x y := by
  unfold BaseNormSpace.baseDist
  rw [← map_sub]
  exact mul_le_mul_of_nonneg_left (general_baseNorm_dpi Φ (x - y)) (by norm_num)

/-- Element of the dual order-unit space of a `BaseNormSpace`: a linear functional `form : V →ₗ[ℝ] ℝ`
uniformly dominated by a nonnegative multiple of `B.unit` on the positive cone `B.Pos`. -/
structure OrderUnitElement {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) where
  form : V →ₗ[ℝ] ℝ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  abs_le_bound : ∀ {x : V}, B.Pos x → |form x| ≤ bound * B.unit x

/-- Embed any `OperationalSpace.Effect B` into the dual order-unit space with bound `1`. -/
def OrderUnitElement.ofEffect {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : Effect B) : OrderUnitElement B where
  form := e.form
  bound := 1
  bound_nonneg := zero_le_one
  abs_le_bound := fun {x} hx => by
    rw [one_mul, abs_of_nonneg (e.nonneg_on_pos hx)]
    exact e.le_unit_on_pos hx

/-- Set of nonnegative order-unit dominance constants `c` for `a : OrderUnitElement B`. -/
def OrderUnitElement.normSet {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) : Set ℝ :=
  { c : ℝ | 0 ≤ c ∧ ∀ {x : V}, B.Pos x → |a.form x| ≤ c * B.unit x }

/-- Intrinsic dual order-unit norm `‖a‖_u := sInf { c ≥ 0 | ∀ x ∈ Pos, |a(x)| ≤ c * unit(x) }`. -/
noncomputable def OrderUnitElement.orderUnitNorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) : ℝ :=
  sInf a.normSet

theorem OrderUnitElement.normSet_nonempty {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) : a.normSet.Nonempty :=
  ⟨a.bound, a.bound_nonneg, a.abs_le_bound⟩

theorem OrderUnitElement.normSet_bddBelow {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) : BddBelow a.normSet :=
  ⟨0, fun _ hc => hc.1⟩

theorem OrderUnitElement.orderUnitNorm_nonneg {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) : 0 ≤ a.orderUnitNorm :=
  le_csInf a.normSet_nonempty fun _ hc => hc.1

theorem OrderUnitElement.orderUnitNorm_le {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ {x : V}, B.Pos x → |a.form x| ≤ c * B.unit x) :
    a.orderUnitNorm ≤ c :=
  csInf_le a.normSet_bddBelow ⟨hc0, hc⟩

theorem OrderUnitElement.abs_eval_le_orderUnitNorm_unit {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) {x : V} (hx : B.Pos x) :
    |a.form x| ≤ a.orderUnitNorm * B.unit x := by
  rcases eq_or_lt_of_le (B.unit_nonneg hx) with hu0 | huPos
  · have hbound : |a.form x| ≤ 0 := by
      have h := a.abs_le_bound hx
      rwa [← hu0, mul_zero] at h
    have hzero : |a.form x| = 0 := le_antisymm hbound (abs_nonneg _)
    rw [hzero, ← hu0, mul_zero]
  · have hdiv : |a.form x| / B.unit x ≤ a.orderUnitNorm := by
      refine le_csInf a.normSet_nonempty fun c hc => ?_
      exact (div_le_iff₀ huPos).mpr (hc.2 hx)
    exact (div_le_iff₀ huPos).mp hdiv

/-- **Dual Pairing Inequality (`abs_eval_le_orderUnitNorm_baseNorm`):**
For any vector `x : V` in an arbitrary `BaseNormSpace V`, `|a(x)| ≤ ‖a‖_u * baseNorm x`. -/
theorem abs_eval_le_orderUnitNorm_baseNorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (a : OrderUnitElement B) (x : V) :
    |a.form x| ≤ a.orderUnitNorm * B.baseNorm x := by
  have hun : 0 ≤ a.orderUnitNorm := a.orderUnitNorm_nonneg
  rcases eq_or_lt_of_le hun with hu0 | huPos
  · have hzero : |a.form x| = 0 := by
      obtain ⟨p, q, hp, hq, hEq⟩ := B.generating x
      have hp0 : |a.form p| ≤ 0 := by
        simpa [← hu0] using a.abs_eval_le_orderUnitNorm_unit hp
      have hq0 : |a.form q| ≤ 0 := by
        simpa [← hu0] using a.abs_eval_le_orderUnitNorm_unit hq
      have hsub : a.form x = a.form p - a.form q := by rw [hEq, map_sub]
      rw [hsub]
      exact le_antisymm ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
    rw [hzero, ← hu0, zero_mul]
  · have hdiv : |a.form x| / a.orderUnitNorm ≤ B.baseNorm x := by
      refine B.le_baseNorm fun p q hp hq hEq => ?_
      rw [div_le_iff₀ huPos]
      have hp_le := a.abs_eval_le_orderUnitNorm_unit hp
      have hq_le := a.abs_eval_le_orderUnitNorm_unit hq
      have hsub : a.form x = a.form p - a.form q := by rw [hEq, map_sub]
      rw [hsub]
      calc
        |a.form p - a.form q| ≤ |a.form p| + |a.form q| := abs_sub _ _
        _ ≤ a.orderUnitNorm * B.unit p + a.orderUnitNorm * B.unit q := add_le_add hp_le hq_le
        _ = (B.unit p + B.unit q) * a.orderUnitNorm := by ring
    exact ((div_le_iff₀ huPos).mp hdiv).trans_eq (mul_comm _ _)

/-- Heisenberg-picture pullback of a dual `OrderUnitElement` along a `PositiveContractiveMap`. -/
def OrderUnitElement.pullback {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveContractiveMap B₁ B₂) (a : OrderUnitElement B₂) : OrderUnitElement B₁ where
  form := a.form.comp Φ.map
  bound := a.bound
  bound_nonneg := a.bound_nonneg
  abs_le_bound := fun {x} hx => by
    change |a.form (Φ.map x)| ≤ a.bound * B₁.unit x
    exact (a.abs_le_bound (Φ.maps_pos hx)).trans
      (mul_le_mul_of_nonneg_left (Φ.unit_le hx) a.bound_nonneg)

/-- **Dual Order-Unit Contraction DPI (`dual_orderUnit_contraction_dpi`):**
Pulling back a dual order-unit functional along any `PositiveContractiveMap` between arbitrary
(possibly infinite-dimensional) `BaseNormSpace`s is non-expansive in `orderUnitNorm`. -/
theorem dual_orderUnit_contraction_dpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveContractiveMap B₁ B₂) (a : OrderUnitElement B₂) :
    (a.pullback Φ).orderUnitNorm ≤ a.orderUnitNorm := by
  refine (a.pullback Φ).orderUnitNorm_le a.orderUnitNorm_nonneg fun {x} hx => ?_
  change |a.form (Φ.map x)| ≤ a.orderUnitNorm * B₁.unit x
  exact (a.abs_eval_le_orderUnitNorm_unit (Φ.maps_pos hx)).trans
    (mul_le_mul_of_nonneg_left (Φ.unit_le hx) a.orderUnitNorm_nonneg)

/-- Dual difference bound under pullback: `|a(Φ x) - a(Φ y)| ≤ 2 * ‖a‖_u * baseDist x y`. -/
theorem abs_pullback_diff_le_baseDist {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveContractiveMap B₁ B₂) (a : OrderUnitElement B₂) (x y : V₁) :
    |a.form (Φ.map x) - a.form (Φ.map y)| ≤ 2 * a.orderUnitNorm * B₁.baseDist x y := by
  have hsub : a.form (Φ.map x) - a.form (Φ.map y) = (a.pullback Φ).form (x - y) := by
    simp [OrderUnitElement.pullback, map_sub]
  rw [hsub]
  have h1 := abs_eval_le_orderUnitNorm_baseNorm (a.pullback Φ) (x - y)
  have h2 := mul_le_mul_of_nonneg_right (dual_orderUnit_contraction_dpi Φ a) (B₁.baseNorm_nonneg (x - y))
  have hbd : B₁.baseNorm (x - y) = 2 * B₁.baseDist x y := by
    unfold BaseNormSpace.baseDist
    ring
  calc
    |(a.pullback Φ).form (x - y)| ≤ (a.pullback Φ).orderUnitNorm * B₁.baseNorm (x - y) := h1
    _ ≤ a.orderUnitNorm * B₁.baseNorm (x - y) := h2
    _ = 2 * a.orderUnitNorm * B₁.baseDist x y := by rw [hbd]; ring

/-! ## Section 2: Concrete Infinite-Dimensional `ℓ¹(ℕ)` Operational Space & Markov DPI -/

/-- Summable real sequence space `ℓ¹(ℕ, ℝ)` via Mathlib's `lp` (all `f : ℕ → ℝ` with
`Summable (fun n => |f n|)`, NOT finite-support-only). -/
abbrev L1Seq : Type := lp (fun _ : ℕ => ℝ) (1 : ℝ≥0∞)

/-- Membership in `L1Seq` is exact summability of `|f n|`. -/
theorem l1Seq_mem_iff_summable_abs (f : ℕ → ℝ) :
    Memℓp f (1 : ℝ≥0∞) ↔ Summable (fun n : ℕ => |f n|) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [Real.norm_eq_abs]

/-- Every element of `L1Seq` has summable absolute values. -/
theorem l1Seq_summable_abs (f : L1Seq) : Summable (fun n : ℕ => |f n|) :=
  (l1Seq_mem_iff_summable_abs (f : ℕ → ℝ)).mp f.2

/-- Every element of `L1Seq` is itself summable. -/
theorem l1Seq_summable (f : L1Seq) : Summable (fun n : ℕ => f n) :=
  Summable.of_norm (by simpa [Real.norm_eq_abs] using l1Seq_summable_abs f)

/-- Positive part `max (f n) 0` belongs to `L1Seq`. -/
noncomputable def l1PosPart (f : L1Seq) : L1Seq :=
  ⟨fun n => max (f n) 0, (l1Seq_mem_iff_summable_abs _).mpr <| by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (l1Seq_summable_abs f)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)⟩

/-- Negative part `max (-f n) 0` belongs to `L1Seq`. -/
noncomputable def l1NegPart (f : L1Seq) : L1Seq :=
  ⟨fun n => max (-f n) 0, (l1Seq_mem_iff_summable_abs _).mpr <| by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (l1Seq_summable_abs f)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)⟩

/-- Summation unit functional `f ↦ ∑' n : ℕ, f n` on `ℓ¹(ℕ)`. -/
noncomputable def l1Unit : L1Seq →ₗ[ℝ] ℝ where
  toFun f := ∑' n : ℕ, f n
  map_add' f g := Summable.tsum_add (l1Seq_summable f) (l1Seq_summable g)
  map_smul' _ _ := tsum_mul_left

theorem l1Unit_apply (f : L1Seq) : l1Unit f = ∑' n : ℕ, f n :=
  rfl

/-- **Infinite-Dimensional Operational Space `l1StateSpace` (`l1BaseNormSpace`):**
`BaseNormSpace L1Seq` over all summable real sequences on `ℕ`, with positive cone
`∀ n, 0 ≤ f n` and summation unit `∑' n, f n`. -/
noncomputable def l1BaseNormSpace : BaseNormSpace L1Seq where
  Pos f := ∀ n : ℕ, 0 ≤ f n
  pos_zero _ := le_rfl
  pos_add hf hg n := add_nonneg (hf n) (hg n)
  pos_smul hc hf n := mul_nonneg hc (hf n)
  generating f := by
    refine ⟨l1PosPart f, l1NegPart f, fun _ => le_max_right _ _, fun _ => le_max_right _ _, ?_⟩
    ext n
    exact real_eq_pos_sub_neg (f n)
  unit := l1Unit
  unit_nonneg hf := tsum_nonneg hf

/-- Alias emphasizing the full `ℓ¹(ℕ)` state space carrier. -/
noncomputable abbrev l1StateSpace : BaseNormSpace L1Seq := l1BaseNormSpace

/-- **Exact `ℓ¹(ℕ)` Base-Norm Characterization (`l1_baseNorm_eq_tsum`):**
On `l1BaseNormSpace`, the intrinsic split base-norm equals `∑' n : ℕ, |f n|`. -/
theorem l1_baseNorm_eq_tsum (f : L1Seq) :
    l1BaseNormSpace.baseNorm f = ∑' n : ℕ, |f n| := by
  apply le_antisymm
  · have hp : l1BaseNormSpace.Pos (l1PosPart f) := fun _ => le_max_right _ _
    have hq : l1BaseNormSpace.Pos (l1NegPart f) := fun _ => le_max_right _ _
    have hEq : f = l1PosPart f - l1NegPart f := by
      ext n
      exact real_eq_pos_sub_neg (f n)
    have hle := l1BaseNormSpace.baseNorm_le_of_split hp hq hEq
    have hsum : l1BaseNormSpace.unit (l1PosPart f) + l1BaseNormSpace.unit (l1NegPart f) =
        ∑' n : ℕ, |f n| := by
      change (∑' n : ℕ, (l1PosPart f) n) + (∑' n : ℕ, (l1NegPart f) n) = ∑' n : ℕ, |f n|
      rw [← Summable.tsum_add (l1Seq_summable (l1PosPart f)) (l1Seq_summable (l1NegPart f))]
      refine tsum_congr fun n => ?_
      exact (abs_eq_pos_add_neg (f n)).symm
    rwa [hsum] at hle
  · refine l1BaseNormSpace.le_baseNorm fun p q hp hq hEq => ?_
    change ∑' n : ℕ, |f n| ≤ (∑' n : ℕ, p n) + (∑' n : ℕ, q n)
    rw [← Summable.tsum_add (l1Seq_summable p) (l1Seq_summable q)]
    refine Summable.tsum_le_tsum (fun n => ?_) (l1Seq_summable_abs f)
      ((l1Seq_summable p).add (l1Seq_summable q))
    have hn : f n = p n - q n := congrArg (fun g : L1Seq => g n) hEq
    rw [hn]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp n), abs_of_nonneg (hq n)])

/-- Exact identification with Mathlib's `lp` norm: `l1BaseNormSpace.baseNorm f = ‖f‖`. -/
theorem l1_baseNorm_eq_lp_norm (f : L1Seq) :
    l1BaseNormSpace.baseNorm f = ‖f‖ := by
  rw [l1_baseNorm_eq_tsum, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

/-- `l1BaseNormSpace` is separated (`baseNorm f = 0 → f = 0`). -/
theorem l1_isSeparated : l1BaseNormSpace.IsSeparated := by
  intro f hf
  rw [l1_baseNorm_eq_lp_norm] at hf
  exact lp.norm_eq_zero_iff.mp hf

/-- Standard unit basis vectors `e_n` in `ℓ¹(ℕ)`. -/
noncomputable def l1BasisVec (n : ℕ) : L1Seq :=
  lp.single (1 : ℝ≥0∞) n (1 : ℝ)

theorem l1BasisVec_apply (n m : ℕ) :
    l1BasisVec n m = if m = n then 1 else 0 := by
  simp [l1BasisVec, lp.single_apply, Pi.single_apply]

/-- The family `(e_n)_{n : ℕ}` in `L1Seq` is `ℝ`-linearly independent. -/
theorem l1BasisVec_linearIndependent : LinearIndependent ℝ l1BasisVec := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have heval := congrArg (fun x : L1Seq => x i) hg
  simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsingle : ∀ j ∈ s, j ≠ i → g j * l1BasisVec j i = 0 := fun j _ hj => by
    rw [l1BasisVec_apply, if_neg (Ne.symm hj), mul_zero]
  rw [Finset.sum_eq_single i hsingle (fun hni => absurd hi hni),
    l1BasisVec_apply, if_pos rfl, mul_one] at heval
  exact heval

/-- **Genuine Infinite Dimensionality (`l1BaseNormSpace_infinite_dim`):**
There is no `N : ℕ` and injective linear map `T : L1Seq →ₗ[ℝ] (Fin N → ℝ)`. -/
theorem l1BaseNormSpace_infinite_dim :
    ¬ ∃ (N : ℕ) (T : L1Seq →ₗ[ℝ] (Fin N → ℝ)), Function.Injective T := by
  rintro ⟨N, T, hInj⟩
  have hSub : LinearIndependent ℝ (fun k : Fin (N + 1) => l1BasisVec k.1) :=
    l1BasisVec_linearIndependent.comp Fin.val Fin.val_injective
  have hImg : LinearIndependent ℝ (fun k : Fin (N + 1) => T (l1BasisVec k.1)) :=
    hSub.map' T (LinearMap.ker_eq_bot.mpr hInj)
  have hCard := hImg.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hCard
  omega

/-- Geometric sequence `n ↦ (1 / 2) ^ (n + 1)` in `L1Seq` (strictly positive at every `n : ℕ`). -/
noncomputable def geometricL1Seq : L1Seq :=
  ⟨fun n => (1 / 2 : ℝ) ^ (n + 1), (l1Seq_mem_iff_summable_abs _).mpr <| by
    have hGeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hMul := hGeom.mul_left (1 / 2 : ℝ)
    refine hMul.congr fun n => ?_
    rw [abs_of_nonneg (pow_nonneg (by norm_num) _), pow_succ']⟩

theorem geometricL1Seq_apply (n : ℕ) :
    geometricL1Seq n = (1 / 2 : ℝ) ^ (n + 1) :=
  rfl

theorem geometricL1Seq_tsum : ∑' n : ℕ, geometricL1Seq n = 1 := by
  have hGeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc
    ∑' n : ℕ, geometricL1Seq n
        = ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := tsum_congr fun n => by
            rw [geometricL1Seq_apply, pow_succ']
    _ = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 1 := by norm_num

/-- **Explicit Non-Finitely-Supported State (`geometricState`):**
Normalized state in `l1BaseNormSpace` with full support on `ℕ` (not finitely supported). -/
noncomputable def geometricState : State l1BaseNormSpace where
  val := geometricL1Seq
  pos n := pow_nonneg (by norm_num) _
  unit_one := geometricL1Seq_tsum

theorem geometricState_infinite_support :
    Set.Infinite { n : ℕ | geometricState.val n ≠ 0 } := by
  have hAll : { n : ℕ | geometricState.val n ≠ 0 } = Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact pow_ne_zero (n + 1) (by norm_num)
  rw [hAll]
  exact Set.infinite_univ

/-- Trace-preserving positive Markov kernel on `ℕ`: nonnegative entries `k m n` with
`Summable (k m)` and `∑' n, k m n = 1` for every `m : ℕ`. -/
structure NatMarkovKernel where
  k : ℕ → ℕ → ℝ
  nonneg : ∀ m n : ℕ, 0 ≤ k m n
  summable_row : ∀ m : ℕ, Summable (fun n : ℕ => k m n)
  tsum_row_one : ∀ m : ℕ, ∑' n : ℕ, k m n = 1

theorem NatMarkovKernel.le_one (K : NatMarkovKernel) (m n : ℕ) : K.k m n ≤ 1 := by
  calc
    K.k m n ≤ ∑' j : ℕ, K.k m j :=
      (K.summable_row m).le_tsum n (fun j _ => K.nonneg m j)
    _ = 1 := K.tsum_row_one m

theorem NatMarkovKernel.prod_abs_summable (K : NatMarkovKernel) (f : L1Seq) :
    Summable (fun p : ℕ × ℕ => |f p.1 * K.k p.1 p.2|) := by
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun m => ?_, ?_⟩
  · have hEq : (fun n : ℕ => |f m * K.k m n|) = fun n => |f m| * K.k m n := by
      ext n
      rw [abs_mul, abs_of_nonneg (K.nonneg m n)]
    rw [hEq]
    exact (K.summable_row m).mul_left |f m|
  · have hEq : (fun m : ℕ => ∑' n : ℕ, |f m * K.k m n|) = fun m => |f m| := by
      ext m
      have h1 : (fun n : ℕ => |f m * K.k m n|) = fun n => |f m| * K.k m n := by
        ext n
        rw [abs_mul, abs_of_nonneg (K.nonneg m n)]
      rw [h1, tsum_mul_left, K.tsum_row_one m, mul_one]
    rw [hEq]
    exact l1Seq_summable_abs f

theorem NatMarkovKernel.prod_summable (K : NatMarkovKernel) (f : L1Seq) :
    Summable (fun p : ℕ × ℕ => f p.1 * K.k p.1 p.2) :=
  Summable.of_norm (by simpa [Real.norm_eq_abs] using K.prod_abs_summable f)

theorem NatMarkovKernel.col_abs_summable (K : NatMarkovKernel) (f : L1Seq) (n : ℕ) :
    Summable (fun m : ℕ => |f m * K.k m n|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) (l1Seq_summable_abs f)
  rw [abs_mul, abs_of_nonneg (K.nonneg m n)]
  exact mul_le_of_le_one_right (abs_nonneg _) (K.le_one m n)

theorem NatMarkovKernel.col_summable (K : NatMarkovKernel) (f : L1Seq) (n : ℕ) :
    Summable (fun m : ℕ => f m * K.k m n) :=
  Summable.of_norm (by simpa [Real.norm_eq_abs] using K.col_abs_summable f n)

theorem NatMarkovKernel.push_memℓp (K : NatMarkovKernel) (f : L1Seq) :
    Memℓp (fun n : ℕ => ∑' m : ℕ, f m * K.k m n) (1 : ℝ≥0∞) := by
  rw [l1Seq_mem_iff_summable_abs]
  have hFinSwap : ∀ u : Finset ℕ,
      Summable (fun m : ℕ => ∑ n ∈ u, |f m * K.k m n|) ∧
        ∑ n ∈ u, ∑' m : ℕ, |f m * K.k m n| = ∑' m : ℕ, ∑ n ∈ u, |f m * K.k m n| := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      have ha : Summable (fun m : ℕ => |f m * K.k m a|) := K.col_abs_summable f a
      have hs : Summable (fun m : ℕ => ∑ n ∈ s, |f m * K.k m n|) := ih.1
      refine ⟨by simpa [Finset.sum_insert has] using ha.add hs, ?_⟩
      simp_rw [Finset.sum_insert has]
      rw [ih.2, ← Summable.tsum_add ha hs]
  refine summable_of_sum_le (fun _ => abs_nonneg _) (c := ∑' m : ℕ, |f m|) fun u => ?_
  have hStep1 : ∑ n ∈ u, |∑' m : ℕ, f m * K.k m n| ≤ ∑ n ∈ u, ∑' m : ℕ, |f m * K.k m n| := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hn : Summable (fun m : ℕ => ‖f m * K.k m n‖) := by
      simp only [Real.norm_eq_abs]
      exact K.col_abs_summable f n
    have hle := norm_tsum_le_tsum_norm hn
    simp only [Real.norm_eq_abs] at hle
    exact hle
  have hStep2 : ∑' m : ℕ, ∑ n ∈ u, |f m * K.k m n| ≤ ∑' m : ℕ, |f m| := by
    refine Summable.tsum_le_tsum (fun m => ?_) (hFinSwap u).1 (l1Seq_summable_abs f)
    have hEq : (fun n : ℕ => |f m * K.k m n|) = fun n => |f m| * K.k m n := by
      ext n; rw [abs_mul, abs_of_nonneg (K.nonneg m n)]
    simp_rw [hEq, ← Finset.mul_sum]
    have hSumLe : ∑ n ∈ u, K.k m n ≤ 1 := by
      calc
        ∑ n ∈ u, K.k m n ≤ ∑' n : ℕ, K.k m n :=
          (K.summable_row m).sum_le_tsum u (fun n _ => K.nonneg m n)
        _ = 1 := K.tsum_row_one m
    exact mul_le_of_le_one_right (abs_nonneg _) hSumLe
  exact hStep1.trans (by rw [(hFinSwap u).2]; exact hStep2)

/-- Pushforward of `f : L1Seq` along a trace-preserving `NatMarkovKernel`. -/
noncomputable def NatMarkovKernel.push (K : NatMarkovKernel) (f : L1Seq) : L1Seq :=
  ⟨fun n => ∑' m : ℕ, f m * K.k m n, K.push_memℓp f⟩

/-- Lift any trace-preserving `NatMarkovKernel` to an `OperationalChannel l1BaseNormSpace l1BaseNormSpace`. -/
noncomputable def NatMarkovKernel.toChannel (K : NatMarkovKernel) :
    OperationalChannel l1BaseNormSpace l1BaseNormSpace where
  map :=
    { toFun := K.push
      map_add' := fun f g => by
        ext n
        rw [lp.coeFn_add, Pi.add_apply]
        change (∑' m : ℕ, (f + g) m * K.k m n) =
          (∑' m : ℕ, f m * K.k m n) + ∑' m : ℕ, g m * K.k m n
        have hEq : (fun m : ℕ => (f + g) m * K.k m n) =
            fun m => f m * K.k m n + g m * K.k m n := by
          ext m; rw [lp.coeFn_add, Pi.add_apply, add_mul]
        rw [hEq]
        exact Summable.tsum_add (K.col_summable f n) (K.col_summable g n)
      map_smul' := fun c f => by
        ext n
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        change (∑' m : ℕ, (c • f) m * K.k m n) = c * ∑' m : ℕ, f m * K.k m n
        have hEq : (fun m : ℕ => (c • f) m * K.k m n) =
            fun m => c * (f m * K.k m n) := by
          ext m; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hEq]
        exact tsum_mul_left }
  maps_pos := fun hf n =>
    tsum_nonneg fun m => mul_nonneg (hf m) (K.nonneg m n)
  preserves_unit := fun f => by
    change (∑' n : ℕ, ∑' m : ℕ, f m * K.k m n) = ∑' m : ℕ, f m
    have hProd := K.prod_summable f
    have hRow : ∀ m : ℕ, Summable (fun n : ℕ => f m * K.k m n) :=
      fun m => (K.summable_row m).mul_left (f m)
    have hCol : ∀ n : ℕ, Summable (fun m : ℕ => f m * K.k m n) :=
      fun n => K.col_summable f n
    rw [Summable.tsum_comm' hProd hRow hCol]
    refine tsum_congr fun m => ?_
    rw [tsum_mul_left, K.tsum_row_one m, mul_one]

/-- **Infinite-Dimensional `ℓ¹(ℕ)` Markov-Kernel DPI (`l1_nat_infinite_dim_operational_dpi`):**
Every trace-preserving positive Markov kernel on `ℕ` contracts `baseDist` on `l1BaseNormSpace`
across all (including full-support) states, via `OperationalChannel.baseDist_dpi`. -/
theorem l1_nat_infinite_dim_operational_dpi (K : NatMarkovKernel)
    (ρ σ : State l1BaseNormSpace) :
    l1BaseNormSpace.baseDist (K.toChannel.applyState ρ).val (K.toChannel.applyState σ).val ≤
      l1BaseNormSpace.baseDist ρ.val σ.val :=
  K.toChannel.baseDist_dpi ρ σ

/-- Explicit `tsum` corollary of `l1_nat_infinite_dim_operational_dpi`. -/
theorem l1_nat_infinite_dim_tsum_dpi (K : NatMarkovKernel)
    (ρ σ : State l1BaseNormSpace) :
    (1 / 2 : ℝ) * ∑' n : ℕ, |(∑' m : ℕ, ρ.val m * K.k m n) - (∑' m : ℕ, σ.val m * K.k m n)| ≤
      (1 / 2 : ℝ) * ∑' m : ℕ, |ρ.val m - σ.val m| := by
  have h := l1_nat_infinite_dim_operational_dpi K ρ σ
  unfold BaseNormSpace.baseDist at h
  rw [l1_baseNorm_eq_tsum, l1_baseNorm_eq_tsum] at h
  have hL : (∑' n : ℕ, |((K.toChannel.applyState ρ).val - (K.toChannel.applyState σ).val) n|) =
      ∑' n : ℕ, |(∑' m : ℕ, ρ.val m * K.k m n) - (∑' m : ℕ, σ.val m * K.k m n)| := by
    refine tsum_congr fun n => ?_
    rw [lp.coeFn_sub, Pi.sub_apply]
    rfl
  have hR : (∑' m : ℕ, |(ρ.val - σ.val) m|) = ∑' m : ℕ, |ρ.val m - σ.val m| := by
    refine tsum_congr fun m => ?_
    rw [lp.coeFn_sub, Pi.sub_apply]
  rw [hL, hR] at h
  exact h

/-! ## Section 3: Classical Bayesian Transpose / Petz Recovery & `ε`-Pass-Through Stability -/

/-- Classical Bayesian transpose (Petz) retrodiction kernel `R_{π, T}(y, x) := π(x) T(x, y) / (T π)(y)`.
When `(T π)(y) = 0`, falls back to the prior `π(x)` so every row remains a normalized distribution. -/
noncomputable def petzBayesKernel {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y) :
    ObservationalFidelity.FinKernel Y X :=
  fun y =>
    { w x := if (ObservationalFidelity.pushKernel T π).w y = 0 then π.w x
        else π.w x * (T x).w y / (ObservationalFidelity.pushKernel T π).w y
      nonneg x := by
        split_ifs
        · exact π.nonneg x
        · exact div_nonneg (mul_nonneg (π.nonneg x) ((T x).nonneg y))
            ((ObservationalFidelity.pushKernel T π).nonneg y)
      sum_eq_one := by
        by_cases hy : (ObservationalFidelity.pushKernel T π).w y = 0
        · simp [hy, π.sum_eq_one]
        · simp only [if_neg hy, ← Finset.sum_div]
          exact div_self hy }

theorem petzBayesKernel_apply_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y)
    {y : Y} (hy : 0 < (ObservationalFidelity.pushKernel T π).w y) (x : X) :
    (petzBayesKernel π T y).w x =
      π.w x * (T x).w y / (ObservationalFidelity.pushKernel T π).w y := by
  simp [petzBayesKernel, ne_of_gt hy]

/-- Operational channel induced by `petzBayesKernel π T`. -/
noncomputable def petzBayesChannel {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y) :
    OperationalChannel (classicalBaseNormSpace Y) (classicalBaseNormSpace X) :=
  finKernelChannel (petzBayesKernel π T)

/-- Classical Bayesian Petz recovery pushforward `R_{π, T}(r) := pushKernel (petzBayesKernel π T) r`. -/
noncomputable def petzBayesRecovery {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y)
    (r : ObservationalFidelity.FinDist Y) : ObservationalFidelity.FinDist X :=
  ObservationalFidelity.pushKernel (petzBayesKernel π T) r

/-- `petzBayesRecovery π T` fixes the reference state `T π ↦ π` for every full-support prior `π`. -/
theorem finDist_eq_of_w {X : Type*} [Fintype X] {p q : ObservationalFidelity.FinDist X}
    (h : ∀ x : X, p.w x = q.w x) : p = q := by
  have hw : p.w = q.w := funext h
  rcases p with ⟨pw, _, _⟩
  rcases q with ⟨qw, _, _⟩
  subst hw
  rfl

theorem petzBayesRecovery_fixes_prior {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y)
    (_hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w) :
    petzBayesRecovery π T (ObservationalFidelity.pushKernel T π) = π := by
  refine finDist_eq_of_w fun x => ?_
  let Tπ := ObservationalFidelity.pushKernel T π
  change ∑ y : Y, Tπ.w y * (petzBayesKernel π T y).w x = π.w x
  have hTerm : ∀ y : Y, Tπ.w y * (petzBayesKernel π T y).w x = π.w x * (T x).w y := by
    intro y
    by_cases hy : Tπ.w y = 0
    · have hle : π.w x * (T x).w y ≤ Tπ.w y :=
        Finset.single_le_sum (fun x' _ => mul_nonneg (π.nonneg x') ((T x').nonneg y)) (Finset.mem_univ x)
      have h0 : π.w x * (T x).w y = 0 :=
        le_antisymm (hy ▸ hle) (mul_nonneg (π.nonneg x) ((T x).nonneg y))
      rw [hy, zero_mul, h0]
    · have hyPos : 0 < Tπ.w y := lt_of_le_of_ne (Tπ.nonneg y) (Ne.symm hy)
      rw [petzBayesKernel_apply_pos π T hyPos x]
      have hy' : (ObservationalFidelity.pushKernel T π).w y ≠ 0 := hy
      change (ObservationalFidelity.pushKernel T π).w y *
        (π.w x * (T x).w y / (ObservationalFidelity.pushKernel T π).w y) = π.w x * (T x).w y
      rw [mul_div_cancel₀ _ hy']
  rw [Finset.sum_congr rfl (fun y _ => hTerm y), ← Finset.mul_sum, (T x).sum_eq_one, mul_one]

/-- Fiberwise sufficiency predicate: the forward Markov kernel `T` preserves likelihood ratios
`p(x) / π(x) = (T p)(y) / (T π)(y)` across every active fiber `T(x, y) > 0`. -/
def IsSufficientFor {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y)
    (p : ObservationalFidelity.FinDist X) : Prop :=
  ∀ x : X, ∀ y : Y, 0 < (T x).w y →
    p.w x * (ObservationalFidelity.pushKernel T π).w y =
      π.w x * (ObservationalFidelity.pushKernel T p).w y

/-- **Exact Classical Petz Recovery on Sufficient Kernels (`petzBayesRecovery_exact_on_sufficient`):**
Whenever `π` has full support and `T` is sufficient for `(p, π)`, Bayesian transpose recovery is
exact: `R_{π, T}(T p) = p`. -/
theorem petzBayesRecovery_exact_on_sufficient {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y)
    (p : ObservationalFidelity.FinDist X)
    (hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hSuff : IsSufficientFor π T p) :
    petzBayesRecovery π T (ObservationalFidelity.pushKernel T p) = p := by
  refine finDist_eq_of_w fun x => ?_
  let Tp := ObservationalFidelity.pushKernel T p
  let Tπ := ObservationalFidelity.pushKernel T π
  change ∑ y : Y, Tp.w y * (petzBayesKernel π T y).w x = p.w x
  have hTerm : ∀ y : Y, Tp.w y * (petzBayesKernel π T y).w x = p.w x * (T x).w y := by
    intro y
    by_cases hT : (T x).w y = 0
    · by_cases hy : Tπ.w y = 0
      · have hle : π.w x * (T x).w y ≤ Tπ.w y :=
          Finset.single_le_sum (fun x' _ => mul_nonneg (π.nonneg x') ((T x').nonneg y)) (Finset.mem_univ x)
        have hTp0 : Tp.w y = 0 := by
          by_contra hTpne
          have hpx0 : ∀ x' : X, 0 < (T x').w y → False := fun x' hx' => by
            have h1 := mul_pos (hπ.1 x' (Finset.mem_univ x')) hx'
            have hle' : π.w x' * (T x').w y ≤ Tπ.w y :=
              Finset.single_le_sum (fun z _ => mul_nonneg (π.nonneg z) ((T z).nonneg y)) (Finset.mem_univ x')
            linarith
          have hAll0 : ∀ x' : X, (T x').w y = 0 := fun x' =>
            le_antisymm (not_lt.mp fun hlt => hpx0 x' hlt) ((T x').nonneg y)
          have hsum0 : Tp.w y = 0 := Finset.sum_eq_zero fun x' _ => by rw [hAll0 x', mul_zero]
          exact hTpne hsum0
        rw [hTp0, zero_mul, hT, mul_zero]
      · have hyPos : 0 < Tπ.w y := lt_of_le_of_ne (Tπ.nonneg y) (Ne.symm hy)
        rw [petzBayesKernel_apply_pos π T hyPos x, hT, mul_zero, zero_div, mul_zero, mul_zero]
    · have hTpos : 0 < (T x).w y := lt_of_le_of_ne ((T x).nonneg y) (Ne.symm hT)
      have hπx : 0 < π.w x := hπ.1 x (Finset.mem_univ x)
      have hyPos : 0 < Tπ.w y := lt_of_lt_of_le (mul_pos hπx hTpos)
        (Finset.single_le_sum (fun x' _ => mul_nonneg (π.nonneg x') ((T x').nonneg y)) (Finset.mem_univ x))
      rw [petzBayesKernel_apply_pos π T hyPos x]
      have hS := hSuff x y hTpos
      calc
        Tp.w y * (π.w x * (T x).w y / Tπ.w y)
            = (π.w x * Tp.w y) * (T x).w y / Tπ.w y := by ring
        _ = (p.w x * Tπ.w y) * (T x).w y / Tπ.w y := by rw [hS]
        _ = p.w x * (T x).w y := by field_simp [hyPos.ne']
  rw [Finset.sum_congr rfl (fun y _ => hTerm y), ← Finset.mul_sum, (T x).sum_eq_one, mul_one]

/-- Log-sum inequality on a finite set `s`: `(∑ a) * log ((∑ a)/(∑ b)) ≤ ∑ a_i * (log a_i - log b_i)`. -/
theorem log_sum_ineq_finset {U : Type*} (s : Finset U) (a b : U → ℝ)
    (ha : ∀ u ∈ s, 0 ≤ a u) (hb : ∀ u ∈ s, 0 ≤ b u)
    (hac : ∀ u ∈ s, 0 < a u → 0 < b u)
    (hB : 0 < ∑ u ∈ s, b u) :
    (∑ u ∈ s, a u) * (Real.log (∑ u ∈ s, a u) - Real.log (∑ u ∈ s, b u)) ≤
      ∑ u ∈ s, a u * (Real.log (a u) - Real.log (b u)) := by
  let A := ∑ u ∈ s, a u
  let B := ∑ u ∈ s, b u
  rcases eq_or_lt_of_le (Finset.sum_nonneg ha) with hA0 | hApos
  · have ha_zero : ∀ u ∈ s, a u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    have hRHS : ∑ u ∈ s, a u * (Real.log (a u) - Real.log (b u)) = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [ha_zero u hu, zero_mul]
    rw [← hA0, zero_mul, hRHS]
  · have hTerm : ∀ u ∈ s,
        a u * (Real.log (A / B) - (Real.log (a u) - Real.log (b u))) ≤
          (A / B) * b u - a u := fun u hu => by
      rcases eq_or_lt_of_le (ha u hu) with hau0 | hauPos
      · rw [← hau0, zero_mul, sub_zero]
        exact mul_nonneg (div_nonneg hApos.le hB.le) (hb u hu)
      · have hbuPos : 0 < b u := hac u hu hauPos
        have hrPos : 0 < ((A / B) * b u) / a u :=
          div_pos (mul_pos (div_pos hApos hB) hbuPos) hauPos
        have hlog := Real.log_le_sub_one_of_pos hrPos
        have hEqLog : Real.log (((A / B) * b u) / a u) =
            Real.log (A / B) - (Real.log (a u) - Real.log (b u)) := by
          rw [Real.log_div (mul_pos (div_pos hApos hB) hbuPos).ne' hauPos.ne',
            Real.log_mul (div_pos hApos hB).ne' hbuPos.ne']
          ring
        rw [hEqLog] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hauPos.le
        have hRHS : a u * (((A / B) * b u) / a u - 1) = (A / B) * b u - a u := by
          field_simp [hauPos.ne']
        exact hmul.trans_eq hRHS
    have hsum := Finset.sum_le_sum hTerm
    have hL : ∑ u ∈ s, a u * (Real.log (A / B) - (Real.log (a u) - Real.log (b u))) =
        A * (Real.log A - Real.log B) - ∑ u ∈ s, a u * (Real.log (a u) - Real.log (b u)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      dsimp only [A, B]
      rw [Real.log_div hApos.ne' hB.ne']
      ring
    have hR : ∑ u ∈ s, ((A / B) * b u - a u) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (A / B) * B - A = 0
      rw [div_mul_cancel₀ A hB.ne', sub_self]
    linarith

/-- Binary Pinsker inequality: `2 * (a - b)^2 ≤ a * (log a - log b) + (1 - a) * (log (1 - a) - log (1 - b))`. -/
theorem binary_pinsker_ineq (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hac0 : 0 < a → 0 < b) (hac1 : 0 < 1 - a → 0 < 1 - b) :
    2 * (a - b) ^ 2 ≤
      a * (Real.log a - Real.log b) + (1 - a) * (Real.log (1 - a) - Real.log (1 - b)) := by
  by_cases hb0' : b = 0
  · subst hb0'
    have ha0' : a = 0 := by
      by_contra hne
      linarith [hac0 (lt_of_le_of_ne ha0 (Ne.symm hne))]
    subst ha0'
    simp
  · by_cases hb1' : b = 1
    · subst hb1'
      have ha1' : a = 1 := by
        by_contra hne
        linarith [hac1 (sub_pos.mpr (lt_of_le_of_ne ha1 hne))]
      subst ha1'
      simp
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb0')
      have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 hb1'
      have h1b_pos : 0 < 1 - b := sub_pos.mpr hb_lt1
      let φ : ℝ → ℝ := fun x =>
        (x * Real.log x - x * Real.log b) +
          ((1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - b)) - 2 * (x - b) ^ 2
      let φ' : ℝ → ℝ := fun x =>
        (Real.log x - Real.log b) - (Real.log (1 - x) - Real.log (1 - b)) - 4 * (x - b)
      have hCont : Continuous φ := by
        have hc1 : Continuous (fun x : ℝ => x * Real.log x - x * Real.log b) :=
          Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
        have hc2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - b)) :=
          (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
            ((continuous_const.sub continuous_id).mul continuous_const)
        exact (hc1.add hc2).sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
      have hDeriv1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x := fun x ⟨hx0, hx1⟩ => by
        have hx_ne : x ≠ 0 := hx0.ne'
        have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
        have h1x_ne : 1 - x ≠ 0 := h1x_pos.ne'
        have d1 : HasDerivAt (fun t : ℝ => t * Real.log t - t * Real.log b)
            (1 * Real.log x + x * x⁻¹ - 1 * Real.log b) x :=
          ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx_ne)).sub
            ((hasDerivAt_id x).mul_const (Real.log b))
        have d1t : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have d2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - b))
            ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)) - (-1) * Real.log (1 - b)) x :=
          (d1t.mul ((Real.hasDerivAt_log h1x_ne).comp x d1t)).sub (d1t.mul_const (Real.log (1 - b)))
        have d3 : HasDerivAt (fun t : ℝ => 2 * (t - b) ^ 2) (2 * (2 * (x - b) ^ 1 * 1)) x :=
          ((hasDerivAt_id x).sub_const b |>.pow 2).const_mul 2
        convert (d1.add d2).sub d3 using 1
        dsimp [φ']
        field_simp [hx_ne, h1x_ne]
        ring
      have hDeriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ' (x⁻¹ + (1 - x)⁻¹ - 4) x := fun x ⟨hx0, hx1⟩ => by
        have hx_ne : x ≠ 0 := hx0.ne'
        have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
        have d1 : HasDerivAt (fun t : ℝ => Real.log t - Real.log b) x⁻¹ x := by
          simpa using (Real.hasDerivAt_log hx_ne).sub_const (Real.log b)
        have d1t : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have d2 : HasDerivAt (fun t : ℝ => Real.log (1 - t) - Real.log (1 - b))
            ((1 - x)⁻¹ * (-1)) x := by
          simpa using ((Real.hasDerivAt_log h1x_ne).comp x d1t).sub_const (Real.log (1 - b))
        have d3 : HasDerivAt (fun t : ℝ => 4 * (t - b)) 4 x := by
          simpa using ((hasDerivAt_id x).sub_const b).const_mul 4
        convert (d1.sub d2).sub d3 using 1
        ring
      have hMono_φ' : MonotoneOn φ' (Set.Ioo 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
        · exact fun x hx => (hDeriv2 x hx).continuousAt.continuousWithinAt
        · exact fun x hx => (hDeriv2 x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hDeriv2 x hx').deriv]
          have hx0 : 0 < x := hx'.1
          have h1x : 0 < 1 - x := sub_pos.mpr hx'.2
          have hcalc : x⁻¹ + (1 - x)⁻¹ - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
            field_simp [hx0.ne', h1x.ne']
            ring
          rw [hcalc]
          exact div_nonneg (sq_nonneg _) (mul_nonneg hx0.le h1x.le)
      have hφb : φ b = 0 := by simp [φ]
      have hφ'b : φ' b = 0 := by simp [φ']
      have hAntitone : AntitoneOn φ (Set.Icc 0 b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hCont.continuousOn
        · intro x hx
          rw [interior_Icc] at hx
          exact (hDeriv1 x ⟨hx.1, hx.2.trans hb_lt1⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_in : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hb_lt1⟩
          rw [(hDeriv1 x hx_in).deriv, ← hφ'b]
          exact hMono_φ' hx_in ⟨hb_pos, hb_lt1⟩ hx.2.le
      have hMonotone : MonotoneOn φ (Set.Icc b 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc b 1) hCont.continuousOn
        · intro x hx
          rw [interior_Icc] at hx
          exact (hDeriv1 x ⟨hb_pos.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_in : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb_pos.trans hx.1, hx.2⟩
          rw [(hDeriv1 x hx_in).deriv, ← hφ'b]
          exact hMono_φ' ⟨hb_pos, hb_lt1⟩ hx_in hx.1.le
      have hφa : 0 ≤ φ a := by
        rw [← hφb]
        rcases le_total a b with hab | hba
        · exact hAntitone ⟨ha0, hab⟩ ⟨hb_pos.le, le_rfl⟩ hab
        · exact hMonotone ⟨le_rfl, hb_lt1.le⟩ ⟨hba, ha1⟩ hba
      dsimp [φ] at hφa
      linarith

/-- **Classical Pinsker Inequality (`classical_pinsker_divergence`):**
Joined directly with `OperationalSpace.DonskerVaradhan` (`IsSimplexDist`) and `Becoming.FreeEnergy.divergence`:
`2 * tvDist(p, q)² ≤ divergence Finset.univ p.w q.w`. -/
theorem classical_pinsker_divergence {X : Type*} [Fintype X]
    (p q : ObservationalFidelity.FinDist X)
    (hac : ∀ x : X, 0 < p.w x → 0 < q.w x) :
    2 * (ObservationalFidelity.tvDist p q) ^ 2 ≤
      Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w q.w := by
  classical
  let sPos : Finset X := Finset.univ.filter (fun x => q.w x ≤ p.w x)
  let sNeg : Finset X := Finset.univ.filter (fun x => p.w x < q.w x)
  let a : ℝ := ∑ x ∈ sPos, p.w x
  let b : ℝ := ∑ x ∈ sPos, q.w x
  have hDisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    linarith
  have hUnion : sPos ∪ sNeg = Finset.univ := by
    ext x
    simp only [Finset.mem_union, sPos, sNeg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (le_or_gt (q.w x) (p.w x)) trivial
  have hNegP : ∑ x ∈ sNeg, p.w x = 1 - a := by
    have hs := Finset.sum_union hDisj (f := p.w)
    rw [hUnion, p.sum_eq_one] at hs
    linarith
  have hNegQ : ∑ x ∈ sNeg, q.w x = 1 - b := by
    have hs := Finset.sum_union hDisj (f := q.w)
    rw [hUnion, q.sum_eq_one] at hs
    linarith
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => p.nonneg x
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => q.nonneg x
  have ha1 : a ≤ 1 := by
    rw [← p.sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => p.nonneg x
  have hb1 : b ≤ 1 := by
    rw [← q.sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => q.nonneg x
  have hTV : ObservationalFidelity.tvDist p q = a - b := by
    unfold ObservationalFidelity.tvDist FiniteProb.tvDist
    rw [← hUnion, Finset.sum_union hDisj]
    have hPos_abs : ∑ x ∈ sPos, |p.w x - q.w x| = a - b := by
      calc
        ∑ x ∈ sPos, |p.w x - q.w x| = ∑ x ∈ sPos, (p.w x - q.w x) :=
          Finset.sum_congr rfl fun x hx => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
        _ = a - b := by rw [Finset.sum_sub_distrib]
    have hNeg_abs : ∑ x ∈ sNeg, |p.w x - q.w x| = (1 - b) - (1 - a) := by
      calc
        ∑ x ∈ sNeg, |p.w x - q.w x| = ∑ x ∈ sNeg, (q.w x - p.w x) :=
          Finset.sum_congr rfl fun x hx => by
            rw [abs_of_neg (sub_neg.mpr (Finset.mem_filter.mp hx).2), neg_sub]
        _ = (1 - b) - (1 - a) := by rw [Finset.sum_sub_distrib, hNegQ, hNegP]
    rw [hPos_abs, hNeg_abs]
    ring
  have hac0 : 0 < a → 0 < b := fun ha => by
    by_contra hb_le
    have hb_eq : b = 0 := le_antisymm (not_lt.mp hb_le) hb0
    have hq_zero : ∀ x ∈ sPos, q.w x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => q.nonneg x).mp hb_eq
    have hp_zero : ∀ x ∈ sPos, p.w x = 0 := fun x hx => by
      by_contra hpne
      linarith [hac x (lt_of_le_of_ne (p.nonneg x) (Ne.symm hpne)), hq_zero x hx]
    have ha_eq : a = 0 := Finset.sum_eq_zero hp_zero
    linarith
  have hac1 : 0 < 1 - a → 0 < 1 - b := fun h1a => by
    by_contra h1b_le
    have h1b_eq : 1 - b = 0 := le_antisymm (not_lt.mp h1b_le) (sub_nonneg.mpr hb1)
    rw [← hNegQ] at h1b_eq
    have hq_zero : ∀ x ∈ sNeg, q.w x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => q.nonneg x).mp h1b_eq
    have hp_zero : ∀ x ∈ sNeg, p.w x = 0 := fun x hx => by
      by_contra hpne
      linarith [hac x (lt_of_le_of_ne (p.nonneg x) (Ne.symm hpne)), hq_zero x hx]
    have h1a_eq : 1 - a = 0 := by rw [← hNegP]; exact Finset.sum_eq_zero hp_zero
    linarith
  have hBin := binary_pinsker_ineq a b ha0 ha1 hb0 hb1 hac0 hac1
  have hKL_split : Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w q.w =
      (∑ x ∈ sPos, p.w x * (Real.log (p.w x) - Real.log (q.w x))) +
      (∑ x ∈ sNeg, p.w x * (Real.log (p.w x) - Real.log (q.w x))) := by
    unfold Becoming.FreeEnergy.divergence
    rw [← hUnion, Finset.sum_union hDisj]
  have hPos_ineq : a * (Real.log a - Real.log b) ≤
      ∑ x ∈ sPos, p.w x * (Real.log (p.w x) - Real.log (q.w x)) := by
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
    · have hp_zero : ∀ x ∈ sPos, p.w x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => p.nonneg x).mp ha_eq.symm
      rw [← ha_eq, zero_mul, Finset.sum_eq_zero fun x hx => by rw [hp_zero x hx, zero_mul]]
    · exact log_sum_ineq_finset sPos p.w q.w (fun x _ => p.nonneg x) (fun x _ => q.nonneg x)
        (fun x _ => hac x) (hac0 ha_pos)
  have hNeg_ineq : (1 - a) * (Real.log (1 - a) - Real.log (1 - b)) ≤
      ∑ x ∈ sNeg, p.w x * (Real.log (p.w x) - Real.log (q.w x)) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr ha1) with h1a_eq | h1a_pos
    · have h1a_eq' : ∑ x ∈ sNeg, p.w x = 0 := by rw [hNegP, ← h1a_eq]
      have hp_zero : ∀ x ∈ sNeg, p.w x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => p.nonneg x).mp h1a_eq'
      rw [← h1a_eq, zero_mul, Finset.sum_eq_zero fun x hx => by rw [hp_zero x hx, zero_mul]]
    · have h1b_pos : 0 < 1 - b := hac1 h1a_pos
      simpa [hNegP, hNegQ] using log_sum_ineq_finset sNeg p.w q.w (fun x _ => p.nonneg x)
        (fun x _ => q.nonneg x) (fun x _ => hac x) (by rw [hNegQ]; exact h1b_pos)
  rw [hTV, hKL_split]
  linarith

/-- **Classical Petz KL Chain Inequality (`petz_kl_chain_ineq`):**
The KL reconstruction error `D_KL(p ‖ R_{π,T}(T p))` is bounded by the relative-entropy drop
`D_KL(p ‖ π) - D_KL(T p ‖ T π)`. -/
theorem petz_kl_chain_ineq {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y)
    (p : ObservationalFidelity.FinDist X)
    (hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hTπ : ∀ y : Y, 0 < (ObservationalFidelity.pushKernel T π).w y) :
    Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w
        (petzBayesRecovery π T (ObservationalFidelity.pushKernel T p)).w ≤
      Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w π.w -
        Becoming.FreeEnergy.divergence (Finset.univ : Finset Y)
          (ObservationalFidelity.pushKernel T p).w
          (ObservationalFidelity.pushKernel T π).w := by
  let Tp := ObservationalFidelity.pushKernel T p
  let Tπ := ObservationalFidelity.pushKernel T π
  let pRec := petzBayesRecovery π T Tp
  have hpRec_eq : ∀ x : X, pRec.w x = π.w x * ∑ y : Y, (T x).w y * (Tp.w y / Tπ.w y) := fun x => by
    simp only [pRec, petzBayesRecovery, ObservationalFidelity.pushKernel]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [petzBayesKernel_apply_pos π T (hTπ y) x]
    ring
  have hpRec_pos : ∀ x : X, 0 < p.w x → 0 < pRec.w x := fun x hp => by
    have hex : ∃ y₀ : Y, 0 < (T x).w y₀ := by
      by_contra hno
      push Not at hno
      have h0 : ∀ y : Y, (T x).w y = 0 := fun y => le_antisymm (hno y) ((T x).nonneg y)
      have hs : ∑ y : Y, (T x).w y = 0 := Finset.sum_eq_zero fun y _ => h0 y
      linarith [(T x).sum_eq_one]
    obtain ⟨y₀, hy₀⟩ := hex
    have hTp_pos : 0 < Tp.w y₀ := lt_of_lt_of_le (mul_pos hp hy₀)
      (Finset.single_le_sum (fun x' _ => mul_nonneg (p.nonneg x') ((T x').nonneg y₀)) (Finset.mem_univ x))
    have hterm_pos : 0 < Tp.w y₀ * (petzBayesKernel π T y₀).w x := by
      rw [petzBayesKernel_apply_pos π T (hTπ y₀) x]
      exact mul_pos hTp_pos (div_pos (mul_pos (hπ.1 x (Finset.mem_univ x)) hy₀) (hTπ y₀))
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (fun y _ => mul_nonneg (Tp.nonneg y) ((petzBayesKernel π T y).nonneg x)) (Finset.mem_univ y₀))
  have hTp_expand : Becoming.FreeEnergy.divergence (Finset.univ : Finset Y) Tp.w Tπ.w =
      ∑ x : X, p.w x * ∑ y : Y, (T x).w y * (Real.log (Tp.w y) - Real.log (Tπ.w y)) := by
    unfold Becoming.FreeEnergy.divergence
    have hterm : ∀ y : Y, Tp.w y * (Real.log (Tp.w y) - Real.log (Tπ.w y)) =
        (∑ x : X, p.w x * (T x).w y) * (Real.log (Tp.w y) - Real.log (Tπ.w y)) := fun _ => rfl
    simp_rw [hterm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hDiff_eq : Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w π.w -
        Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w pRec.w =
      ∑ x : X, p.w x * (Real.log (pRec.w x) - Real.log (π.w x)) := by
    unfold Becoming.FreeEnergy.divergence
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hx_le : ∀ x : X,
      p.w x * ∑ y : Y, (T x).w y * (Real.log (Tp.w y) - Real.log (Tπ.w y)) ≤
        p.w x * (Real.log (pRec.w x) - Real.log (π.w x)) := fun x => by
    rcases eq_or_lt_of_le (p.nonneg x) with hp0 | hpPos
    · rw [← hp0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hpPos.le
      let R : ℝ := pRec.w x / π.w x
      have hπx : 0 < π.w x := hπ.1 x (Finset.mem_univ x)
      have hR_pos : 0 < R := div_pos (hpRec_pos x hpPos) hπx
      have hR_eq : ∑ y : Y, (T x).w y * (Tp.w y / Tπ.w y) = R := by
        dsimp [R]
        rw [hpRec_eq x, mul_div_cancel_left₀ _ hπx.ne']
      have hy_le : ∀ y : Y,
          (T x).w y * (Real.log (Tp.w y) - Real.log (Tπ.w y)) - (T x).w y * Real.log R ≤
            (T x).w y * ((Tp.w y / Tπ.w y) / R - 1) := fun y => by
        rcases eq_or_lt_of_le ((T x).nonneg y) with hk0 | hkPos
        · rw [← hk0]
          simp
        · have hTp_y : 0 < Tp.w y := lt_of_lt_of_le (mul_pos hpPos hkPos)
            (Finset.single_le_sum (fun x' _ => mul_nonneg (p.nonneg x') ((T x').nonneg y)) (Finset.mem_univ x))
          have hr_pos : 0 < Tp.w y / Tπ.w y := div_pos hTp_y (hTπ y)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hr_pos hR_pos)
          rw [Real.log_div hr_pos.ne' hR_pos.ne', Real.log_div hTp_y.ne' (hTπ y).ne'] at hlog
          calc
            (T x).w y * (Real.log (Tp.w y) - Real.log (Tπ.w y)) - (T x).w y * Real.log R
                = (T x).w y * (Real.log (Tp.w y) - Real.log (Tπ.w y) - Real.log R) := by ring
            _ ≤ (T x).w y * ((Tp.w y / Tπ.w y) / R - 1) :=
                mul_le_mul_of_nonneg_left hlog hkPos.le
      have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hy_le y
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (T x).sum_eq_one, one_mul] at hsum
      have hRHS0 : ∑ y : Y, (T x).w y * ((Tp.w y / Tπ.w y) / R - 1) = 0 := by
        calc
          ∑ y : Y, (T x).w y * ((Tp.w y / Tπ.w y) / R - 1)
              = (∑ y : Y, (T x).w y * (Tp.w y / Tπ.w y)) / R - ∑ y : Y, (T x).w y := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div]
          _ = R / R - 1 := by rw [hR_eq, (T x).sum_eq_one]
          _ = 0 := by rw [div_self hR_pos.ne', sub_self]
      rw [hRHS0] at hsum
      have hLogR : Real.log R = Real.log (pRec.w x) - Real.log (π.w x) :=
        Real.log_div (hpRec_pos x hpPos).ne' hπx.ne'
      linarith
  have hKL_ineq : Becoming.FreeEnergy.divergence (Finset.univ : Finset Y) Tp.w Tπ.w ≤
      Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w π.w -
        Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w pRec.w := by
    rw [hTp_expand, hDiff_eq]
    exact Finset.sum_le_sum fun x _ => hx_le x
  linarith

/-- **Quantitative Approximate Petz Recovery Bound (`petz_approximate_recovery_bound`):**
If the relative-entropy pass-through loss `D_KL(p ‖ π) - D_KL(T p ‖ T π)` is at most `ε ≥ 0`,
then the Bayesian transpose recovery satisfies both:
1. `‖p - R_{π, T}(T p)‖₁ ≤ Real.sqrt (2 * ε)` (in `classicalBaseNormSpace.baseNorm`), and
2. `tvDist p (R_{π, T}(T p)) ≤ Real.sqrt (ε / 2)` (in `tvDist` / `baseDist`). -/
theorem petz_approximate_recovery_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y)
    (p : ObservationalFidelity.FinDist X) {ε : ℝ} (_hε : 0 ≤ ε)
    (hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hTπ : ∀ y : Y, 0 < (ObservationalFidelity.pushKernel T π).w y)
    (hLoss : Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w π.w -
        Becoming.FreeEnergy.divergence (Finset.univ : Finset Y)
          (ObservationalFidelity.pushKernel T p).w
          (ObservationalFidelity.pushKernel T π).w ≤ ε) :
    (classicalBaseNormSpace X).baseNorm
        ((finDistToState p).val -
          (finDistToState (petzBayesRecovery π T (ObservationalFidelity.pushKernel T p))).val) ≤
        Real.sqrt (2 * ε) ∧
      ObservationalFidelity.tvDist p
        (petzBayesRecovery π T (ObservationalFidelity.pushKernel T p)) ≤ Real.sqrt (ε / 2) := by
  let Tp := ObservationalFidelity.pushKernel T p
  let pRec := petzBayesRecovery π T Tp
  have hpRec_pos : ∀ x : X, 0 < p.w x → 0 < pRec.w x := fun x hp => by
    have hex : ∃ y₀ : Y, 0 < (T x).w y₀ := by
      by_contra hno
      push Not at hno
      have h0 : ∀ y : Y, (T x).w y = 0 := fun y => le_antisymm (hno y) ((T x).nonneg y)
      have hs : ∑ y : Y, (T x).w y = 0 := Finset.sum_eq_zero fun y _ => h0 y
      linarith [(T x).sum_eq_one]
    obtain ⟨y₀, hy₀⟩ := hex
    have hTp_pos : 0 < Tp.w y₀ := lt_of_lt_of_le (mul_pos hp hy₀)
      (Finset.single_le_sum (fun x' _ => mul_nonneg (p.nonneg x') ((T x').nonneg y₀)) (Finset.mem_univ x))
    have hterm_pos : 0 < Tp.w y₀ * (petzBayesKernel π T y₀).w x := by
      rw [petzBayesKernel_apply_pos π T (hTπ y₀) x]
      exact mul_pos hTp_pos (div_pos (mul_pos (hπ.1 x (Finset.mem_univ x)) hy₀) (hTπ y₀))
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (fun y _ => mul_nonneg (Tp.nonneg y) ((petzBayesKernel π T y).nonneg x)) (Finset.mem_univ y₀))
  have hPinsker := classical_pinsker_divergence p pRec hpRec_pos
  have hChain := petz_kl_chain_ineq π T p hπ hTπ
  have hTV_sq : (ObservationalFidelity.tvDist p pRec) ^ 2 ≤ ε / 2 := by linarith
  have hTV_le : ObservationalFidelity.tvDist p pRec ≤ Real.sqrt (ε / 2) :=
    (Real.le_sqrt_of_sq_le hTV_sq)
  have hNorm_eq : (classicalBaseNormSpace X).baseNorm
      ((finDistToState p).val - (finDistToState pRec).val) =
      2 * ObservationalFidelity.tvDist p pRec := by
    rw [← classical_baseDist_eq_tvDist p pRec]
    unfold BaseNormSpace.baseDist
    ring
  have hNorm_le : (classicalBaseNormSpace X).baseNorm
      ((finDistToState p).val - (finDistToState pRec).val) ≤ Real.sqrt (2 * ε) := by
    rw [hNorm_eq]
    have hSqrtEq : 2 * Real.sqrt (ε / 2) = Real.sqrt (2 * ε) := by
      calc
        2 * Real.sqrt (ε / 2) = Real.sqrt (2 ^ 2) * Real.sqrt (ε / 2) := by
          rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (2 ^ 2 * (ε / 2)) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt (2 * ε) := by ring_nf
    linarith [hTV_le, hSqrtEq]
  exact ⟨hNorm_le, hTV_le⟩

/-- Zero relative-entropy drop forces exact classical Petz recovery `R_{π,T}(T p) = p`. -/
theorem petz_zero_kl_loss_exact {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y)
    (p : ObservationalFidelity.FinDist X)
    (hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hTπ : ∀ y : Y, 0 < (ObservationalFidelity.pushKernel T π).w y)
    (hZero : Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w π.w -
        Becoming.FreeEnergy.divergence (Finset.univ : Finset Y)
          (ObservationalFidelity.pushKernel T p).w
          (ObservationalFidelity.pushKernel T π).w = 0) :
    petzBayesRecovery π T (ObservationalFidelity.pushKernel T p) = p := by
  have hBound := (petz_approximate_recovery_bound π T p le_rfl hπ hTπ (le_of_eq hZero)).2
  simp only [zero_div, Real.sqrt_zero] at hBound
  have htv0 : ObservationalFidelity.tvDist p
      (petzBayesRecovery π T (ObservationalFidelity.pushKernel T p)) = 0 :=
    le_antisymm hBound (ObservationalFidelity.tvDist_nonneg _ _)
  exact ((FiniteProb.tvDist_eq_zero_iff _ _).mp htv0).symm

/-- Pearson `χ²`-divergence `∑ x, (p(x) - q(x))² / q(x)` on a finite carrier. -/
noncomputable def chi2Div {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x : X, if q x = 0 then 0 else (p x - q x) ^ 2 / q x

/-- **Cauchy–Schwarz `χ²`-to-`L¹` Bound (`chi2_bounds_l1_sq`):**
`(∑ x, |p(x) - q(x)|)² ≤ χ²(p ‖ q)` whenever `q` is a full-support simplex distribution. -/
theorem chi2_bounds_l1_sq {X : Type*} [Fintype X]
    (p q : ObservationalFidelity.FinDist X) (hq : ∀ x : X, 0 < q.w x) :
    (∑ x : X, |p.w x - q.w x|) ^ 2 ≤ chi2Div p.w q.w := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun x => |p.w x - q.w x| / Real.sqrt (q.w x)) (fun x => Real.sqrt (q.w x))
  have hL : (∑ x : X, (|p.w x - q.w x| / Real.sqrt (q.w x)) * Real.sqrt (q.w x)) =
      ∑ x : X, |p.w x - q.w x| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact div_mul_cancel_of_imp fun h => absurd h (Real.sqrt_pos.mpr (hq x)).ne'
  have hR1 : (∑ x : X, (|p.w x - q.w x| / Real.sqrt (q.w x)) ^ 2) = chi2Div p.w q.w := by
    unfold chi2Div
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [if_neg (hq x).ne', div_pow, sq_abs, Real.sq_sqrt (hq x).le]
  have hR2 : (∑ x : X, (Real.sqrt (q.w x)) ^ 2) = 1 := by
    calc
      ∑ x : X, (Real.sqrt (q.w x)) ^ 2 = ∑ x : X, q.w x :=
        Finset.sum_congr rfl fun x _ => Real.sq_sqrt (q.nonneg x)
      _ = 1 := q.sum_eq_one
  rw [hL, hR1, hR2, mul_one] at hCS
  exact hCS

/-- **`ε`-Pass-Through Stability (`epsilon_passthrough_stability`):**
When two states `p, q` suffer relative-entropy pass-through losses at most `ε₁, ε₂ ≥ 0` under
Markov kernel `T` relative to full-support prior `π`, distinguishability passes through `T` up to
`Real.sqrt (ε₁ / 2) + Real.sqrt (ε₂ / 2)` (upgrading zero-loss equality to quantitative
`ε`-stability via `OperationalChannel.baseDist_dpi` + `petz_approximate_recovery_bound`). -/
theorem epsilon_passthrough_stability {X Y : Type*} [Fintype X] [Fintype Y]
    (π : ObservationalFidelity.FinDist X) (T : ObservationalFidelity.FinKernel X Y)
    (p q : ObservationalFidelity.FinDist X) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hTπ : ∀ y : Y, 0 < (ObservationalFidelity.pushKernel T π).w y)
    (hLoss₁ : Becoming.FreeEnergy.divergence (Finset.univ : Finset X) p.w π.w -
        Becoming.FreeEnergy.divergence (Finset.univ : Finset Y)
          (ObservationalFidelity.pushKernel T p).w
          (ObservationalFidelity.pushKernel T π).w ≤ ε₁)
    (hLoss₂ : Becoming.FreeEnergy.divergence (Finset.univ : Finset X) q.w π.w -
        Becoming.FreeEnergy.divergence (Finset.univ : Finset Y)
          (ObservationalFidelity.pushKernel T q).w
          (ObservationalFidelity.pushKernel T π).w ≤ ε₂) :
    (classicalBaseNormSpace X).baseDist (finDistToState p).val (finDistToState q).val -
        (Real.sqrt (ε₁ / 2) + Real.sqrt (ε₂ / 2)) ≤
      (classicalBaseNormSpace Y).baseDist
        ((finKernelChannel T).applyState (finDistToState p)).val
        ((finKernelChannel T).applyState (finDistToState q)).val := by
  let Tp := ObservationalFidelity.pushKernel T p
  let Tq := ObservationalFidelity.pushKernel T q
  let pRec := petzBayesRecovery π T Tp
  let qRec := petzBayesRecovery π T Tq
  have hpB := (petz_approximate_recovery_bound π T p hε₁ hπ hTπ hLoss₁).2
  have hqB := (petz_approximate_recovery_bound π T q hε₂ hπ hTπ hLoss₂).2
  have hDPI := (petzBayesChannel π T).baseDist_dpi (finDistToState Tp) (finDistToState Tq)
  have hTri1 := (classicalBaseNormSpace X).baseDist_triangle
    (finDistToState p).val (finDistToState pRec).val (finDistToState q).val
  have hTri2 := (classicalBaseNormSpace X).baseDist_triangle
    (finDistToState pRec).val (finDistToState qRec).val (finDistToState q).val
  rw [classical_baseDist_eq_tvDist p pRec] at hTri1
  rw [(classicalBaseNormSpace X).baseDist_symm (finDistToState qRec).val (finDistToState q).val,
    classical_baseDist_eq_tvDist q qRec] at hTri2
  have hRecEq1 : (petzBayesChannel π T).applyState (finDistToState Tp) = finDistToState pRec :=
    finKernelChannel_applyState (petzBayesKernel π T) Tp
  have hRecEq2 : (petzBayesChannel π T).applyState (finDistToState Tq) = finDistToState qRec :=
    finKernelChannel_applyState (petzBayesKernel π T) Tq
  rw [hRecEq1, hRecEq2] at hDPI
  rw [finKernelChannel_applyState T p, finKernelChannel_applyState T q]
  linarith

end OpenFrontier.InfiniteDimAndRecovery
