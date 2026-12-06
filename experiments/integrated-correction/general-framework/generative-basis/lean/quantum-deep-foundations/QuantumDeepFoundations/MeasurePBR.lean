import QuantumOnticFoundations.PBRTheorem
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Measure-Theoretic Continuous PBR Exclusion & Epistemic Boundary Wall (`QuantumDeepFoundations.MeasurePBR`)

Pillar 1 of `QuantumDeepFoundations` (Row `CFP7`). Generalizes `QuantumOnticFoundations.PBRTheorem`
from discrete/atomic ontic spaces (`HasSum` over `Λ → ℝ`) to general measurable ontic spaces
`[MeasurableSpace Λ]` with arbitrary probability measures `μ₀ μ₁ : Measure Λ`, product preparation
measures `Measure.pi`, and Bochner response integrals:

1. **General Measure-Theoretic Ontological Model (`MeasureOnticModel`):**
   - Arbitrary `[MeasurableSpace Λ]`, probability measures `μ₀ μ₁ : Measure Λ`
     (`IsProbabilityMeasure`), independent `n`-copy product preparation `Measure.pi`, and
     measurable nonnegative normalized response kernel `ξ : κ → (Fin n → Λ) → ℝ`.
   - `measure_pi_add_eq_sum` and `measure_pi_apply_le_pi_add`: exact finite-Boolean expansion of
     `Measure.pi (fun i => A i + B i)` via `Measure.pi_eq` and `Fintype.prod_sum`, yielding
     product-measure domination from componentwise measure splits.
2. **Continuous / General-Measure PBR Exclusion (`t ∈ (0, 1]`):**
   - `measure_mutuallySingular_of_antidistinguishable`: any `MeasureOnticModel` reproducing an
     antidistinguishable measurement table forces `M.μ₀ ⟂ₘ M.μ₁` (`MutuallySingular`), proved by
     decomposing Radon–Nikodym densities `rnDeriv` wrt `ν := M.μ₀ + M.μ₁` on `{l | c ≤ f₀ l ∧ c ≤ f₁ l}`.
   - `measure_rnDeriv_overlap_zero_of_mutuallySingular`: mutual singularity forces zero continuous
     Radon–Nikodym overlap integral `∫⁻ l, min (M.μ₀.rnDeriv ν l) (M.μ₁.rnDeriv ν l) ∂ν = 0` for
     every dominating `σ`-finite measure `ν` (in particular `ν = M.μ₀ + M.μ₁`).
   - `pbr_general_angle_measure_mutuallySingular` and `pbr_general_angle_measure_rnDeriv_overlap_zero`:
     reuses `QuantumOnticFoundations.pbr_general_angle_antidistinguishable` to exclude epistemic
     overlap on arbitrary `[MeasurableSpace Λ]` for every amplitude ratio `t ∈ (0, 1]`.
3. **Explicit Atomless Continuous Boundary Wall (`n = 1` on `Set.Icc (0 : ℝ) 1`):**
   - Uniform Lebesgue densities on `[0, 2/3]` (`epistemicMu0`) and `[1/3, 1]` (`epistemicMu1`),
     each atomless (`NoAtoms`), absolutely continuous wrt `unitIntervalMeasure := Measure.restrict volume (Set.Icc 0 1)`,
     with exact continuous overlap `1 / 2 > 0` (`epistemic_rnDeriv_overlap_eq_half`,
     `¬ (epistemicMu0 ⟂ₘ epistemicMu1)`), yet reproducing all single-copy Pauli-`Z` and Pauli-`X`
     Born probabilities of `|0⟩` and `|+⟩` (`single_copy_continuous_epistemic_overlap_possible`).
4. **Non-Vacuity Witness (`deterministicMeasurePBRModel`):**
   - Explicit `Measure.dirac` deterministic `ψ`-ontic `MeasureOnticModel` over `Bool` reproducing
     general `n`-copy Born probabilities (`deterministicMeasurePBRModel_reproducesBorn`).
-/

namespace QuantumDeepFoundations

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory QuantumOperatorLayer QuantumOnticFoundations

/-! ## Section 1: Measure-Theoretic Ontological Models & Product Splits -/

set_option genSizeOfSpec false in
/-- Preparation-independent `n`-copy measure-theoretic ontological model over an arbitrary
measurable ontic space `[MeasurableSpace Λ]`. -/
structure MeasureOnticModel (Λ : Type*) [MeasurableSpace Λ] (n : ℕ) (κ : Type*) [Fintype κ] where
  μ₀ : Measure Λ
  μ₁ : Measure Λ
  μ₀_prob : IsProbabilityMeasure μ₀
  μ₁_prob : IsProbabilityMeasure μ₁
  ξ : κ → (Fin n → Λ) → ℝ
  ξ_measurable : ∀ k, Measurable (ξ k)
  ξ_nonneg : ∀ k ω, 0 ≤ ξ k ω
  ξ_sum_one : ∀ ω, ∑ k : κ, ξ k ω = 1

/-- Select preparation measure `μ₀` (`b = 0`) or `μ₁` (`b = 1`). -/
def MeasureOnticModel.prepMeasure {Λ : Type*} [MeasurableSpace Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : MeasureOnticModel Λ n κ) (b : Fin 2) : Measure Λ :=
  if b = 0 then M.μ₀ else M.μ₁

theorem MeasureOnticModel.prepMeasure_zero {Λ : Type*} [MeasurableSpace Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : MeasureOnticModel Λ n κ) :
    M.prepMeasure 0 = M.μ₀ :=
  rfl

theorem MeasureOnticModel.prepMeasure_one {Λ : Type*} [MeasurableSpace Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : MeasureOnticModel Λ n κ) :
    M.prepMeasure 1 = M.μ₁ := by
  simp [MeasureOnticModel.prepMeasure]

theorem MeasureOnticModel.prepMeasure_isProbability {Λ : Type*} [MeasurableSpace Λ] {n : ℕ}
    {κ : Type*} [Fintype κ] (M : MeasureOnticModel Λ n κ) (b : Fin 2) :
    IsProbabilityMeasure (M.prepMeasure b) := by
  fin_cases b
  · exact M.μ₀_prob
  · exact M.μ₁_prob

/-- Independent `n`-copy product preparation measure `Measure.pi (fun i => M.prepMeasure (x i))`. -/
noncomputable def MeasureOnticModel.prodMeasure {Λ : Type*} [MeasurableSpace Λ] {n : ℕ}
    {κ : Type*} [Fintype κ] (M : MeasureOnticModel Λ n κ) (x : Fin n → Fin 2) :
    Measure (Fin n → Λ) :=
  Measure.pi fun i => M.prepMeasure (x i)

theorem MeasureOnticModel.prodMeasure_isProbability {Λ : Type*} [MeasurableSpace Λ] {n : ℕ}
    {κ : Type*} [Fintype κ] (M : MeasureOnticModel Λ n κ) (x : Fin n → Fin 2) :
    IsProbabilityMeasure (M.prodMeasure x) := by
  haveI : ∀ i : Fin n, IsProbabilityMeasure (M.prepMeasure (x i)) :=
    fun i => M.prepMeasure_isProbability (x i)
  unfold MeasureOnticModel.prodMeasure
  infer_instance

theorem MeasureOnticModel.ξ_le_one {Λ : Type*} [MeasurableSpace Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : MeasureOnticModel Λ n κ) (k : κ) (ω : Fin n → Λ) :
    M.ξ k ω ≤ 1 := by
  have hle : M.ξ k ω ≤ ∑ j : κ, M.ξ j ω :=
    Finset.single_le_sum (fun j _ => M.ξ_nonneg j ω) (Finset.mem_univ k)
  linarith [M.ξ_sum_one ω]

theorem MeasureOnticModel.ξ_integrable {Λ : Type*} [MeasurableSpace Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : MeasureOnticModel Λ n κ) (k : κ) (x : Fin n → Fin 2) :
    Integrable (M.ξ k) (M.prodMeasure x) := by
  haveI : IsProbabilityMeasure (M.prodMeasure x) := M.prodMeasure_isProbability x
  refine (integrable_const (1 : ℝ)).mono' (M.ξ_measurable k).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (M.ξ_nonneg k ω)]
  exact M.ξ_le_one k ω

/-- Reproducing a target table of Born probabilities via Bochner integration against `Measure.pi`. -/
def MeasureOnticModel.ReproducesBorn {Λ : Type*} [MeasurableSpace Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : MeasureOnticModel Λ n κ) (bornProb : κ → (Fin n → Fin 2) → ℝ) : Prop :=
  ∀ (k : κ) (x : Fin n → Fin 2),
    ∫ ω, M.ξ k ω ∂(M.prodMeasure x) = bornProb k x

theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (F : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ F, μ i) A = ∑ i ∈ F, μ i A := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

/-- Finite Boolean expansion of a product of sums of finite measures. -/
theorem measure_pi_add_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [MeasurableSpace α] (A B : ι → Measure α)
    [∀ i, IsFiniteMeasure (A i)] [∀ i, IsFiniteMeasure (B i)] :
    Measure.pi (fun i => A i + B i) =
      ∑ σ : ι → Bool, Measure.pi (fun i => if σ i then A i else B i) := by
  have hFin : ∀ σ : ι → Bool, ∀ i : ι, IsFiniteMeasure (if σ i then A i else B i) := by
    intro σ i
    cases hσ : σ i
    · simp only [hσ, Bool.false_eq_true, ↓reduceIte]; infer_instance
    · simp only [hσ, ↓reduceIte]; infer_instance
  have hFinSum : ∀ i : ι, IsFiniteMeasure (A i + B i) := fun i => inferInstance
  symm
  apply Measure.pi_eq
  intro s _
  rw [measure_finset_sum_apply]
  have hTerm : ∀ σ : ι → Bool,
      (Measure.pi (fun i => if σ i then A i else B i)) (Set.univ.pi s) =
        ∏ i : ι, (if σ i then A i (s i) else B i (s i)) := by
    intro σ
    haveI : ∀ i : ι, IsFiniteMeasure (if σ i then A i else B i) := hFin σ
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hσ : σ i
    · simp [hσ]
    · simp [hσ]
  simp_rw [hTerm]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) => if b then A i (s i) else B i (s i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, Measure.add_apply]
  simp

/-- Monotonicity of `Measure.pi` under componentwise additive splits of finite measures. -/
theorem measure_pi_apply_le_pi_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [MeasurableSpace α] (A B : ι → Measure α)
    [∀ i, IsFiniteMeasure (A i)] [∀ i, IsFiniteMeasure (B i)] (s : Set (ι → α)) :
    Measure.pi A s ≤ Measure.pi (fun i => A i + B i) s := by
  rw [measure_pi_add_eq_sum A B, measure_finset_sum_apply]
  let σ₀ : ι → Bool := fun _ => true
  have hEq : (fun i => if σ₀ i then A i else B i) = A := funext fun _ => rfl
  have hle : (Measure.pi (fun i => if σ₀ i then A i else B i)) s ≤
      ∑ σ : ι → Bool, (Measure.pi (fun i => if σ i then A i else B i)) s :=
    Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ σ₀)
  rwa [hEq] at hle

/-! ## Section 2: Continuous / General-Measure PBR Exclusion (`t ∈ (0, 1]`) -/

/-- **Core Measure-Theoretic PBR Exclusion (`measure_mutuallySingular_of_antidistinguishable`):**
If every measurement outcome `k : κ` admits a product preparation `x` with zero Born probability,
then any `MeasureOnticModel` reproducing `bornProb` on `[MeasurableSpace Λ]` must have mutually
singular preparation measures `M.μ₀ ⟂ₘ M.μ₁`. -/
theorem measure_mutuallySingular_of_antidistinguishable {Λ : Type*} [MeasurableSpace Λ]
    {n : ℕ} {κ : Type*} [Fintype κ]
    (M : MeasureOnticModel Λ n κ) (bornProb : κ → (Fin n → Fin 2) → ℝ)
    (hrep : M.ReproducesBorn bornProb)
    (hanti : ∀ k : κ, ∃ x : Fin n → Fin 2, bornProb k x = 0) :
    M.μ₀ ⟂ₘ M.μ₁ := by
  haveI : IsProbabilityMeasure M.μ₀ := M.μ₀_prob
  haveI : IsProbabilityMeasure M.μ₁ := M.μ₁_prob
  let ν : Measure Λ := M.μ₀ + M.μ₁
  haveI : IsFiniteMeasure ν := inferInstance
  let f₀ : Λ → ℝ≥0∞ := M.μ₀.rnDeriv ν
  let f₁ : Λ → ℝ≥0∞ := M.μ₁.rnDeriv ν
  have hf₀ : Measurable f₀ := Measure.measurable_rnDeriv M.μ₀ ν
  have hf₁ : Measurable f₁ := Measure.measurable_rnDeriv M.μ₁ ν
  have h₀_ac : M.μ₀ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs => by
    have hsum : M.μ₀ s + M.μ₁ s = 0 := by simpa only [ν, Measure.add_apply] using hνs
    exact (add_eq_zero.mp hsum).1
  have h₁_ac : M.μ₁ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs => by
    have hsum : M.μ₀ s + M.μ₁ s = 0 := by simpa only [ν, Measure.add_apply] using hνs
    exact (add_eq_zero.mp hsum).2
  have hwd₀ : ν.withDensity f₀ = M.μ₀ := Measure.withDensity_rnDeriv_eq M.μ₀ ν h₀_ac
  have hwd₁ : ν.withDensity f₁ = M.μ₁ := Measure.withDensity_rnDeriv_eq M.μ₁ ν h₁_ac
  let S : Set Λ := {l : Λ | 0 < min (f₀ l) (f₁ l)}
  have hνS : ν S = 0 := by
    by_contra hS_ne
    let c : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (((m + 1 : ℕ) : ℝ)⁻¹)
    let E : ℕ → Set Λ := fun m => {l : Λ | c m ≤ f₀ l ∧ c m ≤ f₁ l}
    have hE_meas : ∀ m, MeasurableSet (E m) := fun m =>
      (measurableSet_le measurable_const hf₀).inter (measurableSet_le measurable_const hf₁)
    have hS_sub : S ⊆ ⋃ m : ℕ, E m := by
      intro l hl
      have hl_pos : 0 < min (f₀ l) (f₁ l) := hl
      by_cases htop : min (f₀ l) (f₁ l) = ⊤
      · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        have hc0 : c 0 ≤ min (f₀ l) (f₁ l) := by
          rw [htop]
          exact le_top
        exact ⟨le_trans hc0 (min_le_left _ _), le_trans hc0 (min_le_right _ _)⟩
      · have hreal_pos : 0 < (min (f₀ l) (f₁ l)).toReal :=
          ENNReal.toReal_pos hl_pos.ne' htop
        obtain ⟨m, hm⟩ := exists_nat_gt ((min (f₀ l) (f₁ l)).toReal⁻¹)
        have hm1 : (min (f₀ l) (f₁ l)).toReal⁻¹ < ((m + 1 : ℕ) : ℝ) := by
          have hm_le : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by
            push_cast
            linarith
          exact lt_trans hm hm_le
        have hinv : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ (min (f₀ l) (f₁ l)).toReal := by
          have h2 : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ (((min (f₀ l) (f₁ l)).toReal⁻¹))⁻¹ :=
            inv_anti₀ (inv_pos.mpr hreal_pos) hm1.le
          rwa [inv_inv] at h2
        have hc_le : c m ≤ min (f₀ l) (f₁ l) := by
          calc
            c m = ENNReal.ofReal (((m + 1 : ℕ) : ℝ)⁻¹) := rfl
            _ ≤ ENNReal.ofReal (min (f₀ l) (f₁ l)).toReal := ENNReal.ofReal_le_ofReal hinv
            _ = min (f₀ l) (f₁ l) := ENNReal.ofReal_toReal htop
        exact Set.mem_iUnion.mpr
          ⟨m, ⟨le_trans hc_le (min_le_left _ _), le_trans hc_le (min_le_right _ _)⟩⟩
    have hex_m : ∃ m : ℕ, ν (E m) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hU : ν (⋃ m : ℕ, E m) = 0 := measure_iUnion_null hall
      exact hS_ne (measure_mono_null hS_sub hU)
    obtain ⟨m, hm_ne⟩ := hex_m
    let c₀ : ℝ≥0∞ := c m
    let E₀ : Set Λ := E m
    have hE₀_meas : MeasurableSet E₀ := hE_meas m
    have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.mpr (by positivity)
    let g : Λ → ℝ≥0∞ := fun l => if l ∈ E₀ then c₀ else 0
    let r₀ : Λ → ℝ≥0∞ := fun l => if l ∈ E₀ then f₀ l - c₀ else f₀ l
    let r₁ : Λ → ℝ≥0∞ := fun l => if l ∈ E₀ then f₁ l - c₀ else f₁ l
    have hg_meas : Measurable g := Measurable.ite hE₀_meas measurable_const measurable_const
    let λE : Measure Λ := ν.withDensity g
    let μ₀Rem : Measure Λ := ν.withDensity r₀
    let μ₁Rem : Measure Λ := ν.withDensity r₁
    have hFun₀ : (fun l => g l + r₀ l) = f₀ := by
      funext l
      by_cases hl : l ∈ E₀
      · simp only [g, r₀, hl, ↓reduceIte]
        exact add_tsub_cancel_of_le hl.1
      · simp only [g, r₀, hl, ↓reduceIte, zero_add]
    have hFun₁ : (fun l => g l + r₁ l) = f₁ := by
      funext l
      by_cases hl : l ∈ E₀
      · simp only [g, r₁, hl, ↓reduceIte]
        exact add_tsub_cancel_of_le hl.2
      · simp only [g, r₁, hl, ↓reduceIte, zero_add]
    have hAdd₀ : λE + μ₀Rem = M.μ₀ := by
      rw [← hwd₀]
      refine Measure.ext fun A hA => ?_
      rw [Measure.add_apply, withDensity_apply _ hA, withDensity_apply _ hA, withDensity_apply _ hA,
        ← lintegral_add_left hg_meas, hFun₀]
    have hAdd₁ : λE + μ₁Rem = M.μ₁ := by
      rw [← hwd₁]
      refine Measure.ext fun A hA => ?_
      rw [Measure.add_apply, withDensity_apply _ hA, withDensity_apply _ hA, withDensity_apply _ hA,
        ← lintegral_add_left hg_meas, hFun₁]
    have hλE_fin : IsFiniteMeasure λE := by
      refine ⟨?_⟩
      have hle : λE Set.univ ≤ M.μ₀ Set.univ := by
        rw [← hAdd₀, Measure.add_apply]
        exact le_self_add
      calc
        λE Set.univ ≤ M.μ₀ Set.univ := hle
        _ = 1 := measure_univ
        _ < ⊤ := by simp
    have hμ₀Rem_fin : IsFiniteMeasure μ₀Rem := by
      refine ⟨?_⟩
      have hle : μ₀Rem Set.univ ≤ M.μ₀ Set.univ := by
        rw [← hAdd₀, Measure.add_apply]
        exact le_add_self
      calc
        μ₀Rem Set.univ ≤ M.μ₀ Set.univ := hle
        _ = 1 := measure_univ
        _ < ⊤ := by simp
    have hμ₁Rem_fin : IsFiniteMeasure μ₁Rem := by
      refine ⟨?_⟩
      have hle : μ₁Rem Set.univ ≤ M.μ₁ Set.univ := by
        rw [← hAdd₁, Measure.add_apply]
        exact le_add_self
      calc
        μ₁Rem Set.univ ≤ M.μ₁ Set.univ := hle
        _ = 1 := measure_univ
        _ < ⊤ := by simp
    have hλE_pos : 0 < λE Set.univ := by
      have hE_le : λE E₀ ≤ λE Set.univ := measure_mono (Set.subset_univ E₀)
      have hc_le : c₀ * ν E₀ ≤ λE E₀ := by
        calc
          c₀ * ν E₀ = ∫⁻ _ in E₀, c₀ ∂ν := by rw [setLIntegral_const]
          _ ≤ ∫⁻ l in E₀, g l ∂ν :=
            setLIntegral_mono_ae' hE₀_meas (Filter.Eventually.of_forall fun l hl => by
              simp only [g, hl, ↓reduceIte, le_rfl])
          _ = λE E₀ := (withDensity_apply _ hE₀_meas).symm
      have hmul_pos : 0 < c₀ * ν E₀ := ENNReal.mul_pos hc₀_pos.ne' hm_ne
      exact lt_of_lt_of_le hmul_pos (le_trans hc_le hE_le)
    let ΠE : Measure (Fin n → Λ) := Measure.pi (fun _ : Fin n => λE)
    have hΠE_pos : 0 < ΠE Set.univ := by
      haveI : IsFiniteMeasure λE := hλE_fin
      have hU : (Set.univ : Set (Fin n → Λ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext ω
        simp
      have hProd : ΠE Set.univ = (λE Set.univ) ^ n := by
        change (Measure.pi fun _ : Fin n => λE) Set.univ = _
        rw [hU, Measure.pi_pi]
        simp
      rw [hProd, pos_iff_ne_zero]
      exact pow_ne_zero n hλE_pos.ne'
    have hΠE_null : ∀ k : κ, ΠE {ω : Fin n → Λ | 0 < M.ξ k ω} = 0 := by
      intro k
      obtain ⟨x, hx⟩ := hanti k
      have hint_zero : ∫ ω, M.ξ k ω ∂(M.prodMeasure x) = 0 := by
        rw [hrep k x, hx]
      have hlint_zero : ∫⁻ ω, ENNReal.ofReal (M.ξ k ω) ∂(M.prodMeasure x) = 0 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (M.ξ_integrable k x)
          (Filter.Eventually.of_forall fun ω => M.ξ_nonneg k ω), hint_zero]
        simp
      let rem : Fin n → Measure Λ := fun i => if x i = 0 then μ₀Rem else μ₁Rem
      have hrem_fin : ∀ i : Fin n, IsFiniteMeasure (rem i) := by
        intro i
        by_cases hxi : x i = 0
        · simp only [rem, hxi, ↓reduceIte]; exact hμ₀Rem_fin
        · simp only [rem, hxi, ↓reduceIte]; exact hμ₁Rem_fin
      have hsplit : M.prodMeasure x = Measure.pi (fun i => λE + rem i) := by
        unfold MeasureOnticModel.prodMeasure
        congr 1
        funext i
        by_cases hxi : x i = 0
        · simp only [MeasureOnticModel.prepMeasure, rem, hxi, ↓reduceIte, hAdd₀]
        · simp only [MeasureOnticModel.prepMeasure, rem, hxi, ↓reduceIte, hAdd₁]
      let B : ℕ → Set (Fin n → Λ) := fun j => {ω | ((j + 1 : ℕ) : ℝ)⁻¹ ≤ M.ξ k ω}
      have hB_meas : ∀ j, MeasurableSet (B j) :=
        fun j => measurableSet_le measurable_const (M.ξ_measurable k)
      have hB_null : ∀ j : ℕ, ΠE (B j) = 0 := by
        intro j
        have hδ_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)⁻¹ := by positivity
        have hmul_zero : ENNReal.ofReal (((j + 1 : ℕ) : ℝ)⁻¹) * (M.prodMeasure x) (B j) = 0 := by
          apply le_antisymm _ (zero_le _)
          calc
            ENNReal.ofReal (((j + 1 : ℕ) : ℝ)⁻¹) * (M.prodMeasure x) (B j)
                = ∫⁻ _ in B j, ENNReal.ofReal (((j + 1 : ℕ) : ℝ)⁻¹) ∂(M.prodMeasure x) := by
                  rw [setLIntegral_const]
            _ ≤ ∫⁻ ω in B j, ENNReal.ofReal (M.ξ k ω) ∂(M.prodMeasure x) :=
                setLIntegral_mono_ae' (hB_meas j)
                  (Filter.Eventually.of_forall fun ω hω => ENNReal.ofReal_le_ofReal hω)
            _ ≤ ∫⁻ ω, ENNReal.ofReal (M.ξ k ω) ∂(M.prodMeasure x) :=
                setLIntegral_le_lintegral (B j) _
            _ = 0 := hlint_zero
        have hprod_B_zero : (M.prodMeasure x) (B j) = 0 := by
          rcases mul_eq_zero.mp hmul_zero with hδ | hB0
          · exact absurd hδ (ENNReal.ofReal_pos.mpr hδ_pos).ne'
          · exact hB0
        have hle_prod : ΠE (B j) ≤ (M.prodMeasure x) (B j) := by
          haveI : IsFiniteMeasure λE := hλE_fin
          haveI : ∀ i : Fin n, IsFiniteMeasure (rem i) := hrem_fin
          rw [hsplit]
          exact measure_pi_apply_le_pi_add (fun _ => λE) rem (B j)
        rw [hprod_B_zero] at hle_prod
        exact le_antisymm hle_prod (zero_le _)
      have hA_sub : {ω : Fin n → Λ | 0 < M.ξ k ω} ⊆ ⋃ j : ℕ, B j := by
        intro ω hω
        have hω_pos : 0 < M.ξ k ω := hω
        obtain ⟨j, hj⟩ := exists_nat_gt ((M.ξ k ω)⁻¹)
        have hj1 : (M.ξ k ω)⁻¹ < ((j + 1 : ℕ) : ℝ) := by
          have hj_le : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by
            push_cast
            linarith
          exact lt_trans hj hj_le
        have hinv : ((j + 1 : ℕ) : ℝ)⁻¹ ≤ M.ξ k ω := by
          have h2 : (((j + 1 : ℕ) : ℝ))⁻¹ ≤ ((M.ξ k ω)⁻¹)⁻¹ :=
            inv_anti₀ (inv_pos.mpr hω_pos) hj1.le
          rwa [inv_inv] at h2
        exact Set.mem_iUnion.mpr ⟨j, hinv⟩
      exact measure_mono_null hA_sub (measure_iUnion_null hB_null)
    have hUniv_sub : (Set.univ : Set (Fin n → Λ)) ⊆ ⋃ k : κ, {ω : Fin n → Λ | 0 < M.ξ k ω} := by
      intro ω _
      by_contra hnone
      have hle : ∀ k : κ, M.ξ k ω ≤ 0 := by
        intro k
        by_contra hgt
        exact hnone (Set.mem_iUnion.mpr ⟨k, not_le.mp hgt⟩)
      have hsum : ∑ k : κ, M.ξ k ω ≤ 0 := Finset.sum_nonpos fun k _ => hle k
      linarith [M.ξ_sum_one ω]
    have hΠE_zero : ΠE Set.univ = 0 :=
      measure_mono_null hUniv_sub (measure_iUnion_null hΠE_null)
    exact hΠE_pos.ne' hΠE_zero
  let T : Set Λ := {l : Λ | f₀ l ≤ 0}
  have hT_meas : MeasurableSet T := measurableSet_le hf₀ measurable_const
  have hμ₀T : M.μ₀ T = 0 := by
    rw [← hwd₀, withDensity_apply _ hT_meas]
    apply le_antisymm _ (zero_le _)
    calc
      ∫⁻ l in T, f₀ l ∂ν ≤ ∫⁻ _ in T, (0 : ℝ≥0∞) ∂ν :=
        setLIntegral_mono_ae' hT_meas (Filter.Eventually.of_forall fun l hl => hl)
      _ = 0 := by rw [setLIntegral_const, zero_mul]
  have hμ₁Tc : M.μ₁ Tᶜ = 0 := by
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_const (hf₀.min hf₁)
    have hDisjT : Disjoint (Tᶜ ∩ S) (Tᶜ \ S) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => hx2.2 hx1.2
    have hUnionT : (Tᶜ ∩ S) ∪ (Tᶜ \ S) = Tᶜ := by
      ext l
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_diff]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hl
        by_cases hlS : l ∈ S
        · exact Or.inl ⟨hl, hlS⟩
        · exact Or.inr ⟨hl, hlS⟩
    have hμ₁_inter : M.μ₁ (Tᶜ ∩ S) = 0 :=
      le_antisymm (le_trans (measure_mono Set.inter_subset_right) (le_of_eq (h₁_ac hνS))) (zero_le _)
    have hμ₁_diff : M.μ₁ (Tᶜ \ S) = 0 := by
      rw [← hwd₁, withDensity_apply _ (hT_meas.compl.diff hS_meas)]
      apply le_antisymm _ (zero_le _)
      calc
        ∫⁻ l in (Tᶜ \ S), f₁ l ∂ν ≤ ∫⁻ _ in (Tᶜ \ S), (0 : ℝ≥0∞) ∂ν := by
          refine setLIntegral_mono_ae' (hT_meas.compl.diff hS_meas)
            (Filter.Eventually.of_forall fun l hl => ?_)
          have hf₀_pos : 0 < f₀ l := not_le.mp hl.1
          have hmin0 : min (f₀ l) (f₁ l) ≤ 0 := not_lt.mp hl.2
          have hmin_eq : min (f₀ l) (f₁ l) = 0 := le_antisymm hmin0 (zero_le _)
          rcases min_choice (f₀ l) (f₁ l) with h0 | h1
          · exfalso; rw [hmin_eq] at h0; exact hf₀_pos.ne' h0
          · rw [hmin_eq] at h1
            exact h1.le
        _ = 0 := by rw [setLIntegral_const, zero_mul]
    rw [← hUnionT, measure_union hDisjT (hT_meas.compl.diff hS_meas), hμ₁_inter, hμ₁_diff, add_zero]
  exact ⟨T, hT_meas, hμ₀T, hμ₁Tc⟩

/-- Mutual singularity forces zero continuous Radon–Nikodym overlap integral wrt ANY dominating
`σ`-finite measure `ν` (`M.μ₀ ≪ ν`, `M.μ₁ ≪ ν`). -/
theorem measure_rnDeriv_overlap_zero_of_mutuallySingular {Λ : Type*} [MeasurableSpace Λ]
    (μ₀ μ₁ ν : Measure Λ) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [SigmaFinite ν]
    (hSing : μ₀ ⟂ₘ μ₁) (h₀ : μ₀ ≪ ν) (h₁ : μ₁ ≪ ν) :
    ∫⁻ l, min (μ₀.rnDeriv ν l) (μ₁.rnDeriv ν l) ∂ν = 0 := by
  obtain ⟨T, hT_meas, hμ₀T, hμ₁Tc⟩ := hSing
  let ov : Measure Λ := ν.withDensity (fun l => min (μ₀.rnDeriv ν l) (μ₁.rnDeriv ν l))
  have hU : ov Set.univ = ∫⁻ l, min (μ₀.rnDeriv ν l) (μ₁.rnDeriv ν l) ∂ν := by
    rw [withDensity_apply _ MeasurableSet.univ]
    simp
  have hwd₀ : ν.withDensity (μ₀.rnDeriv ν) = μ₀ := Measure.withDensity_rnDeriv_eq μ₀ ν h₀
  have hwd₁ : ν.withDensity (μ₁.rnDeriv ν) = μ₁ := Measure.withDensity_rnDeriv_eq μ₁ ν h₁
  have hovT : ov T = 0 := by
    apply le_antisymm _ (zero_le _)
    calc
      ov T = ∫⁻ l in T, min (μ₀.rnDeriv ν l) (μ₁.rnDeriv ν l) ∂ν :=
        withDensity_apply _ hT_meas
      _ ≤ ∫⁻ l in T, μ₀.rnDeriv ν l ∂ν :=
        setLIntegral_mono_ae' hT_meas (Filter.Eventually.of_forall fun l _ => min_le_left _ _)
      _ = μ₀ T := by rw [← withDensity_apply _ hT_meas, hwd₀]
      _ = 0 := hμ₀T
  have hovTc : ov Tᶜ = 0 := by
    apply le_antisymm _ (zero_le _)
    calc
      ov Tᶜ = ∫⁻ l in Tᶜ, min (μ₀.rnDeriv ν l) (μ₁.rnDeriv ν l) ∂ν :=
        withDensity_apply _ hT_meas.compl
      _ ≤ ∫⁻ l in Tᶜ, μ₁.rnDeriv ν l ∂ν :=
        setLIntegral_mono_ae' hT_meas.compl (Filter.Eventually.of_forall fun l _ => min_le_right _ _)
      _ = μ₁ Tᶜ := by rw [← withDensity_apply _ hT_meas.compl, hwd₁]
      _ = 0 := hμ₁Tc
  rw [← hU, ← Set.union_compl_self T, measure_union disjoint_compl_right hT_meas.compl, hovT,
    hovTc, add_zero]

/-- Canonical Radon–Nikodym overlap integral wrt the sum measure `μ₀ + μ₁` vanishes under
mutual singularity. -/
theorem measure_rnDeriv_sum_overlap_zero_of_mutuallySingular {Λ : Type*} [MeasurableSpace Λ]
    (μ₀ μ₁ : Measure Λ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hSing : μ₀ ⟂ₘ μ₁) :
    ∫⁻ l, min (μ₀.rnDeriv (μ₀ + μ₁) l) (μ₁.rnDeriv (μ₀ + μ₁) l) ∂(μ₀ + μ₁) = 0 := by
  haveI : IsFiniteMeasure (μ₀ + μ₁) := inferInstance
  have h₀ : μ₀ ≪ μ₀ + μ₁ := Measure.AbsolutelyContinuous.mk fun s _ hνs =>
    (add_eq_zero.mp (by simpa only [Measure.add_apply] using hνs)).1
  have h₁ : μ₁ ≪ μ₀ + μ₁ := Measure.AbsolutelyContinuous.mk fun s _ hνs =>
    (add_eq_zero.mp (by simpa only [Measure.add_apply] using hνs)).2
  exact measure_rnDeriv_overlap_zero_of_mutuallySingular μ₀ μ₁ (μ₀ + μ₁) hSing h₀ h₁

/-- **General Arbitrary-Angle `n`-Copy Measure-Theoretic PBR Theorem (`MutuallySingular`, `t ∈ (0, 1]`):**
For every `t ∈ (0, 1]`, there exist `n ≥ 1` and a complete orthogonal projection family `P` on `n`
qubits such that NO preparation-independent `MeasureOnticModel` over ANY `[MeasurableSpace Λ]`
reproducing the Born probabilities of `P` on `{pbrProdKet t x}` can have overlapping preparation
measures: `M.μ₀ ⟂ₘ M.μ₁`. -/
theorem pbr_general_angle_measure_mutuallySingular (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ (n : ℕ) (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      0 < n ∧ IsOrthoProjFamily P ∧
      ∀ (Λ : Type*) [MeasurableSpace Λ] (M : MeasureOnticModel Λ n (Fin n → Bool)),
        M.ReproducesBorn (fun k x =>
          (P k * (DensityState.pure (pbrProdKet t (fun i => decide (x i = 1)))
            (pbrProdKet_norm t _)).mat).trace.re) →
        M.μ₀ ⟂ₘ M.μ₁ := by
  obtain ⟨n, ξ, hn_pos, hbasis, hanti⟩ := pbr_general_angle_antidistinguishable t ht0 ht1
  have hcomplete : IsOrthoProjFamily (fun k => Matrix.vecMulVec (ξ k) (star (ξ k))) :=
    isOrthoProjFamily_of_orthonormal_equiv (Equiv.refl (Fin n → Bool)) ξ hbasis
  refine ⟨n, fun k => Matrix.vecMulVec (ξ k) (star (ξ k)), hn_pos, hcomplete, ?_⟩
  intro Λ _ M hrep
  refine measure_mutuallySingular_of_antidistinguishable M _ hrep fun k => ?_
  refine ⟨fun i => if k i then 1 else 0, ?_⟩
  have hdec : (fun i => decide ((if k i then (1 : Fin 2) else 0) = 1)) = k := by
    funext i
    cases k i <;> simp
  rw [hdec]
  exact (hanti k).2

/-- **General Arbitrary-Angle `n`-Copy Measure-Theoretic PBR Theorem (Radon–Nikodym Density Version):**
Under the same `n`-copy Born reproduction hypothesis for `t ∈ (0, 1]`, the continuous overlap
integral of Radon–Nikodym densities vanishes identically wrt every dominating `σ`-finite measure `ν`
(and in particular wrt `M.μ₀ + M.μ₁`). -/
theorem pbr_general_angle_measure_rnDeriv_overlap_zero (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ (n : ℕ) (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      0 < n ∧ IsOrthoProjFamily P ∧
      ∀ (Λ : Type*) [MeasurableSpace Λ] (M : MeasureOnticModel Λ n (Fin n → Bool)),
        M.ReproducesBorn (fun k x =>
          (P k * (DensityState.pure (pbrProdKet t (fun i => decide (x i = 1)))
            (pbrProdKet_norm t _)).mat).trace.re) →
        (∀ (ν : Measure Λ) [SigmaFinite ν], M.μ₀ ≪ ν → M.μ₁ ≪ ν →
          ∫⁻ l, min (M.μ₀.rnDeriv ν l) (M.μ₁.rnDeriv ν l) ∂ν = 0) ∧
        (∫⁻ l, min (M.μ₀.rnDeriv (M.μ₀ + M.μ₁) l) (M.μ₁.rnDeriv (M.μ₀ + M.μ₁) l)
          ∂(M.μ₀ + M.μ₁) = 0) := by
  obtain ⟨n, P, hn_pos, hP, hexcl⟩ := pbr_general_angle_measure_mutuallySingular t ht0 ht1
  refine ⟨n, P, hn_pos, hP, fun Λ _ M hrep => ?_⟩
  have hSing : M.μ₀ ⟂ₘ M.μ₁ := hexcl Λ M hrep
  haveI : IsProbabilityMeasure M.μ₀ := M.μ₀_prob
  haveI : IsProbabilityMeasure M.μ₁ := M.μ₁_prob
  exact ⟨fun ν _ h₀ h₁ => measure_rnDeriv_overlap_zero_of_mutuallySingular M.μ₀ M.μ₁ ν hSing h₀ h₁,
    measure_rnDeriv_sum_overlap_zero_of_mutuallySingular M.μ₀ M.μ₁ hSing⟩

/-! ## Section 3: Explicit Atomless Continuous Boundary Wall (`n = 1` on `[0, 1]`) -/

/-- Reference Lebesgue probability measure restricted to `Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  Measure.restrict volume (Set.Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_isProbability : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    unfold unitIntervalMeasure
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num

/-- Continuous epistemic preparation measure for `|0⟩`: uniform density `3 / 2` on `[0, 2/3] ⊆ [0, 1]`. -/
noncomputable def epistemicMu0 : Measure ℝ :=
  ENNReal.ofReal (3 / 2) • Measure.restrict volume (Set.Icc (0 : ℝ) (2 / 3))

/-- Continuous epistemic preparation measure for `|+⟩`: uniform density `3 / 2` on `[1/3, 1] ⊆ [0, 1]`. -/
noncomputable def epistemicMu1 : Measure ℝ :=
  ENNReal.ofReal (3 / 2) • Measure.restrict volume (Set.Icc (1 / 3 : ℝ) 1)

theorem epistemicMu0_isProbability : IsProbabilityMeasure epistemicMu0 where
  measure_univ := by
    unfold epistemicMu0
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

theorem epistemicMu1_isProbability : IsProbabilityMeasure epistemicMu1 where
  measure_univ := by
    unfold epistemicMu1
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

theorem epistemicMu0_singleton (x : ℝ) : epistemicMu0 {x} = 0 := by
  unfold epistemicMu0
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
  have hle : volume ({x} ∩ Set.Icc (0 : ℝ) (2 / 3)) ≤ volume ({x} : Set ℝ) :=
    measure_mono Set.inter_subset_left
  have h0 : volume ({x} ∩ Set.Icc (0 : ℝ) (2 / 3)) = 0 := by
    simp at hle
    exact le_antisymm hle (zero_le _)
  rw [h0, mul_zero]

theorem epistemicMu1_singleton (x : ℝ) : epistemicMu1 {x} = 0 := by
  unfold epistemicMu1
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
  have hle : volume ({x} ∩ Set.Icc (1 / 3 : ℝ) 1) ≤ volume ({x} : Set ℝ) :=
    measure_mono Set.inter_subset_left
  have h0 : volume ({x} ∩ Set.Icc (1 / 3 : ℝ) 1) = 0 := by
    simp at hle
    exact le_antisymm hle (zero_le _)
  rw [h0, mul_zero]

theorem epistemicMu0_noAtoms : NoAtoms epistemicMu0 :=
  ⟨epistemicMu0_singleton⟩

theorem epistemicMu1_noAtoms : NoAtoms epistemicMu1 :=
  ⟨epistemicMu1_singleton⟩

theorem epistemicMu0_ac_unitInterval : epistemicMu0 ≪ unitIntervalMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hunit => ?_
  unfold unitIntervalMeasure at hunit
  rw [Measure.restrict_apply hs] at hunit
  have hsub : s ∩ Set.Icc (0 : ℝ) (2 / 3) ⊆ s ∩ Set.Icc (0 : ℝ) 1 :=
    Set.inter_subset_inter_right s fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have h0 : volume (s ∩ Set.Icc (0 : ℝ) (2 / 3)) = 0 := measure_mono_null hsub hunit
  unfold epistemicMu0
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, h0, mul_zero]

theorem epistemicMu1_ac_unitInterval : epistemicMu1 ≪ unitIntervalMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hunit => ?_
  unfold unitIntervalMeasure at hunit
  rw [Measure.restrict_apply hs] at hunit
  have hsub : s ∩ Set.Icc (1 / 3 : ℝ) 1 ⊆ s ∩ Set.Icc (0 : ℝ) 1 :=
    Set.inter_subset_inter_right s fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have h0 : volume (s ∩ Set.Icc (1 / 3 : ℝ) 1) = 0 := measure_mono_null hsub hunit
  unfold epistemicMu1
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, h0, mul_zero]

/-- Single-copy Pauli-`Z` response kernel on `Fin 1 → ℝ`: `true` on `λ ≤ 2/3`, `false` on `2/3 < λ`. -/
def epistemicRespZ (out : Bool) (ω : Fin 1 → ℝ) : ℝ :=
  if out then (if ω 0 ≤ 2 / 3 then 1 else 0) else (if 2 / 3 < ω 0 then 1 else 0)

/-- Single-copy Pauli-`X` response kernel on `Fin 1 → ℝ`: `true` on `1/3 ≤ λ`, `false` on `λ < 1/3`. -/
def epistemicRespX (out : Bool) (ω : Fin 1 → ℝ) : ℝ :=
  if out then (if 1 / 3 ≤ ω 0 then 1 else 0) else (if ω 0 < 1 / 3 then 1 else 0)

theorem epistemicRespZ_measurable (out : Bool) : Measurable (epistemicRespZ out) := by
  cases out
  · simpa [epistemicRespZ] using
      Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
        measurable_const measurable_const
  · simpa [epistemicRespZ] using
      Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
        measurable_const measurable_const

theorem epistemicRespX_measurable (out : Bool) : Measurable (epistemicRespX out) := by
  cases out
  · simpa [epistemicRespX] using
      Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
        measurable_const measurable_const
  · simpa [epistemicRespX] using
      Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
        measurable_const measurable_const

/-- Atomless continuous single-copy (`n = 1`) `ψ`-epistemic model for Pauli-`Z`. -/
noncomputable def epistemicZModel : MeasureOnticModel ℝ 1 Bool where
  μ₀ := epistemicMu0
  μ₁ := epistemicMu1
  μ₀_prob := epistemicMu0_isProbability
  μ₁_prob := epistemicMu1_isProbability
  ξ := epistemicRespZ
  ξ_measurable := epistemicRespZ_measurable
  ξ_nonneg out ω := by
    cases out <;> dsimp [epistemicRespZ] <;> split_ifs <;> norm_num
  ξ_sum_one ω := by
    rw [Fintype.sum_bool]
    dsimp [epistemicRespZ]
    by_cases h : ω 0 ≤ 2 / 3
    · have hnot : ¬ (2 / 3 < ω 0) := not_lt.mpr h
      simp [h, hnot]
    · have hgt : 2 / 3 < ω 0 := lt_of_not_ge h
      simp [h, hgt]

/-- Atomless continuous single-copy (`n = 1`) `ψ`-epistemic model for Pauli-`X`. -/
noncomputable def epistemicXModel : MeasureOnticModel ℝ 1 Bool where
  μ₀ := epistemicMu0
  μ₁ := epistemicMu1
  μ₀_prob := epistemicMu0_isProbability
  μ₁_prob := epistemicMu1_isProbability
  ξ := epistemicRespX
  ξ_measurable := epistemicRespX_measurable
  ξ_nonneg out ω := by
    cases out <;> dsimp [epistemicRespX] <;> split_ifs <;> norm_num
  ξ_sum_one ω := by
    rw [Fintype.sum_bool]
    dsimp [epistemicRespX]
    by_cases h : 1 / 3 ≤ ω 0
    · have hnot : ¬ (ω 0 < 1 / 3) := not_lt.mpr h
      simp [h, hnot]
    · have hlt : ω 0 < 1 / 3 := lt_of_not_ge h
      simp [h, hlt]

theorem integral_ite_one_zero_restrict (I A : Set ℝ) (hA : MeasurableSet A) :
    ∫ x, (if x ∈ A then (1 : ℝ) else 0) ∂(Measure.restrict volume I) = (volume (A ∩ I)).toReal := by
  change ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂(Measure.restrict volume I) = _
  rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply hA]

/-- Exact continuous overlap integral `∫⁻ x, min (rnDeriv μ₀ ν x) (rnDeriv μ₁ ν x) ∂ν = 1 / 2`
for any finite dominating measure `ν` (e.g. `unitIntervalMeasure` or `epistemicMu0 + epistemicMu1`). -/
theorem epistemic_rnDeriv_overlap_eq_half (ν : Measure ℝ) [IsFiniteMeasure ν]
    (h0 : epistemicMu0 ≪ ν) (h1 : epistemicMu1 ≪ ν) :
    ∫⁻ x, min (epistemicMu0.rnDeriv ν x) (epistemicMu1.rnDeriv ν x) ∂ν =
      ENNReal.ofReal (1 / 2) := by
  let f₀ : ℝ → ℝ≥0∞ := epistemicMu0.rnDeriv ν
  let f₁ : ℝ → ℝ≥0∞ := epistemicMu1.rnDeriv ν
  let ov : Measure ℝ := ν.withDensity (fun x => min (f₀ x) (f₁ x))
  have hf₀ : Measurable f₀ := Measure.measurable_rnDeriv epistemicMu0 ν
  have hf₁ : Measurable f₁ := Measure.measurable_rnDeriv epistemicMu1 ν
  have hwd₀ : ν.withDensity f₀ = epistemicMu0 := Measure.withDensity_rnDeriv_eq epistemicMu0 ν h0
  have hwd₁ : ν.withDensity f₁ = epistemicMu1 := Measure.withDensity_rnDeriv_eq epistemicMu1 ν h1
  have hov_univ : ov Set.univ = ∫⁻ x, min (f₀ x) (f₁ x) ∂ν := by
    rw [withDensity_apply _ MeasurableSet.univ]
    simp
  let I : Set ℝ := Set.Icc (1 / 3 : ℝ) (2 / 3)
  have hI_meas : MeasurableSet I := measurableSet_Icc
  let A : Set ℝ := I ∩ {x : ℝ | f₀ x ≤ f₁ x}
  let B : Set ℝ := I ∩ {x : ℝ | f₁ x < f₀ x}
  have hA_meas : MeasurableSet A := hI_meas.inter (measurableSet_le hf₀ hf₁)
  have hB_meas : MeasurableSet B := hI_meas.inter (measurableSet_lt hf₁ hf₀)
  have hDisj : Disjoint A B :=
    Set.disjoint_left.mpr fun x hxA hxB => not_lt.mpr hxA.2 hxB.2
  have hUnion : A ∪ B = I := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, A, B]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hxI
      rcases le_or_gt (f₀ x) (f₁ x) with hle | hlt
      · exact Or.inl ⟨hxI, hle⟩
      · exact Or.inr ⟨hxI, hlt⟩
  have hAI₀ : A ∩ Set.Icc (0 : ℝ) (2 / 3) = A := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, A, I]
    constructor
    · intro h; exact h.1
    · intro hx; exact ⟨hx, by linarith [hx.1.1], hx.1.2⟩
  have hBI₁ : B ∩ Set.Icc (1 / 3 : ℝ) 1 = B := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, B, I]
    constructor
    · intro h; exact h.1
    · intro hx; exact ⟨hx, hx.1.1, by linarith [hx.1.2]⟩
  have hovA : ENNReal.ofReal (3 / 2) * volume A ≤ ov A := by
    have h1_le : (ν.withDensity f₀) A ≤ ov A := by
      rw [withDensity_apply _ hA_meas, withDensity_apply _ hA_meas]
      exact setLIntegral_mono_ae' hA_meas
        (Filter.Eventually.of_forall fun x hx => le_min le_rfl hx.2)
    rw [hwd₀] at h1_le
    calc
      ENNReal.ofReal (3 / 2) * volume A
          = ENNReal.ofReal (3 / 2) * volume (A ∩ Set.Icc (0 : ℝ) (2 / 3)) := by rw [hAI₀]
      _ = epistemicMu0 A := by
          unfold epistemicMu0
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA_meas]
      _ ≤ ov A := h1_le
  have hovB : ENNReal.ofReal (3 / 2) * volume B ≤ ov B := by
    have h1_le : (ν.withDensity f₁) B ≤ ov B := by
      rw [withDensity_apply _ hB_meas, withDensity_apply _ hB_meas]
      exact setLIntegral_mono_ae' hB_meas
        (Filter.Eventually.of_forall fun x hx => le_min hx.2.le le_rfl)
    rw [hwd₁] at h1_le
    calc
      ENNReal.ofReal (3 / 2) * volume B
          = ENNReal.ofReal (3 / 2) * volume (B ∩ Set.Icc (1 / 3 : ℝ) 1) := by rw [hBI₁]
      _ = epistemicMu1 B := by
          unfold epistemicMu1
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB_meas]
      _ ≤ ov B := h1_le
  have hlower : ENNReal.ofReal (1 / 2) ≤ ov Set.univ := by
    have hI_val : ENNReal.ofReal (3 / 2) * volume I = ENNReal.ofReal (1 / 2) := by
      dsimp [I]
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    calc
      ENNReal.ofReal (1 / 2) = ENNReal.ofReal (3 / 2) * volume I := hI_val.symm
      _ = ENNReal.ofReal (3 / 2) * volume (A ∪ B) := by rw [hUnion]
      _ = ENNReal.ofReal (3 / 2) * (volume A + volume B) := by
        rw [measure_union hDisj hB_meas]
      _ = ENNReal.ofReal (3 / 2) * volume A + ENNReal.ofReal (3 / 2) * volume B := mul_add _ _ _
      _ ≤ ov A + ov B := add_le_add hovA hovB
      _ = ov (A ∪ B) := (measure_union hDisj hB_meas).symm
      _ = ov I := by rw [hUnion]
      _ ≤ ov Set.univ := measure_mono (Set.subset_univ I)
  have hIio_empty : Set.Iio (1 / 3 : ℝ) ∩ Set.Icc (1 / 3 : ℝ) 1 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hlt hx
    linarith [hx.1]
  have hIoi_empty : Set.Ioi (2 / 3 : ℝ) ∩ Set.Icc (0 : ℝ) (2 / 3) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hgt hx
    linarith [hx.2]
  have hI_inter : I ∩ Set.Icc (0 : ℝ) (2 / 3) = I := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, I]
    constructor
    · intro h; exact h.1
    · intro hx; exact ⟨hx, by linarith [hx.1], hx.2⟩
  have hov_Iio : ov (Set.Iio (1 / 3 : ℝ)) = 0 := by
    apply le_antisymm _ (zero_le _)
    calc
      ov (Set.Iio (1 / 3 : ℝ))
          = ∫⁻ x in Set.Iio (1 / 3 : ℝ), min (f₀ x) (f₁ x) ∂ν :=
            withDensity_apply _ measurableSet_Iio
      _ ≤ ∫⁻ x in Set.Iio (1 / 3 : ℝ), f₁ x ∂ν :=
          setLIntegral_mono_ae' measurableSet_Iio
            (Filter.Eventually.of_forall fun _ _ => min_le_right _ _)
      _ = epistemicMu1 (Set.Iio (1 / 3 : ℝ)) := by
          rw [← withDensity_apply _ measurableSet_Iio, hwd₁]
      _ = 0 := by
          unfold epistemicMu1
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio, hIio_empty,
            measure_empty, mul_zero]
  have hov_Ioi : ov (Set.Ioi (2 / 3 : ℝ)) = 0 := by
    apply le_antisymm _ (zero_le _)
    calc
      ov (Set.Ioi (2 / 3 : ℝ))
          = ∫⁻ x in Set.Ioi (2 / 3 : ℝ), min (f₀ x) (f₁ x) ∂ν :=
            withDensity_apply _ measurableSet_Ioi
      _ ≤ ∫⁻ x in Set.Ioi (2 / 3 : ℝ), f₀ x ∂ν :=
          setLIntegral_mono_ae' measurableSet_Ioi
            (Filter.Eventually.of_forall fun _ _ => min_le_left _ _)
      _ = epistemicMu0 (Set.Ioi (2 / 3 : ℝ)) := by
          rw [← withDensity_apply _ measurableSet_Ioi, hwd₀]
      _ = 0 := by
          unfold epistemicMu0
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi, hIoi_empty,
            measure_empty, mul_zero]
  have hov_I : ov I ≤ ENNReal.ofReal (1 / 2) := by
    calc
      ov I = ∫⁻ x in I, min (f₀ x) (f₁ x) ∂ν := withDensity_apply _ hI_meas
      _ ≤ ∫⁻ x in I, f₀ x ∂ν :=
          setLIntegral_mono_ae' hI_meas
            (Filter.Eventually.of_forall fun _ _ => min_le_left _ _)
      _ = epistemicMu0 I := by rw [← withDensity_apply _ hI_meas, hwd₀]
      _ = ENNReal.ofReal (1 / 2) := by
          unfold epistemicMu0
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hI_meas, hI_inter]
          dsimp [I]
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hPart1 : Set.Iio (1 / 3 : ℝ) ∪ I = Set.Iic (2 / 3 : ℝ) := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Iic, I]
    constructor
    · rintro (h | h); exact by linarith; exact h.2
    · intro hx
      rcases lt_or_ge x (1 / 3) with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr ⟨hge, hx⟩
  have hPart2 : Set.Iic (2 / 3 : ℝ) ∪ Set.Ioi (2 / 3 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt x (2 / 3)
  have hDisj1 : Disjoint (Set.Iio (1 / 3 : ℝ)) I :=
    Set.disjoint_left.mpr fun x hlt hx => not_le.mpr hlt hx.1
  have hDisj2 : Disjoint (Set.Iic (2 / 3 : ℝ)) (Set.Ioi (2 / 3 : ℝ)) :=
    Set.disjoint_left.mpr fun x hle hgt => not_le.mpr hgt hle
  have hupper : ov Set.univ ≤ ENNReal.ofReal (1 / 2) := by
    rw [← hPart2, measure_union hDisj2 measurableSet_Ioi, ← hPart1,
      measure_union hDisj1 hI_meas, hov_Iio, hov_Ioi, zero_add, add_zero]
    exact hov_I
  rw [← hov_univ]
  exact le_antisymm hupper hlower

/-- **Sharp Continuous Boundary Wall (`single_copy_continuous_epistemic_overlap_possible`):**
At `n = 1` copy on `[0, 1]` with atomless Lebesgue measures (`epistemicMu0`, `epistemicMu1`),
there is a continuous `ψ`-epistemic model with strictly positive overlap `1 / 2 > 0`
(so `¬ (epistemicMu0 ⟂ₘ epistemicMu1)`) that reproduces the exact single-copy Pauli-`Z` and
Pauli-`X` Born probabilities of both `|0⟩` and `|+⟩`. -/
theorem single_copy_continuous_epistemic_overlap_possible :
    (¬ (epistemicMu0 ⟂ₘ epistemicMu1) ∧
      ∫⁻ x, min (epistemicMu0.rnDeriv unitIntervalMeasure x)
        (epistemicMu1.rnDeriv unitIntervalMeasure x) ∂unitIntervalMeasure = ENNReal.ofReal (1 / 2)) ∧
    epistemicZModel.ReproducesBorn (fun b x =>
      (pauliZProj b * (pbrTwoCopyInputState (x 0)).mat).trace.re) ∧
    epistemicXModel.ReproducesBorn (fun b x =>
      (pauliXProj b * (pbrTwoCopyInputState (x 0)).mat).trace.re) := by
  haveI : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProbability
  have hov :
      ∫⁻ x, min (epistemicMu0.rnDeriv unitIntervalMeasure x)
        (epistemicMu1.rnDeriv unitIntervalMeasure x) ∂unitIntervalMeasure = ENNReal.ofReal (1 / 2) :=
    epistemic_rnDeriv_overlap_eq_half unitIntervalMeasure
      epistemicMu0_ac_unitInterval epistemicMu1_ac_unitInterval
  have hnotSing : ¬ (epistemicMu0 ⟂ₘ epistemicMu1) := by
    intro hSing
    haveI : IsProbabilityMeasure epistemicMu0 := epistemicMu0_isProbability
    haveI : IsProbabilityMeasure epistemicMu1 := epistemicMu1_isProbability
    have h0 := measure_rnDeriv_overlap_zero_of_mutuallySingular epistemicMu0 epistemicMu1
      unitIntervalMeasure hSing epistemicMu0_ac_unitInterval epistemicMu1_ac_unitInterval
    rw [hov] at h0
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h0
  have hrepZ : epistemicZModel.ReproducesBorn (fun b x =>
      (pauliZProj b * (pbrTwoCopyInputState (x 0)).mat).trace.re) := by
    intro b x
    have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
    rw [hx]
    haveI : IsProbabilityMeasure (epistemicZModel.prepMeasure (x 0)) :=
      epistemicZModel.prepMeasure_isProbability (x 0)
    let g1d : ℝ → ℝ := fun y =>
      if b then (if y ≤ 2 / 3 then 1 else 0) else (if 2 / 3 < y then 1 else 0)
    have hg1d_meas : Measurable g1d := by
      cases b
      · simpa [g1d] using
          Measurable.ite (measurableSet_lt measurable_const measurable_id)
            measurable_const measurable_const
      · simpa [g1d] using
          Measurable.ite (measurableSet_le measurable_id measurable_const)
            measurable_const measurable_const
    have heval : ∫ ω, epistemicZModel.ξ b ω ∂(epistemicZModel.prodMeasure (fun _ => x 0)) =
        ∫ y, g1d y ∂(epistemicZModel.prepMeasure (x 0)) := by
      change ∫ ω, g1d (ω 0) ∂(Measure.pi fun _ : Fin 1 => epistemicZModel.prepMeasure (x 0)) = _
      exact MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin 1 => epistemicZModel.prepMeasure (x 0)) (i := 0)
        hg1d_meas.aestronglyMeasurable
    rw [heval]
    generalize hx0 : x 0 = a
    cases b <;> fin_cases a
    · simp only [MeasureOnticModel.prepMeasure_zero]
      change ∫ y, (if y ∈ Set.Ioi (2 / 3 : ℝ) then (1 : ℝ) else 0) ∂epistemicMu0 = _
      unfold epistemicMu0
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
        integral_ite_one_zero_restrict _ _ measurableSet_Ioi]
      have hInt : Set.Ioi (2 / 3 : ℝ) ∩ Set.Icc (0 : ℝ) (2 / 3) = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false, not_and]; intro hy1 hy2; linarith [hy2.2]
      rw [hInt, measure_empty, ENNReal.toReal_zero, mul_zero]
      simp [pauliZProj, pbrTwoCopyInputState, ket0State_mat_eq, projZ1, projZ0, Matrix.trace,
        Fin.sum_univ_two]
      try norm_num
    · simp only [MeasureOnticModel.prepMeasure_one]
      change ∫ y, (if y ∈ Set.Ioi (2 / 3 : ℝ) then (1 : ℝ) else 0) ∂epistemicMu1 = _
      unfold epistemicMu1
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
        integral_ite_one_zero_restrict _ _ measurableSet_Ioi]
      have hInt : Set.Ioi (2 / 3 : ℝ) ∩ Set.Icc (1 / 3 : ℝ) 1 = Set.Ioc (2 / 3 : ℝ) 1 := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        constructor
        · intro h; exact ⟨h.1, h.2.2⟩
        · intro h; exact ⟨h.1, by linarith [h.1], h.2⟩
      rw [hInt, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
      simp [pauliZProj, pbrTwoCopyInputState, plusState_mat_eq, projZ1, projXPlus, Matrix.trace,
        Fin.sum_univ_two]
      try norm_num
    · simp only [MeasureOnticModel.prepMeasure_zero]
      change ∫ y, (if y ∈ Set.Iic (2 / 3 : ℝ) then (1 : ℝ) else 0) ∂epistemicMu0 = _
      unfold epistemicMu0
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
        integral_ite_one_zero_restrict _ _ measurableSet_Iic]
      have hInt : Set.Iic (2 / 3 : ℝ) ∩ Set.Icc (0 : ℝ) (2 / 3) = Set.Icc (0 : ℝ) (2 / 3) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨h.2, h⟩
      rw [hInt, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      simp [pauliZProj, pbrTwoCopyInputState, ket0State_mat_eq, projZ0, Matrix.trace,
        Fin.sum_univ_two]
      try norm_num
    · simp only [MeasureOnticModel.prepMeasure_one]
      change ∫ y, (if y ∈ Set.Iic (2 / 3 : ℝ) then (1 : ℝ) else 0) ∂epistemicMu1 = _
      unfold epistemicMu1
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
        integral_ite_one_zero_restrict _ _ measurableSet_Iic]
      have hInt : Set.Iic (2 / 3 : ℝ) ∩ Set.Icc (1 / 3 : ℝ) 1 = Set.Icc (1 / 3 : ℝ) (2 / 3) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · intro h; exact ⟨h.2.1, h.1⟩
        · intro h; exact ⟨h.2, h.1, by linarith [h.2]⟩
      rw [hInt, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      simp [pauliZProj, pbrTwoCopyInputState, plusState_mat_eq, projZ0, projXPlus, Matrix.trace,
        Fin.sum_univ_two]
      try norm_num
  have hrepX : epistemicXModel.ReproducesBorn (fun b x =>
      (pauliXProj b * (pbrTwoCopyInputState (x 0)).mat).trace.re) := by
    intro b x
    have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
    rw [hx]
    haveI : IsProbabilityMeasure (epistemicXModel.prepMeasure (x 0)) :=
      epistemicXModel.prepMeasure_isProbability (x 0)
    let g1d : ℝ → ℝ := fun y =>
      if b then (if 1 / 3 ≤ y then 1 else 0) else (if y < 1 / 3 then 1 else 0)
    have hg1d_meas : Measurable g1d := by
      cases b
      · simpa [g1d] using
          Measurable.ite (measurableSet_lt measurable_id measurable_const)
            measurable_const measurable_const
      · simpa [g1d] using
          Measurable.ite (measurableSet_le measurable_const measurable_id)
            measurable_const measurable_const
    have heval : ∫ ω, epistemicXModel.ξ b ω ∂(epistemicXModel.prodMeasure (fun _ => x 0)) =
        ∫ y, g1d y ∂(epistemicXModel.prepMeasure (x 0)) := by
      change ∫ ω, g1d (ω 0) ∂(Measure.pi fun _ : Fin 1 => epistemicXModel.prepMeasure (x 0)) = _
      exact MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin 1 => epistemicXModel.prepMeasure (x 0)) (i := 0)
        hg1d_meas.aestronglyMeasurable
    rw [heval]
    generalize hx0 : x 0 = a
    cases b <;> fin_cases a
    · simp only [MeasureOnticModel.prepMeasure_zero]
      change ∫ y, (if y ∈ Set.Iio (1 / 3 : ℝ) then (1 : ℝ) else 0) ∂epistemicMu0 = _
      unfold epistemicMu0
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
        integral_ite_one_zero_restrict _ _ measurableSet_Iio]
      have hInt : Set.Iio (1 / 3 : ℝ) ∩ Set.Icc (0 : ℝ) (2 / 3) = Set.Ico (0 : ℝ) (1 / 3) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        constructor
        · intro h; exact ⟨h.2.1, h.1⟩
        · intro h; exact ⟨h.2, h.1, by linarith [h.2]⟩
      rw [hInt, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
      simp [pauliXProj, pbrTwoCopyInputState, ket0State_mat_eq, projXMinus, projZ0, Matrix.trace,
        Fin.sum_univ_two]
      try norm_num
    · simp only [MeasureOnticModel.prepMeasure_one]
      change ∫ y, (if y ∈ Set.Iio (1 / 3 : ℝ) then (1 : ℝ) else 0) ∂epistemicMu1 = _
      unfold epistemicMu1
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
        integral_ite_one_zero_restrict _ _ measurableSet_Iio]
      have hInt : Set.Iio (1 / 3 : ℝ) ∩ Set.Icc (1 / 3 : ℝ) 1 = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false, not_and]; intro hy1 hy2; linarith [hy2.1]
      rw [hInt, measure_empty, ENNReal.toReal_zero, mul_zero]
      simp [pauliXProj, pbrTwoCopyInputState, plusState_mat_eq, projXMinus, projXPlus, Matrix.trace,
        Fin.sum_univ_two]
      try norm_num
    · simp only [MeasureOnticModel.prepMeasure_zero]
      change ∫ y, (if y ∈ Set.Ici (1 / 3 : ℝ) then (1 : ℝ) else 0) ∂epistemicMu0 = _
      unfold epistemicMu0
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
        integral_ite_one_zero_restrict _ _ measurableSet_Ici]
      have hInt : Set.Ici (1 / 3 : ℝ) ∩ Set.Icc (0 : ℝ) (2 / 3) = Set.Icc (1 / 3 : ℝ) (2 / 3) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
        constructor
        · intro h; exact ⟨h.1, h.2.2⟩
        · intro h; exact ⟨h.1, by linarith [h.1], h.2⟩
      rw [hInt, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      simp [pauliXProj, pbrTwoCopyInputState, ket0State_mat_eq, projXPlus, projZ0, Matrix.trace,
        Fin.sum_univ_two]
      try norm_num
    · simp only [MeasureOnticModel.prepMeasure_one]
      change ∫ y, (if y ∈ Set.Ici (1 / 3 : ℝ) then (1 : ℝ) else 0) ∂epistemicMu1 = _
      unfold epistemicMu1
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
        integral_ite_one_zero_restrict _ _ measurableSet_Ici]
      have hInt : Set.Ici (1 / 3 : ℝ) ∩ Set.Icc (1 / 3 : ℝ) 1 = Set.Icc (1 / 3 : ℝ) 1 := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨h.1, h⟩
      rw [hInt, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      simp [pauliXProj, pbrTwoCopyInputState, plusState_mat_eq, projXPlus, Matrix.trace,
        Fin.sum_univ_two]
      try norm_num
  exact ⟨⟨hnotSing, hov⟩, hrepZ, hrepX⟩

/-! ## Section 4: Non-Vacuity Witness (`Measure.dirac` Deterministic `ψ`-Ontic Model) -/

/-- Explicit deterministic `ψ`-ontic `MeasureOnticModel` over `Bool` (`μ₀ = δ_false`, `μ₁ = δ_true`),
proving non-vacuity of `MeasureOnticModel.ReproducesBorn` for any complete orthogonal projection
family `P` on `Fin n → Bool`. -/
noncomputable def deterministicMeasurePBRModel (t : ℝ) (n : ℕ)
    (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hP : IsOrthoProjFamily P) :
    MeasureOnticModel Bool n (Fin n → Bool) where
  μ₀ := Measure.dirac false
  μ₁ := Measure.dirac true
  μ₀_prob := inferInstance
  μ₁_prob := inferInstance
  ξ k ω :=
    (P k * (DensityState.pure (pbrProdKet t ω) (pbrProdKet_norm t ω)).mat).trace.re
  ξ_measurable k := measurable_of_finite _
  ξ_nonneg k ω := by
    rw [Matrix.trace_mul_comm]
    exact (DensityState.pure _ _).psd.trace_mul_nonneg (isPosSemidef_of_starProjection (hP.1 k))
  ξ_sum_one ω := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hP.2.1, Matrix.one_mul]
    exact (DensityState.pure _ _).trace_re

theorem measure_pi_dirac_bool {n : ℕ} (b : Fin n → Bool) :
    Measure.pi (fun i : Fin n => Measure.dirac (b i)) = Measure.dirac b := by
  symm
  apply Measure.pi_eq
  intro s _
  rw [Measure.dirac_apply' b MeasurableSet.of_discrete]
  by_cases hb : b ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hb, Pi.one_apply]
    have hmem : ∀ i : Fin n, b i ∈ s i := fun i => hb i (Set.mem_univ i)
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rw [Measure.dirac_apply' (b i) MeasurableSet.of_discrete, Set.indicator_of_mem (hmem i),
      Pi.one_apply]
  · rw [Set.indicator_of_notMem hb]
    have hex : ∃ i : Fin n, b i ∉ s i := by
      by_contra hall
      push Not at hall
      exact hb fun i _ => hall i
    obtain ⟨i₀, hi₀⟩ := hex
    refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
    rw [Measure.dirac_apply' (b i₀) MeasurableSet.of_discrete, Set.indicator_of_notMem hi₀]

theorem deterministicMeasurePBRModel_reproducesBorn (t : ℝ) (n : ℕ)
    (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hP : IsOrthoProjFamily P) :
    (deterministicMeasurePBRModel t n P hP).ReproducesBorn (fun k x =>
      (P k * (DensityState.pure (pbrProdKet t (fun i => decide (x i = 1)))
        (pbrProdKet_norm t _)).mat).trace.re) := by
  intro k x
  let bx : Fin n → Bool := fun i => decide (x i = 1)
  have hprod : (deterministicMeasurePBRModel t n P hP).prodMeasure x = Measure.dirac bx := by
    unfold MeasureOnticModel.prodMeasure
    have hcomp : (fun i : Fin n => (deterministicMeasurePBRModel t n P hP).prepMeasure (x i)) =
        fun i : Fin n => Measure.dirac (bx i) := by
      funext i
      generalize hx : x i = a
      fin_cases a
      · simp [MeasureOnticModel.prepMeasure, deterministicMeasurePBRModel, bx]
      · simp [MeasureOnticModel.prepMeasure, deterministicMeasurePBRModel, bx]
    rw [hcomp]
    exact measure_pi_dirac_bool bx
  rw [hprod, integral_dirac]
  rfl

end QuantumDeepFoundations
