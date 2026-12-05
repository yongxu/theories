import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic
import OperationalSpace.Base
import OperationalSpace.InfiniteDim
import OperationalSpace.SimplexBase

/-!
# Infinite-Dimensional Operational Base-Norm Spaces: Signed Measures & `C*`-Algebras

Pillar A of `InfiniteDimOperational` (Row `WF0` / Frontier H1). Extends `OperationalSpace.Base`
and `OperationalSpace.InfiniteDim` from finite simplices and `ℓ¹(ℕ)` to two full infinite-dimensional
operational state-space families:

1. **Normed Base-Norm Spaces (`NormedBaseSpace`):**
   Bundles an `OperationalSpace.BaseNormSpace V` with an ambient `[SeminormedAddCommGroup V]`
   satisfying `∀ x, ‖x‖ ≤ base.baseSeminorm x`, yielding automatic separation whenever `V` is normed.
2. **Signed Measures on Arbitrary `[MeasurableSpace α] [Nonempty α]`:**
   - `signedMeasureBaseNormSpace`: positive cone `0 ≤ s` and total-mass trace `s Set.univ`.
   - `signedMeasure_baseSeminorm_eq_totalVariation`: exact identity
     `baseSeminorm s = s.totalVariation.real Set.univ` via Jordan/Hahn decomposition.
   - `kernelAct`: pushforward of signed measures along any finite/Markov kernel via Jordan
     decomposition, proved linear, split-independent, cone-preserving, and trace-preserving.
   - `signedMeasure_markovKernel_tv_dpi`: total-variation Data Processing Inequality derived
     directly from `OperationalSpace.InfiniteDim.general_baseSeminorm_dpi`.
   - `signedMeasure_finite_simplex_recovery`: on `[Fintype α] [DiscreteMeasurableSpace α]`,
     recovers `OperationalSpace.SimplexBase.classicalBaseNormSpace` and `∑ a, |f a|`.
3. **Hermitian Functional Span of Any Unital `C*`-Algebra (`CStarHermSpan A`):**
   - Spectral order `IsCStarNonneg` / `IsCStarLE` from `CStarAlgebra.spectralOrder` and
     `CStarAlgebra.spectralOrderedRing`.
   - Cauchy–Schwarz (`positive_functional_cauchy_schwarz`) and exact norm identity
     `positive_functional_norm_eq_apply_one` (`‖ω‖ = (ω 1).re`) via
     `CStarAlgebra.star_mul_le_algebraMap_norm_sq`.
   - `cstar_norm_le_baseSeminorm` (`NormedBaseSpace (CStarHermSpan A)`), automatic separation,
     and unital positive map pullback DPI `cstar_unital_positive_baseDist_dpi` (explicitly
     instantiated on `B(ℓ²(ℕ, ℂ))`).
   - **Halved Effect Bound (`cstar_effect_diff_le_baseDist`):** for `0 ≤ E ≤ 1` and equal-trace
     functionals `ρ, σ` (in particular normalized states), `‖ρ.1 E - σ.1 E‖ ≤ baseDist ρ σ`
     (factor `1`, not `2`).

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, and depend only on Lean's three
standard axioms via Mathlib.
-/

namespace InfiniteDimOperational

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory OperationalSpace OperationalSpace.InfiniteDim
  OperationalSpace.SimplexBase

universe u v

/-! ## Section 1: Normed Base-Norm Spaces -/

/-- A `BaseNormSpace V` equipped with a compatible ambient seminorm bounded above by
`baseSeminorm`. When `V` is a `NormedAddCommGroup`, this immediately yields separation. -/
structure NormedBaseSpace (V : Type u) [SeminormedAddCommGroup V] [Module ℝ V] where
  base : BaseNormSpace V
  norm_le_baseSeminorm : ∀ x : V, ‖x‖ ≤ base.baseSeminorm x

/-- Every `NormedBaseSpace` over a `NormedAddCommGroup` is separated in `baseSeminorm`. -/
theorem NormedBaseSpace.isSeparated {V : Type u} [NormedAddCommGroup V] [Module ℝ V]
    (N : NormedBaseSpace V) : N.base.IsSeparated := by
  intro x hx
  have hle : ‖x‖ ≤ 0 := hx ▸ N.norm_le_baseSeminorm x
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg x))

/-! ## Section 2: Signed Measures as an Operational Base-Norm Space -/

/-- Total-mass linear trace functional `s ↦ s Set.univ` on `SignedMeasure α`. -/
def signedMeasureTrace (α : Type u) [MeasurableSpace α] : SignedMeasure α →ₗ[ℝ] ℝ where
  toFun s := s Set.univ
  map_add' s t := VectorMeasure.add_apply s t Set.univ
  map_smul' c s := by
    simp only [VectorMeasure.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem signedMeasureTrace_apply {α : Type u} [MeasurableSpace α] (s : SignedMeasure α) :
    signedMeasureTrace α s = s Set.univ :=
  rfl

/-- Operational `BaseNormSpace` on `SignedMeasure α` for any nonempty measurable space
`[MeasurableSpace α] [Nonempty α]`, with cone `0 ≤ s` and trace `s Set.univ`. -/
noncomputable def signedMeasureBaseNormSpace (α : Type u) [MeasurableSpace α] [Nonempty α] :
    BaseNormSpace (SignedMeasure α) where
  cone s := (0 : SignedMeasure α) ≤ s
  cone_zero := le_rfl
  cone_add {s t} hs ht := by
    intro i hi
    rw [VectorMeasure.zero_apply, VectorMeasure.add_apply]
    exact add_nonneg (hs i hi) (ht i hi)
  cone_smul {c s} hc hs := by
    intro i hi
    rw [VectorMeasure.zero_apply, VectorMeasure.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hs i hi)
  generating s := by
    refine ⟨s.toJordanDecomposition.posPart.toSignedMeasure,
      s.toJordanDecomposition.negPart.toSignedMeasure,
      Measure.zero_le_toSignedMeasure _,
      Measure.zero_le_toSignedMeasure _, ?_⟩
    exact (SignedMeasure.toSignedMeasure_toJordanDecomposition s).symm
  trace := signedMeasureTrace α
  trace_nonneg {s} hs := by
    simpa only [signedMeasureTrace_apply, VectorMeasure.zero_apply] using
      hs Set.univ MeasurableSet.univ

/-- Any probability measure yields a normalized state in `signedMeasureBaseNormSpace α`. -/
noncomputable def probabilityMeasureToState {α : Type u} [MeasurableSpace α] [Nonempty α]
    (μ : Measure α) [IsProbabilityMeasure μ] : State (signedMeasureBaseNormSpace α) where
  val := μ.toSignedMeasure
  pos := Measure.zero_le_toSignedMeasure μ
  unit_one := by
    change μ.toSignedMeasure Set.univ = 1
    rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ]

/-- Nonemptiness of `α` guarantees that the state space of `signedMeasureBaseNormSpace α` is
inhabited via a Dirac point-mass state. -/
noncomputable def signedMeasureDiracState (α : Type u) [MeasurableSpace α] [Nonempty α] :
    State (signedMeasureBaseNormSpace α) :=
  probabilityMeasureToState (Measure.dirac (Classical.arbitrary α))

/-- **Exact Total-Variation Identity (`signedMeasure_baseSeminorm_eq_totalVariation`):**
On `signedMeasureBaseNormSpace α`, the intrinsic split base seminorm equals the total variation
`s.totalVariation.real Set.univ`. -/
theorem signedMeasure_baseSeminorm_eq_totalVariation {α : Type u} [MeasurableSpace α] [Nonempty α]
    (s : SignedMeasure α) :
    (signedMeasureBaseNormSpace α).baseSeminorm s = s.totalVariation.real Set.univ := by
  apply le_antisymm
  · have hle := (signedMeasureBaseNormSpace α).baseSeminorm_le_of_split
      (Measure.zero_le_toSignedMeasure s.toJordanDecomposition.posPart)
      (Measure.zero_le_toSignedMeasure s.toJordanDecomposition.negPart)
      (SignedMeasure.toSignedMeasure_toJordanDecomposition s).symm
    have hsum :
        (signedMeasureBaseNormSpace α).trace s.toJordanDecomposition.posPart.toSignedMeasure +
          (signedMeasureBaseNormSpace α).trace s.toJordanDecomposition.negPart.toSignedMeasure =
        s.totalVariation.real Set.univ := by
      change s.toJordanDecomposition.posPart.toSignedMeasure Set.univ +
          s.toJordanDecomposition.negPart.toSignedMeasure Set.univ =
        (s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart).real Set.univ
      rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
        Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
        measureReal_add_apply]
    rwa [hsum] at hle
  · refine (signedMeasureBaseNormSpace α).le_baseSeminorm fun p q hp hq hEq => ?_
    obtain ⟨A, hA_meas, hA_pos, hA_neg, hpos, hneg⟩ := s.toJordanDecomposition_spec
    have htv : s.totalVariation.real Set.univ = s A + (-s Aᶜ) := by
      unfold SignedMeasure.totalVariation
      rw [measureReal_add_apply, hpos, hneg,
        SignedMeasure.toMeasureOfZeroLE_real_apply s hA_pos hA_meas MeasurableSet.univ,
        SignedMeasure.toMeasureOfLEZero_real_apply s hA_neg hA_meas.compl MeasurableSet.univ,
        Set.inter_univ, Set.inter_univ]
    have hpA : 0 ≤ p A := by
      simpa only [VectorMeasure.zero_apply] using hp A hA_meas
    have hqA : 0 ≤ q A := by
      simpa only [VectorMeasure.zero_apply] using hq A hA_meas
    have hpAc : 0 ≤ p Aᶜ := by
      simpa only [VectorMeasure.zero_apply] using hp Aᶜ hA_meas.compl
    have hqAc : 0 ≤ q Aᶜ := by
      simpa only [VectorMeasure.zero_apply] using hq Aᶜ hA_meas.compl
    have hsA : s A = p A - q A := by
      rw [hEq, VectorMeasure.sub_apply]
    have hsAc : s Aᶜ = p Aᶜ - q Aᶜ := by
      rw [hEq, VectorMeasure.sub_apply]
    have hpUniv : p Set.univ = p A + p Aᶜ := by
      rw [← Set.union_compl_self A,
        VectorMeasure.of_union disjoint_compl_right hA_meas hA_meas.compl]
    have hqUniv : q Set.univ = q A + q Aᶜ := by
      rw [← Set.union_compl_self A,
        VectorMeasure.of_union disjoint_compl_right hA_meas hA_meas.compl]
    change s.totalVariation.real Set.univ ≤ p Set.univ + q Set.univ
    rw [htv, hsA, hsAc, hpUniv, hqUniv]
    linarith

/-- `signedMeasureBaseNormSpace α` is separated: `baseSeminorm s = 0 → s = 0`. -/
theorem signedMeasure_isSeparated (α : Type u) [MeasurableSpace α] [Nonempty α] :
    (signedMeasureBaseNormSpace α).IsSeparated := by
  intro s hs
  rw [signedMeasure_baseSeminorm_eq_totalVariation] at hs
  have hfin : IsFiniteMeasure s.totalVariation :=
    (inferInstance : IsFiniteMeasure (s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart))
  have htv0 : s.totalVariation Set.univ = 0 := by
    rw [measureReal_def] at hs
    rcases (ENNReal.toReal_eq_zero_iff _).mp hs with h0 | htop
    · exact h0
    · exact absurd htop (measure_ne_top s.totalVariation Set.univ)
  refine VectorMeasure.ext fun E hE => ?_
  have hE0 : s.totalVariation E = 0 :=
    le_antisymm ((measure_mono (Set.subset_univ E)).trans (le_of_eq htv0)) zero_le
  rw [SignedMeasure.null_of_totalVariation_zero s hE0, VectorMeasure.zero_apply]

/-- Pushforward of a signed measure along a finite/Markov kernel `κ : Kernel α β`, defined via
the Jordan decomposition of `s`. -/
noncomputable def kernelAct {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] (s : SignedMeasure α) : SignedMeasure β :=
  (κ ∘ₘ s.toJordanDecomposition.posPart).toSignedMeasure -
    (κ ∘ₘ s.toJordanDecomposition.negPart).toSignedMeasure

theorem toSignedMeasure_congr {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) :
    μ.toSignedMeasure = ν.toSignedMeasure := by
  subst h
  rfl

/-- **Split-Independence of `kernelAct`:**
For any finite measures `μ, ν` with `s = μ.toSignedMeasure - ν.toSignedMeasure`,
`kernelAct κ s = (κ ∘ₘ μ).toSignedMeasure - (κ ∘ₘ ν).toSignedMeasure`. -/
theorem kernelAct_eq_of_split {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] {s : SignedMeasure α}
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hSplit : s = μ.toSignedMeasure - ν.toSignedMeasure) :
    kernelAct κ s = (κ ∘ₘ μ).toSignedMeasure - (κ ∘ₘ ν).toSignedMeasure := by
  let j := s.toJordanDecomposition
  have hJ : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure =
      μ.toSignedMeasure - ν.toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition s).trans hSplit
  have hAddSM : (j.posPart + ν).toSignedMeasure = (μ + j.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    exact sub_eq_sub_iff_add_eq_add.mp hJ
  have hAddM : j.posPart + ν = μ + j.negPart :=
    Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp hAddSM
  have hComp : κ ∘ₘ j.posPart + κ ∘ₘ ν = κ ∘ₘ μ + κ ∘ₘ j.negPart := by
    rw [← Measure.comp_add, ← Measure.comp_add, hAddM]
  have hCompSM :
      (κ ∘ₘ j.posPart).toSignedMeasure + (κ ∘ₘ ν).toSignedMeasure =
        (κ ∘ₘ μ).toSignedMeasure + (κ ∘ₘ j.negPart).toSignedMeasure := by
    rw [← Measure.toSignedMeasure_add, ← Measure.toSignedMeasure_add]
    exact toSignedMeasure_congr hComp
  exact sub_eq_sub_iff_add_eq_add.mpr hCompSM

theorem kernelAct_toSignedMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] (μ : Measure α) [IsFiniteMeasure μ] :
    kernelAct κ μ.toSignedMeasure = (κ ∘ₘ μ).toSignedMeasure := by
  have hSplit : μ.toSignedMeasure = μ.toSignedMeasure - (0 : Measure α).toSignedMeasure := by
    simp
  rw [kernelAct_eq_of_split κ hSplit]
  have hZero : κ ∘ₘ (0 : Measure α) = 0 := Measure.bind_zero_left κ
  rw [toSignedMeasure_congr hZero, Measure.toSignedMeasure_zero, sub_zero]

theorem kernelAct_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] (s t : SignedMeasure α) :
    kernelAct κ (s + t) = kernelAct κ s + kernelAct κ t := by
  let js := s.toJordanDecomposition
  let jt := t.toJordanDecomposition
  have hSplit : s + t = (js.posPart + jt.posPart).toSignedMeasure -
      (js.negPart + jt.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    have hs : s = js.posPart.toSignedMeasure - js.negPart.toSignedMeasure :=
      (SignedMeasure.toSignedMeasure_toJordanDecomposition s).symm
    have ht : t = jt.posPart.toSignedMeasure - jt.negPart.toSignedMeasure :=
      (SignedMeasure.toSignedMeasure_toJordanDecomposition t).symm
    rw [hs, ht]
    abel
  have hPos : κ ∘ₘ (js.posPart + jt.posPart) = κ ∘ₘ js.posPart + κ ∘ₘ jt.posPart := Measure.comp_add
  have hNeg : κ ∘ₘ (js.negPart + jt.negPart) = κ ∘ₘ js.negPart + κ ∘ₘ jt.negPart := Measure.comp_add
  rw [kernelAct_eq_of_split κ hSplit, toSignedMeasure_congr hPos, toSignedMeasure_congr hNeg,
    Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
  unfold kernelAct
  abel

theorem kernelAct_neg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] (s : SignedMeasure α) :
    kernelAct κ (-s) = -kernelAct κ s := by
  let j := s.toJordanDecomposition
  have hSplit : -s = j.negPart.toSignedMeasure - j.posPart.toSignedMeasure := by
    have hs : s = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
      (SignedMeasure.toSignedMeasure_toJordanDecomposition s).symm
    rw [hs, neg_sub]
  rw [kernelAct_eq_of_split κ hSplit]
  unfold kernelAct
  rw [neg_sub]

theorem kernelAct_smul_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] {c : ℝ} (hc : 0 ≤ c) (s : SignedMeasure α) :
    kernelAct κ (c • s) = c • kernelAct κ s := by
  lift c to ℝ≥0 using hc
  let j := s.toJordanDecomposition
  have hSmulEq : ∀ (v : SignedMeasure α), (c : ℝ) • v = c • v := fun v => by
    ext i
    simp only [VectorMeasure.smul_apply, NNReal.smul_def]
  have hSmulEqB : ∀ (v : SignedMeasure β), (c : ℝ) • v = c • v := fun v => by
    ext i
    simp only [VectorMeasure.smul_apply, NNReal.smul_def]
  have hSplit : (c : ℝ) • s = (c • j.posPart).toSignedMeasure - (c • j.negPart).toSignedMeasure := by
    have hs : s = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
      (SignedMeasure.toSignedMeasure_toJordanDecomposition s).symm
    rw [hSmulEq, Measure.toSignedMeasure_smul, Measure.toSignedMeasure_smul, ← smul_sub, ← hs]
  have hCompSmul : ∀ (μ : Measure α), κ ∘ₘ (c • μ) = c • (κ ∘ₘ μ) := fun μ => by
    rw [← Measure.coe_nnreal_smul, Measure.comp_smul, Measure.coe_nnreal_smul]
  rw [kernelAct_eq_of_split κ hSplit,
    toSignedMeasure_congr (hCompSmul j.posPart),
    toSignedMeasure_congr (hCompSmul j.negPart),
    Measure.toSignedMeasure_smul, Measure.toSignedMeasure_smul, ← smul_sub, ← hSmulEqB]
  rfl

theorem kernelAct_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] (c : ℝ) (s : SignedMeasure α) :
    kernelAct κ (c • s) = c • kernelAct κ s := by
  rcases le_total 0 c with hc | hc
  · exact kernelAct_smul_nonneg κ hc s
  · have hneg : c • s = -((-c) • s) := by rw [neg_smul, neg_neg]
    rw [hneg, kernelAct_neg, kernelAct_smul_nonneg κ (neg_nonneg.mpr hc), neg_smul, neg_neg]

/-- Linear map packaging `kernelAct κ` on signed measures. -/
noncomputable def kernelActLinear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] : SignedMeasure α →ₗ[ℝ] SignedMeasure β where
  toFun := kernelAct κ
  map_add' := kernelAct_add κ
  map_smul' c s := by
    simpa only [RingHom.id_apply] using kernelAct_smul κ c s

theorem kernelAct_maps_cone {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsFiniteKernel κ] {s : SignedMeasure α} (hs : (0 : SignedMeasure α) ≤ s) :
    (0 : SignedMeasure β) ≤ kernelAct κ s := by
  have hs' : 0 ≤[Set.univ] s := (VectorMeasure.le_restrict_univ_iff_le 0 s).mpr hs
  let μ : Measure α := s.toMeasureOfZeroLE Set.univ MeasurableSet.univ hs'
  have hμ : μ.toSignedMeasure = s := SignedMeasure.toMeasureOfZeroLE_toSignedMeasure s hs'
  rw [← hμ, kernelAct_toSignedMeasure]
  exact Measure.zero_le_toSignedMeasure _

theorem markovKernel_comp_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (μ : Measure α) :
    (κ ∘ₘ μ) Set.univ = μ Set.univ := by
  rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  simp only [measure_univ, lintegral_one]

theorem kernelAct_preserves_trace {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (s : SignedMeasure α) :
    (kernelAct κ s) Set.univ = s Set.univ := by
  unfold kernelAct
  rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ,
    measureReal_def, measureReal_def,
    markovKernel_comp_univ κ s.toJordanDecomposition.posPart,
    markovKernel_comp_univ κ s.toJordanDecomposition.negPart,
    ← measureReal_def, ← measureReal_def,
    ← Measure.toSignedMeasure_sub_apply MeasurableSet.univ]
  exact congrArg (fun v : SignedMeasure α => v Set.univ)
    (SignedMeasure.toSignedMeasure_toJordanDecomposition s)

/-- Lift any Markov kernel `κ : Kernel α β` to a `PositiveUnitMap` between signed-measure
base-norm spaces. -/
noncomputable def markovKernelPositiveUnitMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Nonempty α] [Nonempty β] (κ : Kernel α β) [IsMarkovKernel κ] :
    PositiveUnitMap (signedMeasureBaseNormSpace α) (signedMeasureBaseNormSpace β) where
  map := kernelActLinear κ
  maps_cone := kernelAct_maps_cone κ
  preserves_trace := kernelAct_preserves_trace κ

/-- **Markov-Kernel Total-Variation DPI (`signedMeasure_markovKernel_tv_dpi`):**
Every Markov kernel contracts total-variation distance on arbitrary nonempty measurable spaces,
obtained directly from `OperationalSpace.InfiniteDim.general_baseSeminorm_dpi`. -/
theorem signedMeasure_markovKernel_tv_dpi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Nonempty α] [Nonempty β] (κ : Kernel α β) [IsMarkovKernel κ] (s : SignedMeasure α) :
    (kernelAct κ s).totalVariation.real Set.univ ≤ s.totalVariation.real Set.univ := by
  have h := general_baseSeminorm_dpi
    (OperationalSpace.InfiniteDim.PositiveUnitMap.toPositiveContractiveMap
      (markovKernelPositiveUnitMap κ)) s
  simpa only [signedMeasure_baseSeminorm_eq_totalVariation] using h

/-- State-level total-variation DPI for probability measures pushed through any Markov kernel. -/
theorem probabilityMeasure_markovKernel_tv_dpi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Nonempty α] [Nonempty β] (κ : Kernel α β) [IsMarkovKernel κ]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (1 / 2 : ℝ) * ((κ ∘ₘ μ).toSignedMeasure - (κ ∘ₘ ν).toSignedMeasure).totalVariation.real Set.univ ≤
      (1 / 2 : ℝ) * (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation.real Set.univ := by
  have h := signedMeasure_markovKernel_tv_dpi κ (μ.toSignedMeasure - ν.toSignedMeasure)
  rw [kernelAct_eq_of_split κ rfl] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-! ## Section 3: Exact Finite Discrete Simplex Recovery -/

/-- Embed `f : α → ℝ` into `SignedMeasure α` on a finite discrete measurable space. -/
noncomputable def finiteToSignedMeasure {α : Type*} [Fintype α] [MeasurableSpace α] :
    (α → ℝ) →ₗ[ℝ] SignedMeasure α where
  toFun f := ∑ a : α, f a • (Measure.dirac a).toSignedMeasure
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum]

/-- Evaluate a signed measure at singletons `a ↦ s {a}` on a finite discrete measurable space. -/
def signedMeasureToFinite {α : Type*} [MeasurableSpace α] : SignedMeasure α →ₗ[ℝ] (α → ℝ) where
  toFun s a := s {a}
  map_add' s t := funext fun a => VectorMeasure.add_apply s t {a}
  map_smul' c s := funext fun a => by
    simp only [VectorMeasure.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem vectorMeasure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (v : ι → SignedMeasure α) (E : Set α) :
    (∑ i ∈ s, v i) E = ∑ i ∈ s, v i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, VectorMeasure.add_apply, ih]

open Classical in
theorem finiteToSignedMeasure_apply {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (f : α → ℝ) (E : Set α) :
    finiteToSignedMeasure f E = ∑ a : α, if a ∈ E then f a else 0 := by
  change (∑ a : α, f a • (Measure.dirac a).toSignedMeasure) E = _
  rw [vectorMeasure_finset_sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [VectorMeasure.smul_apply, smul_eq_mul,
    Measure.toSignedMeasure_apply_measurable (MeasurableSet.of_discrete),
    measureReal_def, Measure.dirac_apply' a (MeasurableSet.of_discrete)]
  by_cases ha : a ∈ E
  · simp [ha]
  · simp [ha]

theorem signedMeasureToFinite_finiteToSignedMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (f : α → ℝ) :
    signedMeasureToFinite (finiteToSignedMeasure f) = f := by
  classical
  funext b
  change finiteToSignedMeasure f {b} = f b
  rw [finiteToSignedMeasure_apply]
  simp

theorem finiteToSignedMeasure_signedMeasureToFinite {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (s : SignedMeasure α) :
    finiteToSignedMeasure (signedMeasureToFinite s) = s := by
  classical
  refine VectorMeasure.ext fun E _ => ?_
  rw [finiteToSignedMeasure_apply]
  have hEeq : E = ⋃ a ∈ Finset.univ.filter (fun a : α => a ∈ E), ({a} : Set α) := by
    ext x
    simp
  have hDisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun a : α => a ∈ E)))
      (fun a : α => ({a} : Set α)) := by
    intro a _ b _ hab
    exact Set.disjoint_singleton.mpr hab
  have hSum : s E = ∑ a ∈ Finset.univ.filter (fun a : α => a ∈ E), s {a} := by
    conv_lhs => rw [hEeq]
    exact VectorMeasure.of_biUnion_finset hDisj (fun _ _ => MeasurableSet.of_discrete)
  rw [hSum, Finset.sum_filter]
  rfl

/-- **Finite Discrete Simplex Recovery (`signedMeasure_finite_simplex_recovery`):**
On any nonempty finite discrete measurable space `[Fintype α] [Nonempty α] [DiscreteMeasurableSpace α]`,
`signedMeasureBaseNormSpace α` is order- and trace-isomorphic to
`OperationalSpace.SimplexBase.classicalBaseNormSpace α`, recovering the exact `ℓ¹` base seminorm
`∑ a, |f a|` and total variation `s.totalVariation.real Set.univ = ∑ a, |s {a}|`. -/
theorem signedMeasure_finite_simplex_recovery {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (f : α → ℝ) :
    (signedMeasureBaseNormSpace α).baseSeminorm (finiteToSignedMeasure f) =
      (classicalBaseNormSpace α).baseSeminorm f ∧
    (finiteToSignedMeasure f).totalVariation.real Set.univ = ∑ a : α, |f a| := by
  classical
  let Φ : PositiveUnitMap (classicalBaseNormSpace α) (signedMeasureBaseNormSpace α) :=
    { map := finiteToSignedMeasure
      maps_cone := fun {g} hg E _ => by
        rw [VectorMeasure.zero_apply, finiteToSignedMeasure_apply]
        exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hg a; exact le_rfl]
      preserves_trace := fun g => by
        change finiteToSignedMeasure g Set.univ = ∑ a : α, g a
        rw [finiteToSignedMeasure_apply]
        simp }
  let Ψ : PositiveUnitMap (signedMeasureBaseNormSpace α) (classicalBaseNormSpace α) :=
    { map := signedMeasureToFinite
      maps_cone := fun {s} hs a => by
        simpa only [VectorMeasure.zero_apply] using hs {a} MeasurableSet.of_discrete
      preserves_trace := fun s => by
        change (∑ a : α, s {a}) = s Set.univ
        have hEq := congrArg (fun v : SignedMeasure α => v Set.univ)
          (finiteToSignedMeasure_signedMeasureToFinite s)
        dsimp only at hEq
        rw [finiteToSignedMeasure_apply] at hEq
        simpa using hEq }
  have h1 : (signedMeasureBaseNormSpace α).baseSeminorm (finiteToSignedMeasure f) ≤
      (classicalBaseNormSpace α).baseSeminorm f :=
    Φ.baseSeminorm_dpi f
  have h2 : (classicalBaseNormSpace α).baseSeminorm f ≤
      (signedMeasureBaseNormSpace α).baseSeminorm (finiteToSignedMeasure f) := by
    have h := Ψ.baseSeminorm_dpi (finiteToSignedMeasure f)
    simpa only [Ψ, signedMeasureToFinite_finiteToSignedMeasure] using h
  have hEq : (signedMeasureBaseNormSpace α).baseSeminorm (finiteToSignedMeasure f) =
      (classicalBaseNormSpace α).baseSeminorm f :=
    le_antisymm h1 h2
  refine ⟨hEq, ?_⟩
  rw [← signedMeasure_baseSeminorm_eq_totalVariation, hEq, classical_baseSeminorm_eq_l1]

/-! ## Section 4: `C*`-Algebra Spectral Order, Cauchy–Schwarz & Positive Functional Norm -/

/-- Spectral nonnegativity predicate `0 ≤ a` in any unital `C*`-algebra `A`, defined via
`CStarAlgebra.spectralOrder A`. -/
def IsCStarNonneg {A : Type u} [CStarAlgebra A] (a : A) : Prop :=
  @LE.le A (CStarAlgebra.spectralOrder A).toLE 0 a

/-- Spectral partial order `a ≤ b` in any unital `C*`-algebra `A`, defined via
`CStarAlgebra.spectralOrder A`. -/
def IsCStarLE {A : Type u} [CStarAlgebra A] (a b : A) : Prop :=
  @LE.le A (CStarAlgebra.spectralOrder A).toLE a b

theorem isCStarNonneg_iff_exists_star_mul_self {A : Type u} [CStarAlgebra A] (a : A) :
    IsCStarNonneg a ↔ ∃ b : A, a = star b * b := by
  let instPO : PartialOrder A := CStarAlgebra.spectralOrder A
  have instSOR : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self

theorem isCStarNonneg_star_mul_self {A : Type u} [CStarAlgebra A] (b : A) :
    IsCStarNonneg (star b * b) :=
  (isCStarNonneg_iff_exists_star_mul_self (star b * b)).mpr ⟨b, rfl⟩

theorem isCStarNonneg_zero {A : Type u} [CStarAlgebra A] : IsCStarNonneg (0 : A) :=
  (isCStarNonneg_iff_exists_star_mul_self 0).mpr ⟨0, by simp⟩

theorem isCStarNonneg_one {A : Type u} [CStarAlgebra A] : IsCStarNonneg (1 : A) :=
  (isCStarNonneg_iff_exists_star_mul_self 1).mpr ⟨1, by simp⟩

theorem isCStarLE_iff_sub_nonneg {A : Type u} [CStarAlgebra A] (a b : A) :
    IsCStarLE a b ↔ IsCStarNonneg (b - a) := by
  let instPO : PartialOrder A := CStarAlgebra.spectralOrder A
  have instSOR : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact (sub_nonneg (a := b) (b := a)).symm

theorem isCStarNonneg_add {A : Type u} [CStarAlgebra A] {a b : A}
    (ha : IsCStarNonneg a) (hb : IsCStarNonneg b) : IsCStarNonneg (a + b) := by
  let instPO : PartialOrder A := CStarAlgebra.spectralOrder A
  have instSOR : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact add_nonneg ha hb

theorem isCStarNonneg_smul_real {A : Type u} [CStarAlgebra A] {r : ℝ} (hr : 0 ≤ r)
    {a : A} (ha : IsCStarNonneg a) : IsCStarNonneg ((r : ℂ) • a) := by
  obtain ⟨b, rfl⟩ := (isCStarNonneg_iff_exists_star_mul_self a).mp ha
  refine (isCStarNonneg_iff_exists_star_mul_self _).mpr ⟨((Real.sqrt r : ℝ) : ℂ) • b, ?_⟩
  rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

theorem isCStarLE_star_mul_norm_sq {A : Type u} [CStarAlgebra A] (a : A) :
    IsCStarLE (star a * a) (algebraMap ℝ A (‖a‖ ^ 2)) := by
  let instPO : PartialOrder A := CStarAlgebra.spectralOrder A
  have instSOR : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact CStarAlgebra.star_mul_le_algebraMap_norm_sq

theorem algebraMap_real_eq_complex_smul_one {A : Type u} [CStarAlgebra A] (r : ℝ) :
    algebraMap ℝ A r = (r : ℂ) • (1 : A) := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ A r, Algebra.algebraMap_eq_smul_one]
  rfl

/-- Positive bounded complex-linear functional on a unital `C*`-algebra `A`: maps every
spectrally nonnegative element `0 ≤ a` to a nonnegative real number embedded in `ℂ`. -/
def IsPositiveFunctional {A : Type u} [CStarAlgebra A] (ω : A →L[ℂ] ℂ) : Prop :=
  ∀ a : A, IsCStarNonneg a → 0 ≤ (ω a).re ∧ (ω a).im = 0

theorem isPositiveFunctional_zero {A : Type u} [CStarAlgebra A] :
    IsPositiveFunctional (0 : A →L[ℂ] ℂ) := by
  intro a _
  simp

theorem isPositiveFunctional_add {A : Type u} [CStarAlgebra A] {ω₁ ω₂ : A →L[ℂ] ℂ}
    (h₁ : IsPositiveFunctional ω₁) (h₂ : IsPositiveFunctional ω₂) :
    IsPositiveFunctional (ω₁ + ω₂) := by
  intro a ha
  have h1 := h₁ a ha
  have h2 := h₂ a ha
  simp only [ContinuousLinearMap.add_apply, Complex.add_re, Complex.add_im]
  exact ⟨add_nonneg h1.1 h2.1, by linarith⟩

theorem isPositiveFunctional_smul_real {A : Type u} [CStarAlgebra A] {c : ℝ} (hc : 0 ≤ c)
    {ω : A →L[ℂ] ℂ} (hω : IsPositiveFunctional ω) :
    IsPositiveFunctional (c • ω) := by
  intro a ha
  have h := hω a ha
  simp only [ContinuousLinearMap.smul_apply, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  exact ⟨mul_nonneg hc h.1, by simp [h.2]⟩

/-- Hermitian symmetry of any positive functional: `ω (star b * a) = star (ω (star a * b))`,
proved purely by 2-point polarization without functional calculus. -/
theorem positive_functional_hermitian {A : Type u} [CStarAlgebra A] {ω : A →L[ℂ] ℂ}
    (hω : IsPositiveFunctional ω) (a b : A) :
    ω (star b * a) = star (ω (star a * b)) := by
  have h1 : (ω (star (a + b) * (a + b))).im = 0 :=
    (hω _ (isCStarNonneg_star_mul_self (a + b))).2
  have h2 : (ω (star (a + Complex.I • b) * (a + Complex.I • b))).im = 0 :=
    (hω _ (isCStarNonneg_star_mul_self (a + Complex.I • b))).2
  have ha0 : (ω (star a * a)).im = 0 := (hω _ (isCStarNonneg_star_mul_self a)).2
  have hb0 : (ω (star b * b)).im = 0 := (hω _ (isCStarNonneg_star_mul_self b)).2
  have hexp1 : star (a + b) * (a + b) = star a * a + star a * b + star b * a + star b * b := by
    rw [star_add, add_mul, mul_add, mul_add]
    abel
  have hexp2 : star (a + Complex.I • b) * (a + Complex.I • b) =
      star a * a + Complex.I • (star a * b) + (-Complex.I) • (star b * a) + star b * b := by
    rw [star_add, star_smul, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def, Complex.conj_I,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    abel
  rw [hexp1, map_add, map_add, map_add] at h1
  rw [hexp2, map_add, map_add, map_add, map_smul, map_smul] at h2
  simp only [Complex.add_im, smul_eq_mul, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, ha0, hb0] at h1 h2
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

/-- **Positive Functional Cauchy–Schwarz Inequality (`positive_functional_cauchy_schwarz`):**
For every positive functional `ω` on a unital `C*`-algebra `A` and all `a, b : A`,
`‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re`. -/
theorem positive_functional_cauchy_schwarz {A : Type u} [CStarAlgebra A] {ω : A →L[ℂ] ℂ}
    (hω : IsPositiveFunctional ω) (a b : A) :
    ‖ω (star a * b)‖ ^ 2 ≤ (ω (star a * a)).re * (ω (star b * b)).re := by
  set z : ℂ := ω (star a * b)
  have hA0 : 0 ≤ (ω (star a * a)).re := (hω _ (isCStarNonneg_star_mul_self a)).1
  have hC0 : 0 ≤ (ω (star b * b)).re := (hω _ (isCStarNonneg_star_mul_self b)).1
  by_cases hz : z = 0
  · simp only [hz, norm_zero, sq, zero_mul]
    exact mul_nonneg hA0 hC0
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set u : ℂ := star z / (‖z‖ : ℂ)
    have huz : u * z = (‖z‖ : ℂ) := by
      have hsq : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc u * z = (star z * z) / (‖z‖ : ℂ) := by simp only [u, div_mul_eq_mul_div]
        _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ) := by rw [hsq]
        _ = (‖z‖ : ℂ) := by
          have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
          rw [sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hne]
    have hsu_sz : star u * star z = (‖z‖ : ℂ) := by
      calc star u * star z = star (z * u) := by rw [star_mul]
        _ = star (u * z) := by rw [mul_comm]
        _ = star (‖z‖ : ℂ) := by rw [huz]
        _ = (‖z‖ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hsu_u : star u * u = 1 := by
      have hsq : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      calc star u * u = (z / (‖z‖ : ℂ)) * (star z / (‖z‖ : ℂ)) := by
            dsimp only [u]
            rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
        _ = (z * star z) / ((‖z‖ : ℂ) * (‖z‖ : ℂ)) := by ring
        _ = ((‖z‖ : ℂ) * (‖z‖ : ℂ)) / ((‖z‖ : ℂ) * (‖z‖ : ℂ)) := by
            rw [hsq, sq, Complex.ofReal_mul]
        _ = 1 := div_self (mul_ne_zero hne hne)
    have hQuad : ∀ t : ℝ,
        0 ≤ (ω (star a * a)).re + 2 * ‖z‖ * t + (ω (star b * b)).re * t ^ 2 := by
      intro t
      let c : A := a + ((t : ℂ) * u) • b
      have hpos : 0 ≤ (ω (star c * c)).re := (hω _ (isCStarNonneg_star_mul_self c)).1
      have hExp : star c * c =
          star a * a + ((t : ℂ) * u) • (star a * b) +
            ((t : ℂ) * star u) • (star b * a) +
            (((t ^ 2 : ℝ) : ℂ) * (star u * u)) • (star b * b) := by
        dsimp only [c]
        rw [star_add, star_smul, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul]
        have hcoeff : star u * (t : ℂ) * ((t : ℂ) * u) = ((t ^ 2 : ℝ) : ℂ) * (star u * u) := by
          rw [sq, Complex.ofReal_mul]
          ring
        have hcomm : star u * (t : ℂ) = (t : ℂ) * star u := mul_comm _ _
        rw [hcoeff, hcomm]
        abel
      rw [hExp, hsu_u, mul_one, map_add, map_add, map_add, map_smul, map_smul, map_smul] at hpos
      rw [positive_functional_hermitian hω a b] at hpos
      change 0 ≤ (ω (star a * a) + ((t : ℂ) * u) * z + ((t : ℂ) * star u) * star z +
        ((t ^ 2 : ℝ) : ℂ) * ω (star b * b)).re at hpos
      have h1 : ((t : ℂ) * u) * z = ((t * ‖z‖ : ℝ) : ℂ) := by
        rw [mul_assoc, huz, Complex.ofReal_mul]
      have h2 : ((t : ℂ) * star u) * star z = ((t * ‖z‖ : ℝ) : ℂ) := by
        rw [mul_assoc, hsu_sz, Complex.ofReal_mul]
      rw [h1, h2] at hpos
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at hpos
      linarith
    rcases eq_or_lt_of_le hC0 with hCzero | hCpos
    · exfalso
      have hlin := hQuad (-((ω (star a * a)).re + 1) / (2 * ‖z‖))
      rw [← hCzero, zero_mul, add_zero] at hlin
      have h2z : 2 * ‖z‖ ≠ 0 := by positivity
      have hcancel : 2 * ‖z‖ * (-((ω (star a * a)).re + 1) / (2 * ‖z‖)) =
          -((ω (star a * a)).re + 1) := by
        field_simp [h2z]
      rw [hcancel] at hlin
      linarith
    · have hmin := hQuad (-(‖z‖ / (ω (star b * b)).re))
      have hCne : (ω (star b * b)).re ≠ 0 := hCpos.ne'
      have hsimpl : (ω (star a * a)).re + 2 * ‖z‖ * (-(‖z‖ / (ω (star b * b)).re)) +
          (ω (star b * b)).re * (-(‖z‖ / (ω (star b * b)).re)) ^ 2 =
          (ω (star a * a)).re - ‖z‖ ^ 2 / (ω (star b * b)).re := by
        field_simp [hCne]
        ring
      rw [hsimpl] at hmin
      have hdiv : ‖z‖ ^ 2 / (ω (star b * b)).re ≤ (ω (star a * a)).re := by linarith
      exact (div_le_iff₀ hCpos).mp hdiv

/-- **Exact Operator Norm of Positive Functionals (`positive_functional_norm_eq_apply_one`):**
For every positive bounded linear functional `ω : A →L[ℂ] ℂ` on a unital `C*`-algebra `A`,
`‖ω‖ = (ω 1).re`. -/
theorem positive_functional_norm_eq_apply_one {A : Type u} [CStarAlgebra A]
    {ω : A →L[ℂ] ℂ} (hω : IsPositiveFunctional ω) :
    ‖ω‖ = (ω 1).re := by
  have h1nonneg : 0 ≤ (ω 1).re := (hω 1 isCStarNonneg_one).1
  have h1im : (ω 1).im = 0 := (hω 1 isCStarNonneg_one).2
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound ω h1nonneg fun a => ?_
    have hcs := positive_functional_cauchy_schwarz hω 1 a
    simp only [star_one, one_mul] at hcs
    have hle_alg := isCStarLE_star_mul_norm_sq a
    have hsub : IsCStarNonneg (algebraMap ℝ A (‖a‖ ^ 2) - star a * a) :=
      (isCStarLE_iff_sub_nonneg _ _).mp hle_alg
    have hsub_re : 0 ≤ (ω (algebraMap ℝ A (‖a‖ ^ 2) - star a * a)).re := (hω _ hsub).1
    rw [algebraMap_real_eq_complex_smul_one, map_sub, map_smul, smul_eq_mul,
      Complex.sub_re, Complex.re_ofReal_mul] at hsub_re
    have hstar_le : (ω (star a * a)).re ≤ ‖a‖ ^ 2 * (ω 1).re := by linarith
    have hsq_le : ‖ω a‖ ^ 2 ≤ ((ω 1).re * ‖a‖) ^ 2 := by
      calc ‖ω a‖ ^ 2 ≤ (ω 1).re * (ω (star a * a)).re := hcs
        _ ≤ (ω 1).re * (‖a‖ ^ 2 * (ω 1).re) := mul_le_mul_of_nonneg_left hstar_le h1nonneg
        _ = ((ω 1).re * ‖a‖) ^ 2 := by ring
    nlinarith [norm_nonneg (ω a), mul_nonneg h1nonneg (norm_nonneg a)]
  · have hnorm_one_le : ‖(1 : A)‖ ≤ 1 := by
      have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
        simpa only [star_one, one_mul] using (CStarRing.norm_star_mul_self (x := (1 : A))).symm
      nlinarith [norm_nonneg (1 : A)]
    have hre_eq_norm : (ω 1).re = ‖ω 1‖ := by
      have hEq : ω 1 = ((ω 1).re : ℂ) := Complex.ext rfl (by simp [h1im])
      conv_rhs => rw [hEq]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1nonneg]
    calc (ω 1).re = ‖ω 1‖ := hre_eq_norm
      _ ≤ ‖ω‖ * ‖(1 : A)‖ := ω.le_opNorm 1
      _ ≤ ‖ω‖ * 1 := mul_le_mul_of_nonneg_left hnorm_one_le (norm_nonneg ω)
      _ = ‖ω‖ := mul_one _

/-- **Compression Lemma for Star-Projections (`positive_functional_compress_of_proj_eq_one`):**
If `ω` is a positive functional, `p` is a star-projection (`star p = p`, `p * p = p`), and
`(ω (1 - p)).re = 0`, then `ω x = ω (p * x * p)` for every `x : A`. -/
theorem positive_functional_compress_of_proj_eq_one {A : Type u} [CStarAlgebra A]
    {ω : A →L[ℂ] ℂ} (hω : IsPositiveFunctional ω) {p : A}
    (hp_star : star p = p) (hp_idem : p * p = p) (hzero : (ω (1 - p)).re = 0) (x : A) :
    ω x = ω (p * x * p) := by
  have hq_star : star (1 - p) = 1 - p := by rw [star_sub, star_one, hp_star]
  have hq_idem : (1 - p) * (1 - p) = 1 - p := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hp_idem]
    abel
  have hLeft : ∀ y : A, ω ((1 - p) * y) = 0 := fun y => by
    have hcs := positive_functional_cauchy_schwarz hω (1 - p) y
    rw [hq_star, hq_idem, hzero, zero_mul] at hcs
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (ω ((1 - p) * y))]) (norm_nonneg _))
  have hRight : ∀ y : A, ω (y * (1 - p)) = 0 := fun y => by
    have hcs := positive_functional_cauchy_schwarz hω (star y) (1 - p)
    rw [star_star, hq_star, hq_idem, hzero, mul_zero] at hcs
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (ω (y * (1 - p)))]) (norm_nonneg _))
  have hDecomp : x = (1 - p) * x + p * x * (1 - p) + p * x * p := by
    rw [sub_mul, one_mul, mul_sub, mul_one]
    abel
  conv_lhs => rw [hDecomp]
  rw [map_add, map_add, hLeft x, hRight (p * x), zero_add, zero_add]

/-! ## Section 5: `CStarHermSpan A`, Base-Norm Space & Halved Effect Bound -/

/-- The real subspace of bounded complex-linear functionals `A →L[ℂ] ℂ` spanned by positive
functionals (differences `ω₁ - ω₂` of positive bounded functionals). -/
def cstarHermSpanSubmodule (A : Type u) [CStarAlgebra A] : Submodule ℝ (A →L[ℂ] ℂ) where
  carrier := { φ | ∃ ω₁ ω₂ : A →L[ℂ] ℂ,
    IsPositiveFunctional ω₁ ∧ IsPositiveFunctional ω₂ ∧ φ = ω₁ - ω₂ }
  zero_mem' := ⟨0, 0, isPositiveFunctional_zero, isPositiveFunctional_zero, (sub_zero 0).symm⟩
  add_mem' := by
    rintro _ _ ⟨ω₁, ω₂, h₁, h₂, rfl⟩ ⟨η₁, η₂, k₁, k₂, rfl⟩
    refine ⟨ω₁ + η₁, ω₂ + η₂, isPositiveFunctional_add h₁ k₁, isPositiveFunctional_add h₂ k₂, ?_⟩
    abel
  smul_mem' := by
    rintro c _ ⟨ω₁, ω₂, h₁, h₂, rfl⟩
    rcases le_total 0 c with hc | hc
    · refine ⟨c • ω₁, c • ω₂, isPositiveFunctional_smul_real hc h₁,
        isPositiveFunctional_smul_real hc h₂, ?_⟩
      rw [smul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      refine ⟨(-c) • ω₂, (-c) • ω₁, isPositiveFunctional_smul_real hnc h₂,
        isPositiveFunctional_smul_real hnc h₁, ?_⟩
      ext a
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, Complex.real_smul,
        Complex.ofReal_neg]
      ring

/-- Carrier type for the real Hermitian functional span of a unital `C*`-algebra `A`.
Packaged as a dedicated structure with direct `NormedAddCommGroup` and `Module ℝ` instances so
typeclass synthesis never backtracks through `Submodule` over `A →L[ℂ] ℂ`. -/
structure CStarHermSpan (A : Type u) [CStarAlgebra A] : Type u where
  val : A →L[ℂ] ℂ
  prop : val ∈ cstarHermSpanSubmodule A

theorem CStarHermSpan.ext {A : Type u} [CStarAlgebra A] {φ ψ : CStarHermSpan A}
    (h : φ.val = ψ.val) : φ = ψ := by
  cases φ
  cases ψ
  congr

noncomputable instance instNormedAddCommGroupCStarHermSpan (A : Type u) [CStarAlgebra A] :
    NormedAddCommGroup (CStarHermSpan A) :=
  { (MetricSpace.induced CStarHermSpan.val
      (fun _ _ h => CStarHermSpan.ext h) inferInstance : MetricSpace (CStarHermSpan A)) with
    norm := fun φ => ‖φ.val‖
    zero := ⟨0, (cstarHermSpanSubmodule A).zero_mem⟩
    add := fun φ ψ => ⟨φ.val + ψ.val, (cstarHermSpanSubmodule A).add_mem φ.prop ψ.prop⟩
    neg := fun φ => ⟨-φ.val, (cstarHermSpanSubmodule A).neg_mem φ.prop⟩
    sub := fun φ ψ => ⟨φ.val - ψ.val, (cstarHermSpanSubmodule A).sub_mem φ.prop ψ.prop⟩
    nsmul := fun n φ => ⟨n • φ.val, by
      simpa only [← Nat.cast_smul_eq_nsmul ℝ] using (cstarHermSpanSubmodule A).smul_mem (n : ℝ) φ.prop⟩
    zsmul := fun n φ => ⟨n • φ.val, by
      simpa only [← Int.cast_smul_eq_zsmul ℝ] using (cstarHermSpanSubmodule A).smul_mem (n : ℝ) φ.prop⟩
    nsmul_zero := fun φ => CStarHermSpan.ext (zero_nsmul φ.val)
    nsmul_succ := fun n φ => CStarHermSpan.ext (succ_nsmul φ.val n)
    zsmul_zero' := fun φ => CStarHermSpan.ext (zero_zsmul φ.val)
    zsmul_succ' := fun n φ => CStarHermSpan.ext (SubNegMonoid.zsmul_succ' n φ.val)
    zsmul_neg' := fun n φ => CStarHermSpan.ext (SubNegMonoid.zsmul_neg' n φ.val)
    add_assoc := fun φ ψ χ => CStarHermSpan.ext (add_assoc φ.val ψ.val χ.val)
    zero_add := fun φ => CStarHermSpan.ext (zero_add φ.val)
    add_zero := fun φ => CStarHermSpan.ext (add_zero φ.val)
    neg_add_cancel := fun φ => CStarHermSpan.ext (neg_add_cancel φ.val)
    add_comm := fun φ ψ => CStarHermSpan.ext (add_comm φ.val ψ.val)
    sub_eq_add_neg := fun φ ψ => CStarHermSpan.ext (sub_eq_add_neg φ.val ψ.val)
    dist_eq := fun φ ψ => NormedAddCommGroup.dist_eq φ.val ψ.val }

noncomputable instance instModuleRealCStarHermSpan (A : Type u) [CStarAlgebra A] :
    Module ℝ (CStarHermSpan A) where
  smul c φ := ⟨c • φ.val, (cstarHermSpanSubmodule A).smul_mem c φ.prop⟩
  one_smul φ := CStarHermSpan.ext (one_smul ℝ φ.val)
  mul_smul a b φ := CStarHermSpan.ext (mul_smul a b φ.val)
  smul_zero a := CStarHermSpan.ext (by
    change a • (0 : A →L[ℂ] ℂ) = 0
    ext x
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_zero])
  smul_add a φ ψ := CStarHermSpan.ext (smul_add a φ.val ψ.val)
  add_smul a b φ := CStarHermSpan.ext (add_smul a b φ.val)
  zero_smul φ := CStarHermSpan.ext (zero_smul ℝ φ.val)

@[simp] theorem CStarHermSpan.val_zero {A : Type u} [CStarAlgebra A] :
    (0 : CStarHermSpan A).val = 0 := rfl

@[simp] theorem CStarHermSpan.val_add {A : Type u} [CStarAlgebra A] (φ ψ : CStarHermSpan A) :
    (φ + ψ).val = φ.val + ψ.val := rfl

@[simp] theorem CStarHermSpan.val_neg {A : Type u} [CStarAlgebra A] (φ : CStarHermSpan A) :
    (-φ).val = -φ.val := rfl

@[simp] theorem CStarHermSpan.val_sub {A : Type u} [CStarAlgebra A] (φ ψ : CStarHermSpan A) :
    (φ - ψ).val = φ.val - ψ.val := rfl

@[simp] theorem CStarHermSpan.val_smul {A : Type u} [CStarAlgebra A] (c : ℝ) (φ : CStarHermSpan A) :
    (c • φ).val = c • φ.val := rfl

@[simp] theorem CStarHermSpan.norm_def {A : Type u} [CStarAlgebra A] (φ : CStarHermSpan A) :
    ‖φ‖ = ‖φ.val‖ := rfl

/-- Embed any positive bounded functional `ω` into `CStarHermSpan A`. -/
def CStarHermSpan.ofPositive {A : Type u} [CStarAlgebra A]
    (ω : A →L[ℂ] ℂ) (hω : IsPositiveFunctional ω) : CStarHermSpan A :=
  ⟨ω, ⟨ω, 0, hω, isPositiveFunctional_zero, (sub_zero ω).symm⟩⟩

/-- Trace functional `φ ↦ (φ 1).re` on `CStarHermSpan A`. -/
noncomputable def cstarTrace (A : Type u) [CStarAlgebra A] : CStarHermSpan A →ₗ[ℝ] ℝ where
  toFun φ := (φ.1 1).re
  map_add' φ ψ := by
    change ((φ.1 + ψ.1) 1).re = (φ.1 1).re + (ψ.1 1).re
    simp
  map_smul' c φ := by
    change ((c • φ.1) 1).re = c * (φ.1 1).re
    simp [Complex.real_smul]

theorem cstarTrace_apply {A : Type u} [CStarAlgebra A] (φ : CStarHermSpan A) :
    cstarTrace A φ = (φ.1 1).re :=
  rfl

/-- Operational `BaseNormSpace` on `CStarHermSpan A` for any unital `C*`-algebra `A`,
with cone = positive functionals and trace `φ ↦ (φ 1).re`. -/
noncomputable def cstarBaseNormSpace (A : Type u) [CStarAlgebra A] :
    BaseNormSpace (CStarHermSpan A) where
  cone φ := IsPositiveFunctional φ.1
  cone_zero := isPositiveFunctional_zero
  cone_add h₁ h₂ := isPositiveFunctional_add h₁ h₂
  cone_smul hc h := isPositiveFunctional_smul_real hc h
  generating φ := by
    obtain ⟨ω₁, ω₂, h₁, h₂, hEq⟩ := φ.2
    refine ⟨CStarHermSpan.ofPositive ω₁ h₁, CStarHermSpan.ofPositive ω₂ h₂, h₁, h₂, ?_⟩
    exact CStarHermSpan.ext hEq
  trace := cstarTrace A
  trace_nonneg h := (h 1 isCStarNonneg_one).1

/-- **Operator Norm Dominated by Base Seminorm (`cstar_norm_le_baseSeminorm`):**
For every `φ : CStarHermSpan A`, `‖φ‖ ≤ (cstarBaseNormSpace A).baseSeminorm φ`. -/
theorem cstar_norm_le_baseSeminorm {A : Type u} [CStarAlgebra A] (φ : CStarHermSpan A) :
    ‖φ‖ ≤ (cstarBaseNormSpace A).baseSeminorm φ := by
  refine (cstarBaseNormSpace A).le_baseSeminorm fun p q hp hq hEq => ?_
  have hSub : φ.1 = p.1 - q.1 := congrArg CStarHermSpan.val hEq
  calc ‖φ‖ = ‖φ.1‖ := rfl
    _ = ‖p.1 - q.1‖ := by rw [hSub]
    _ ≤ ‖p.1‖ + ‖q.1‖ := norm_sub_le p.1 q.1
    _ = (p.1 1).re + (q.1 1).re := by
        rw [positive_functional_norm_eq_apply_one hp, positive_functional_norm_eq_apply_one hq]
    _ = (cstarBaseNormSpace A).trace p + (cstarBaseNormSpace A).trace q := rfl

/-- `CStarHermSpan A` packaged as a `NormedBaseSpace`. -/
noncomputable def cstarNormedBaseSpace (A : Type u) [CStarAlgebra A] :
    NormedBaseSpace (CStarHermSpan A) where
  base := cstarBaseNormSpace A
  norm_le_baseSeminorm := cstar_norm_le_baseSeminorm

/-- `cstarBaseNormSpace A` is separated (`baseSeminorm φ = 0 → φ = 0`). -/
theorem cstarBaseNormSpace_isSeparated (A : Type u) [CStarAlgebra A] :
    (cstarBaseNormSpace A).IsSeparated :=
  (cstarNormedBaseSpace A).isSeparated

/-- Every `φ : CStarHermSpan A` takes real values on spectrally nonnegative elements `a : A`. -/
theorem cstarHermSpan_im_eq_zero_of_nonneg {A : Type u} [CStarAlgebra A]
    (φ : CStarHermSpan A) {a : A} (ha : IsCStarNonneg a) : (φ.1 a).im = 0 := by
  obtain ⟨ω₁, ω₂, h₁, h₂, hEq⟩ := φ.2
  rw [hEq, ContinuousLinearMap.sub_apply, Complex.sub_im, (h₁ a ha).2, (h₂ a ha).2, sub_self]

/-- **Critical Halved Effect Bound (`cstar_effect_diff_le_baseDist`):**
For any effect `E : A` with `0 ≤ E ≤ 1` (`IsCStarNonneg E` and `IsCStarLE E 1`) and any two
equal-trace elements `ρ, σ : CStarHermSpan A` (in particular any two normalized states),
both `|(ρ.1 E - σ.1 E).re| ≤ baseDist ρ σ` and `‖ρ.1 E - σ.1 E‖ ≤ baseDist ρ σ` hold
(sharp factor `1`, without the loose factor of `2`). -/
theorem cstar_effect_diff_le_baseDist {A : Type u} [CStarAlgebra A]
    {E : A} (hE0 : IsCStarNonneg E) (hE1 : IsCStarLE E 1)
    {ρ σ : CStarHermSpan A}
    (hTrace : (cstarBaseNormSpace A).trace ρ = (cstarBaseNormSpace A).trace σ) :
    |(ρ.1 E - σ.1 E).re| ≤ (cstarBaseNormSpace A).baseDist ρ σ ∧
    ‖ρ.1 E - σ.1 E‖ ≤ (cstarBaseNormSpace A).baseDist ρ σ := by
  have h1mE : IsCStarNonneg (1 - E) := (isCStarLE_iff_sub_nonneg E 1).mp hE1
  have hRe : |(ρ.1 E - σ.1 E).re| ≤ (cstarBaseNormSpace A).baseDist ρ σ := by
    unfold BaseNormSpace.baseDist
    have hTwo : 2 * |(ρ.1 E - σ.1 E).re| ≤ (cstarBaseNormSpace A).baseSeminorm (ρ - σ) := by
      refine (cstarBaseNormSpace A).le_baseSeminorm fun p q hp hq hEq => ?_
      have hTrEq : (cstarBaseNormSpace A).trace p = (cstarBaseNormSpace A).trace q := by
        have hSub : (cstarBaseNormSpace A).trace (p - q) = 0 := by
          rw [← hEq, map_sub, hTrace, sub_self]
        rw [map_sub] at hSub
        linarith
      have hp0 : 0 ≤ (p.1 E).re := (hp E hE0).1
      have hq0 : 0 ≤ (q.1 E).re := (hq E hE0).1
      have hp1 : (p.1 E).re ≤ (p.1 1).re := by
        have h := (hp (1 - E) h1mE).1
        rw [map_sub, Complex.sub_re] at h
        linarith
      have hq1 : (q.1 E).re ≤ (q.1 1).re := by
        have h := (hq (1 - E) h1mE).1
        rw [map_sub, Complex.sub_re] at h
        linarith
      have hDiffEq : ρ.1 E - σ.1 E = p.1 E - q.1 E := by
        have hval : (ρ - σ).1 E = (p - q).1 E := congrArg (fun f : CStarHermSpan A => f.1 E) hEq
        simpa only [CStarHermSpan.val_sub, ContinuousLinearMap.sub_apply] using hval
      rw [hDiffEq, Complex.sub_re]
      have hTrVal : (p.1 1).re = (q.1 1).re := hTrEq
      have hAbs : |(p.1 E).re - (q.1 E).re| ≤ (p.1 1).re :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      change 2 * |(p.1 E).re - (q.1 E).re| ≤ (p.1 1).re + (q.1 1).re
      linarith
    linarith
  have hIm : (ρ.1 E - σ.1 E).im = 0 := by
    rw [Complex.sub_im, cstarHermSpan_im_eq_zero_of_nonneg ρ hE0,
      cstarHermSpan_im_eq_zero_of_nonneg σ hE0, sub_self]
  have hNormEq : ‖ρ.1 E - σ.1 E‖ = |(ρ.1 E - σ.1 E).re| := by
    have hReal : ρ.1 E - σ.1 E = (((ρ.1 E - σ.1 E).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hIm])
    conv_lhs => rw [hReal]
    rw [Complex.norm_real, Real.norm_eq_abs]
  exact ⟨hRe, hNormEq ▸ hRe⟩

/-! ## Section 6: Unital Positive Maps, `⋆`-Homomorphisms & `B(ℓ²(ℕ, ℂ))` DPI -/

/-- Bounded unital positive complex-linear map `T : A →L[ℂ] B` between unital `C*`-algebras. -/
structure UnitalPositiveMap (A : Type u) (B : Type v) [CStarAlgebra A] [CStarAlgebra B] where
  toCLM : A →L[ℂ] B
  map_one : toCLM 1 = 1
  map_nonneg : ∀ a : A, IsCStarNonneg a → IsCStarNonneg (toCLM a)

/-- Every unital `⋆`-algebra homomorphism `f : A →⋆ₐ[ℂ] B` between unital `C*`-algebras is
automatically contractive (`‖f a‖ ≤ ‖a‖`). -/
theorem starAlgHom_norm_le {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (a : A) : ‖f a‖ ≤ ‖a‖ := by
  have hleA : IsCStarLE (star a * a) (algebraMap ℝ A (‖a‖ ^ 2)) := isCStarLE_star_mul_norm_sq a
  obtain ⟨c, hc⟩ := (isCStarNonneg_iff_exists_star_mul_self _).mp
    ((isCStarLE_iff_sub_nonneg _ _).mp hleA)
  have hleB : IsCStarLE (star (f a) * f a) (algebraMap ℝ B (‖a‖ ^ 2)) := by
    rw [isCStarLE_iff_sub_nonneg]
    refine (isCStarNonneg_iff_exists_star_mul_self _).mpr ⟨f c, ?_⟩
    calc algebraMap ℝ B (‖a‖ ^ 2) - star (f a) * f a
        = ((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : B) - f (star a * a) := by
            rw [algebraMap_real_eq_complex_smul_one, map_mul, map_star]
      _ = f (((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : A) - star a * a) := by
            rw [map_sub, map_smul, map_one]
      _ = f (algebraMap ℝ A (‖a‖ ^ 2) - star a * a) := by
            rw [algebraMap_real_eq_complex_smul_one]
      _ = f (star c * c) := by rw [hc]
      _ = star (f c) * f c := by rw [map_mul, map_star]
  have hnorm_sq : ‖star (f a) * f a‖ ≤ ‖a‖ ^ 2 := by
    let instPO : PartialOrder B := CStarAlgebra.spectralOrder B
    have instSOR : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    exact (CStarAlgebra.norm_le_iff_le_algebraMap (star (f a) * f a) (sq_nonneg ‖a‖)
      (star_mul_self_nonneg (f a))).mpr hleB
  rw [CStarRing.norm_star_mul_self] at hnorm_sq
  nlinarith [norm_nonneg (f a), norm_nonneg a]

/-- Upgrade any unital `⋆`-algebra homomorphism `f : A →⋆ₐ[ℂ] B` to a `UnitalPositiveMap A B`. -/
noncomputable def starAlgHomToUnitalPositiveMap {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) : UnitalPositiveMap A B where
  toCLM := f.toLinearMap.mkContinuous 1 fun a => by
    simpa only [one_mul] using starAlgHom_norm_le f a
  map_one := f.map_one
  map_nonneg a ha := by
    obtain ⟨b, rfl⟩ := (isCStarNonneg_iff_exists_star_mul_self a).mp ha
    refine (isCStarNonneg_iff_exists_star_mul_self _).mpr ⟨f b, ?_⟩
    change f (star b * b) = star (f b) * f b
    rw [map_mul, map_star]

/-- Pullback of a positive functional along a `UnitalPositiveMap` remains positive. -/
theorem UnitalPositiveMap.pullback_isPositive {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (T : UnitalPositiveMap A B)
    {ω : B →L[ℂ] ℂ} (hω : IsPositiveFunctional ω) :
    IsPositiveFunctional (ω.comp T.toCLM) :=
  fun a ha => hω (T.toCLM a) (T.map_nonneg a ha)

/-- Pre-composition pullback of a `UnitalPositiveMap T : A → B` as a `PositiveUnitMap`
from `CStarHermSpan B` to `CStarHermSpan A`. -/
noncomputable def UnitalPositiveMap.pullbackUnitMap {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (T : UnitalPositiveMap A B) :
    PositiveUnitMap (cstarBaseNormSpace B) (cstarBaseNormSpace A) where
  map :=
    { toFun := fun φ =>
        ⟨φ.1.comp T.toCLM, by
          obtain ⟨ω₁, ω₂, h₁, h₂, hEq⟩ := φ.2
          refine ⟨ω₁.comp T.toCLM, ω₂.comp T.toCLM,
            T.pullback_isPositive h₁, T.pullback_isPositive h₂, ?_⟩
          rw [hEq]
          ext a
          simp⟩
      map_add' := fun φ ψ => by
        apply CStarHermSpan.ext
        ext a
        simp
      map_smul' := fun c φ => by
        apply CStarHermSpan.ext
        ext a
        simp }
  maps_cone := fun {φ} hφ => T.pullback_isPositive hφ
  preserves_trace := fun φ => by
    change (φ.1 (T.toCLM 1)).re = (φ.1 1).re
    rw [T.map_one]

/-- **Unital Positive Map Base-Distance DPI (`cstar_unital_positive_baseDist_dpi`):**
For every `UnitalPositiveMap T : A → B`, pulling back states contracts `baseDist`. -/
theorem cstar_unital_positive_baseDist_dpi {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (T : UnitalPositiveMap A B)
    (ρ σ : CStarHermSpan B) :
    (cstarBaseNormSpace A).baseDist (T.pullbackUnitMap.map ρ) (T.pullbackUnitMap.map σ) ≤
      (cstarBaseNormSpace B).baseDist ρ σ :=
  general_baseDist_dpi
    (OperationalSpace.InfiniteDim.PositiveUnitMap.toPositiveContractiveMap T.pullbackUnitMap) ρ σ

/-- Infinite-dimensional complex sequence Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev L2Nat : Type := lp (fun _ : ℕ => ℂ) (2 : ℝ≥0∞)

/-- The `C*`-algebra `B(ℓ²(ℕ, ℂ))` of bounded linear operators on `ℓ²(ℕ, ℂ)`. -/
abbrev BoundedOpL2 : Type := L2Nat →L[ℂ] L2Nat

/-- Explicit instantiation of `cstar_unital_positive_baseDist_dpi` on `B(ℓ²(ℕ, ℂ))`:
every unital positive map `T : B(ℓ²(ℕ, ℂ)) → B(ℓ²(ℕ, ℂ))` contracts operational base distance
on `CStarHermSpan BoundedOpL2`. -/
theorem boundedOpL2_unital_positive_baseDist_dpi
    (T : UnitalPositiveMap BoundedOpL2 BoundedOpL2)
    (ρ σ : CStarHermSpan BoundedOpL2) :
    (cstarBaseNormSpace BoundedOpL2).baseDist
        (T.pullbackUnitMap.map ρ) (T.pullbackUnitMap.map σ) ≤
      (cstarBaseNormSpace BoundedOpL2).baseDist ρ σ :=
  cstar_unital_positive_baseDist_dpi T ρ σ

end InfiniteDimOperational
