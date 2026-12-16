import StatisticalLearningBounds.UniformStability
import StatisticalLearningBounds.NoStaticRegularizerWall
import StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall
import StatisticalLearningBounds.VCRademacher
import Becoming.Kernel.Modal
import RealDynamics.FrobeniusResidual
import ProbabilisticLearning.Agnostic
import Mathlib.Tactic

/-!
# Nagarajan–Kolter Uniform-Convergence Vacuity Wall & Three-Wall Synthesis (`StatisticalLearningBounds.NagarajanKolterWall`)

Formalizes the Nagarajan–Kolter (2019) uniform-convergence impossibility theorem and unites the
three structural boundary walls of finite-width statistical learning with the two `Becoming`
kernel non-entailment boundaries (`验 ⊭` and `独 ⊭`):

1. **Exact Nagarajan–Kolter Construction (`nagarajanKolter_uniform_convergence_vacuous_wall`):**
   - On `NKExample d = (ℝ × (Fin d → ℝ)) × Bool`, `nkDist d μ` generates `y ∈ {±1}` uniformly,
     signal coordinate `y * μ`, and symmetric `d`-dimensional Rademacher noise `x̃ ∈ {±1}^d`.
   - The sign-flipped twin map `nkTwinSample` (`((x₀, x̃), y) ↦ ((x₀, -x̃), y)`) is an involution
     preserving `(draws (nkDist d μ) m)` (`MeasurePreserving nkTwinSample`).
   - One-epoch linear SGD `A(S)` from `(0, 0)` with step size `η > 0` sets `w₀ = η * m * μ` and
     `w̃ = η • ∑ i, y_i • x̃_i`. In the regime `m * μ ^ 2 = d / 2` with `d ≥ max(6m/ε, 4m²/δ)`:
     with probability `≥ 1 - δ` over `S ~ D^m`, `A(S)` achieves `empRisk S = 0`, true test risk
     `risk D ≤ ε`, and yet `empRisk (nkTwinSample S) (nkLoss (A S)) = 1`.
   - Consequently, for ANY hypothesis set `H_S` covering SGD outputs with probability `≥ 1 - δ`,
     two-sided uniform convergence over `H_S` fails at gap `≥ 1 - ε` with probability `≥ 1 - 2 * δ`.
2. **Three-Wall Boundary Synthesis (`slb5_three_wall_boundary_synthesis`):**
   Named `structure : Prop` uniting:
   - Uniform-convergence vacuity (`nagarajanKolter_uniform_convergence_vacuous_wall`);
   - Static-regularizer impossibility (`NoStaticRegularizerWall`);
   - Uncoupled OOD deployment blindness (`ManifoldFlatnessDriftAndFiberWall` / `FiberSplit`);
   - Empirical prefix boundary `验 ⊭` (`Becoming.Kernel.Modal.agree_refutes_closed_cert`);
   - Law-to-normative boundary `独 ⊭` (`Becoming.Kernel.Modal.ParamIndep`).

What is not proved here: empirical correspondence of synthetic data models to real-world
benchmarks, distribution-dependent non-uniform bounds beyond `H_S`, and normative choices.
-/

namespace StatisticalLearningBounds.NagarajanKolterWall

open MeasureTheory ProbabilityTheory ProbabilisticLearning.Agnostic PassThrough
  StatisticalLearningBounds.VCRademacher StatisticalLearningBounds.UniformStability
  StatisticalLearningBounds.NoStaticRegularizerWall
  StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall
  Becoming.Kernel.Modal
open scoped BigOperators ENNReal
open Classical

/-! ## 1. Nagarajan–Kolter Distribution, Sign-Flipped Twin Sample, & Linear SGD -/

/-- Input space `(signal, d-dimensional noise)` for the Nagarajan–Kolter construction. -/
abbrev NKInput (d : ℕ) : Type := ℝ × (Fin d → ℝ)

/-- Labeled example `((x₀, x̃), y)` with Boolean label `y`. -/
abbrev NKExample (d : ℕ) : Type := NKInput d × Bool

/-- Discrete raw sample `(y, σ) ∈ Bool × (Fin d → Bool)`. -/
abbrev NKRaw (d : ℕ) : Type := Bool × (Fin d → Bool)

/-- Linear predictor weight `(w₀, w̃) ∈ ℝ × (Fin d → ℝ)`. -/
abbrev NKWeight (d : ℕ) : Type := ℝ × (Fin d → ℝ)

/-- Fair Rademacher coin measure `(1 / 2) • (δ_true + δ_false)` on `Bool`. -/
noncomputable def nkFairBit : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

theorem nkFairBit_isProb : IsProbabilityMeasure nkFairBit := by
  refine ⟨?_⟩
  simp only [nkFairBit, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  have h11 : (1 : ℝ≥0∞) + 1 = 2 := one_add_one_eq_two
  rw [h11, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem nkFairBit_map_not : Measure.map Bool.not nkFairBit = nkFairBit := by
  refine Measure.ext fun s _ => ?_
  rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  simp only [nkFairBit, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.mem_preimage, Bool.not_true,
    Bool.not_false, Set.indicator_apply]
  split_ifs <;> simp [add_comm]

theorem nkFairBit_integral (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂nkFairBit = (1 / 2 : ℝ) * (f true + f false) := by
  rw [nkFairBit, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]

/-- Product discrete law generating independent `y` and `d` Rademacher noise signs. -/
noncomputable def nkRawLaw (d : ℕ) : Measure (NKRaw d) :=
  nkFairBit.prod (draws nkFairBit d)

/-- Embed discrete raw coin tuple `(y, σ)` into `((±μ, (±1)^d), y)`. -/
def nkEmbed (d : ℕ) (μ : ℝ) (raw : NKRaw d) : NKExample d :=
  ((rademacherSign raw.1 * μ, fun k => rademacherSign (raw.2 k)), raw.1)

/-- Sample-wise embedding `(Fin m → NKRaw d) → (Fin m → NKExample d)`. -/
def nkSampleEmbed (d m : ℕ) (μ : ℝ) (raw : Fin m → NKRaw d) : Fin m → NKExample d :=
  fun i => nkEmbed d μ (raw i)

/-- Nagarajan–Kolter population measure `D` on `NKExample d`. -/
noncomputable def nkDist (d : ℕ) (μ : ℝ) : Measure (NKExample d) :=
  Measure.map (nkEmbed d μ) (nkRawLaw d)

/-- Noise-negated twin example `((x₀, -x̃), y)` preserving label and signal coordinate. -/
def nkNegateExample {d : ℕ} (z : NKExample d) : NKExample d :=
  ((z.1.1, -z.1.2), z.2)

/-- Sign-flipped twin sample `S_neg` obtained by negating the noise component of each entry. -/
def nkTwinSample {d m : ℕ} (S : Fin m → NKExample d) : Fin m → NKExample d :=
  fun i => nkNegateExample (S i)

theorem nkTwinSample_involutive {d m : ℕ} (S : Fin m → NKExample d) :
    nkTwinSample (nkTwinSample S) = S := by
  funext i
  simp [nkTwinSample, nkNegateExample]

theorem nkNegateExample_measurable (d : ℕ) :
    Measurable (nkNegateExample (d := d)) := by
  refine Measurable.prodMk (Measurable.prodMk (measurable_fst.comp measurable_fst) ?_) measurable_snd
  refine measurable_pi_iff.mpr fun k => ?_
  exact continuous_neg.measurable.comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))

theorem nkTwinSample_measurable (d m : ℕ) :
    Measurable (nkTwinSample (d := d) (m := m)) :=
  measurable_pi_iff.mpr fun i => (nkNegateExample_measurable d).comp (measurable_pi_apply i)

theorem nkNegateExample_measurePreserving (d : ℕ) (μ : ℝ) :
    MeasurePreserving (nkNegateExample (d := d)) (nkDist d μ) (nkDist d μ) := by
  haveI : IsProbabilityMeasure nkFairBit := nkFairBit_isProb
  refine ⟨nkNegateExample_measurable d, ?_⟩
  let flipRaw : NKRaw d → NKRaw d := fun raw => (raw.1, fun k => !(raw.2 k))
  have hFlipNoise : MeasurePreserving (fun (σ : Fin d → Bool) (k : Fin d) => !(σ k))
      (draws nkFairBit d) (draws nkFairBit d) :=
    measurePreserving_pi (fun _ : Fin d => nkFairBit) (fun _ : Fin d => nkFairBit)
      (fun _ => ⟨measurable_of_finite _, nkFairBit_map_not⟩)
  have hFlipRaw : MeasurePreserving flipRaw (nkRawLaw d) (nkRawLaw d) :=
    (MeasurePreserving.id nkFairBit).prod hFlipNoise
  have hComp : nkNegateExample ∘ nkEmbed d μ = nkEmbed d μ ∘ flipRaw := by
    funext raw
    dsimp only [Function.comp_def, nkNegateExample, nkEmbed, flipRaw]
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext k
        simp [rademacherSign_not]
    · rfl
  unfold nkDist
  rw [Measure.map_map (nkNegateExample_measurable d) (measurable_of_finite _), hComp,
    ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hFlipRaw.map_eq]

theorem nkTwinSample_measurePreserving (d m : ℕ) (μ : ℝ) :
    MeasurePreserving (nkTwinSample (d := d) (m := m)) (draws (nkDist d μ) m) (draws (nkDist d μ) m) := by
  haveI : IsProbabilityMeasure nkFairBit := nkFairBit_isProb
  haveI : IsProbabilityMeasure (nkRawLaw d) := by
    unfold nkRawLaw
    infer_instance
  haveI : IsProbabilityMeasure (nkDist d μ) := by
    unfold nkDist
    exact Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  exact measurePreserving_pi (fun _ : Fin m => nkDist d μ) (fun _ : Fin m => nkDist d μ)
    (fun _ => nkNegateExample_measurePreserving d μ)

theorem nkSampleEmbed_measurePreserving (d m : ℕ) (μ : ℝ) :
    MeasurePreserving (nkSampleEmbed d m μ) (draws (nkRawLaw d) m) (draws (nkDist d μ) m) := by
  haveI : IsProbabilityMeasure nkFairBit := nkFairBit_isProb
  haveI : IsProbabilityMeasure (nkRawLaw d) := by
    unfold nkRawLaw
    infer_instance
  haveI : IsProbabilityMeasure (nkDist d μ) := by
    unfold nkDist
    exact Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  exact measurePreserving_pi (fun _ : Fin m => nkRawLaw d) (fun _ : Fin m => nkDist d μ)
    (fun _ => ⟨measurable_of_finite _, rfl⟩)

/-- Linear score `w₀ * x₀ + ⟨w̃, x̃⟩`. -/
def nkScore {d : ℕ} (w : NKWeight d) (x : NKInput d) : ℝ :=
  w.1 * x.1 + eucDot w.2 x.2

/-- `0-1` classification error of linear weight `w` on `z = ((x₀, x̃), y)`. -/
noncomputable def nkLoss {d : ℕ} (w : NKWeight d) (z : NKExample d) : ℝ :=
  if 0 < rademacherSign z.2 * nkScore w z.1 then 0 else 1

theorem nkLoss_mem_Icc {d : ℕ} (w : NKWeight d) (z : NKExample d) :
    nkLoss w z ∈ Set.Icc 0 1 := by
  unfold nkLoss
  split_ifs <;> norm_num

/-- One SGD step on the linear correlation loss `-(y * nkScore w x)` with step size `η`. -/
def nkSGDStep {d : ℕ} (η : ℝ) (z : NKExample d) (w : NKWeight d) : NKWeight d :=
  (w.1 + η * (rademacherSign z.2 * z.1.1), w.2 + η • (rademacherSign z.2 • z.1.2))

/-- Output of one epoch of SGD over `i : Fin m` starting from `(0, 0)`. -/
def nkSGDOutput {d m : ℕ} (η : ℝ) (S : Fin m → NKExample d) : NKWeight d :=
  Fin.foldl m (fun w i => nkSGDStep η (S i) w) (0, 0)

theorem nkSGDOutput_eq_sum {d m : ℕ} (η : ℝ) (S : Fin m → NKExample d) :
    nkSGDOutput η S =
      (η * ∑ i : Fin m, rademacherSign (S i).2 * (S i).1.1,
       η • ∑ i : Fin m, rademacherSign (S i).2 • (S i).1.2) := by
  have hPrefix : ∀ (k : ℕ) (hk : k ≤ m),
      Fin.foldl k (fun w (i : Fin k) => nkSGDStep η (S ⟨i.1, i.2.trans_le hk⟩) w) (0, 0) =
        (η * ∑ i ∈ Finset.range k,
            if h : i < m then rademacherSign (S ⟨i, h⟩).2 * (S ⟨i, h⟩).1.1 else 0,
         η • ∑ i ∈ Finset.range k,
            if h : i < m then rademacherSign (S ⟨i, h⟩).2 • (S ⟨i, h⟩).1.2 else 0) := by
    intro k hk
    induction k with
    | zero =>
      simp [Fin.foldl_zero]
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      have hkm : k < m := hk
      have hPrev := ih hkm.le
      have hCongr : Fin.foldl k (fun w (i : Fin k) =>
            nkSGDStep η (S ⟨(Fin.castSucc i).1, (Fin.castSucc i).2.trans_le hk⟩) w) (0, 0) =
          Fin.foldl k (fun w (i : Fin k) => nkSGDStep η (S ⟨i.1, i.2.trans_le hkm.le⟩) w) (0, 0) :=
        rfl
      have hLastEq : S ⟨(Fin.last k).1, (Fin.last k).2.trans_le hk⟩ = S ⟨k, hkm⟩ :=
        congrArg S (Fin.ext (Fin.val_last k))
      rw [hCongr, hPrev, hLastEq]
      unfold nkSGDStep
      apply Prod.ext
      · dsimp only
        rw [Finset.sum_range_succ, dif_pos hkm]
        ring
      · dsimp only
        rw [Finset.sum_range_succ, dif_pos hkm, smul_add]
  have hFull := hPrefix m le_rfl
  change nkSGDOutput η S = _
  unfold nkSGDOutput
  rw [hFull]
  apply Prod.ext
  · dsimp only
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  · dsimp only
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]

theorem nkSGDOutput_measurable {d m : ℕ} (η : ℝ) :
    Measurable (nkSGDOutput (d := d) (m := m) η) := by
  have hEq : nkSGDOutput (d := d) (m := m) η =
      fun S => (η * ∑ i : Fin m, rademacherSign (S i).2 * (S i).1.1,
        η • ∑ i : Fin m, rademacherSign (S i).2 • (S i).1.2) := by
    funext S
    exact nkSGDOutput_eq_sum η S
  rw [hEq]
  refine Measurable.prodMk ?_ ?_
  · refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
    have hS : Measurable (fun S : Fin m → NKExample d => S i) := measurable_pi_apply i
    exact ((measurable_of_finite rademacherSign).comp (measurable_snd.comp hS)).mul
      (measurable_fst.comp (measurable_fst.comp hS))
  · refine measurable_pi_iff.mpr fun k => measurable_const.mul ?_
    have hSum : (fun S : Fin m → NKExample d =>
        (∑ i : Fin m, rademacherSign (S i).2 • (S i).1.2) k) =
        fun S : Fin m → NKExample d =>
          ∑ i : Fin m, rademacherSign (S i).2 * (S i).1.2 k := by
      funext S
      simp [Finset.sum_apply]
    rw [hSum]
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hS : Measurable (fun S : Fin m → NKExample d => S i) := measurable_pi_apply i
    exact ((measurable_of_finite rademacherSign).comp (measurable_snd.comp hS)).mul
      ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_fst.comp hS)))

theorem nkLoss_joint_measurable (d : ℕ) :
    Measurable (fun p : NKWeight d × NKExample d => nkLoss p.1 p.2) := by
  unfold nkLoss nkScore eucDot
  have hScore : Measurable (fun p : NKWeight d × NKExample d =>
      rademacherSign p.2.2 * (p.1.1 * p.2.1.1 + ∑ k : Fin d, p.1.2 k * p.2.1.2 k)) := by
    refine ((measurable_of_finite rademacherSign).comp (measurable_snd.comp measurable_snd)).mul ?_
    refine ((measurable_fst.comp measurable_fst).mul
      (measurable_fst.comp (measurable_fst.comp measurable_snd))).add ?_
    exact Finset.measurable_sum Finset.univ fun k _ =>
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  exact Measurable.ite (measurableSet_lt measurable_const hScore) measurable_const measurable_const

/-! ## 2. Second-Moment Integrals & Finite-Sample Concentration -/

theorem nk_rademacher_sq (b : Bool) : rademacherSign b * rademacherSign b = 1 := by
  cases b <;> norm_num [rademacherSign]

theorem nk_noise_sq_integral {d : ℕ} (wNoise : Fin d → ℝ) :
    ∫ σ : Fin d → Bool, (∑ k : Fin d, wNoise k * rademacherSign (σ k)) ^ 2 ∂(draws nkFairBit d) =
      eucSqNorm wNoise := by
  haveI : IsProbabilityMeasure nkFairBit := nkFairBit_isProb
  have hSq : (fun σ : Fin d → Bool => (∑ k : Fin d, wNoise k * rademacherSign (σ k)) ^ 2) =
      fun σ => ∑ k : Fin d, ∑ k' : Fin d,
        wNoise k * wNoise k' * (rademacherSign (σ k) * rademacherSign (σ k')) := by
    funext σ
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => by ring
  rw [hSq, integral_finsetSum Finset.univ fun k _ => Integrable.of_finite]
  have hInner : ∀ k : Fin d,
      (∫ σ : Fin d → Bool, ∑ k' : Fin d,
        wNoise k * wNoise k' * (rademacherSign (σ k) * rademacherSign (σ k')) ∂(draws nkFairBit d)) =
        wNoise k * wNoise k := by
    intro k
    rw [integral_finsetSum Finset.univ fun k' _ => Integrable.of_finite]
    have hDiag : ∀ k' : Fin d,
        (∫ σ : Fin d → Bool, wNoise k * wNoise k' * (rademacherSign (σ k) * rademacherSign (σ k'))
          ∂(draws nkFairBit d)) = if k' = k then wNoise k * wNoise k else 0 := by
      intro k'
      by_cases hkk' : k' = k
      · subst hkk'
        simp only [ite_true, nk_rademacher_sq, mul_one, integral_const, probReal_univ, smul_eq_mul,
          one_mul]
      · simp only [hkk', ite_false]
        let flipK : (Fin d → Bool) → (Fin d → Bool) :=
          fun σ j => (if j = k then Bool.not else id) (σ j)
        have hmp : MeasurePreserving flipK (draws nkFairBit d) (draws nkFairBit d) := by
          refine measurePreserving_pi (fun _ : Fin d => nkFairBit) (fun _ : Fin d => nkFairBit)
            fun j => ?_
          by_cases hj : j = k
          · simp only [hj, ↓reduceIte]
            exact ⟨measurable_of_finite _, nkFairBit_map_not⟩
          · simp only [hj, ↓reduceIte]
            exact MeasurePreserving.id nkFairBit
        have hFlipInt :
            (∫ σ : Fin d → Bool, wNoise k * wNoise k' * (rademacherSign (σ k) * rademacherSign (σ k'))
              ∂(draws nkFairBit d)) =
            ∫ σ : Fin d → Bool,
              -(wNoise k * wNoise k' * (rademacherSign (σ k) * rademacherSign (σ k')))
              ∂(draws nkFairBit d) := by
          let fFlip : (Fin d → Bool) → ℝ := fun τ =>
            wNoise k * wNoise k' * (rademacherSign (τ k) * rademacherSign (τ k'))
          calc
            ∫ σ : Fin d → Bool, fFlip σ ∂(draws nkFairBit d)
              = ∫ σ : Fin d → Bool, fFlip σ ∂(Measure.map flipK (draws nkFairBit d)) := by
                  rw [hmp.map_eq]
            _ = ∫ σ : Fin d → Bool, fFlip (flipK σ) ∂(draws nkFairBit d) :=
                  integral_map hmp.measurable.aemeasurable (measurable_of_finite fFlip).aestronglyMeasurable
            _ = ∫ σ : Fin d → Bool, -fFlip σ ∂(draws nkFairBit d) := by
                refine integral_congr_ae (ae_of_all _ fun σ => ?_)
                dsimp only [fFlip]
                simp only [flipK, ↓reduceIte, hkk', rademacherSign_not, id_eq]
                ring
        rw [integral_neg] at hFlipInt
        linarith
    simp_rw [hDiag]
    simp
  simp_rw [hInner]
  rfl

theorem nk_risk_le_of_w {d : ℕ} {μ w₀ : ℝ} (hMu : 0 < μ) (hw₀ : 0 < w₀) (wNoise : Fin d → ℝ) :
    risk (nkDist d μ) (nkLoss (w₀, wNoise)) ≤ eucSqNorm wNoise / (w₀ * μ) ^ 2 := by
  haveI : IsProbabilityMeasure nkFairBit := nkFairBit_isProb
  haveI : IsProbabilityMeasure (nkRawLaw d) := by
    unfold nkRawLaw
    infer_instance
  have hIntEq : risk (nkDist d μ) (nkLoss (w₀, wNoise)) =
      ∫ raw : NKRaw d, nkLoss (w₀, wNoise) (nkEmbed d μ raw) ∂(nkRawLaw d) := by
    unfold risk nkDist
    have hLossMeas : Measurable (nkLoss (w₀, wNoise)) :=
      (nkLoss_joint_measurable d).comp (measurable_const.prodMk measurable_id)
    exact integral_map (measurable_of_finite _).aemeasurable hLossMeas.aestronglyMeasurable
  have hDenPos : 0 < (w₀ * μ) ^ 2 := sq_pos_of_pos (mul_pos hw₀ hMu)
  have hPointwise : ∀ raw : NKRaw d,
      nkLoss (w₀, wNoise) (nkEmbed d μ raw) ≤
        (∑ k : Fin d, wNoise k * rademacherSign (raw.2 k)) ^ 2 / (w₀ * μ) ^ 2 := by
    intro raw
    unfold nkLoss
    by_cases hPos : 0 < rademacherSign (nkEmbed d μ raw).2 *
        nkScore (w₀, wNoise) (nkEmbed d μ raw).1
    · rw [if_pos hPos]
      exact div_nonneg (sq_nonneg _) hDenPos.le
    · rw [if_neg hPos]
      have hLe0 : rademacherSign raw.1 *
          (w₀ * (rademacherSign raw.1 * μ) +
            eucDot wNoise (fun k => rademacherSign (raw.2 k))) ≤ 0 := by
        simpa [nkEmbed, nkScore] using not_lt.mp hPos
      have hExpand : rademacherSign raw.1 * (w₀ * (rademacherSign raw.1 * μ)) = w₀ * μ := by
        calc
          rademacherSign raw.1 * (w₀ * (rademacherSign raw.1 * μ))
            = w₀ * μ * (rademacherSign raw.1 * rademacherSign raw.1) := by ring
          _ = w₀ * μ := by rw [nk_rademacher_sq, mul_one]
      rw [mul_add, hExpand] at hLe0
      have hAbsDot : w₀ * μ ≤ |eucDot wNoise (fun k => rademacherSign (raw.2 k))| := by
        have hNegDot : w₀ * μ ≤ -(rademacherSign raw.1 * eucDot wNoise (fun k => rademacherSign (raw.2 k))) := by
          linarith
        have hSignAbs : |rademacherSign raw.1| = 1 := by
          cases raw.1 <;> norm_num [rademacherSign]
        calc
          w₀ * μ ≤ -(rademacherSign raw.1 * eucDot wNoise (fun k => rademacherSign (raw.2 k))) := hNegDot
          _ ≤ |rademacherSign raw.1 * eucDot wNoise (fun k => rademacherSign (raw.2 k))| := neg_le_abs _
          _ = |rademacherSign raw.1| * |eucDot wNoise (fun k => rademacherSign (raw.2 k))| := abs_mul _ _
          _ = |eucDot wNoise (fun k => rademacherSign (raw.2 k))| := by rw [hSignAbs, one_mul]
      have hSqLe : (w₀ * μ) ^ 2 ≤ (∑ k : Fin d, wNoise k * rademacherSign (raw.2 k)) ^ 2 := by
        have h1 := sq_le_sq' (by linarith [mul_pos hw₀ hMu, abs_nonneg (eucDot wNoise (fun k => rademacherSign (raw.2 k)))]) hAbsDot
        simpa [eucDot, sq_abs] using h1
      exact (one_le_div hDenPos).mpr hSqLe
  rw [hIntEq]
  calc
    ∫ raw : NKRaw d, nkLoss (w₀, wNoise) (nkEmbed d μ raw) ∂(nkRawLaw d)
      ≤ ∫ raw : NKRaw d,
          (∑ k : Fin d, wNoise k * rademacherSign (raw.2 k)) ^ 2 / (w₀ * μ) ^ 2 ∂(nkRawLaw d) :=
        integral_mono_of_nonneg (ae_of_all _ fun raw => (nkLoss_mem_Icc (w₀, wNoise) _).1)
          Integrable.of_finite (ae_of_all _ hPointwise)
    _ = (∫ raw : NKRaw d, (∑ k : Fin d, wNoise k * rademacherSign (raw.2 k)) ^ 2 ∂(nkRawLaw d)) /
          (w₀ * μ) ^ 2 := integral_div _ _
    _ = eucSqNorm wNoise / (w₀ * μ) ^ 2 := by
        congr 1
        unfold nkRawLaw
        rw [integral_prod _ Integrable.of_finite]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        exact nk_noise_sq_integral wNoise

/-- Cross-correlation sum `∑_{j ≠ i} y_i y_j ⟨x̃_i, x̃_j⟩` on raw draws. -/
def nkCross {d m : ℕ} (i : Fin m) (raw : Fin m → NKRaw d) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    rademacherSign (raw i).1 * rademacherSign (raw j).1 *
      ∑ k : Fin d, rademacherSign ((raw i).2 k) * rademacherSign ((raw j).2 k)

/-- Single coordinate-and-example summand in `(nkCross i raw) ^ 2`. -/
def nkCrossTerm {d m : ℕ} (i j : Fin m) (k : Fin d) (raw : Fin m → NKRaw d) : ℝ :=
  rademacherSign (raw i).1 * rademacherSign (raw j).1 *
    (rademacherSign ((raw i).2 k) * rademacherSign ((raw j).2 k))

theorem nk_cross_term_diag {d m : ℕ} (i j : Fin m) (k : Fin d) :
    ∫ raw : Fin m → NKRaw d, nkCrossTerm i j k raw * nkCrossTerm i j k raw ∂(draws (nkRawLaw d) m) = 1 := by
  haveI : IsProbabilityMeasure nkFairBit := nkFairBit_isProb
  haveI : IsProbabilityMeasure (nkRawLaw d) := by
    unfold nkRawLaw
    infer_instance
  have hOne : (fun raw : Fin m → NKRaw d => nkCrossTerm i j k raw * nkCrossTerm i j k raw) =
      fun _ => (1 : ℝ) := by
    funext raw
    dsimp only [nkCrossTerm]
    calc
      (rademacherSign (raw i).1 * rademacherSign (raw j).1 *
          (rademacherSign ((raw i).2 k) * rademacherSign ((raw j).2 k))) *
        (rademacherSign (raw i).1 * rademacherSign (raw j).1 *
          (rademacherSign ((raw i).2 k) * rademacherSign ((raw j).2 k)))
        = (rademacherSign (raw i).1 * rademacherSign (raw i).1) *
            (rademacherSign (raw j).1 * rademacherSign (raw j).1) *
            ((rademacherSign ((raw i).2 k) * rademacherSign ((raw i).2 k)) *
              (rademacherSign ((raw j).2 k) * rademacherSign ((raw j).2 k))) := by ring
      _ = 1 := by simp [nk_rademacher_sq]
  rw [hOne, integral_const, probReal_univ, smul_eq_mul, mul_one]

theorem nk_cross_term_off_diag_noise {d m : ℕ} {i j : Fin m} {k k' : Fin d}
    (hji : j ≠ i) (hkk' : k' ≠ k) :
    ∫ raw : Fin m → NKRaw d, nkCrossTerm i j k raw * nkCrossTerm i j k' raw ∂(draws (nkRawLaw d) m) = 0 := by
  haveI : IsProbabilityMeasure nkFairBit := nkFairBit_isProb
  haveI : IsProbabilityMeasure (nkRawLaw d) := by
    unfold nkRawLaw
    infer_instance
  let flipNoiseK : NKRaw d → NKRaw d :=
    fun r => (r.1, fun t => (if t = k then Bool.not else id) (r.2 t))
  have hmpNoise : MeasurePreserving flipNoiseK (nkRawLaw d) (nkRawLaw d) := by
    unfold nkRawLaw
    change MeasurePreserving (Prod.map id fun σ : Fin d → Bool => fun t => (if t = k then Bool.not else id) (σ t))
      (nkFairBit.prod (draws nkFairBit d)) (nkFairBit.prod (draws nkFairBit d))
    refine (MeasurePreserving.id nkFairBit).prod ?_
    refine measurePreserving_pi (fun _ : Fin d => nkFairBit) (fun _ : Fin d => nkFairBit)
      fun t => ?_
    by_cases htk : t = k
    · simp only [htk, ↓reduceIte]
      exact ⟨measurable_of_finite _, nkFairBit_map_not⟩
    · simp only [htk, ↓reduceIte]
      exact MeasurePreserving.id nkFairBit
  let flipCoord : (Fin m → NKRaw d) → (Fin m → NKRaw d) :=
    fun raw l => (if l = j then flipNoiseK else id) (raw l)
  have hmp : MeasurePreserving flipCoord (draws (nkRawLaw d) m) (draws (nkRawLaw d) m) := by
    refine measurePreserving_pi (fun _ : Fin m => nkRawLaw d) (fun _ : Fin m => nkRawLaw d)
      fun l => ?_
    by_cases hlj : l = j
    · simp only [hlj, ↓reduceIte]
      exact hmpNoise
    · simp only [hlj, ↓reduceIte]
      exact MeasurePreserving.id (nkRawLaw d)
  have hFlipEq : ∀ raw : Fin m → NKRaw d,
      nkCrossTerm i j k (flipCoord raw) * nkCrossTerm i j k' (flipCoord raw) =
        -(nkCrossTerm i j k raw * nkCrossTerm i j k' raw) := by
    intro raw
    have hiEq : flipCoord raw i = raw i := by simp [flipCoord, hji.symm]
    have hj1 : (flipCoord raw j).1 = (raw j).1 := by simp [flipCoord, flipNoiseK]
    have hjk : (flipCoord raw j).2 k = !((raw j).2 k) := by simp [flipCoord, flipNoiseK]
    have hjk' : (flipCoord raw j).2 k' = (raw j).2 k' := by simp [flipCoord, flipNoiseK, hkk']
    dsimp only [nkCrossTerm]
    rw [hiEq, hj1, hjk, hjk', rademacherSign_not]
    ring
  let fFlip : (Fin m → NKRaw d) → ℝ := fun r => nkCrossTerm i j k r * nkCrossTerm i j k' r
  have hNegInt :
      (∫ raw : Fin m → NKRaw d, fFlip raw ∂(draws (nkRawLaw d) m)) =
        ∫ raw : Fin m → NKRaw d, -fFlip raw ∂(draws (nkRawLaw d) m) := by
    calc
      ∫ raw : Fin m → NKRaw d, fFlip raw ∂(draws (nkRawLaw d) m)
        = ∫ raw : Fin m → NKRaw d, fFlip raw ∂(Measure.map flipCoord (draws (nkRawLaw d) m)) := by
            rw [hmp.map_eq]
      _ = ∫ raw : Fin m → NKRaw d, fFlip (flipCoord raw) ∂(draws (nkRawLaw d) m) :=
            integral_map hmp.measurable.aemeasurable (measurable_of_finite fFlip).aestronglyMeasurable
      _ = ∫ raw : Fin m → NKRaw d, -fFlip raw ∂(draws (nkRawLaw d) m) :=
            integral_congr_ae (ae_of_all _ hFlipEq)
  rw [integral_neg] at hNegInt
  linarith

theorem nk_cross_term_off_diag_sample {d m : ℕ} {i j j' : Fin m}
    (hji : j ≠ i) (hjj' : j' ≠ j) :
    ∫ raw : Fin m → NKRaw d,
      (∑ k : Fin d, ∑ k' : Fin d, nkCrossTerm i j k raw * nkCrossTerm i j' k' raw)
      ∂(draws (nkRawLaw d) m) = 0 := by
  haveI : IsProbabilityMeasure nkFairBit := nkFairBit_isProb
  haveI : IsProbabilityMeasure (nkRawLaw d) := by
    unfold nkRawLaw
    infer_instance
  let flipLabel : NKRaw d → NKRaw d := fun r => (!(r.1), r.2)
  have hmpNot : MeasurePreserving Bool.not nkFairBit nkFairBit :=
    ⟨measurable_of_finite _, nkFairBit_map_not⟩
  have hmpLabel : MeasurePreserving flipLabel (nkRawLaw d) (nkRawLaw d) := by
    unfold nkRawLaw
    change MeasurePreserving (Prod.map Bool.not id) (nkFairBit.prod (draws nkFairBit d))
      (nkFairBit.prod (draws nkFairBit d))
    exact hmpNot.prod (MeasurePreserving.id (draws nkFairBit d))
  let flipCoord : (Fin m → NKRaw d) → (Fin m → NKRaw d) :=
    fun raw l => (if l = j then flipLabel else id) (raw l)
  have hmp : MeasurePreserving flipCoord (draws (nkRawLaw d) m) (draws (nkRawLaw d) m) := by
    refine measurePreserving_pi (fun _ : Fin m => nkRawLaw d) (fun _ : Fin m => nkRawLaw d)
      fun l => ?_
    by_cases hlj : l = j
    · simp only [hlj, ↓reduceIte]
      exact hmpLabel
    · simp only [hlj, ↓reduceIte]
      exact MeasurePreserving.id (nkRawLaw d)
  have hFlipEq : ∀ raw : Fin m → NKRaw d,
      (∑ k : Fin d, ∑ k' : Fin d, nkCrossTerm i j k (flipCoord raw) * nkCrossTerm i j' k' (flipCoord raw)) =
        -(∑ k : Fin d, ∑ k' : Fin d, nkCrossTerm i j k raw * nkCrossTerm i j' k' raw) := by
    intro raw
    have hiEq : flipCoord raw i = raw i := by simp [flipCoord, hji.symm]
    have hj'Eq : flipCoord raw j' = raw j' := by simp [flipCoord, hjj']
    have hj1 : (flipCoord raw j).1 = !((raw j).1) := by simp [flipCoord, flipLabel]
    have hj2 : (flipCoord raw j).2 = (raw j).2 := by simp [flipCoord, flipLabel]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k' _ => ?_
    dsimp only [nkCrossTerm]
    rw [hiEq, hj'Eq, hj1, hj2, rademacherSign_not]
    ring
  let fFlip : (Fin m → NKRaw d) → ℝ :=
    fun r => ∑ k : Fin d, ∑ k' : Fin d, nkCrossTerm i j k r * nkCrossTerm i j' k' r
  have hNegInt :
      (∫ raw : Fin m → NKRaw d, fFlip raw ∂(draws (nkRawLaw d) m)) =
        ∫ raw : Fin m → NKRaw d, -fFlip raw ∂(draws (nkRawLaw d) m) := by
    calc
      ∫ raw : Fin m → NKRaw d, fFlip raw ∂(draws (nkRawLaw d) m)
        = ∫ raw : Fin m → NKRaw d, fFlip raw ∂(Measure.map flipCoord (draws (nkRawLaw d) m)) := by
            rw [hmp.map_eq]
      _ = ∫ raw : Fin m → NKRaw d, fFlip (flipCoord raw) ∂(draws (nkRawLaw d) m) :=
            integral_map hmp.measurable.aemeasurable (measurable_of_finite fFlip).aestronglyMeasurable
      _ = ∫ raw : Fin m → NKRaw d, -fFlip raw ∂(draws (nkRawLaw d) m) :=
            integral_congr_ae (ae_of_all _ hFlipEq)
  rw [integral_neg] at hNegInt
  linarith

theorem nk_cross_sq_integral {d m : ℕ} (i : Fin m) :
    ∫ raw : Fin m → NKRaw d, (nkCross i raw) ^ 2 ∂(draws (nkRawLaw d) m) =
      ((m - 1 : ℕ) : ℝ) * (d : ℝ) := by
  haveI : IsProbabilityMeasure nkFairBit := nkFairBit_isProb
  haveI : IsProbabilityMeasure (nkRawLaw d) := by
    unfold nkRawLaw
    infer_instance
  have hSq : (fun raw : Fin m → NKRaw d => (nkCross i raw) ^ 2) =
      fun raw => ∑ j ∈ Finset.univ.erase i, ∑ j' ∈ Finset.univ.erase i,
        ∑ k : Fin d, ∑ k' : Fin d, nkCrossTerm i j k raw * nkCrossTerm i j' k' raw := by
    funext raw
    have hCrossEq : nkCross i raw =
        ∑ j ∈ Finset.univ.erase i, ∑ k : Fin d, nkCrossTerm i j k raw := by
      unfold nkCross
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      rfl
    rw [hCrossEq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [hSq, integral_finsetSum _ fun j _ => Integrable.of_finite]
  have hOuter : ∀ j ∈ Finset.univ.erase i,
      (∫ raw : Fin m → NKRaw d, ∑ j' ∈ Finset.univ.erase i, ∑ k : Fin d, ∑ k' : Fin d,
        nkCrossTerm i j k raw * nkCrossTerm i j' k' raw ∂(draws (nkRawLaw d) m)) = (d : ℝ) := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [integral_finsetSum _ fun j' _ => Integrable.of_finite]
    have hMid : ∀ j' ∈ Finset.univ.erase i,
        (∫ raw : Fin m → NKRaw d, ∑ k : Fin d, ∑ k' : Fin d,
          nkCrossTerm i j k raw * nkCrossTerm i j' k' raw ∂(draws (nkRawLaw d) m)) =
          if j' = j then (d : ℝ) else 0 := by
      intro j' hj'
      by_cases hjj' : j' = j
      · subst j'
        simp only [ite_true]
        rw [integral_finsetSum Finset.univ fun k _ => Integrable.of_finite]
        have hK : ∀ k : Fin d,
            (∫ raw : Fin m → NKRaw d, ∑ k' : Fin d,
              nkCrossTerm i j k raw * nkCrossTerm i j k' raw ∂(draws (nkRawLaw d) m)) = 1 := by
          intro k
          rw [integral_finsetSum Finset.univ fun k' _ => Integrable.of_finite]
          have hKK' : ∀ k' : Fin d,
              (∫ raw : Fin m → NKRaw d, nkCrossTerm i j k raw * nkCrossTerm i j k' raw
                ∂(draws (nkRawLaw d) m)) = if k' = k then 1 else 0 := by
            intro k'
            by_cases hkk' : k' = k
            · subst k'
              simp only [ite_true]
              exact nk_cross_term_diag i j k
            · simp only [hkk', ite_false]
              exact nk_cross_term_off_diag_noise hji hkk'
          simp_rw [hKK']
          simp
        simp_rw [hK]
        simp
      · simp only [hjj', ite_false]
        exact nk_cross_term_off_diag_sample hji hjj'
    rw [Finset.sum_congr rfl hMid]
    simp [hj]
  rw [Finset.sum_congr rfl hOuter]
  simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Fintype.card_fin,
    nsmul_eq_mul]

theorem nk_measureReal_iUnion_fin_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ} (E : Fin m → Set Ω) :
    P.real (⋃ i : Fin m, E i) ≤ ∑ i : Fin m, P.real (E i) := by
  have hSub : ∀ s : Finset (Fin m), P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [measureReal_empty]
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
  simpa using hSub Finset.univ

/-! ## 3. Nagarajan–Kolter Uniform-Convergence Vacuity Wall -/

/-- Named Prop structure witnessing the Nagarajan–Kolter uniform-convergence vacuity wall at
dimension `d ≥ 1`, signal scale `μ > 0`, sample size `m ≥ 1`, test-risk tolerance `ε`, failure
probability `δ`, and SGD step `η`. -/
structure NagarajanKolterWallWitness (m d : ℕ) (μ ε δ η : ℝ) : Prop where
  dim_ge_one : 1 ≤ d
  mu_gt_zero : 0 < μ
  twin_measure_preserving :
    MeasurePreserving (nkTwinSample (d := d) (m := m))
      (draws (nkDist d μ) m) (draws (nkDist d μ) m)
  twin_involutive :
    ∀ S : Fin m → NKExample d, nkTwinSample (nkTwinSample S) = S
  sgd_separates_twin_high_prob :
    1 - δ ≤ (draws (nkDist d μ) m).real
      {S | empRisk S (nkLoss (nkSGDOutput η S)) = 0 ∧
        risk (nkDist d μ) (nkLoss (nkSGDOutput η S)) ≤ ε ∧
        empRisk (nkTwinSample S) (nkLoss (nkSGDOutput η S)) = 1}
  uniform_convergence_vacuous :
    ∀ (H_S : Set (NKWeight d)),
      MeasurableSet {S : Fin m → NKExample d | nkSGDOutput η S ∈ H_S} →
      1 - δ ≤ (draws (nkDist d μ) m).real {S | nkSGDOutput η S ∈ H_S} →
      1 - 2 * δ ≤ (draws (nkDist d μ) m).real
        {S' | ∃ w ∈ H_S, 1 - ε ≤
          |empRisk S' (nkLoss w) - risk (nkDist d μ) (nkLoss w)|}

/-- **Nagarajan–Kolter Uniform-Convergence Vacuity Wall (`nagarajanKolter_uniform_convergence_vacuous_wall`):**
For every sample size `m ≥ 1`, accuracy `ε ∈ (0, 1/2)`, confidence `δ ∈ (0, 1/2)`, and SGD step
size `η > 0`, there exists dimension `d ≥ 1` and signal scale `μ > 0` such that:
1. `nkTwinSample` preserves `draws (nkDist d μ) m` and is an involution;
2. With probability `≥ 1 - δ`, 1-epoch SGD output `A(S)` achieves `empRisk S = 0`, true test risk
   `risk D ≤ ε`, and `empRisk S_neg = 1` on the sign-flipped twin sample `S_neg = nkTwinSample S`;
3. For ANY hypothesis set `H_S` covering high-probability SGD outputs (`≥ 1 - δ`), two-sided
   uniform convergence over `H_S` fails by at least `1 - ε` with probability `≥ 1 - 2 * δ`. -/
theorem nagarajanKolter_uniform_convergence_vacuous_wall
    (m : ℕ) (ε δ η : ℝ) (hm : 1 ≤ m) (hεPos : 0 < ε) (hεHalf : ε < 1 / 2)
    (hδPos : 0 < δ) (hδHalf : δ < 1 / 2) (hηPos : 0 < η) :
    ∃ (d : ℕ) (μ : ℝ), NagarajanKolterWallWitness m d μ ε δ η := by
  let _ := hεHalf
  let _ := hδHalf
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let d : ℕ := max 1 (Nat.ceil (max (6 * (m : ℝ) / ε) (4 * (m : ℝ) ^ 2 / δ)))
  have hdGe1 : 1 ≤ d := le_max_left 1 _
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdCeilLe : Nat.ceil (max (6 * (m : ℝ) / ε) (4 * (m : ℝ) ^ 2 / δ)) ≤ d := le_max_right 1 _
  have hdEps : 6 * (m : ℝ) / ε ≤ d := by
    have h1 : 6 * (m : ℝ) / ε ≤ max (6 * (m : ℝ) / ε) (4 * (m : ℝ) ^ 2 / δ) := le_max_left _ _
    have h2 : max (6 * (m : ℝ) / ε) (4 * (m : ℝ) ^ 2 / δ) ≤
        (Nat.ceil (max (6 * (m : ℝ) / ε) (4 * (m : ℝ) ^ 2 / δ)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max (6 * (m : ℝ) / ε) (4 * (m : ℝ) ^ 2 / δ)) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hdCeilLe
    exact h1.trans (h2.trans h3)
  have hdDelta : 4 * (m : ℝ) ^ 2 / δ ≤ d := by
    have h1 : 4 * (m : ℝ) ^ 2 / δ ≤ max (6 * (m : ℝ) / ε) (4 * (m : ℝ) ^ 2 / δ) := le_max_right _ _
    have h2 : max (6 * (m : ℝ) / ε) (4 * (m : ℝ) ^ 2 / δ) ≤
        (Nat.ceil (max (6 * (m : ℝ) / ε) (4 * (m : ℝ) ^ 2 / δ)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max (6 * (m : ℝ) / ε) (4 * (m : ℝ) ^ 2 / δ)) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hdCeilLe
    exact h1.trans (h2.trans h3)
  have hEpsBound : 6 * (m : ℝ) / d ≤ ε := by
    rw [div_le_iff₀ hdPos]
    have := (div_le_iff₀ hεPos).mp hdEps
    linarith
  have hDeltaBound : 4 * (m : ℝ) ^ 2 / d ≤ δ := by
    rw [div_le_iff₀ hdPos]
    have := (div_le_iff₀ hδPos).mp hdDelta
    linarith
  let μ : ℝ := Real.sqrt ((d : ℝ) / (2 * (m : ℝ)))
  have hμPos : 0 < μ := Real.sqrt_pos.mpr (div_pos hdPos (by positivity))
  have hmMuSq : (m : ℝ) * μ ^ 2 = (d : ℝ) / 2 := by
    dsimp only [μ]
    rw [Real.sq_sqrt (div_nonneg hdPos.le (by positivity))]
    field_simp [hmPos.ne']
  haveI : IsProbabilityMeasure nkFairBit := nkFairBit_isProb
  haveI : IsProbabilityMeasure (nkRawLaw d) := by
    unfold nkRawLaw
    infer_instance
  haveI : IsProbabilityMeasure (nkDist d μ) := by
    unfold nkDist
    exact Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  let D : Measure (NKExample d) := nkDist d μ
  let A : (Fin m → NKExample d) → NKWeight d := nkSGDOutput η
  let goodRaw : Set (Fin m → NKRaw d) :=
    {raw | ∀ i : Fin m, |nkCross i raw| < (d : ℝ) / 2}
  let badRaw : Set (Fin m → NKRaw d) :=
    ⋃ i : Fin m, {raw | (d : ℝ) / 2 ≤ |nkCross i raw|}
  have hGoodCompl : goodRawᶜ = badRaw := by
    ext raw
    simp [goodRaw, badRaw]
  have hBadRawLe : (draws (nkRawLaw d) m).real badRaw ≤ δ := by
    have hUnion := nk_measureReal_iUnion_fin_le (draws (nkRawLaw d) m)
      (fun i => {raw : Fin m → NKRaw d | (d : ℝ) / 2 ≤ |nkCross i raw|})
    have hTerm : ∀ i : Fin m,
        (draws (nkRawLaw d) m).real {raw : Fin m → NKRaw d | (d : ℝ) / 2 ≤ |nkCross i raw|} ≤
          4 * ((m - 1 : ℕ) : ℝ) / d := by
      intro i
      have hSub : {raw : Fin m → NKRaw d | (d : ℝ) / 2 ≤ |nkCross i raw|} ⊆
          {raw : Fin m → NKRaw d | ((d : ℝ) / 2) ^ 2 ≤ (nkCross i raw) ^ 2} := by
        intro raw hraw
        change (d : ℝ) / 2 ≤ |nkCross i raw| at hraw
        change ((d : ℝ) / 2) ^ 2 ≤ (nkCross i raw) ^ 2
        have hD2 : 0 ≤ (d : ℝ) / 2 := by positivity
        rw [← sq_abs (nkCross i raw)]
        exact sq_le_sq' (by linarith [abs_nonneg (nkCross i raw), hD2]) hraw
      have hThreshPos : 0 < ((d : ℝ) / 2) ^ 2 := by positivity
      have hMarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun raw => sq_nonneg (nkCross i raw))
        (Integrable.of_finite : Integrable (fun raw => (nkCross i raw) ^ 2) (draws (nkRawLaw d) m))
        (((d : ℝ) / 2) ^ 2)
      rw [nk_cross_sq_integral i] at hMarkov
      have hLe : (draws (nkRawLaw d) m).real
          {raw : Fin m → NKRaw d | ((d : ℝ) / 2) ^ 2 ≤ (nkCross i raw) ^ 2} ≤
          (((m - 1 : ℕ) : ℝ) * (d : ℝ)) / ((d : ℝ) / 2) ^ 2 :=
        (le_div_iff₀' hThreshPos).mpr hMarkov
      have hDivEq : (((m - 1 : ℕ) : ℝ) * (d : ℝ)) / ((d : ℝ) / 2) ^ 2 =
          4 * ((m - 1 : ℕ) : ℝ) / d := by
        field_simp [hdPos.ne']
        ring
      exact (measureReal_mono hSub (measure_ne_top _ _)).trans (hLe.trans_eq hDivEq)
    have hSumLe : ∑ i : Fin m,
        (draws (nkRawLaw d) m).real {raw : Fin m → NKRaw d | (d : ℝ) / 2 ≤ |nkCross i raw|} ≤
        4 * (m : ℝ) ^ 2 / d := by
      calc
        ∑ i : Fin m,
            (draws (nkRawLaw d) m).real {raw : Fin m → NKRaw d | (d : ℝ) / 2 ≤ |nkCross i raw|}
          ≤ ∑ _i : Fin m, (4 * ((m - 1 : ℕ) : ℝ) / d) := Finset.sum_le_sum fun i _ => hTerm i
        _ = (m : ℝ) * (4 * ((m - 1 : ℕ) : ℝ) / d) := by simp [nsmul_eq_mul]
        _ ≤ (m : ℝ) * (4 * (m : ℝ) / d) := by
            have hmSub : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hdPos.le)
              hmPos.le
        _ = 4 * (m : ℝ) ^ 2 / d := by ring
    exact hUnion.trans (hSumLe.trans hDeltaBound)
  have hGoodRawProb : 1 - δ ≤ (draws (nkRawLaw d) m).real goodRaw := by
    have hCompl := probReal_compl_eq_one_sub (μ := draws (nkRawLaw d) m)
      (MeasurableSet.of_discrete : MeasurableSet goodRaw)
    rw [hGoodCompl] at hCompl
    linarith
  let goodSample : Set (Fin m → NKExample d) :=
    {S | empRisk S (nkLoss (A S)) = 0 ∧
      risk D (nkLoss (A S)) ≤ ε ∧
      empRisk (nkTwinSample S) (nkLoss (A S)) = 1}
  have hEmbedGood : ∀ raw ∈ goodRaw, nkSampleEmbed d m μ raw ∈ goodSample := by
    intro raw hraw
    let S := nkSampleEmbed d m μ raw
    let w := A S
    have hW1 : w.1 = η * (m : ℝ) * μ := by
      dsimp only [w, A]
      rw [nkSGDOutput_eq_sum]
      dsimp only
      have hSum : ∑ i : Fin m, rademacherSign (S i).2 * (S i).1.1 = (m : ℝ) * μ := by
        have hTerm : ∀ i : Fin m, rademacherSign (S i).2 * (S i).1.1 = μ := by
          intro i
          simp only [S, nkSampleEmbed, nkEmbed]
          calc
            rademacherSign (raw i).1 * (rademacherSign (raw i).1 * μ)
              = (rademacherSign (raw i).1 * rademacherSign (raw i).1) * μ := by ring
            _ = μ := by rw [nk_rademacher_sq, one_mul]
        simp [hTerm, nsmul_eq_mul]
      rw [hSum]
      ring
    have hW2 : w.2 = η • ∑ j : Fin m, rademacherSign (raw j).1 • fun k => rademacherSign ((raw j).2 k) := by
      dsimp only [w, A]
      rw [nkSGDOutput_eq_sum]
      rfl
    have hW1Mu : w.1 * μ = η * ((d : ℝ) / 2) := by
      rw [hW1]
      calc
        η * (m : ℝ) * μ * μ = η * ((m : ℝ) * μ ^ 2) := by ring
        _ = η * ((d : ℝ) / 2) := by rw [hmMuSq]
    have hScoreEq : ∀ i : Fin m,
        rademacherSign (S i).2 * nkScore w (S i).1 =
          η * ((d : ℝ) / 2 + (d : ℝ) + nkCross i raw) := by
      intro i
      unfold nkScore
      have hSig : rademacherSign (S i).2 * (w.1 * (S i).1.1) = w.1 * μ := by
        simp only [S, nkSampleEmbed, nkEmbed]
        calc
          rademacherSign (raw i).1 * (w.1 * (rademacherSign (raw i).1 * μ))
            = w.1 * μ * (rademacherSign (raw i).1 * rademacherSign (raw i).1) := by ring
          _ = w.1 * μ := by rw [nk_rademacher_sq, mul_one]
      have hNoise : rademacherSign (S i).2 * eucDot w.2 (S i).1.2 =
          η * ((d : ℝ) + nkCross i raw) := by
        rw [hW2, eucDot_smul_left, mul_left_comm]
        congr 1
        simp only [S, nkSampleEmbed, nkEmbed]
        have hSumExpand : rademacherSign (raw i).1 *
            eucDot (∑ j : Fin m, rademacherSign (raw j).1 • fun k => rademacherSign ((raw j).2 k))
              (fun k => rademacherSign ((raw i).2 k)) =
            ∑ j : Fin m, rademacherSign (raw i).1 * rademacherSign (raw j).1 *
              ∑ k : Fin d, rademacherSign ((raw j).2 k) * rademacherSign ((raw i).2 k) := by
          have hSumCoord : ∀ k : Fin d,
              (∑ j : Fin m, rademacherSign (raw j).1 • fun k' : Fin d => rademacherSign ((raw j).2 k')) k =
                ∑ j : Fin m, rademacherSign (raw j).1 * rademacherSign ((raw j).2 k) := by
            intro k
            simp [Finset.sum_apply, smul_eq_mul]
          have hEucExpand :
              eucDot (∑ j : Fin m, rademacherSign (raw j).1 • fun k' : Fin d => rademacherSign ((raw j).2 k'))
                (fun k : Fin d => rademacherSign ((raw i).2 k)) =
              ∑ j : Fin m, rademacherSign (raw j).1 *
                ∑ k : Fin d, rademacherSign ((raw j).2 k) * rademacherSign ((raw i).2 k) := by
            unfold eucDot
            simp_rw [hSumCoord, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hEucExpand, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hSumExpand, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hDiag : rademacherSign (raw i).1 * rademacherSign (raw i).1 *
            ∑ k : Fin d, rademacherSign ((raw i).2 k) * rademacherSign ((raw i).2 k) = (d : ℝ) := by
          simp [nk_rademacher_sq]
        have hOff : (∑ j ∈ Finset.univ.erase i, rademacherSign (raw i).1 * rademacherSign (raw j).1 *
            ∑ k : Fin d, rademacherSign ((raw j).2 k) * rademacherSign ((raw i).2 k)) =
            nkCross i raw := by
          unfold nkCross
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hDiag, hOff]
      rw [mul_add, hSig, hNoise, hW1Mu]
      ring
    have hTwinScoreEq : ∀ i : Fin m,
        rademacherSign (nkTwinSample S i).2 * nkScore w (nkTwinSample S i).1 =
          η * ((d : ℝ) / 2 - (d : ℝ) - nkCross i raw) := by
      intro i
      have hNeg : nkScore w (nkTwinSample S i).1 = w.1 * (S i).1.1 - eucDot w.2 (S i).1.2 := by
        simp only [nkTwinSample, nkNegateExample, nkScore, eucDot_neg_right]
        ring
      have hSig : rademacherSign (nkTwinSample S i).2 * (w.1 * (S i).1.1) = w.1 * μ := by
        simp only [nkTwinSample, nkNegateExample, S, nkSampleEmbed, nkEmbed]
        calc
          rademacherSign (raw i).1 * (w.1 * (rademacherSign (raw i).1 * μ))
            = w.1 * μ * (rademacherSign (raw i).1 * rademacherSign (raw i).1) := by ring
          _ = w.1 * μ := by rw [nk_rademacher_sq, mul_one]
      have hNoise : rademacherSign (nkTwinSample S i).2 * eucDot w.2 (S i).1.2 =
          η * ((d : ℝ) + nkCross i raw) := by
        have h0 := hScoreEq i
        unfold nkScore at h0
        have hSig0 : rademacherSign (S i).2 * (w.1 * (S i).1.1) = w.1 * μ := by
          simpa [nkTwinSample, nkNegateExample] using hSig
        rw [mul_add, hSig0, hW1Mu] at h0
        simp only [nkTwinSample, nkNegateExample]
        linarith
      rw [hNeg, mul_sub, hSig, hNoise, hW1Mu]
      ring
    have hEmp0 : empRisk S (nkLoss w) = 0 := by
      unfold empRisk
      have hSum0 : ∑ i : Fin m, nkLoss w (S i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        unfold nkLoss
        have hPos : 0 < rademacherSign (S i).2 * nkScore w (S i).1 := by
          rw [hScoreEq i]
          have hi := (abs_lt.mp (hraw i)).1
          exact mul_pos hηPos (by linarith)
        rw [if_pos hPos]
      rw [hSum0, zero_div]
    have hEmp1 : empRisk (nkTwinSample S) (nkLoss w) = 1 := by
      unfold empRisk
      have hSum1 : ∑ i : Fin m, nkLoss w (nkTwinSample S i) = (m : ℝ) := by
        have hEach : ∀ i : Fin m, nkLoss w (nkTwinSample S i) = 1 := by
          intro i
          unfold nkLoss
          have hNeg : ¬ 0 < rademacherSign (nkTwinSample S i).2 * nkScore w (nkTwinSample S i).1 := by
            rw [hTwinScoreEq i]
            have hi := (abs_lt.mp (hraw i)).1
            have hNegFac : (d : ℝ) / 2 - (d : ℝ) - nkCross i raw < 0 := by linarith
            exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hηPos.le hNegFac.le)
          rw [if_neg hNeg]
        simp [hEach, nsmul_eq_mul]
      rw [hSum1, div_self hmPos.ne']
    have hRiskEps : risk D (nkLoss w) ≤ ε := by
      have hW1Pos : 0 < w.1 := by
        rw [hW1]
        exact mul_pos (mul_pos hηPos hmPos) hμPos
      have hRiskLe := nk_risk_le_of_w hμPos hW1Pos w.2
      have hSqNormW2 : eucSqNorm w.2 ≤ (3 / 2 : ℝ) * η ^ 2 * (m : ℝ) * (d : ℝ) := by
        let vecSum : Fin d → ℝ :=
          ∑ j : Fin m, rademacherSign (raw j).1 • fun k => rademacherSign ((raw j).2 k)
        have hSqVec : eucSqNorm vecSum = (m : ℝ) * (d : ℝ) + ∑ i : Fin m, nkCross i raw := by
          unfold eucSqNorm eucDot
          have hCoord : ∀ k : Fin d, vecSum k =
              ∑ j : Fin m, rademacherSign (raw j).1 * rademacherSign ((raw j).2 k) := by
            intro k
            simp [vecSum, Finset.sum_apply, smul_eq_mul]
          simp_rw [hCoord]
          have hExp : (∑ k : Fin d,
              (∑ j : Fin m, rademacherSign (raw j).1 * rademacherSign ((raw j).2 k)) *
              (∑ j' : Fin m, rademacherSign (raw j').1 * rademacherSign ((raw j').2 k))) =
              ∑ i : Fin m, ∑ j : Fin m, rademacherSign (raw i).1 * rademacherSign (raw j).1 *
                ∑ k : Fin d, rademacherSign ((raw i).2 k) * rademacherSign ((raw j).2 k) := by
            have h1 : ∀ k : Fin d,
                (∑ j : Fin m, rademacherSign (raw j).1 * rademacherSign ((raw j).2 k)) *
                (∑ j' : Fin m, rademacherSign (raw j').1 * rademacherSign ((raw j').2 k)) =
                ∑ i : Fin m, ∑ j : Fin m, rademacherSign (raw i).1 * rademacherSign (raw j).1 *
                  (rademacherSign ((raw i).2 k) * rademacherSign ((raw j).2 k)) := by
              intro k
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
          rw [hExp]
          have hSplit : ∀ i : Fin m,
              (∑ j : Fin m, rademacherSign (raw i).1 * rademacherSign (raw j).1 *
                ∑ k : Fin d, rademacherSign ((raw i).2 k) * rademacherSign ((raw j).2 k)) =
                (d : ℝ) + nkCross i raw := by
            intro i
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            congr 1
            simp [nk_rademacher_sq]
          simp_rw [hSplit, Finset.sum_add_distrib]
          simp [Finset.sum_const, nsmul_eq_mul]
        have hCrossSumLe : ∑ i : Fin m, nkCross i raw ≤ (m : ℝ) * ((d : ℝ) / 2) := by
          calc
            ∑ i : Fin m, nkCross i raw ≤ ∑ _i : Fin m, ((d : ℝ) / 2) :=
              Finset.sum_le_sum fun i _ => (abs_lt.mp (hraw i)).2.le
            _ = (m : ℝ) * ((d : ℝ) / 2) := by simp [nsmul_eq_mul]
        rw [hW2, eucSqNorm_smul]
        change η ^ 2 * eucSqNorm vecSum ≤ _
        rw [hSqVec]
        nlinarith [sq_nonneg η, hCrossSumLe]
      have hDenEq : (w.1 * μ) ^ 2 = η ^ 2 * (d : ℝ) ^ 2 / 4 := by
        rw [hW1Mu]
        ring
      have hDivLe : eucSqNorm w.2 / (w.1 * μ) ^ 2 ≤ 6 * (m : ℝ) / (d : ℝ) := by
        rw [hDenEq]
        have hDenPos : 0 < η ^ 2 * (d : ℝ) ^ 2 / 4 := by positivity
        rw [div_le_div_iff₀ hDenPos hdPos]
        calc
          eucSqNorm w.2 * (d : ℝ) ≤ ((3 / 2 : ℝ) * η ^ 2 * (m : ℝ) * (d : ℝ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hSqNormW2 hdPos.le
          _ = 6 * (m : ℝ) * (η ^ 2 * (d : ℝ) ^ 2 / 4) := by ring
      exact hRiskLe.trans (hDivLe.trans hEpsBound)
    exact ⟨hEmp0, hRiskEps, hEmp1⟩
  have hGoodSampleMeas : MeasurableSet goodSample := by
    have hLossJointA : Measurable (fun p : (Fin m → NKExample d) × NKExample d => nkLoss (A p.1) p.2) :=
      (nkLoss_joint_measurable d).comp
        (((nkSGDOutput_measurable (d := d) (m := m) η).comp measurable_fst).prodMk measurable_snd)
    have hEmp1M : Measurable (fun S : Fin m → NKExample d => empRisk S (nkLoss (A S))) := by
      unfold empRisk
      refine (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const _
      exact hLossJointA.comp (measurable_id.prodMk (measurable_pi_apply i))
    have hRiskM : Measurable (fun S : Fin m → NKExample d => risk D (nkLoss (A S))) :=
      (MeasureTheory.StronglyMeasurable.integral_prod_right' hLossJointA.stronglyMeasurable).measurable
    have hEmp2M : Measurable (fun S : Fin m → NKExample d => empRisk (nkTwinSample S) (nkLoss (A S))) := by
      unfold empRisk
      refine (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const _
      exact hLossJointA.comp
        (measurable_id.prodMk ((measurable_pi_apply i).comp (nkTwinSample_measurable d m)))
    have hSetEq : goodSample =
        {S | empRisk S (nkLoss (A S)) = 0} ∩
          ({S | risk D (nkLoss (A S)) ≤ ε} ∩ {S | empRisk (nkTwinSample S) (nkLoss (A S)) = 1}) := rfl
    rw [hSetEq]
    exact (measurableSet_eq_fun hEmp1M measurable_const).inter
      ((measurableSet_le hRiskM measurable_const).inter (measurableSet_eq_fun hEmp2M measurable_const))
  have hGoodSampleProb : 1 - δ ≤ (draws D m).real goodSample := by
    have hmp := nkSampleEmbed_measurePreserving d m μ
    have hPreEq : (draws D m).real goodSample =
        (draws (nkRawLaw d) m).real ((nkSampleEmbed d m μ) ⁻¹' goodSample) := by
      change ((draws D m) goodSample).toReal = _
      rw [← hmp.measure_preimage hGoodSampleMeas.nullMeasurableSet]
      rfl
    rw [hPreEq]
    exact hGoodRawProb.trans (measureReal_mono hEmbedGood (measure_ne_top _ _))
  refine ⟨d, μ, ⟨hdGe1, hμPos, nkTwinSample_measurePreserving d m μ,
    nkTwinSample_involutive, hGoodSampleProb, ?_⟩⟩
  intro H_S hHMeas hHCover
  let U : Set (Fin m → NKExample d) := goodSample ∩ {S | A S ∈ H_S}
  have hUMeas : MeasurableSet U := hGoodSampleMeas.inter hHMeas
  have hUCompl : (draws D m).real Uᶜ ≤ 2 * δ := by
    have hEqCompl : Uᶜ = goodSampleᶜ ∪ {S | A S ∈ H_S}ᶜ := Set.compl_inter _ _
    rw [hEqCompl]
    have hC1 : (draws D m).real goodSampleᶜ ≤ δ := by
      rw [probReal_compl_eq_one_sub hGoodSampleMeas]
      linarith
    have hC2 : (draws D m).real {S | A S ∈ H_S}ᶜ ≤ δ := by
      rw [probReal_compl_eq_one_sub hHMeas]
      linarith
    exact (measureReal_union_le _ _).trans (by linarith)
  have hUProb : 1 - 2 * δ ≤ (draws D m).real U := by
    have hCompl := probReal_compl_eq_one_sub (μ := draws D m) hUMeas
    linarith
  let V : Set (Fin m → NKExample d) := nkTwinSample '' U
  have hVeq : V = nkTwinSample ⁻¹' U := by
    ext S'
    constructor
    · rintro ⟨S₀, hS₀, rfl⟩
      simpa [Set.mem_preimage, nkTwinSample_involutive S₀] using hS₀
    · intro hS'
      exact ⟨nkTwinSample S', hS', nkTwinSample_involutive S'⟩
  have hVProb : 1 - 2 * δ ≤ (draws D m).real V := by
    rw [hVeq]
    have hmp := nkTwinSample_measurePreserving d m μ
    have hEq : (draws D m).real (nkTwinSample ⁻¹' U) = (draws D m).real U := by
      change ((draws D m) (nkTwinSample ⁻¹' U)).toReal = ((draws D m) U).toReal
      rw [hmp.measure_preimage hUMeas.nullMeasurableSet]
    rw [hEq]
    exact hUProb
  have hVSub : V ⊆ {S' | ∃ w ∈ H_S, 1 - ε ≤ |empRisk S' (nkLoss w) - risk D (nkLoss w)|} := by
    rintro S' ⟨S₀, ⟨hGood₀, hInH₀⟩, rfl⟩
    refine ⟨A S₀, hInH₀, ?_⟩
    have hEmp1 : empRisk (nkTwinSample S₀) (nkLoss (A S₀)) = 1 := hGood₀.2.2
    have hRiskLe : risk D (nkLoss (A S₀)) ≤ ε := hGood₀.2.1
    rw [hEmp1]
    have hLeAbs : 1 - risk D (nkLoss (A S₀)) ≤ |1 - risk D (nkLoss (A S₀))| := le_abs_self _
    linarith
  exact hVProb.trans (measureReal_mono hVSub (measure_ne_top _ _))

/-! ## 4. Three-Wall Boundary Synthesis & `验 ⊭` / `独 ⊭` Honesty -/

/-- Named Prop synthesis uniting all three structural finite-width learning walls with the two
`Becoming` kernel impossibility boundaries (`验 ⊭` and `独 ⊭`). -/
structure slb5_ThreeWallBoundarySynthesis : Prop where
  nagarajan_kolter_uniform_convergence_wall :
    ∀ (m : ℕ) (ε δ η : ℝ), 1 ≤ m → 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 → 0 < η →
      ∃ (d : ℕ) (μ : ℝ), NagarajanKolterWallWitness m d μ ε δ η
  razin_cohen_no_static_regularizer_wall :
    (∀ R : (Fin 2 → Fin 2 → ℝ) → ℝ, IsFrobCoercive R →
      Filter.Tendsto (fun ε : ℝ => R (rankOnePath ε))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop) ∧
    (∀ R : (Fin 2 → Fin 2 → ℝ) → ℝ, IsFrobCoercive R →
      (∀ C : ℝ, ∃ B : ℝ, ∀ W : Fin 2 → Fin 2 → ℝ, frobSqNorm W ≤ C → R W ≤ B) →
      ∀ lam : ℝ, 0 < lam →
        ¬ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
          ∀ W : Fin 2 → Fin 2 → ℝ,
            mcLoss (rankOnePath ε) + lam * R (rankOnePath ε) ≤ mcLoss W + lam * R W)
  ood_manifold_fiber_split_wall :
    FiberSplit manifoldDrift_witnessTrainObs manifoldDrift_witnessDeployOK ∧
    (¬ ∃ d : ℝ × ℝ → Prop, ∀ θ : Fin 2 → ℝ,
      manifoldDrift_witnessDeployOK θ ↔ d (manifoldDrift_witnessTrainObs θ))
  empirical_prefix_boundary :
    ∀ {U : Type} {Agree : U → U → Prop} {PropU : U → Prop} {u₁ u₂ : U},
      Agree u₁ u₂ → PropU u₁ → ¬ PropU u₂ →
      ∀ cert : U → Prop, Closed Agree cert →
        ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u))
  normative_param_indep_boundary :
    ∀ {D V : Type} {law : D → V → Prop} {Target : V → Prop} {d : D} {v v₀ : V},
      ParamIndep law → law d v → ¬ Target v₀ → ¬ (∀ d' v', law d' v' → Target v')

/-- **SLB5 Three-Wall Boundary Synthesis (`slb5_three_wall_boundary_synthesis`):**
Unites (1) Nagarajan–Kolter uniform-convergence vacuity, (2) `NoStaticRegularizerWall`
Razin–Cohen norm-divergence impossibility, (3) `ManifoldFlatnessDriftAndFiberWall` OOD
`FiberSplit` blindness, (4) `验 ⊭` (`Becoming.Kernel.Modal.agree_refutes_closed_cert`), and
(5) `独 ⊭` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem slb5_three_wall_boundary_synthesis : slb5_ThreeWallBoundarySynthesis :=
  { nagarajan_kolter_uniform_convergence_wall := fun m ε δ η hm hεPos hεHalf hδPos hδHalf hηPos =>
      nagarajanKolter_uniform_convergence_vacuous_wall m ε δ η hm hεPos hεHalf hδPos hδHalf hηPos
    razin_cohen_no_static_regularizer_wall :=
      ⟨razin_cohen_rank1_loss_vanishes_norm_diverges.2.2.2.2,
       fun R hCoercive hBounded => (no_coercive_static_regularizer_explains_rank1_limit R hCoercive hBounded).2.2⟩
    ood_manifold_fiber_split_wall :=
      ⟨manifoldDrift_uncoupled_ood_fiber_witness.1, manifoldDrift_uncoupled_ood_fiber_witness.2.1⟩
    empirical_prefix_boundary := fun hAgree hYes hNo cert hClosed =>
      (agree_refutes_closed_cert hAgree hYes hNo cert hClosed).2.2
    normative_param_indep_boundary := fun ind holds fails =>
      ind.cannot_entail holds fails }

end StatisticalLearningBounds.NagarajanKolterWall
