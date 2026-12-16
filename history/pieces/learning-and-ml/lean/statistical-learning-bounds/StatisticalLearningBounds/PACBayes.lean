import ProbabilityCore.DonskerVaradhan
import ProbabilisticLearning.Agnostic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# PAC-Bayes Catoni Bound, Gibbs Posterior Optimality, & Prior-Support Walls (`StatisticalLearningBounds.PACBayes`)

Frontier F1 Pillar B + Wall B. Joins `ProbabilityCore.DonskerVaradhan` (exact variational gap
identity and tilted Gibbs laws) with `ProbabilisticLearning.Agnostic` (sub-Gaussian `[0, 1]`
empirical risk concentration) to establish finite-sample PAC-Bayes generalization bounds and
their exact countermodel walls.

## Main Results

1. **Sub-Gaussian Exponential Moment of Centered Empirical Risk (`empRisk_neg_centered_mgf_le`):**
   - For `1 ≤ m` and any measurable `[0, 1]`-valued loss `f : Z → ℝ`,
     `∫ s, Real.exp (t * (risk D f - empRisk s f)) ∂(draws D m) ≤ Real.exp (t^2 / (8 * m))`.

2. **Catoni High-Probability PAC-Bayes Theorem (`pac_bayes_catoni_high_prob`):**
   - For `1 ≤ m`, finite hypothesis set `S : Finset H`, sample-independent `IsFullSupportPrior S π`,
     `0 < lam`, `0 < δ ≤ 1`, and measurable `[0, 1]`-valued losses `ℓ h`:
     with probability at least `1 - δ` under `draws D m`, simultaneously for EVERY posterior
     `q` with `IsSimplexDist S q`:
     `∑ h ∈ S, q h * risk D (ℓ h) ≤ ∑ h ∈ S, q h * empRisk s (ℓ h) + (klDiv S q π + Real.log (1 / δ)) / lam + lam / (8 * m)`.
   - Crucially, Donsker–Varadhan duality identifies the uncountable-intersection event over all
     simplex posteriors `q` with a single measurable sublevel set of the prior partition function,
     requiring only one Markov bound on the `π`-mixture.

3. **Exact Gibbs Minimizer Characterization (`pac_bayes_gibbs_minimizes_bound`):**
   - For the full empirical PAC-Bayes upper bound `pacBayesUpperBound S π ℓ s lam δ q` and the
     Gibbs posterior `gibbsPosterior S π ℓ s lam := tiltedLaw S π (fun h => -empRisk s (ℓ h)) lam`
     (with minus sign on empirical risk),
     `pacBayesUpperBound ... q - pacBayesUpperBound ... q_G = lam⁻¹ * klDiv S q q_G ≥ 0`,
     with equality if and only if `Set.EqOn q q_G (S : Set H)`.

4. **Wall B — Full-Support Failure & Vanishing-Prior Blowup:**
   - `dv_fails_without_full_support`: `π = (1, 0)`, `q = (0, 1)`, `ℓ = (0, 2)` refutes the real
     Donsker–Varadhan inequality without `IsFullSupportPrior` (`Real.log 0 = 0` yields `klDiv = 0`
     and `dvObjective = 2 > 0 = riskSensitiveValue`, whereas extended KL is `+∞`).
   - `kl_dirac_eq_log_inv` & `kl_blows_up_as_prior_vanishes`: for Dirac posterior `δ_{h*}` and
     prior mass `π h* = ε > 0`, `klDiv S q π = Real.log (1 / ε) → +∞` as `ε → 0⁺`.
-/

namespace StatisticalLearningBounds.PACBayes

open MeasureTheory ProbabilityTheory ProbabilityCore.DonskerVaradhan ProbabilisticLearning.Agnostic
open scoped BigOperators NNReal Topology
open Classical

/-! ## 1. Exponential Moment Bound for Centered Empirical Risk -/

/-- Exact identity relating `t * (risk - empRisk)` to `(t / m) * ∑ i, (risk - f (s i))`. -/
theorem mul_risk_sub_empRisk_eq {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    {m : ℕ} (hm : 1 ≤ m) (f : Z → ℝ) (s : Fin m → Z) (t : ℝ) :
    t * (risk D f - empRisk s f) = (t / (m : ℝ)) * ∑ i : Fin m, (risk D f - f (s i)) := by
  have hmNe : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold empRisk
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hmNe]

/-- For `1 ≤ m` and any measurable `[0, 1]`-valued loss `f`, the negative empirical risk deviation
`risk D f - empRisk s f` has integrable exponential moment bounded by `exp (t^2 / (8 * m))`. -/
theorem empRisk_neg_centered_mgf_le {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (f : Z → ℝ) (hf : Measurable f) (hb : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun s : Fin m → Z => Real.exp (t * (risk D f - empRisk s f))) (draws D m) ∧
    ∫ s : Fin m → Z, Real.exp (t * (risk D f - empRisk s f)) ∂(draws D m) ≤
      Real.exp (t ^ 2 / (8 * (m : ℝ))) := by
  have hmNe : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let X : Z → ℝ := fun z => risk D f - f z
  have hSub0 : HasSubgaussianMGF (fun z => f z - risk D f) (1 / 4) D :=
    centered_loss_subgaussian D f hf hb
  have hSub : HasSubgaussianMGF X (1 / 4) D := by
    refine hSub0.neg.congr (ae_of_all _ fun z => ?_)
    change -(f z - risk D f) = risk D f - f z
    ring
  have hi : iIndepFun (fun (i : Fin m) (s : Fin m → Z) => X (s i)) (draws D m) :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ => X) (fun _ => hSub.aemeasurable)
  have hcoord : ∀ i : Fin m,
      HasSubgaussianMGF (fun s : Fin m → Z => X (s i)) (1 / 4) (draws D m) := by
    intro i
    have he := measurePreserving_eval (fun _ : Fin m => D) i
    exact HasSubgaussianMGF.of_map (X := X) (Y := Function.eval i)
      he.measurable.aemeasurable (he.map_eq.symm ▸ hSub)
  have hSum : HasSubgaussianMGF (fun s : Fin m → Z => ∑ i : Fin m, X (s i))
      (∑ _i : Fin m, (1 / 4 : ℝ≥0)) (draws D m) :=
    HasSubgaussianMGF.sum_of_iIndepFun hi (s := Finset.univ)
      (c := fun _ : Fin m => (1 / 4 : ℝ≥0)) (fun i _ => hcoord i)
  have hFunEq : (fun s : Fin m → Z => Real.exp ((t / (m : ℝ)) * ∑ i : Fin m, X (s i))) =
      fun s : Fin m → Z => Real.exp (t * (risk D f - empRisk s f)) := by
    funext s
    rw [← mul_risk_sub_empRisk_eq D hm f s t]
  have hInt : Integrable (fun s : Fin m → Z => Real.exp (t * (risk D f - empRisk s f)))
      (draws D m) := by
    rw [← hFunEq]
    exact hSum.integrable_exp_mul (t / (m : ℝ))
  have hMgf : ∫ s : Fin m → Z, Real.exp (t * (risk D f - empRisk s f)) ∂(draws D m) ≤
      Real.exp (t ^ 2 / (8 * (m : ℝ))) := by
    have hRaw := hSum.mgf_le (t / (m : ℝ))
    unfold mgf at hRaw
    rw [hFunEq] at hRaw
    refine le_trans hRaw (le_of_eq ?_)
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [hmNe]
    ring
  exact ⟨hInt, hMgf⟩

/-! ## 2. PAC-Bayes Empirical Upper Bound, Gibbs Posterior, & Catoni High-Probability Bound -/

/-- Full empirical PAC-Bayes Catoni upper bound for posterior `q` relative to prior `π`. -/
noncomputable def pacBayesUpperBound {H Z : Type*} {m : ℕ}
    (S : Finset H) (π : H → ℝ) (ℓ : H → Z → ℝ) (s : Fin m → Z) (lam δ : ℝ)
    (q : H → ℝ) : ℝ :=
  (∑ h ∈ S, q h * empRisk s (ℓ h)) +
    (ProbabilityCore.klDiv S q π + Real.log (1 / δ)) / lam + lam / (8 * (m : ℝ))

/-- Exponentially tilted Gibbs posterior minimizing `pacBayesUpperBound`:
`q_G(h) ∝ π(h) * exp (-lam * empRisk s (ℓ h))` (note the minus sign on empirical risk!). -/
noncomputable def gibbsPosterior {H Z : Type*} {m : ℕ}
    (S : Finset H) (π : H → ℝ) (ℓ : H → Z → ℝ) (s : Fin m → Z) (lam : ℝ) : H → ℝ :=
  tiltedLaw S π (fun h => -empRisk s (ℓ h)) lam

/-- **Catoni High-Probability PAC-Bayes Generalization Bound (`pac_bayes_catoni_high_prob`):**
For `1 ≤ m`, finite `S : Finset H`, sample-independent `IsFullSupportPrior S π`, fixed `0 < lam`,
`0 < δ ≤ 1`, and measurable `[0, 1]`-valued losses `ℓ h`:
with probability at least `1 - δ` under `draws D m`, simultaneously for EVERY `q` with
`IsSimplexDist S q`,
`∑ h ∈ S, q h * risk D (ℓ h) ≤ ∑ h ∈ S, q h * empRisk s (ℓ h) + (klDiv S q π + Real.log (1 / δ)) / lam + lam / (8 * m)`. -/
theorem pac_bayes_catoni_high_prob {H Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (S : Finset H) (π : H → ℝ) (hπ : IsFullSupportPrior S π)
    (ℓ : H → Z → ℝ) (hMeas : ∀ h ∈ S, Measurable (ℓ h))
    (hBound : ∀ h ∈ S, ∀ z, ℓ h z ∈ Set.Icc (0 : ℝ) 1)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) :
    1 - δ ≤ (draws D m).real
      {s : Fin m → Z | ∀ q : H → ℝ, IsSimplexDist S q →
        ∑ h ∈ S, q h * risk D (ℓ h) ≤
          ∑ h ∈ S, q h * empRisk s (ℓ h) +
            (ProbabilityCore.klDiv S q π + Real.log (1 / δ)) / lam + lam / (8 * (m : ℝ))} := by
  let Δ : (Fin m → Z) → H → ℝ := fun s h => risk D (ℓ h) - empRisk s (ℓ h)
  let Zfn : (Fin m → Z) → ℝ := fun s => partitionFn S π (Δ s) lam
  let thresh : ℝ := (1 / δ) * Real.exp (lam ^ 2 / (8 * (m : ℝ)))
  have hThreshPos : 0 < thresh := by positivity
  let goodSet : Set (Fin m → Z) :=
    {s : Fin m → Z | ∀ q : H → ℝ, IsSimplexDist S q →
      ∑ h ∈ S, q h * risk D (ℓ h) ≤
        ∑ h ∈ S, q h * empRisk s (ℓ h) +
          (ProbabilityCore.klDiv S q π + Real.log (1 / δ)) / lam + lam / (8 * (m : ℝ))}
  -- Exact Donsker–Varadhan equivalence: universal bound over all simplex `q` ↔ single `Zfn s ≤ thresh`.
  have hGoodEq : goodSet = {s : Fin m → Z | Zfn s ≤ thresh} := by
    ext s
    simp only [goodSet, Set.mem_setOf_eq]
    have hZPos : 0 < Zfn s := partitionFn_pos S π (Δ s) lam hπ
    have hLogThresh : Real.log thresh = Real.log (1 / δ) + lam ^ 2 / (8 * (m : ℝ)) := by
      dsimp only [thresh]
      rw [Real.log_mul (one_div_pos.mpr hδ0).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hRhsEq : (1 / lam) * Real.log thresh =
        Real.log (1 / δ) / lam + lam / (8 * (m : ℝ)) := by
      rw [hLogThresh]
      field_simp [hlam.ne']
    constructor
    · intro hAll
      let qStar : H → ℝ := tiltedLaw S π (Δ s) lam
      have hqStar : IsSimplexDist S qStar := tiltedLaw_isSimplexDist S π (Δ s) lam hπ
      have hIne := hAll qStar hqStar
      have hAtt : dvObjective S π (Δ s) lam qStar = riskSensitiveValue S π (Δ s) lam :=
        dvObjective_tiltedLaw S π (Δ s) hπ hlam
      have hSumSplit : ∑ h ∈ S, qStar h * Δ s h =
          (∑ h ∈ S, qStar h * risk D (ℓ h)) - ∑ h ∈ S, qStar h * empRisk s (ℓ h) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun h _ => by dsimp only [Δ]; ring
      have hDvLe : dvObjective S π (Δ s) lam qStar ≤
          Real.log (1 / δ) / lam + lam / (8 * (m : ℝ)) := by
        unfold dvObjective
        rw [hSumSplit]
        have hDivAdd : (ProbabilityCore.klDiv S qStar π + Real.log (1 / δ)) / lam =
            (1 / lam) * ProbabilityCore.klDiv S qStar π + Real.log (1 / δ) / lam := by
          field_simp [hlam.ne']
        linarith
      rw [hAtt] at hDvLe
      unfold riskSensitiveValue at hDvLe
      rw [← hRhsEq] at hDvLe
      have hLogLe : Real.log (Zfn s) ≤ Real.log thresh := by
        have hMul := mul_le_mul_of_nonneg_left hDvLe hlam.le
        field_simp [hlam.ne'] at hMul
        exact hMul
      exact (Real.log_le_log_iff hZPos hThreshPos).mp hLogLe
    · intro hZLe q hq
      have hDv := dvObjective_le_riskSensitiveValue S π (Δ s) q hπ hq hlam
      have hLogLe : Real.log (Zfn s) ≤ Real.log thresh := Real.log_le_log hZPos hZLe
      have hRsvLe : riskSensitiveValue S π (Δ s) lam ≤
          Real.log (1 / δ) / lam + lam / (8 * (m : ℝ)) := by
        unfold riskSensitiveValue
        rw [← hRhsEq]
        exact mul_le_mul_of_nonneg_left hLogLe (one_div_nonneg.mpr hlam.le)
      have hSumSplit : ∑ h ∈ S, q h * Δ s h =
          (∑ h ∈ S, q h * risk D (ℓ h)) - ∑ h ∈ S, q h * empRisk s (ℓ h) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun h _ => by dsimp only [Δ]; ring
      unfold dvObjective at hDv
      rw [hSumSplit] at hDv
      have hDivAdd : (ProbabilityCore.klDiv S q π + Real.log (1 / δ)) / lam =
          (1 / lam) * ProbabilityCore.klDiv S q π + Real.log (1 / δ) / lam := by
        field_simp [hlam.ne']
      linarith
  -- Measurability & integrability of the prior mixture `Zfn`.
  have hZfnMeas : Measurable Zfn := by
    unfold Zfn partitionFn
    refine Finset.measurable_fun_sum S fun h hh => ?_
    refine measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul ?_))
    refine measurable_const.sub ?_
    unfold empRisk
    refine (Finset.measurable_fun_sum Finset.univ fun i _ =>
      (hMeas h hh).comp (measurable_pi_apply i)).div_const (m : ℝ)
  have hGoodMeas : MeasurableSet goodSet := by
    rw [hGoodEq]
    exact measurableSet_le hZfnMeas measurable_const
  have hZfnInt : Integrable Zfn (draws D m) := by
    unfold Zfn partitionFn
    refine integrable_finsetSum S fun h hh => ?_
    exact (empRisk_neg_centered_mgf_le D hm (ℓ h) (hMeas h hh) (hBound h hh) lam).1.const_mul (π h)
  -- Expected value of `Zfn` bounded via Fubini / finite sum + sub-Gaussian MGF.
  have hExpZfn : ∫ s, Zfn s ∂(draws D m) ≤ Real.exp (lam ^ 2 / (8 * (m : ℝ))) := by
    unfold Zfn partitionFn
    rw [integral_finsetSum S fun h hh =>
      (empRisk_neg_centered_mgf_le D hm (ℓ h) (hMeas h hh) (hBound h hh) lam).1.const_mul (π h)]
    calc ∑ h ∈ S, ∫ s, π h * Real.exp (lam * Δ s h) ∂(draws D m)
        = ∑ h ∈ S, π h * ∫ s, Real.exp (lam * Δ s h) ∂(draws D m) :=
            Finset.sum_congr rfl fun h _ => integral_const_mul _ _
      _ ≤ ∑ h ∈ S, π h * Real.exp (lam ^ 2 / (8 * (m : ℝ))) :=
            Finset.sum_le_sum fun h hh =>
              mul_le_mul_of_nonneg_left
                (empRisk_neg_centered_mgf_le D hm (ℓ h) (hMeas h hh) (hBound h hh) lam).2
                (hπ.1 h hh).le
      _ = (∑ h ∈ S, π h) * Real.exp (lam ^ 2 / (8 * (m : ℝ))) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (lam ^ 2 / (8 * (m : ℝ))) := by rw [hπ.2, one_mul]
  -- Single Markov inequality on the `π`-mixture.
  have hMarkov : thresh * (draws D m).real {s | thresh ≤ Zfn s} ≤
      Real.exp (lam ^ 2 / (8 * (m : ℝ))) :=
    le_trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun s => (partitionFn_pos S π (Δ s) lam hπ).le)
        hZfnInt thresh)
      hExpZfn
  have hBadLe : (draws D m).real {s | thresh ≤ Zfn s} ≤ δ := by
    have hDiv := (le_div_iff₀' hThreshPos).mpr hMarkov
    refine le_trans hDiv (le_of_eq ?_)
    dsimp only [thresh]
    have hexpNe : Real.exp (lam ^ 2 / (8 * (m : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hδ0.ne', hexpNe]
  have hComplSub : goodSetᶜ ⊆ {s : Fin m → Z | thresh ≤ Zfn s} := by
    intro s hs
    rw [Set.mem_compl_iff, hGoodEq, Set.mem_setOf_eq, not_le] at hs
    exact hs.le
  have hComplLe : (draws D m).real goodSetᶜ ≤ δ :=
    le_trans (measureReal_mono hComplSub (measure_ne_top _ _)) hBadLe
  have hComplEq : (draws D m).real goodSetᶜ = 1 - (draws D m).real goodSet :=
    probReal_compl_eq_one_sub hGoodMeas
  linarith

/-! ## 3. Exact Gibbs Posterior Minimizer Characterization -/

/-- **Gibbs Posterior Optimality & Uniqueness (`pac_bayes_gibbs_minimizes_bound`):**
For any full-support prior `π`, `lam > 0`, and simplex posterior `q`, the Gibbs posterior
`q_G := gibbsPosterior S π ℓ s lam = tiltedLaw S π (fun h => -empRisk s (ℓ h)) lam` satisfies
the exact Bregman/KL gap identity
`pacBayesUpperBound S π ℓ s lam δ q - pacBayesUpperBound S π ℓ s lam δ q_G = lam⁻¹ * klDiv S q q_G ≥ 0`,
with equality if and only if `Set.EqOn q q_G (S : Set H)`. -/
theorem pac_bayes_gibbs_minimizes_bound {H Z : Type*} {m : ℕ}
    (S : Finset H) (π : H → ℝ) (hπ : IsFullSupportPrior S π)
    (ℓ : H → Z → ℝ) (s : Fin m → Z) {lam δ : ℝ} (hlam : 0 < lam)
    (q : H → ℝ) (hq : IsSimplexDist S q) :
    let qG := gibbsPosterior S π ℓ s lam
    IsFullSupportPrior S qG ∧
    pacBayesUpperBound S π ℓ s lam δ q - pacBayesUpperBound S π ℓ s lam δ qG =
      lam⁻¹ * ProbabilityCore.klDiv S q qG ∧
    pacBayesUpperBound S π ℓ s lam δ qG ≤ pacBayesUpperBound S π ℓ s lam δ q ∧
    (pacBayesUpperBound S π ℓ s lam δ q = pacBayesUpperBound S π ℓ s lam δ qG ↔
      Set.EqOn q qG (S : Set H)) := by
  intro qG
  let negEmp : H → ℝ := fun h => -empRisk s (ℓ h)
  have hqGFull : IsFullSupportPrior S qG := tiltedLaw_isFullSupportPrior S π negEmp lam hπ
  have hRel : ∀ r : H → ℝ,
      pacBayesUpperBound S π ℓ s lam δ r =
        -dvObjective S π negEmp lam r + Real.log (1 / δ) / lam + lam / (8 * (m : ℝ)) := by
    intro r
    unfold pacBayesUpperBound dvObjective
    have hNegSum : ∑ h ∈ S, r h * negEmp h = -(∑ h ∈ S, r h * empRisk s (ℓ h)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun h _ => by dsimp only [negEmp]; ring
    rw [hNegSum]
    field_simp [hlam.ne']
    ring
  have hGap : pacBayesUpperBound S π ℓ s lam δ q - pacBayesUpperBound S π ℓ s lam δ qG =
      lam⁻¹ * ProbabilityCore.klDiv S q qG := by
    rw [hRel q, hRel qG]
    have hDvAtt : dvObjective S π negEmp lam qG = riskSensitiveValue S π negEmp lam :=
      dvObjective_tiltedLaw S π negEmp hπ hlam
    have hDvGap := dv_gap_eq_kl S π negEmp q hπ hq hlam
    have hInv : (1 / lam : ℝ) = lam⁻¹ := one_div lam
    rw [hInv] at hDvGap
    change riskSensitiveValue S π negEmp lam - dvObjective S π negEmp lam q =
      lam⁻¹ * ProbabilityCore.klDiv S q qG at hDvGap
    linarith
  have hKlNN : 0 ≤ ProbabilityCore.klDiv S q qG :=
    ProbabilityCore.klDiv_nonneg S q qG hq.1 hq.2 (fun h hh => (hqGFull.1 h hh).le) hqGFull.2
      (fun h hh hz => absurd hz (hqGFull.1 h hh).ne')
  have hLe : pacBayesUpperBound S π ℓ s lam δ qG ≤ pacBayesUpperBound S π ℓ s lam δ q := by
    have hProdNN : 0 ≤ lam⁻¹ * ProbabilityCore.klDiv S q qG :=
      mul_nonneg (inv_nonneg.mpr hlam.le) hKlNN
    linarith
  have hEqIff : pacBayesUpperBound S π ℓ s lam δ q = pacBayesUpperBound S π ℓ s lam δ qG ↔
      Set.EqOn q qG (S : Set H) := by
    have hKlZero := ProbabilityCore.klDiv_eq_zero_iff S q qG hq.1 hq.2
      (fun h hh => (hqGFull.1 h hh).le) hqGFull.2
      (fun h hh hz => absurd hz (hqGFull.1 h hh).ne')
    constructor
    · intro hEq
      have hMulZero : lam⁻¹ * ProbabilityCore.klDiv S q qG = 0 := by linarith
      have hKl0 : ProbabilityCore.klDiv S q qG = 0 :=
        (mul_eq_zero.mp hMulZero).resolve_left (inv_ne_zero hlam.ne')
      intro h hh
      exact hKlZero.mp hKl0 h hh
    · intro hEqOn
      have hKl0 : ProbabilityCore.klDiv S q qG = 0 := hKlZero.mpr fun h hh => hEqOn hh
      rw [hKl0, mul_zero] at hGap
      linarith
  exact ⟨hqGFull, hGap, hLe, hEqIff⟩

/-! ## 4. Wall B — Zero-Support Countermodel & Vanishing-Prior KL Blowup -/

/-- **Wall B1 (`dv_fails_without_full_support`):**
Without `IsFullSupportPrior S π`, the real formula `ProbabilityCore.klDiv` uses `Real.log 0 = 0`,
so taking `π = (1, 0)`, `q = (0, 1)`, `ℓ = (0, 2)` on `Bool` gives `klDiv = 0` and
`dvObjective = 2 > 0 = riskSensitiveValue`, directly refuting Donsker–Varadhan without full support
(whereas extended `ℝ≥0∞` KL divergence is `+∞`). -/
theorem dv_fails_without_full_support :
    let S : Finset Bool := Finset.univ
    let π : Bool → ℝ := fun b => if b then 0 else 1
    let q : Bool → ℝ := fun b => if b then 1 else 0
    let ℓ : Bool → ℝ := fun b => if b then 2 else 0
    IsSimplexDist S π ∧
    IsSimplexDist S q ∧
    ¬ IsFullSupportPrior S π ∧
    ProbabilityCore.klDiv S q π = 0 ∧
    dvObjective S π ℓ 1 q = 2 ∧
    riskSensitiveValue S π ℓ 1 = 0 ∧
    riskSensitiveValue S π ℓ 1 < dvObjective S π ℓ 1 q := by
  intro S π q ℓ
  have hπSimp : IsSimplexDist S π := by
    refine ⟨fun b _ => by cases b <;> norm_num [π], ?_⟩
    simp [S, π]
  have hqSimp : IsSimplexDist S q := by
    refine ⟨fun b _ => by cases b <;> norm_num [q], ?_⟩
    simp [S, q]
  have hNotFull : ¬ IsFullSupportPrior S π := by
    intro hFull
    have hPos := hFull.1 true (Finset.mem_univ true)
    simp [π] at hPos
  have hKl0 : ProbabilityCore.klDiv S q π = 0 := by
    unfold ProbabilityCore.klDiv
    simp [S, q, π]
  have hDv : dvObjective S π ℓ 1 q = 2 := by
    unfold dvObjective
    rw [hKl0]
    simp [S, q, ℓ]
  have hRsv : riskSensitiveValue S π ℓ 1 = 0 := by
    unfold riskSensitiveValue partitionFn
    simp [S, π, ℓ]
  exact ⟨hπSimp, hqSimp, hNotFull, hKl0, hDv, hRsv, by linarith⟩

/-- Exact KL divergence of a Dirac point-mass posterior `δ_{h*}` against any prior with
`π h* = ε > 0` equals `Real.log (1 / ε)`. -/
theorem kl_dirac_eq_log_inv {H : Type*} [DecidableEq H] (S : Finset H)
    {hStar : H} (hhStar : hStar ∈ S) (π : H → ℝ) {ε : ℝ} (hπStar : π hStar = ε) :
    ProbabilityCore.klDiv S (fun h => if h = hStar then 1 else 0) π = Real.log (1 / ε) := by
  unfold ProbabilityCore.klDiv
  rw [Finset.sum_eq_single hStar]
  · simp [hπStar, one_div, Real.log_inv]
  · intro h _ hne
    simp [hne]
  · intro hnot
    exact absurd hhStar hnot

/-- **Wall B2 (`kl_blows_up_as_prior_vanishes`):**
For the Dirac posterior `δ_{true}` on `Bool` and full-support prior `π_ε = (1 - ε, ε)` (`0 < ε < 1`),
`klDiv = Real.log (1 / ε)`, which diverges to `+∞` as `ε → 0⁺` (exceeding every finite threshold `M`). -/
theorem kl_blows_up_as_prior_vanishes :
    let S : Finset Bool := Finset.univ
    let q : Bool → ℝ := fun b => if b then 1 else 0
    let priorOf : ℝ → Bool → ℝ := fun ε b => if b then ε else 1 - ε
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      IsFullSupportPrior S (priorOf ε) ∧
      ProbabilityCore.klDiv S q (priorOf ε) = Real.log (1 / ε)) ∧
    Filter.Tendsto (fun ε : ℝ => ProbabilityCore.klDiv S q (priorOf ε))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    (∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ M < ProbabilityCore.klDiv S q (priorOf ε)) := by
  intro S q priorOf
  have hPoint : ∀ ε : ℝ, 0 < ε → ε < 1 →
      IsFullSupportPrior S (priorOf ε) ∧
      ProbabilityCore.klDiv S q (priorOf ε) = Real.log (1 / ε) := by
    intro ε hε0 hε1
    refine ⟨⟨fun b _ => by cases b <;> simp [priorOf] <;> linarith, by simp [S, priorOf]⟩, ?_⟩
    have hqEq : q = fun b : Bool => if b = true then (1 : ℝ) else 0 := by
      funext b
      cases b <;> simp [q]
    rw [hqEq]
    exact kl_dirac_eq_log_inv S (Finset.mem_univ true) (priorOf ε) (by simp [priorOf])
  have hLogTendsto :
      Filter.Tendsto (fun ε : ℝ => Real.log (1 / ε)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have h := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    have hFun : (Real.log ∘ fun x : ℝ => x⁻¹) = fun ε : ℝ => Real.log (1 / ε) := by
      funext ε
      simp [Function.comp, one_div]
    rwa [hFun] at h
  have hKlTendsto :
      Filter.Tendsto (fun ε : ℝ => ProbabilityCore.klDiv S q (priorOf ε))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    refine Filter.Tendsto.congr' ?_ hLogTendsto
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (hPoint ε hε.1 hε.2).2.symm
  have hExceeds : ∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      M < ProbabilityCore.klDiv S q (priorOf ε) := by
    intro M
    let ε : ℝ := Real.exp (-(max M 0 + 1))
    have hε0 : 0 < ε := Real.exp_pos _
    have hArgNeg : -(max M 0 + 1) < 0 := by linarith [le_max_right M 0]
    have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr hArgNeg
    refine ⟨ε, hε0, hε1, ?_⟩
    rw [(hPoint ε hε0 hε1).2]
    have hLogVal : Real.log (1 / ε) = max M 0 + 1 := by
      dsimp only [ε]
      rw [one_div, Real.log_inv, Real.log_exp]
      ring
    rw [hLogVal]
    linarith [le_max_left M 0]
  exact ⟨hPoint, hKlTendsto, hExceeds⟩

end StatisticalLearningBounds.PACBayes
