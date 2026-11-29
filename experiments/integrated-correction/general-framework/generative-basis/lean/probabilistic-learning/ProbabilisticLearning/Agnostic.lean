import Becoming.Learning
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Empirical and population risk for a finite class
AI-written (row PL, 29 November 2026).

How accurately does a record compare rules when even the best rule can have positive loss?

* On a labelled record, predictors agreeing on the recorded inputs have the same empirical
  loss and qualify together as minimisers (`erm_through_inputs`, by
  `Becoming.Learning.Training.loss_through`). If the class can combine each member's
  recorded predictions with any class-attainable value at an input, so can the minimisers.
  `erm_free_at` applies `Becoming.Learning.Training.unselected_beyond_data` to this selection.
* For a fixed finite family of measurable losses in [0, 1] on any measurable example space,
  `uniform_error_le` bounds the probability that any empirical risk differs from its mean by
  at least `a ≥ 0` by `2 |H| exp (-2 m a²)` for `m` independent draws of one law.
  Hoeffding (1963) gives the bounded-variable inequality. Its one-draw step here uses
  `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`.
  `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` applies to the centred loss and its
  negative on the product measure. A finite union covers the family. On a finite discrete
  example space, measurability is automatic (`uniform_error_le_finite`).
* Outside that event, every empirical minimiser has risk less than the risk of each
  competitor plus `2a` (`erm_excess_lt`). The same probability bound covers the event that
  any empirical minimiser has excess risk at least `2a` (`erm_excess_probability_le`).
  `erm_free_excess` applies this bound to the labelled-record selection in `erm_free_at`.
  Outside one exceptional event, every class-attainable value at a free input has a
  minimising witness with the chosen recorded predictions, and every such witness has
  excess risk below `2a`.
* Copying one draw into every position preserves every coordinate law (`copied_coord`).
  For a fair bit, the loss `cond z 1 0` is one on true and zero on false. Its empirical
  risk on a copied record deviates from its mean by one half with probability one for
  every positive record length (`copied_draws_do_not_concentrate`).
  At two draws and a singleton family this exceeds the independent bound `2 exp (-1)`
  (`copied_uniform_bound_fails`).

Told beside the measure results, `Becoming.SurvivingDraws.copied_does_not_decay` gives
the counting form of the copying obstruction. `Becoming.SurvivingDraws.output_bad_le`
and `Becoming.SurvivingDraws.sample_certificate` give the realizable upper bound. For
accuracy ε and failure probability δ, m of order log(|H|/δ)/ε suffices there, and m of
order log(|H|/δ)/ε² suffices here (0 < ε, δ ≤ 1/2 and H nonempty). These sample-size
inversions are readings of the upper bounds. `Becoming.FreeMass.shattering_wall` proves
that when a class shatters 2m distinct inputs with m > 0, every learner has a realizable
target on which m independent uniform draws from those inputs give risk at least 1/8
with probability at least 1/7.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace ProbabilisticLearning.Agnostic

variable {X Y L Z ι : Type*} {m : ℕ} {a : ℝ}

/-- The average weights each position equally, including repeated examples. -/
noncomputable def empRisk (s : Fin m → Z) (f : Z → ℝ) : ℝ :=
  (∑ i, f (s i)) / m

/-- Score a prediction against the label paired with its input. -/
def predictionLoss (ℓ : Y → L → ℝ) (g : X → Y) (z : X × L) : ℝ :=
  ℓ (g z.1) z.2

open Becoming.Learning

/-- Empirical minimisation compares predictors through their values at the recorded inputs. -/
theorem erm_through_inputs (s : Fin m → X × L) (ℓ : Y → L → ℝ) (C : Set (X → Y)) :
    Training.Through (Training.AgreeOn (· ∈ Set.range (Prod.fst ∘ s)))
      (fun g => ∀ g' ∈ C, empRisk s (predictionLoss ℓ g) ≤ empRisk s (predictionLoss ℓ g')) := by
  refine Training.loss_through (fun g => empRisk s (predictionLoss ℓ g)) ?_
    (fun r => ∀ g' ∈ C, r ≤ empRisk s (predictionLoss ℓ g'))
  intro g g' agree
  apply congrArg (fun r : ℝ => r / m)
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun y => ℓ y (s i).2) (agree (s i).1 ⟨i, rfl⟩)

/-- Any value available at a free input is attained by a minimiser agreeing with the chosen
minimiser on all recorded inputs. -/
theorem erm_free_at (s : Fin m → X × L) (ℓ : Y → L → ℝ) (C : Set (X → Y)) (x : X)
    (free : Free (· ∈ C) (· ∈ Set.range (Prod.fst ∘ s)) x)
    {g g' : X → Y} (member : g ∈ C) (member' : g' ∈ C)
    (chosen : ∀ k ∈ C, empRisk s (predictionLoss ℓ g) ≤ empRisk s (predictionLoss ℓ k)) :
    ∃ h ∈ C, (∀ k ∈ C, empRisk s (predictionLoss ℓ h) ≤ empRisk s (predictionLoss ℓ k)) ∧
      Training.AgreeOn (· ∈ Set.range (Prod.fst ∘ s)) h g ∧ h x = g' x :=
  Training.unselected_beyond_data (erm_through_inputs s ℓ C) free member member' chosen

variable [MeasurableSpace Z]

/-- Population risk under the one-example sampling law. -/
noncomputable def risk (D : Measure Z) (f : Z → ℝ) : ℝ := ∫ z, f z ∂D

/-- Each coordinate independently has law `D`. The counting analogue is `Becoming.SurvivingDraws.draws`. -/
noncomputable abbrev draws (D : Measure Z) (m : ℕ) : Measure (Fin m → Z) :=
  Measure.pi (fun _ : Fin m => D)

/-- A centred unit-interval loss has sub-Gaussian parameter one quarter. -/
theorem centered_loss_subgaussian (D : Measure Z) [IsProbabilityMeasure D]
    (f : Z → ℝ) (hf : Measurable f) (hb : ∀ z, f z ∈ Set.Icc 0 1) :
    HasSubgaussianMGF (fun z => f z - risk D f) (1 / 4) D := by
  have hbound : ∀ᵐ z ∂D, f z - risk D f ∈ Set.Icc (-risk D f) (1 - risk D f) :=
    ae_of_all D fun z => ⟨by linarith [(hb z).1], by linarith [(hb z).2]⟩
  have hzero : (∫ z, f z - risk D f ∂D) = 0 := by
    rw [integral_sub (Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all D hb))
      (integrable_const _)]
    simp [risk]
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (hf.sub_const _).aemeasurable hbound hzero
  convert h using 1
  norm_num [sub_neg_eq_add]

/-- The upper tail of a sum of independent copies, at the threshold for the average. -/
theorem sum_upper_le (D : Measure Z) [IsProbabilityMeasure D]
    (X : Z → ℝ) (hX : HasSubgaussianMGF X (1 / 4) D) (ha : 0 ≤ a) :
    (draws D m).real {s | a * m ≤ ∑ i, X (s i)} ≤ Real.exp (-2 * m * a ^ 2) := by
  have hi := iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ => X)
    (fun _ => hX.aemeasurable)
  have hcoord (i : Fin m) :
      HasSubgaussianMGF (fun s : Fin m → Z => X (s i)) (1 / 4) (draws D m) := by
    have he := measurePreserving_eval (fun _ : Fin m => D) i
    exact HasSubgaussianMGF.of_map he.measurable.aemeasurable (he.map_eq.symm ▸ hX)
  apply (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (s := Finset.univ) (c := fun _ => 1 / 4) (fun i _ => hcoord i)
    (mul_nonneg ha (Nat.cast_nonneg m))).trans_eq
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  by_cases hm : (m : ℝ) = 0
  · simp [hm]
  field_simp [hm]
  ring

/-- The two one-sided sum bounds cover the absolute deviation of one empirical risk. -/
theorem error_le (D : Measure Z) [IsProbabilityMeasure D]
    (f : Z → ℝ) (hf : Measurable f) (hb : ∀ z, f z ∈ Set.Icc 0 1)
    (ha : 0 ≤ a) :
    (draws D m).real {s | a ≤ |empRisk s f - risk D f|} ≤
      2 * Real.exp (-2 * m * a ^ 2) := by
  let X := fun z => f z - risk D f
  have hX := centered_loss_subgaussian D f hf hb
  have total (s : Fin m → Z) : (∑ i, X (s i)) = (empRisk s f - risk D f) * m := by
    by_cases hm : m = 0
    · subst m
      simp
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simp [X, empRisk, Finset.sum_sub_distrib, nsmul_eq_mul, sub_mul, hm']
    ring
  calc
    _ ≤ (draws D m).real
        ({s | a * m ≤ ∑ i, X (s i)} ∪ {s | a * m ≤ ∑ i, (-X) (s i)}) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro s hs
      change a ≤ |empRisk s f - risk D f| at hs
      rcases le_abs.mp hs with h | h
      · left
        change a * m ≤ ∑ i, X (s i)
        rw [total]
        exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m)
      · right
        change a * m ≤ ∑ i, -(X (s i))
        rw [Finset.sum_neg_distrib, total, ← neg_mul]
        exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := (add_le_add (sum_upper_le D X hX ha)
      (sum_upper_le D (-X) hX.neg ha)).trans_eq (by ring)

/-- Uniform deviation for a fixed finite family of measurable bounded losses. -/
theorem uniform_error_le (D : Measure Z) [IsProbabilityMeasure D] (H : Finset ι)
    (loss : ι → Z → ℝ) (measurable : ∀ h ∈ H, Measurable (loss h))
    (bounded : ∀ h ∈ H, ∀ z, loss h z ∈ Set.Icc 0 1) (ha : 0 ≤ a) :
    (draws D m).real {s | ∃ h ∈ H, a ≤ |empRisk s (loss h) - risk D (loss h)|} ≤
      2 * H.card * Real.exp (-2 * m * a ^ 2) := by
  let E := fun h => {s : Fin m → Z | a ≤ |empRisk s (loss h) - risk D (loss h)|}
  calc
    _ = (draws D m).real (⋃ h ∈ H, E h) := by
      congr 1
      ext s
      simp [E]
    _ ≤ ∑ h ∈ H, (draws D m).real (E h) := measureReal_biUnion_finset_le H E
    _ ≤ ∑ _h ∈ H, 2 * Real.exp (-2 * m * a ^ 2) := by
      exact Finset.sum_le_sum fun h hh =>
        error_le D (loss h) (measurable h hh) (bounded h hh) ha
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- On a finite discrete example space every loss is measurable. -/
theorem uniform_error_le_finite [Finite Z] [MeasurableSingletonClass Z]
    (D : Measure Z) [IsProbabilityMeasure D] (H : Finset ι) (loss : ι → Z → ℝ)
    (bounded : ∀ h ∈ H, ∀ z, loss h z ∈ Set.Icc 0 1) (ha : 0 ≤ a) :
    (draws D m).real {s | ∃ h ∈ H, a ≤ |empRisk s (loss h) - risk D (loss h)|} ≤
      2 * H.card * Real.exp (-2 * m * a ^ 2) :=
  uniform_error_le D H loss (fun _ _ => measurable_of_finite _) bounded ha

/-- On every record outside the deviation event, compare any empirical minimiser to any rival. -/
theorem erm_excess_lt (D : Measure Z) (H : Finset ι) (loss : ι → Z → ℝ) (s : Fin m → Z)
    (outside : ¬ ∃ h ∈ H, a ≤ |empRisk s (loss h) - risk D (loss h)|)
    {best : ι} (member : best ∈ H)
    (minimises : ∀ h ∈ H, empRisk s (loss best) ≤ empRisk s (loss h)) :
    ∀ h ∈ H, risk D (loss best) - risk D (loss h) < 2 * a := by
  have close (h : ι) (hh : h ∈ H) : |empRisk s (loss h) - risk D (loss h)| < a :=
    lt_of_not_ge fun hbad => outside ⟨h, hh, hbad⟩
  intro h hh
  linarith [(abs_lt.mp (close best member)).1, (abs_lt.mp (close h hh)).2, minimises h hh]

/-- Probability that some empirical minimiser, including a tied one, has excess at least `2a`. -/
theorem erm_excess_probability_le (D : Measure Z) [IsProbabilityMeasure D] (H : Finset ι)
    (loss : ι → Z → ℝ) (measurable : ∀ h ∈ H, Measurable (loss h))
    (bounded : ∀ h ∈ H, ∀ z, loss h z ∈ Set.Icc 0 1) (ha : 0 ≤ a) :
    (draws D m).real {s | ∃ best ∈ H, (∀ h ∈ H, empRisk s (loss best) ≤ empRisk s (loss h)) ∧
      ∃ h ∈ H, 2 * a ≤ risk D (loss best) - risk D (loss h)} ≤
      2 * H.card * Real.exp (-2 * m * a ^ 2) := by
  apply le_trans _ (uniform_error_le D H loss measurable bounded ha)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro s ⟨best, member, minimises, h, hh, excess⟩
  by_contra outside
  exact (not_lt_of_ge excess) (erm_excess_lt D H loss s outside member minimises h hh)

/-- A single exceptional event covers every free input and every empirical minimiser.
Outside it the set of minimisers matching the recorded predictions and the requested
class-attainable value is nonempty, and every member has excess risk below `2a`. -/
theorem erm_free_excess [MeasurableSpace (X × L)] (D : Measure (X × L)) [IsProbabilityMeasure D]
    (C : Set (X → Y)) [Fintype C] (ℓ : Y → L → ℝ)
    (measurable : ∀ g ∈ C, Measurable (predictionLoss ℓ g))
    (bounded : ∀ g ∈ C, ∀ z, predictionLoss ℓ g z ∈ Set.Icc 0 1) (ha : 0 ≤ a) :
    let minimises := fun (s : Fin m → X × L) (g : X → Y) =>
      ∀ k ∈ C, empRisk s (predictionLoss ℓ g) ≤ empRisk s (predictionLoss ℓ k)
    let excess := fun g k => risk D (predictionLoss ℓ g) - risk D (predictionLoss ℓ k)
    let bad := {s | ∃ h ∈ C, minimises s h ∧ ∃ k ∈ C, 2 * a ≤ excess h k}
    (draws D m).real bad ≤ 2 * C.toFinset.card * Real.exp (-2 * m * a ^ 2) ∧
      ∀ s ∉ bad, ∀ x, Free (· ∈ C) (· ∈ Set.range (Prod.fst ∘ s)) x →
        ∀ g ∈ C, minimises s g → ∀ g' ∈ C,
          let witnesses := {h | h ∈ C ∧ minimises s h ∧
            Training.AgreeOn (· ∈ Set.range (Prod.fst ∘ s)) h g ∧ h x = g' x}
          witnesses.Nonempty ∧ ∀ h ∈ witnesses, ∀ k ∈ C, excess h k < 2 * a := by
  refine ⟨?_, ?_⟩
  · simpa only [Set.mem_toFinset] using erm_excess_probability_le (m := m) D C.toFinset
      (predictionLoss ℓ) (fun g hg => measurable g (Set.mem_toFinset.mp hg))
      (fun g hg => bounded g (Set.mem_toFinset.mp hg)) ha
  · intro s good x free g member chosen g' member'
    refine ⟨erm_free_at s ℓ C x free member member' chosen, ?_⟩
    intro h witness k hk
    exact lt_of_not_ge fun high => good ⟨h, witness.1, witness.2.1, k, hk, high⟩

/-- Draw once and place that example at every position of the record. -/
noncomputable def copiedDraws (D : Measure Z) (m : ℕ) : Measure (Fin m → Z) :=
  D.map (fun z _ => z)

/-- Reading any individual coordinate of a copied record recovers the original law. -/
theorem copied_coord (D : Measure Z) (i : Fin m) :
    (copiedDraws D m).map (fun s => s i) = D := by
  have diag : Measurable (fun (z : Z) (_ : Fin m) => z) := measurable_pi_iff.mpr fun _ => measurable_id
  rw [copiedDraws, Measure.map_map (measurable_pi_apply i) diag]
  exact Measure.map_id

/-- The source law for the two-point copied-draw example. -/
noncomputable abbrev fairBit : Measure Bool := (PMF.bernoulli (1 / 2) (by norm_num)).toMeasure

/-- The indicator of true. -/
def bitLoss (z : Bool) : ℝ := cond z 1 0

/-- Every nonempty copied fair-bit record has a half-unit deviation. -/
theorem copied_draws_do_not_concentrate (m : ℕ) (hm : 0 < m) :
    (copiedDraws fairBit m).real {s | (1 / 2 : ℝ) ≤ |empRisk s bitLoss - risk fairBit bitLoss|} = 1 := by
  have hmean : risk fairBit bitLoss = 1 / 2 := by
    unfold risk fairBit bitLoss
    rw [PMF.bernoulli_expectation]
    norm_num
  have diag : Measurable (fun (b : Bool) (_ : Fin m) => b) := measurable_of_finite _
  rw [copiedDraws, map_measureReal_apply diag (Set.toFinite _).measurableSet]
  calc
    _ = fairBit.real Set.univ := by
      congr 1
      apply Set.eq_univ_of_forall
      intro b
      change (1 / 2 : ℝ) ≤ |empRisk (fun _ : Fin m => b) bitLoss - risk fairBit bitLoss|
      rw [hmean]
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      cases b <;> norm_num [empRisk, bitLoss, nsmul_eq_mul, hm']
    _ = 1 := probReal_univ

/-- At two draws the copied-record event has probability one, strictly above the uniform
bound for a singleton family at threshold one half. -/
theorem copied_uniform_bound_fails :
    2 * (({bitLoss} : Finset (Bool → ℝ)).card : ℝ) * Real.exp (-2 * (2 : ℝ) * (1 / 2) ^ 2) <
      (copiedDraws fairBit 2).real {s | ∃ f ∈ ({bitLoss} : Finset (Bool → ℝ)),
        (1 / 2 : ℝ) ≤ |empRisk s f - risk fairBit f|} := by
  simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.mem_singleton, exists_eq_left]
  rw [copied_draws_do_not_concentrate 2 (by decide),
    show -2 * (2 : ℝ) * (1 / 2) ^ 2 = -1 by norm_num,
    Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 1), one_mul]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]


end ProbabilisticLearning.Agnostic
