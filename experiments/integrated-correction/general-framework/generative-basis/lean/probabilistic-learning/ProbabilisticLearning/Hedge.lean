import Becoming.VotedElimination
import OperationalSpace.DonskerVaradhan
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import ConstructiveSynthesis.VilleSupermartingale

/-!
# Hedge with full information and private draws
AI-written (row PL, 29 November 2026).

On each round Hedge tilts a uniform law by negative cumulative loss. The same
potential controls the loss of the mixture and the expected loss of sampling from it.

* `mixed_regret_le` bounds the excess over every expert by `log N / η + η * T / 8`
  for a positive rate, a nonempty expert set, and losses in the unit interval.
  `rate_minimum` and `mixed_regret_le_sqrt` give the minimizing rate and its bound
  for `1 < N` and `0 < T`.
* `one_step_le` uses `OperationalSpace.DonskerVaradhan.tiltedLaw` and
  `finite_log_moment_le`. Its proof applies Mathlib's
  `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` to the loss
  centered under the finite law with masses pᵢ, at parameter −η.
  Told beside `OperationalSpace.DonskerVaradhan.expected_le_riskSensitiveValue`,
  it supplies the upper half of `E_p[−x] ≤ (log Z)/η ≤ E_p[−x] + η/8` for a
  full-support law p, a loss x in [0,1], positive η, and Z = E_p[exp(−ηx)].
  `comparator_le` calls `OperationalSpace.DonskerVaradhan.le_riskSensitiveValue_of_mem`
  on the negative cumulative loss of the comparator.
* `diagonal_escape` applies `Becoming.VotedElimination.two_constant_wall` and
  `mixed_regret_le_sqrt` to the same Boolean label sequence. The deterministic
  hard-label predictor misses all T rounds. On those labels, tuned Hedge's mixed
  loss exceeds either constant expert's loss by at most √(T log 2 / 2).
  The mixture's weights can be public because its loss is linear in those weights.
* When a single expert supplies a hard label, the draw is private and the loss
  vector is fixed before it. `expected_next_loss` identifies the conditional
  expected increment with the mixed loss. `expected_regret_le` then uses
  `ConstructiveSynthesis.Ville.treeExp_le_of_additive_slack` for expected external regret.
* `two_expert_range` gives excess B/2 over expert zero on losses (0,B) at any rate.
  Varying B defeats any range-independent bound for uniform-start Hedge.

Freund and Schapire (1997) introduced Hedge. Cesa-Bianchi and Lugosi (2006,
Theorem 2.2) give the regret constants above. The exponential moment estimate is
Hoeffding’s lemma (1963).
-/

namespace ProbabilisticLearning.Hedge

open Finset OperationalSpace.DonskerVaradhan
open scoped BigOperators

open MeasureTheory ProbabilityTheory in
/-- Finite Hoeffding bound for the exponential moment of any unit-interval loss. -/
theorem finite_log_moment_le {N : ℕ} {p x : Fin N → ℝ} {η : ℝ} (_hη : 0 ≤ η)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    Real.log (∑ i, p i * Real.exp (-η * x i)) ≤ -η * (∑ i, p i * x i) + η ^ 2 / 8 := by
  let law := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hs, ENNReal.ofReal_one])
  have integrate (f : Fin N → ℝ) : (∫ i, f i ∂law.toMeasure) = ∑ i, p i * f i := by
    simp [law, PMF.integral_eq_sum, ENNReal.toReal_ofReal, hp, smul_eq_mul]
  let m := ∑ i, p i * x i
  have centered : (∫ i, x i - m ∂law.toMeasure) = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integrate]
    simp [m]
  have bounded : ∀ᵐ i ∂law.toMeasure, x i - m ∈ Set.Icc (-m) (1 - m) :=
    ae_of_all _ fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hg : HasSubgaussianMGF (fun i => x i - m) (1 / 4) law.toMeasure := by
    convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (measurable_of_finite _).aemeasurable bounded centered using 1
    norm_num [sub_neg_eq_add]
  have bound := hg.cgf_le (-η)
  simp only [cgf, sub_eq_add_neg, mgf_add_const] at bound
  rw [Real.log_mul (mgf_pos Integrable.of_finite).ne' (Real.exp_pos _).ne',
    Real.log_exp, mgf, integrate] at bound
  norm_num at bound
  change Real.log _ ≤ -η * m + η ^ 2 / 8
  simp only [neg_mul]
  linarith only [bound]

/-- Uniform reference law on a nonempty family of experts. -/
theorem uniform_prior {N : ℕ} (hN : 0 < N) :
    IsFullSupportPrior univ (fun _ : Fin N => (N : ℝ)⁻¹) := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨fun _ _ => inv_pos.mpr h, by simp [nsmul_eq_mul, h.ne']⟩

/-- Partition function relative to the uniform reference law, equal to one initially. -/
noncomputable def normalizer {N : ℕ} (η : ℝ) (L : Fin N → ℝ) : ℝ :=
  partitionFn univ (fun _ => (N : ℝ)⁻¹) (fun i => -L i) η

/-- The law for a private draw after cumulative losses L have been observed. -/
noncomputable def expertLaw {N : ℕ} (η : ℝ) (L : Fin N → ℝ) (i : Fin N) : ℝ :=
  tiltedLaw univ (fun _ => (N : ℝ)⁻¹) (fun i => -L i) η i

theorem expertLaw_prior {N : ℕ} (hN : 0 < N) (η : ℝ) (L : Fin N → ℝ) :
    IsFullSupportPrior univ (expertLaw η L) :=
  tiltedLaw_isFullSupportPrior univ _ (fun i => -L i) η (uniform_prior hN)

theorem normalizer_start {N : ℕ} (hN : 0 < N) (η : ℝ) :
    normalizer η (0 : Fin N → ℝ) = 1 := by
  simpa [normalizer, partitionFn] using (uniform_prior hN).2

/-- Loss of the current mixture against one fixed vector of expert losses. -/
noncomputable def mixed {N : ℕ} (η : ℝ) (L x : Fin N → ℝ) : ℝ :=
  ∑ i, expertLaw η L i * x i

/-- The change in the log partition function is controlled by the current mixed loss. -/
theorem one_step_le {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 ≤ η) (L x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    Real.log (normalizer η (L + x)) + η * mixed η L x ≤
      Real.log (normalizer η L) + η ^ 2 / 8 := by
  have pos (v : Fin N → ℝ) : 0 < normalizer η v :=
    partitionFn_pos univ _ (fun i => -v i) η (uniform_prior hN)
  have ratio : ∑ i, expertLaw η L i * Real.exp (-η * x i) =
      normalizer η (L + x) / normalizer η L := by
    rw [normalizer, partitionFn, sum_div]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply, neg_add_rev, mul_add, Real.exp_add, mul_neg, neg_mul,
      expertLaw, tiltedLaw, normalizer]
    ring
  have hp := expertLaw_prior hN η L
  have h := finite_log_moment_le hη (fun i => (hp.1 i (mem_univ _)).le) hp.2 hx
  rw [ratio, Real.log_div (pos _).ne' (pos _).ne'] at h
  unfold mixed
  linarith

/-- The Donsker–Varadhan pointwise bound applied to the comparator's negative cumulative loss. -/
theorem comparator_le {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) (L : Fin N → ℝ) (i : Fin N) :
    -η * L i ≤ Real.log (normalizer η L) + Real.log N := by
  have h := le_riskSensitiveValue_of_mem univ _ (fun j => -L j) (uniform_prior hN) (mem_univ i) hη
  change -L i + Real.log (N : ℝ)⁻¹ / η ≤ (1 / η) * Real.log (normalizer η L) at h
  rw [Real.log_inv] at h
  field_simp [hη] at h
  linarith

/-- Total mixed loss, with the tilt at t using exactly the rounds strictly before t. -/
noncomputable def mixedLoss {T N : ℕ} (η : ℝ) (ℓ : Fin T → Fin N → ℝ) : ℝ :=
  ∑ t, mixed η (fun i => ∑ s < t, ℓ s i) (ℓ t)

theorem potential_through {T N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 ≤ η)
    (ℓ : Fin T → Fin N → ℝ) (hℓ : ∀ t i, ℓ t i ∈ Set.Icc 0 1) :
    Real.log (normalizer η (fun i => ∑ t, ℓ t i)) + η * mixedLoss η ℓ ≤ η ^ 2 * T / 8 := by
  induction T with
  | zero =>
    simp [mixedLoss]
    change Real.log (normalizer η (0 : Fin N → ℝ)) ≤ 0
    rw [normalizer_start hN, Real.log_one]
  | succ k ih =>
    let prev := fun (t : Fin k) => ℓ t.castSucc
    let L := fun i => ∑ t, prev t i
    let x := ℓ (Fin.last k)
    have earlier := ih prev (fun t i => hℓ t.castSucc i)
    have last := one_step_le hN hη L x (hℓ _)
    have split : mixedLoss η ℓ = mixedLoss η prev + mixed η L x := by
      unfold mixedLoss
      rw [Fin.sum_univ_castSucc]
      simp [Fin.sum_Iio_castSucc, Fin.Iio_last_eq_map, L, prev, x]
    have total : (fun i => ∑ t, ℓ t i) = L + x := by
      funext i
      exact Fin.sum_univ_castSucc _
    rw [split, total, Nat.cast_succ]
    change Real.log (normalizer η L) + η * mixedLoss η prev ≤ _ at earlier
    linarith

/-- Pathwise regret against any expert, including one selected in hindsight. Since the mixture
uses only past losses, the fixed-sequence inequality applies to each loss sequence generated by
an adaptive adversary, even one that sees the current weights. -/
theorem mixed_regret_le {T N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η)
    (ℓ : Fin T → Fin N → ℝ) (hℓ : ∀ t i, ℓ t i ∈ Set.Icc 0 1) (i : Fin N) :
    mixedLoss η ℓ - ∑ t, ℓ t i ≤ Real.log N / η + η * T / 8 := by
  have h := potential_through hN hη.le ℓ hℓ
  have hi := comparator_le hN hη (fun j => ∑ t, ℓ t j) i
  apply (mul_le_mul_iff_right₀ hη).mp
  field_simp [hη.ne']
  linarith

/-- The tuned rate attains the least value of the bound over all positive rates. -/
theorem rate_minimum {T N : ℕ} (hN : 1 < N) (hT : 0 < T) :
    let η := Real.sqrt (8 * Real.log N / T)
    Real.log N / η + η * T / 8 = Real.sqrt (T * Real.log N / 2) ∧
      ∀ r : ℝ, 0 < r → Real.sqrt (T * Real.log N / 2) ≤ Real.log N / r + r * T / 8 := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  let η := Real.sqrt (8 * Real.log N / T)
  have he : 0 < η := Real.sqrt_pos.2 (by positivity)
  have hesq : η ^ 2 * T = 8 * Real.log N := by
    rw [show η ^ 2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 8 * Real.log N / T)]
    field_simp
  have half : Real.log N / η = η * T / 8 := by
    apply (div_eq_iff he.ne').2
    linarith
  have attains : Real.log N / η + η * T / 8 = Real.sqrt (T * Real.log N / 2) := by
    rw [half, eq_comm]
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    nlinarith [show η ^ 2 * T * T = 8 * Real.log N * T by rw [hesq]]
  refine ⟨attains, fun r hr => ?_⟩
  rw [← attains, half]
  apply (mul_le_mul_iff_right₀ hr).mp
  field_simp [hr.ne']
  nlinarith [mul_nonneg (sq_nonneg (r - η)) ht.le]

/-- At the minimizing positive rate, the square-root regret bound. -/
theorem mixed_regret_le_sqrt {T N : ℕ} (hN : 1 < N) (hT : 0 < T)
    (ℓ : Fin T → Fin N → ℝ) (hℓ : ∀ t i, ℓ t i ∈ Set.Icc 0 1) (i : Fin N) :
    mixedLoss (Real.sqrt (8 * Real.log N / T)) ℓ - ∑ t, ℓ t i ≤
      Real.sqrt (T * Real.log N / 2) := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  exact (mixed_regret_le (by omega) (Real.sqrt_pos.2 (by positivity)) ℓ hℓ i).trans_eq
    (rate_minimum hN hT).1

/-- On a hard-label predictor's own diagonal it misses every round. Hedge's mixed loss on
those same labels satisfies the tuned regret bound against each of the two constant labels. -/
theorem diagonal_escape (p : List Bool → Bool) (T : ℕ) :
    let d := Becoming.Learning.diagonal (fun s => some (p s)) Bool.not false
    let ℓ : Fin T → Fin 2 → ℝ := fun t i => if (i == 1) == d t.val then 0 else 1
    let η := Real.sqrt (8 * Real.log 2 / T)
    Becoming.VotedElimination.predictionMisses p d T = T ∧
      ∀ i, mixedLoss η ℓ - ∑ t, ℓ t i ≤ Real.sqrt (T * Real.log 2 / 2) := by
  intro d ℓ η
  refine ⟨(Becoming.VotedElimination.two_constant_wall p T).1, fun i => ?_⟩
  by_cases hT : T = 0
  · subst T
    simp [mixedLoss]
  · have bounded (t : Fin T) (j : Fin 2) : ℓ t j ∈ Set.Icc 0 1 := by
      dsimp only [ℓ]
      split <;> norm_num [Set.mem_Icc]
    exact mixed_regret_le_sqrt (N := 2) (by decide) (Nat.pos_of_ne_zero hT) ℓ bounded i

open ConstructiveSynthesis.Ville

/-- All full-information expert totals on a reverse-chronological history of draws. -/
noncomputable def expertTotals {N : ℕ} (ℓ : List (Fin N) → Fin N → ℝ) :
    List (Fin N) → Fin N → ℝ
  | [] => 0
  | _ :: h => expertTotals ℓ h + ℓ h

/-- Sum of the losses of the experts actually sampled along a history. -/
noncomputable def realizedLoss {N : ℕ} (ℓ : List (Fin N) → Fin N → ℝ) :
    List (Fin N) → ℝ
  | [] => 0
  | i :: h => realizedLoss ℓ h + ℓ h i

/-- The history-dependent transition kernel for the repository's finite probability tree. -/
noncomputable def drawKernel {N : ℕ} (hN : 0 < N) (η : ℝ)
    (ℓ : List (Fin N) → Fin N → ℝ) (h : List (Fin N)) : ObservationalFidelity.FinDist (Fin N) where
  w := expertLaw η (expertTotals ℓ h)
  nonneg i := ((expertLaw_prior hN η _).1 i (mem_univ _)).le
  sum_eq_one := (expertLaw_prior hN η _).2

/-- Conditional on any history, the next draw adds exactly the mixed loss in expectation. -/
theorem expected_next_loss {N : ℕ} (hN : 0 < N) (η : ℝ)
    (ℓ : List (Fin N) → Fin N → ℝ) (h : List (Fin N)) :
    treeExp (drawKernel hN η ℓ) (realizedLoss ℓ) h 1 =
      realizedLoss ℓ h + mixed η (expertTotals ℓ h) (ℓ h) := by
  let K := drawKernel hN η ℓ
  change ∑ i, (K h).w i * (realizedLoss ℓ h + ℓ h i) = _
  rw [Finset.sum_congr rfl (fun i _ => mul_add ..), sum_add_distrib, ← sum_mul,
    (K h).sum_eq_one, one_mul]
  rfl

/-- Expected external regret against a comparator that can select the best fixed expert on
the realized history. Each loss vector is fixed before the current private draw. A randomized
adversary with independent randomness is a mixture of these history-dependent strategies,
obtained by conditioning on its random seed (reading; not proved). -/
theorem expected_regret_le {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) (T : ℕ)
    (ℓ : List (Fin N) → Fin N → ℝ) (hℓ : ∀ h i, ℓ h i ∈ Set.Icc 0 1)
    (pick : List (Fin N) → Fin N) :
    treeExp (drawKernel hN η ℓ) (fun h => realizedLoss ℓ h - expertTotals ℓ h (pick h)) [] T ≤
      Real.log N / η + η * T / 8 := by
  let K := drawKernel hN η ℓ
  let offset (L : Fin N → ℝ) := (Real.log (normalizer η L) + Real.log N) / η
  let S (h : List (Fin N)) := realizedLoss ℓ h + offset (expertTotals ℓ h)
  have major (h : List (Fin N)) : realizedLoss ℓ h - expertTotals ℓ h (pick h) ≤ S h := by
    have hc := comparator_le hN hη (expertTotals ℓ h) (pick h)
    have b : -expertTotals ℓ h (pick h) ≤ offset (expertTotals ℓ h) := by
      apply (le_div_iff₀ hη).2
      linarith
    dsimp only [S]
    linarith
  have step (h : List (Fin N)) : ∑ i, (K h).w i * S (i :: h) ≤ S h + η / 8 := by
    let L := expertTotals ℓ h
    let x := ℓ h
    have cond := expected_next_loss hN η ℓ h
    change ∑ i, (K h).w i * realizedLoss ℓ (i :: h) = realizedLoss ℓ h + mixed η L x at cond
    change ∑ i, (K h).w i * (realizedLoss ℓ (i :: h) + offset (L + x)) ≤ _
    simp only [mul_add, sum_add_distrib, ← sum_mul, (K h).sum_eq_one, one_mul, cond]
    have drift := one_step_le hN hη.le L x (hℓ h)
    change realizedLoss ℓ h + mixed η L x + _ ≤ realizedLoss ℓ h + offset L + _
    dsimp only [offset]
    apply (mul_le_mul_iff_right₀ hη).mp
    field_simp [hη.ne']
    linarith
  apply (treeExp_mono K major [] T).trans
  have h := treeExp_le_of_additive_slack K S (η / 8) step [] T
  change treeExp K S [] T ≤ _
  calc
    _ ≤ S [] + T * (η / 8) := h
    _ = _ := by
      simp [S, realizedLoss, expertTotals, offset, normalizer_start hN]
      ring

/-- One round at the uniform start has excess B/2 over expert zero for losses (0,B). -/
theorem two_expert_range (η B : ℝ) :
    let ℓ : Fin 1 → Fin 2 → ℝ := fun _ i => if i = 0 then 0 else B
    mixedLoss η ℓ - ∑ t, ℓ t 0 = B / 2 := by
  norm_num [mixedLoss, mixed, expertLaw, tiltedLaw, partitionFn, Fin.sum_univ_two]
  ring

end ProbabilisticLearning.Hedge

