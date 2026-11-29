import ConstructiveSynthesis.VilleSupermartingale
import ExpectedFreeEnergyReals
import Becoming.SurvivingDraws

/-!
# Posterior concentration from separating evidence
AI-written (row PL, 29 November 2026).

After n independent draws, the probability that the truth's posterior is at most
1 − ε is bounded by a sum over rivals. Each term is the square root of the prior
odds times the one-draw affinity to the power n, divided by √ε. For finite model
and observation spaces, this bound tends to zero when the truth has positive prior,
ε > 0, and every positive-prior rival has a different observation law.

* `posterior_tail_le` applies finite Markov to `root_odds_of_error` and the exact
  expectation `expected_root_odds`, including for disjoint supports. Distinct
  laws have affinity below one (`affinity_lt_one`), giving `posterior_tail_tends_to_zero`.
* `posterior_tied_odds` specializes `Becoming.ExpectedFreeEnergy.coursePosterior_ratio_kept`.
  Told beside, this is the real-valued form of `Becoming.LumpedSeeking.posterior_ratio_kept`
  and `Becoming.LumpedSeeking.seek_tied`. Also told beside
  `Becoming.ExpectedFreeEnergy.givenCourse_eq_coursePosterior`, the course-posterior
  correspondence for natural weights.
* The tied-law wall shows why `posterior_tail_tends_to_zero` needs separation.
  When all laws coincide, `tied_posterior_eq_prior_prob_one` gives probability one
  of retaining the prior at every horizon. A candidate of zero prior weight has zero
  posterior weight after every record (`posterior_zero_prior`), showing why
  convergence needs `hj`. The posterior uses `Becoming.FreeEnergy.posterior`.
* `ratio_supermartingale` gives the one-step drift inequality for history-dependent
  likelihood ratios.
  `ratio_excursion_le` obtains the crossing bound from
  `ConstructiveSynthesis.Ville.anytime_ville_inequality`.
  `bernoulliEProcess_eq_pathRatio` identifies the Bernoulli e-process at the point
  null, and `kt_point_null_supermartingale` applies the ratio theorem to the KT
  forecast. Only the point null is proved here (`kt_point_null_supermartingale`).
* `noiseless_support_iff_learn` calls `Becoming.Narrowing.mem_learn`. For a
  candidate with positive prior and a common question law positive on each
  recorded question, positive posterior is equivalent to surviving the record.
  `posterior_bad_survives` joins this equivalence to
  `Becoming.SurvivingDraws.bad_fit_survives`. The independent-draw mass of records
  giving any bad rule positive posterior is at most the number of listed bad
  rules times Aⁿ. `bad_survives_iff_filtered_output` finds the witness by searching
  the bad sublist, so `posterior_bad_le` calls `Becoming.SurvivingDraws.output_bad_le`.
* `labeledLaw_eq_iff` characterizes equality of labeled laws by agreement on
  every positive-weight question. Such twins keep their prior odds
  (`posterior_tied_on_support`). The separation premise for posterior convergence
  is exactly disagreement somewhere on that support for each positive-prior
  rival (`labeled_separation_iff`).
* Told beside the counting model: `labeled_weight` is
  `Becoming.SeekingOffSupport.supportLik` over the reals. With a fixed question
  law, `noiseless_support_iff_learn` is the real twin of
  `Becoming.SeekingOffSupport.posterior_pos_iff_learn`, and `iid_courseLik` is
  the real twin of `Becoming.SeekingOffSupport.seek_passive`.

The affinity is due to Bhattacharyya (1943), the crossing inequality to Ville
(1939), and the Bernoulli predictor to Krichevsky and Trofimov (1981). The
shift decomposition discussed by Shimodaira (2000) and Ben-David et al. (2010)
belongs with `Becoming.SeekingOffSupport`. At the next revision of
`ConstructiveSynthesis.VilleSupermartingale`, move the general tree-expectation
lemmas `treeExp_le_on_support` and `treeExp_finset_sum` there.
-/

namespace ProbabilisticLearning.PosteriorConcentration

open ConstructiveSynthesis.Ville FiniteProb
open scoped BigOperators Topology

variable {X I : Type*} [Fintype X] [Fintype I]

/-- Rival likelihood divided by generating likelihood. Real division assigns
zero to the ratio whenever the generating path has probability zero. -/
noncomputable def pathRatio (K R : List X → FinDist X) (h : List X) : ℝ :=
  pathProb R h / pathProb K h

theorem ratio_cons (K R : List X → FinDist X) (h : List X) (x : X) :
    pathRatio K R (x :: h) = pathRatio K R h * ((R h).w x / (K h).w x) := by
  exact mul_div_mul_comm _ _ _ _

theorem ratio_supermartingale (K R : List X → FinDist X) :
    IsNonnegSupermartingale K (pathRatio K R) := by
  have hn (h : List X) : 0 ≤ pathRatio K R h :=
    div_nonneg (pathProb_nonneg R h) (pathProb_nonneg K h)
  refine ⟨hn, fun h => ?_⟩
  calc
    ∑ x, (K h).w x * pathRatio K R (x :: h) ≤ ∑ x, pathRatio K R h * (R h).w x := by
      apply Finset.sum_le_sum
      intro x _
      rw [ratio_cons, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hn h)
      by_cases hz : (K h).w x = 0
      · simpa [hz] using (R h).nonneg x
      · exact le_of_eq (by field_simp)
    _ = pathRatio K R h := by rw [← Finset.mul_sum, (R h).sum_eq_one, mul_one]

theorem ratio_excursion_le (K R : List X → FinDist X) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    treeProb K (crossed (pathRatio K R) (1 / α)) [] n ≤ α :=
  anytime_ville_inequality K _ hα (ratio_supermartingale K R) (by simp [pathRatio, pathProb]) n

/-- The point-null Bernoulli e-process is the predictable forecast's path
likelihood divided by that of the Bernoulli law with fixed rate p₀. -/
theorem bernoulliEProcess_eq_pathRatio {p₀ : ℝ} (h₀ : 0 < p₀) (h₁ : p₀ < 1)
    (pHat : List Bool → ℝ) (hp : ∀ h, 0 ≤ pHat h ∧ pHat h ≤ 1) (h : List Bool) :
    bernoulliEProcess p₀ pHat h = pathRatio (fun _ => bernoulliDist p₀ h₀.le h₁.le)
      (fun g => bernoulliDist (pHat g) (hp g).1 (hp g).2) h := by
  induction h with
  | nil => simp [bernoulliEProcess, pathRatio, pathProb]
  | cons b h ih =>
    rw [bernoulliEProcess_cons, ratio_cons, ih]
    cases b <;> rfl

theorem kt_point_null_supermartingale {p₀ : ℝ} (h₀ : 0 < p₀) (h₁ : p₀ < 1)
    (priorSucc priorTot cap : ℝ) (hcap : cap ≤ 1) :
    IsNonnegSupermartingale (fun _ => bernoulliDist p₀ h₀.le h₁.le)
      (bernoulliEProcess p₀ (ktForecast p₀ priorSucc priorTot cap)) := by
  let f := ktForecast p₀ priorSucc priorTot cap
  have hp (h) : 0 ≤ f h ∧ f h ≤ 1 := by
    have hb := ktForecast_bounds (priorSucc := priorSucc) (priorTot := priorTot) h₁.le hcap h
    exact ⟨h₀.le.trans hb.1, hb.2⟩
  rw [funext (bernoulliEProcess_eq_pathRatio h₀ h₁ f hp)]
  exact ratio_supermartingale _ _

/-- Bhattacharyya affinity of the one-observation laws. -/
noncomputable def affinity (p q : FinDist X) : ℝ := ∑ x, Real.sqrt (p.w x * q.w x)

theorem affinity_lt_one {p q : FinDist X} (hne : p ≠ q) : affinity p q < 1 := by
  obtain ⟨x, hx⟩ : ∃ x, p.w x ≠ q.w x := by
    by_contra! hall
    exact hne (FinDist.ext hall)
  have gap (a : X) : (p.w a + q.w a) - 2 * Real.sqrt (p.w a * q.w a) =
      (Real.sqrt (p.w a) - Real.sqrt (q.w a)) ^ 2 := by
    rw [Real.sqrt_mul (p.nonneg a)]
    nlinarith only [Real.sq_sqrt (p.nonneg a), Real.sq_sqrt (q.nonneg a)]
  have hx' : Real.sqrt (p.w x) ≠ Real.sqrt (q.w x) := by
    intro he
    apply hx
    rw [← Real.sq_sqrt (p.nonneg x), he, Real.sq_sqrt (q.nonneg x)]
  have hpos := Finset.sum_pos' (s := Finset.univ)
    (f := fun a => p.w a + q.w a - 2 * Real.sqrt (p.w a * q.w a))
    (fun a _ => by dsimp only; rw [gap]; exact sq_nonneg _)
    ⟨x, Finset.mem_univ x, by dsimp only; rw [gap]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hx')⟩
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, p.sum_eq_one, q.sum_eq_one,
    ← Finset.mul_sum] at hpos
  unfold affinity
  linarith

/-- An i.i.d. path under model i has its prior weight times its path probability
as joint weight. If all joint weights vanish, the posterior is zero everywhere. -/
noncomputable def posteriorAt (π : FinDist I) (P : I → FinDist X) (h : List X) : I → ℝ :=
  Becoming.FreeEnergy.posterior Finset.univ (fun i => π.w i * pathProb (fun _ => P i) h)

/-- Positive posterior is equivalent to positive prior and positive path likelihood,
including on records where all joint weights vanish. -/
theorem posteriorAt_pos_iff (π : FinDist I) (P : I → FinDist X) (h : List X) (i : I) :
    0 < posteriorAt π P h i ↔ 0 < π.w i ∧ 0 < pathProb (fun _ => P i) h := by
  let w := fun k => π.w k * pathProb (fun _ => P k) h
  have hn (k) : 0 ≤ w k := mul_nonneg (π.nonneg k) (pathProb_nonneg _ _)
  have hle : w i ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ i)
  change 0 < w i / ∑ k, w k ↔ _
  constructor
  · intro post
    have hp : 0 < w i := by
      by_contra! hz
      simp [(hn i).antisymm' hz] at post
    exact ⟨pos_of_mul_pos_left hp (pathProb_nonneg _ _), pos_of_mul_pos_right hp (π.nonneg i)⟩
  · rintro ⟨hi, hh⟩
    have hp : 0 < w i := mul_pos hi hh
    exact div_pos hp (hp.trans_le hle)

/-- Prior odds times path likelihood ratio, zero on null generating paths. -/
noncomputable def odds (π : FinDist I) (P : I → FinDist X) (j i : I) (h : List X) : ℝ :=
  (π.w i / π.w j) * pathRatio (fun _ => P j) (fun _ => P i) h

theorem weighted_root_ratio {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
  rcases ha.eq_or_lt with hz | hp
  · simp [← hz]
  · rw [Real.sqrt_div hb, Real.sqrt_mul ha]
    field_simp [(Real.sqrt_pos.2 hp).ne']
    nlinarith only [Real.sq_sqrt ha, congrArg (fun t => t * Real.sqrt b) (Real.sq_sqrt ha)]

/-- Conditional form of the independent-product identity, from any history. -/
theorem root_ratio_tree (p q : FinDist X) (h : List X) (n : ℕ) :
    treeExp (fun _ => p) (fun g => Real.sqrt (pathRatio (fun _ => p) (fun _ => q) g)) h n =
      Real.sqrt (pathRatio (fun _ => p) (fun _ => q) h) * affinity p q ^ n := by
  induction n generalizing h with
  | zero => simp [treeExp_zero]
  | succ n ih =>
    rw [treeExp_succ, pow_succ]
    calc
      _ = ∑ x, (Real.sqrt (pathRatio (fun _ => p) (fun _ => q) h) * affinity p q ^ n) *
          Real.sqrt (p.w x * q.w x) := by
        apply Finset.sum_congr rfl
        intro x _
        have hn : 0 ≤ pathRatio (fun _ => p) (fun _ => q) h :=
          div_nonneg (pathProb_nonneg _ _) (pathProb_nonneg _ _)
        rw [ih, ratio_cons, Real.sqrt_mul hn,
          ← weighted_root_ratio (p.nonneg x) (q.nonneg x)]
        ring
      _ = _ := by rw [← Finset.mul_sum]; unfold affinity; ring

theorem expected_root_odds (π : FinDist I) (P : I → FinDist X) (j i : I) (n : ℕ) :
    treeExp (fun _ => P j) (fun h => Real.sqrt (odds π P j i h)) [] n =
      Real.sqrt (π.w i / π.w j) * affinity (P j) (P i) ^ n := by
  simp only [odds, Real.sqrt_mul (div_nonneg (π.nonneg i) (π.nonneg j)), treeExp_smul,
    root_ratio_tree]
  simp [pathRatio, pathProb]

/-- At a positive-truth path the total rival odds dominate the posterior error.
The sum of their square roots dominates the square root of that error. -/
theorem root_odds_of_error [DecidableEq I] (π : FinDist I) (P : I → FinDist X) (j : I)
    (hj : 0 < π.w j) {h : List X} (hh : 0 < pathProb (fun _ => P j) h)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : posteriorAt π P h j ≤ 1 - ε) :
    Real.sqrt ε ≤ ∑ i ∈ Finset.univ.erase j, Real.sqrt (odds π P j i h) := by
  let w := fun i => π.w i * pathProb (fun _ => P i) h
  let s := Finset.univ.erase j
  have hw (i) : 0 ≤ w i := mul_nonneg (π.nonneg i) (pathProb_nonneg _ _)
  have hpos : 0 < w j := mul_pos hj hh
  have hrest : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i _ => hw i
  have hsum : (∑ i, w i) = (∑ i ∈ s, w i) + w j :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  change w j / ∑ i, w i ≤ 1 - ε at herr
  rw [hsum, div_le_iff₀ (add_pos_of_nonneg_of_pos hrest hpos)] at herr
  have hratio (i) : odds π P j i h = w i / w j := (mul_div_mul_comm _ _ _ _).symm
  have htotal : ε ≤ ∑ i ∈ s, odds π P j i h := by
    simp only [hratio, ← Finset.sum_div]
    apply (le_div_iff₀ hpos).2
    nlinarith only [herr, mul_nonneg hε hrest]
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := s)
    (fun (i : I) _ => Real.sqrt_nonneg (odds π P j i h))
  have hn (i) : 0 ≤ odds π P j i h := hratio i ▸ div_nonneg (hw i) hpos.le
  simp only [Real.sq_sqrt (hn _)] at hsq
  exact (Real.sqrt_le_iff).2 ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, htotal.trans hsq⟩

/-- Tree expectations compare observables on all paths of positive generating
probability. A zero-weight next observation contributes zero on both sides. -/
theorem treeExp_le_on_support (K : List X → FinDist X) {f g : List X → ℝ}
    (hle : ∀ h, 0 < pathProb K h → f h ≤ g h) (n : ℕ) (h : List X)
    (hh : 0 < pathProb K h) : treeExp K f h n ≤ treeExp K g h n := by
  induction n generalizing h with
  | zero => exact hle h hh
  | succ n ih =>
    rw [treeExp_succ, treeExp_succ]
    apply Finset.sum_le_sum
    intro x _
    rcases ((K h).nonneg x).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (ih _ (mul_pos hh hp)) hp.le

omit [Fintype I] in
theorem treeExp_finset_sum (K : List X → FinDist X) (s : Finset I)
    (f : I → List X → ℝ) (h : List X) (n : ℕ) :
    treeExp K (fun g => ∑ i ∈ s, f i g) h n = ∑ i ∈ s, treeExp K (f i) h n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [treeExp_const]
  | insert i s hi ih => simp only [Finset.sum_insert hi, treeExp_add, ih]

theorem posterior_tail_le [DecidableEq I] (π : FinDist I) (P : I → FinDist X) (j : I)
    (hj : 0 < π.w j) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    treeProb (fun _ => P j) (fun h => posteriorAt π P h j ≤ 1 - ε) [] n ≤
      (∑ i ∈ Finset.univ.erase j, Real.sqrt (π.w i / π.w j) * affinity (P j) (P i) ^ n) /
        Real.sqrt ε := by
  apply (le_div_iff₀ (Real.sqrt_pos.2 hε)).2
  rw [mul_comm, treeProb, ← treeExp_smul]
  calc
    _ ≤ treeExp (fun _ => P j)
        (fun h => ∑ i ∈ Finset.univ.erase j, Real.sqrt (odds π P j i h)) [] n := by
      apply treeExp_le_on_support _ _ _ _ (by exact zero_lt_one)
      intro h hh
      split_ifs with herr
      · rw [mul_one]
        exact root_odds_of_error π P j hj hh hε.le herr
      · rw [mul_zero]
        exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    _ = _ := by rw [treeExp_finset_sum]; simp_rw [expected_root_odds]

theorem posterior_tail_tends_to_zero [DecidableEq I] (π : FinDist I) (P : I → FinDist X)
    (j : I) (hj : 0 < π.w j) (hsep : ∀ i, i ≠ j → 0 < π.w i → P j ≠ P i)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n => treeProb (fun _ => P j)
      (fun h => posteriorAt π P h j ≤ 1 - ε) [] n) Filter.atTop (𝓝 0) := by
  have term (i : I) (hi : i ∈ Finset.univ.erase j) :
      Filter.Tendsto (fun n : ℕ => Real.sqrt (π.w i / π.w j) * affinity (P j) (P i) ^ n)
        Filter.atTop (𝓝 0) := by
    rcases (π.nonneg i).eq_or_lt with hz | hp
    · simp [← hz]
    · have hlt := affinity_lt_one (hsep i (Finset.ne_of_mem_erase hi) hp)
      have hn : 0 ≤ affinity (P j) (P i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hn hlt).const_mul (Real.sqrt (π.w i / π.w j))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun n => treeProb_nonneg _ _ [] n) (posterior_tail_le π P j hj hε)
  simpa using (tendsto_finsetSum (Finset.univ.erase j) term).div_const (Real.sqrt ε)

omit [Fintype I] in
theorem iid_courseLik (P : I → FinDist X) (i : I) (h : List X) :
    Becoming.ExpectedFreeEnergy.courseLik (fun (_ : Unit) k x => (P k).w x) i
      (h.map (Prod.mk ())) = pathProb (fun _ => P i) h := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    change (P i).w x * _ = pathProb (fun _ => P i) h * (P i).w x
    rw [ih, mul_comm]

theorem posterior_tied_odds (π : FinDist I) (P : I → FinDist X) {i j : I}
    (heq : P i = P j) (h : List X) :
    posteriorAt π P h i * π.w j = posteriorAt π P h j * π.w i := by
  simpa only [Becoming.ExpectedFreeEnergy.coursePosterior, iid_courseLik, posteriorAt] using
    (Becoming.ExpectedFreeEnergy.coursePosterior_ratio_kept Finset.univ π.w
      (L := fun (_ : Unit) k x => (P k).w x) (fun _ _ => congrArg (fun p : FinDist X => p.w _) heq)
      (h.map (Prod.mk ())))

/-- If every model generates the same law, a candidate retains its prior weight with
probability one at every horizon. -/
theorem tied_posterior_eq_prior_prob_one (π : FinDist I) (p : FinDist X) (j : I) (n : ℕ) :
    treeProb (fun _ => p) (fun h => posteriorAt π (fun _ => p) h j = π.w j) [] n = 1 := by
  apply le_antisymm (treeProb_le_one _ _ _ _)
  rw [← treeExp_one (fun _ : List X => p) [] n, treeProb]
  apply treeExp_le_on_support _ _ _ _ (by exact zero_lt_one)
  intro h hh
  have he : posteriorAt π (fun _ => p) h j = π.w j := by
    unfold posteriorAt Becoming.FreeEnergy.posterior
    rw [← Finset.sum_mul, π.sum_eq_one, one_mul, mul_div_cancel_right₀ _ hh.ne']
  simp [he]

theorem posterior_zero_prior (π : FinDist I) (P : I → FinDist X) {j : I}
    (hz : π.w j = 0) (h : List X) : posteriorAt π P h j = 0 := by
  apply Becoming.FreeEnergy.posterior_eq_zero
  simp [hz]

section Noiseless

open Becoming.Narrowing

variable {Q : Type} [Fintype Q]

/-- Draw a question and attach the candidate's deterministic label. -/
noncomputable def labeledLaw (q : FinDist Q) (r : Rule Q) : FinDist (Observation Q) :=
  pushforward (fun x => (x, r x)) q

theorem labeled_weight (q : FinDist Q) (r : Rule Q) (o : Observation Q) :
    (labeledLaw q r).w o = if r o.1 = o.2 then q.w o.1 else 0 := by
  classical
  rcases o with ⟨x, b⟩
  unfold labeledLaw pushforward
  dsimp
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne
    simp [hne]
  · simp

/-- The labels determine a law exactly up to agreement on questions of positive mass. -/
theorem labeledLaw_eq_iff (q : FinDist Q) (r r' : Rule Q) :
    labeledLaw q r = labeledLaw q r' ↔ ∀ x, 0 < q.w x → r x = r' x := by
  constructor
  · intro heq x hx
    have same := congrArg (fun p : FinDist (Observation Q) => p.w (x, r x)) heq
    change (labeledLaw q r).w (x, r x) = (labeledLaw q r').w (x, r x) at same
    rw [labeled_weight, labeled_weight] at same
    by_contra hne
    simp [Ne.symm hne, hx.ne'] at same
  · intro agree
    apply FinDist.ext
    rintro ⟨x, b⟩
    rw [labeled_weight, labeled_weight]
    rcases (q.nonneg x).eq_or_lt with hz | hx
    · simp [← hz]
    · simp [agree x hx]

theorem posterior_tied_on_support (π : FinDist I) (q : FinDist Q) (r : I → Rule Q)
    {i j : I} (agree : ∀ x, 0 < q.w x → r i x = r j x) (h : List (Observation Q)) :
    posteriorAt π (labeledLaw q ∘ r) h i * π.w j =
      posteriorAt π (labeledLaw q ∘ r) h j * π.w i :=
  posterior_tied_odds π (labeledLaw q ∘ r) ((labeledLaw_eq_iff q _ _).2 agree) h

theorem labeled_separation_iff (π : FinDist I) (q : FinDist Q) (r : I → Rule Q) (j : I) :
    (∀ i, i ≠ j → 0 < π.w i → labeledLaw q (r j) ≠ labeledLaw q (r i)) ↔
      ∀ i, i ≠ j → 0 < π.w i → ∃ x, 0 < q.w x ∧ r j x ≠ r i x := by
  classical
  simp only [ne_eq, labeledLaw_eq_iff, not_forall, exists_prop]

theorem labeled_path_pos_iff_fit_and_possible (q : FinDist Q) (r : Rule Q)
    (h : List (Observation Q)) :
    0 < pathProb (fun _ => labeledLaw q r) h ↔ Fits r h ∧ ∀ o ∈ h, 0 < q.w o.1 := by
  induction h with
  | nil => simp [Fits, pathProb]
  | cons o h ih =>
    change 0 < pathProb _ h * (labeledLaw q r).w o ↔ _
    rw [mul_pos_iff]
    simp only [not_lt_of_ge (pathProb_nonneg _ h), false_and, or_false, ih, labeled_weight]
    by_cases hb : r o.1 = o.2 <;> simp [Fits, hb, and_comm, and_left_comm]

theorem labeled_path_pos_iff (q : FinDist Q) (r : Rule Q) (h : List (Observation Q))
    (possible : ∀ o ∈ h, 0 < q.w o.1) :
    0 < pathProb (fun _ => labeledLaw q r) h ↔ Fits r h := by
  rw [labeled_path_pos_iff_fit_and_possible, and_iff_left possible]

/-- A candidate of positive prior weight survives the recorded labels exactly when
its posterior is positive, assuming every recorded question has positive weight.
Positive posterior alone implies a fit because each observation must have positive
likelihood under the candidate. This direction needs neither `hi` nor `possible`. -/
theorem noiseless_support_iff_learn (π : FinDist I) (q : FinDist Q) (r : I → Rule Q)
    (i : I) (hi : 0 < π.w i) (h : List (Observation Q)) (possible : ∀ o ∈ h, 0 < q.w o.1) :
    0 < posteriorAt π (fun k => labeledLaw q (r k)) h i ↔
      r i ∈ learn (Finset.univ.toList.map r) h := by
  have hmem : r i ∈ Finset.univ.toList.map r := List.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [posteriorAt_pos_iff, and_iff_right hi, labeled_path_pos_iff q (r i) h possible,
    mem_learn, and_iff_right hmem]

open Becoming (mass mass_mono)
open Becoming.SurvivingDraws

omit [Fintype Q] in
/-- Searching just the bad sublist returns a bad output exactly when any bad
candidate survives. This lets the existing output bound count the whole event. -/
theorem bad_survives_iff_filtered_output (H : List (Rule Q)) (f : Rule Q) (w : Q → ℕ)
    (xs : List Q) (A : ℕ) (c : List (Q × Unit)) :
    survives (badOf H f w xs A) f c = true ↔
      outputBad (badOf H f w xs A) f w xs A c = true := by
  let B := badOf H f w xs A
  change survives B f c = true ↔ outputBad B f w xs A c = true
  constructor
  · intro survived
    obtain ⟨g, hg, agrees⟩ := List.any_eq_true.mp survived
    have same : record g c = record f c :=
      record_agrees fun p hp => (Becoming.Narrowing.beq_true_iff _ _).mp
        (List.all_eq_true.mp agrees p hp)
    obtain ⟨k, first⟩ := output_exists B g hg c
    change (learn B (record g c)).head? = some k at first
    rw [same] at first
    have memB := ((mem_learn k B _).mp (List.mem_of_head? first)).1
    simpa [outputBad, output, first] using (List.mem_filter.mp memB).2
  · intro chosen
    have hs := output_bad_survives B f w xs A c chosen
    simpa [B, badOf] using hs

/-- A bad rule supported by the posterior on a possible record witnesses the
same survivor event as a bad consistent output. -/
theorem posterior_bad_survives (π : FinDist I) (q : FinDist Q) (r : I → Rule Q)
    (f : Rule Q) (w : Q → ℕ) (xs : List Q) (A : ℕ) (c : List (Q × Unit))
    (possible : ∀ o ∈ record f c, 0 < q.w o.1)
    (event : ∃ i, 0 < π.w i ∧ bad f w xs A (r i) = true ∧
      0 < posteriorAt π (labeledLaw q ∘ r) (record f c) i) :
    survives (badOf (Finset.univ.toList.map r) f w xs A) f c = true := by
  obtain ⟨i, hi, low, post⟩ := event
  have kept := (noiseless_support_iff_learn π q r i hi (record f c) possible).mp post
  obtain ⟨listed, fits⟩ := (mem_learn _ _ _).mp kept
  exact bad_fit_survives listed fits low

open scoped Classical in
/-- Draw mass of records whose posterior gives positive weight to any bad rule.
Such a record itself witnesses positive prior and possible questions. -/
theorem posterior_bad_le (π : FinDist I) (q : FinDist Q) (r : I → Rule Q) (f : Rule Q)
    (w : Q → ℕ) (xs : List Q) (A m : ℕ) :
    mass (draws xs m) (drawWeight w) (fun c => decide (∃ i, bad f w xs A (r i) = true ∧
      0 < posteriorAt π (labeledLaw q ∘ r) (record f c) i)) ≤
      (badOf (Finset.univ.toList.map r) f w xs A).length * A ^ m := by
  let H := Finset.univ.toList.map r
  let B := badOf H f w xs A
  calc
    _ ≤ mass (draws xs m) (drawWeight w) (outputBad B f w xs A) := by
      apply mass_mono
      intro c _ occurs
      obtain ⟨i, low, post⟩ := of_decide_eq_true occurs
      obtain ⟨hi, hpath⟩ := (posteriorAt_pos_iff π _ _ i).mp post
      have possible := ((labeled_path_pos_iff_fit_and_possible q (r i) (record f c)).mp hpath).2
      exact (bad_survives_iff_filtered_output H f w xs A c).mp
        (posterior_bad_survives π q r f w xs A c possible ⟨i, hi, low, post⟩)
    _ ≤ _ := by simpa [B, H, badOf] using output_bad_le B f w xs A m

end Noiseless


end ProbabilisticLearning.PosteriorConcentration
