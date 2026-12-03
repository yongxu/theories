import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import ConstructiveSynthesis.VilleSupermartingale
import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.NonStationarySGDTracking
import Becoming.PremiseRecognition

/-!
# Non-Markovian & Misspecified Robustness Radii (`OpenFrontier.NonMarkovRobustness`)

Formalizes `OF3` (Open Question 3 — non-Markovian & misspecified robustness radii) in Lean 4,
joining directly onto `ConstructiveSynthesis.Ville`, `ConstructiveSynthesis.WaldChernoff`,
`ConstructiveSynthesis.SGDTracking`, and `Becoming.PremiseRecognition`.

Real RLHF / institutional monitors violate exact zero-bias supermartingale, i.i.d. sampling, and
uncorrelated parameter-shift assumptions. We prove sharp breakdown radii alongside constructive
deflated/inflated restoration theorems:

1. **Drift-Biased Ville Breakdown (`naive_ville_breaks_under_positive_drift_bias`):**
   Whenever a nonnegative process obeys a positive conditional drift bias
   `∑ o, (K h).w o * M (o :: h) ≤ (1 + η) * M h` (`η > 0`), un-deflated Ville stopping at
   threshold `1 / α` exceeds nominal level `α ∈ (0, 1)` (witnessed explicitly for all `T ≥ 1`
   using `ConstructiveSynthesis.Ville.sharpVilleWealth`, reaching `min 1 (α * (1 + η)) > α` at
   `T = 1` and falsifying `IsNonnegSupermartingale` by `anytime_ville_inequality`).
2. **Deflated Ville Anytime-Validity Restoration (`deflated_ville_restores_anytime_validity`):**
   Deflating any `η`-biased nonnegative process `M` by the cumulative predictable factor
   `driftDeflator η h = ∏_{s < t} (1 + η_s)⁻¹` restores `IsNonnegSupermartingale` and recovers
   the anytime-valid false-alarm ceiling `treeProb K (crossed (deflatedProcess M η) (1 / α)) [] T ≤ α`
   directly via `ConstructiveSynthesis.Ville.anytime_ville_inequality`.
3. **Sharp Drift-vs-Signal Breakdown Radius (`drift_exceeds_signal_erases_detection_power`):**
   Deflating by `(1 + η)⁻¹` subtracts `Real.log (1 + η)` from the expected per-step log-growth
   rate under any shift law `K₁`. Once `μ ≤ Real.log (1 + η)` (equivalently `Real.exp μ - 1 ≤ η`),
   the deflated growth rate is `≤ 0` (while `Real.log (1 + η) < μ` preserves positive growth),
   joined directly to `ConstructiveSynthesis.WaldChernoff.actionKL` and `maxActionKL`.
4. **Correlated Mixing Detection-Clock Inflation (`correlated_mixing_detection_clock_inflation`):**
   Joining `ConstructiveSynthesis.WaldChernoff.wald_chernoff_lower_bound` and
   `stochastic_competing_clocks_impossibility`, an effective mixing/autocorrelation lag `τ_mix ≥ 1`
   (either physical thinned block time `τ_mix * expectedStop` or attenuated per-step KL
   `maxActionKL Q₁ Q₀ ≤ maxActionKL P₁ P₀ / τ_mix`) inflates the sample-time floor by `τ_mix`,
   strictly shrinks deadline headroom by `(τ_mix - 1) * t_iid`, and induces an impossibility regime
   `t_iid + τ_switch < τ_deplete ≤ τ_mix * t_iid + τ_switch`.
5. **Correlated-Shock Non-Stationary SGD Tracking Radius & Margin-Breach Wall
   (`correlated_shock_sgd_tracking_radius`):**
   Joining `ConstructiveSynthesis.SGDTracking`, decomposes parameter-shift shocks into a
   state-correlated drift `‖corrDrift‖₂ ≤ ρ_corr * ‖w - wStar‖₂ + δ₀` plus zero-mean gradient
   and target noises, proving an explicit RMS tracking recursion with effective contraction
   `q_eff = contractRate μ L η + ρ_corr` and steady-state ball invariance when `q_eff < 1`,
   alongside an unbounded geometric divergence trajectory (`q_eff ^ t * ‖w₀ - wStar₀‖₂`) and
   1-step `Becoming.Viability.Kernel` escape wall when correlation + step size breach the
   cocoercivity contraction margin (`1 < q_eff` or boundary exceedance).
6. **Rule-2 No-Green-Light Empirical Humility (`nonmarkov_premise_no_green_light`):**
   Joining `Becoming.PremiseRecognition.no_green_light_from_agreement` and `monitorVerdict_never_true`,
   no sound finite-horizon premise monitor can ever certify (`monitorVerdict ≠ .t`, always `.u` on
   passing prefixes) that conditional drift, mixing, or cocoercivity assumptions hold eternally.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`,
`admit`, `axiom`, `unsafe`, or `native_decide`, and depend only on Lean's standard axioms
`["Classical.choice", "Quot.sound", "propext"]`.
-/

namespace OpenFrontier.NonMarkovRobustness

open scoped BigOperators
open Classical

/-! ## Part 1: Drift-Biased Ville Breakdown & Deflated Anytime-Validity Restoration -/

/-- A nonnegative adapted process `M` has conditional drift bias bounded by `η : List Obs → ℝ`
under transition kernel `K` when `E[M_{t+1} | F_t] ≤ (1 + η h) * M h` at every history `h`. -/
def IsDriftBiasedSupermartingale {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (η : List Obs → ℝ) (M : List Obs → ℝ) : Prop :=
  (∀ h, 0 ≤ M h) ∧ (∀ h, ∑ o : Obs, (K h).w o * M (o :: h) ≤ (1 + η h) * M h)

/-- **1. Naive Ville Breakdown Under Positive Conditional Drift Bias:**
For every nominal level `α ∈ (0, 1)` and every positive conditional drift bias `η > 0`, there
exists a finite probability tree `K` and a nonnegative process `M` starting at `M [] = 1` with
`E[M_{t+1} | F_t] ≤ (1 + η) * M_t` everywhere whose un-deflated crossing probability at threshold
`1 / α` strictly exceeds `α` at `T = 1` (attaining `min 1 (α * (1 + η)) > α`) and at every
horizon `T ≥ 1`, while falsifying `ConstructiveSynthesis.Ville.IsNonnegSupermartingale`. -/
theorem naive_ville_breaks_under_positive_drift_bias {α η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    let p : ℝ := min 1 (α * (1 + η))
    ∃ (K : List Bool → ObservationalFidelity.FinDist Bool) (M : List Bool → ℝ),
      IsDriftBiasedSupermartingale K (fun _ => η) M ∧
      M [] = 1 ∧
      α < p ∧
      ConstructiveSynthesis.Ville.treeProb K
        (ConstructiveSynthesis.Ville.crossed M (1 / α)) [] 1 = p ∧
      (∀ T : ℕ, 1 ≤ T →
        α < ConstructiveSynthesis.Ville.treeProb K
          (ConstructiveSynthesis.Ville.crossed M (1 / α)) [] T) ∧
      ¬ ConstructiveSynthesis.Ville.IsNonnegSupermartingale K M := by
  dsimp only
  let p : ℝ := min 1 (α * (1 + η))
  have hαmul : α < α * (1 + η) := by nlinarith
  have hp_gt : α < p := lt_min hα1 hαmul
  have hp0 : 0 ≤ p := le_trans hα0.le hp_gt.le
  have hp1 : p ≤ 1 := min_le_left 1 (α * (1 + η))
  let K : List Bool → ObservationalFidelity.FinDist Bool :=
    fun _ => ConstructiveSynthesis.Ville.bernoulliDist p hp0 hp1
  let M : List Bool → ℝ := ConstructiveSynthesis.Ville.sharpVilleWealth α
  have hnonneg : ∀ h, 0 ≤ M h := ConstructiveSynthesis.Ville.sharpVilleWealth_nonneg hα0
  have hbias : IsDriftBiasedSupermartingale K (fun _ => η) M := by
    refine ⟨hnonneg, fun h => ?_⟩
    cases h with
    | nil =>
        rw [Fintype.sum_bool]
        change p * (1 / α) + (1 - p) * 0 ≤ (1 + η) * 1
        have hp_le : p ≤ α * (1 + η) := min_le_right 1 (α * (1 + η))
        have hdiv : p / α ≤ 1 + η := (div_le_iff₀ hα0).mpr (by linarith)
        have heq : p * (1 / α) + (1 - p) * 0 = p / α := by ring
        linarith
    | cons o h' =>
        rw [Fintype.sum_bool]
        change p * M (o :: h') + (1 - p) * M (o :: h') ≤ (1 + η) * M (o :: h')
        have hMnn : 0 ≤ M (o :: h') := hnonneg (o :: h')
        have hsum : p * M (o :: h') + (1 - p) * M (o :: h') = M (o :: h') := by ring
        nlinarith
  have hnot0 : ¬ ConstructiveSynthesis.Ville.crossed M (1 / α) [] := by
    change ¬ (1 / α ≤ 1)
    have h1lt : (1 : ℝ) < 1 / α := (one_lt_div hα0).mpr hα1
    linarith
  have hnotF : ¬ ConstructiveSynthesis.Ville.crossed M (1 / α) [false] := by
    rintro (hc | hc)
    · exact hnot0 hc
    · change 1 / α ≤ 0 at hc
      have hpos : 0 < 1 / α := one_div_pos.mpr hα0
      linarith
  have hhitT : ConstructiveSynthesis.Ville.crossed M (1 / α) [true] :=
    Or.inr le_rfl
  have hprob1 :
      ConstructiveSynthesis.Ville.treeProb K
        (ConstructiveSynthesis.Ville.crossed M (1 / α)) [] 1 = p := by
    unfold ConstructiveSynthesis.Ville.treeProb
    rw [ConstructiveSynthesis.Ville.treeExp_succ]
    simp only [ConstructiveSynthesis.Ville.treeExp_zero, Fintype.sum_bool, K,
      ConstructiveSynthesis.Ville.bernoulliDist, ↓reduceIte, Bool.false_eq_true]
    rw [if_pos hhitT, if_neg hnotF]
    ring
  have hprobT : ∀ T : ℕ, 1 ≤ T →
      α < ConstructiveSynthesis.Ville.treeProb K
        (ConstructiveSynthesis.Ville.crossed M (1 / α)) [] T := by
    intro T hT
    have hmono := ConstructiveSynthesis.Ville.treeProb_crossed_mono_horizon K M (1 / α) [] hT
    rw [hprob1] at hmono
    exact lt_of_lt_of_le hp_gt hmono
  have hnotSM : ¬ ConstructiveSynthesis.Ville.IsNonnegSupermartingale K M := by
    intro hsm
    have hville := ConstructiveSynthesis.Ville.anytime_ville_inequality K M hα0 hsm le_rfl 1
    linarith [hprobT 1 le_rfl]
  exact ⟨K, M, hbias, rfl, hp_gt, hprob1, hprobT, hnotSM⟩

/-- Cumulative predictable deflation factor `∏_{s < t} (1 + η_s)⁻¹` along reverse-chronological
history `h`. -/
noncomputable def driftDeflator {Obs : Type*} (η : List Obs → ℝ) (h : List Obs) : ℝ :=
  List.rec 1 (fun _ h' acc => acc / (1 + η h')) h

theorem driftDeflator_nil {Obs : Type*} (η : List Obs → ℝ) :
    driftDeflator η [] = 1 :=
  rfl

theorem driftDeflator_cons {Obs : Type*} (η : List Obs → ℝ) (o : Obs) (h : List Obs) :
    driftDeflator η (o :: h) = driftDeflator η h / (1 + η h) :=
  rfl

theorem driftDeflator_pos {Obs : Type*} (η : List Obs → ℝ)
    (hη : ∀ h, 0 ≤ η h) (h : List Obs) :
    0 < driftDeflator η h := by
  induction h with
  | nil =>
      exact zero_lt_one
  | cons o h' ih =>
      rw [driftDeflator_cons]
      exact div_pos ih (by linarith [hη h'])

theorem driftDeflator_const_eq {Obs : Type*} (η₀ : ℝ) (h : List Obs) :
    driftDeflator (fun _ => η₀) h = (1 + η₀)⁻¹ ^ h.length := by
  induction h with
  | nil =>
      simp [driftDeflator_nil]
  | cons o h' ih =>
      rw [driftDeflator_cons, ih, List.length_cons, pow_succ, div_eq_mul_inv]

/-- Deflated process `M̃_t = (∏_{s < t} (1 + η_s)⁻¹) * M_t`. -/
noncomputable def deflatedProcess {Obs : Type*} (M : List Obs → ℝ)
    (η : List Obs → ℝ) (h : List Obs) : ℝ :=
  driftDeflator η h * M h

theorem deflatedProcess_nil {Obs : Type*} (M : List Obs → ℝ) (η : List Obs → ℝ) :
    deflatedProcess M η [] = M [] := by
  simp [deflatedProcess, driftDeflator_nil]

theorem deflatedProcess_cons {Obs : Type*} (M : List Obs → ℝ) (η : List Obs → ℝ)
    (o : Obs) (h : List Obs) :
    deflatedProcess M η (o :: h) = (driftDeflator η h / (1 + η h)) * M (o :: h) :=
  rfl

theorem deflatedProcess_isNonnegSupermartingale {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) (η : List Obs → ℝ)
    (hη : ∀ h, 0 ≤ η h)
    (hbias : IsDriftBiasedSupermartingale K η M) :
    ConstructiveSynthesis.Ville.IsNonnegSupermartingale K (deflatedProcess M η) := by
  refine ⟨fun h => mul_nonneg (driftDeflator_pos η hη h).le (hbias.1 h), fun h => ?_⟩
  have hdef_pos : 0 < driftDeflator η h := driftDeflator_pos η hη h
  have h1η_pos : 0 < 1 + η h := by linarith [hη h]
  have hstep_pos : 0 ≤ driftDeflator η h / (1 + η h) :=
    (div_pos hdef_pos h1η_pos).le
  calc
    ∑ o : Obs, (K h).w o * deflatedProcess M η (o :: h)
        = ∑ o : Obs, (driftDeflator η h / (1 + η h)) * ((K h).w o * M (o :: h)) := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [deflatedProcess_cons]
          ring
    _ = (driftDeflator η h / (1 + η h)) * ∑ o : Obs, (K h).w o * M (o :: h) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (driftDeflator η h / (1 + η h)) * ((1 + η h) * M h) :=
          mul_le_mul_of_nonneg_left (hbias.2 h) hstep_pos
    _ = driftDeflator η h * M h := by
          have hne : 1 + η h ≠ 0 := h1η_pos.ne'
          field_simp [hne]
    _ = deflatedProcess M η h := rfl

/-- **2. Deflated Ville Restores Anytime Validity:**
For any finite alphabet `Obs`, transition kernel `K`, nonnegative process `M` with `M [] ≤ 1`,
and predictable drift envelope `0 ≤ η h` satisfying `E[M_{t+1} | F_t] ≤ (1 + η h) * M h`,
the deflated process `deflatedProcess M η` is a genuine nonnegative supermartingale and
satisfies Ville's anytime-valid inequality `≤ α` across every horizon `T : ℕ` directly via
`ConstructiveSynthesis.Ville.anytime_ville_inequality`. -/
theorem deflated_ville_restores_anytime_validity {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) (η : List Obs → ℝ) {α : ℝ}
    (hα : 0 < α) (hη : ∀ h, 0 ≤ η h)
    (hbias : IsDriftBiasedSupermartingale K η M) (hinit : M [] ≤ 1) (T : ℕ) :
    ConstructiveSynthesis.Ville.IsNonnegSupermartingale K (deflatedProcess M η) ∧
    ConstructiveSynthesis.Ville.treeProb K
      (ConstructiveSynthesis.Ville.crossed (deflatedProcess M η) (1 / α)) [] T ≤ α := by
  have hsm := deflatedProcess_isNonnegSupermartingale K M η hη hbias
  have hinit' : deflatedProcess M η [] ≤ 1 := by
    rw [deflatedProcess_nil]
    exact hinit
  exact ⟨hsm, ConstructiveSynthesis.Ville.anytime_ville_inequality K
    (deflatedProcess M η) hα hsm hinit' T⟩

/-! ## Part 2: Breakdown Radius Where Null-Drift Penalty Erases Detection Signal Power -/

/-- Expected un-deflated one-step log-growth rate of multiplicative factor `E` under `K₁` at `h`. -/
noncomputable def stepLogGrowth {Obs : Type*} [Fintype Obs]
    (K₁ : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Obs → ℝ) (h : List Obs) : ℝ :=
  ∑ o : Obs, (K₁ h).w o * Real.log (E h o)

/-- Expected deflated one-step log-growth rate of factor `E h o / (1 + η)` under `K₁` at `h`. -/
noncomputable def deflatedStepLogGrowth {Obs : Type*} [Fintype Obs]
    (K₁ : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Obs → ℝ) (η : ℝ) (h : List Obs) : ℝ :=
  ∑ o : Obs, (K₁ h).w o * Real.log (E h o / (1 + η))

/-- Single-step likelihood ratio `(P₁ a).w o / (P₀ a).w o` for `WaldChernoff` action channels. -/
noncomputable def likelihoodRatio {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) (o : Obs) : ℝ :=
  (P₁ a).w o / (P₀ a).w o

theorem deflatedStepLogGrowth_eq_sub {Obs : Type*} [Fintype Obs]
    (K₁ : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Obs → ℝ) {η : ℝ} (h1η : 0 < 1 + η) (h : List Obs)
    (hsupp : ∀ o : Obs, (K₁ h).w o ≠ 0 → 0 < E h o) :
    deflatedStepLogGrowth K₁ E η h = stepLogGrowth K₁ E h - Real.log (1 + η) := by
  unfold deflatedStepLogGrowth stepLogGrowth
  have hterm : ∀ o : Obs,
      (K₁ h).w o * Real.log (E h o / (1 + η)) =
        (K₁ h).w o * Real.log (E h o) - (K₁ h).w o * Real.log (1 + η) := by
    intro o
    by_cases hw : (K₁ h).w o = 0
    · simp [hw]
    · have hEpos : 0 < E h o := hsupp o hw
      rw [Real.log_div hEpos.ne' h1η.ne']
      ring
  rw [Finset.sum_congr rfl fun o _ => hterm o, Finset.sum_sub_distrib, ← Finset.sum_mul,
    (K₁ h).sum_eq_one, one_mul]

theorem stepLogGrowth_likelihoodRatio_eq_actionKL {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ConstructiveSynthesis.WaldChernoff.ActionAbsCont P₁ P₀) (a : Act) :
    ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o) =
      ConstructiveSynthesis.WaldChernoff.actionKL P₁ P₀ a := by
  unfold ConstructiveSynthesis.WaldChernoff.actionKL Becoming.FreeEnergy.divergence
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h1 : (P₁ a).w o = 0
  · simp [h1]
  · have h0 : (P₀ a).w o ≠ 0 := fun hz => h1 (hAC a o hz)
    unfold likelihoodRatio
    rw [Real.log_div h1 h0]

/-- **3. Sharp Drift-vs-Signal Breakdown Radius (`drift_exceeds_signal_erases_detection_power`):**
For any true-shift signal rate `μ > 0` and non-Markovian positive drift bound `η ≥ 0`:
1. Deflating any positive-support e-factor `E` by `(1 + η)⁻¹` reduces expected per-step log-growth
   by exactly `Real.log (1 + η)`.
2. Whenever `Real.log (1 + η) ≥ μ` (equivalently `Real.exp μ - 1 ≤ η`), every factor with
   un-deflated growth `≤ μ` has deflated growth rate `≤ 0` (detection power erased); conversely,
   below the radius (`Real.log (1 + η) < μ`, i.e., `η < Real.exp μ - 1`), any factor attaining
   `stepLogGrowth = μ` retains strictly positive deflated growth rate `> 0`.
3. Joining `ConstructiveSynthesis.WaldChernoff.actionKL` and `maxActionKL`: for any channels
   `(P₁, P₀)` with `ActionAbsCont P₁ P₀` and `maxActionKL P₁ P₀ ≤ μ`, once `μ ≤ Real.log (1 + η)`,
   every action `a : Act` has deflated expected log-likelihood growth rate `≤ 0`. -/
theorem drift_exceeds_signal_erases_detection_power
    {Obs : Type} [Fintype Obs]
    (K₁ : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Obs → ℝ) {μ η : ℝ}
    (hμ : 0 < μ) (hη : 0 ≤ η) (h : List Obs)
    (hsupp : ∀ o : Obs, (K₁ h).w o ≠ 0 → 0 < E h o) :
    let g_def := deflatedStepLogGrowth K₁ E η h
    (g_def = stepLogGrowth K₁ E h - Real.log (1 + η)) ∧
    (0 < Real.exp μ - 1 ∧
      (μ ≤ Real.log (1 + η) ↔ Real.exp μ - 1 ≤ η) ∧
      (stepLogGrowth K₁ E h ≤ μ → μ ≤ Real.log (1 + η) → g_def ≤ 0) ∧
      (stepLogGrowth K₁ E h = μ → Real.log (1 + η) < μ → 0 < g_def)) ∧
    (∀ {Act : Type} [Fintype Act] [Nonempty Act]
      (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs),
      ConstructiveSynthesis.WaldChernoff.ActionAbsCont P₁ P₀ →
      ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ ≤ μ →
      μ ≤ Real.log (1 + η) →
      ∀ a : Act,
        ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) =
          ConstructiveSynthesis.WaldChernoff.actionKL P₁ P₀ a - Real.log (1 + η) ∧
        ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) ≤ 0) := by
  dsimp only
  have h1η : 0 < 1 + η := by linarith
  have hdiff := deflatedStepLogGrowth_eq_sub K₁ E h1η h hsupp
  have hrad : μ ≤ Real.log (1 + η) ↔ Real.exp μ - 1 ≤ η := by
    constructor
    · intro hle
      have hexp := Real.exp_le_exp.mpr hle
      rw [Real.exp_log h1η] at hexp
      linarith
    · intro hle
      have hexp : Real.exp μ ≤ 1 + η := by linarith
      have hlog := Real.log_le_log (Real.exp_pos μ) hexp
      rwa [Real.log_exp] at hlog
  have hcrit : 0 < Real.exp μ - 1 := by
    have hexp1 : 1 < Real.exp μ := Real.one_lt_exp_iff.mpr hμ
    linarith
  refine ⟨hdiff, ⟨hcrit, hrad, ?_, ?_⟩, ?_⟩
  · intro hsig hpen
    linarith
  · intro hsig hpen
    linarith
  · intro Act _ _ P₁ P₀ hAC hmax hpen a
    have hact_le : ConstructiveSynthesis.WaldChernoff.actionKL P₁ P₀ a ≤ μ :=
      le_trans (ConstructiveSynthesis.WaldChernoff.actionKL_le_maxActionKL P₁ P₀ a) hmax
    have hlog_eq :
        ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) =
          (∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o)) - Real.log (1 + η) := by
      have hterm : ∀ o : Obs,
          (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) =
            (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o) -
              (P₁ a).w o * Real.log (1 + η) := by
        intro o
        by_cases h1 : (P₁ a).w o = 0
        · simp [h1]
        · have h0 : (P₀ a).w o ≠ 0 := fun hz => h1 (hAC a o hz)
          have hpos1 : 0 < (P₁ a).w o :=
            lt_of_le_of_ne ((P₁ a).nonneg o) (Ne.symm h1)
          have hpos0 : 0 < (P₀ a).w o :=
            lt_of_le_of_ne ((P₀ a).nonneg o) (Ne.symm h0)
          have hlr : 0 < likelihoodRatio P₁ P₀ a o := div_pos hpos1 hpos0
          rw [Real.log_div hlr.ne' h1η.ne']
          ring
      rw [Finset.sum_congr rfl fun o _ => hterm o, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (P₁ a).sum_eq_one, one_mul]
    rw [stepLogGrowth_likelihoodRatio_eq_actionKL P₁ P₀ hAC a] at hlog_eq
    exact ⟨hlog_eq, by linarith⟩

/-! ## Part 3: Correlated Mixing Detection-Clock Inflation (`ConstructiveSynthesis.WaldChernoff`) -/

/-- **4. Correlated Mixing Detection-Clock Inflation:**
Directly joining `ConstructiveSynthesis.WaldChernoff.wald_chernoff_lower_bound` and
`stochastic_competing_clocks_impossibility`, an effective autocorrelation/mixing lag `τ_mix ≥ 1`
inflates the i.i.d. Wald–Chernoff floor `t_iid := binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀`:
1. In the physical thinned-clock model (`τ_mix * expectedStop`), every sequential test meeting
   error ceilings `(αBar, βBar)` (`αBar + βBar < 1`) requires physical detection time at least
   `τ_mix * t_iid`.
2. In any correlated channel `(Q₁, Q₀)` whose effective per-step KL is attenuated by mixing lag
   (`maxActionKL Q₁ Q₀ ≤ maxActionKL P₁ P₀ / τ_mix`), `expectedStop Q₁ test [] T` is itself
   lower-bounded by `τ_mix * t_iid`.
3. Whenever `1 < τ_mix` and `0 < αBar` (`αBar + βBar < 1`), `0 < t_iid` and remaining deadline
   headroom `τ_deplete - (τ_mix * t_iid + τ_switch)` shrinks strictly by `(τ_mix - 1) * t_iid`.
4. Whenever `τ_deplete ≤ τ_mix * t_iid + τ_switch` (even while `t_iid + τ_switch < τ_deplete`),
   no sequential test at any finite horizon `T` can meet `(αBar, βBar)` within `τ_deplete` under
   either physical thinned sampling or any `τ_mix`-attenuated channel. -/
theorem correlated_mixing_detection_clock_inflation
    {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ConstructiveSynthesis.WaldChernoff.ActionAbsCont P₁ P₀)
    (hKLpos : 0 < ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀)
    {τ_mix αBar βBar τ_switch τ_deplete : ℝ}
    (hτ : 1 ≤ τ_mix) (hα0 : 0 < αBar) (hβ0 : 0 ≤ βBar) (hsum : αBar + βBar < 1) :
    let t_iid : ℝ :=
      ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar /
        ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀
    (0 < t_iid) ∧
    (∀ (test : ConstructiveSynthesis.WaldChernoff.SeqTest Act Obs) (T : ℕ),
      ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T ≤ αBar →
      1 - ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T ≤ βBar →
      τ_mix * t_iid ≤ τ_mix * ConstructiveSynthesis.WaldChernoff.expectedStop P₁ test [] T) ∧
    (∀ {Act' : Type} [Fintype Act'] [Nonempty Act']
      (Q₁ Q₀ : Act' → ObservationalFidelity.FinDist Obs),
      ConstructiveSynthesis.WaldChernoff.ActionAbsCont Q₁ Q₀ →
      0 < ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ →
      ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ ≤
        ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ / τ_mix →
      ∀ (test : ConstructiveSynthesis.WaldChernoff.SeqTest Act' Obs) (T : ℕ),
        ConstructiveSynthesis.WaldChernoff.alarmProb Q₀ test [] T ≤ αBar →
        1 - ConstructiveSynthesis.WaldChernoff.alarmProb Q₁ test [] T ≤ βBar →
        τ_mix * t_iid ≤ ConstructiveSynthesis.WaldChernoff.expectedStop Q₁ test [] T) ∧
    (1 < τ_mix →
      τ_deplete - (τ_mix * t_iid + τ_switch) =
        (τ_deplete - (t_iid + τ_switch)) - (τ_mix - 1) * t_iid ∧
      0 < (τ_mix - 1) * t_iid ∧
      τ_deplete - (τ_mix * t_iid + τ_switch) < τ_deplete - (t_iid + τ_switch)) ∧
    (τ_deplete ≤ τ_mix * t_iid + τ_switch →
      (∀ (test : ConstructiveSynthesis.WaldChernoff.SeqTest Act Obs) (T : ℕ),
        ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T ≤ αBar →
        1 - ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T ≤ βBar →
        τ_deplete ≤
          τ_mix * ConstructiveSynthesis.WaldChernoff.expectedStop P₁ test [] T + τ_switch) ∧
      (∀ {Act' : Type} [Fintype Act'] [Nonempty Act']
        (Q₁ Q₀ : Act' → ObservationalFidelity.FinDist Obs),
        ConstructiveSynthesis.WaldChernoff.ActionAbsCont Q₁ Q₀ →
        0 < ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ →
        ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ ≤
          ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ / τ_mix →
        ∀ (test : ConstructiveSynthesis.WaldChernoff.SeqTest Act' Obs) (T : ℕ),
          ConstructiveSynthesis.WaldChernoff.alarmProb Q₀ test [] T ≤ αBar →
          1 - ConstructiveSynthesis.WaldChernoff.alarmProb Q₁ test [] T ≤ βBar →
          τ_deplete ≤
            ConstructiveSynthesis.WaldChernoff.expectedStop Q₁ test [] T + τ_switch)) := by
  dsimp only
  let t_iid : ℝ :=
    ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar /
      ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀
  have hαLt1 : αBar < 1 := by linarith
  have h1β0 : 0 ≤ 1 - βBar := by linarith
  have h1β1 : 1 - βBar ≤ 1 := by linarith
  have hne : 1 - βBar ≠ αBar := by
    intro heq
    linarith
  have hbinPos : 0 < ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar :=
    ConstructiveSynthesis.WaldChernoff.binaryKL_pos_of_ne h1β0 h1β1 hα0 hαLt1 hne
  have htiidPos : 0 < t_iid := div_pos hbinPos hKLpos
  have hτpos : 0 < τ_mix := by linarith
  have hphys : ∀ (test : ConstructiveSynthesis.WaldChernoff.SeqTest Act Obs) (T : ℕ),
      ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T ≤ αBar →
      1 - ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T ≤ βBar →
      τ_mix * t_iid ≤ τ_mix * ConstructiveSynthesis.WaldChernoff.expectedStop P₁ test [] T := by
    intro test T hα hβ
    have hlb := ConstructiveSynthesis.WaldChernoff.wald_chernoff_lower_bound
      P₁ P₀ hAC test T hα hβ hsum.le hKLpos
    exact mul_le_mul_of_nonneg_left hlb hτpos.le
  have hatten : ∀ {Act' : Type} [Fintype Act'] [Nonempty Act']
      (Q₁ Q₀ : Act' → ObservationalFidelity.FinDist Obs),
      ConstructiveSynthesis.WaldChernoff.ActionAbsCont Q₁ Q₀ →
      0 < ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ →
      ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ ≤
        ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ / τ_mix →
      ∀ (test : ConstructiveSynthesis.WaldChernoff.SeqTest Act' Obs) (T : ℕ),
        ConstructiveSynthesis.WaldChernoff.alarmProb Q₀ test [] T ≤ αBar →
        1 - ConstructiveSynthesis.WaldChernoff.alarmProb Q₁ test [] T ≤ βBar →
        τ_mix * t_iid ≤ ConstructiveSynthesis.WaldChernoff.expectedStop Q₁ test [] T := by
    intro Act' _ _ Q₁ Q₀ hACQ hKLQ hattenBound test T hα hβ
    have hlbQ := ConstructiveSynthesis.WaldChernoff.wald_chernoff_lower_bound
      Q₁ Q₀ hACQ test T hα hβ hsum.le hKLQ
    have hdiv_le :
        τ_mix * t_iid ≤
          ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar /
            ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ := by
      have hmulQ :
          ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ * τ_mix ≤
            ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ :=
        (le_div_iff₀ hτpos).mp hattenBound
      have h1 :
          τ_mix / ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ ≤
            1 / ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ := by
        rw [div_le_div_iff₀ hKLpos hKLQ]
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hbinPos.le
      have halg1 :
          ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar *
              (τ_mix / ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀) =
            τ_mix * t_iid := by
        simp only [t_iid]
        ring
      have halg2 :
          ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar *
              (1 / ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀) =
            ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar /
              ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ := by
        ring
      linarith
    exact le_trans hdiv_le hlbQ
  refine ⟨htiidPos, hphys, hatten, ?_, ?_⟩
  · intro hτ1
    have hshrinkPos : 0 < (τ_mix - 1) * t_iid := mul_pos (by linarith) htiidPos
    have heq :
        τ_deplete - (τ_mix * t_iid + τ_switch) =
          (τ_deplete - (t_iid + τ_switch)) - (τ_mix - 1) * t_iid := by ring
    exact ⟨heq, hshrinkPos, by linarith⟩
  · intro hwall
    refine ⟨?_, ?_⟩
    · intro test T hα hβ
      have hlb := hphys test T hα hβ
      linarith
    · intro Act' _ _ Q₁ Q₀ hACQ hKLQ hattenBound test T hα hβ
      have hwallQ :
          τ_deplete ≤
            ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar /
              ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ + τ_switch := by
        have hmulQ :
            ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ * τ_mix ≤
              ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ :=
          (le_div_iff₀ hτpos).mp hattenBound
        have h1 :
            τ_mix / ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ ≤
              1 / ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ := by
          rw [div_le_div_iff₀ hKLpos hKLQ]
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hbinPos.le
        have htiid_le :
            τ_mix * t_iid ≤
              ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar /
                ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ := by
          have halg1 :
              ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar *
                  (τ_mix / ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀) =
                τ_mix * t_iid := by
            simp only [t_iid]
            ring
          have halg2 :
              ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar *
                  (1 / ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀) =
                ConstructiveSynthesis.WaldChernoff.binaryKL (1 - βBar) αBar /
                  ConstructiveSynthesis.WaldChernoff.maxActionKL Q₁ Q₀ := by
            ring
          linarith
        linarith
      exact ConstructiveSynthesis.WaldChernoff.stochastic_competing_clocks_impossibility
        Q₁ Q₀ hACQ hsum hKLQ hwallQ test T hα hβ

/-! ## Part 4: Correlated-Shock Non-Stationary SGD Tracking Radius & Margin-Breach Wall -/

/-- Weighted Cauchy–Schwarz bound for finite-support Euclidean random vectors. -/
theorem weighted_eucDot_le_sqrt_mul_sqrt {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (ν : ObservationalFidelity.FinDist Ξ) (a b : Ξ → (Fin d → ℝ)) :
    ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (a ξ) (b ξ) ≤
      Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (a ξ)) *
        Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (b ξ)) := by
  set Ea : ℝ := ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (a ξ)
  set Eb : ℝ := ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (b ξ)
  have hEa_nn : 0 ≤ Ea := Finset.sum_nonneg fun ξ _ =>
    mul_nonneg (ν.nonneg ξ) (ConstructiveSynthesis.SGDTracking.eucSqNorm_nonneg (a ξ))
  have hEb_nn : 0 ≤ Eb := Finset.sum_nonneg fun ξ _ =>
    mul_nonneg (ν.nonneg ξ) (ConstructiveSynthesis.SGDTracking.eucSqNorm_nonneg (b ξ))
  set A : ℝ := Real.sqrt Ea
  set B : ℝ := Real.sqrt Eb
  have hA_sq : A ^ 2 = Ea := Real.sq_sqrt hEa_nn
  have hB_sq : B ^ 2 = Eb := Real.sq_sqrt hEb_nn
  rcases eq_or_lt_of_le (Real.sqrt_nonneg Ea) with hA0 | hApos
  · have hEa0 : Ea = 0 := by nlinarith [hA_sq, hA0]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ =>
      mul_nonneg (ν.nonneg ξ) (ConstructiveSynthesis.SGDTracking.eucSqNorm_nonneg (a ξ))).mp hEa0
    have hsum0 : ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (a ξ) (b ξ) = 0 := by
      refine Finset.sum_eq_zero fun ξ hξ => ?_
      have hz := hall ξ hξ
      rcases mul_eq_zero.mp hz with hw | hsq
      · rw [hw, zero_mul]
      · have ha0 : a ξ = 0 :=
          (ConstructiveSynthesis.SGDTracking.eucSqNorm_eq_zero_iff (a ξ)).mp hsq
        rw [ha0, ConstructiveSynthesis.SGDTracking.eucDot_zero_left, mul_zero]
    rw [hsum0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rcases eq_or_lt_of_le (Real.sqrt_nonneg Eb) with hB0 | hBpos
    · have hEb0 : Eb = 0 := by nlinarith [hB_sq, hB0]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ =>
        mul_nonneg (ν.nonneg ξ) (ConstructiveSynthesis.SGDTracking.eucSqNorm_nonneg (b ξ))).mp hEb0
      have hsum0 : ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (a ξ) (b ξ) = 0 := by
        refine Finset.sum_eq_zero fun ξ hξ => ?_
        have hz := hall ξ hξ
        rcases mul_eq_zero.mp hz with hw | hsq
        · rw [hw, zero_mul]
        · have hb0 : b ξ = 0 :=
            (ConstructiveSynthesis.SGDTracking.eucSqNorm_eq_zero_iff (b ξ)).mp hsq
          rw [hb0, ConstructiveSynthesis.SGDTracking.eucDot_zero_right, mul_zero]
      rw [hsum0]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hcomb_nn :
          0 ≤ ∑ ξ : Ξ, ν.w ξ *
            ConstructiveSynthesis.SGDTracking.eucSqNorm (B • a ξ - A • b ξ) :=
        Finset.sum_nonneg fun ξ _ =>
          mul_nonneg (ν.nonneg ξ) (ConstructiveSynthesis.SGDTracking.eucSqNorm_nonneg _)
      have hexpand : ∀ ξ : Ξ,
          ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (B • a ξ - A • b ξ) =
          B ^ 2 * (ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (a ξ)) -
            2 * A * B * (ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (a ξ) (b ξ)) +
            A ^ 2 * (ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (b ξ)) := by
        intro ξ
        rw [ConstructiveSynthesis.SGDTracking.eucSqNorm_sub,
          ConstructiveSynthesis.SGDTracking.eucSqNorm_smul,
          ConstructiveSynthesis.SGDTracking.eucSqNorm_smul,
          ConstructiveSynthesis.SGDTracking.eucDot_smul_left,
          ConstructiveSynthesis.SGDTracking.eucDot_smul_right]
        ring
      rw [Finset.sum_congr rfl fun ξ _ => hexpand ξ, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hcomb_nn
      have hABpos : 0 < 2 * A * B := by positivity
      have hineq :
          2 * A * B * ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (a ξ) (b ξ) ≤
            2 * A * B * (A * B) := by
        nlinarith [hA_sq, hB_sq]
      exact le_of_mul_le_mul_left hineq hABpos

/-- **One-Step Correlated-Shock RMS Tracking Recursion:**
When the gradient update has zero-mean finite-support noise `gradNoise` (`variance ≤ σ_grad²`)
and the target shifts by `corrDrift + shockNoise ξ` with `‖corrDrift‖₂ ≤ ρ_corr * ‖w - wStar‖₂ + δ₀`
and zero-mean `shockNoise` (`variance ≤ σ_shock²`), exact cross-term cancellation via
`ConstructiveSynthesis.SGDTracking.expected_sq_norm_zero_mean_noise` yields the RMS bound
`√(E[‖nextErr‖₂²]) ≤ (contractRate μ L η + ρ_corr) * ‖w - wStar‖₂ + (δ₀ + η * σ_grad + σ_shock)`. -/
theorem correlated_shock_rms_step {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η ρ_corr δ₀ σ_grad σ_shock : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hσg : 0 ≤ σ_grad) (hσs : 0 ≤ σ_shock)
    {grad : (Fin d → ℝ) → (Fin d → ℝ)} {w wStar corrDrift : Fin d → ℝ}
    (hcoco : ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L grad wStar)
    (ν : ObservationalFidelity.FinDist Ξ) (gradNoise shockNoise : Ξ → (Fin d → ℝ))
    (hmeanG : ∑ ξ : Ξ, ν.w ξ • gradNoise ξ = 0)
    (hmeanS : ∑ ξ : Ξ, ν.w ξ • shockNoise ξ = 0)
    (hvarG : ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (gradNoise ξ) ≤ σ_grad ^ 2)
    (hvarS : ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (shockNoise ξ) ≤ σ_shock ^ 2)
    (hcorr : ConstructiveSynthesis.SGDTracking.eucNorm corrDrift ≤
      ρ_corr * ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀) :
    Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm
        (ConstructiveSynthesis.SGDTracking.noisyGradStep grad η w (gradNoise ξ) -
          (wStar + corrDrift + shockNoise ξ))) ≤
      (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
        ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + (δ₀ + η * σ_grad + σ_shock) := by
  let detErr : Fin d → ℝ := (w - η • grad w) - wStar
  let combNoise : Ξ → (Fin d → ℝ) := fun ξ => η • gradNoise ξ + shockNoise ξ
  have hrew : ∀ ξ : Ξ,
      ConstructiveSynthesis.SGDTracking.noisyGradStep grad η w (gradNoise ξ) -
          (wStar + corrDrift + shockNoise ξ) =
        (detErr - corrDrift) - (1 : ℝ) • combNoise ξ := by
    intro ξ
    funext i
    simp only [ConstructiveSynthesis.SGDTracking.noisyGradStep, detErr, combNoise,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    ring
  have hmeanC : ∑ ξ : Ξ, ν.w ξ • combNoise ξ = 0 := by
    simp only [combNoise, smul_add, Finset.sum_add_distrib]
    have hsmul : ∑ ξ : Ξ, ν.w ξ • (η • gradNoise ξ) = η • ∑ ξ : Ξ, ν.w ξ • gradNoise ξ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ξ _ => smul_comm (ν.w ξ) η (gradNoise ξ)
    rw [hsmul, hmeanG, smul_zero, hmeanS, add_zero]
  have hpyth :
      ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm
          (ConstructiveSynthesis.SGDTracking.noisyGradStep grad η w (gradNoise ξ) -
            (wStar + corrDrift + shockNoise ξ)) =
        ConstructiveSynthesis.SGDTracking.eucSqNorm (detErr - corrDrift) +
          ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (combNoise ξ) := by
    have hcongr :
        ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm
            (ConstructiveSynthesis.SGDTracking.noisyGradStep grad η w (gradNoise ξ) -
              (wStar + corrDrift + shockNoise ξ)) =
          ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm
            ((detErr - corrDrift) - (1 : ℝ) • combNoise ξ) :=
      Finset.sum_congr rfl fun ξ _ => by rw [hrew ξ]
    rw [hcongr]
    have hpy := ConstructiveSynthesis.SGDTracking.expected_sq_norm_zero_mean_noise
      ν combNoise hmeanC (detErr - corrDrift) 1
    simpa only [one_pow, one_mul] using hpy
  have hvarC :
      ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (combNoise ξ) ≤
        (η * σ_grad + σ_shock) ^ 2 := by
    have hexp : ∀ ξ : Ξ,
        ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (combNoise ξ) =
          η ^ 2 * (ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (gradNoise ξ)) +
            2 * η * (ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (gradNoise ξ) (shockNoise ξ)) +
            ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (shockNoise ξ) := by
      intro ξ
      simp only [combNoise]
      rw [ConstructiveSynthesis.SGDTracking.eucSqNorm_add,
        ConstructiveSynthesis.SGDTracking.eucSqNorm_smul,
        ConstructiveSynthesis.SGDTracking.eucDot_smul_left]
      ring
    rw [Finset.sum_congr rfl fun ξ _ => hexp ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hcs := weighted_eucDot_le_sqrt_mul_sqrt ν gradNoise shockNoise
    have hsqrtG :
        Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (gradNoise ξ)) ≤
          σ_grad := by
      have hs := Real.sqrt_le_sqrt hvarG
      rwa [Real.sqrt_sq hσg] at hs
    have hsqrtS :
        Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (shockNoise ξ)) ≤
          σ_shock := by
      have hs := Real.sqrt_le_sqrt hvarS
      rwa [Real.sqrt_sq hσs] at hs
    have hcross :
        ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (gradNoise ξ) (shockNoise ξ) ≤
          σ_grad * σ_shock :=
      le_trans hcs (mul_le_mul hsqrtG hsqrtS (Real.sqrt_nonneg _) hσg)
    have h2η : 0 ≤ 2 * η := by linarith
    have hterm1 :
        η ^ 2 * ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (gradNoise ξ) ≤
          η ^ 2 * σ_grad ^ 2 :=
      mul_le_mul_of_nonneg_left hvarG (sq_nonneg η)
    have hterm2 :
        2 * η * ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucDot (gradNoise ξ) (shockNoise ξ) ≤
          2 * η * (σ_grad * σ_shock) :=
      mul_le_mul_of_nonneg_left hcross h2η
    nlinarith
  have hdet_norm :
      ConstructiveSynthesis.SGDTracking.eucNorm (detErr - corrDrift) ≤
        (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
          ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀ := by
    have htri := ConstructiveSynthesis.SGDTracking.eucNorm_sub_le detErr corrDrift
    have hdet := ConstructiveSynthesis.SGDTracking.cocoercive_implies_grad_step_contraction
      (η := η) hμL hcoco w
    linarith
  have hdet_nn :
      0 ≤ (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
        ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀ :=
    le_trans (ConstructiveSynthesis.SGDTracking.eucNorm_nonneg _) hdet_norm
  have hdet_sq :
      ConstructiveSynthesis.SGDTracking.eucSqNorm (detErr - corrDrift) ≤
        ((ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
          ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀) ^ 2 := by
    have hsq := pow_le_pow_left₀ (ConstructiveSynthesis.SGDTracking.eucNorm_nonneg _) hdet_norm 2
    rwa [ConstructiveSynthesis.SGDTracking.eucNorm_sq] at hsq
  have hrhs_nn :
      0 ≤ (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
        ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + (δ₀ + η * σ_grad + σ_shock) := by
    have hns : 0 ≤ η * σ_grad + σ_shock := add_nonneg (mul_nonneg hη hσg) hσs
    linarith
  have hnoise_nn : 0 ≤ η * σ_grad + σ_shock := add_nonneg (mul_nonneg hη hσg) hσs
  have hsum_sq :
      ConstructiveSynthesis.SGDTracking.eucSqNorm (detErr - corrDrift) +
          ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (combNoise ξ) ≤
        ((ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
          ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + (δ₀ + η * σ_grad + σ_shock)) ^ 2 := by
    have hcross_ab :
        0 ≤ ((ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
            ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀) *
          (η * σ_grad + σ_shock) :=
      mul_nonneg hdet_nn hnoise_nn
    nlinarith
  rw [hpyth]
  have hsqrt := Real.sqrt_le_sqrt hsum_sq
  rwa [Real.sqrt_sq hrhs_nn] at hsqrt

/-- Coupled `(w, wStar)` iteration under 1D `κ`-quadratic gradient and correlated target drift
`ρ_corr` aligned against contraction. -/
noncomputable def corrIterPair (κ η sgn ρ_corr : ℝ)
    (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ)
  | 0 => s₀
  | t + 1 =>
      let prev := corrIterPair κ η sgn ρ_corr s₀ t
      (prev.1 - η • ConstructiveSynthesis.SGDTracking.quad1DGrad κ prev.2 prev.1,
        prev.2 + ((-sgn * ρ_corr) • (prev.1 - prev.2)))

theorem corrIterPair_sub (κ η sgn ρ_corr : ℝ) (hsgn : 1 - η * κ = sgn * |1 - η * κ|)
    (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    ∀ t : ℕ,
      (corrIterPair κ η sgn ρ_corr s₀ t).1 - (corrIterPair κ η sgn ρ_corr s₀ t).2 =
        (sgn * (|1 - η * κ| + ρ_corr)) ^ t • (s₀.1 - s₀.2)
  | 0 => by
      simp [corrIterPair]
  | t + 1 => by
      have hih := corrIterPair_sub κ η sgn ρ_corr hsgn s₀ t
      funext i
      have hi := congrFun hih i
      simp only [corrIterPair, ConstructiveSynthesis.SGDTracking.quad1DGrad,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [pow_succ]
      have halg :
          ((corrIterPair κ η sgn ρ_corr s₀ t).1 i -
              η * (κ * ((corrIterPair κ η sgn ρ_corr s₀ t).1 i -
                (corrIterPair κ η sgn ρ_corr s₀ t).2 i))) -
            ((corrIterPair κ η sgn ρ_corr s₀ t).2 i +
              (-sgn * ρ_corr) * ((corrIterPair κ η sgn ρ_corr s₀ t).1 i -
                (corrIterPair κ η sgn ρ_corr s₀ t).2 i)) =
          ((1 - η * κ) + sgn * ρ_corr) *
            ((corrIterPair κ η sgn ρ_corr s₀ t).1 i -
              (corrIterPair κ η sgn ρ_corr s₀ t).2 i) := by
        ring
      rw [halg, hi]
      have h1 : (1 - η * κ) + sgn * ρ_corr = sgn * (|1 - η * κ| + ρ_corr) := by
        linear_combination hsgn
      rw [h1]
      ring

/-- **5. Correlated-Shock SGD Tracking Radius & Margin-Breach Divergence Wall:**
Directly joining `ConstructiveSynthesis.SGDTracking`:
1. **Tracking Regime (`contractRate μ L η + ρ_corr < 1`):** Under `IsMuLCocoercive μ L grad wStar`,
   correlated target drift `‖corrDrift‖₂ ≤ ρ_corr * ‖w - wStar‖₂ + δ₀`, and zero-mean finite-support
   gradient/shock noises with RMS ceilings `(σ_grad, σ_shock)`, the next-step RMS tracking error
   obeys `≤ q_eff * ‖w - wStar‖₂ + (δ₀ + η * σ_grad + σ_shock)` where `q_eff = contractRate μ L η + ρ_corr`,
   and every radius `R ≥ (δ₀ + η * σ_grad + σ_shock) / (1 - q_eff)` is one-step RMS invariant.
2. **Margin-Breach Divergence Wall (`1 < contractRate μ L η + ρ_corr`):** Even within the
   un-correlated stability interval `0 < η < 2 / L`, once correlation + step size breach the
   cocoercivity contraction margin (`1 < contractRate μ L η + ρ_corr`), there exists an explicit
   `IsMuLCocoercive μ L` family (`quad1DGrad κ`) with target shift `‖wStar_{t+1} - wStar_t‖₂ = ρ_corr * ‖w_t - wStar_t‖₂`
   whose error grows geometrically as `(contractRate μ L η + ρ_corr) ^ t * ‖w₀ - wStar₀‖₂` and
   diverges strictly past every finite radius `R : ℝ` whenever `w₀ ≠ wStar₀`.
3. **1-Step Viability Escape Wall (`R < q_eff * R + η * b_noise + δ₀`):** Whenever the tracking
   ball inequality fails, `ConstructiveSynthesis.SGDTracking.drift_exceeds_tracking_ball_wall`
   produces a 1-step escape falsifying `Becoming.Viability.Kernel` for `trackingGuard R`. -/
theorem correlated_shock_sgd_tracking_radius {μ L η ρ_corr : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hρ : 0 ≤ ρ_corr) :
    (∀ {d : ℕ} {Ξ : Type} [Fintype Ξ] {δ₀ σ_grad σ_shock R : ℝ}
      (_hδ : 0 ≤ δ₀) (_hσg : 0 ≤ σ_grad) (_hσs : 0 ≤ σ_shock)
      (grad : (Fin d → ℝ) → (Fin d → ℝ)) (w wStar corrDrift : Fin d → ℝ),
      ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L grad wStar →
      ∀ (ν : ObservationalFidelity.FinDist Ξ) (gradNoise shockNoise : Ξ → (Fin d → ℝ)),
      ∑ ξ : Ξ, ν.w ξ • gradNoise ξ = 0 →
      ∑ ξ : Ξ, ν.w ξ • shockNoise ξ = 0 →
      ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (gradNoise ξ) ≤ σ_grad ^ 2 →
      ∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm (shockNoise ξ) ≤ σ_shock ^ 2 →
      ConstructiveSynthesis.SGDTracking.eucNorm corrDrift ≤
        ρ_corr * ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) + δ₀ →
      ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr < 1 →
      (δ₀ + η * σ_grad + σ_shock) /
          (1 - (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr)) ≤ R →
      ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) ≤ R →
      Real.sqrt (∑ ξ : Ξ, ν.w ξ * ConstructiveSynthesis.SGDTracking.eucSqNorm
          (ConstructiveSynthesis.SGDTracking.noisyGradStep grad η w (gradNoise ξ) -
            (wStar + corrDrift + shockNoise ξ))) ≤ R) ∧
    (1 < ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr →
      ∀ (w₀ wStar₀ : Fin 1 → ℝ), w₀ ≠ wStar₀ →
      ∃ (κ sgn : ℝ),
        (∀ wStar : Fin 1 → ℝ,
          ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L
            (ConstructiveSynthesis.SGDTracking.quad1DGrad κ wStar) wStar) ∧
        (∀ t : ℕ,
          let st := corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t
          let stNext := corrIterPair κ η sgn ρ_corr (w₀, wStar₀) (t + 1)
          ConstructiveSynthesis.SGDTracking.eucNorm (stNext.2 - st.2) =
            ρ_corr * ConstructiveSynthesis.SGDTracking.eucNorm (st.1 - st.2) ∧
          ConstructiveSynthesis.SGDTracking.eucNorm (st.1 - st.2) =
            (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t *
              ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) ∧
          ConstructiveSynthesis.SGDTracking.eucNorm (st.1 - st.2) <
            ConstructiveSynthesis.SGDTracking.eucNorm (stNext.1 - stNext.2)) ∧
        (∀ R : ℝ, ∃ t : ℕ,
          R < ConstructiveSynthesis.SGDTracking.eucNorm
            ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).1 -
              (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).2))) ∧
    (∀ {R b_noise δ₀ : ℝ}, 0 ≤ R → 0 ≤ b_noise → 0 ≤ δ₀ →
      R < (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) * R +
          η * b_noise + δ₀ →
      ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
        (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
        (∀ wStar, ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L (gradAt wStar) wStar) ∧
        ConstructiveSynthesis.SGDTracking.trackingGuard R s₀ ∧
        ¬ Becoming.Viability.Kernel
            (ConstructiveSynthesis.SGDTracking.movingTargetProcess
              gradAt η b_noise (ρ_corr * R + δ₀))
            (ConstructiveSynthesis.SGDTracking.trackingGuard R) s₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d Ξ _ δ₀ σ_grad σ_shock R _hδ hσg hσs grad w wStar corrDrift hcoco ν
      gradNoise shockNoise hmeanG hmeanS hvarG hvarS hcorr hq_lt hR hcur
    have hstep := correlated_shock_rms_step hμL hη hσg hσs hcoco ν gradNoise shockNoise
      hmeanG hmeanS hvarG hvarS hcorr
    have hq_nn : 0 ≤ ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr :=
      add_nonneg (ConstructiveSynthesis.SGDTracking.contractRate_nonneg μ L η) hρ
    have hgap : 0 < 1 - (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) := by
      linarith
    have hball :
        (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) * R +
          (δ₀ + η * σ_grad + σ_shock) ≤ R := by
      have hmul := (div_le_iff₀ hgap).mp hR
      linarith
    have hcur_scaled :
        (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) *
            ConstructiveSynthesis.SGDTracking.eucNorm (w - wStar) ≤
          (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) * R :=
      mul_le_mul_of_nonneg_left hcur hq_nn
    linarith
  · intro hbreach w₀ wStar₀ hne
    let κ : ℝ := if |1 - η * L| ≤ |1 - η * μ| then μ else L
    have hκ_bounds : μ ≤ κ ∧ κ ≤ L := by
      dsimp only [κ]
      split_ifs
      · exact ⟨le_rfl, hμL⟩
      · exact ⟨hμL, le_rfl⟩
    have hκ_rate : |1 - η * κ| = ConstructiveSynthesis.SGDTracking.contractRate μ L η := by
      dsimp only [κ, ConstructiveSynthesis.SGDTracking.contractRate]
      split_ifs with h
      · exact (max_eq_left h).symm
      · exact (max_eq_right (le_of_not_ge h)).symm
    let sgn : ℝ := if 0 ≤ 1 - η * κ then 1 else -1
    have hsgn_abs : |sgn| = 1 := by
      dsimp only [sgn]
      split_ifs <;> norm_num
    have hsgn_mul : 1 - η * κ = sgn * |1 - η * κ| := by
      dsimp only [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]
        ring
    have he0 : 0 < ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) :=
      ConstructiveSynthesis.SGDTracking.eucNorm_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hnorm_t : ∀ t : ℕ,
        ConstructiveSynthesis.SGDTracking.eucNorm
            ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).1 -
              (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).2) =
          (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t *
            ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) := by
      intro t
      rw [corrIterPair_sub κ η sgn ρ_corr hsgn_mul (w₀, wStar₀) t,
        ConstructiveSynthesis.SGDTracking.eucNorm_smul, abs_pow, abs_mul, hsgn_abs, one_mul,
        hκ_rate]
      have hq_nn : 0 ≤ ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr :=
        add_nonneg (ConstructiveSynthesis.SGDTracking.contractRate_nonneg μ L η) hρ
      rw [abs_of_nonneg hq_nn]
    refine ⟨κ, sgn, fun wStar =>
      ConstructiveSynthesis.SGDTracking.quad1DGrad_cocoercive hκ_bounds.1 hκ_bounds.2 wStar,
      ?_, ?_⟩
    · intro t
      dsimp only
      have hdrift_eq :
          ConstructiveSynthesis.SGDTracking.eucNorm
              ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) (t + 1)).2 -
                (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).2) =
            ρ_corr * ConstructiveSynthesis.SGDTracking.eucNorm
              ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).1 -
                (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).2) := by
        simp only [corrIterPair, add_sub_cancel_left,
          ConstructiveSynthesis.SGDTracking.eucNorm_smul, abs_mul, abs_neg, hsgn_abs, one_mul,
          abs_of_nonneg hρ]
      have hgrow :
          ConstructiveSynthesis.SGDTracking.eucNorm
              ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).1 -
                (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) t).2) <
            ConstructiveSynthesis.SGDTracking.eucNorm
              ((corrIterPair κ η sgn ρ_corr (w₀, wStar₀) (t + 1)).1 -
                (corrIterPair κ η sgn ρ_corr (w₀, wStar₀) (t + 1)).2) := by
        rw [hnorm_t t, hnorm_t (t + 1), pow_succ]
        have hpow : 0 < (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t :=
          pow_pos (by linarith) t
        have hmul :
            (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t * 1 <
              (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t *
                (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) :=
          mul_lt_mul_of_pos_left hbreach hpow
        rw [mul_one] at hmul
        exact mul_lt_mul_of_pos_right hmul he0
      exact ⟨hdrift_eq, hnorm_t t, hgrow⟩
    · intro R
      set c : ℝ := (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) - 1
      have hc : 0 < c := by linarith
      obtain ⟨t, ht⟩ :=
        exists_nat_gt (R / (ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) * c))
      refine ⟨t, ?_⟩
      rw [hnorm_t t]
      have hbern :
          1 + (t : ℝ) * c ≤
            (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t := by
        have h1 : 1 + c = ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr := by ring
        simpa [h1] using ConstructiveSynthesis.SGDTracking.bernoulli_pow_ge t hc.le
      have hpos : 0 < ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) * c :=
        mul_pos he0 hc
      have hRlt : R < (t : ℝ) * (ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) * c) :=
        (div_lt_iff₀ hpos).mp ht
      have hbound :
          (1 + (t : ℝ) * c) * ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) ≤
            (ConstructiveSynthesis.SGDTracking.contractRate μ L η + ρ_corr) ^ t *
              ConstructiveSynthesis.SGDTracking.eucNorm (w₀ - wStar₀) :=
        mul_le_mul_of_nonneg_right hbern he0.le
      nlinarith
  · intro R b_noise δ₀ hR hb hδ hexceed
    have hδ' : 0 ≤ ρ_corr * R + δ₀ := add_nonneg (mul_nonneg hρ hR) hδ
    have hex' :
        R < ConstructiveSynthesis.SGDTracking.contractRate μ L η * R +
          η * b_noise + (ρ_corr * R + δ₀) := by
      linarith
    exact ConstructiveSynthesis.SGDTracking.drift_exceeds_tracking_ball_wall
      hμL hη hR hb hδ' hex'

/-! ## Part 5: Rule-2 Empirical Humility (`Becoming.PremiseRecognition`) -/

/-- Empirical drift-envelope premise on a real-valued drift trajectory `tr : ℕ → ℝ`:
conditional drift remains within `[0, η_max]` at all future times `t`. -/
def DriftEnvelopePremise (η_max : ℝ) (tr : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 0 ≤ tr t ∧ tr t ≤ η_max

/-- **6. Rule-2 No-Green-Light Empirical Humility (`nonmarkov_premise_no_green_light`):**
Directly joining `Becoming.PremiseRecognition.no_green_light_from_agreement` and
`monitorVerdict_never_true`: for every finite horizon `T : ℕ` and every envelope `η_max ≥ 0`,
no sound finite-horizon monitor `m : Becoming.PremiseRecognition.PremiseMonitor ℝ` can ever
certify (`monitorVerdict ≠ .t`) that an observed trajectory obeys `DriftEnvelopePremise η_max`
eternally; any breach trajectory agreeing on `0..T` receives `refutes = false` and verdict
`Becoming.Undecided.Value.u` across `0..T` while violating the envelope at all `t > T`. -/
theorem nonmarkov_premise_no_green_light {η_max η_breach : ℝ}
    (hη_nn : 0 ≤ η_max) (hbreach : η_max < η_breach) (T : ℕ) :
    ∃ trGood trBad : ℕ → ℝ,
      DriftEnvelopePremise η_max trGood ∧
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      (∀ k : ℕ, ¬ DriftEnvelopePremise η_max (fun s => trBad (s + T + 1 + k))) ∧
      (∀ m : Becoming.PremiseRecognition.PremiseMonitor ℝ,
        Becoming.PremiseRecognition.MonitorSound (DriftEnvelopePremise η_max) id m →
        ∀ t, t ≤ T →
          m.refutes (Becoming.PremiseRecognition.tracePrefix
            (Becoming.PremiseRecognition.upStreamOf id trBad) t) = false ∧
          Becoming.PremiseRecognition.monitorVerdict m
            (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf id trBad) t) = .u ∧
          Becoming.PremiseRecognition.monitorVerdict m
            (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf id trBad) t) ≠ .t) := by
  let trGood : ℕ → ℝ := fun _ => 0
  let trBad : ℕ → ℝ := fun t => if t ≤ T then 0 else η_breach
  refine ⟨trGood, trBad, fun _ => ⟨le_rfl, hη_nn⟩, ?_, ?_, ?_⟩
  · intro t ht
    simp [trGood, trBad, ht]
  · intro k hp
    have hle : trBad (0 + T + 1 + k) ≤ η_max := (hp 0).2
    have hnot : ¬ (0 + T + 1 + k ≤ T) := by omega
    have hval : trBad (0 + T + 1 + k) = η_breach := if_neg hnot
    linarith
  · intro m hsound t ht
    exact Becoming.PremiseRecognition.no_green_light_from_agreement
      (DriftEnvelopePremise η_max) id T trGood trBad (fun _ => ⟨le_rfl, hη_nn⟩)
      (fun s hs => by simp [trGood, trBad, hs]) m hsound t ht

end OpenFrontier.NonMarkovRobustness
