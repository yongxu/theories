import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.VilleSupermartingale
import ObservationalChannels.ObservationalFidelity
import FreeEnergyReals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Constructive Detection-Delay Upper Bound & Statistical Indistinguishability (`ProbabilityClosure.SequentialDetection`, L2)

`FPC2` Probability Minimal Closure, 5 December 2026. Formalized in Lean 4.30.0-rc2 over `ℝ`
(Mathlib standard axioms only, zero `sorry`, zero warnings, zero `private`/`lemma`/`class`/unnamed
`instance`, zero forbidden tokens, zero `QuantumOperatorLayer` imports).

Closes the open problem explicitly noted in `theories/becoming/KERNEL.md` §4 (`WaldChernoffDetection`):
pairs `WaldChernoffDetection`'s expected sample-time lower bound and `VilleSupermartingale`'s
anytime-valid Type-I control with a **constructive detection-delay upper bound** for the exact
likelihood-ratio e-process sequential test, plus a clean statistical-indistinguishability &
adaptive query-advantage interface for sibling track `FPC3`.

## Main Results

1. **Likelihood-Ratio e-Process & Anytime Type-I Control (`lrProcess`, `lrSeqTest`, `lrSeqTest_anytime_typeI_le`):**
   - For any finite observation alphabet `Obs`, channels `P₁ P₀ : Act → ObservationalFidelity.FinDist Obs`,
     probe action `a : Act`, and level `α > 0`, `lrProcess P₁ P₀ a` is a nonnegative supermartingale
     under `P₀ a` starting at `1`, so `lrSeqTest P₁ P₀ a α` enforces `alarmProb P₀ test [] T ≤ α`
     at **every** finite horizon `T : ℕ` via `ConstructiveSynthesis.Ville.anytime_ville_inequality`.
2. **Exact Constant-Action Wald KL Identity & Constructive Detection-Delay Upper Bound
   (`treeKL_constAct_eq`, `lrSeqTest_expectedStop_le`):**
   - For any constant-action sequential test, `treeKL P₁ P₀ test h n = expectedStop P₁ test h n * actionKL P₁ P₀ a`.
   - Under `ActionAbsCont P₁ P₀`, `0 < α < 1`, and finite one-step log-likelihood jump ceiling `B ≥ 0`
     (canonically `maxLogJump P₁ P₀ a`), every stopped leaf of `lrSeqTest` satisfies
     `log (leafWeight P₁) - log (leafWeight P₀) ≤ log (1 / α) + B`.
   - Joining with `WaldChernoff.adaptive_kl_chain_rule` yields the uniform finite-horizon upper bound
     `expectedStop P₁ (lrSeqTest P₁ P₀ a α) [] T ≤ (Real.log (1 / α) + B) / actionKL P₁ P₀ a`.
3. **Vanishing Miss Probability, Two-Sided Wald–Chernoff Sandwich, & Constructive Competing-Clocks
   Sufficiency (`lrSeqTest_missProb_le`, `wald_chernoff_two_sided_sandwich`,
   `constructive_competing_clocks_sufficiency`):**
   - By exact leaf-length Markov accounting on uncrossed leaves,
     `1 - alarmProb P₁ (lrSeqTest P₁ P₀ a α) [] T ≤ expectedStop P₁ (lrSeqTest P₁ P₀ a α) [] T / T`.
   - Choosing an optimal probe `a*` attaining `maxActionKL P₁ P₀` closes both sides of the
     Wald–Chernoff inequality:
     `binaryKL (1 - β) α / maxActionKL P₁ P₀ ≤ expectedStop ≤ (log (1 / α) + maxLogJump P₁ P₀ a*) / maxActionKL P₁ P₀`,
     and yields constructive sufficiency for beating `τ_deplete` whenever the upper bound plus
     `τ_switch` lies strictly below `τ_deplete`.
4. **Statistical Indistinguishability & Adaptive Advantage Wall for `FPC3`
   (`StatIndist`, `adaptive_distinguishing_advantage_le`, `statIndist_query_wall`):**
   - Exposes `StatIndist ε μ ν := ObservationalFidelity.tvDist μ ν ≤ ε` (reflexive, symmetric,
     triangle, post-processing DPI, product composition) and proves that any adaptive distinguisher
     querying `ε`-indistinguishable oracles has distinguishing advantage
     `|alarmProb P₁ test [] T - alarmProb P₀ test [] T| ≤ expectedStop P₁ test [] T * ε`.

What is not proved (`Rule 2`): unbounded stopping times without finite truncation, continuous
observation densities, or empirical verification that a live channel matches `P₀` or `P₁`.
-/

namespace ProbabilityClosure.SequentialDetection

open scoped BigOperators
open Classical
open ConstructiveSynthesis.Ville
open ConstructiveSynthesis.WaldChernoff

/-! ## Part 1: Likelihood-Ratio e-Process & Constructive Anytime-Valid Sequential Test -/

/-- Exact single-action likelihood-ratio e-process along reversed observation history `h`. -/
noncomputable def lrProcess {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) (h : List Obs) : ℝ :=
  pathProb (fun _ => P₁ a) h / pathProb (fun _ => P₀ a) h

theorem lrProcess_nil {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) :
    lrProcess P₁ P₀ a [] = 1 := by
  simp [lrProcess, pathProb]

theorem lrProcess_cons {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) (o : Obs) (h : List Obs) :
    lrProcess P₁ P₀ a (o :: h) = lrProcess P₁ P₀ a h * ((P₁ a).w o / (P₀ a).w o) := by
  unfold lrProcess
  exact mul_div_mul_comm _ _ _ _

theorem lrProcess_nonneg {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) (h : List Obs) :
    0 ≤ lrProcess P₁ P₀ a h :=
  div_nonneg (pathProb_nonneg (fun _ => P₁ a) h) (pathProb_nonneg (fun _ => P₀ a) h)

/-- Under `P₀ a`, the likelihood-ratio process `lrProcess P₁ P₀ a` is a nonnegative
    supermartingale (requiring no absolute-continuity premise). -/
theorem lrProcess_isNonnegSupermartingale {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) :
    IsNonnegSupermartingale (fun _ => P₀ a) (lrProcess P₁ P₀ a) := by
  refine ⟨lrProcess_nonneg P₁ P₀ a, fun h => ?_⟩
  have hnn : 0 ≤ lrProcess P₁ P₀ a h := lrProcess_nonneg P₁ P₀ a h
  calc
    ∑ o : Obs, (P₀ a).w o * lrProcess P₁ P₀ a (o :: h)
        ≤ ∑ o : Obs, lrProcess P₁ P₀ a h * (P₁ a).w o := by
          refine Finset.sum_le_sum fun o _ => ?_
          rw [lrProcess_cons, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ hnn
          by_cases h0 : (P₀ a).w o = 0
          · simpa [h0] using (P₁ a).nonneg o
          · exact le_of_eq (by field_simp [h0])
    _ = lrProcess P₁ P₀ a h * ∑ o : Obs, (P₁ a).w o := (Finset.mul_sum _ _ _).symm
    _ = lrProcess P₁ P₀ a h := by rw [(P₁ a).sum_eq_one, mul_one]

/-- Constructive likelihood-ratio e-process sequential test probing action `a` and stopping
    with an alarm at the first crossing of `1 / α`. -/
noncomputable def lrSeqTest {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) (α : ℝ) : SeqTest Act Obs where
  stop h := decide (crossed (lrProcess P₁ P₀ a) (1 / α) h)
  act _ := a
  decide h := decide (crossed (lrProcess P₁ P₀ a) (1 / α) h)

/-- Helper: once `crossed M thresh h` holds, its future crossing probability is identically `1`. -/
theorem treeProb_crossed_eq_one_of_crossed {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) (thresh : ℝ) :
    ∀ (n : ℕ) (h : List Obs), crossed M thresh h → treeProb K (crossed M thresh) h n = 1
  | 0, h, hc => by
    unfold treeProb
    rw [treeExp_zero, if_pos hc]
  | n + 1, h, hc => by
    unfold treeProb
    rw [treeExp_succ]
    calc
      ∑ o : Obs, (K h).w o * treeExp K (fun h' => if crossed M thresh h' then (1 : ℝ) else 0) (o :: h) n
          = ∑ o : Obs, (K h).w o * 1 := Finset.sum_congr rfl fun o _ => by
              have ih := treeProb_crossed_eq_one_of_crossed K M thresh n (o :: h) (crossed_step_mono M thresh hc o)
              unfold treeProb at ih
              rw [ih]
      _ = 1 := by simp [(K h).sum_eq_one]

/-- Exact bridge between `WaldChernoff.alarmProb` of `lrSeqTest` and `Ville.treeProb` of the
    first-crossing event `crossed (lrProcess P₁ P₀ a) (1 / α)`. -/
theorem alarmProb_lrSeqTest_eq_treeProb {Act Obs : Type} [Fintype Obs]
    (P P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) (α : ℝ) :
    ∀ (n : ℕ) (h : List Obs),
      alarmProb P (lrSeqTest P₁ P₀ a α) h n =
        treeProb (fun _ => P a) (crossed (lrProcess P₁ P₀ a) (1 / α)) h n
  | 0, h => by
    rw [alarmProb_zero]
    unfold treeProb
    rw [treeExp_zero]
    by_cases hc : crossed (lrProcess P₁ P₀ a) (1 / α) h
    · have hd : (lrSeqTest P₁ P₀ a α).decide h = true := decide_eq_true hc
      rw [hd, if_pos rfl, if_pos hc]
    · have hd : (lrSeqTest P₁ P₀ a α).decide h = false := decide_eq_false hc
      rw [hd, if_neg Bool.false_ne_true, if_neg hc]
  | n + 1, h => by
    rw [alarmProb_succ]
    by_cases hc : crossed (lrProcess P₁ P₀ a) (1 / α) h
    · have h1 : treeProb (fun _ => P a) (crossed (lrProcess P₁ P₀ a) (1 / α)) h (n + 1) = 1 :=
        treeProb_crossed_eq_one_of_crossed (fun _ => P a) (lrProcess P₁ P₀ a) (1 / α) (n + 1) h hc
      have hs : (lrSeqTest P₁ P₀ a α).stop h = true := decide_eq_true hc
      have hd : (lrSeqTest P₁ P₀ a α).decide h = true := decide_eq_true hc
      rw [hs, hd, if_pos rfl, if_pos rfl, h1]
    · have hs : (lrSeqTest P₁ P₀ a α).stop h = false := decide_eq_false hc
      have ha : (lrSeqTest P₁ P₀ a α).act h = a := rfl
      rw [hs, ha, if_neg Bool.false_ne_true]
      unfold treeProb
      rw [treeExp_succ]
      refine Finset.sum_congr rfl fun o _ => ?_
      have ih := alarmProb_lrSeqTest_eq_treeProb P P₁ P₀ a α n (o :: h)
      unfold treeProb at ih
      rw [ih]

/-- **Anytime-Valid Type-I Error Control for `lrSeqTest`:**
    For every `α > 0` and every horizon `T : ℕ`, `lrSeqTest P₁ P₀ a α` bounds false-alarm
    probability under `P₀` by `α` via `ConstructiveSynthesis.Ville.anytime_ville_inequality`. -/
theorem lrSeqTest_anytime_typeI_le {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act)
    {α : ℝ} (hα : 0 < α) (T : ℕ) :
    alarmProb P₀ (lrSeqTest P₁ P₀ a α) [] T ≤ α := by
  rw [alarmProb_lrSeqTest_eq_treeProb P₀ P₁ P₀ a α T []]
  exact anytime_ville_inequality (fun _ => P₀ a) (lrProcess P₁ P₀ a) hα
    (lrProcess_isNonnegSupermartingale P₁ P₀ a)
    (le_of_eq (lrProcess_nil P₁ P₀ a)) T

/-! ## Part 2: Exact Constant-Action Wald KL Identity & Detection-Delay Upper Bound -/

/-- **Exact Constant-Action Wald KL Identity:**
    For any sequential test that always selects action `a`, recursive adaptive tree KL equals
    `expectedStop * actionKL` identically. -/
theorem treeKL_constAct_eq {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act)
    (test : SeqTest Act Obs) (hact : ∀ h, test.act h = a) :
    ∀ (n : ℕ) (h : List Obs),
      treeKL P₁ P₀ test h n = expectedStop P₁ test h n * actionKL P₁ P₀ a
  | 0, h => by
    rw [treeKL_zero, expectedStop_zero, zero_mul]
  | n + 1, h => by
    rw [treeKL_succ, expectedStop_succ]
    cases hstop : test.stop h
    · simp only [Bool.false_eq_true, ↓reduceIte, hact h]
      have hsum :
          ∑ o : Obs, (P₁ a).w o * treeKL P₁ P₀ test (o :: h) n =
          (∑ o : Obs, (P₁ a).w o * expectedStop P₁ test (o :: h) n) * actionKL P₁ P₀ a := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [treeKL_constAct_eq P₁ P₀ a test hact n (o :: h)]
        ring
      rw [hsum]
      ring
    · simp

/-- Along any constant-action test, multiplying `pathProb h` by `leafWeight` recovers the exact
    `pathProb leaf` on every stopped leaf. -/
theorem pathProb_mul_leafWeight_constAct {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (a : Act)
    (test : SeqTest Act Obs) (hact : ∀ h, test.act h = a) :
    ∀ (n : ℕ) (h leaf : List Obs), leaf ∈ stoppedLeaves test h n →
      pathProb (fun _ => P a) h * leafWeight P test h n leaf = pathProb (fun _ => P a) leaf
  | 0, h, leaf, hmem => by
    rw [stoppedLeaves_zero, Finset.mem_singleton] at hmem
    subst hmem
    simp [leafWeight_zero]
  | n + 1, h, leaf, hmem => by
    cases hstop : test.stop h
    · rw [stoppedLeaves_succ, hstop] at hmem
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
      obtain ⟨o, ho⟩ := hmem
      rw [leafWeight_step_of_mem P test hstop ho, hact h]
      calc
        pathProb (fun _ => P a) h * ((P a).w o * leafWeight P test (o :: h) n leaf)
            = pathProb (fun _ => P a) (o :: h) * leafWeight P test (o :: h) n leaf := by
                change pathProb (fun _ => P a) h * ((P a).w o * leafWeight P test (o :: h) n leaf) =
                  (pathProb (fun _ => P a) h * (P a).w o) * leafWeight P test (o :: h) n leaf
                ring
        _ = pathProb (fun _ => P a) leaf :=
              pathProb_mul_leafWeight_constAct P a test hact n (o :: h) leaf ho
    · rw [stoppedLeaves_succ, hstop] at hmem
      simp only [↓reduceIte, Finset.mem_singleton] at hmem
      subst hmem
      simp [leafWeight_succ, hstop]

/-- Starting from `[]`, `leafWeight` of a constant-action test equals `pathProb` on every leaf. -/
theorem leafWeight_constAct_eq_pathProb {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (a : Act)
    (test : SeqTest Act Obs) (hact : ∀ h, test.act h = a)
    (T : ℕ) {leaf : List Obs} (hmem : leaf ∈ stoppedLeaves test [] T) :
    leafWeight P test [] T leaf = pathProb (fun _ => P a) leaf := by
  have h := pathProb_mul_leafWeight_constAct P a test hact T [] leaf hmem
  simpa [pathProb] using h

/-- Actionwise absolute continuity lifts to `pathProb`. -/
theorem pathProb_absCont {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (a : Act) :
    ∀ h : List Obs, pathProb (fun _ => P₀ a) h = 0 → pathProb (fun _ => P₁ a) h = 0
  | [], hz => by simp [pathProb] at hz
  | o :: h, hz => by
    change pathProb (fun _ => P₀ a) h * (P₀ a).w o = 0 at hz
    change pathProb (fun _ => P₁ a) h * (P₁ a).w o = 0
    rcases mul_eq_zero.mp hz with hh | ho
    · rw [pathProb_absCont P₁ P₀ hAC a h hh, zero_mul]
    · rw [hAC a o ho, mul_zero]

/-- Helper: if `test.stop h = true`, `stoppedLeaves test h n = {h}` for every `n : ℕ`. -/
theorem stoppedLeaves_eq_singleton_of_stop {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) {h : List Obs} (hstop : test.stop h = true) :
    ∀ n : ℕ, stoppedLeaves test h n = {h}
  | 0 => stoppedLeaves_zero test h
  | n + 1 => by
    rw [stoppedLeaves_succ, hstop]
    simp

/-- Canonical nonnegative one-step log-likelihood jump ceiling `B_max(a) ≥ 0` on finite `Obs`. -/
noncomputable def maxLogJump {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) : ℝ :=
  if hne : (Finset.univ : Finset Obs).Nonempty then
    max 0 (Finset.univ.sup' hne fun o : Obs =>
      if (P₁ a).w o = 0 then 0 else Real.log ((P₁ a).w o) - Real.log ((P₀ a).w o))
  else 0

theorem maxLogJump_nonneg {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) :
    0 ≤ maxLogJump P₁ P₀ a := by
  unfold maxLogJump
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem log_sub_le_maxLogJump {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act)
    {o : Obs} (ho : (P₁ a).w o ≠ 0) :
    Real.log ((P₁ a).w o) - Real.log ((P₀ a).w o) ≤ maxLogJump P₁ P₀ a := by
  unfold maxLogJump
  have hne : (Finset.univ : Finset Obs).Nonempty := ⟨o, Finset.mem_univ o⟩
  rw [dif_pos hne]
  have hle := Finset.le_sup'
    (f := fun o' : Obs => if (P₁ a).w o' = 0 then 0 else Real.log ((P₁ a).w o') - Real.log ((P₀ a).w o'))
    (Finset.mem_univ o)
  rw [if_neg ho] at hle
  exact le_trans hle (le_max_right _ _)

/-- Core overshoot invariant: from any uncrossed prefix `h`, every positive-probability stopped
    leaf of `lrSeqTest P₁ P₀ a α` has log-likelihood ratio at most `Real.log (1 / α) + B`. -/
theorem lrSeqTest_leaf_log_lr_le {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (a : Act)
    {α B : ℝ} (hα0 : 0 < α) (hB0 : 0 ≤ B)
    (hB : ∀ o : Obs, (P₁ a).w o ≠ 0 → Real.log ((P₁ a).w o) - Real.log ((P₀ a).w o) ≤ B) :
    ∀ (n : ℕ) (h leaf : List Obs),
      ¬ crossed (lrProcess P₁ P₀ a) (1 / α) h →
      leaf ∈ stoppedLeaves (lrSeqTest P₁ P₀ a α) h n →
      pathProb (fun _ => P₁ a) leaf ≠ 0 →
      Real.log (lrProcess P₁ P₀ a leaf) ≤ Real.log (1 / α) + B
  | 0, h, leaf, hnc, hmem, hp1 => by
    rw [stoppedLeaves_zero, Finset.mem_singleton] at hmem
    subst hmem
    have hlt : lrProcess P₁ P₀ a leaf < 1 / α := lt_of_not_ge (fun hge => hnc (crossed_of_ge _ _ hge))
    have hp0 : pathProb (fun _ => P₀ a) leaf ≠ 0 := fun h0 => hp1 (pathProb_absCont P₁ P₀ hAC a leaf h0)
    have hpos1 : 0 < pathProb (fun _ => P₁ a) leaf :=
      lt_of_le_of_ne (pathProb_nonneg _ leaf) (Ne.symm hp1)
    have hpos0 : 0 < pathProb (fun _ => P₀ a) leaf :=
      lt_of_le_of_ne (pathProb_nonneg _ leaf) (Ne.symm hp0)
    have hlrPos : 0 < lrProcess P₁ P₀ a leaf := div_pos hpos1 hpos0
    have hlog : Real.log (lrProcess P₁ P₀ a leaf) ≤ Real.log (1 / α) :=
      Real.log_le_log hlrPos hlt.le
    linarith
  | n + 1, h, leaf, hnc, hmem, hp1 => by
    have hstop : (lrSeqTest P₁ P₀ a α).stop h = false := decide_eq_false hnc
    rw [stoppedLeaves_succ, hstop] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
    obtain ⟨o, ho⟩ := hmem
    by_cases hcross : crossed (lrProcess P₁ P₀ a) (1 / α) (o :: h)
    · have hstopO : (lrSeqTest P₁ P₀ a α).stop (o :: h) = true := decide_eq_true hcross
      rw [stoppedLeaves_eq_singleton_of_stop _ hstopO n, Finset.mem_singleton] at ho
      subst ho
      have hneProd : pathProb (fun _ => P₁ a) h * (P₁ a).w o ≠ 0 := hp1
      have hp1h : pathProb (fun _ => P₁ a) h ≠ 0 := left_ne_zero_of_mul hneProd
      have hp1o : (P₁ a).w o ≠ 0 := right_ne_zero_of_mul hneProd
      have hp0h : pathProb (fun _ => P₀ a) h ≠ 0 :=
        fun h0 => hp1h (pathProb_absCont P₁ P₀ hAC a h h0)
      have hp0o : (P₀ a).w o ≠ 0 := fun h0 => hp1o (hAC a o h0)
      have hpos1h : 0 < pathProb (fun _ => P₁ a) h :=
        lt_of_le_of_ne (pathProb_nonneg _ h) (Ne.symm hp1h)
      have hpos0h : 0 < pathProb (fun _ => P₀ a) h :=
        lt_of_le_of_ne (pathProb_nonneg _ h) (Ne.symm hp0h)
      have hlrPos : 0 < lrProcess P₁ P₀ a h := div_pos hpos1h hpos0h
      have hstepPos : 0 < (P₁ a).w o / (P₀ a).w o :=
        div_pos (lt_of_le_of_ne ((P₁ a).nonneg o) (Ne.symm hp1o))
          (lt_of_le_of_ne ((P₀ a).nonneg o) (Ne.symm hp0o))
      have hlt : lrProcess P₁ P₀ a h < 1 / α := lt_of_not_ge (fun hge => hnc (crossed_of_ge _ _ hge))
      have hlogH : Real.log (lrProcess P₁ P₀ a h) ≤ Real.log (1 / α) :=
        Real.log_le_log hlrPos hlt.le
      have hjump : Real.log ((P₁ a).w o) - Real.log ((P₀ a).w o) ≤ B := hB o hp1o
      rw [lrProcess_cons, Real.log_mul hlrPos.ne' hstepPos.ne', Real.log_div hp1o hp0o]
      linarith
    · exact lrSeqTest_leaf_log_lr_le P₁ P₀ hAC a hα0 hB0 hB n (o :: h) leaf hcross ho hp1

/-- **Constructive Detection-Delay Upper Bound (`lrSeqTest_expectedStop_le`):**
    Under `ActionAbsCont P₁ P₀`, `0 < α < 1`, positive single-step divergence `0 < actionKL P₁ P₀ a`,
    and jump ceiling `B` (e.g. `maxLogJump P₁ P₀ a`), the likelihood-ratio e-process sequential test
    satisfies uniformly across EVERY finite horizon `T : ℕ`:
    `expectedStop P₁ (lrSeqTest P₁ P₀ a α) [] T ≤ (Real.log (1 / α) + B) / actionKL P₁ P₀ a`. -/
theorem lrSeqTest_expectedStop_le {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (a : Act)
    {α B : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hKLpos : 0 < actionKL P₁ P₀ a)
    (hB0 : 0 ≤ B)
    (hB : ∀ o : Obs, (P₁ a).w o ≠ 0 → Real.log ((P₁ a).w o) - Real.log ((P₀ a).w o) ≤ B)
    (T : ℕ) :
    expectedStop P₁ (lrSeqTest P₁ P₀ a α) [] T ≤
      (Real.log (1 / α) + B) / actionKL P₁ P₀ a := by
  let test := lrSeqTest P₁ P₀ a α
  have hnc0 : ¬ crossed (lrProcess P₁ P₀ a) (1 / α) [] := by
    change ¬ (1 / α ≤ lrProcess P₁ P₀ a [])
    rw [lrProcess_nil]
    have h1lt : (1 : ℝ) < 1 / α := (one_lt_div hα0).mpr hα1
    linarith
  have hleafKL_le : leafKL P₁ P₀ test [] T ≤ Real.log (1 / α) + B := by
    unfold leafKL Becoming.FreeEnergy.divergence ProbabilityCore.klDiv
    calc
      ∑ leaf ∈ stoppedLeaves test [] T,
          leafWeight P₁ test [] T leaf *
            (Real.log (leafWeight P₁ test [] T leaf) - Real.log (leafWeight P₀ test [] T leaf))
          ≤ ∑ leaf ∈ stoppedLeaves test [] T,
              leafWeight P₁ test [] T leaf * (Real.log (1 / α) + B) := by
            refine Finset.sum_le_sum fun leaf hmem => ?_
            by_cases hw1 : leafWeight P₁ test [] T leaf = 0
            · simp [hw1]
            · have hw1eq : leafWeight P₁ test [] T leaf = pathProb (fun _ => P₁ a) leaf :=
                leafWeight_constAct_eq_pathProb P₁ a test (fun _ => rfl) T hmem
              have hw0eq : leafWeight P₀ test [] T leaf = pathProb (fun _ => P₀ a) leaf :=
                leafWeight_constAct_eq_pathProb P₀ a test (fun _ => rfl) T hmem
              have hp1 : pathProb (fun _ => P₁ a) leaf ≠ 0 := by rwa [← hw1eq]
              have hp0 : pathProb (fun _ => P₀ a) leaf ≠ 0 :=
                fun h0 => hp1 (pathProb_absCont P₁ P₀ hAC a leaf h0)
              have hlogEq :
                  Real.log (leafWeight P₁ test [] T leaf) - Real.log (leafWeight P₀ test [] T leaf) =
                    Real.log (lrProcess P₁ P₀ a leaf) := by
                rw [hw1eq, hw0eq, ← Real.log_div hp1 hp0]
                rfl
              rw [hlogEq]
              exact mul_le_mul_of_nonneg_left
                (lrSeqTest_leaf_log_lr_le P₁ P₀ hAC a hα0 hB0 hB T [] leaf hnc0 hmem hp1)
                (leafWeight_nonneg P₁ test T [] leaf)
      _ = (∑ leaf ∈ stoppedLeaves test [] T, leafWeight P₁ test [] T leaf) *
            (Real.log (1 / α) + B) := (Finset.sum_mul _ _ _).symm
      _ = Real.log (1 / α) + B := by rw [sum_leafWeight_eq_one P₁ test T [], one_mul]
  have hchain : leafKL P₁ P₀ test [] T = expectedStop P₁ test [] T * actionKL P₁ P₀ a := by
    rw [adaptive_kl_chain_rule P₁ P₀ hAC test T [], treeKL_constAct_eq P₁ P₀ a test (fun _ => rfl) T []]
  rw [hchain] at hleafKL_le
  exact (le_div_iff₀ hKLpos).mpr hleafKL_le

/-- Canonical specialization using `maxLogJump P₁ P₀ a`. -/
theorem lrSeqTest_expectedStop_le_canonical {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (a : Act)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hKLpos : 0 < actionKL P₁ P₀ a) (T : ℕ) :
    expectedStop P₁ (lrSeqTest P₁ P₀ a α) [] T ≤
      (Real.log (1 / α) + maxLogJump P₁ P₀ a) / actionKL P₁ P₀ a :=
  lrSeqTest_expectedStop_le P₁ P₀ hAC a hα0 hα1 hKLpos
    (maxLogJump_nonneg P₁ P₀ a) (fun _ ho => log_sub_le_maxLogJump P₁ P₀ a ho) T

/-! ## Part 3: Vanishing Miss Probability, Two-Sided Sandwich, & Competing-Clocks Sufficiency -/

/-- Any leaf of `lrSeqTest` where `decide = false` did not stop early, hence has full length
    `h.length + n`. -/
theorem lrSeqTest_uncrossed_leaf_length {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) (α : ℝ) :
    ∀ (n : ℕ) (h leaf : List Obs),
      leaf ∈ stoppedLeaves (lrSeqTest P₁ P₀ a α) h n →
      (lrSeqTest P₁ P₀ a α).decide leaf = false →
      leaf.length = h.length + n
  | 0, h, leaf, hmem, _ => by
    rw [stoppedLeaves_zero, Finset.mem_singleton] at hmem
    subst hmem
    simp
  | n + 1, h, leaf, hmem, hdec => by
    cases hstop : (lrSeqTest P₁ P₀ a α).stop h
    · rw [stoppedLeaves_succ, hstop] at hmem
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
      obtain ⟨o, ho⟩ := hmem
      have ih := lrSeqTest_uncrossed_leaf_length P₁ P₀ a α n (o :: h) leaf ho hdec
      simp only [List.length_cons] at ih
      omega
    · rw [stoppedLeaves_succ, hstop] at hmem
      simp only [↓reduceIte, Finset.mem_singleton] at hmem
      subst hmem
      have hEq : (lrSeqTest P₁ P₀ a α).decide leaf = (lrSeqTest P₁ P₀ a α).stop leaf := rfl
      rw [hEq, hstop] at hdec
      exact Bool.noConfusion hdec

/-- **Markov Tail Bound on Missed-Detection Probability `β_T = 1 - alarmProb P₁`:**
    `(T : ℝ) * (1 - alarmProb P₁ (lrSeqTest P₁ P₀ a α) [] T) ≤ expectedStop P₁ (lrSeqTest P₁ P₀ a α) [] T`. -/
theorem lrSeqTest_horizon_mul_missProb_le {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) (α : ℝ) (T : ℕ) :
    (T : ℝ) * (1 - alarmProb P₁ (lrSeqTest P₁ P₀ a α) [] T) ≤
      expectedStop P₁ (lrSeqTest P₁ P₀ a α) [] T := by
  let test := lrSeqTest P₁ P₀ a α
  rw [one_sub_alarmProb_eq_sum_stoppedLeaves, expectedStop_eq_sum_stoppedLeaves, Finset.mul_sum]
  refine Finset.sum_le_sum fun leaf hmem => ?_
  by_cases hdec : test.decide leaf = false
  · rw [if_pos hdec]
    have hlen : leaf.length = T := by
      simpa using lrSeqTest_uncrossed_leaf_length P₁ P₀ a α T [] leaf hmem hdec
    simp [hlen]
  · rw [if_neg hdec, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (leafWeight_nonneg P₁ test T [] leaf)

/-- Explicit vanishing miss-probability bound `β_T ≤ (Real.log (1 / α) + B) / (T * actionKL P₁ P₀ a)`
    for every positive horizon `T > 0`. -/
theorem lrSeqTest_missProb_le {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (a : Act)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hKLpos : 0 < actionKL P₁ P₀ a) {T : ℕ} (hT : 0 < T) :
    1 - alarmProb P₁ (lrSeqTest P₁ P₀ a α) [] T ≤
      (Real.log (1 / α) + maxLogJump P₁ P₀ a) / ((T : ℝ) * actionKL P₁ P₀ a) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hM := lrSeqTest_horizon_mul_missProb_le P₁ P₀ a α T
  have hE := lrSeqTest_expectedStop_le_canonical P₁ P₀ hAC a hα0 hα1 hKLpos T
  have hprod : (T : ℝ) * (1 - alarmProb P₁ (lrSeqTest P₁ P₀ a α) [] T) ≤
      (Real.log (1 / α) + maxLogJump P₁ P₀ a) / actionKL P₁ P₀ a := le_trans hM hE
  rw [le_div_iff₀ (mul_pos hTpos hKLpos)]
  have hprod2 := (le_div_iff₀ hKLpos).mp hprod
  linarith

/-- Finite nonempty action spaces always contain an action `a*` attaining `maxActionKL P₁ P₀`. -/
theorem exists_maxActionKL_achiever {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) :
    ∃ aStar : Act, actionKL P₁ P₀ aStar = maxActionKL P₁ P₀ := by
  obtain ⟨aStar, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (actionKL P₁ P₀)
  exact ⟨aStar, ha.symm⟩

/-- **Flagship Theorem (`wald_chernoff_two_sided_sandwich`):**
    Closes the open problem in `KERNEL.md` §4. For any finite observation alphabet `Obs`, finite
    nonempty action space `Act`, channels `P₁ P₀` satisfying `ActionAbsCont P₁ P₀` with
    `0 < maxActionKL P₁ P₀`, and target error ceilings `0 < α < 1`, `0 < β < 1` (`α + β ≤ 1`),
    there exist an optimal probe action `a*` and explicit finite horizon `T₀` such that for every
    `T ≥ T₀`, the constructive likelihood-ratio test `test := lrSeqTest P₁ P₀ a* α` satisfies:
    1. Anytime Type-I control (`alarmProb P₀ test [] t ≤ α` for ALL `t : ℕ`),
    2. Type-II control (`1 - alarmProb P₁ test [] T ≤ β`), and
    3. The **two-sided Wald–Chernoff sandwich** matching lower and upper expected detection times:
       `binaryKL (1 - β) α / maxActionKL P₁ P₀ ≤ expectedStop P₁ test [] T ≤ (Real.log (1 / α) + maxLogJump P₁ P₀ a*) / maxActionKL P₁ P₀`. -/
theorem wald_chernoff_two_sided_sandwich {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀)
    (hKLpos : 0 < maxActionKL P₁ P₀)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hsum : α + β ≤ 1) :
    ∃ (aStar : Act) (T₀ : ℕ),
      actionKL P₁ P₀ aStar = maxActionKL P₁ P₀ ∧
      (∀ t : ℕ, alarmProb P₀ (lrSeqTest P₁ P₀ aStar α) [] t ≤ α) ∧
      (∀ T : ℕ, T₀ ≤ T →
        1 - alarmProb P₁ (lrSeqTest P₁ P₀ aStar α) [] T ≤ β ∧
        binaryKL (1 - β) α / maxActionKL P₁ P₀ ≤
          expectedStop P₁ (lrSeqTest P₁ P₀ aStar α) [] T ∧
        expectedStop P₁ (lrSeqTest P₁ P₀ aStar α) [] T ≤
          (Real.log (1 / α) + maxLogJump P₁ P₀ aStar) / maxActionKL P₁ P₀) := by
  obtain ⟨aStar, haStar⟩ := exists_maxActionKL_achiever P₁ P₀
  have hKL_aStar : 0 < actionKL P₁ P₀ aStar := haStar.symm ▸ hKLpos
  let num : ℝ := Real.log (1 / α) + maxLogJump P₁ P₀ aStar
  let ratio : ℝ := num / (β * maxActionKL P₁ P₀)
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (max ratio 0)
  have hT₀_pos : 0 < T₀ := by
    have hgt : (0 : ℝ) < (T₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hT₀
    exact Nat.cast_pos.mp hgt
  refine ⟨aStar, T₀, haStar,
    fun t => lrSeqTest_anytime_typeI_le P₁ P₀ aStar hα0 t, ?_⟩
  intro T hTge
  have hTpos : 0 < T := lt_of_lt_of_le hT₀_pos hTge
  have hTge_ratio : ratio ≤ (T : ℝ) :=
    le_trans (le_max_left _ _) (le_trans hT₀.le (Nat.cast_le.mpr hTge))
  have hβ_le : 1 - alarmProb P₁ (lrSeqTest P₁ P₀ aStar α) [] T ≤ β := by
    have hmiss := lrSeqTest_missProb_le P₁ P₀ hAC aStar hα0 hα1 hKL_aStar hTpos
    rw [haStar] at hmiss
    refine le_trans hmiss ?_
    rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hTpos) hKLpos)]
    have hmul := (div_le_iff₀ (mul_pos hβ0 hKLpos)).mp hTge_ratio
    dsimp only [num] at hmul
    nlinarith
  have hα_le : alarmProb P₀ (lrSeqTest P₁ P₀ aStar α) [] T ≤ α :=
    lrSeqTest_anytime_typeI_le P₁ P₀ aStar hα0 T
  have hlb := wald_chernoff_lower_bound P₁ P₀ hAC (lrSeqTest P₁ P₀ aStar α) T hα_le hβ_le hsum hKLpos
  have hub := lrSeqTest_expectedStop_le_canonical P₁ P₀ hAC aStar hα0 hα1 hKL_aStar T
  rw [haStar] at hub
  exact ⟨hβ_le, hlb, hub⟩

/-- **Constructive Stochastic Competing-Clocks Sufficiency:**
    Exact positive counterpart to `WaldChernoff.stochastic_competing_clocks_impossibility`.
    Whenever the optimal probe's constructive upper bound plus switch latency beats `τ_deplete`,
    there exists an explicit sequential test (`lrSeqTest`) meeting anytime Type-I `≤ α`, Type-II
    `≤ β`, and expected turnaround `expectedStop + τ_switch < τ_deplete`. -/
theorem constructive_competing_clocks_sufficiency {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀)
    (hKLpos : 0 < maxActionKL P₁ P₀)
    {α β τ_switch τ_deplete : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hsum : α + β ≤ 1)
    (hbudget : ∀ aStar : Act, actionKL P₁ P₀ aStar = maxActionKL P₁ P₀ →
      (Real.log (1 / α) + maxLogJump P₁ P₀ aStar) / maxActionKL P₁ P₀ + τ_switch < τ_deplete) :
    ∃ (test : SeqTest Act Obs) (T : ℕ),
      (∀ t : ℕ, alarmProb P₀ test [] t ≤ α) ∧
      1 - alarmProb P₁ test [] T ≤ β ∧
      expectedStop P₁ test [] T + τ_switch < τ_deplete := by
  obtain ⟨aStar, T₀, haStar, htypeI, hsand⟩ :=
    wald_chernoff_two_sided_sandwich P₁ P₀ hAC hKLpos hα0 hα1 hβ0 hsum
  obtain ⟨hβ_le, _, hub⟩ := hsand T₀ le_rfl
  exact ⟨lrSeqTest P₁ P₀ aStar α, T₀, htypeI, hβ_le,
    lt_of_le_of_lt (add_le_add hub le_rfl) (hbudget aStar haStar)⟩

/-! ## Part 4: Statistical Indistinguishability & Adaptive Advantage Interface (for `FPC3`) -/

/-- `ε`-statistical indistinguishability of two finite distributions via total variation distance
    (`ObservationalFidelity.tvDist`). Shared interface for sibling track `FPC3` (Cryptography). -/
def StatIndist {Obs : Type*} [Fintype Obs] (ε : ℝ)
    (μ ν : ObservationalFidelity.FinDist Obs) : Prop :=
  ObservationalFidelity.tvDist μ ν ≤ ε

theorem statIndist_refl {Obs : Type*} [Fintype Obs] {ε : ℝ} (hε : 0 ≤ ε)
    (μ : ObservationalFidelity.FinDist Obs) : StatIndist ε μ μ := by
  unfold StatIndist
  rw [ObservationalFidelity.tvDist_self]
  exact hε

theorem statIndist_symm {Obs : Type*} [Fintype Obs] {ε : ℝ}
    {μ ν : ObservationalFidelity.FinDist Obs} (h : StatIndist ε μ ν) :
    StatIndist ε ν μ := by
  unfold StatIndist at h ⊢
  rwa [ObservationalFidelity.tvDist_symm]

theorem statIndist_triangle {Obs : Type*} [Fintype Obs] {ε₁ ε₂ : ℝ}
    {μ ρ ν : ObservationalFidelity.FinDist Obs}
    (h1 : StatIndist ε₁ μ ρ) (h2 : StatIndist ε₂ ρ ν) :
    StatIndist (ε₁ + ε₂) μ ν :=
  le_trans (ObservationalFidelity.tvDist_triangle μ ρ ν) (add_le_add h1 h2)

theorem statIndist_postprocess {Obs Y : Type*} [Fintype Obs] [Fintype Y] {ε : ℝ}
    (f : Obs → Y) {μ ν : ObservationalFidelity.FinDist Obs} (h : StatIndist ε μ ν) :
    StatIndist ε (ObservationalFidelity.pushforward f μ) (ObservationalFidelity.pushforward f ν) :=
  le_trans (ObservationalFidelity.tvDist_pushforward_le f μ ν) h

theorem statIndist_prod {Obs₁ Obs₂ : Type*} [Fintype Obs₁] [Fintype Obs₂] {ε₁ ε₂ : ℝ}
    {μ₁ ν₁ : ObservationalFidelity.FinDist Obs₁} {μ₂ ν₂ : ObservationalFidelity.FinDist Obs₂}
    (h1 : StatIndist ε₁ μ₁ ν₁) (h2 : StatIndist ε₂ μ₂ ν₂) :
    StatIndist (ε₁ + ε₂) (ObservationalFidelity.prodDist μ₁ μ₂) (ObservationalFidelity.prodDist ν₁ ν₂) :=
  le_trans (ObservationalFidelity.tvDist_prodDist_le μ₁ ν₁ μ₂ ν₂) (add_le_add h1 h2)

/-- Expectation difference of any `[0, 1]`-bounded test function is bounded by `tvDist`. -/
theorem abs_weighted_diff_le_tvDist {Obs : Type*} [Fintype Obs]
    (μ ν : ObservationalFidelity.FinDist Obs) (f : Obs → ℝ)
    (hf0 : ∀ o, 0 ≤ f o) (hf1 : ∀ o, f o ≤ 1) :
    |∑ o : Obs, μ.w o * f o - ∑ o : Obs, ν.w o * f o| ≤ ObservationalFidelity.tvDist μ ν := by
  have hshift :
      ∑ o : Obs, μ.w o * f o - ∑ o : Obs, ν.w o * f o =
        ∑ o : Obs, (μ.w o - ν.w o) * (f o - 1 / 2) := by
    rw [← Finset.sum_sub_distrib]
    have hzero : ∑ o : Obs, (μ.w o - ν.w o) * (1 / 2 : ℝ) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one]
      ring
    have hexp :
        ∑ o : Obs, (μ.w o - ν.w o) * (f o - 1 / 2) =
          (∑ o : Obs, (μ.w o * f o - ν.w o * f o)) -
            ∑ o : Obs, (μ.w o - ν.w o) * (1 / 2 : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o _ => by ring
    linarith
  rw [hshift]
  calc
    |∑ o : Obs, (μ.w o - ν.w o) * (f o - 1 / 2)|
        ≤ ∑ o : Obs, |(μ.w o - ν.w o) * (f o - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ o : Obs, |μ.w o - ν.w o| * (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun o _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact abs_le.mpr ⟨by linarith [hf0 o], by linarith [hf1 o]⟩
    _ = ObservationalFidelity.tvDist μ ν := by
          unfold ObservationalFidelity.tvDist FiniteProb.tvDist
          rw [← Finset.sum_mul, mul_comm]

/-- **Adaptive Distinguishing-Advantage Bound (for `FPC3`):**
    Any adaptive sequential distinguisher `test : SeqTest Act Obs` interacting with two oracles
    that are `ε`-statistically indistinguishable at every query (`∀ a, StatIndist ε (P₁ a) (P₀ a)`)
    has distinguishing advantage bounded by `expectedStop P₁ test h n * ε`. -/
theorem adaptive_distinguishing_advantage_le {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) {ε : ℝ}
    (hIndist : ∀ a, StatIndist ε (P₁ a) (P₀ a)) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs),
      |alarmProb P₁ test h n - alarmProb P₀ test h n| ≤ expectedStop P₁ test h n * ε
  | 0, h => by
    simp [alarmProb_zero, expectedStop_zero]
  | n + 1, h => by
    rw [alarmProb_succ, alarmProb_succ, expectedStop_succ]
    cases hstop : test.stop h
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsplit :
          (∑ o : Obs, (P₁ (test.act h)).w o * alarmProb P₁ test (o :: h) n) -
          (∑ o : Obs, (P₀ (test.act h)).w o * alarmProb P₀ test (o :: h) n) =
          (∑ o : Obs, (P₁ (test.act h)).w o *
            (alarmProb P₁ test (o :: h) n - alarmProb P₀ test (o :: h) n)) +
          ((∑ o : Obs, (P₁ (test.act h)).w o * alarmProb P₀ test (o :: h) n) -
           (∑ o : Obs, (P₀ (test.act h)).w o * alarmProb P₀ test (o :: h) n)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun o _ => by ring
      rw [hsplit]
      have hterm1 :
          |∑ o : Obs, (P₁ (test.act h)).w o *
            (alarmProb P₁ test (o :: h) n - alarmProb P₀ test (o :: h) n)| ≤
          (∑ o : Obs, (P₁ (test.act h)).w o * expectedStop P₁ test (o :: h) n) * ε := by
        calc
          |∑ o : Obs, (P₁ (test.act h)).w o *
              (alarmProb P₁ test (o :: h) n - alarmProb P₀ test (o :: h) n)|
              ≤ ∑ o : Obs, |(P₁ (test.act h)).w o *
                  (alarmProb P₁ test (o :: h) n - alarmProb P₀ test (o :: h) n)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ o : Obs, (P₁ (test.act h)).w o *
                |alarmProb P₁ test (o :: h) n - alarmProb P₀ test (o :: h) n| :=
                Finset.sum_congr rfl fun o _ => by
                  rw [abs_mul, abs_of_nonneg ((P₁ (test.act h)).nonneg o)]
          _ ≤ ∑ o : Obs, (P₁ (test.act h)).w o * (expectedStop P₁ test (o :: h) n * ε) :=
                Finset.sum_le_sum fun o _ =>
                  mul_le_mul_of_nonneg_left
                    (adaptive_distinguishing_advantage_le P₁ P₀ hIndist test n (o :: h))
                    ((P₁ (test.act h)).nonneg o)
          _ = (∑ o : Obs, (P₁ (test.act h)).w o * expectedStop P₁ test (o :: h) n) * ε := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun o _ => by ring
      have hterm2 :
          |(∑ o : Obs, (P₁ (test.act h)).w o * alarmProb P₀ test (o :: h) n) -
           (∑ o : Obs, (P₀ (test.act h)).w o * alarmProb P₀ test (o :: h) n)| ≤ ε :=
        le_trans
          (abs_weighted_diff_le_tvDist (P₁ (test.act h)) (P₀ (test.act h))
            (fun o => alarmProb P₀ test (o :: h) n)
            (fun o => alarmProb_nonneg P₀ test (o :: h) n)
            (fun o => alarmProb_le_one P₀ test (o :: h) n))
          (hIndist (test.act h))
      have htri := abs_add_le
        (∑ o : Obs, (P₁ (test.act h)).w o *
          (alarmProb P₁ test (o :: h) n - alarmProb P₀ test (o :: h) n))
        ((∑ o : Obs, (P₁ (test.act h)).w o * alarmProb P₀ test (o :: h) n) -
         (∑ o : Obs, (P₀ (test.act h)).w o * alarmProb P₀ test (o :: h) n))
      linarith
    · simp

/-- **Cryptographic Query-Complexity Lower Bound (`statIndist_query_wall`):**
    Achieving distinguishing advantage `Δ ≤ |alarmProb P₁ - alarmProb P₀|` against
    `ε`-statistically indistinguishable oracles (`0 < ε`) requires expected queries at least
    `Δ / ε` under both `P₁` and `P₀`. -/
theorem statIndist_query_wall {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) {ε Δ : ℝ}
    (hε : 0 < ε) (hIndist : ∀ a, StatIndist ε (P₁ a) (P₀ a))
    (test : SeqTest Act Obs) (T : ℕ)
    (hadv : Δ ≤ |alarmProb P₁ test [] T - alarmProb P₀ test [] T|) :
    Δ / ε ≤ expectedStop P₁ test [] T ∧ Δ / ε ≤ expectedStop P₀ test [] T := by
  have h1 := le_trans hadv (adaptive_distinguishing_advantage_le P₁ P₀ hIndist test T [])
  have hIndistSymm : ∀ a, StatIndist ε (P₀ a) (P₁ a) := fun a => statIndist_symm (hIndist a)
  have h2 : Δ ≤ expectedStop P₀ test [] T * ε := by
    have hsym := adaptive_distinguishing_advantage_le P₀ P₁ hIndistSymm test T []
    rw [abs_sub_comm] at hsym
    exact le_trans hadv hsym
  exact ⟨(div_le_iff₀ hε).mpr h1, (div_le_iff₀ hε).mpr h2⟩

end ProbabilityClosure.SequentialDetection
