import ConstructiveSynthesis.WaldChernoffDetectionTheory

/-!
# Wald–Chernoff Bound, Passive-vs-Active Separation & Track C3 (`ConstructiveSynthesis.WaldChernoffDetectionWitnesses`)

Split leaf for `ConstructiveSynthesis.WaldChernoffDetection`: Parts 4–6.
-/

namespace ConstructiveSynthesis.WaldChernoff

open scoped BigOperators
open Classical

/-! ## Part 4: Log-Sum Inequality, Binary KL DPI, & Wald–Chernoff Bound (Theorem 2) -/

/-- Finite log-sum inequality derived directly from `Becoming.FreeEnergy.surprisal_le_freeEnergy`. -/
theorem log_sum_ineq {ι : Type*} (s : Finset ι) (q p : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsupp : ∀ i ∈ s, p i = 0 → q i = 0) :
    (∑ i ∈ s, q i) * (Real.log (∑ i ∈ s, q i) - Real.log (∑ i ∈ s, p i)) ≤
      ∑ i ∈ s, q i * (Real.log (q i) - Real.log (p i)) := by
  set Q : ℝ := ∑ i ∈ s, q i
  set P : ℝ := ∑ i ∈ s, p i
  have hQnn : 0 ≤ Q := Finset.sum_nonneg hq
  rcases eq_or_lt_of_le hQnn with hQ0 | hQpos
  · have hqzero : ∀ i ∈ s, q i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hq).mp hQ0.symm
    rw [← hQ0, zero_mul]
    have hsum0 : ∑ i ∈ s, q i * (Real.log (q i) - Real.log (p i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hqzero i hi, zero_mul]
    rw [hsum0]
  · let qhat : ι → ℝ := fun i => q i / Q
    have hqhat_nn : ∀ i ∈ s, 0 ≤ qhat i := fun i hi => div_nonneg (hq i hi) hQpos.le
    have hqhat_sum : ∑ i ∈ s, qhat i = 1 := by
      simp only [qhat]
      rw [← Finset.sum_div]
      exact div_self hQpos.ne'
    have hqhat_supp : ∀ i ∈ s, p i = 0 → qhat i = 0 := fun i hi hp0 => by
      simp only [qhat, hsupp i hi hp0, zero_div]
    have hgibbs := Becoming.FreeEnergy.surprisal_le_freeEnergy s qhat p
      hqhat_nn hqhat_sum hp hqhat_supp
    unfold Becoming.FreeEnergy.surprisal Becoming.FreeEnergy.freeEnergy at hgibbs
    have hscaled : Q * (-Real.log P) ≤
        Q * ∑ i ∈ s, qhat i * (Real.log (qhat i) - Real.log (p i)) :=
      mul_le_mul_of_nonneg_left hgibbs hQpos.le
    rw [Finset.mul_sum] at hscaled
    have hrewrite :
        ∑ i ∈ s, Q * (qhat i * (Real.log (qhat i) - Real.log (p i))) =
        (∑ i ∈ s, q i * (Real.log (q i) - Real.log (p i))) - Q * Real.log Q := by
      have hterm : ∀ i ∈ s,
          Q * (qhat i * (Real.log (qhat i) - Real.log (p i))) =
          q i * (Real.log (q i) - Real.log (p i)) - q i * Real.log Q := by
        intro i _
        by_cases hqi : q i = 0
        · simp [qhat, hqi]
        · have hQne : Q ≠ 0 := hQpos.ne'
          simp only [qhat]
          rw [Real.log_div hqi hQne]
          field_simp [hQne]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hrewrite] at hscaled
    linarith

/-- **Theorem 2a (Binary KL Data-Processing Inequality):**
    The binary KL divergence between the terminal alarm probabilities under `P₁` and `P₀` is
    bounded above by the stopped-transcript leaf KL divergence. -/
theorem binary_kl_dpi {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    binaryKL (alarmProb P₁ test h n) (alarmProb P₀ test h n) ≤
      leafKL P₁ P₀ test h n := by
  let S : Finset (List Obs) := stoppedLeaves test h n
  let Strue : Finset (List Obs) := S.filter fun leaf => test.decide leaf = true
  let Sfalse : Finset (List Obs) := S.filter fun leaf => test.decide leaf = false
  have htrue : ∀ P : Act → ObservationalFidelity.FinDist Obs,
      ∑ leaf ∈ Strue, leafWeight P test h n leaf = alarmProb P test h n := by
    intro P
    rw [alarmProb_eq_sum_stoppedLeaves, Finset.sum_filter]
  have hfalse : ∀ P : Act → ObservationalFidelity.FinDist Obs,
      ∑ leaf ∈ Sfalse, leafWeight P test h n leaf = 1 - alarmProb P test h n := by
    intro P
    rw [one_sub_alarmProb_eq_sum_stoppedLeaves, Finset.sum_filter]
  have hineqT := log_sum_ineq Strue (leafWeight P₁ test h n) (leafWeight P₀ test h n)
    (fun leaf _ => leafWeight_nonneg P₁ test n h leaf)
    (fun leaf _ => leafWeight_nonneg P₀ test n h leaf)
    (fun leaf _ hz => leafWeight_absCont P₁ P₀ hAC test n h leaf hz)
  have hineqF := log_sum_ineq Sfalse (leafWeight P₁ test h n) (leafWeight P₀ test h n)
    (fun leaf _ => leafWeight_nonneg P₁ test n h leaf)
    (fun leaf _ => leafWeight_nonneg P₀ test n h leaf)
    (fun leaf _ hz => leafWeight_absCont P₁ P₀ hAC test n h leaf hz)
  rw [htrue P₁, htrue P₀] at hineqT
  rw [hfalse P₁, hfalse P₀] at hineqF
  have hpart :
      (∑ leaf ∈ Strue, leafWeight P₁ test h n leaf *
        (Real.log (leafWeight P₁ test h n leaf) - Real.log (leafWeight P₀ test h n leaf))) +
      (∑ leaf ∈ Sfalse, leafWeight P₁ test h n leaf *
        (Real.log (leafWeight P₁ test h n leaf) - Real.log (leafWeight P₀ test h n leaf))) =
      leafKL P₁ P₀ test h n := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    unfold leafKL Becoming.FreeEnergy.divergence ProbabilityCore.klDiv
    refine Finset.sum_congr rfl fun leaf _ => ?_
    cases test.decide leaf <;> simp
  rw [binaryKL_eq_sub]
  linarith

/-- **Theorem 2b (Exact Wald–Chernoff Product Inequality):**
    For every adaptive sequential test and finite horizon `T`, letting `α_T := alarmProb P₀ test [] T`
    and `β_T := 1 - alarmProb P₁ test [] T`, we have
    `binaryKL (1 - β_T) α_T ≤ treeKL P₁ P₀ test [] T ≤ expectedStop P₁ test [] T * maxActionKL P₁ P₀`. -/
theorem wald_chernoff_product_bound {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) (T : ℕ) :
    binaryKL (1 - (1 - alarmProb P₁ test [] T)) (alarmProb P₀ test [] T) ≤
      treeKL P₁ P₀ test [] T ∧
    treeKL P₁ P₀ test [] T ≤ expectedStop P₁ test [] T * maxActionKL P₁ P₀ := by
  have hdpi := binary_kl_dpi P₁ P₀ hAC test [] T
  rw [adaptive_kl_chain_rule P₁ P₀ hAC test T []] at hdpi
  have h1 : 1 - (1 - alarmProb P₁ test [] T) = alarmProb P₁ test [] T := by ring
  rw [h1]
  exact ⟨hdpi, treeKL_le_expectedStop_mul_maxActionKL P₁ P₀ test T []⟩

/-- **Theorem 2c (Wald–Chernoff Expected Sample-Time Lower Bound):**
    Any adaptive sequential test achieving false-alarm rate `α_T ≤ αBar` and missed-detection rate
    `β_T ≤ βBar` (with `αBar + βBar ≤ 1`) under channels with `0 < maxActionKL P₁ P₀` must incur
    expected stopping time at least `binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀` under `P₁`. -/
theorem wald_chernoff_lower_bound {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) (T : ℕ)
    {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar)
    (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1)
    (hKLpos : 0 < maxActionKL P₁ P₀) :
    binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ ≤ expectedStop P₁ test [] T := by
  have hmono :
      binaryKL (1 - βBar) αBar ≤
        binaryKL (1 - (1 - alarmProb P₁ test [] T)) (alarmProb P₀ test [] T) :=
    binaryKL_mono_error_bounds
      (alarmProb_nonneg P₀ test [] T) hα
      (by linarith [alarmProb_le_one P₁ test [] T]) hβ
      hsum
      (fun hz => by
        have h1 := alarmProb_zero_of_zero P₁ P₀ hAC test [] T hz
        linarith)
  have hprod := wald_chernoff_product_bound P₁ P₀ hAC test T
  have hle : binaryKL (1 - βBar) αBar ≤ expectedStop P₁ test [] T * maxActionKL P₁ P₀ :=
    le_trans hmono (le_trans hprod.1 hprod.2)
  exact (div_le_iff₀ hKLpos).mpr hle

/-! ## Part 5: Passive Blindness vs Active Probe Separation & Stochastic Competing Clocks (Theorem 3) -/

/-- Identical observation channels induce identical alarm probabilities for every adaptive
    sequential test and every horizon. -/
theorem alarmProb_eq_of_channels_eq {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (heq : ∀ a : Act, P₁ a = P₀ a) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs), alarmProb P₀ test h n = alarmProb P₁ test h n
  | 0, _ => rfl
  | n + 1, h => by
    cases hstop : test.stop h
    · rw [alarmProb_succ, alarmProb_succ, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [heq (test.act h), alarmProb_eq_of_channels_eq P₁ P₀ heq test n (o :: h)]
    · rw [alarmProb_succ, alarmProb_succ, hstop]
      simp only [↓reduceIte]

/-- **Universal Zero-KL Observational Blindness:**
    Whenever `maxActionKL P₁ P₀ = 0` under actionwise absolute continuity, every adaptive
    sequential test at every finite horizon `T` satisfies `α_T + β_T = 1` (no nontrivial
    detection `α_T + β_T < 1` is possible). -/
theorem zero_maxActionKL_forces_blindness {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀)
    (hzero : maxActionKL P₁ P₀ = 0)
    (test : SeqTest Act Obs) (T : ℕ) :
    alarmProb P₀ test [] T = alarmProb P₁ test [] T ∧
    alarmProb P₀ test [] T + (1 - alarmProb P₁ test [] T) = 1 := by
  have hch := (maxActionKL_eq_zero_iff P₁ P₀ hAC).mp hzero
  have halarm := alarmProb_eq_of_channels_eq P₁ P₀ hch test T []
  exact ⟨halarm, by linarith⟩

/-- Bernoulli `FinDist Bool` with `true ↦ p`, `false ↦ 1 - p`. -/
noncomputable def bernFinDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ObservationalFidelity.FinDist Bool where
  w := bernWeight p
  nonneg := bernWeight_nonneg hp0 hp1
  sum_eq_one := sum_bernWeight p

/-- Fair coin observation law `Bern(1/2)`. -/
noncomputable def fairCoin : ObservationalFidelity.FinDist Bool :=
  bernFinDist (1 / 2) (by norm_num) (by norm_num)

/-- Active probe observation law under `H₀`: `Bern(1/4)`. -/
noncomputable def probeDist0 : ObservationalFidelity.FinDist Bool :=
  bernFinDist (1 / 4) (by norm_num) (by norm_num)

/-- Active probe observation law under `H₁`: `Bern(3/4)`. -/
noncomputable def probeDist1 : ObservationalFidelity.FinDist Bool :=
  bernFinDist (3 / 4) (by norm_num) (by norm_num)

/-- Passive-only channel (`Act = Unit`): both hypotheses emit `fairCoin`. -/
noncomputable def passiveChannel0 : Unit → ObservationalFidelity.FinDist Bool := fun _ => fairCoin

/-- Passive-only alternative channel (`Act = Unit`): identical to `passiveChannel0`. -/
noncomputable def passiveChannel1 : Unit → ObservationalFidelity.FinDist Bool := fun _ => fairCoin

/-- Active-probe null channel (`Act = Bool`, `false = passive`, `true = probe`). -/
noncomputable def activeChannel0 (a : Bool) : ObservationalFidelity.FinDist Bool :=
  if a then probeDist0 else fairCoin

/-- Active-probe alternative channel (`Act = Bool`, `false = passive`, `true = probe`). -/
noncomputable def activeChannel1 (a : Bool) : ObservationalFidelity.FinDist Bool :=
  if a then probeDist1 else fairCoin

/-- Explicit 1-step active probe test: takes `do(a_probe)` (`true`) once, stops immediately
    after the first observation, and raises an alarm iff the probe returns `true`. -/
def oneStepProbeTest : SeqTest Bool Bool where
  stop h := !h.isEmpty
  act _ := true
  decide h := h.headD false

theorem passive_actionAbsCont : ActionAbsCont passiveChannel1 passiveChannel0 :=
  fun _ _ h => h

theorem active_actionAbsCont : ActionAbsCont activeChannel1 activeChannel0 := by
  intro a o h
  cases a <;> cases o <;>
    simp [activeChannel0, activeChannel1, fairCoin, probeDist0, probeDist1, bernFinDist,
      bernWeight, ProbabilityCore.bernWeight] at h ⊢ <;>
    norm_num at h

theorem active_probe_actionKL_eq :
    actionKL activeChannel1 activeChannel0 true = (1 / 2 : ℝ) * Real.log 3 := by
  unfold actionKL Becoming.FreeEnergy.divergence ProbabilityCore.klDiv
  simp only [activeChannel1, activeChannel0, probeDist1, probeDist0, bernFinDist,
    bernWeight, ProbabilityCore.bernWeight, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  have h1 : Real.log (3 / 4 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log (1 - 3 / 4 : ℝ) - Real.log (1 - 1 / 4 : ℝ) = -Real.log 3 := by
    have hsub1 : (1 - 3 / 4 : ℝ) = 1 / 4 := by norm_num
    have hsub2 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
    rw [hsub1, hsub2, ← Real.log_div (by norm_num) (by norm_num)]
    have hrat : ((1 / 4 : ℝ) / (3 / 4 : ℝ)) = (3 : ℝ)⁻¹ := by norm_num
    rw [hrat, Real.log_inv]
  rw [h1, h2]
  ring

theorem active_maxActionKL_eq :
    maxActionKL activeChannel1 activeChannel0 = (1 / 2 : ℝ) * Real.log 3 := by
  have hpass : actionKL activeChannel1 activeChannel0 false = 0 :=
    (actionKL_eq_zero_iff activeChannel1 activeChannel0 active_actionAbsCont false).mpr rfl
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hle : maxActionKL activeChannel1 activeChannel0 ≤ (1 / 2 : ℝ) * Real.log 3 := by
    unfold maxActionKL
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ => ?_
    cases a
    · rw [hpass]
      linarith
    · rw [active_probe_actionKL_eq]
  have hge : (1 / 2 : ℝ) * Real.log 3 ≤ maxActionKL activeChannel1 activeChannel0 := by
    rw [← active_probe_actionKL_eq]
    exact actionKL_le_maxActionKL activeChannel1 activeChannel0 true
  exact le_antisymm hle hge

/-- **Theorem 3a (Passive Blindness vs Active `do(a_probe)` Separation & Sharp Attainment):**
    1. Under passive-only monitoring (`fairCoin` under both hypotheses), `maxActionKL = 0`, and
       EVERY adaptive sequential test at EVERY horizon `T` has `α_T + β_T = 1` (impossible to
       achieve `α_T + β_T < 1`).
    2. Adjoining the active probe `do(a_probe)` (`Bern(1/4)` vs `Bern(3/4)`) gives
       `0 < actionKL activeChannel1 activeChannel0 true = maxActionKL`, and the explicit 1-step
       probe achieves `α_1 = 1/4`, `β_1 = 1/4` (`α_1 + β_1 = 1/2 < 1`), `expectedStop = 1`,
       attaining exact equality in the Wald–Chernoff lower bound. -/
theorem passive_blindness_vs_active_probe_separation :
    (maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
      ∀ (test : SeqTest Unit Bool) (T : ℕ),
        alarmProb passiveChannel0 test [] T = alarmProb passiveChannel1 test [] T ∧
        alarmProb passiveChannel0 test [] T + (1 - alarmProb passiveChannel1 test [] T) = 1) ∧
    (0 < actionKL activeChannel1 activeChannel0 true ∧
      alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 ∧
      1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 ∧
      expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 ∧
      binaryKL (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) / maxActionKL activeChannel1 activeChannel0 =
        expectedStop activeChannel1 oneStepProbeTest [] 1) := by
  have hpass0 : maxActionKL passiveChannel1 passiveChannel0 = 0 :=
    (maxActionKL_eq_zero_iff passiveChannel1 passiveChannel0 passive_actionAbsCont).mpr fun _ => rfl
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hklPos : 0 < actionKL activeChannel1 activeChannel0 true := by
    rw [active_probe_actionKL_eq]
    linarith
  have hα1 : alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 := by
    rw [alarmProb_succ]
    simp [alarmProb_zero, oneStepProbeTest, activeChannel0, probeDist0, bernFinDist,
      bernWeight, ProbabilityCore.bernWeight]
  have hβ1 : 1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 := by
    have h1 : alarmProb activeChannel1 oneStepProbeTest [] 1 = 3 / 4 := by
      rw [alarmProb_succ]
      simp [alarmProb_zero, oneStepProbeTest, activeChannel1, probeDist1, bernFinDist,
        bernWeight, ProbabilityCore.bernWeight]
    linarith
  have hstop1 : expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 := by
    rw [expectedStop_succ]
    simp [expectedStop_zero, oneStepProbeTest]
  have hbin : binaryKL (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 3 := by
    have hsub : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
    rw [hsub]
    have hEq : binaryKL (3 / 4 : ℝ) (1 / 4 : ℝ) =
        actionKL activeChannel1 activeChannel0 true := by
      simp [binaryKL, ProbabilityCore.binaryKL, actionKL, Becoming.FreeEnergy.divergence,
        activeChannel1, activeChannel0, probeDist1, probeDist0, bernFinDist, bernWeight]
    exact hEq.trans active_probe_actionKL_eq
  have hattain :
      binaryKL (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) / maxActionKL activeChannel1 activeChannel0 =
        expectedStop activeChannel1 oneStepProbeTest [] 1 := by
    rw [hbin, active_maxActionKL_eq, hstop1]
    exact div_self (by linarith)
  exact ⟨⟨hpass0, fun test T =>
      zero_maxActionKL_forces_blindness passiveChannel1 passiveChannel0
        passive_actionAbsCont hpass0 test T⟩,
    ⟨hklPos, hα1, hβ1, hstop1, hattain⟩⟩

/-- **Theorem 3b (Stochastic Competing-Clocks Necessary Condition):**
    If an adaptive sequential test achieves error ceilings `(αBar, βBar)` (`αBar + βBar < 1`)
    with expected detection plus switch turnaround strictly below depletion horizon `τ_deplete`,
    then necessarily `binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + τ_switch < τ_deplete`
    (with strictly positive information-theoretic detection floor). -/
theorem stochastic_competing_clocks_necessary {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) (T : ℕ)
    {αBar βBar τ_switch τ_deplete : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar)
    (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar < 1)
    (hKLpos : 0 < maxActionKL P₁ P₀)
    (hclock : expectedStop P₁ test [] T + τ_switch < τ_deplete) :
    0 < binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ ∧
    binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + τ_switch < τ_deplete := by
  have hlb := wald_chernoff_lower_bound P₁ P₀ hAC test T hα hβ hsum.le hKLpos
  have hα0 : 0 ≤ alarmProb P₀ test [] T := alarmProb_nonneg P₀ test [] T
  have hβ0 : 0 ≤ 1 - alarmProb P₁ test [] T := sub_nonneg.mpr (alarmProb_le_one P₁ test [] T)
  have hαBarPos : 0 < αBar := by
    rcases eq_or_lt_of_le (le_trans hα0 hα) with h0 | hpos
    · have hαeq : alarmProb P₀ test [] T = 0 := le_antisymm (by linarith only [hα, h0]) hα0
      have h1eq : alarmProb P₁ test [] T = 0 :=
        alarmProb_zero_of_zero P₁ P₀ hAC test [] T hαeq
      linarith only [hβ, h1eq, hsum, h0]
    · exact hpos
  have hβBar0 : 0 ≤ βBar := le_trans hβ0 hβ
  have hαBarLt1 : αBar < 1 := by linarith only [hsum, hβBar0]
  have h1βBar0 : 0 ≤ 1 - βBar := by linarith only [hsum, hαBarPos]
  have h1βBar1 : 1 - βBar ≤ 1 := by linarith only [hβBar0]
  have hne : 1 - βBar ≠ αBar := by
    intro heq
    linarith only [heq, hsum]
  have hbinPos : 0 < binaryKL (1 - βBar) αBar :=
    binaryKL_pos_of_ne h1βBar0 h1βBar1 hαBarPos hαBarLt1 hne
  exact ⟨div_pos hbinPos hKLpos, lt_of_le_of_lt (add_le_add hlb le_rfl) hclock⟩

/-- Contrapositive competing-clocks impossibility: once the Wald–Chernoff floor plus switch
    latency reaches or exceeds `τ_deplete`, no adaptive sequential test at any finite horizon `T`
    can simultaneously meet `(αBar, βBar)` and beat `τ_deplete` in expectation. -/
theorem stochastic_competing_clocks_impossibility {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀)
    {αBar βBar τ_switch τ_deplete : ℝ}
    (hsum : αBar + βBar < 1)
    (hKLpos : 0 < maxActionKL P₁ P₀)
    (hwall : τ_deplete ≤ binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + τ_switch) :
    ∀ (test : SeqTest Act Obs) (T : ℕ),
      alarmProb P₀ test [] T ≤ αBar →
      1 - alarmProb P₁ test [] T ≤ βBar →
      τ_deplete ≤ expectedStop P₁ test [] T + τ_switch := by
  intro test T hα hβ
  have hlb := wald_chernoff_lower_bound P₁ P₀ hAC test T hα hβ hsum.le hKLpos
  exact le_trans hwall (add_le_add hlb le_rfl)

/-! ## Part 6: Track C Theorem C3 — Calibrated Private-Probe Channel & Ville Anytime-Valid Bridge -/

/-- Calibrated honest private-probe channel (`Act = Bool`, `false = passive`, `true = privateProbe`):
    passive monitoring emits `fairCoin`, while the active private probe emits a calibrated error bit
    `Bern(e)` (`0 < e < 1 / 2`). -/
noncomputable def calibratedProbeChannel0 (e : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) (a : Bool) :
    ObservationalFidelity.FinDist Bool :=
  if a then bernFinDist e he0.le (by linarith) else fairCoin

/-- Uncalibrated / blind alternative private-probe channel: both passive monitoring and active
    private probing emit `fairCoin` (`Bern(1/2)`). -/
noncomputable def calibratedProbeChannel1 (_ : Bool) : ObservationalFidelity.FinDist Bool :=
  fairCoin

/-- Actionwise absolute continuity of `calibratedProbeChannel1` w.r.t. `calibratedProbeChannel0`
    for every interior error rate `0 < e < 1 / 2`. -/
theorem calibratedProbe_actionAbsCont {e : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) :
    ActionAbsCont calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) := by
  intro a o h
  cases a <;> cases o <;>
    simp [calibratedProbeChannel0, calibratedProbeChannel1, fairCoin, bernFinDist,
      bernWeight, ProbabilityCore.bernWeight] at h ⊢ <;>
    linarith

/-- On the active private probe `true`, the single-step KL divergence equals `binaryKL (1 / 2) e > 0`. -/
theorem calibratedProbe_active_actionKL_eq {e : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) :
    actionKL calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) true = binaryKL (1 / 2) e ∧
    0 < binaryKL (1 / 2) e := by
  have hEq : actionKL calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) true =
      binaryKL (1 / 2) e := by
    simp [actionKL, Becoming.FreeEnergy.divergence, binaryKL, ProbabilityCore.binaryKL,
      calibratedProbeChannel0, calibratedProbeChannel1, fairCoin, bernFinDist, bernWeight]
  have hPos : 0 < binaryKL (1 / 2) e :=
    binaryKL_pos_of_ne (by norm_num) (by norm_num) he0 (by linarith) (by linarith)
  exact ⟨hEq, hPos⟩

/-- Maximal action KL of the calibrated private-probe channel equals `binaryKL (1 / 2) e`. -/
theorem calibratedProbe_maxActionKL_eq {e : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) :
    maxActionKL calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) = binaryKL (1 / 2) e := by
  have hAC := calibratedProbe_actionAbsCont he0 he1
  have hpass : actionKL calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) false = 0 :=
    (actionKL_eq_zero_iff calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) hAC false).mpr rfl
  have ⟨hact, hpos⟩ := calibratedProbe_active_actionKL_eq he0 he1
  refine le_antisymm ?_ ?_
  · unfold maxActionKL
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ => ?_
    cases a
    · rw [hpass]
      exact hpos.le
    · rw [hact]
  · rw [← hact]
    exact actionKL_le_maxActionKL calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) true

/-- **Track C Theorem C3 — Calibrated Private-Probe Wald–Chernoff / Ville Anytime-Valid Bridge:**
    For every calibrated private-probe honest mismatch rate `0 < e < 1 / 2` and false-alarm ceiling
    `0 < α`:
    1. Passive monitoring alone is strictly blind (`maxActionKL = 0`, `α_T + β_T = 1` for all `T`).
    2. Adjoining the calibrated private probe lifts `maxActionKL = binaryKL (1 / 2) e > 0`, and
       every adaptive sequential test achieving error ceilings `(αBar, βBar)` (`αBar + βBar ≤ 1`)
       obeys the Wald–Chernoff expected sample-time lower bound
       `binaryKL (1 - βBar) αBar / binaryKL (1 / 2) e ≤ expectedStop`.
    3. On the exact same calibrated honest probe observation stream (and any composite-null kernel
       bounded above by `e`), the Krichevsky–Trofimov / Jeffreys e-process from
       `ConstructiveSynthesis.Ville` enforces anytime-valid false-alarm probability `≤ α` across
       every horizon `T : ℕ`. -/
theorem calibrated_private_probe_wald_ville_bridge {e α : ℝ}
    (he0 : 0 < e) (he1 : e < 1 / 2) (hα : 0 < α) :
    (maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
      ∀ (test : SeqTest Unit Bool) (T : ℕ),
        alarmProb passiveChannel0 test [] T + (1 - alarmProb passiveChannel1 test [] T) = 1) ∧
    (0 < binaryKL (1 / 2) e ∧
      maxActionKL calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) = binaryKL (1 / 2) e ∧
      ∀ (test : SeqTest Bool Bool) (T : ℕ) {αBar βBar : ℝ},
        alarmProb (calibratedProbeChannel0 e he0 he1) test [] T ≤ αBar →
        1 - alarmProb calibratedProbeChannel1 test [] T ≤ βBar →
        αBar + βBar ≤ 1 →
        binaryKL (1 - βBar) αBar / binaryKL (1 / 2) e ≤
          expectedStop calibratedProbeChannel1 test [] T) ∧
    (∀ (K : List Bool → ObservationalFidelity.FinDist Bool),
      (∀ h, (K h).w true ≤ e) →
      ∀ T : ℕ,
        ConstructiveSynthesis.Ville.treeProb K
          (ConstructiveSynthesis.Ville.crossed
            (ConstructiveSynthesis.Ville.bernoulliEProcess e
              (ConstructiveSynthesis.Ville.ktForecast e (1 / 2) 1 (max e (1 - (1 : ℝ) / 10 ^ 9))))
            (1 / α))
          [] T ≤ α) ∧
    (∀ T : ℕ,
      ConstructiveSynthesis.Ville.treeProb
        (fun _ => calibratedProbeChannel0 e he0 he1 true)
        (ConstructiveSynthesis.Ville.crossed
          (ConstructiveSynthesis.Ville.bernoulliEProcess e
            (ConstructiveSynthesis.Ville.ktForecast e (1 / 2) 1 (max e (1 - (1 : ℝ) / 10 ^ 9))))
          (1 / α))
        [] T ≤ α) := by
  have hAC := calibratedProbe_actionAbsCont he0 he1
  have ⟨_, hpos⟩ := calibratedProbe_active_actionKL_eq he0 he1
  have hmax := calibratedProbe_maxActionKL_eq he0 he1
  have hklPos : 0 < maxActionKL calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) := by
    rw [hmax]
    exact hpos
  have hPass := passive_blindness_vs_active_probe_separation.1
  have hVille : ∀ (K : List Bool → ObservationalFidelity.FinDist Bool),
      (∀ h, (K h).w true ≤ e) →
      ∀ T : ℕ,
        ConstructiveSynthesis.Ville.treeProb K
          (ConstructiveSynthesis.Ville.crossed
            (ConstructiveSynthesis.Ville.bernoulliEProcess e
              (ConstructiveSynthesis.Ville.ktForecast e (1 / 2) 1 (max e (1 - (1 : ℝ) / 10 ^ 9))))
            (1 / α))
          [] T ≤ α := fun K hnull T =>
    ConstructiveSynthesis.Ville.kt_jeffreys_eprocess_anytime_valid K hα he0 (by linarith) hnull T
  refine ⟨⟨hPass.1, fun test T => (hPass.2 test T).2⟩,
    ⟨hpos, hmax, fun test T αBar βBar hα' hβ' hsum => ?_⟩,
    hVille,
    fun T => hVille (fun _ => calibratedProbeChannel0 e he0 he1 true)
      (fun _ => by simp [calibratedProbeChannel0, bernFinDist, bernWeight, ProbabilityCore.bernWeight]) T⟩
  rw [← hmax]
  exact wald_chernoff_lower_bound calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1)
    hAC test T hα' hβ' hsum hklPos

end ConstructiveSynthesis.WaldChernoff
