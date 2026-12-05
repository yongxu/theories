import Becoming.Kernel.Modal
import ProbabilityCore.FiniteProbKrylov
import ConstructiveSynthesis.WaldChernoffDetectionWitnesses
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Bandit Blindness, Minimax `Ω(√T)` Regret, Explore-Then-Commit, & Active-Probe Separation (`StatisticalLearningBounds.BanditBlindness`)

Frontier F1 Pillar C + Wall C. Models finite discrete `T`-round adaptive Bernoulli bandits over
transcripts `Fin T → Fin K × Bool` (supporting both deterministic and randomized behavioral
policies), joined to `Becoming.Kernel.Modal`, `ProbabilityCore.FiniteProbKrylov`, and
`ConstructiveSynthesis.WaldChernoffDetectionWitnesses`.

## Main Results

1. **Discrete Adaptive Bandit Transcripts & Modal Blindness (`bandit_blindness_modal_refutation`):**
   - `BernoulliBanditEnv K`, `AdaptiveBanditPolicy K`, `transcriptProb`, `transcriptDist`,
     `expectedPulls`, `expectedRegret`, and `PolicyIndist π T`.
   - `bandit_blindness_modal_refutation`: instantiates `Becoming.Kernel.Modal.agree_refutes_closed_cert`
     on `PolicyIndist π T`, proving no `PolicyIndist`-closed certificate can be both sound and
     complete across environments agreeing on all arms pulled by `π`.

2. **Finite Pinsker, Adaptive KL Chain Rule, Wald–Chernoff Join, & Minimax `Ω(√T)` Lower Bound:**
   - `binary_pinsker`: `2 * (p - q)^2 ≤ ProbabilityCore.binaryKL p q`.
   - `finite_pinsker`: `2 * (tvDist P Q)^2 ≤ klDiv Finset.univ P.w Q.w` (via `WaldChernoff.log_sum_ineq`).
   - `detBandit_event_wald_binary_kl_dpi`: explicit join calling `ConstructiveSynthesis.WaldChernoff.binary_kl_dpi`
     on deterministic 2-arm bandit policies viewed as `SeqTest (Fin 2) Bool`.
   - `transcript_kl_chain_rule`: exact adaptive KL decomposition
     `klDiv Finset.univ (transcriptProb π E₁ T) (transcriptProb π E₂ T) =
       ∑ a, expectedPulls π E₁ T a * binaryKL (E₁.mean a) (E₂.mean a)`.
   - `bandit_minimax_regret_lower_bound`: for every `4 ≤ T` and EVERY `AdaptiveBanditPolicy 2` `π`,
     there exists `E : BernoulliBanditEnv 2` with `(1 / 32 : ℝ) * Real.sqrt T ≤ expectedRegret π E T`.

3. **Explore-Then-Commit Upper Bound (`etc_expected_regret_le`):**
   - For `1 ≤ n`, `2 * n ≤ T`, and any 2-arm Bernoulli environment `E` with arm gap
     `Δ = |E.mean 0 - E.mean 1| > 0`,
     `expectedRegret (etcPolicy n) E T ≤ n * Δ + (T - 2 * n) * Δ * Real.exp (-(n : ℝ) * Δ^2)`.

4. **Active-Probe Widening Separation & Wall C:**
   - `active_probe_widening_separation`: genuine invocation of `Becoming.Kernel.Modal.widening_refines_separates`
     separating `(1/2, 1)` from `(1/2, 0)` when widening from arm-0-locked play to active arm-1 probing.
   - `locked_arm0_policy_blind_and_linear_regret` (Wall C): arm-0-locked policy has identical
     transcript law on `(1/2, 0)` and `(1/2, 1)`, regret `0` on `(1/2, 0)`, and linear regret `T / 2`
     on `(1/2, 1)`.
-/

namespace StatisticalLearningBounds.BanditBlindness

open scoped BigOperators
open Classical

/-! ## 1. Discrete Finite-Horizon Adaptive Bandit Transcripts -/

/-- Stationary `K`-arm Bernoulli bandit environment with arm means in `[0, 1]`. -/
structure BernoulliBanditEnv (K : ℕ) where
  mean : Fin K → ℝ
  nonneg : ∀ a : Fin K, 0 ≤ mean a
  le_one : ∀ a : Fin K, mean a ≤ 1

/-- Causal randomized (behavioral) adaptive bandit policy specifying an arm distribution at each
round `t` given the `t`-round history `Fin t → Fin K × Bool`. Deterministic policies are embedded
via `detPolicy`. -/
structure AdaptiveBanditPolicy (K : ℕ) where
  prob : (t : ℕ) → (Fin t → Fin K × Bool) → Fin K → ℝ
  nonneg : ∀ t h a, 0 ≤ prob t h a
  sum_eq_one : ∀ t h, ∑ a : Fin K, prob t h a = 1

/-- Embed any deterministic causal policy into `AdaptiveBanditPolicy K`. -/
noncomputable def detPolicy {K : ℕ}
    (choose : (t : ℕ) → (Fin t → Fin K × Bool) → Fin K) : AdaptiveBanditPolicy K where
  prob t h a := if a = choose t h then 1 else 0
  nonneg t h a := by split_ifs <;> norm_num
  sum_eq_one t h := by simp

/-- Bernoulli reward probability `P(R = r | A = a)` under environment `E`. -/
def armRewardWeight {K : ℕ} (E : BernoulliBanditEnv K) (a : Fin K) (r : Bool) : ℝ :=
  ProbabilityCore.bernWeight (E.mean a) r

theorem armRewardWeight_nonneg {K : ℕ} (E : BernoulliBanditEnv K) (a : Fin K) (r : Bool) :
    0 ≤ armRewardWeight E a r :=
  ProbabilityCore.bernWeight_nonneg (E.nonneg a) (E.le_one a) r

theorem sum_armRewardWeight {K : ℕ} (E : BernoulliBanditEnv K) (a : Fin K) :
    ∑ r : Bool, armRewardWeight E a r = 1 :=
  ProbabilityCore.sum_bernWeight (E.mean a)

/-- Prefix of a `T`-round transcript strictly before round `t : Fin T`. -/
def prefixOf {K T : ℕ} (τ : Fin T → Fin K × Bool) (t : Fin T) : Fin t.val → Fin K × Bool :=
  fun j => τ ⟨j.val, lt_trans j.isLt t.isLt⟩

/-- Equivalence decomposing a `(T + 1)`-round transcript into its `T`-round prefix and last step. -/
def snocEquiv (α : Type*) (T : ℕ) : ((Fin T → α) × α) ≃ (Fin (T + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun τ := (Fin.init τ, τ (Fin.last T))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv τ := Fin.snoc_init_self τ

@[simp] theorem snocEquiv_apply (α : Type*) (T : ℕ) (p : (Fin T → α) × α) :
    snocEquiv α T p = Fin.snoc p.1 p.2 := rfl

theorem prefixOf_snoc_castSucc {K T : ℕ} (h : Fin T → Fin K × Bool) (x : Fin K × Bool)
    (t : Fin T) :
    prefixOf (Fin.snoc h x) t.castSucc = prefixOf h t := by
  funext j
  dsimp only [prefixOf]
  have hj : (⟨j.val, lt_trans j.isLt t.castSucc.isLt⟩ : Fin (T + 1)) =
      Fin.castSucc ⟨j.val, lt_trans j.isLt t.isLt⟩ := rfl
  rw [hj, Fin.snoc_castSucc]

theorem prefixOf_snoc_last {K T : ℕ} (h : Fin T → Fin K × Bool) (x : Fin K × Bool) :
    prefixOf (Fin.snoc h x) (Fin.last T) = h := by
  funext j
  dsimp only [prefixOf]
  let j' : Fin T := ⟨j.val, j.isLt⟩
  have hj : (⟨j.val, lt_trans j.isLt (Fin.last T).isLt⟩ : Fin (T + 1)) = j'.castSucc := rfl
  rw [hj, Fin.snoc_castSucc]
  rfl

/-- Exact probability of a `T`-round transcript `τ : Fin T → Fin K × Bool` under policy `π` and
environment `E`. -/
noncomputable def transcriptProb {K : ℕ} (π : AdaptiveBanditPolicy K)
    (E : BernoulliBanditEnv K) (T : ℕ) (τ : Fin T → Fin K × Bool) : ℝ :=
  ∏ t : Fin T, π.prob t.val (prefixOf τ t) (τ t).1 * armRewardWeight E (τ t).1 (τ t).2

theorem transcriptProb_zero {K : ℕ} (π : AdaptiveBanditPolicy K) (E : BernoulliBanditEnv K)
    (τ : Fin 0 → Fin K × Bool) :
    transcriptProb π E 0 τ = 1 := by
  simp [transcriptProb]

theorem transcriptProb_snoc {K : ℕ} (π : AdaptiveBanditPolicy K) (E : BernoulliBanditEnv K)
    {T : ℕ} (h : Fin T → Fin K × Bool) (a : Fin K) (r : Bool) :
    transcriptProb π E (T + 1) (Fin.snoc h (a, r)) =
      transcriptProb π E T h * (π.prob T h a * armRewardWeight E a r) := by
  unfold transcriptProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [prefixOf_snoc_castSucc, Fin.snoc_castSucc]
    rfl
  · rw [prefixOf_snoc_last, Fin.snoc_last]
    rfl

theorem transcriptProb_nonneg {K : ℕ} (π : AdaptiveBanditPolicy K) (E : BernoulliBanditEnv K)
    (T : ℕ) (τ : Fin T → Fin K × Bool) :
    0 ≤ transcriptProb π E T τ :=
  Finset.prod_nonneg fun t _ =>
    mul_nonneg (π.nonneg t.val (prefixOf τ t) (τ t).1) (armRewardWeight_nonneg E (τ t).1 (τ t).2)

theorem sum_transcriptProb_eq_one {K : ℕ} (π : AdaptiveBanditPolicy K) (E : BernoulliBanditEnv K) :
    ∀ T : ℕ, ∑ τ : Fin T → Fin K × Bool, transcriptProb π E T τ = 1
  | 0 => by
      simp [transcriptProb]
  | T + 1 => by
      rw [← (snocEquiv (Fin K × Bool) T).sum_comp, Fintype.sum_prod_type]
      have hInner : ∀ h : Fin T → Fin K × Bool,
          ∑ x : Fin K × Bool, transcriptProb π E (T + 1) (snocEquiv (Fin K × Bool) T (h, x)) =
            transcriptProb π E T h := by
        intro h
        rw [Fintype.sum_prod_type]
        simp only [snocEquiv_apply]
        calc ∑ a : Fin K, ∑ r : Bool, transcriptProb π E (T + 1) (Fin.snoc h (a, r))
            = ∑ a : Fin K, ∑ r : Bool,
                transcriptProb π E T h * (π.prob T h a * armRewardWeight E a r) :=
                Finset.sum_congr rfl fun a _ =>
                  Finset.sum_congr rfl fun r _ => transcriptProb_snoc π E h a r
          _ = transcriptProb π E T h *
                ∑ a : Fin K, π.prob T h a * ∑ r : Bool, armRewardWeight E a r := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
          _ = transcriptProb π E T h := by
                simp only [sum_armRewardWeight, mul_one, π.sum_eq_one T h]
      rw [Finset.sum_congr rfl fun h _ => hInner h]
      exact sum_transcriptProb_eq_one π E T

/-- Finite probability distribution on `T`-round transcripts. -/
noncomputable def transcriptDist {K : ℕ} (π : AdaptiveBanditPolicy K)
    (E : BernoulliBanditEnv K) (T : ℕ) : ProbabilityCore.FinDist (Fin T → Fin K × Bool) where
  w := transcriptProb π E T
  nonneg := transcriptProb_nonneg π E T
  sum_eq_one := sum_transcriptProb_eq_one π E T

/-- Number of pulls of arm `a` along transcript `τ`. -/
noncomputable def pullCount {K T : ℕ} (a : Fin K) (τ : Fin T → Fin K × Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin T => (τ t).1 = a).card

theorem pullCount_le {K T : ℕ} (a : Fin K) (τ : Fin T → Fin K × Bool) :
    pullCount a τ ≤ T := by
  unfold pullCount
  calc (Finset.univ.filter fun t : Fin T => (τ t).1 = a).card
      ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_filter_le _ _
    _ = T := by simp

theorem pullCount_snoc {K T : ℕ} (a : Fin K) (h : Fin T → Fin K × Bool) (b : Fin K) (r : Bool) :
    (pullCount a (Fin.snoc h (b, r)) : ℝ) =
      (pullCount a h : ℝ) + (if b = a then (1 : ℝ) else 0) := by
  have hNat : pullCount a (Fin.snoc h (b, r)) = pullCount a h + (if b = a then 1 else 0) := by
    unfold pullCount
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fin.snoc_castSucc]
    · rw [Fin.snoc_last]
  exact_mod_cast hNat

theorem sum_pullCount_two {T : ℕ} (τ : Fin T → Fin 2 × Bool) :
    (pullCount (0 : Fin 2) τ : ℝ) + (pullCount (1 : Fin 2) τ : ℝ) = (T : ℝ) := by
  have hNat : pullCount (0 : Fin 2) τ + pullCount (1 : Fin 2) τ = T := by
    unfold pullCount
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ t : Fin T, ((if (τ t).1 = 0 then 1 else 0) + (if (τ t).1 = 1 then 1 else 0))
        = ∑ _t : Fin T, (1 : ℕ) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          generalize (τ t).1 = a
          fin_cases a <;> simp
      _ = T := by simp
  exact_mod_cast hNat

/-- Expected number of pulls of arm `a` over `T` rounds. -/
noncomputable def expectedPulls {K : ℕ} (π : AdaptiveBanditPolicy K)
    (E : BernoulliBanditEnv K) (T : ℕ) (a : Fin K) : ℝ :=
  ∑ τ : Fin T → Fin K × Bool, transcriptProb π E T τ * (pullCount a τ : ℝ)

theorem expectedPulls_nonneg {K : ℕ} (π : AdaptiveBanditPolicy K) (E : BernoulliBanditEnv K)
    (T : ℕ) (a : Fin K) :
    0 ≤ expectedPulls π E T a :=
  Finset.sum_nonneg fun τ _ =>
    mul_nonneg (transcriptProb_nonneg π E T τ) (Nat.cast_nonneg _)

theorem expectedPulls_le {K : ℕ} (π : AdaptiveBanditPolicy K) (E : BernoulliBanditEnv K)
    (T : ℕ) (a : Fin K) :
    expectedPulls π E T a ≤ (T : ℝ) := by
  unfold expectedPulls
  calc ∑ τ : Fin T → Fin K × Bool, transcriptProb π E T τ * (pullCount a τ : ℝ)
      ≤ ∑ τ : Fin T → Fin K × Bool, transcriptProb π E T τ * (T : ℝ) :=
        Finset.sum_le_sum fun τ _ =>
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pullCount_le a τ))
            (transcriptProb_nonneg π E T τ)
    _ = (∑ τ : Fin T → Fin K × Bool, transcriptProb π E T τ) * (T : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (T : ℝ) := by rw [sum_transcriptProb_eq_one, one_mul]

theorem expectedPulls_succ {K : ℕ} (π : AdaptiveBanditPolicy K) (E : BernoulliBanditEnv K)
    (T : ℕ) (a : Fin K) :
    expectedPulls π E (T + 1) a =
      expectedPulls π E T a + ∑ h : Fin T → Fin K × Bool, transcriptProb π E T h * π.prob T h a := by
  unfold expectedPulls
  rw [← (snocEquiv (Fin K × Bool) T).sum_comp, Fintype.sum_prod_type]
  have hStep : ∀ h : Fin T → Fin K × Bool,
      ∑ x : Fin K × Bool,
        transcriptProb π E (T + 1) (snocEquiv (Fin K × Bool) T (h, x)) *
          (pullCount a (snocEquiv (Fin K × Bool) T (h, x)) : ℝ) =
      transcriptProb π E T h * (pullCount a h : ℝ) +
        transcriptProb π E T h * π.prob T h a := by
    intro h
    rw [Fintype.sum_prod_type]
    simp only [snocEquiv_apply]
    have hRewrite : ∀ b : Fin K, ∀ r : Bool,
        transcriptProb π E (T + 1) (Fin.snoc h (b, r)) * (pullCount a (Fin.snoc h (b, r)) : ℝ) =
        (transcriptProb π E T h * (pullCount a h : ℝ)) * (π.prob T h b * armRewardWeight E b r) +
          (transcriptProb π E T h * (if b = a then π.prob T h b else 0)) * armRewardWeight E b r := by
      intro b r
      rw [transcriptProb_snoc, pullCount_snoc]
      split_ifs <;> ring
    calc ∑ b : Fin K, ∑ r : Bool,
            transcriptProb π E (T + 1) (Fin.snoc h (b, r)) *
              (pullCount a (Fin.snoc h (b, r)) : ℝ)
        = ∑ b : Fin K, ∑ r : Bool,
            ((transcriptProb π E T h * (pullCount a h : ℝ)) * (π.prob T h b * armRewardWeight E b r) +
              (transcriptProb π E T h * (if b = a then π.prob T h b else 0)) *
                armRewardWeight E b r) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => hRewrite b r
      _ = (∑ b : Fin K, ∑ r : Bool,
            (transcriptProb π E T h * (pullCount a h : ℝ)) * (π.prob T h b * armRewardWeight E b r)) +
          (∑ b : Fin K, ∑ r : Bool,
            (transcriptProb π E T h * (if b = a then π.prob T h b else 0)) *
              armRewardWeight E b r) := by
          simp_rw [Finset.sum_add_distrib]
      _ = transcriptProb π E T h * (pullCount a h : ℝ) +
          transcriptProb π E T h * π.prob T h a := by
          congr 1
          · have h1 : ∀ b : Fin K,
                ∑ r : Bool, (transcriptProb π E T h * (pullCount a h : ℝ)) *
                  (π.prob T h b * armRewardWeight E b r) =
                (transcriptProb π E T h * (pullCount a h : ℝ)) * π.prob T h b := by
              intro b
              calc ∑ r : Bool, (transcriptProb π E T h * (pullCount a h : ℝ)) *
                      (π.prob T h b * armRewardWeight E b r)
                  = ((transcriptProb π E T h * (pullCount a h : ℝ)) * π.prob T h b) *
                      ∑ r : Bool, armRewardWeight E b r := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun r _ => by ring
                _ = (transcriptProb π E T h * (pullCount a h : ℝ)) * π.prob T h b := by
                    rw [sum_armRewardWeight, mul_one]
            rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.mul_sum, π.sum_eq_one T h, mul_one]
          · have h2 : ∀ b : Fin K,
                ∑ r : Bool, (transcriptProb π E T h * (if b = a then π.prob T h b else 0)) *
                  armRewardWeight E b r =
                transcriptProb π E T h * (if b = a then π.prob T h b else 0) := by
              intro b
              rw [← Finset.mul_sum, sum_armRewardWeight, mul_one]
            rw [Finset.sum_congr rfl fun b _ => h2 b, ← Finset.mul_sum]
            simp
  rw [Finset.sum_congr rfl fun h _ => hStep h, Finset.sum_add_distrib]

theorem sum_expectedPulls_two (π : AdaptiveBanditPolicy 2) (E : BernoulliBanditEnv 2) (T : ℕ) :
    expectedPulls π E T 0 + expectedPulls π E T 1 = (T : ℝ) := by
  unfold expectedPulls
  rw [← Finset.sum_add_distrib]
  calc ∑ τ : Fin T → Fin 2 × Bool,
          (transcriptProb π E T τ * (pullCount 0 τ : ℝ) +
            transcriptProb π E T τ * (pullCount 1 τ : ℝ))
      = ∑ τ : Fin T → Fin 2 × Bool, transcriptProb π E T τ * (T : ℝ) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← mul_add, sum_pullCount_two]
    _ = (∑ τ : Fin T → Fin 2 × Bool, transcriptProb π E T τ) * (T : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (T : ℝ) := by rw [sum_transcriptProb_eq_one, one_mul]

/-- Optimal arm mean for a 2-arm Bernoulli environment. -/
noncomputable def bestMean (E : BernoulliBanditEnv 2) : ℝ :=
  max (E.mean 0) (E.mean 1)

/-- Suboptimality gap `max_b μ_b - μ_a` for arm `a`. -/
noncomputable def armGap (E : BernoulliBanditEnv 2) (a : Fin 2) : ℝ :=
  bestMean E - E.mean a

/-- Exact expected pseudo-regret `∑ a, Δ_a * E[N_a(T)]` over `T` rounds. -/
noncomputable def expectedRegret (π : AdaptiveBanditPolicy 2) (E : BernoulliBanditEnv 2)
    (T : ℕ) : ℝ :=
  ∑ a : Fin 2, armGap E a * expectedPulls π E T a

/-! ## 2. Modal Blindness Refutation (`bandit_blindness_modal_refutation`) -/

/-- Two environments are policy-indistinguishable at horizon `T` if they induce the identical
transcript distribution under `π`. -/
def PolicyIndist {K : ℕ} (π : AdaptiveBanditPolicy K) (T : ℕ)
    (E₁ E₂ : BernoulliBanditEnv K) : Prop :=
  ∀ τ : Fin T → Fin K × Bool, transcriptProb π E₁ T τ = transcriptProb π E₂ T τ

/-- If two environments share identical arm means on every arm given positive probability by `π`,
then `PolicyIndist π T E₁ E₂` holds. -/
theorem policyIndist_of_pulled_means_eq {K : ℕ} (π : AdaptiveBanditPolicy K) (T : ℕ)
    {E₁ E₂ : BernoulliBanditEnv K}
    (hAgree : ∀ (t : ℕ) (h : Fin t → Fin K × Bool) (a : Fin K),
      π.prob t h a ≠ 0 → E₁.mean a = E₂.mean a) :
    PolicyIndist π T E₁ E₂ := by
  intro τ
  unfold transcriptProb
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases hp : π.prob t.val (prefixOf τ t) (τ t).1 = 0
  · simp [hp]
  · rw [armRewardWeight, armRewardWeight, hAgree t.val (prefixOf τ t) (τ t).1 hp]

/-- **Modal Bandit Blindness Refutation (`bandit_blindness_modal_refutation`):**
Direct instantiation of `Becoming.Kernel.Modal.agree_refutes_closed_cert` on `PolicyIndist π T`:
whenever `E₁, E₂` induce identical transcript laws under `π` while `PropE E₁ ∧ ¬ PropE E₂`, no
`PolicyIndist π T`-closed certificate `cert` can be both complete and sound. -/
theorem bandit_blindness_modal_refutation {K : ℕ} (π : AdaptiveBanditPolicy K) (T : ℕ)
    {PropE : BernoulliBanditEnv K → Prop} {E₁ E₂ : BernoulliBanditEnv K}
    (hIndist : PolicyIndist π T E₁ E₂) (hYes : PropE E₁) (hNo : ¬ PropE E₂)
    (cert : BernoulliBanditEnv K → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed (PolicyIndist π T) cert) :
    ((∀ E, cert E → PropE E) → ¬ cert E₁) ∧
    ((∀ E, PropE E → cert E) → cert E₂) ∧
    ¬ ((∀ E, PropE E → cert E) ∧ (∀ E, cert E → PropE E)) :=
  Becoming.Kernel.Modal.agree_refutes_closed_cert hIndist hYes hNo cert hClosed

/-! ## 3. Finite Pinsker, Adaptive KL Chain Rule, Wald–Chernoff Join, & Minimax `Ω(√T)` Bound -/

/-- **Binary Pinsker Inequality (`binary_pinsker`):**
For `p, q ∈ [0, 1]` with support continuity (`q = 0 → p = 0`, `q = 1 → p = 1`),
`2 * (p - q)^2 ≤ ProbabilityCore.binaryKL p q`. -/
theorem binary_pinsker {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    2 * (p - q) ^ 2 ≤ ProbabilityCore.binaryKL p q := by
  rcases eq_or_lt_of_le hq0 with rfl | hqPos
  · rw [h0 rfl, ProbabilityCore.binaryKL_eq_sub]
    norm_num
  · rcases eq_or_lt_of_le hq1 with rfl | hqLt1
    · rw [h1 rfl, ProbabilityCore.binaryKL_eq_sub]
      norm_num
    · have h1qPos : 0 < 1 - q := by linarith
      let f : ℝ → ℝ := fun x =>
        x * Real.log x - x * Real.log q +
          (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - q) - 2 * (x - q) ^ 2
      let df : ℝ → ℝ := fun x =>
        Real.log x - Real.log q - Real.log (1 - x) + Real.log (1 - q) - 4 * (x - q)
      have hfCont : Continuous f := by
        have h1c : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
        have h2c : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
          Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
        have h3c : Continuous (fun x : ℝ => x * Real.log q) := continuous_id.mul continuous_const
        have h4c : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - q)) :=
          (continuous_const.sub continuous_id).mul continuous_const
        have h5c : Continuous (fun x : ℝ => 2 * (x - q) ^ 2) :=
          continuous_const.mul ((continuous_id.sub continuous_const).pow 2)
        exact (((h1c.sub h3c).add h2c).sub h4c).sub h5c
      have hfDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (df x) x := by
        intro x hx
        have hxPos : 0 < x := hx.1
        have h1xPos : 0 < 1 - x := by linarith [hx.2]
        have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
          (hasDerivAt_id x).mul (Real.hasDerivAt_log hxPos.ne')
        have hd2 : HasDerivAt (fun t : ℝ => t * Real.log q) (1 * Real.log q) x :=
          (hasDerivAt_id x).mul_const (Real.log q)
        have hsub1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        have hd3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
            ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x))) x :=
          hsub1.mul (hsub1.log h1xPos.ne')
        have hd4 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - q))
            ((-1) * Real.log (1 - q)) x :=
          hsub1.mul_const (Real.log (1 - q))
        have hd5 : HasDerivAt (fun t : ℝ => 2 * (t - q) ^ 2)
            (2 * (2 * (x - q) ^ (2 - 1) * 1)) x := by
          have hpow := ((hasDerivAt_id x).sub_const q).pow 2
          exact hpow.const_mul 2
        have htot := (((hd1.sub hd2).add hd3).sub hd4).sub hd5
        convert htot using 1
        dsimp only [df]
        field_simp [hxPos.ne', h1xPos.ne']
        ring
      have hdfDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt df (x⁻¹ + (1 - x)⁻¹ - 4) x := by
        intro x hx
        have hxPos : 0 < x := hx.1
        have h1xPos : 0 < 1 - x := by linarith [hx.2]
        have hsub1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        have hd1 : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x := Real.hasDerivAt_log hxPos.ne'
        have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x :=
          hsub1.log h1xPos.ne'
        have hd3 : HasDerivAt (fun t : ℝ => 4 * (t - q)) (4 * 1) x :=
          ((hasDerivAt_id x).sub_const q).const_mul 4
        have htot := (((hd1.sub (hasDerivAt_const x (Real.log q))).sub hd2).add
          (hasDerivAt_const x (Real.log (1 - q)))).sub hd3
        convert htot using 1
        field_simp [hxPos.ne', h1xPos.ne']
        ring
      have hdfMono : MonotoneOn df (Set.Ioo (0 : ℝ) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
        · exact fun x hx => (hdfDeriv x hx).continuousAt.continuousWithinAt
        · rw [isOpen_Ioo.interior_eq]
          exact fun x hx => (hdfDeriv x hx).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [isOpen_Ioo.interior_eq] at hx
          rw [(hdfDeriv x hx).deriv]
          have hxPos : 0 < x := hx.1
          have h1xPos : 0 < 1 - x := by linarith [hx.2]
          have hIdent : x⁻¹ + (1 - x)⁻¹ - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
            field_simp [hxPos.ne', h1xPos.ne']
            ring
          rw [hIdent]
          exact div_nonneg (sq_nonneg _) (mul_pos hxPos h1xPos).le
      have hdfq : df q = 0 := by
        dsimp only [df]
        ring
      have hfq : f q = 0 := by
        dsimp only [f]
        ring
      have hfNonneg : 0 ≤ f p := by
        rcases le_total p q with hpq | hqp
        · have hfAnti : AntitoneOn f (Set.Icc 0 q) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc 0 q) hfCont.continuousOn ?_ ?_
            · rw [interior_Icc]
              exact fun x hx => (hfDeriv x ⟨hx.1, lt_trans hx.2 hqLt1⟩).differentiableAt.differentiableWithinAt
            · intro x hx
              rw [interior_Icc] at hx
              have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hqLt1⟩
              rw [(hfDeriv x hxIoo).deriv, ← hdfq]
              exact hdfMono hxIoo ⟨hqPos, hqLt1⟩ hx.2.le
          rw [← hfq]
          exact hfAnti ⟨hp0, hpq⟩ ⟨hqPos.le, le_rfl⟩ hpq
        · have hfMono : MonotoneOn f (Set.Icc q 1) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc q 1) hfCont.continuousOn ?_ ?_
            · rw [interior_Icc]
              exact fun x hx => (hfDeriv x ⟨lt_trans hqPos hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
            · intro x hx
              rw [interior_Icc] at hx
              have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hqPos hx.1, hx.2⟩
              rw [(hfDeriv x hxIoo).deriv, ← hdfq]
              exact hdfMono ⟨hqPos, hqLt1⟩ hxIoo hx.1.le
          rw [← hfq]
          exact hfMono ⟨le_rfl, hqLt1.le⟩ ⟨hqp, hp1⟩ hqp
      have hfEq : f p = ProbabilityCore.binaryKL p q - 2 * (p - q) ^ 2 := by
        rw [ProbabilityCore.binaryKL_eq_sub]
        dsimp only [f]
        ring
      linarith

/-- **Finite Pinsker Inequality (`finite_pinsker`):**
Derived from `ConstructiveSynthesis.WaldChernoff.log_sum_ineq` + `binary_pinsker`:
`2 * (tvDist P Q)^2 ≤ klDiv Finset.univ P.w Q.w`. -/
theorem finite_pinsker {Ω : Type*} [Fintype Ω]
    (P Q : ProbabilityCore.FinDist Ω) (hAC : ∀ ω : Ω, Q.w ω = 0 → P.w ω = 0) :
    2 * (ProbabilityCore.tvDist P Q) ^ 2 ≤ ProbabilityCore.klDiv Finset.univ P.w Q.w := by
  let A : Finset Ω := Finset.univ.filter fun ω => Q.w ω ≤ P.w ω
  let Ac : Finset Ω := Finset.univ.filter fun ω => ¬ Q.w ω ≤ P.w ω
  let p : ℝ := ∑ ω ∈ A, P.w ω
  let q : ℝ := ∑ ω ∈ A, Q.w ω
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun ω _ => P.nonneg ω
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun ω _ => Q.nonneg ω
  have hp1 : p ≤ 1 := by
    calc p ≤ ∑ ω ∈ Finset.univ, P.w ω :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => P.nonneg ω
      _ = 1 := P.sum_eq_one
  have hq1 : q ≤ 1 := by
    calc q ≤ ∑ ω ∈ Finset.univ, Q.w ω :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => Q.nonneg ω
      _ = 1 := Q.sum_eq_one
  have hpCompl : ∑ ω ∈ Ac, P.w ω = 1 - p := by
    have hPart : (∑ ω ∈ A, P.w ω) + (∑ ω ∈ Ac, P.w ω) = ∑ ω : Ω, P.w ω :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Q.w ω ≤ P.w ω) P.w
    linarith [P.sum_eq_one]
  have hqCompl : ∑ ω ∈ Ac, Q.w ω = 1 - q := by
    have hPart : (∑ ω ∈ A, Q.w ω) + (∑ ω ∈ Ac, Q.w ω) = ∑ ω : Ω, Q.w ω :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Q.w ω ≤ P.w ω) Q.w
    linarith [Q.sum_eq_one]
  have hTvEq : ProbabilityCore.tvDist P Q = p - q := by
    unfold ProbabilityCore.tvDist FiniteProb.tvDist
    have hSplitAbs : ∑ ω : Ω, |P.w ω - Q.w ω| =
        (∑ ω ∈ A, |P.w ω - Q.w ω|) + (∑ ω ∈ Ac, |P.w ω - Q.w ω|) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Q.w ω ≤ P.w ω)
        (fun ω => |P.w ω - Q.w ω|)).symm
    have hA : ∑ ω ∈ A, |P.w ω - Q.w ω| = p - q := by
      calc ∑ ω ∈ A, |P.w ω - Q.w ω|
          = ∑ ω ∈ A, (P.w ω - Q.w ω) := Finset.sum_congr rfl fun ω hω =>
              abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hω).2)
        _ = p - q := Finset.sum_sub_distrib _ _
    have hAc : ∑ ω ∈ Ac, |P.w ω - Q.w ω| = p - q := by
      calc ∑ ω ∈ Ac, |P.w ω - Q.w ω|
          = ∑ ω ∈ Ac, (Q.w ω - P.w ω) := Finset.sum_congr rfl fun ω hω => by
              have hlt : P.w ω < Q.w ω := lt_of_not_ge (Finset.mem_filter.mp hω).2
              rw [abs_of_neg (by linarith)]
              ring
        _ = (∑ ω ∈ Ac, Q.w ω) - (∑ ω ∈ Ac, P.w ω) := Finset.sum_sub_distrib _ _
        _ = p - q := by rw [hqCompl, hpCompl]; ring
    rw [hSplitAbs, hA, hAc]
    ring
  have h0 : q = 0 → p = 0 := by
    intro hqZero
    have hQeach : ∀ ω ∈ A, Q.w ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => Q.nonneg ω).mp hqZero
    exact Finset.sum_eq_zero fun ω hω => hAC ω (hQeach ω hω)
  have h1 : q = 1 → p = 1 := by
    intro hqOne
    have hQcZero : ∑ ω ∈ Ac, Q.w ω = 0 := by linarith
    have hQeach : ∀ ω ∈ Ac, Q.w ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => Q.nonneg ω).mp hQcZero
    have hPcZero : ∑ ω ∈ Ac, P.w ω = 0 :=
      Finset.sum_eq_zero fun ω hω => hAC ω (hQeach ω hω)
    linarith
  have hLogA := ConstructiveSynthesis.WaldChernoff.log_sum_ineq A P.w Q.w
    (fun ω _ => P.nonneg ω) (fun ω _ => Q.nonneg ω) (fun ω _ hz => hAC ω hz)
  have hLogAc := ConstructiveSynthesis.WaldChernoff.log_sum_ineq Ac P.w Q.w
    (fun ω _ => P.nonneg ω) (fun ω _ => Q.nonneg ω) (fun ω _ hz => hAC ω hz)
  rw [hpCompl, hqCompl] at hLogAc
  have hPartKL :
      (∑ ω ∈ A, P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) +
        (∑ ω ∈ Ac, P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) =
      ProbabilityCore.klDiv Finset.univ P.w Q.w :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Q.w ω ≤ P.w ω)
      (fun ω => P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω)))
  have hBinLe : ProbabilityCore.binaryKL p q ≤ ProbabilityCore.klDiv Finset.univ P.w Q.w := by
    rw [ProbabilityCore.binaryKL_eq_sub]
    dsimp only [p, q] at hLogA hLogAc ⊢
    linarith
  rw [hTvEq]
  exact le_trans (binary_pinsker hp0 hp1 hq0 hq1 h0 h1) hBinLe

/-- **Wald–Chernoff Binary KL DPI Join (`detBandit_event_wald_binary_kl_dpi`):**
Viewing any deterministic adaptive 2-arm bandit policy + horizon-`T` binary decision rule as a
`ConstructiveSynthesis.WaldChernoff.SeqTest (Fin 2) Bool`, invokes
`ConstructiveSynthesis.WaldChernoff.binary_kl_dpi` directly on the Bernoulli arm channels. -/
theorem detBandit_event_wald_binary_kl_dpi
    (E₁ E₂ : BernoulliBanditEnv 2)
    (hAC : ∀ (a : Fin 2) (r : Bool), armRewardWeight E₂ a r = 0 → armRewardWeight E₁ a r = 0)
    (actRule : List Bool → Fin 2) (decideRule : List Bool → Bool) (T : ℕ) :
    let P₁ : Fin 2 → ObservationalFidelity.FinDist Bool :=
      fun a => ConstructiveSynthesis.WaldChernoff.bernFinDist (E₁.mean a) (E₁.nonneg a) (E₁.le_one a)
    let P₂ : Fin 2 → ObservationalFidelity.FinDist Bool :=
      fun a => ConstructiveSynthesis.WaldChernoff.bernFinDist (E₂.mean a) (E₂.nonneg a) (E₂.le_one a)
    let test : ConstructiveSynthesis.WaldChernoff.SeqTest (Fin 2) Bool :=
      { stop := fun h => decide (T ≤ h.length), act := actRule, decide := decideRule }
    ConstructiveSynthesis.WaldChernoff.binaryKL
        (ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T)
        (ConstructiveSynthesis.WaldChernoff.alarmProb P₂ test [] T) ≤
      ConstructiveSynthesis.WaldChernoff.leafKL P₁ P₂ test [] T := by
  intro P₁ P₂ test
  have hAC' : ConstructiveSynthesis.WaldChernoff.ActionAbsCont P₁ P₂ := by
    intro a o ho
    exact hAC a o ho
  exact ConstructiveSynthesis.WaldChernoff.binary_kl_dpi P₁ P₂ hAC' test [] T

/-- Absolute continuity of transcript laws lifts from armwise absolute continuity. -/
theorem transcriptProb_absCont {K : ℕ} (π : AdaptiveBanditPolicy K)
    {E₁ E₂ : BernoulliBanditEnv K}
    (hAC : ∀ a r, armRewardWeight E₂ a r = 0 → armRewardWeight E₁ a r = 0)
    (T : ℕ) (τ : Fin T → Fin K × Bool)
    (hZero : transcriptProb π E₂ T τ = 0) :
    transcriptProb π E₁ T τ = 0 := by
  unfold transcriptProb at hZero ⊢
  rw [Finset.prod_eq_zero_iff] at hZero ⊢
  rcases hZero with ⟨t, ht, hterm⟩
  refine ⟨t, ht, ?_⟩
  rcases mul_eq_zero.mp hterm with hp | hr
  · rw [hp, zero_mul]
  · rw [hAC (τ t).1 (τ t).2 hr, mul_zero]

/-- **Adaptive KL Chain Rule for Bandits (`transcript_kl_chain_rule`):**
Under armwise absolute continuity, the KL divergence between `T`-round transcript distributions
equals `∑ a, expectedPulls π E₁ T a * binaryKL (E₁.mean a) (E₂.mean a)`. -/
theorem transcript_kl_chain_rule {K : ℕ} (π : AdaptiveBanditPolicy K)
    (E₁ E₂ : BernoulliBanditEnv K)
    (hAC : ∀ a r, armRewardWeight E₂ a r = 0 → armRewardWeight E₁ a r = 0) :
    ∀ T : ℕ,
      ProbabilityCore.klDiv Finset.univ (transcriptProb π E₁ T) (transcriptProb π E₂ T) =
        ∑ a : Fin K, expectedPulls π E₁ T a * ProbabilityCore.binaryKL (E₁.mean a) (E₂.mean a)
  | 0 => by
      unfold ProbabilityCore.klDiv expectedPulls pullCount
      simp [transcriptProb]
  | T + 1 => by
      have hIH := transcript_kl_chain_rule π E₁ E₂ hAC T
      unfold ProbabilityCore.klDiv
      rw [← (snocEquiv (Fin K × Bool) T).sum_comp, Fintype.sum_prod_type]
      have hTermSplit : ∀ (h : Fin T → Fin K × Bool) (a : Fin K) (r : Bool),
          let p1 := transcriptProb π E₁ T h
          let p2 := transcriptProb π E₂ T h
          let q := π.prob T h a
          let r1 := armRewardWeight E₁ a r
          let r2 := armRewardWeight E₂ a r
          (p1 * (q * r1)) * (Real.log (p1 * (q * r1)) - Real.log (p2 * (q * r2))) =
            (p1 * (Real.log p1 - Real.log p2)) * (q * r1) +
              (p1 * q) * (r1 * (Real.log r1 - Real.log r2)) := by
        intro h a r p1 p2 q r1 r2
        by_cases hp1 : p1 = 0
        · simp [hp1]
        · by_cases hq : q = 0
          · simp [hq]
          · by_cases hr1 : r1 = 0
            · simp [hr1]
            · have hp2 : p2 ≠ 0 := fun hz => hp1 (transcriptProb_absCont π hAC T h hz)
              have hr2 : r2 ≠ 0 := fun hz => hr1 (hAC a r hz)
              rw [Real.log_mul hp1 (mul_ne_zero hq hr1), Real.log_mul hq hr1,
                Real.log_mul hp2 (mul_ne_zero hq hr2), Real.log_mul hq hr2]
              ring
      have hStep : ∀ h : Fin T → Fin K × Bool,
          ∑ x : Fin K × Bool,
            transcriptProb π E₁ (T + 1) (snocEquiv (Fin K × Bool) T (h, x)) *
              (Real.log (transcriptProb π E₁ (T + 1) (snocEquiv (Fin K × Bool) T (h, x))) -
                Real.log (transcriptProb π E₂ (T + 1) (snocEquiv (Fin K × Bool) T (h, x)))) =
          transcriptProb π E₁ T h *
              (Real.log (transcriptProb π E₁ T h) - Real.log (transcriptProb π E₂ T h)) +
            ∑ a : Fin K, (transcriptProb π E₁ T h * π.prob T h a) *
              ProbabilityCore.binaryKL (E₁.mean a) (E₂.mean a) := by
        intro h
        rw [Fintype.sum_prod_type]
        simp only [snocEquiv_apply]
        have hRw : ∀ a : Fin K, ∀ r : Bool,
            transcriptProb π E₁ (T + 1) (Fin.snoc h (a, r)) *
              (Real.log (transcriptProb π E₁ (T + 1) (Fin.snoc h (a, r))) -
                Real.log (transcriptProb π E₂ (T + 1) (Fin.snoc h (a, r)))) =
            (transcriptProb π E₁ T h *
                (Real.log (transcriptProb π E₁ T h) - Real.log (transcriptProb π E₂ T h))) *
                (π.prob T h a * armRewardWeight E₁ a r) +
              (transcriptProb π E₁ T h * π.prob T h a) *
                (armRewardWeight E₁ a r *
                  (Real.log (armRewardWeight E₁ a r) - Real.log (armRewardWeight E₂ a r))) := by
          intro a r
          rw [transcriptProb_snoc, transcriptProb_snoc]
          exact hTermSplit h a r
        calc ∑ a : Fin K, ∑ r : Bool,
              transcriptProb π E₁ (T + 1) (Fin.snoc h (a, r)) *
                (Real.log (transcriptProb π E₁ (T + 1) (Fin.snoc h (a, r))) -
                  Real.log (transcriptProb π E₂ (T + 1) (Fin.snoc h (a, r))))
            = (∑ a : Fin K, ∑ r : Bool,
                (transcriptProb π E₁ T h *
                  (Real.log (transcriptProb π E₁ T h) - Real.log (transcriptProb π E₂ T h))) *
                  (π.prob T h a * armRewardWeight E₁ a r)) +
              (∑ a : Fin K, ∑ r : Bool,
                (transcriptProb π E₁ T h * π.prob T h a) *
                  (armRewardWeight E₁ a r *
                    (Real.log (armRewardWeight E₁ a r) - Real.log (armRewardWeight E₂ a r)))) := by
                simp_rw [hRw, Finset.sum_add_distrib]
          _ = transcriptProb π E₁ T h *
                (Real.log (transcriptProb π E₁ T h) - Real.log (transcriptProb π E₂ T h)) +
              ∑ a : Fin K, (transcriptProb π E₁ T h * π.prob T h a) *
                ProbabilityCore.binaryKL (E₁.mean a) (E₂.mean a) := by
                congr 1
                · have h1 : ∀ a : Fin K,
                      ∑ r : Bool, (transcriptProb π E₁ T h *
                        (Real.log (transcriptProb π E₁ T h) - Real.log (transcriptProb π E₂ T h))) *
                        (π.prob T h a * armRewardWeight E₁ a r) =
                      (transcriptProb π E₁ T h *
                        (Real.log (transcriptProb π E₁ T h) - Real.log (transcriptProb π E₂ T h))) *
                        π.prob T h a := by
                    intro a
                    calc ∑ r : Bool, (transcriptProb π E₁ T h *
                            (Real.log (transcriptProb π E₁ T h) -
                              Real.log (transcriptProb π E₂ T h))) *
                            (π.prob T h a * armRewardWeight E₁ a r)
                        = ((transcriptProb π E₁ T h *
                            (Real.log (transcriptProb π E₁ T h) -
                              Real.log (transcriptProb π E₂ T h))) * π.prob T h a) *
                            ∑ r : Bool, armRewardWeight E₁ a r := by
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun r _ => by ring
                      _ = _ := by rw [sum_armRewardWeight, mul_one]
                  rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum,
                    π.sum_eq_one T h, mul_one]
                · refine Finset.sum_congr rfl fun a _ => ?_
                  rw [← Finset.mul_sum]
                  rfl
      rw [Finset.sum_congr rfl fun h _ => hStep h, Finset.sum_add_distrib, Finset.sum_comm]
      have hKLPrev : ∑ h : Fin T → Fin K × Bool,
          transcriptProb π E₁ T h *
            (Real.log (transcriptProb π E₁ T h) - Real.log (transcriptProb π E₂ T h)) =
          ∑ a : Fin K, expectedPulls π E₁ T a * ProbabilityCore.binaryKL (E₁.mean a) (E₂.mean a) :=
        hIH
      rw [hKLPrev, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, ← add_mul, expectedPulls_succ]

/-- Quadratic upper bound on symmetric Bernoulli KL around `1/2`:
for `0 ≤ Δ ≤ 1/8`, `binaryKL (1/2 + Δ) (1/2 - Δ) ≤ 16 * Δ^2`. -/
theorem binaryKL_half_pm_le {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ8 : Δ ≤ 1 / 8) :
    ProbabilityCore.binaryKL (1 / 2 + Δ) (1 / 2 - Δ) ≤ 16 * Δ ^ 2 := by
  have hpPos : 0 < 1 / 2 + Δ := by linarith
  have hqPos : 0 < 1 / 2 - Δ := by linarith
  rw [ProbabilityCore.binaryKL_eq_sub]
  have h1 : 1 - (1 / 2 + Δ) = 1 / 2 - Δ := by ring
  have h2 : 1 - (1 / 2 - Δ) = 1 / 2 + Δ := by ring
  rw [h1, h2]
  have hCombine : (1 / 2 + Δ) * (Real.log (1 / 2 + Δ) - Real.log (1 / 2 - Δ)) +
      (1 / 2 - Δ) * (Real.log (1 / 2 - Δ) - Real.log (1 / 2 + Δ)) =
      2 * Δ * Real.log ((1 / 2 + Δ) / (1 / 2 - Δ)) := by
    rw [Real.log_div hpPos.ne' hqPos.ne']
    ring
  rw [hCombine]
  have hLogLe : Real.log ((1 / 2 + Δ) / (1 / 2 - Δ)) ≤ (1 / 2 + Δ) / (1 / 2 - Δ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hpPos hqPos)
  have hRatEq : (1 / 2 + Δ) / (1 / 2 - Δ) - 1 = 2 * Δ / (1 / 2 - Δ) := by
    rw [div_sub_one hqPos.ne']
    ring
  have hDenGe : (1 / 4 : ℝ) ≤ 1 / 2 - Δ := by linarith
  have hRatLe : 2 * Δ / (1 / 2 - Δ) ≤ 8 * Δ := by
    rw [div_le_iff₀ hqPos]
    nlinarith
  have hLogLe8 : Real.log ((1 / 2 + Δ) / (1 / 2 - Δ)) ≤ 8 * Δ := by linarith
  have hMul := mul_le_mul_of_nonneg_left hLogLe8 (by linarith : 0 ≤ 2 * Δ)
  nlinarith

/-- Expectation difference of any `[0, B]`-bounded function is bounded by `B * tvDist P Q`. -/
theorem expectation_sub_le_mul_tvDist {Ω : Type*} [Fintype Ω]
    (P Q : ProbabilityCore.FinDist Ω) (f : Ω → ℝ) {B : ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hfB : ∀ ω, f ω ≤ B) :
    (∑ ω : Ω, P.w ω * f ω) - (∑ ω : Ω, Q.w ω * f ω) ≤ B * ProbabilityCore.tvDist P Q := by
  let A : Finset Ω := Finset.univ.filter fun ω => Q.w ω ≤ P.w ω
  let Ac : Finset Ω := Finset.univ.filter fun ω => ¬ Q.w ω ≤ P.w ω
  have hTv : ProbabilityCore.tvDist P Q = ∑ ω ∈ A, (P.w ω - Q.w ω) := by
    unfold ProbabilityCore.tvDist FiniteProb.tvDist
    have hSplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Q.w ω ≤ P.w ω)
      (fun ω => |P.w ω - Q.w ω|)).symm
    have hA : ∑ ω ∈ A, |P.w ω - Q.w ω| = ∑ ω ∈ A, (P.w ω - Q.w ω) :=
      Finset.sum_congr rfl fun ω hω => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hω).2)
    have hSumZero : (∑ ω ∈ A, (P.w ω - Q.w ω)) + (∑ ω ∈ Ac, (P.w ω - Q.w ω)) = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_sub_distrib, P.sum_eq_one, Q.sum_eq_one,
        sub_self]
    have hAc : ∑ ω ∈ Ac, |P.w ω - Q.w ω| = ∑ ω ∈ A, (P.w ω - Q.w ω) := by
      have hNeg : ∑ ω ∈ Ac, |P.w ω - Q.w ω| = -(∑ ω ∈ Ac, (P.w ω - Q.w ω)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hlt : P.w ω < Q.w ω := lt_of_not_ge (Finset.mem_filter.mp hω).2
        rw [abs_of_neg (by linarith)]
      linarith
    rw [hSplit, hA, hAc]
    ring
  rw [hTv, ← Finset.sum_sub_distrib]
  have hSplit : ∑ ω : Ω, (P.w ω * f ω - Q.w ω * f ω) =
      (∑ ω ∈ A, (P.w ω - Q.w ω) * f ω) + (∑ ω ∈ Ac, (P.w ω - Q.w ω) * f ω) := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Q.w ω ≤ P.w ω)
      (fun ω => (P.w ω - Q.w ω) * f ω)).symm
    rw [← h]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hSplit]
  have hAcNonpos : ∑ ω ∈ Ac, (P.w ω - Q.w ω) * f ω ≤ 0 := by
    refine Finset.sum_nonpos fun ω hω => ?_
    have hlt : P.w ω < Q.w ω := lt_of_not_ge (Finset.mem_filter.mp hω).2
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf0 ω)
  have hALe : ∑ ω ∈ A, (P.w ω - Q.w ω) * f ω ≤ B * ∑ ω ∈ A, (P.w ω - Q.w ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    have hge : 0 ≤ P.w ω - Q.w ω := sub_nonneg.mpr (Finset.mem_filter.mp hω).2
    have := mul_le_mul_of_nonneg_left (hfB ω) hge
    linarith
  linarith

/-- **Minimax Bandit Regret Lower Bound (`bandit_minimax_regret_lower_bound`):**
For every horizon `4 ≤ T` and EVERY adaptive 2-arm bandit policy `π` (deterministic or randomized),
there exists a Bernoulli environment `E` on which `π` incurs expected regret at least
`(1 / 32) * Real.sqrt T`. -/
theorem bandit_minimax_regret_lower_bound {T : ℕ} (hT : 4 ≤ T) (π : AdaptiveBanditPolicy 2) :
    ∃ E : BernoulliBanditEnv 2, (1 / 32 : ℝ) * Real.sqrt (T : ℝ) ≤ expectedRegret π E T := by
  have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTGe4 : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hSqrtGe2 : (2 : ℝ) ≤ Real.sqrt (T : ℝ) := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt hTGe4
  have hSqrtPos : 0 < Real.sqrt (T : ℝ) := by linarith
  let Δ : ℝ := 1 / (8 * Real.sqrt (T : ℝ))
  have hΔPos : 0 < Δ := by positivity
  have hΔLe8 : Δ ≤ 1 / 8 := by
    dsimp only [Δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let Eplus : BernoulliBanditEnv 2 :=
    { mean := fun a => if a = 0 then 1 / 2 else 1 / 2 + Δ
      nonneg := fun a => by split_ifs <;> linarith
      le_one := fun a => by split_ifs <;> linarith }
  let Eminus : BernoulliBanditEnv 2 :=
    { mean := fun a => if a = 0 then 1 / 2 else 1 / 2 - Δ
      nonneg := fun a => by split_ifs <;> linarith
      le_one := fun a => by split_ifs <;> linarith }
  have hEplus0 : Eplus.mean 0 = 1 / 2 := rfl
  have hEplus1 : Eplus.mean 1 = 1 / 2 + Δ := by
    change (if (1 : Fin 2) = 0 then 1 / 2 else 1 / 2 + Δ) = 1 / 2 + Δ
    rw [if_neg (by decide)]
  have hEminus0 : Eminus.mean 0 = 1 / 2 := rfl
  have hEminus1 : Eminus.mean 1 = 1 / 2 - Δ := by
    change (if (1 : Fin 2) = 0 then 1 / 2 else 1 / 2 - Δ) = 1 / 2 - Δ
    rw [if_neg (by decide)]
  have hRegPlus : expectedRegret π Eplus T = Δ * ((T : ℝ) - expectedPulls π Eplus T 1) := by
    unfold expectedRegret armGap bestMean
    rw [Fin.sum_univ_two, hEplus0, hEplus1, max_eq_right (by linarith)]
    have hSum := sum_expectedPulls_two π Eplus T
    rw [show expectedPulls π Eplus T 0 = (T : ℝ) - expectedPulls π Eplus T 1 by linarith]
    ring
  have hRegMinus : expectedRegret π Eminus T = Δ * expectedPulls π Eminus T 1 := by
    unfold expectedRegret armGap bestMean
    rw [Fin.sum_univ_two, hEminus0, hEminus1, max_eq_left (by linarith)]
    ring
  have hAC : ∀ (a : Fin 2) (r : Bool),
      armRewardWeight Eminus a r = 0 → armRewardWeight Eplus a r = 0 := by
    intro a r hzero
    fin_cases a <;> cases r <;>
      simp [armRewardWeight, ProbabilityCore.bernWeight, Eminus] at hzero <;> linarith
  have hKL : ProbabilityCore.klDiv Finset.univ
      (transcriptProb π Eplus T) (transcriptProb π Eminus T) ≤ 1 / 4 := by
    rw [transcript_kl_chain_rule π Eplus Eminus hAC T, Fin.sum_univ_two]
    have hKL0 : ProbabilityCore.binaryKL (Eplus.mean 0) (Eminus.mean 0) = 0 := by
      simp [Eplus, Eminus, ProbabilityCore.binaryKL_eq_sub]
    have hKL1 : ProbabilityCore.binaryKL (Eplus.mean 1) (Eminus.mean 1) ≤ 16 * Δ ^ 2 := by
      simpa [Eplus, Eminus] using binaryKL_half_pm_le hΔPos.le hΔLe8
    have hPull1Le : expectedPulls π Eplus T 1 ≤ (T : ℝ) := expectedPulls_le π Eplus T 1
    have hPull1NN : 0 ≤ expectedPulls π Eplus T 1 := expectedPulls_nonneg π Eplus T 1
    have hProd : (T : ℝ) * (16 * Δ ^ 2) = 1 / 4 := by
      dsimp only [Δ]
      have hSq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTPos.le
      field_simp [hSqrtPos.ne']
      nlinarith [hSq]
    rw [hKL0, mul_zero, zero_add]
    have h1 := mul_le_mul_of_nonneg_left hKL1 hPull1NN
    have h2 := mul_le_mul_of_nonneg_right hPull1Le (by positivity : 0 ≤ 16 * Δ ^ 2)
    linarith
  have hTvLe : ProbabilityCore.tvDist (transcriptDist π Eplus T) (transcriptDist π Eminus T) ≤ 1 / 2 := by
    have hPin := finite_pinsker (transcriptDist π Eplus T) (transcriptDist π Eminus T)
      (fun τ hz => transcriptProb_absCont π hAC T τ hz)
    have hSqLe : (ProbabilityCore.tvDist (transcriptDist π Eplus T) (transcriptDist π Eminus T)) ^ 2 ≤
        (1 / 2 : ℝ) ^ 2 := by
      change 2 * (ProbabilityCore.tvDist (transcriptDist π Eplus T) (transcriptDist π Eminus T)) ^ 2 ≤
          ProbabilityCore.klDiv Finset.univ (transcriptProb π Eplus T) (transcriptProb π Eminus T) at hPin
      nlinarith
    have hNN : 0 ≤ ProbabilityCore.tvDist (transcriptDist π Eplus T) (transcriptDist π Eminus T) :=
      FiniteProb.tvDist_nonneg _ _
    nlinarith
  have hDiffLe : expectedPulls π Eplus T 1 - expectedPulls π Eminus T 1 ≤ (T : ℝ) / 2 := by
    have hExp := expectation_sub_le_mul_tvDist
      (transcriptDist π Eplus T) (transcriptDist π Eminus T)
      (fun τ => (pullCount (1 : Fin 2) τ : ℝ)) (B := (T : ℝ))
      (fun τ => Nat.cast_nonneg _) (fun τ => Nat.cast_le.mpr (pullCount_le 1 τ))
    have hMul := mul_le_mul_of_nonneg_left hTvLe hTPos.le
    change expectedPulls π Eplus T 1 - expectedPulls π Eminus T 1 ≤ _ at hExp
    linarith
  have hSumReg : (1 / 16 : ℝ) * Real.sqrt (T : ℝ) ≤
      expectedRegret π Eplus T + expectedRegret π Eminus T := by
    rw [hRegPlus, hRegMinus]
    have hTΔ : (T : ℝ) * Δ = (1 / 8 : ℝ) * Real.sqrt (T : ℝ) := by
      dsimp only [Δ]
      have hSq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTPos.le
      field_simp [hSqrtPos.ne']
      nlinarith [hSq]
    have hStep : Δ * ((T : ℝ) / 2) ≤
        Δ * ((T : ℝ) - expectedPulls π Eplus T 1) + Δ * expectedPulls π Eminus T 1 := by
      have : (T : ℝ) / 2 ≤ (T : ℝ) - expectedPulls π Eplus T 1 + expectedPulls π Eminus T 1 := by
        linarith
      nlinarith [hΔPos]
    linarith
  by_cases hCmp : expectedRegret π Eminus T ≤ expectedRegret π Eplus T
  · exact ⟨Eplus, by linarith⟩
  · exact ⟨Eminus, by linarith⟩

/-! ## 4. Explore-Then-Commit Upper Bound (`etc_expected_regret_le`) -/

/-- Elementary Bernoulli Hoeffding MGF bound: for `p ∈ [0, 1]` and all `t : ℝ`,
`p * exp(t * (1 - p)) + (1 - p) * exp(t * (-p)) ≤ exp(t^2 / 8)`. -/
theorem bernoulli_centered_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (t * (-p)) ≤ Real.exp (t ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hpPos
  · simp only [zero_mul, sub_zero, neg_zero, mul_zero, Real.exp_zero, one_mul, zero_add]
    exact Real.one_le_exp (by positivity)
  · rcases eq_or_lt_of_le hp1 with rfl | hpLt1
    · simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul, add_zero]
      exact Real.one_le_exp (by positivity)
    · have h1pPos : 0 < 1 - p := by linarith
      have hDenPos : ∀ x : ℝ, 0 < (1 - p) + p * Real.exp x := fun x => by positivity
      let φ : ℝ → ℝ := fun x => x ^ 2 / 8 + x * p - Real.log ((1 - p) + p * Real.exp x)
      let dφ : ℝ → ℝ := fun x => x / 4 + p - (p * Real.exp x) / ((1 - p) + p * Real.exp x)
      have hφDeriv : ∀ x : ℝ, HasDerivAt φ (dφ x) x := by
        intro x
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 8) ((2 * x ^ (2 - 1)) / 8) x :=
          (hasDerivAt_pow 2 x).div_const 8
        have h2 : HasDerivAt (fun u : ℝ => u * p) (1 * p) x :=
          (hasDerivAt_id x).mul_const p
        have h3 : HasDerivAt (fun u : ℝ => (1 - p) + p * Real.exp u) (p * Real.exp x) x := by
          simpa using ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
        have htot := (h1.add h2).sub (h3.log (hDenPos x).ne')
        convert htot using 1
        dsimp only [dφ]
        ring
      have hdφDeriv : ∀ x : ℝ,
          HasDerivAt dφ (1 / 4 -
            ((p * Real.exp x) * (1 - p)) / ((1 - p) + p * Real.exp x) ^ 2) x := by
        intro x
        have h1 : HasDerivAt (fun u : ℝ => u / 4 + p) (1 / 4) x := by
          simpa using ((hasDerivAt_id x).div_const 4).add_const p
        have hnum : HasDerivAt (fun u : ℝ => p * Real.exp u) (p * Real.exp x) x :=
          (Real.hasDerivAt_exp x).const_mul p
        have hden : HasDerivAt (fun u : ℝ => (1 - p) + p * Real.exp u) (p * Real.exp x) x := by
          simpa using hnum.const_add (1 - p)
        have hq := hnum.div hden (hDenPos x).ne'
        have htot := h1.sub hq
        convert htot using 1
        have hne := (hDenPos x).ne'
        field_simp [hne]
        ring
      have hdφDiff : Differentiable ℝ dφ := fun x => (hdφDeriv x).differentiableAt
      have hdφMono : MonotoneOn dφ Set.univ := by
        refine monotoneOn_of_deriv_nonneg convex_univ hdφDiff.continuous.continuousOn
          hdφDiff.differentiableOn ?_
        intro x _
        rw [(hdφDeriv x).deriv]
        let qx : ℝ := (p * Real.exp x) / ((1 - p) + p * Real.exp x)
        have hIdent : 1 / 4 - ((p * Real.exp x) * (1 - p)) / ((1 - p) + p * Real.exp x) ^ 2 =
            (qx - 1 / 2) ^ 2 := by
          dsimp only [qx]
          have hne := (hDenPos x).ne'
          field_simp [hne]
          ring
        rw [hIdent]
        exact sq_nonneg _
      have hdφ0 : dφ 0 = 0 := by
        dsimp only [dφ]
        simp
      have hφ0 : φ 0 = 0 := by
        dsimp only [φ]
        simp
      have hφDiff : Differentiable ℝ φ := fun x => (hφDeriv x).differentiableAt
      have hφNN : 0 ≤ φ t := by
        rcases le_total 0 t with ht | ht
        · have hMono : MonotoneOn φ (Set.Ici 0) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hφDiff.continuous.continuousOn
              hφDiff.differentiableOn ?_
            intro x hx
            rw [interior_Ici, Set.mem_Ioi] at hx
            rw [(hφDeriv x).deriv, ← hdφ0]
            exact hdφMono (Set.mem_univ 0) (Set.mem_univ x) hx.le
          rw [← hφ0]
          exact hMono Set.self_mem_Ici ht ht
        · have hAnti : AntitoneOn φ (Set.Iic 0) := by
            refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hφDiff.continuous.continuousOn
              hφDiff.differentiableOn ?_
            intro x hx
            rw [interior_Iic, Set.mem_Iio] at hx
            rw [(hφDeriv x).deriv, ← hdφ0]
            exact hdφMono (Set.mem_univ x) (Set.mem_univ 0) hx.le
          rw [← hφ0]
          exact hAnti ht Set.self_mem_Iic ht
      have hLHS : p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (t * (-p)) =
          Real.exp (-(t * p)) * ((1 - p) + p * Real.exp t) := by
        have h1 : Real.exp (t * (1 - p)) = Real.exp (-(t * p)) * Real.exp t := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h2 : Real.exp (t * (-p)) = Real.exp (-(t * p)) := by congr 1; ring
        rw [h1, h2]
        ring
      rw [hLHS]
      have hLogLe : Real.log ((1 - p) + p * Real.exp t) ≤ t ^ 2 / 8 + t * p := by
        dsimp only [φ] at hφNN
        linarith
      have hExpLe := Real.exp_le_exp.mpr hLogLe
      rw [Real.exp_log (hDenPos t), Real.exp_add] at hExpLe
      have hMul := mul_le_mul_of_nonneg_left hExpLe (Real.exp_pos (-(t * p))).le
      refine le_trans hMul (le_of_eq ?_)
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- Product Bernoulli weight on `n` independent coin flips with mean `p`. -/
noncomputable def bernProd (p : ℝ) {n : ℕ} (r : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, ProbabilityCore.bernWeight p (r i)

theorem bernProd_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (r : Fin n → Bool) :
    0 ≤ bernProd p r :=
  Finset.prod_nonneg fun i _ => ProbabilityCore.bernWeight_nonneg hp0 hp1 (r i)

/-- Real count of `true` outcomes in `r : Fin n → Bool`. -/
def trueCount {n : ℕ} (r : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if r i then 1 else 0

/-- Discrete paired-sample Hoeffding bound for comparing `n` independent `Bern(p₁)` vs `Bern(p₀)`
draws: if `p₁ ≤ p₀`, then `P(trueCount r₁ ≥ trueCount r₀) ≤ exp (-n * (p₀ - p₁)^2)`. -/
theorem paired_bernoulli_hoeffding {p₀ p₁ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hle : p₁ ≤ p₀) :
    ∀ n : ℕ,
      ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
        bernProd p₀ r₀ * bernProd p₁ r₁ *
          (if trueCount r₀ ≤ trueCount r₁ then (1 : ℝ) else 0) ≤
        Real.exp (-(n : ℝ) * (p₀ - p₁) ^ 2) := by
  intro n
  let Δ : ℝ := p₀ - p₁
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hle
  let t : ℝ := 2 * Δ
  have ht : 0 ≤ t := by positivity
  -- First prove exact product MGF bound for arbitrary `n` by induction.
  have hMgf : ∀ k : ℕ,
      ∑ r₀ : Fin k → Bool, ∑ r₁ : Fin k → Bool,
        bernProd p₀ r₀ * bernProd p₁ r₁ *
          Real.exp (t * (trueCount r₁ - trueCount r₀ + (k : ℝ) * Δ)) ≤
        Real.exp ((k : ℝ) * t ^ 2 / 4) := by
    intro k
    induction k with
    | zero =>
        simp [bernProd, trueCount]
    | succ k ih =>
        rw [← (snocEquiv Bool k).sum_comp, Fintype.sum_prod_type]
        simp only [snocEquiv_apply]
        have hStep : ∀ (h₀ : Fin k → Bool) (b₀ : Bool),
            ∑ r₁ : Fin (k + 1) → Bool,
              bernProd p₀ (Fin.snoc h₀ b₀) * bernProd p₁ r₁ *
                Real.exp (t * (trueCount r₁ - trueCount (Fin.snoc h₀ b₀) + ((k + 1 : ℕ) : ℝ) * Δ)) =
            (ProbabilityCore.bernWeight p₀ b₀ *
                Real.exp (t * (p₀ - (if b₀ then (1 : ℝ) else 0)))) *
              (∑ b₁ : Bool, ProbabilityCore.bernWeight p₁ b₁ *
                Real.exp (t * ((if b₁ then (1 : ℝ) else 0) - p₁))) *
              (∑ h₁ : Fin k → Bool,
                bernProd p₀ h₀ * bernProd p₁ h₁ *
                  Real.exp (t * (trueCount h₁ - trueCount h₀ + (k : ℝ) * Δ))) := by
          intro h₀ b₀
          rw [← (snocEquiv Bool k).sum_comp, Fintype.sum_prod_type]
          simp only [snocEquiv_apply]
          have hSnocProd : ∀ (p : ℝ) (h : Fin k → Bool) (b : Bool),
              bernProd p (Fin.snoc h b) = bernProd p h * ProbabilityCore.bernWeight p b := by
            intro p h b
            unfold bernProd
            rw [Fin.prod_univ_castSucc, Fin.snoc_last]
            congr 1
            exact Finset.prod_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
          have hSnocCount : ∀ (h : Fin k → Bool) (b : Bool),
              trueCount (Fin.snoc h b) = trueCount h + (if b then (1 : ℝ) else 0) := by
            intro h b
            unfold trueCount
            rw [Fin.sum_univ_castSucc, Fin.snoc_last]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [hSnocProd p₀ h₀ b₀, hSnocProd p₁ h₁ b₁, hSnocCount h₀ b₀, hSnocCount h₁ b₁]
          have hExpSplit :
              Real.exp (t * (trueCount h₁ + (if b₁ then (1 : ℝ) else 0) -
                (trueCount h₀ + (if b₀ then (1 : ℝ) else 0)) + ((k + 1 : ℕ) : ℝ) * Δ)) =
              Real.exp (t * (p₀ - (if b₀ then (1 : ℝ) else 0))) *
                Real.exp (t * ((if b₁ then (1 : ℝ) else 0) - p₁)) *
                Real.exp (t * (trueCount h₁ - trueCount h₀ + (k : ℝ) * Δ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            push_cast
            dsimp only [Δ]
            ring
          rw [hExpSplit]
          ring
        have hFactor :
            (∑ h₀ : Fin k → Bool, ∑ b₀ : Bool, ∑ r₁ : Fin (k + 1) → Bool,
              bernProd p₀ (Fin.snoc h₀ b₀) * bernProd p₁ r₁ *
                Real.exp (t * (trueCount r₁ - trueCount (Fin.snoc h₀ b₀) + ((k + 1 : ℕ) : ℝ) * Δ))) =
            (∑ b₀ : Bool, ProbabilityCore.bernWeight p₀ b₀ *
                Real.exp (t * (p₀ - (if b₀ then (1 : ℝ) else 0)))) *
              (∑ b₁ : Bool, ProbabilityCore.bernWeight p₁ b₁ *
                Real.exp (t * ((if b₁ then (1 : ℝ) else 0) - p₁))) *
              (∑ h₀ : Fin k → Bool, ∑ h₁ : Fin k → Bool,
                bernProd p₀ h₀ * bernProd p₁ h₁ *
                  Real.exp (t * (trueCount h₁ - trueCount h₀ + (k : ℝ) * Δ))) := by
          calc ∑ h₀ : Fin k → Bool, ∑ b₀ : Bool, ∑ r₁ : Fin (k + 1) → Bool,
                  bernProd p₀ (Fin.snoc h₀ b₀) * bernProd p₁ r₁ *
                    Real.exp (t * (trueCount r₁ - trueCount (Fin.snoc h₀ b₀) +
                      ((k + 1 : ℕ) : ℝ) * Δ))
              = ∑ h₀ : Fin k → Bool, ∑ b₀ : Bool,
                  (ProbabilityCore.bernWeight p₀ b₀ *
                      Real.exp (t * (p₀ - (if b₀ then (1 : ℝ) else 0)))) *
                    (∑ b₁ : Bool, ProbabilityCore.bernWeight p₁ b₁ *
                      Real.exp (t * ((if b₁ then (1 : ℝ) else 0) - p₁))) *
                    (∑ h₁ : Fin k → Bool,
                      bernProd p₀ h₀ * bernProd p₁ h₁ *
                        Real.exp (t * (trueCount h₁ - trueCount h₀ + (k : ℝ) * Δ))) :=
                Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun b₀ _ => hStep h₀ b₀
            _ = _ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun h₀ _ => ?_
                rw [← Finset.sum_mul, ← Finset.sum_mul]
        rw [hFactor]
        have hB0 : ∑ b₀ : Bool, ProbabilityCore.bernWeight p₀ b₀ *
            Real.exp (t * (p₀ - (if b₀ then (1 : ℝ) else 0))) ≤ Real.exp (t ^ 2 / 8) := by
          have h0 := bernoulli_centered_mgf_le hp₀0 hp₀1 (-t)
          rw [Fintype.sum_bool]
          simp only [ProbabilityCore.bernWeight, ↓reduceIte, Bool.false_eq_true]
          have heq1 : t * (p₀ - 1) = -t * (1 - p₀) := by ring
          have heq2 : t * (p₀ - 0) = -t * (-p₀) := by ring
          have heq3 : (-t) ^ 2 / 8 = t ^ 2 / 8 := by ring
          rw [heq1, heq2, ← heq3]
          exact h0
        have hB1 : ∑ b₁ : Bool, ProbabilityCore.bernWeight p₁ b₁ *
            Real.exp (t * ((if b₁ then (1 : ℝ) else 0) - p₁)) ≤ Real.exp (t ^ 2 / 8) := by
          have h1 := bernoulli_centered_mgf_le hp₁0 hp₁1 t
          rw [Fintype.sum_bool]
          simp only [ProbabilityCore.bernWeight, ↓reduceIte, Bool.false_eq_true]
          have heq : t * (0 - p₁) = t * (-p₁) := by ring
          rw [heq]
          exact h1
        have hB1NN : 0 ≤ ∑ b₁ : Bool, ProbabilityCore.bernWeight p₁ b₁ *
            Real.exp (t * ((if b₁ then (1 : ℝ) else 0) - p₁)) :=
          Finset.sum_nonneg fun b₁ _ =>
            mul_nonneg (ProbabilityCore.bernWeight_nonneg hp₁0 hp₁1 b₁) (Real.exp_pos _).le
        have hRestNN : 0 ≤ ∑ h₀ : Fin k → Bool, ∑ h₁ : Fin k → Bool,
            bernProd p₀ h₀ * bernProd p₁ h₁ *
              Real.exp (t * (trueCount h₁ - trueCount h₀ + (k : ℝ) * Δ)) :=
          Finset.sum_nonneg fun h₀ _ => Finset.sum_nonneg fun h₁ _ =>
            mul_nonneg (mul_nonneg (bernProd_nonneg hp₀0 hp₀1 h₀) (bernProd_nonneg hp₁0 hp₁1 h₁))
              (Real.exp_pos _).le
        have hStep1 := mul_le_mul hB0 hB1 hB1NN (Real.exp_pos _).le
        have hStep2 := mul_le_mul hStep1 ih hRestNN (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
        refine le_trans hStep2 (le_of_eq ?_)
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
  -- Chernoff / Markov inequality at `t = 2 * Δ`.
  have hInd : ∀ (r₀ r₁ : Fin n → Bool),
      (if trueCount r₀ ≤ trueCount r₁ then (1 : ℝ) else 0) ≤
        Real.exp (-t * ((n : ℝ) * Δ)) *
          Real.exp (t * (trueCount r₁ - trueCount r₀ + (n : ℝ) * Δ)) := by
    intro r₀ r₁
    split_ifs with hge
    · rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : 0 ≤ t * (trueCount r₁ - trueCount r₀) := mul_nonneg ht (by linarith)
      linarith
    · positivity
  calc ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
          bernProd p₀ r₀ * bernProd p₁ r₁ *
            (if trueCount r₀ ≤ trueCount r₁ then (1 : ℝ) else 0)
      ≤ ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
          bernProd p₀ r₀ * bernProd p₁ r₁ *
            (Real.exp (-t * ((n : ℝ) * Δ)) *
              Real.exp (t * (trueCount r₁ - trueCount r₀ + (n : ℝ) * Δ))) :=
        Finset.sum_le_sum fun r₀ _ => Finset.sum_le_sum fun r₁ _ =>
          mul_le_mul_of_nonneg_left (hInd r₀ r₁)
            (mul_nonneg (bernProd_nonneg hp₀0 hp₀1 r₀) (bernProd_nonneg hp₁0 hp₁1 r₁))
    _ = Real.exp (-t * ((n : ℝ) * Δ)) *
          ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
            bernProd p₀ r₀ * bernProd p₁ r₁ *
              Real.exp (t * (trueCount r₁ - trueCount r₀ + (n : ℝ) * Δ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => by ring
    _ ≤ Real.exp (-t * ((n : ℝ) * Δ)) * Real.exp ((n : ℝ) * t ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left (hMgf n) (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) * (p₀ - p₁) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [t, Δ]
        ring

/-- Arm chosen during the exploitation phase (`t ≥ 2 * n`) of Explore-Then-Commit based solely on
the first `2 * n` exploration rounds. -/
def etcCommitArm {T : ℕ} (n : ℕ) (hT : 2 * n ≤ T) (h : Fin T → Fin 2 × Bool) : Fin 2 :=
  if (Finset.univ.filter fun j : Fin n => (h ⟨n + j.val, by omega⟩).2 = true).card ≤
      (Finset.univ.filter fun j : Fin n => (h ⟨j.val, by omega⟩).2 = true).card
  then 0 else 1

/-- Deterministic Explore-Then-Commit action rule: pull arm `0` for `n` rounds, arm `1` for `n`
rounds, then commit to the arm with higher empirical reward count. -/
def etcChoose (n : ℕ) (t : ℕ) (h : Fin t → Fin 2 × Bool) : Fin 2 :=
  if t < n then 0
  else if t < 2 * n then 1
  else
    if ht : 2 * n ≤ t then etcCommitArm n ht h else 0

/-- Explore-Then-Commit policy `etcPolicy n`. -/
noncomputable def etcPolicy (n : ℕ) : AdaptiveBanditPolicy 2 :=
  detPolicy (etcChoose n)

/-- Exact exploration-phase pull count: after `2 * n` rounds, `etcPolicy n` has pulled each arm
exactly `n` times in expectation. -/
theorem etc_explore_pulls (n : ℕ) (E : BernoulliBanditEnv 2) :
    ∀ t : ℕ, t ≤ 2 * n →
      expectedPulls (etcPolicy n) E t 0 = (min t n : ℝ) ∧
      expectedPulls (etcPolicy n) E t 1 = ((t - min t n : ℕ) : ℝ)
  | 0, _ => by
      simp [expectedPulls, pullCount]
  | t + 1, ht => by
      obtain ⟨ih0, ih1⟩ := etc_explore_pulls n E t (by omega)
      rw [expectedPulls_succ, expectedPulls_succ, ih0, ih1]
      by_cases htn : t < n
      · have h0 : ∀ h : Fin t → Fin 2 × Bool, (etcPolicy n).prob t h 0 = 1 := by
          intro h
          simp [etcPolicy, detPolicy, etcChoose, htn]
        have h1 : ∀ h : Fin t → Fin 2 × Bool, (etcPolicy n).prob t h 1 = 0 := by
          intro h
          simp [etcPolicy, detPolicy, etcChoose, htn]
        simp only [h0, h1, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
          sum_transcriptProb_eq_one]
        have ht0 : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show t ≤ n by omega)
        have ht1 : (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show t + 1 ≤ n by omega)
        have hm1 : min (t + 1) n = t + 1 := Nat.min_eq_left (by omega)
        have hm0 : min t n = t := Nat.min_eq_left (by omega)
        constructor
        · push_cast
          rw [min_eq_left ht0, min_eq_left ht1]
        · rw [hm1, hm0]
          simp
      · have h2n : t < 2 * n := by omega
        have h0 : ∀ h : Fin t → Fin 2 × Bool, (etcPolicy n).prob t h 0 = 0 := by
          intro h
          simp [etcPolicy, detPolicy, etcChoose, htn, h2n]
        have h1 : ∀ h : Fin t → Fin 2 × Bool, (etcPolicy n).prob t h 1 = 1 := by
          intro h
          simp [etcPolicy, detPolicy, etcChoose, htn, h2n]
        simp only [h0, h1, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
          sum_transcriptProb_eq_one]
        have hn0 : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show n ≤ t by omega)
        have hn1 : (n : ℝ) ≤ (t : ℝ) + 1 := by linarith
        have hm1 : min (t + 1) n = n := Nat.min_eq_right (by omega)
        have hm0 : min t n = n := Nat.min_eq_right (by omega)
        constructor
        · push_cast
          rw [min_eq_right hn0, min_eq_right hn1]
        · rw [hm1, hm0]
          have hsub : t + 1 - n = (t - n) + 1 := by omega
          rw [hsub]
          push_cast
          ring

/-- Marginalization lemma: any function of the first `2 * n` rounds has constant expectation across
all horizons `2 * n + k`. -/
theorem sum_prefix_func_eq (π : AdaptiveBanditPolicy 2) (E : BernoulliBanditEnv 2) (m : ℕ)
    (g : (Fin m → Fin 2 × Bool) → ℝ) :
    ∀ k : ℕ,
      ∑ h : Fin (m + k) → Fin 2 × Bool,
        transcriptProb π E (m + k) h * g (fun i => h ⟨i.val, by omega⟩) =
      ∑ τ : Fin m → Fin 2 × Bool, transcriptProb π E m τ * g τ
  | 0 => by
      refine Finset.sum_congr rfl fun τ _ => rfl
  | k + 1 => by
      have hIH := sum_prefix_func_eq π E m g k
      change ∑ h : Fin ((m + k) + 1) → Fin 2 × Bool,
          transcriptProb π E ((m + k) + 1) h * g (fun i => h ⟨i.val, by omega⟩) = _
      rw [← (snocEquiv (Fin 2 × Bool) (m + k)).sum_comp, Fintype.sum_prod_type]
      simp only [snocEquiv_apply]
      have hInner : ∀ h : Fin (m + k) → Fin 2 × Bool,
          ∑ x : Fin 2 × Bool,
            transcriptProb π E (m + k + 1) (Fin.snoc h x) *
              g (fun i => (Fin.snoc h x : Fin (m + k + 1) → Fin 2 × Bool) ⟨i.val, by omega⟩) =
          transcriptProb π E (m + k) h * g (fun i => h ⟨i.val, by omega⟩) := by
        intro h
        have hPrefix : ∀ x : Fin 2 × Bool,
            (fun i : Fin m => (Fin.snoc h x : Fin (m + k + 1) → Fin 2 × Bool) ⟨i.val, by omega⟩) =
              fun i : Fin m => h ⟨i.val, by omega⟩ := by
          intro x
          funext i
          have hi : (⟨i.val, by omega⟩ : Fin ((m + k) + 1)) =
              Fin.castSucc (⟨i.val, by omega⟩ : Fin (m + k)) := rfl
          rw [hi, Fin.snoc_castSucc]
        rw [Fintype.sum_prod_type]
        calc ∑ a : Fin 2, ∑ r : Bool,
                transcriptProb π E (m + k + 1) (Fin.snoc h (a, r)) *
                  g (fun i => (Fin.snoc h (a, r) : Fin (m + k + 1) → Fin 2 × Bool) ⟨i.val, by omega⟩)
            = (transcriptProb π E (m + k) h * g (fun i => h ⟨i.val, by omega⟩)) *
                ∑ a : Fin 2, π.prob (m + k) h a * ∑ r : Bool, armRewardWeight E a r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [transcriptProb_snoc, hPrefix (a, r)]
              ring
          _ = transcriptProb π E (m + k) h * g (fun i => h ⟨i.val, by omega⟩) := by
              simp only [sum_armRewardWeight, mul_one, π.sum_eq_one (m + k) h]
      rw [Finset.sum_congr rfl fun h _ => hInner h]
      exact hIH

/-- Exact exploration transcript probability of `etcPolicy n` over `Fin (2 * n)` equals the
product Bernoulli weight on the two `n`-flip reward vectors (and `0` off the exploration arm path). -/
theorem etc_explore_transcript_sum (n : ℕ) (E : BernoulliBanditEnv 2)
    (g : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    ∑ τ : Fin (2 * n) → Fin 2 × Bool,
      transcriptProb (etcPolicy n) E (2 * n) τ *
        g (fun j => (τ ⟨j.val, by omega⟩).2) (fun j => (τ ⟨n + j.val, by omega⟩).2) =
    ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
      bernProd (E.mean 0) r₀ * bernProd (E.mean 1) r₁ * g r₀ r₁ := by
  let mkExplore : (Fin n → Bool) × (Fin n → Bool) → (Fin (2 * n) → Fin 2 × Bool) :=
    fun p t =>
      if ht : t.val < n then (0, p.1 ⟨t.val, ht⟩)
      else (1, p.2 ⟨t.val - n, by omega⟩)
  have hZeroOff : ∀ τ : Fin (2 * n) → Fin 2 × Bool,
      (¬ ∀ t : Fin (2 * n), (τ t).1 = if t.val < n then 0 else 1) →
      transcriptProb (etcPolicy n) E (2 * n) τ = 0 := by
    intro τ hnot
    push Not at hnot
    rcases hnot with ⟨t, ht⟩
    unfold transcriptProb
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    have hProb0 : (etcPolicy n).prob t.val (prefixOf τ t) (τ t).1 = 0 := by
      unfold etcPolicy detPolicy etcChoose
      by_cases htn : t.val < n
      · rw [if_pos htn] at ht
        simp [htn, ht]
      · have h2n : t.val < 2 * n := t.isLt
        rw [if_neg htn] at ht
        simp [htn, h2n, ht]
    rw [hProb0, zero_mul]
  have hProbOn : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      transcriptProb (etcPolicy n) E (2 * n) (mkExplore p) =
        bernProd (E.mean 0) p.1 * bernProd (E.mean 1) p.2 := by
    intro p
    unfold transcriptProb
    have hFactor1 : ∀ t : Fin (2 * n),
        (etcPolicy n).prob t.val (prefixOf (mkExplore p) t) (mkExplore p t).1 = 1 := by
      intro t
      unfold etcPolicy detPolicy etcChoose mkExplore
      by_cases htn : t.val < n
      · simp [htn]
      · have h2n : t.val < 2 * n := t.isLt
        simp [htn, h2n]
    rw [Finset.prod_congr rfl fun t _ => by rw [hFactor1 t, one_mul]]
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · unfold bernProd
      refine Finset.prod_congr rfl fun j _ => ?_
      have hv : (e (Sum.inl j)).val = j.val := by simp [e, finSumFinEquiv]
      simp [mkExplore, hv, armRewardWeight]
    · unfold bernProd
      refine Finset.prod_congr rfl fun j _ => ?_
      have hv : (e (Sum.inr j)).val = n + j.val := by simp [e, finSumFinEquiv, Nat.add_comm]
      have hnot : ¬ (e (Sum.inr j)).val < n := by omega
      have hsub : (e (Sum.inr j)).val - n = j.val := by omega
      simp [mkExplore, hnot, hsub, armRewardWeight]
  let S : Finset (Fin (2 * n) → Fin 2 × Bool) :=
    Finset.univ.filter fun τ => ∀ t : Fin (2 * n), (τ t).1 = if t.val < n then 0 else 1
  have hRestrict :
      ∑ τ : Fin (2 * n) → Fin 2 × Bool,
        transcriptProb (etcPolicy n) E (2 * n) τ *
          g (fun j => (τ ⟨j.val, by omega⟩).2) (fun j => (τ ⟨n + j.val, by omega⟩).2) =
      ∑ τ ∈ S,
        transcriptProb (etcPolicy n) E (2 * n) τ *
          g (fun j => (τ ⟨j.val, by omega⟩).2) (fun j => (τ ⟨n + j.val, by omega⟩).2) := by
    have hSub : S ⊆ Finset.univ := Finset.filter_subset _ _
    rw [← Finset.sum_subset hSub]
    intro τ _ hnot
    have hnotP : ¬ ∀ t : Fin (2 * n), (τ t).1 = if t.val < n then 0 else 1 := by
      intro hp
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hp⟩)
    rw [hZeroOff τ hnotP, zero_mul]
  rw [hRestrict, ← Fintype.sum_prod_type (f := fun p : (Fin n → Bool) × (Fin n → Bool) =>
      bernProd (E.mean 0) p.1 * bernProd (E.mean 1) p.2 * g p.1 p.2)]
  refine Finset.sum_nbij'
    (fun τ => (fun j : Fin n => (τ ⟨j.val, by omega⟩).2,
               fun j : Fin n => (τ ⟨n + j.val, by omega⟩).2))
    mkExplore ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => ?_⟩
    dsimp only [mkExplore]
    split_ifs <;> rfl
  · intro τ hτ
    have hArm := (Finset.mem_filter.mp hτ).2
    funext t
    dsimp only [mkExplore]
    by_cases htn : t.val < n
    · rw [dif_pos htn]
      exact Prod.ext (by simpa [htn] using (hArm t).symm) rfl
    · rw [dif_neg htn]
      refine Prod.ext (by simpa [htn] using (hArm t).symm) ?_
      have hidx : (⟨n + (t.val - n), by omega⟩ : Fin (2 * n)) = t := Fin.ext (by dsimp; omega)
      rw [hidx]
  · intro p _
    refine Prod.ext ?_ ?_
    · funext j
      dsimp only [mkExplore]
      rw [dif_pos j.isLt]
    · funext j
      dsimp only [mkExplore]
      have hnot : ¬ (n + j.val) < n := by omega
      rw [dif_neg hnot]
      have hsub : (⟨n + j.val - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rw [hsub]
  · intro τ hτ
    have hArm := (Finset.mem_filter.mp hτ).2
    have hτEq : mkExplore (fun j : Fin n => (τ ⟨j.val, by omega⟩).2,
        fun j : Fin n => (τ ⟨n + j.val, by omega⟩).2) = τ := by
      funext t
      dsimp only [mkExplore]
      by_cases htn : t.val < n
      · rw [dif_pos htn]
        exact Prod.ext (by simpa [htn] using (hArm t).symm) rfl
      · rw [dif_neg htn]
        refine Prod.ext (by simpa [htn] using (hArm t).symm) ?_
        have hidx : (⟨n + (t.val - n), by omega⟩ : Fin (2 * n)) = t := Fin.ext (by dsimp; omega)
        rw [hidx]
    rw [← hProbOn (fun j : Fin n => (τ ⟨j.val, by omega⟩).2,
        fun j : Fin n => (τ ⟨n + j.val, by omega⟩).2), hτEq]

/-- **Explore-Then-Commit Regret Upper Bound (`etc_expected_regret_le`):**
For `1 ≤ n`, `2 * n ≤ T`, and any 2-arm Bernoulli environment `E` with arm gap
`Δ := |E.mean 0 - E.mean 1| > 0`,
`expectedRegret (etcPolicy n) E T ≤ n * Δ + (T - 2 * n) * Δ * Real.exp (-(n : ℝ) * Δ^2)`. -/
theorem etc_expected_regret_le {n T : ℕ} (h2n : 2 * n ≤ T)
    (E : BernoulliBanditEnv 2) {Δ : ℝ} (hΔDef : Δ = |E.mean 0 - E.mean 1|) :
    expectedRegret (etcPolicy n) E T ≤
      (n : ℝ) * Δ + ((T : ℝ) - 2 * (n : ℝ)) * Δ * Real.exp (-(n : ℝ) * Δ ^ 2) := by
  let k : ℕ := T - 2 * n
  have hTk : T = 2 * n + k := by omega
  have hkCast : (k : ℝ) = (T : ℝ) - 2 * (n : ℝ) := by
    have : (T : ℝ) = 2 * (n : ℝ) + (k : ℝ) := by exact_mod_cast hTk
    linarith
  let commitProb : Fin 2 → ℝ := fun a =>
    ∑ τ : Fin (2 * n) → Fin 2 × Bool,
      transcriptProb (etcPolicy n) E (2 * n) τ *
        (if etcCommitArm n le_rfl τ = a then (1 : ℝ) else 0)
  have hPulls : ∀ j : ℕ, ∀ a : Fin 2,
      expectedPulls (etcPolicy n) E (2 * n + j) a = (n : ℝ) + (j : ℝ) * commitProb a := by
    intro j
    induction j with
    | zero =>
        intro a
        have hexp := etc_explore_pulls n E (2 * n) le_rfl
        fin_cases a
        · have h0 := hexp.1
          have hle : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n)
          rw [min_eq_right hle] at h0
          simpa using h0
        · have hsub : 2 * n - min (2 * n) n = n := by
            rw [Nat.min_eq_right (by omega : n ≤ 2 * n)]
            omega
          simpa [hsub] using hexp.2
    | succ j ih =>
        intro a
        rw [show 2 * n + (j + 1) = (2 * n + j) + 1 by omega, expectedPulls_succ, ih a]
        have hStepProb : ∀ h : Fin (2 * n + j) → Fin 2 × Bool,
            (etcPolicy n).prob (2 * n + j) h a =
              if etcCommitArm n le_rfl (fun i => h ⟨i.val, by omega⟩) = a then (1 : ℝ) else 0 := by
          intro h
          have hge1 : ¬ (2 * n + j < n) := by omega
          have hge2 : ¬ (2 * n + j < 2 * n) := by omega
          have hle2 : 2 * n ≤ 2 * n + j := by omega
          unfold etcPolicy detPolicy etcChoose
          dsimp only
          rw [if_neg hge1, if_neg hge2, dif_pos hle2]
          have hCommitEq : etcCommitArm n hle2 h =
              etcCommitArm n le_rfl (fun i => h ⟨i.val, by omega⟩) := rfl
          rw [hCommitEq]
          by_cases hEq : a = etcCommitArm n le_rfl (fun i => h ⟨i.val, by omega⟩)
          · rw [if_pos hEq, if_pos hEq.symm]
          · rw [if_neg hEq, if_neg (Ne.symm hEq)]
        rw [Finset.sum_congr rfl fun h _ => by rw [hStepProb h]]
        rw [sum_prefix_func_eq (etcPolicy n) E (2 * n)
          (fun τ => if etcCommitArm n le_rfl τ = a then (1 : ℝ) else 0) j]
        push_cast
        ring
  have hPullsT : ∀ a : Fin 2, expectedPulls (etcPolicy n) E T a = (n : ℝ) + (k : ℝ) * commitProb a := by
    rw [hTk]
    exact hPulls k
  have hCommitBool : ∀ (τ : Fin (2 * n) → Fin 2 × Bool),
      (etcCommitArm n le_rfl τ = 0 ↔
        trueCount (fun j : Fin n => (τ ⟨n + j.val, by omega⟩).2) ≤
          trueCount (fun j : Fin n => (τ ⟨j.val, by omega⟩).2)) ∧
      (etcCommitArm n le_rfl τ = 1 ↔
        trueCount (fun j : Fin n => (τ ⟨j.val, by omega⟩).2) <
          trueCount (fun j : Fin n => (τ ⟨n + j.val, by omega⟩).2)) := by
    intro τ
    have hCountEq : ∀ f : Fin n → Bool,
        trueCount f = ((Finset.univ.filter fun j : Fin n => f j = true).card : ℝ) := by
      intro f
      unfold trueCount
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun j _ => by cases f j <;> simp
    unfold etcCommitArm
    rw [hCountEq, hCountEq]
    constructor
    · split_ifs with h
      · exact ⟨fun _ => Nat.cast_le.mpr h, fun _ => rfl⟩
      · constructor
        · intro hbad; exact absurd hbad (by decide)
        · intro hle; exact absurd (Nat.cast_le.mp hle) h
    · split_ifs with h
      · constructor
        · intro hbad; exact absurd hbad (by decide)
        · intro hlt; exact absurd (Nat.cast_lt.mp hlt) (not_lt.mpr h)
      · exact ⟨fun _ => Nat.cast_lt.mpr (lt_of_not_ge h), fun _ => rfl⟩
  have hΔNN : 0 ≤ Δ := by rw [hΔDef]; exact abs_nonneg _
  rcases le_total (E.mean 1) (E.mean 0) with h10 | h01
  · have hΔEq : Δ = E.mean 0 - E.mean 1 := by
      rw [hΔDef, abs_of_nonneg (sub_nonneg.mpr h10)]
    have hRegEq : expectedRegret (etcPolicy n) E T =
        Δ * ((n : ℝ) + (k : ℝ) * commitProb 1) := by
      unfold expectedRegret armGap bestMean
      rw [Fin.sum_univ_two, max_eq_left h10, hPullsT 0, hPullsT 1]
      rw [hΔEq]
      ring
    have hErrLe : commitProb 1 ≤ Real.exp (-(n : ℝ) * Δ ^ 2) := by
      dsimp only [commitProb]
      have hLeInd : ∀ τ : Fin (2 * n) → Fin 2 × Bool,
          (if etcCommitArm n le_rfl τ = 1 then (1 : ℝ) else 0) ≤
            (if trueCount (fun j : Fin n => (τ ⟨j.val, by omega⟩).2) ≤
                trueCount (fun j : Fin n => (τ ⟨n + j.val, by omega⟩).2) then (1 : ℝ) else 0) := by
        intro τ
        by_cases h1 : etcCommitArm n le_rfl τ = 1
        · rw [if_pos h1, if_pos ((hCommitBool τ).2.mp h1).le]
        · rw [if_neg h1]
          split_ifs <;> norm_num
      have hStep1 :
          ∑ τ : Fin (2 * n) → Fin 2 × Bool,
            transcriptProb (etcPolicy n) E (2 * n) τ *
              (if etcCommitArm n le_rfl τ = 1 then (1 : ℝ) else 0) ≤
          ∑ τ : Fin (2 * n) → Fin 2 × Bool,
            transcriptProb (etcPolicy n) E (2 * n) τ *
              (if trueCount (fun j : Fin n => (τ ⟨j.val, by omega⟩).2) ≤
                  trueCount (fun j : Fin n => (τ ⟨n + j.val, by omega⟩).2) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun τ _ =>
          mul_le_mul_of_nonneg_left (hLeInd τ) (transcriptProb_nonneg (etcPolicy n) E (2 * n) τ)
      rw [etc_explore_transcript_sum n E (fun r₀ r₁ => if trueCount r₀ ≤ trueCount r₁ then 1 else 0)]
        at hStep1
      rw [hΔEq]
      exact le_trans hStep1
        (paired_bernoulli_hoeffding (E.nonneg 0) (E.le_one 0) (E.nonneg 1) (E.le_one 1) h10 n)
    rw [hRegEq, ← hkCast]
    have hMul := mul_le_mul_of_nonneg_left hErrLe (mul_nonneg (Nat.cast_nonneg k) hΔNN)
    linarith
  · have hΔEq : Δ = E.mean 1 - E.mean 0 := by
      rw [hΔDef, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h01)]
    have hRegEq : expectedRegret (etcPolicy n) E T =
        Δ * ((n : ℝ) + (k : ℝ) * commitProb 0) := by
      unfold expectedRegret armGap bestMean
      rw [Fin.sum_univ_two, max_eq_right h01, hPullsT 0, hPullsT 1]
      rw [hΔEq]
      ring
    have hErrLe : commitProb 0 ≤ Real.exp (-(n : ℝ) * Δ ^ 2) := by
      dsimp only [commitProb]
      have hEqInd : ∀ τ : Fin (2 * n) → Fin 2 × Bool,
          (if etcCommitArm n le_rfl τ = 0 then (1 : ℝ) else 0) =
            (if trueCount (fun j : Fin n => (τ ⟨n + j.val, by omega⟩).2) ≤
                trueCount (fun j : Fin n => (τ ⟨j.val, by omega⟩).2) then (1 : ℝ) else 0) := by
        intro τ
        by_cases h0 : etcCommitArm n le_rfl τ = 0
        · rw [if_pos h0, if_pos ((hCommitBool τ).1.mp h0)]
        · rw [if_neg h0, if_neg (fun hle => h0 ((hCommitBool τ).1.mpr hle))]
      rw [Finset.sum_congr rfl fun τ _ => by rw [hEqInd τ]]
      rw [etc_explore_transcript_sum n E (fun r₀ r₁ => if trueCount r₁ ≤ trueCount r₀ then 1 else 0)]
      rw [Finset.sum_comm]
      have hSwap :
          ∑ r₁ : Fin n → Bool, ∑ r₀ : Fin n → Bool,
            bernProd (E.mean 0) r₀ * bernProd (E.mean 1) r₁ *
              (if trueCount r₁ ≤ trueCount r₀ then (1 : ℝ) else 0) =
          ∑ r₁ : Fin n → Bool, ∑ r₀ : Fin n → Bool,
            bernProd (E.mean 1) r₁ * bernProd (E.mean 0) r₀ *
              (if trueCount r₁ ≤ trueCount r₀ then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hSwap, hΔEq]
      exact paired_bernoulli_hoeffding (E.nonneg 1) (E.le_one 1) (E.nonneg 0) (E.le_one 0) h01 n
    rw [hRegEq, ← hkCast]
    have hMul := mul_le_mul_of_nonneg_left hErrLe (mul_nonneg (Nat.cast_nonneg k) hΔNN)
    linarith

/-! ## 5. Active-Probe Widening Separation & Wall C -/

/-- Locked arm-0 policy (always pulls arm `0`, never probing arm `1`). -/
noncomputable def lockedArm0Policy : AdaptiveBanditPolicy 2 :=
  detPolicy fun _ _ => 0

/-- Active arm-1 probing policy (always pulls arm `1`). -/
noncomputable def probeArm1Policy : AdaptiveBanditPolicy 2 :=
  detPolicy fun _ _ => 1

/-- Environment `(1/2, 0)` where arm `0` is optimal (`mean 0 = 1/2, mean 1 = 0`). -/
noncomputable def envHalfZero : BernoulliBanditEnv 2 where
  mean := fun a => if a = 0 then 1 / 2 else 0
  nonneg := fun a => by fin_cases a <;> norm_num
  le_one := fun a => by fin_cases a <;> norm_num

/-- Environment `(1/2, 1)` where arm `1` is optimal (`mean 0 = 1/2, mean 1 = 1`). -/
noncomputable def envHalfOne : BernoulliBanditEnv 2 where
  mean := fun a => if a = 0 then 1 / 2 else 1
  nonneg := fun a => by fin_cases a <;> norm_num
  le_one := fun a => by fin_cases a <;> norm_num

/-- All-`true` constant-arm transcript used to read an arm's mean from its transcript law. -/
def allTrueTranscript (a : Fin 2) (T : ℕ) : Fin T → Fin 2 × Bool :=
  fun _ => (a, true)

theorem transcriptProb_const_arm_allTrue (a : Fin 2) (E : BernoulliBanditEnv 2) (T : ℕ) :
    transcriptProb (detPolicy fun _ _ => a) E T (allTrueTranscript a T) = (E.mean a) ^ T := by
  unfold transcriptProb allTrueTranscript detPolicy armRewardWeight ProbabilityCore.bernWeight
  simp

/-- **Active-Probe Widening Separation (`active_probe_widening_separation`):**
Widening observation from `PolicyIndist lockedArm0Policy T` (coarse) to
`PolicyIndist lockedArm0Policy T ∧ PolicyIndist probeArm1Policy T` (wide) genuinely invokes
`Becoming.Kernel.Modal.widening_refines_separates` on `PropU E := E.mean 0 < E.mean 1` and the
endpoint environments `envHalfOne = (1/2, 1)` vs `envHalfZero = (1/2, 0)`. -/
theorem active_probe_widening_separation {T : ℕ} (hT : 1 ≤ T) :
    let AgreeCoarse : BernoulliBanditEnv 2 → BernoulliBanditEnv 2 → Prop :=
      PolicyIndist lockedArm0Policy T
    let AgreeWide : BernoulliBanditEnv 2 → BernoulliBanditEnv 2 → Prop :=
      fun E₁ E₂ => PolicyIndist lockedArm0Policy T E₁ E₂ ∧ PolicyIndist probeArm1Policy T E₁ E₂
    let PropU : BernoulliBanditEnv 2 → Prop := fun E => E.mean 0 < E.mean 1
    (∀ cert : BernoulliBanditEnv 2 → Prop,
      Becoming.Kernel.Modal.Closed AgreeCoarse cert →
      Becoming.Kernel.Modal.Closed AgreeWide cert) ∧
    (¬ ∃ cert : BernoulliBanditEnv 2 → Prop,
      Becoming.Kernel.Modal.Closed AgreeCoarse cert ∧ ∀ E, cert E ↔ PropU E) ∧
    (¬ AgreeWide envHalfOne envHalfZero) ∧
    (∃ E₁ E₂, AgreeCoarse E₁ E₂ ∧ ¬ AgreeWide E₁ E₂) := by
  intro AgreeCoarse AgreeWide PropU
  have hRefines : ∀ E₁ E₂, AgreeWide E₁ E₂ → AgreeCoarse E₁ E₂ := fun _ _ h => h.1
  have hCoarse : AgreeCoarse envHalfOne envHalfZero := by
    refine policyIndist_of_pulled_means_eq lockedArm0Policy T fun t h a hp => ?_
    unfold lockedArm0Policy detPolicy at hp
    dsimp only at hp
    have ha0 : a = 0 := by
      by_contra hne
      rw [if_neg hne] at hp
      exact hp rfl
    subst ha0
    rfl
  have hYes : PropU envHalfOne := by
    dsimp only [PropU, envHalfOne]
    norm_num
  have hNo : ¬ PropU envHalfZero := by
    dsimp only [PropU, envHalfZero]
    norm_num
  have hWide : ∃ cert : BernoulliBanditEnv 2 → Prop,
      Becoming.Kernel.Modal.Closed AgreeWide cert ∧ ∀ E, cert E ↔ PropU E := by
    refine ⟨PropU, ?_, fun _ => Iff.rfl⟩
    intro E₁ hE₁ E₂ ⟨hInd0, hInd1⟩
    have hTNe : T ≠ 0 := by omega
    have hPow0 : (E₁.mean 0) ^ T = (E₂.mean 0) ^ T := by
      have h0 := hInd0 (allTrueTranscript 0 T)
      rwa [lockedArm0Policy, transcriptProb_const_arm_allTrue,
        transcriptProb_const_arm_allTrue] at h0
    have hPow1 : (E₁.mean 1) ^ T = (E₂.mean 1) ^ T := by
      have h1 := hInd1 (allTrueTranscript 1 T)
      rwa [probeArm1Policy, transcriptProb_const_arm_allTrue,
        transcriptProb_const_arm_allTrue] at h1
    have hEq0 : E₁.mean 0 = E₂.mean 0 :=
      (pow_left_inj₀ (E₁.nonneg 0) (E₂.nonneg 0) hTNe).mp hPow0
    have hEq1 : E₁.mean 1 = E₂.mean 1 :=
      (pow_left_inj₀ (E₁.nonneg 1) (E₂.nonneg 1) hTNe).mp hPow1
    dsimp only [PropU] at hE₁ ⊢
    linarith
  exact Becoming.Kernel.Modal.widening_refines_separates hRefines hCoarse hYes hNo hWide

/-- **Wall C (`locked_arm0_policy_blind_and_linear_regret`):**
The arm-0-locked policy `lockedArm0Policy` has identical transcript distributions on
`envHalfZero = (1/2, 0)` and `envHalfOne = (1/2, 1)`, incurs `0` regret on `envHalfZero`, and
incurs linear regret `T / 2` on `envHalfOne` at every horizon `T : ℕ`. -/
theorem locked_arm0_policy_blind_and_linear_regret (T : ℕ) :
    PolicyIndist lockedArm0Policy T envHalfZero envHalfOne ∧
    expectedRegret lockedArm0Policy envHalfZero T = 0 ∧
    expectedRegret lockedArm0Policy envHalfOne T = (T : ℝ) / 2 := by
  have hInd : PolicyIndist lockedArm0Policy T envHalfZero envHalfOne := by
    refine policyIndist_of_pulled_means_eq lockedArm0Policy T fun t h a hp => ?_
    unfold lockedArm0Policy detPolicy at hp
    dsimp only at hp
    have ha0 : a = 0 := by
      by_contra hne
      rw [if_neg hne] at hp
      exact hp rfl
    subst ha0
    rfl
  have hPulls : ∀ (E : BernoulliBanditEnv 2) (k : ℕ),
      expectedPulls lockedArm0Policy E k 0 = (k : ℝ) ∧
      expectedPulls lockedArm0Policy E k 1 = 0 := by
    intro E k
    induction k with
    | zero =>
        simp [expectedPulls, pullCount]
    | succ k ih =>
        rw [expectedPulls_succ, expectedPulls_succ, ih.1, ih.2]
        have h0 : ∀ h : Fin k → Fin 2 × Bool, lockedArm0Policy.prob k h 0 = 1 :=
          fun _ => by simp [lockedArm0Policy, detPolicy]
        have h1 : ∀ h : Fin k → Fin 2 × Bool, lockedArm0Policy.prob k h 1 = 0 :=
          fun _ => by simp [lockedArm0Policy, detPolicy]
        simp only [h0, h1, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
          sum_transcriptProb_eq_one]
        constructor
        · push_cast; ring
        · trivial
  have hReg0 : expectedRegret lockedArm0Policy envHalfZero T = 0 := by
    unfold expectedRegret armGap bestMean
    rw [Fin.sum_univ_two, (hPulls envHalfZero T).1, (hPulls envHalfZero T).2]
    have hMax : max (envHalfZero.mean 0) (envHalfZero.mean 1) = 1 / 2 := by
      simp [envHalfZero]
    rw [hMax]
    simp [envHalfZero]
  have hReg1 : expectedRegret lockedArm0Policy envHalfOne T = (T : ℝ) / 2 := by
    unfold expectedRegret armGap bestMean
    rw [Fin.sum_univ_two, (hPulls envHalfOne T).1, (hPulls envHalfOne T).2]
    have hMax : max (envHalfOne.mean 0) (envHalfOne.mean 1) = 1 := by
      norm_num [envHalfOne]
    rw [hMax]
    simp [envHalfOne]
    ring
  exact ⟨hInd, hReg0, hReg1⟩

end StatisticalLearningBounds.BanditBlindness
