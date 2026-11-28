import FreeEnergyReals
import ObservationalFidelity
import ConstructiveSynthesis.VilleSupermartingale
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Active Sequential Detection, Adaptive KL Chain Rule, & Wald–Chernoff Lower Bound (`ConstructiveSynthesis.WaldChernoff`)

AI-written (Wave 3B Pillar 4, 28 November 2026). Formalized in Lean 4.30.0-rc2 over `ℝ` using
`FreeEnergyReals` (`Becoming.FreeEnergy.divergence`, `surprisal_le_freeEnergy`), finite observation
distributions (`ObservationalFidelity.FinDist`), and `Mathlib.Analysis.SpecialFunctions.Log.Basic`.
Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with `0` `sorry`, `0` `private`/`lemma`/`class`/unnamed `instance` declarations, and
`0` forbidden market words.

## Main Results

1. **Adaptive Finite-Horizon Sequential Test & Stopped-Leaf Distribution (`SeqTest`, `stoppedLeaves`, `leafWeight`):**
   - Models an adaptive sequential tester (`stop`, `act`, `decide` on reversed observation histories
     `List Obs`, forced to stop at remaining horizon `0`) interacting with two action-dependent
     observation channels `P₀ P₁ : Act → ObservationalFidelity.FinDist Obs` satisfying actionwise
     absolute continuity (`ActionAbsCont P₁ P₀`).
   - Constructs the finite set `stoppedLeaves test h n : Finset (List Obs)` enumerating all
     syntactically stopped observation branches up to remaining horizon `n` (including zero-weight
     branches, which contribute `0` to the exact KL equality) together with the exact stopped-leaf
     distribution `leafWeight P test h n : List Obs → ℝ`, proving pairwise
     disjointness across observation branches (`stoppedLeaves_disjoint`), normalization
     (`sum_leafWeight_eq_one`), absolute continuity (`leafWeight_absCont`), exact equality of the
     recursive alarm probability with the leaf-level decision probability (`alarmProb_eq_sum_stoppedLeaves`),
     and exact equality of the recursive expected stopping time with the leaf-level expected length
     (`expectedStop_eq_sum_stoppedLeaves`).

2. **Exact Adaptive KL Chain Rule & Expected-Stop Upper Bound (`adaptive_kl_chain_rule`, `treeKL_le_expectedStop_mul_maxActionKL`):**
   - Proves by structural induction on remaining horizon `n` that the exact leaf-level KL divergence
     `leafKL P₁ P₀ test h n := Becoming.FreeEnergy.divergence (stoppedLeaves test h n) (leafWeight P₁ ...) (leafWeight P₀ ...)`
     equals the recursive adaptive chain-rule expectation `treeKL P₁ P₀ test h n`, and satisfies
     `leafKL P₁ P₀ test h n = treeKL P₁ P₀ test h n ≤ expectedStop P₁ test h n * maxActionKL P₁ P₀`.

3. **Log-Sum Inequality, Binary KL Data-Processing, & Wald–Chernoff Bound (`binary_kl_dpi`, `wald_chernoff_lower_bound`):**
   - Derives the finite log-sum inequality (`log_sum_ineq`) directly from
     `Becoming.FreeEnergy.surprisal_le_freeEnergy`, yielding exact binary KL data-processing
     `binaryKL (1 - β_T) α_T ≤ leafKL P₁ P₀ test [] T ≤ expectedStop P₁ test [] T * maxActionKL P₁ P₀`.
   - Proves algebraic monotonicity of `binaryKL` in both error ceilings (`binaryKL_anti_right`,
     `binaryKL_mono_left`, `binaryKL_mono_error_bounds`) without calculus, establishing the
     Wald–Chernoff expected sample-time lower bound
     `binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ ≤ expectedStop P₁ test [] T`
     whenever `α_T ≤ αBar`, `β_T ≤ βBar`, `αBar + βBar ≤ 1`, and `0 < maxActionKL P₁ P₀`.

4. **Passive Blindness vs Active Probe Separation, Sharp Attainment, & Stochastic Competing Clocks:**
   - Proves generally that zero maximal action KL forces exact observational blindness
     (`zero_maxActionKL_forces_blindness`: `α_T + β_T = 1` for every test and every horizon `T`).
   - Exhibits the sharp passive-vs-active witness (`passive_blindness_vs_active_probe_separation`):
     passive-only monitoring (`fairCoin` under both hypotheses) enforces `α_T + β_T = 1` at every
     horizon `T`, whereas an active `do(a_probe)` intervention (`Bern(1/4)` vs `Bern(3/4)`) has
     `maxActionKL = (1 / 2) * Real.log 3 > 0`, achieves `α_1 = β_1 = 1 / 4` (`α_1 + β_1 = 1 / 2 < 1`)
     in `expectedStop = 1` step, and attains exact equality in the Wald–Chernoff lower bound.
   - Derives the stochastic competing-clocks necessary condition
     (`stochastic_competing_clocks_necessary` and contrapositive `stochastic_competing_clocks_impossibility`):
     achieving error ceilings `(αBar, βBar)` (`αBar + βBar < 1`) with expected turnaround
     `expectedStop + τ_switch < τ_deplete` necessarily requires
     `binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + τ_switch < τ_deplete`.

What is not shown (`Rule 2`): unbounded stopping times without finite horizon truncation,
continuous observation densities, composite hypothesis families, or high-probability tail bounds
on the random stopping time beyond expectation.
-/

namespace ConstructiveSynthesis.WaldChernoff

open scoped BigOperators
open Classical

/-! ## Part 1: Channel Hypotheses, Per-Action KL, & Binary KL -/

/-- Actionwise absolute continuity: every observation impossible under `P₀ a` is impossible
    under `P₁ a`. -/
def ActionAbsCont {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) : Prop :=
  ∀ a o, (P₀ a).w o = 0 → (P₁ a).w o = 0

/-- Per-action KL divergence `D_KL(P₁(· | a) ‖ P₀(· | a))`. -/
noncomputable def actionKL {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) : ℝ :=
  Becoming.FreeEnergy.divergence Finset.univ (P₁ a).w (P₀ a).w

/-- Every per-action KL divergence is nonnegative under actionwise absolute continuity. -/
theorem actionKL_nonneg {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (a : Act) :
    0 ≤ actionKL P₁ P₀ a :=
  Becoming.FreeEnergy.divergence_nonneg Finset.univ (P₁ a).w (P₀ a).w
    (fun o _ => (P₁ a).nonneg o) (P₁ a).sum_eq_one
    (fun o _ => (P₀ a).nonneg o) (P₀ a).sum_eq_one
    (fun o _ h => hAC a o h)

/-- Under actionwise absolute continuity, `actionKL P₁ P₀ a = 0` iff `P₁ a = P₀ a`. -/
theorem actionKL_eq_zero_iff {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (a : Act) :
    actionKL P₁ P₀ a = 0 ↔ P₁ a = P₀ a := by
  unfold actionKL
  rw [Becoming.FreeEnergy.divergence_eq_zero_iff Finset.univ (P₁ a).w (P₀ a).w
    (fun o _ => (P₁ a).nonneg o) (P₁ a).sum_eq_one
    (fun o _ => (P₀ a).nonneg o) (P₀ a).sum_eq_one
    (fun o _ h => hAC a o h)]
  constructor
  · intro h
    exact ObservationalFidelity.FinDist.ext fun o => h o (Finset.mem_univ o)
  · intro h o _
    rw [h]

/-- Maximal single-step KL divergence across all available actions. -/
noncomputable def maxActionKL {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (actionKL P₁ P₀)

/-- Every action's KL divergence is bounded above by `maxActionKL`. -/
theorem actionKL_le_maxActionKL {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) (a : Act) :
    actionKL P₁ P₀ a ≤ maxActionKL P₁ P₀ :=
  Finset.le_sup' (actionKL P₁ P₀) (Finset.mem_univ a)

/-- Maximal per-action KL is nonnegative under actionwise absolute continuity. -/
theorem maxActionKL_nonneg {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) :
    0 ≤ maxActionKL P₁ P₀ := by
  let a₀ : Act := Classical.arbitrary Act
  exact le_trans (actionKL_nonneg P₁ P₀ hAC a₀) (actionKL_le_maxActionKL P₁ P₀ a₀)

/-- Under actionwise absolute continuity, `maxActionKL P₁ P₀ = 0` iff the two channels coincide
    on every action. -/
theorem maxActionKL_eq_zero_iff {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) :
    maxActionKL P₁ P₀ = 0 ↔ ∀ a : Act, P₁ a = P₀ a := by
  constructor
  · intro h a
    have hle : actionKL P₁ P₀ a ≤ 0 := by
      rw [← h]
      exact actionKL_le_maxActionKL P₁ P₀ a
    have hge : 0 ≤ actionKL P₁ P₀ a := actionKL_nonneg P₁ P₀ hAC a
    exact (actionKL_eq_zero_iff P₁ P₀ hAC a).mp (le_antisymm hle hge)
  · intro h
    refine le_antisymm ?_ (maxActionKL_nonneg P₁ P₀ hAC)
    unfold maxActionKL
    exact Finset.sup'_le Finset.univ_nonempty (actionKL P₁ P₀) fun a _ =>
      le_of_eq ((actionKL_eq_zero_iff P₁ P₀ hAC a).mpr (h a))

/-- Bernoulli weight function on `Bool` with `true ↦ p`, `false ↦ 1 - p`. -/
def bernWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

theorem bernWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernWeight p b := by
  cases b <;> simp [bernWeight] <;> linarith

theorem sum_bernWeight (p : ℝ) : ∑ b : Bool, bernWeight p b = 1 := by
  simp [bernWeight]

/-- Binary KL divergence `d(p ‖ q)` defined via `Becoming.FreeEnergy.divergence` on `Bool`. -/
noncomputable def binaryKL (p q : ℝ) : ℝ :=
  Becoming.FreeEnergy.divergence Finset.univ (bernWeight p) (bernWeight q)

/-- Expanded difference-of-logs form of `binaryKL`. -/
theorem binaryKL_eq_sub (p q : ℝ) :
    binaryKL p q =
      p * (Real.log p - Real.log q) + (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) := by
  unfold binaryKL Becoming.FreeEnergy.divergence
  simp [bernWeight]

/-- On support (`q = 0 → p = 0` and `q = 1 → p = 1`), `binaryKL` equals the textbook
    `p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))` formula. -/
theorem binaryKL_eq_log_div {p q : ℝ} (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    binaryKL p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  rw [binaryKL_eq_sub]
  have t1 : p * (Real.log p - Real.log q) = p * Real.log (p / q) := by
    by_cases hp : p = 0
    · simp [hp]
    · have hq : q ≠ 0 := fun hq0 => hp (h0 hq0)
      rw [Real.log_div hp hq]
  have t2 : (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) =
      (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    by_cases hp : 1 - p = 0
    · simp [hp]
    · have hq : 1 - q ≠ 0 := fun hq0 => hp (by have := h1 (by linarith); linarith)
      rw [Real.log_div hp hq]
  rw [t1, t2]

/-- Binary KL divergence is nonnegative on `[0, 1]` under support absolute continuity. -/
theorem binaryKL_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    0 ≤ binaryKL p q := by
  refine Becoming.FreeEnergy.divergence_nonneg Finset.univ (bernWeight p) (bernWeight q)
    (fun b _ => bernWeight_nonneg hp0 hp1 b) (sum_bernWeight p)
    (fun b _ => bernWeight_nonneg hq0 hq1 b) (sum_bernWeight q) ?_
  intro b _ hb
  cases b
  · simp only [bernWeight, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    have hqeq : q = 1 := by linarith
    have hpeq : p = 1 := h1 hqeq
    linarith
  · simp only [bernWeight, ↓reduceIte] at hb ⊢
    exact h0 hb

/-- Binary KL divergence is strictly positive whenever `p ≠ q` on the interior support. -/
theorem binaryKL_pos_of_ne {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hne : p ≠ q) :
    0 < binaryKL p q := by
  have hnn : 0 ≤ binaryKL p q :=
    binaryKL_nonneg hp0 hp1 hq0.le hq1.le
      (fun h => absurd h hq0.ne') (fun h => absurd h hq1.ne)
  refine lt_of_le_of_ne hnn fun heq => ?_
  have hiff := Becoming.FreeEnergy.divergence_eq_zero_iff Finset.univ (bernWeight p) (bernWeight q)
    (fun b _ => bernWeight_nonneg hp0 hp1 b) (sum_bernWeight p)
    (fun b _ => bernWeight_nonneg hq0.le hq1.le b) (sum_bernWeight q)
    (fun b _ hb => by
      cases b
      · simp only [bernWeight, Bool.false_eq_true, ↓reduceIte] at hb
        linarith
      · simp only [bernWeight, ↓reduceIte] at hb
        linarith)
  have hsame := hiff.mp heq.symm true (Finset.mem_univ true)
  simp only [bernWeight, ↓reduceIte] at hsame
  exact hne hsame

/-- Elementary algebraic monotonicity in the second argument: for `0 < q₁ ≤ q₂ ≤ p ≤ 1`,
    increasing `q` toward `p` weakly decreases `binaryKL p q`. -/
theorem binaryKL_anti_right {p q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hqle : q₁ ≤ q₂)
    (hqp : q₂ ≤ p) (hp1 : p ≤ 1) :
    binaryKL p q₂ ≤ binaryKL p q₁ := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hqle
  have hp0 : 0 < p := lt_of_lt_of_le hq₂ hqp
  rcases eq_or_lt_of_le hp1 with rfl | hplt1
  · rw [binaryKL_eq_sub, binaryKL_eq_sub]
    have hlog : Real.log q₁ ≤ Real.log q₂ := Real.log_le_log hq₁ hqle
    simp only [sub_self, zero_mul, add_zero, one_mul, Real.log_one, zero_sub]
    linarith
  · have h1q₂ : 0 < 1 - q₂ := by linarith
    have h1q₁ : 0 < 1 - q₁ := by linarith
    have h1p : 0 ≤ 1 - p := by linarith
    have hlog1 : Real.log (q₁ / q₂) ≤ q₁ / q₂ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq₁ hq₂)
    have hlog2 : Real.log ((1 - q₁) / (1 - q₂)) ≤ (1 - q₁) / (1 - q₂) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h1q₁ h1q₂)
    have hmul1 : p * (Real.log q₁ - Real.log q₂) ≤ p * (q₁ / q₂ - 1) := by
      rw [← Real.log_div hq₁.ne' hq₂.ne']
      exact mul_le_mul_of_nonneg_left hlog1 hp0.le
    have hmul2 : (1 - p) * (Real.log (1 - q₁) - Real.log (1 - q₂)) ≤
        (1 - p) * ((1 - q₁) / (1 - q₂) - 1) := by
      rw [← Real.log_div h1q₁.ne' h1q₂.ne']
      exact mul_le_mul_of_nonneg_left hlog2 h1p
    have halg : p * (q₁ / q₂ - 1) + (1 - p) * ((1 - q₁) / (1 - q₂) - 1) =
        (q₂ - q₁) * (q₂ - p) / (q₂ * (1 - q₂)) := by
      field_simp [hq₂.ne', h1q₂.ne']
      ring
    have hnonpos : (q₂ - q₁) * (q₂ - p) / (q₂ * (1 - q₂)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        (mul_pos hq₂ h1q₂).le
    rw [binaryKL_eq_sub, binaryKL_eq_sub]
    linarith

/-- Elementary Bregman-tangent monotonicity in the first argument: for `0 < q ≤ p₁ ≤ p₂ ≤ 1`,
    increasing `p` away from `q` weakly increases `binaryKL p q`. -/
theorem binaryKL_mono_left {p₁ p₂ q : ℝ} (hq : 0 < q) (hqp₁ : q ≤ p₁)
    (hp : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    binaryKL p₁ q ≤ binaryKL p₂ q := by
  rcases eq_or_lt_of_le (le_trans hp hp₂) with rfl | hp₁lt1
  · have heq : p₂ = 1 := le_antisymm hp₂ hp
    rw [heq]
  · have hp₁pos : 0 < p₁ := lt_of_lt_of_le hq hqp₁
    have h1p₁ : 0 < 1 - p₁ := by linarith
    have h1q : 0 < 1 - q := by linarith
    have hdiv_nn : 0 ≤ binaryKL p₂ p₁ :=
      binaryKL_nonneg (le_trans hp₁pos.le hp) hp₂ hp₁pos.le hp₁lt1.le
        (fun h => absurd h hp₁pos.ne') (fun h => absurd h hp₁lt1.ne)
    have hlog1 : 0 ≤ Real.log p₁ - Real.log q :=
      sub_nonneg.mpr (Real.log_le_log hq hqp₁)
    have hlog2 : Real.log (1 - p₁) - Real.log (1 - q) ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log h1p₁ (by linarith))
    have htan : 0 ≤ (p₂ - p₁) * ((Real.log p₁ - Real.log q) - (Real.log (1 - p₁) - Real.log (1 - q))) :=
      mul_nonneg (by linarith) (by linarith)
    have hident : binaryKL p₂ q - binaryKL p₁ q =
        binaryKL p₂ p₁ +
          (p₂ - p₁) * ((Real.log p₁ - Real.log q) - (Real.log (1 - p₁) - Real.log (1 - q))) := by
      rw [binaryKL_eq_sub, binaryKL_eq_sub, binaryKL_eq_sub]
      ring
    linarith

/-- Error-ceiling monotonicity of `binaryKL (1 - β) α`: tightening error probabilities
    `α ≤ αBar`, `β ≤ βBar` (with `αBar + βBar ≤ 1`) weakly increases binary KL divergence
    under support absolute continuity. -/
theorem binaryKL_mono_error_bounds {α β αBar βBar : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ αBar) (hβ0 : 0 ≤ β) (hβ : β ≤ βBar)
    (hsum : αBar + βBar ≤ 1)
    (hsupp0 : α = 0 → 1 - β = 0) :
    binaryKL (1 - βBar) αBar ≤ binaryKL (1 - β) α := by
  have hαBar0 : 0 ≤ αBar := le_trans hα0 hα
  have hβBar0 : 0 ≤ βBar := le_trans hβ0 hβ
  have hαBar1 : αBar ≤ 1 := by linarith
  rcases eq_or_lt_of_le hαBar0 with hαBarZero | hαBarPos
  · have hαZero : α = 0 := le_antisymm (by linarith) hα0
    have h1βZero : 1 - β = 0 := hsupp0 hαZero
    have hβOne : β = 1 := by linarith
    have hβBarOne : βBar = 1 := by linarith
    rw [← hαBarZero, hβBarOne, hαZero, hβOne]
  · rcases eq_or_lt_of_le hαBar1 with hαBarOne | hαBarLt1
    · have hβBarZero : βBar = 0 := by linarith
      have hβZero : β = 0 := le_antisymm (by linarith) hβ0
      rw [hαBarOne, hβBarZero, hβZero]
      have hself : binaryKL (1 - 0) 1 = 0 := by
        rw [binaryKL_eq_sub]
        norm_num
      rw [hself]
      exact binaryKL_nonneg (by norm_num) (by norm_num) hα0 (by linarith)
        (fun h => by have := hsupp0 h; linarith) (fun _ => by norm_num)
    · have hαPos : 0 < α := by
        rcases eq_or_lt_of_le hα0 with h0 | hpos
        · have h1β : 1 - β = 0 := hsupp0 h0.symm
          linarith
        · exact hpos
      have hstep1 : binaryKL (1 - β) αBar ≤ binaryKL (1 - β) α :=
        binaryKL_anti_right hαPos hα (by linarith) (by linarith)
      have hstep2 : binaryKL (1 - βBar) αBar ≤ binaryKL (1 - β) αBar :=
        binaryKL_mono_left hαBarPos (by linarith) (by linarith) (by linarith)
      exact le_trans hstep2 hstep1

/-! ## Part 2: Adaptive Finite-Horizon Sequential Test & Stopped-Leaf Law -/

/-- Causal adaptive sequential test over actions `Act` and observations `Obs`.
    Histories are stored in reverse chronological order (`o :: h`), and execution is
    forced to stop once remaining horizon reaches `0`. -/
structure SeqTest (Act Obs : Type) where
  /-- Early-stopping rule given reversed observation history `h`. -/
  stop : List Obs → Bool
  /-- Adaptive probe/action choice given reversed observation history `h`. -/
  act : List Obs → Act
  /-- Terminal decision at stop (`true` = reject `H₀` / alarm, `false` = accept `H₀`). -/
  decide : List Obs → Bool

/-- Finite set enumerating all syntactically stopped observation branches reachable from prefix
    `h` within remaining horizon `n` (including zero-weight branches under a given channel, which
    contribute `0` to `leafWeight`, `alarmProb`, `expectedStop`, and `leafKL`). -/
noncomputable def stoppedLeaves {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) : Finset (List Obs) :=
  Nat.rec (motive := fun _ => List Obs → Finset (List Obs))
    (fun h' => {h'})
    (fun _ ih h' =>
      if test.stop h' then {h'}
      else Finset.univ.biUnion fun o : Obs => ih (o :: h'))
    n h

theorem stoppedLeaves_zero {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) (h : List Obs) :
    stoppedLeaves test h 0 = {h} := rfl

theorem stoppedLeaves_succ {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    stoppedLeaves test h (n + 1) =
      if test.stop h then {h}
      else Finset.univ.biUnion fun o : Obs => stoppedLeaves test (o :: h) n := rfl

/-- Every stopped leaf reachable from `h` extends `h` chronologically (`h.reverse <+: leaf.reverse`). -/
theorem reverse_prefix_of_mem_stoppedLeaves {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h leaf : List Obs), leaf ∈ stoppedLeaves test h n →
      ∃ ext : List Obs, h.reverse ++ ext = leaf.reverse
  | 0, h, leaf, hmem => by
    rw [stoppedLeaves_zero, Finset.mem_singleton] at hmem
    exact ⟨[], by simp [hmem]⟩
  | n + 1, h, leaf, hmem => by
    rw [stoppedLeaves_succ] at hmem
    split_ifs at hmem with hstop
    · rw [Finset.mem_singleton] at hmem
      exact ⟨[], by simp [hmem]⟩
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
      obtain ⟨o, ho⟩ := hmem
      obtain ⟨ext, hext⟩ := reverse_prefix_of_mem_stoppedLeaves test n (o :: h) leaf ho
      refine ⟨o :: ext, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using hext

/-- Every stopped leaf reachable from `h` has length at least `h.length`. -/
theorem length_le_of_mem_stoppedLeaves {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) {n : ℕ} {h leaf : List Obs}
    (hmem : leaf ∈ stoppedLeaves test h n) :
    h.length ≤ leaf.length := by
  obtain ⟨ext, hext⟩ := reverse_prefix_of_mem_stoppedLeaves test n h leaf hmem
  have hlen : (h.reverse ++ ext).length = leaf.reverse.length := congrArg List.length hext
  simp only [List.length_append, List.length_reverse] at hlen
  omega

/-- Distinct next observations induce pairwise disjoint sets of stopped leaves. -/
theorem stoppedLeaves_disjoint {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) {o₁ o₂ : Obs} (hne : o₁ ≠ o₂) :
    Disjoint (stoppedLeaves test (o₁ :: h) n) (stoppedLeaves test (o₂ :: h) n) := by
  rw [Finset.disjoint_left]
  intro leaf hmem1 hmem2
  obtain ⟨ext1, hext1⟩ := reverse_prefix_of_mem_stoppedLeaves test n (o₁ :: h) leaf hmem1
  obtain ⟨ext2, hext2⟩ := reverse_prefix_of_mem_stoppedLeaves test n (o₂ :: h) leaf hmem2
  have h1 : h.reverse ++ (o₁ :: ext1) = leaf.reverse := by
    simpa [List.reverse_cons, List.append_assoc] using hext1
  have h2 : h.reverse ++ (o₂ :: ext2) = leaf.reverse := by
    simpa [List.reverse_cons, List.append_assoc] using hext2
  have hcons : o₁ :: ext1 = o₂ :: ext2 := List.append_cancel_left (h1.trans h2.symm)
  exact hne (List.cons.inj hcons).1

/-- Exact stopped-transcript probability mass assigned to `leaf : List Obs` starting from
    prefix `h` with remaining horizon `n` under channel `P`. -/
noncomputable def leafWeight {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) (leaf : List Obs) : ℝ :=
  Nat.rec (motive := fun _ => List Obs → List Obs → ℝ)
    (fun h' lf => if lf = h' then 1 else 0)
    (fun _ ih h' lf =>
      if test.stop h' then (if lf = h' then 1 else 0)
      else ∑ o : Obs, (P (test.act h')).w o * ih (o :: h') lf)
    n h leaf

theorem leafWeight_zero {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h leaf : List Obs) :
    leafWeight P test h 0 leaf = if leaf = h then 1 else 0 := rfl

theorem leafWeight_succ {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) (leaf : List Obs) :
    leafWeight P test h (n + 1) leaf =
      if test.stop h then (if leaf = h then 1 else 0)
      else ∑ o : Obs, (P (test.act h)).w o * leafWeight P test (o :: h) n leaf := rfl

/-- `leafWeight` vanishes identically outside `stoppedLeaves`. -/
theorem leafWeight_eq_zero_of_not_mem {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h leaf : List Obs), leaf ∉ stoppedLeaves test h n →
      leafWeight P test h n leaf = 0
  | 0, h, leaf, hnot => by
    rw [stoppedLeaves_zero, Finset.mem_singleton] at hnot
    rw [leafWeight_zero, if_neg hnot]
  | n + 1, h, leaf, hnot => by
    cases hstop : test.stop h
    · rw [stoppedLeaves_succ, hstop] at hnot
      simp only [Bool.false_eq_true, ↓reduceIte,
        Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hnot
      rw [leafWeight_succ, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun o _ => ?_
      rw [leafWeight_eq_zero_of_not_mem P test n (o :: h) leaf (hnot o), mul_zero]
    · rw [stoppedLeaves_succ, hstop] at hnot
      simp only [↓reduceIte, Finset.mem_singleton] at hnot
      rw [leafWeight_succ, hstop]
      simp [hnot]

/-- `leafWeight` is everywhere nonnegative. -/
theorem leafWeight_nonneg {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h leaf : List Obs), 0 ≤ leafWeight P test h n leaf
  | 0, h, leaf => by
    rw [leafWeight_zero]
    split_ifs <;> norm_num
  | n + 1, h, leaf => by
    cases hstop : test.stop h
    · rw [leafWeight_succ, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_nonneg fun o _ =>
        mul_nonneg ((P (test.act h)).nonneg o) (leafWeight_nonneg P test n (o :: h) leaf)
    · rw [leafWeight_succ, hstop]
      simp only [↓reduceIte]
      split_ifs <;> norm_num

/-- Along any live node (`test.stop h = false`) and any stopped leaf belonging to branch `o`,
    the leaf weight factors cleanly as `(P (test.act h)).w o * leafWeight P test (o :: h) n leaf`. -/
theorem leafWeight_step_of_mem {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    {h leaf : List Obs} {n : ℕ} {o : Obs}
    (hstop : test.stop h = false)
    (hmem : leaf ∈ stoppedLeaves test (o :: h) n) :
    leafWeight P test h (n + 1) leaf =
      (P (test.act h)).w o * leafWeight P test (o :: h) n leaf := by
  rw [leafWeight_succ, hstop]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single o]
  · intro o' _ hne
    have hdisj := stoppedLeaves_disjoint test h n hne.symm
    have hnot : leaf ∉ stoppedLeaves test (o' :: h) n :=
      Finset.disjoint_left.mp hdisj hmem
    rw [leafWeight_eq_zero_of_not_mem P test n (o' :: h) leaf hnot, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ o) hnot

/-- The stopped-leaf weights sum to `1` over `stoppedLeaves test h n`. -/
theorem sum_leafWeight_eq_one {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs),
      ∑ leaf ∈ stoppedLeaves test h n, leafWeight P test h n leaf = 1
  | 0, h => by
    simp [stoppedLeaves_zero, leafWeight_zero]
  | n + 1, h => by
    rw [stoppedLeaves_succ]
    cases hstop : test.stop h
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_biUnion fun o₁ _ o₂ _ hne => stoppedLeaves_disjoint test h n hne]
      calc ∑ o : Obs, ∑ leaf ∈ stoppedLeaves test (o :: h) n, leafWeight P test h (n + 1) leaf
          = ∑ o : Obs, ∑ leaf ∈ stoppedLeaves test (o :: h) n,
              (P (test.act h)).w o * leafWeight P test (o :: h) n leaf := by
            refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun leaf hmem => ?_
            exact leafWeight_step_of_mem P test hstop hmem
        _ = ∑ o : Obs, (P (test.act h)).w o *
              ∑ leaf ∈ stoppedLeaves test (o :: h) n, leafWeight P test (o :: h) n leaf := by
            refine Finset.sum_congr rfl fun o _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ o : Obs, (P (test.act h)).w o * 1 := by
            refine Finset.sum_congr rfl fun o _ => ?_
            rw [sum_leafWeight_eq_one P test n (o :: h)]
        _ = 1 := by
            simp only [mul_one]
            exact (P (test.act h)).sum_eq_one
    · simp [leafWeight_succ, hstop]

/-- Actionwise absolute continuity lifts to exact absolute continuity on stopped-leaf laws. -/
theorem leafWeight_absCont {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h leaf : List Obs),
      leafWeight P₀ test h n leaf = 0 → leafWeight P₁ test h n leaf = 0
  | 0, h, leaf, hz => by
    simpa [leafWeight_zero] using hz
  | n + 1, h, leaf, hz => by
    cases hstop : test.stop h
    · by_cases hmem : leaf ∈ stoppedLeaves test h (n + 1)
      · rw [stoppedLeaves_succ, hstop] at hmem
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at hmem
        obtain ⟨o, ho⟩ := hmem
        rw [leafWeight_step_of_mem P₀ test hstop ho] at hz
        rw [leafWeight_step_of_mem P₁ test hstop ho]
        rcases mul_eq_zero.mp hz with hpo | hwo
        · rw [hAC (test.act h) o hpo, zero_mul]
        · rw [leafWeight_absCont P₁ P₀ hAC test n (o :: h) leaf hwo, mul_zero]
      · exact leafWeight_eq_zero_of_not_mem P₁ test (n + 1) h leaf hmem
    · rw [leafWeight_succ, hstop] at hz ⊢
      simpa using hz

/-- Exact recursive alarm probability (`decide = true`) starting from prefix `h` with
    remaining horizon `n` under channel `P`. -/
noncomputable def alarmProb {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => List Obs → ℝ)
    (fun h' => if test.decide h' then 1 else 0)
    (fun _ ih h' =>
      if test.stop h' then (if test.decide h' then 1 else 0)
      else ∑ o : Obs, (P (test.act h')).w o * ih (o :: h'))
    n h

theorem alarmProb_zero {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) :
    alarmProb P test h 0 = if test.decide h then 1 else 0 := rfl

theorem alarmProb_succ {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) :
    alarmProb P test h (n + 1) =
      if test.stop h then (if test.decide h then 1 else 0)
      else ∑ o : Obs, (P (test.act h)).w o * alarmProb P test (o :: h) n := rfl

/-- The recursive alarm probability equals the exact stopped-leaf probability of `{decide = true}`. -/
theorem alarmProb_eq_sum_stoppedLeaves {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs),
      alarmProb P test h n =
        ∑ leaf ∈ stoppedLeaves test h n, if test.decide leaf then leafWeight P test h n leaf else 0
  | 0, h => by
    simp [alarmProb_zero, stoppedLeaves_zero, leafWeight_zero]
  | n + 1, h => by
    cases hstop : test.stop h
    · rw [alarmProb_succ, stoppedLeaves_succ, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_biUnion fun o₁ _ o₂ _ hne => stoppedLeaves_disjoint test h n hne]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [alarmProb_eq_sum_stoppedLeaves P test n (o :: h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun leaf hmem => ?_
      rw [leafWeight_step_of_mem P test hstop hmem]
      split_ifs <;> ring
    · simp [alarmProb_succ, stoppedLeaves_succ, leafWeight_succ, hstop]

/-- Complement alarm probability `1 - alarmProb` equals the exact stopped-leaf probability of
    `{decide = false}`. -/
theorem one_sub_alarmProb_eq_sum_stoppedLeaves {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) :
    1 - alarmProb P test h n =
      ∑ leaf ∈ stoppedLeaves test h n,
        if test.decide leaf = false then leafWeight P test h n leaf else 0 := by
  have htot := sum_leafWeight_eq_one P test n h
  rw [alarmProb_eq_sum_stoppedLeaves P test n h]
  have hsplit :
      (∑ leaf ∈ stoppedLeaves test h n, if test.decide leaf then leafWeight P test h n leaf else 0) +
      (∑ leaf ∈ stoppedLeaves test h n,
        if test.decide leaf = false then leafWeight P test h n leaf else 0) =
      ∑ leaf ∈ stoppedLeaves test h n, leafWeight P test h n leaf := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun leaf _ => ?_
    cases test.decide leaf <;> simp
  linarith

theorem alarmProb_nonneg {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) :
    0 ≤ alarmProb P test h n := by
  rw [alarmProb_eq_sum_stoppedLeaves]
  exact Finset.sum_nonneg fun leaf _ => by
    split_ifs
    · exact leafWeight_nonneg P test n h leaf
    · exact le_rfl

theorem alarmProb_le_one {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) :
    alarmProb P test h n ≤ 1 := by
  have hcomp : 0 ≤ 1 - alarmProb P test h n := by
    rw [one_sub_alarmProb_eq_sum_stoppedLeaves]
    exact Finset.sum_nonneg fun leaf _ => by
      split_ifs
      · exact leafWeight_nonneg P test n h leaf
      · exact le_rfl
  linarith

/-- Under actionwise absolute continuity, zero false-alarm probability forces zero alarm
    probability under `P₁`. -/
theorem alarmProb_zero_of_zero {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ)
    (hz : alarmProb P₀ test h n = 0) :
    alarmProb P₁ test h n = 0 := by
  rw [alarmProb_eq_sum_stoppedLeaves] at hz ⊢
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun leaf _ => by
    split_ifs
    · exact leafWeight_nonneg P₀ test n h leaf
    · exact le_rfl).mp hz
  refine Finset.sum_eq_zero fun leaf hmem => ?_
  have hl := hall leaf hmem
  split_ifs at hl ⊢
  · exact leafWeight_absCont P₁ P₀ hAC test n h leaf hl
  · rfl

/-- Under actionwise absolute continuity, unit alarm probability under `P₀` forces unit alarm
    probability under `P₁`. -/
theorem alarmProb_one_of_one {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ)
    (h1 : alarmProb P₀ test h n = 1) :
    alarmProb P₁ test h n = 1 := by
  have hcomp0 : 1 - alarmProb P₀ test h n = 0 := by linarith
  rw [one_sub_alarmProb_eq_sum_stoppedLeaves] at hcomp0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun leaf _ => by
    split_ifs
    · exact leafWeight_nonneg P₀ test n h leaf
    · exact le_rfl).mp hcomp0
  have hcomp1 : 1 - alarmProb P₁ test h n = 0 := by
    rw [one_sub_alarmProb_eq_sum_stoppedLeaves]
    refine Finset.sum_eq_zero fun leaf hmem => ?_
    have hl := hall leaf hmem
    split_ifs at hl ⊢
    · exact leafWeight_absCont P₁ P₀ hAC test n h leaf hl
    · rfl
  linarith

/-- Exact recursive expected remaining stopping time starting from prefix `h` with remaining
    horizon `n` under channel `P`. -/
noncomputable def expectedStop {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => List Obs → ℝ)
    (fun _ => 0)
    (fun _ ih h' =>
      if test.stop h' then 0
      else 1 + ∑ o : Obs, (P (test.act h')).w o * ih (o :: h'))
    n h

theorem expectedStop_zero {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) :
    expectedStop P test h 0 = 0 := rfl

theorem expectedStop_succ {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) :
    expectedStop P test h (n + 1) =
      if test.stop h then 0
      else 1 + ∑ o : Obs, (P (test.act h)).w o * expectedStop P test (o :: h) n := rfl

/-- Expected remaining stopping time is nonnegative. -/
theorem expectedStop_nonneg {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs), 0 ≤ expectedStop P test h n
  | 0, _ => le_rfl
  | n + 1, h => by
    rw [expectedStop_succ]
    split_ifs
    · exact le_rfl
    · have hsum : 0 ≤ ∑ o : Obs, (P (test.act h)).w o * expectedStop P test (o :: h) n :=
        Finset.sum_nonneg fun o _ =>
          mul_nonneg ((P (test.act h)).nonneg o) (expectedStop_nonneg P test n (o :: h))
      linarith

/-- The recursive expected stopping time equals the exact stopped-leaf expectation of additional
    observations `(leaf.length - h.length)`. -/
theorem expectedStop_eq_sum_stoppedLeaves {Act Obs : Type} [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs),
      expectedStop P test h n =
        ∑ leaf ∈ stoppedLeaves test h n,
          ((leaf.length - h.length : ℕ) : ℝ) * leafWeight P test h n leaf
  | 0, h => by
    simp [expectedStop_zero, stoppedLeaves_zero, leafWeight_zero]
  | n + 1, h => by
    cases hstop : test.stop h
    · rw [expectedStop_succ, stoppedLeaves_succ, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_biUnion fun o₁ _ o₂ _ hne => stoppedLeaves_disjoint test h n hne]
      have hbranch : ∀ o : Obs,
          ∑ leaf ∈ stoppedLeaves test (o :: h) n,
            ((leaf.length - h.length : ℕ) : ℝ) * leafWeight P test h (n + 1) leaf =
          (P (test.act h)).w o * (1 + expectedStop P test (o :: h) n) := by
        intro o
        have hstep : ∑ leaf ∈ stoppedLeaves test (o :: h) n,
            ((leaf.length - h.length : ℕ) : ℝ) * leafWeight P test h (n + 1) leaf =
            ∑ leaf ∈ stoppedLeaves test (o :: h) n,
              (P (test.act h)).w o *
                ((1 + ((leaf.length - (o :: h).length : ℕ) : ℝ)) *
                  leafWeight P test (o :: h) n leaf) := by
          refine Finset.sum_congr rfl fun leaf hmem => ?_
          rw [leafWeight_step_of_mem P test hstop hmem]
          have hlen : (o :: h).length ≤ leaf.length :=
            length_le_of_mem_stoppedLeaves test hmem
          have hnat : leaf.length - h.length = 1 + (leaf.length - (o :: h).length) := by
            simp only [List.length_cons] at hlen ⊢
            omega
          rw [hnat]
          push_cast
          ring
        rw [hstep, ← Finset.mul_sum]
        congr 1
        have hsplit : ∑ leaf ∈ stoppedLeaves test (o :: h) n,
            (1 + ((leaf.length - (o :: h).length : ℕ) : ℝ)) *
              leafWeight P test (o :: h) n leaf =
            (∑ leaf ∈ stoppedLeaves test (o :: h) n, leafWeight P test (o :: h) n leaf) +
            ∑ leaf ∈ stoppedLeaves test (o :: h) n,
              ((leaf.length - (o :: h).length : ℕ) : ℝ) * leafWeight P test (o :: h) n leaf := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun leaf _ => by ring
        rw [hsplit, sum_leafWeight_eq_one P test n (o :: h),
          ← expectedStop_eq_sum_stoppedLeaves P test n (o :: h)]
      rw [Finset.sum_congr rfl fun o _ => hbranch o]
      have hdist : ∑ o : Obs, (P (test.act h)).w o * (1 + expectedStop P test (o :: h) n) =
          (∑ o : Obs, (P (test.act h)).w o) +
          ∑ o : Obs, (P (test.act h)).w o * expectedStop P test (o :: h) n := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun o _ => by ring
      rw [hdist, (P (test.act h)).sum_eq_one]
    · simp [expectedStop_succ, stoppedLeaves_succ, leafWeight_succ, hstop]

/-! ## Part 3: Exact Adaptive KL Chain Rule & Tree-KL Upper Bound (Theorem 1) -/

/-- Exact leaf-level KL divergence between the stopped-transcript distributions induced by
    `P₁` and `P₀` from prefix `h` within remaining horizon `n`. -/
noncomputable def leafKL {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) : ℝ :=
  Becoming.FreeEnergy.divergence (stoppedLeaves test h n)
    (leafWeight P₁ test h n) (leafWeight P₀ test h n)

/-- Recursive adaptive chain-rule KL expectation accumulated along live prefixes of `test`. -/
noncomputable def treeKL {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => List Obs → ℝ)
    (fun _ => 0)
    (fun _ ih h' =>
      if test.stop h' then 0
      else actionKL P₁ P₀ (test.act h') +
        ∑ o : Obs, (P₁ (test.act h')).w o * ih (o :: h'))
    n h

theorem treeKL_zero {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (test : SeqTest Act Obs) (h : List Obs) :
    treeKL P₁ P₀ test h 0 = 0 := rfl

theorem treeKL_succ {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    treeKL P₁ P₀ test h (n + 1) =
      if test.stop h then 0
      else actionKL P₁ P₀ (test.act h) +
        ∑ o : Obs, (P₁ (test.act h)).w o * treeKL P₁ P₀ test (o :: h) n := rfl

/-- **Theorem 1a (Exact Adaptive KL Chain Rule):**
    Under actionwise absolute continuity, the leaf-level KL divergence between stopped-transcript
    laws equals the recursive expected cumulative per-action KL along live prefixes. -/
theorem adaptive_kl_chain_rule {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs),
      leafKL P₁ P₀ test h n = treeKL P₁ P₀ test h n
  | 0, h => by
    simp [leafKL, treeKL_zero, Becoming.FreeEnergy.divergence, stoppedLeaves_zero, leafWeight_zero]
  | n + 1, h => by
    cases hstop : test.stop h
    · unfold leafKL Becoming.FreeEnergy.divergence
      rw [stoppedLeaves_succ, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_biUnion fun o₁ _ o₂ _ hne => stoppedLeaves_disjoint test h n hne]
      have hbranch : ∀ o : Obs,
          ∑ leaf ∈ stoppedLeaves test (o :: h) n,
            leafWeight P₁ test h (n + 1) leaf *
              (Real.log (leafWeight P₁ test h (n + 1) leaf) -
                Real.log (leafWeight P₀ test h (n + 1) leaf)) =
          (P₁ (test.act h)).w o *
              (Real.log ((P₁ (test.act h)).w o) - Real.log ((P₀ (test.act h)).w o)) +
            (P₁ (test.act h)).w o * treeKL P₁ P₀ test (o :: h) n := by
        intro o
        have hterm : ∀ leaf ∈ stoppedLeaves test (o :: h) n,
            leafWeight P₁ test h (n + 1) leaf *
              (Real.log (leafWeight P₁ test h (n + 1) leaf) -
                Real.log (leafWeight P₀ test h (n + 1) leaf)) =
            leafWeight P₁ test (o :: h) n leaf *
              ((P₁ (test.act h)).w o *
                (Real.log ((P₁ (test.act h)).w o) - Real.log ((P₀ (test.act h)).w o))) +
            (P₁ (test.act h)).w o *
              (leafWeight P₁ test (o :: h) n leaf *
                (Real.log (leafWeight P₁ test (o :: h) n leaf) -
                  Real.log (leafWeight P₀ test (o :: h) n leaf))) := by
          intro leaf hmem
          rw [leafWeight_step_of_mem P₁ test hstop hmem,
            leafWeight_step_of_mem P₀ test hstop hmem]
          by_cases hp1 : (P₁ (test.act h)).w o = 0
          · simp [hp1]
          · by_cases hw1 : leafWeight P₁ test (o :: h) n leaf = 0
            · simp [hw1]
            · have hp0 : (P₀ (test.act h)).w o ≠ 0 := fun h0 => hp1 (hAC (test.act h) o h0)
              have hw0 : leafWeight P₀ test (o :: h) n leaf ≠ 0 :=
                fun h0 => hw1 (leafWeight_absCont P₁ P₀ hAC test n (o :: h) leaf h0)
              rw [Real.log_mul hp1 hw1, Real.log_mul hp0 hw0]
              ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_leafWeight_eq_one P₁ test n (o :: h), one_mul, ← Finset.mul_sum]
        have hih := adaptive_kl_chain_rule P₁ P₀ hAC test n (o :: h)
        unfold leafKL Becoming.FreeEnergy.divergence at hih
        rw [hih]
      rw [Finset.sum_congr rfl fun o _ => hbranch o, Finset.sum_add_distrib]
      rw [treeKL_succ, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte, actionKL, Becoming.FreeEnergy.divergence]
    · simp [leafKL, treeKL_succ, Becoming.FreeEnergy.divergence, stoppedLeaves_succ,
        leafWeight_succ, hstop]

/-- **Theorem 1b (Tree-KL Upper Bound by Expected Stop × Max Action KL):**
    The recursive adaptive chain-rule KL is bounded above by expected stopping time under `P₁`
    times the maximal single-step action KL divergence. -/
theorem treeKL_le_expectedStop_mul_maxActionKL {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs),
      treeKL P₁ P₀ test h n ≤ expectedStop P₁ test h n * maxActionKL P₁ P₀
  | 0, h => by
    rw [treeKL_zero, expectedStop_zero, zero_mul]
  | n + 1, h => by
    rw [treeKL_succ, expectedStop_succ]
    cases hstop : test.stop h
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      have hact : actionKL P₁ P₀ (test.act h) ≤ maxActionKL P₁ P₀ :=
        actionKL_le_maxActionKL P₁ P₀ (test.act h)
      have hsum :
          ∑ o : Obs, (P₁ (test.act h)).w o * treeKL P₁ P₀ test (o :: h) n ≤
          ∑ o : Obs, (P₁ (test.act h)).w o *
            (expectedStop P₁ test (o :: h) n * maxActionKL P₁ P₀) :=
        Finset.sum_le_sum fun o _ =>
          mul_le_mul_of_nonneg_left
            (treeKL_le_expectedStop_mul_maxActionKL P₁ P₀ test n (o :: h))
            ((P₁ (test.act h)).nonneg o)
      have hfac :
          ∑ o : Obs, (P₁ (test.act h)).w o *
            (expectedStop P₁ test (o :: h) n * maxActionKL P₁ P₀) =
          (∑ o : Obs, (P₁ (test.act h)).w o * expectedStop P₁ test (o :: h) n) *
            maxActionKL P₁ P₀ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun o _ => by ring
      calc actionKL P₁ P₀ (test.act h) +
              ∑ o : Obs, (P₁ (test.act h)).w o * treeKL P₁ P₀ test (o :: h) n
          ≤ maxActionKL P₁ P₀ +
              (∑ o : Obs, (P₁ (test.act h)).w o * expectedStop P₁ test (o :: h) n) *
                maxActionKL P₁ P₀ := by linarith
        _ = (1 + ∑ o : Obs, (P₁ (test.act h)).w o * expectedStop P₁ test (o :: h) n) *
              maxActionKL P₁ P₀ := by ring
    · rw [if_pos rfl, if_pos rfl, zero_mul]

/-- Combined leaf-level KL bound directly joining the exact stopped-transcript divergence to
    `expectedStop * maxActionKL`. -/
theorem leafKL_le_expectedStop_mul_maxActionKL {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    leafKL P₁ P₀ test h n ≤ expectedStop P₁ test h n * maxActionKL P₁ P₀ := by
  rw [adaptive_kl_chain_rule P₁ P₀ hAC test n h]
  exact treeKL_le_expectedStop_mul_maxActionKL P₁ P₀ test n h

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
    unfold leafKL Becoming.FreeEnergy.divergence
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
      bernWeight] at h ⊢ <;>
    norm_num at h

theorem active_probe_actionKL_eq :
    actionKL activeChannel1 activeChannel0 true = (1 / 2 : ℝ) * Real.log 3 := by
  unfold actionKL Becoming.FreeEnergy.divergence
  simp only [activeChannel1, activeChannel0, probeDist1, probeDist0, bernFinDist, bernWeight,
    Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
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
    simp [alarmProb_zero, oneStepProbeTest, activeChannel0, probeDist0, bernFinDist, bernWeight]
  have hβ1 : 1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 := by
    have h1 : alarmProb activeChannel1 oneStepProbeTest [] 1 = 3 / 4 := by
      rw [alarmProb_succ]
      simp [alarmProb_zero, oneStepProbeTest, activeChannel1, probeDist1, bernFinDist, bernWeight]
    linarith
  have hstop1 : expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 := by
    rw [expectedStop_succ]
    simp [expectedStop_zero, oneStepProbeTest]
  have hbin : binaryKL (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 3 := by
    have hsub : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
    rw [hsub]
    simpa [actionKL, activeChannel1, activeChannel0, probeDist1, probeDist0, bernFinDist,
      binaryKL] using active_probe_actionKL_eq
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
      bernWeight] at h ⊢ <;>
    linarith

/-- On the active private probe `true`, the single-step KL divergence equals `binaryKL (1 / 2) e > 0`. -/
theorem calibratedProbe_active_actionKL_eq {e : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) :
    actionKL calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) true = binaryKL (1 / 2) e ∧
    0 < binaryKL (1 / 2) e := by
  have hEq : actionKL calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1) true =
      binaryKL (1 / 2) e := by
    unfold actionKL binaryKL
    simp [calibratedProbeChannel0, calibratedProbeChannel1, fairCoin, bernFinDist]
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
      (fun _ => by simp [calibratedProbeChannel0, bernFinDist, bernWeight]) T⟩
  rw [← hmax]
  exact wald_chernoff_lower_bound calibratedProbeChannel1 (calibratedProbeChannel0 e he0 he1)
    hAC test T hα' hβ' hsum hklPos

end ConstructiveSynthesis.WaldChernoff
