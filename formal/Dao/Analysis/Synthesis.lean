import Dao.Core.Meta
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.JointKernel
import Dao.Analysis.Probability
import Dao.Analysis.Dynamics
import Mathlib.Order.FixedPoints
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Constructive Synthesis: Anytime Martingale Bounds, Detection & Fixed-Point Synthesis (`Dao.Analysis.Synthesis`)

Rank-1 constructive synthesis substrate over `Dao.Core.*`, `Dao.Analysis.{Probability,Dynamics}`,
and `Mathlib` (`0 sorryAx`, standard axioms only):
1. **Anytime-Valid Ville Supermartingale Inequality (`anytimeVilleInequality`,
   `anytimeVilleSharpnessWitness`):** finite-horizon probability trees, prefix first-crossing
   stopping, stopped wealth supermartingale preservation, anytime-valid maximal inequality, and
   exact sharpness attainment (`[0, 1)` Bernoulli witness).
2. **Exponential Barrier Crossing via Donsker–Varadhan (`crossingLeExpOfDv`):**
   Cramér–Lundberg-type exponential supermartingale crossing bound derived from the
   Donsker–Varadhan risk-sensitive and variational KL premises, plus additive-slack and
   biased-walk specializations.
3. **Active Sequential Detection & Wald–Chernoff Lower Bound (`waldChernoffLowerBound`,
   `passiveVsActiveSeparation`):** adaptive sequential tests, stopped-leaf laws, exact adaptive
   KL chain rule (`adaptiveKlChainRule`), binary KL data-processing inequality, expected
   sample-time lower bound, and sharp passive-blindness vs. active-probe separation.
4. **Abreu–Pearce–Stacchetti (APS) Self-Generation Fixed-Point Equivalence (`memSelfGenIffPpe`):**
   Knaster–Tarski greatest self-generating set `SelfGenSet`, one-shot deviation principle,
   recursive PPE strategy extraction, and exact fixed-point characterization refining
   `Dao.Core.Kernel.Fixpoint.gfpFixed`.
5. **Partial-Observation Belief Synthesis (`winningBeliefIffSafePolicy`):**
   knowledge-game greatest fixed point `WinningBelief`, pure observation-history policy
   soundness/completeness, closed-loop `Dao.Core.Kernel.Fixpoint.ViabilityKernel` / `Gfp` bridge
   refining `Dao.Core.Kernel.Fixpoint.kernelIffGfp`, and finite-state `2 ^ |X|` stabilization.
-/

namespace Dao.Analysis.Synthesis

open scoped BigOperators
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Analysis.Probability

section StochasticSynthesis

open Classical

/-! ## 1. Anytime-Valid Ville Supermartingale Inequality -/

/-- Conditional expectation of `f` over the next `n` steps of transition kernel `K`,
starting from reverse-chronological history `h`. -/
noncomputable def treeExp {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (f : List Obs → ℝ) (h : List Obs) (n : ℕ) : ℝ :=
  Nat.rec f (fun _ ih h' => ∑ o : Obs, (K h').w o * ih (o :: h')) n h

theorem treeExpZero {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (f : List Obs → ℝ) (h : List Obs) :
    treeExp K f h 0 = f h :=
  rfl

theorem treeExpSucc {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (f : List Obs → ℝ) (h : List Obs) (n : ℕ) :
    treeExp K f h (n + 1) = ∑ o : Obs, (K h).w o * treeExp K f (o :: h) n :=
  rfl

theorem treeExpConst {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (c : ℝ) (h : List Obs) (n : ℕ) :
    treeExp K (fun _ => c) h n = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [treeExpSucc]
    simp only [ih, ← Finset.sum_mul, (K h).sumEqOne, one_mul]

theorem treeExpOne {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (h : List Obs) (n : ℕ) :
    treeExp K (fun _ => 1) h n = 1 :=
  treeExpConst K 1 h n

theorem treeExpMono {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) {f g : List Obs → ℝ} (hfg : ∀ h', f h' ≤ g h')
    (h : List Obs) (n : ℕ) :
    treeExp K f h n ≤ treeExp K g h n := by
  induction n generalizing h with
  | zero => exact hfg h
  | succ n ih =>
    rw [treeExpSucc, treeExpSucc]
    exact Finset.sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (ih (o :: h)) ((K h).nonneg o)

theorem treeExpCongr {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) {f g : List Obs → ℝ} (hfg : ∀ h', f h' = g h')
    (h : List Obs) (n : ℕ) :
    treeExp K f h n = treeExp K g h n := by
  induction n generalizing h with
  | zero => exact hfg h
  | succ n ih =>
    rw [treeExpSucc, treeExpSucc]
    exact Finset.sum_congr rfl fun o _ => by rw [ih (o :: h)]

theorem treeExpNonneg {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) {f : List Obs → ℝ} (hf : ∀ h', 0 ≤ f h')
    (h : List Obs) (n : ℕ) :
    0 ≤ treeExp K f h n := by
  calc (0 : ℝ) = treeExp K (fun _ => 0) h n := (treeExpConst K 0 h n).symm
    _ ≤ treeExp K f h n := treeExpMono K hf h n

theorem treeExpSmul {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (c : ℝ) (f : List Obs → ℝ) (h : List Obs) (n : ℕ) :
    treeExp K (fun h' => c * f h') h n = c * treeExp K f h n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [treeExpSucc, treeExpSucc]
    simp only [ih]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    ring

/-- Probability of history predicate `E` after `n` transitions from history `h`. -/
noncomputable def treeProb {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (E : List Obs → Prop) (h : List Obs) (n : ℕ) : ℝ :=
  treeExp K (fun h' => if E h' then 1 else 0) h n

theorem treeProbNonneg {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (E : List Obs → Prop) (h : List Obs) (n : ℕ) :
    0 ≤ treeProb K E h n :=
  treeExpNonneg K (fun h' => by split_ifs <;> norm_num) h n

theorem treeProbLeOne {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (E : List Obs → Prop) (h : List Obs) (n : ℕ) :
    treeProb K E h n ≤ 1 := by
  calc treeProb K E h n ≤ treeExp K (fun _ => 1) h n :=
        treeExpMono K (fun h' => by split_ifs <;> norm_num) h n
    _ = 1 := treeExpOne K h n

theorem treeProbCongr {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) {E₁ E₂ : List Obs → Prop} (hE : ∀ h', E₁ h' ↔ E₂ h')
    (h : List Obs) (n : ℕ) :
    treeProb K E₁ h n = treeProb K E₂ h n :=
  treeExpCongr K (fun h' => by simp only [hE h']) h n

/-- `crossed M thresh h` holds iff the adapted process `M` reached or exceeded `thresh`
at some prefix along history `h` (including time `0` at `[]`). -/
def crossed {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ) (h : List Obs) : Prop :=
  List.rec (thresh ≤ M []) (fun o h' ih => ih ∨ thresh ≤ M (o :: h')) h

theorem crossedStepMono {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hc : crossed M thresh h) (o : Obs) :
    crossed M thresh (o :: h) :=
  Or.inl hc

theorem crossedCongrIff {Obs : Type*} {M₁ M₂ : List Obs → ℝ} {thresh₁ thresh₂ : ℝ}
    (hiff : ∀ h, thresh₁ ≤ M₁ h ↔ thresh₂ ≤ M₂ h) (h : List Obs) :
    crossed M₁ thresh₁ h ↔ crossed M₂ thresh₂ h := by
  induction h with
  | nil => exact hiff []
  | cons _ _ ih => exact or_congr ih (hiff _)

/-- Process `M` frozen at its first crossing of `thresh`. -/
noncomputable def stoppedWealth {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    (h : List Obs) : ℝ :=
  List.rec (M []) (fun o h' ih => if crossed M thresh h' then ih else M (o :: h')) h

theorem stoppedWealthCons {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    (o : Obs) (h : List Obs) :
    stoppedWealth M thresh (o :: h) =
      if crossed M thresh h then stoppedWealth M thresh h else M (o :: h) :=
  rfl

theorem stoppedWealthOfNotCrossed {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hnc : ¬ crossed M thresh h) :
    stoppedWealth M thresh h = M h := by
  cases h with
  | nil => rfl
  | cons o h' =>
    have hnc' : ¬ crossed M thresh h' := fun hc => hnc (Or.inl hc)
    rw [stoppedWealthCons, if_neg hnc']

theorem stoppedWealthStepOfCrossed {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hc : crossed M thresh h) (o : Obs) :
    stoppedWealth M thresh (o :: h) = stoppedWealth M thresh h := by
  rw [stoppedWealthCons, if_pos hc]

theorem stoppedWealthStepOfNotCrossed {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hnc : ¬ crossed M thresh h) (o : Obs) :
    stoppedWealth M thresh (o :: h) = M (o :: h) := by
  rw [stoppedWealthCons, if_neg hnc]

theorem threshLeStoppedWealthOfCrossed {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    {h : List Obs} (hc : crossed M thresh h) :
    thresh ≤ stoppedWealth M thresh h := by
  induction h with
  | nil => exact hc
  | cons o h' ih =>
    by_cases hc' : crossed M thresh h'
    · rw [stoppedWealthStepOfCrossed M thresh hc' o]
      exact ih hc'
    · rw [stoppedWealthStepOfNotCrossed M thresh hc' o]
      exact hc.resolve_left hc'

theorem stoppedWealthNonneg {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    (hnonneg : ∀ h, 0 ≤ M h) (h : List Obs) :
    0 ≤ stoppedWealth M thresh h := by
  induction h with
  | nil => exact hnonneg []
  | cons o h' ih =>
    rw [stoppedWealthCons]
    split_ifs
    · exact ih
    · exact hnonneg (o :: h')

theorem threshMulIndicatorLeStoppedWealth {Obs : Type*} (M : List Obs → ℝ) (thresh : ℝ)
    (hnonneg : ∀ h, 0 ≤ M h) (h : List Obs) :
    thresh * (if crossed M thresh h then (1 : ℝ) else 0) ≤ stoppedWealth M thresh h := by
  by_cases hc : crossed M thresh h
  · rw [if_pos hc, mul_one]
    exact threshLeStoppedWealthOfCrossed M thresh hc
  · rw [if_neg hc, mul_zero]
    exact stoppedWealthNonneg M thresh hnonneg h

/-- Nonnegative supermartingale predicate on a history-dependent finite Markov tree `K`. -/
def IsNonnegSupermartingale {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (M : List Obs → ℝ) : Prop :=
  (∀ h, 0 ≤ M h) ∧ (∀ h, ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h)

theorem stoppedWealthSupermartingaleStep {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (M : List Obs → ℝ) (thresh : ℝ)
    (hlive : ∀ h, ¬ crossed M thresh h → ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h)
    (h : List Obs) :
    ∑ o : Obs, (K h).w o * stoppedWealth M thresh (o :: h) ≤ stoppedWealth M thresh h := by
  by_cases hc : crossed M thresh h
  · calc ∑ o : Obs, (K h).w o * stoppedWealth M thresh (o :: h)
        = ∑ o : Obs, (K h).w o * stoppedWealth M thresh h :=
          Finset.sum_congr rfl fun o _ => by rw [stoppedWealthStepOfCrossed M thresh hc o]
      _ = (∑ o : Obs, (K h).w o) * stoppedWealth M thresh h := (Finset.sum_mul _ _ _).symm
      _ = stoppedWealth M thresh h := by rw [(K h).sumEqOne, one_mul]
      _ ≤ stoppedWealth M thresh h := le_rfl
  · calc ∑ o : Obs, (K h).w o * stoppedWealth M thresh (o :: h)
        = ∑ o : Obs, (K h).w o * M (o :: h) :=
          Finset.sum_congr rfl fun o _ => by rw [stoppedWealthStepOfNotCrossed M thresh hc o]
      _ ≤ M h := hlive h hc
      _ = stoppedWealth M thresh h := (stoppedWealthOfNotCrossed M thresh hc).symm

theorem treeExpLeOfAdditiveSlack {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (S : List Obs → ℝ) (ε : ℝ)
    (hstep : ∀ h, ∑ o : Obs, (K h).w o * S (o :: h) ≤ S h + ε)
    (h : List Obs) (n : ℕ) :
    treeExp K S h n ≤ S h + (n : ℝ) * ε := by
  induction n generalizing h with
  | zero => simp [treeExpZero]
  | succ n ih =>
    calc treeExp K S h (n + 1)
        = ∑ o : Obs, (K h).w o * treeExp K S (o :: h) n := rfl
      _ ≤ ∑ o : Obs, (K h).w o * (S (o :: h) + (n : ℝ) * ε) :=
          Finset.sum_le_sum fun o _ =>
            mul_le_mul_of_nonneg_left (ih (o :: h)) ((K h).nonneg o)
      _ = (∑ o : Obs, (K h).w o * S (o :: h)) +
            (∑ o : Obs, (K h).w o) * ((n : ℝ) * ε) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ o : Obs, (K h).w o * S (o :: h)) + (n : ℝ) * ε := by
          rw [(K h).sumEqOne, one_mul]
      _ ≤ (S h + ε) + (n : ℝ) * ε := by linarith [hstep h]
      _ = S h + ((n + 1 : ℕ) : ℝ) * ε := by push_cast; ring

theorem treeExpLeOfSupermartingale {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (S : List Obs → ℝ)
    (hstep : ∀ h, ∑ o : Obs, (K h).w o * S (o :: h) ≤ S h)
    (h : List Obs) (n : ℕ) :
    treeExp K S h n ≤ S h := by
  have h0 := treeExpLeOfAdditiveSlack K S 0
    (fun h' => by simpa only [add_zero] using hstep h') h n
  simpa only [mul_zero, add_zero] using h0

theorem treeExpStoppedLe {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (M : List Obs → ℝ) (thresh : ℝ)
    (hlive : ∀ h, ¬ crossed M thresh h → ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h)
    (T : ℕ) :
    treeExp K (stoppedWealth M thresh) [] T ≤ M [] :=
  treeExpLeOfSupermartingale K (stoppedWealth M thresh)
    (stoppedWealthSupermartingaleStep K M thresh hlive) [] T

theorem villeInequalityLive {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (M : List Obs → ℝ) {thresh : ℝ} (hthresh : 0 < thresh)
    (hnonneg : ∀ h, 0 ≤ M h)
    (hlive : ∀ h, ¬ crossed M thresh h → ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h)
    (T : ℕ) :
    treeProb K (crossed M thresh) [] T ≤ M [] / thresh := by
  have hmul : thresh * treeProb K (crossed M thresh) [] T ≤ M [] := by
    calc thresh * treeProb K (crossed M thresh) [] T
        = treeExp K (fun h => thresh * (if crossed M thresh h then (1 : ℝ) else 0)) [] T :=
          (treeExpSmul K thresh (fun h => if crossed M thresh h then (1 : ℝ) else 0) [] T).symm
      _ ≤ treeExp K (stoppedWealth M thresh) [] T :=
          treeExpMono K (threshMulIndicatorLeStoppedWealth M thresh hnonneg) [] T
      _ ≤ M [] := treeExpStoppedLe K M thresh hlive T
  exact (le_div_iff₀ hthresh).mpr (by linarith)

theorem anytimeVilleInequalityLive {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (M : List Obs → ℝ) {α : ℝ} (hα : 0 < α)
    (hnonneg : ∀ h, 0 ≤ M h) (hinit : M [] ≤ 1)
    (hlive : ∀ h, ¬ crossed M (1 / α) h → ∑ o : Obs, (K h).w o * M (o :: h) ≤ M h)
    (T : ℕ) :
    treeProb K (crossed M (1 / α)) [] T ≤ α := by
  have hthresh : 0 < 1 / α := one_div_pos.mpr hα
  have hbound := villeInequalityLive K M hthresh hnonneg hlive T
  have hdiv : M [] / (1 / α) = M [] * α := by
    rw [one_div, div_inv_eq_mul]
  calc treeProb K (crossed M (1 / α)) [] T ≤ M [] / (1 / α) := hbound
    _ = M [] * α := hdiv
    _ ≤ 1 * α := mul_le_mul_of_nonneg_right hinit hα.le
    _ = α := one_mul α

/-- **Anytime-Valid Ville Maximal Inequality (`anytimeVilleInequality`, P2 construction):**
for any finite alphabet `Obs`, transition kernel `K`, nonnegative supermartingale `M` with
`M [] ≤ 1`, significance level `α > 0`, and horizon `T : ℕ`,
`treeProb K (crossed M (1 / α)) [] T ≤ α`. -/
@[pillar P2 construction]
theorem anytimeVilleInequality {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (M : List Obs → ℝ) {α : ℝ} (hα : 0 < α)
    (hsm : IsNonnegSupermartingale K M) (hinit : M [] ≤ 1) (T : ℕ) :
    treeProb K (crossed M (1 / α)) [] T ≤ α :=
  anytimeVilleInequalityLive K M hα hsm.1 hinit (fun h _ => hsm.2 h) T

/-- Sharp one-step all-or-nothing martingale attaining equality in Ville's inequality. -/
noncomputable def sharpVilleWealth (α : ℝ) (h : List Bool) : ℝ :=
  List.rec 1
    (fun o h' ih => List.rec (if o then 1 / α else 0) (fun _ _ _ => ih) h')
    h

theorem sharpVilleWealthNonneg {α : ℝ} (hα : 0 < α) (h : List Bool) :
    0 ≤ sharpVilleWealth α h := by
  induction h with
  | nil => norm_num [sharpVilleWealth]
  | cons o h ih =>
    cases h with
    | nil =>
      cases o
      · norm_num [sharpVilleWealth]
      · change 0 ≤ 1 / α
        exact (one_div_pos.mpr hα).le
    | cons _ _ => exact ih

theorem sharpVilleWealthIsNonnegSupermartingale {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsNonnegSupermartingale (fun _ => bernDist α hα0.le hα1.le) (sharpVilleWealth α) := by
  refine ⟨sharpVilleWealthNonneg hα0, fun h => ?_⟩
  cases h with
  | nil =>
    rw [Fintype.sum_bool]
    simp only [bernDist, bernWeight, ↓reduceIte, Bool.false_eq_true]
    change α * (1 / α) + (1 - α) * 0 ≤ 1
    have hαne : α ≠ 0 := hα0.ne'
    field_simp [hαne]
    linarith
  | cons o h' =>
    rw [Fintype.sum_bool]
    simp only [bernDist, bernWeight, ↓reduceIte, Bool.false_eq_true]
    change α * sharpVilleWealth α (o :: h') + (1 - α) * sharpVilleWealth α (o :: h') ≤
      sharpVilleWealth α (o :: h')
    linarith

/-- **Sharpness Witness for Ville's Inequality (`anytimeVilleSharpnessWitness`):**
for every `α ∈ (0, 1)`, the Bernoulli kernel `bernDist α` and `sharpVilleWealth α`
form a nonnegative supermartingale starting at `1` attaining exact equality `= α` at `T = 1`. -/
theorem anytimeVilleSharpnessWitness {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let K : List Bool → FinDist Bool := fun _ => bernDist α hα0.le hα1.le
    IsNonnegSupermartingale K (sharpVilleWealth α) ∧
      sharpVilleWealth α [] = 1 ∧
      treeProb K (crossed (sharpVilleWealth α) (1 / α)) [] 1 = α := by
  refine ⟨sharpVilleWealthIsNonnegSupermartingale hα0 hα1, rfl, ?_⟩
  have h1lt : (1 : ℝ) < 1 / α := (one_lt_div hα0).mpr hα1
  have hnot0 : ¬ crossed (sharpVilleWealth α) (1 / α) [] := by
    change ¬ (1 / α ≤ 1)
    linarith
  have hnotF : ¬ crossed (sharpVilleWealth α) (1 / α) [false] := by
    rintro (hc | hc)
    · exact hnot0 hc
    · change 1 / α ≤ 0 at hc
      have hpos : 0 < 1 / α := one_div_pos.mpr hα0
      linarith
  have hhitT : crossed (sharpVilleWealth α) (1 / α) [true] :=
    Or.inr le_rfl
  unfold treeProb
  rw [treeExpSucc]
  simp only [treeExpZero, Fintype.sum_bool, bernDist, bernWeight, ↓reduceIte, Bool.false_eq_true]
  rw [if_pos hhitT, if_neg hnotF]
  ring

/-! ## 2. Exponential Barrier Crossing Bound via Donsker–Varadhan -/

/-- Live-history exponential supermartingale barrier condition:
at every un-crossed prefix `h`, `E_{K h}[exp(β * (V(o :: h) - V h))] ≤ 1`. -/
def ExpSupermartingaleBarrier {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (V : List Obs → ℝ) (U β : ℝ) : Prop :=
  ∀ h, ¬ crossed V U h → ∑ o : Obs, (K h).w o * Real.exp (β * (V (o :: h) - V h)) ≤ 1

/-- Normalized exponential storage wealth `exp (β * (V h - V []))`, starting at `1`. -/
noncomputable def expWealth {Obs : Type*} (V : List Obs → ℝ) (β : ℝ) (h : List Obs) : ℝ :=
  Real.exp (β * (V h - V []))

theorem expWealthNil {Obs : Type*} (V : List Obs → ℝ) (β : ℝ) :
    expWealth V β [] = 1 := by
  simp [expWealth]

theorem expWealthNonneg {Obs : Type*} (V : List Obs → ℝ) (β : ℝ) (h : List Obs) :
    0 ≤ expWealth V β h :=
  (Real.exp_pos _).le

theorem expWealthGeIff {Obs : Type*} (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (h : List Obs) :
    Real.exp (β * (U - V [])) ≤ expWealth V β h ↔ U ≤ V h := by
  unfold expWealth
  rw [Real.exp_le_exp, mul_le_mul_iff_right₀ hβ, sub_le_sub_iff_right]

theorem crossedExpWealthIff {Obs : Type*} (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (h : List Obs) :
    crossed (expWealth V β) (Real.exp (β * (U - V []))) h ↔ crossed V U h :=
  crossedCongrIff (expWealthGeIff V hβ) h

theorem expWealthLiveStepLe {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (V : List Obs → ℝ) {U β : ℝ}
    (hbar : ExpSupermartingaleBarrier K V U β)
    {h : List Obs} (hlive : ¬ crossed V U h) :
    ∑ o : Obs, (K h).w o * expWealth V β (o :: h) ≤ expWealth V β h := by
  have hstep := hbar h hlive
  have hfactor :
      ∑ o : Obs, (K h).w o * expWealth V β (o :: h) =
        expWealth V β h * ∑ o : Obs, (K h).w o * Real.exp (β * (V (o :: h) - V h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold expWealth
    have hexp :
        Real.exp (β * (V (o :: h) - V [])) =
          Real.exp (β * (V h - V [])) * Real.exp (β * (V (o :: h) - V h)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hfactor]
  calc expWealth V β h * ∑ o : Obs, (K h).w o * Real.exp (β * (V (o :: h) - V h))
      ≤ expWealth V β h * 1 := mul_le_mul_of_nonneg_left hstep (expWealthNonneg V β h)
    _ = expWealth V β h := mul_one _

/-- Cramér–Lundberg exponential barrier crossing bound under `ExpSupermartingaleBarrier`. -/
theorem crossingLeExp {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (hbar : ExpSupermartingaleBarrier K V U β) (T : ℕ) :
    treeProb K (crossed V U) [] T ≤ Real.exp (-β * (U - V [])) := by
  let α : ℝ := Real.exp (-β * (U - V []))
  have hα : 0 < α := Real.exp_pos _
  have hthresh : 1 / α = Real.exp (β * (U - V [])) := by
    dsimp only [α]
    rw [one_div, ← Real.exp_neg]
    congr 1
    ring
  have hprob :
      treeProb K (crossed V U) [] T =
        treeProb K (crossed (expWealth V β) (1 / α)) [] T := by
    rw [hthresh]
    exact treeProbCongr K (fun h => (crossedExpWealthIff V hβ h).symm) [] T
  rw [hprob]
  exact anytimeVilleInequalityLive K (expWealth V β) hα
    (expWealthNonneg V β)
    (by rw [expWealthNil])
    (fun h hnc => by
      rw [hthresh] at hnc
      exact expWealthLiveStepLe K V hbar (mt (crossedExpWealthIff V hβ h).mpr hnc))
    T

theorem riskSensitiveValueNonposIffExpMomentLeOne {Obs : Type*} [Fintype Obs]
    (p : FinDist Obs) (f : Obs → ℝ) {β : ℝ} (hβ : 0 < β) :
    riskSensitiveValue p f β ≤ 0 ↔ ∑ o : Obs, p.w o * Real.exp (β * f o) ≤ 1 := by
  have hZpos : 0 < partitionFn p f β := partitionFnPos p f β
  have hinvpos : 0 < 1 / β := one_div_pos.mpr hβ
  unfold riskSensitiveValue
  constructor
  · intro hle
    have hlog : Real.log (partitionFn p f β) ≤ 0 := nonpos_of_mul_nonpos_right hle hinvpos
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hZpos, Real.exp_zero] at hexp
    exact hexp
  · intro hsum
    have hlog : Real.log (partitionFn p f β) ≤ 0 := by
      have hle := Real.log_le_log hZpos hsum
      simpa only [Real.log_one] using hle
    exact mul_nonpos_of_nonneg_of_nonpos hinvpos.le hlog

/-- Equivalence between `riskSensitiveValue ≤ 0` and the Donsker–Varadhan variational premise
across all absolutely continuous distributions `q ≪ p`. -/
theorem riskSensitiveNonposIffDvNonpos {Obs : Type*} [Fintype Obs]
    (p : FinDist Obs) (f : Obs → ℝ) {β : ℝ} (hβ : 0 < β) :
    riskSensitiveValue p f β ≤ 0 ↔
      ∀ q : FinDist Obs, AbsCont q p → dvObjective p f β q ≤ 0 := by
  constructor
  · intro hRs q hAc
    have hDv := donskerVaradhanBound p q f hβ hAc
    unfold dvObjective
    linarith
  · intro hAll
    have hTiltAc : AbsCont (tiltedLaw p f β) p := by
      intro o hZero
      dsimp only [tiltedLaw]
      rw [hZero, zero_mul, zero_div]
    have hEq := (donskerVaradhanAttained p f hβ).1
    rw [← hEq]
    exact hAll (tiltedLaw p f β) hTiltAc

theorem crossingLeExpOfRiskSensitive {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (hdv : ∀ h, ¬ crossed V U h →
      riskSensitiveValue (K h) (fun o => V (o :: h) - V h) β ≤ 0) :
    ∀ T : ℕ, treeProb K (crossed V U) [] T ≤ Real.exp (-β * (U - V [])) :=
  crossingLeExp K V hβ fun h hlive =>
    (riskSensitiveValueNonposIffExpMomentLeOne (K h)
      (fun o => V (o :: h) - V h) hβ).mp (hdv h hlive)

/-- **Exponential Barrier Crossing Bound via Donsker–Varadhan (`crossingLeExpOfDv`, P4 construction):**
if at every live (un-crossed) history `h` (`¬ crossed V U h`), every absolutely continuous
comparison law `q ≪ K h` obeys the Donsker–Varadhan variational drift bound
`∑ o, q.w o * (V (o :: h) - V h) ≤ (1 / β) * klDiv q (K h)` (equivalently
`riskSensitiveValue (K h) (fun o => V (o :: h) - V h) β ≤ 0`), then for every horizon `T : ℕ`,
`treeProb K (crossed V U) [] T ≤ Real.exp (-β * (U - V []))`. -/
@[pillar P4 construction]
theorem crossingLeExpOfDv {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (hvar : ∀ h, ¬ crossed V U h →
      ∀ q : FinDist Obs, AbsCont q (K h) →
        dvObjective (K h) (fun o => V (o :: h) - V h) β q ≤ 0) :
    ∀ T : ℕ, treeProb K (crossed V U) [] T ≤ Real.exp (-β * (U - V [])) :=
  crossingLeExpOfRiskSensitive K V hβ fun h hlive =>
    (riskSensitiveNonposIffDvNonpos (K h) (fun o => V (o :: h) - V h) hβ).mpr (hvar h hlive)

/-- One-dimensional `±1` biased random walk storage process starting at `0`. -/
noncomputable def biasedWalkStorage (h : List Bool) : ℝ :=
  List.rec (0 : ℝ) (fun o _ acc => if o then acc + 1 else acc - 1) h

theorem biasedWalkCrossingLeRatioPow {p : ℝ} (hp0 : 0 < p) (hpHalf : p < 1 / 2)
    (k T : ℕ) :
    let K : List Bool → FinDist Bool := fun _ => bernDist p hp0.le (by linarith)
    treeProb K (crossed biasedWalkStorage (k : ℝ)) [] T ≤ (p / (1 - p)) ^ k := by
  dsimp only
  have h1mp : 0 < 1 - p := by linarith
  have hratioGtOne : 1 < (1 - p) / p := (one_lt_div hp0).mpr (by linarith)
  have hβ : 0 < Real.log ((1 - p) / p) := Real.log_pos hratioGtOne
  have hRsZero : ∀ h : List Bool,
      riskSensitiveValue (bernDist p hp0.le (by linarith))
        (fun o => biasedWalkStorage (o :: h) - biasedWalkStorage h)
        (Real.log ((1 - p) / p)) = 0 := by
    intro h
    have hPart :
        partitionFn (bernDist p hp0.le (by linarith))
          (fun o => biasedWalkStorage (o :: h) - biasedWalkStorage h)
          (Real.log ((1 - p) / p)) = 1 := by
      unfold partitionFn
      simp only [Fintype.sum_bool, bernDist, bernWeight, ↓reduceIte, Bool.false_eq_true]
      have hpos : biasedWalkStorage (true :: h) - biasedWalkStorage h = 1 := by
        change biasedWalkStorage h + 1 - biasedWalkStorage h = 1
        ring
      have hneg : biasedWalkStorage (false :: h) - biasedWalkStorage h = -1 := by
        change biasedWalkStorage h - 1 - biasedWalkStorage h = -1
        ring
      rw [hpos, hneg, mul_one, mul_neg_one, Real.exp_neg, Real.exp_log (div_pos h1mp hp0)]
      have hpne : p ≠ 0 := hp0.ne'
      have h1mpne : 1 - p ≠ 0 := h1mp.ne'
      field_simp [hpne, h1mpne]
      ring
    unfold riskSensitiveValue
    rw [hPart, Real.log_one, mul_zero]
  have hexit := crossingLeExpOfRiskSensitive
    (fun _ => bernDist p hp0.le (by linarith))
    biasedWalkStorage (U := (k : ℝ)) hβ
    (fun h _ => le_of_eq (hRsZero h)) T
  have hrhs :
      Real.exp (-Real.log ((1 - p) / p) * ((k : ℝ) - biasedWalkStorage [])) =
        (p / (1 - p)) ^ k := by
    have hbasePos : 0 < p / (1 - p) := div_pos hp0 h1mp
    have hnegLog : -Real.log ((1 - p) / p) = Real.log (p / (1 - p)) := by
      rw [← Real.log_inv, inv_div]
    calc Real.exp (-Real.log ((1 - p) / p) * ((k : ℝ) - biasedWalkStorage []))
        = Real.exp ((k : ℝ) * Real.log (p / (1 - p))) := by
          change Real.exp (-Real.log ((1 - p) / p) * ((k : ℝ) - 0)) = _
          rw [sub_zero, hnegLog, mul_comm]
      _ = (Real.exp (Real.log (p / (1 - p)))) ^ k := Real.exp_nat_mul _ k
      _ = (p / (1 - p)) ^ k := by rw [Real.exp_log hbasePos]
  rw [← hrhs]
  exact hexit

/-! ## 3. Wald–Chernoff Active Detection Lower Bound & Passive-vs-Active Separation -/

/-- Actionwise absolute continuity: every observation impossible under `P₀ a` is impossible
under `P₁ a`. -/
def ActionAbsCont {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) : Prop :=
  ∀ a o, (P₀ a).w o = 0 → (P₁ a).w o = 0

/-- Per-action KL divergence `D_KL(P₁(· | a) ‖ P₀(· | a))`. -/
noncomputable def actionKl {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (a : Act) : ℝ :=
  klDiv (P₁ a) (P₀ a)

theorem actionKlNonneg {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀) (a : Act) :
    0 ≤ actionKl P₁ P₀ a :=
  klDivNonneg (P₁ a) (P₀ a) (hAc a)

theorem actionKlEqZeroIff {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀) (a : Act) :
    actionKl P₁ P₀ a = 0 ↔ P₁ a = P₀ a :=
  klDivEqZeroIff (P₁ a) (P₀ a) (hAc a)

/-- Maximal single-step KL divergence across all available actions. -/
noncomputable def maxActionKl {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (actionKl P₁ P₀)

theorem actionKlLeMaxActionKl {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (a : Act) :
    actionKl P₁ P₀ a ≤ maxActionKl P₁ P₀ :=
  Finset.le_sup' (actionKl P₁ P₀) (Finset.mem_univ a)

theorem maxActionKlNonneg {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀) :
    0 ≤ maxActionKl P₁ P₀ := by
  let a₀ : Act := Classical.arbitrary Act
  exact le_trans (actionKlNonneg P₁ P₀ hAc a₀) (actionKlLeMaxActionKl P₁ P₀ a₀)

theorem maxActionKlEqZeroIff {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀) :
    maxActionKl P₁ P₀ = 0 ↔ ∀ a : Act, P₁ a = P₀ a := by
  constructor
  · intro h a
    have hle : actionKl P₁ P₀ a ≤ 0 := by
      rw [← h]
      exact actionKlLeMaxActionKl P₁ P₀ a
    have hge : 0 ≤ actionKl P₁ P₀ a := actionKlNonneg P₁ P₀ hAc a
    exact (actionKlEqZeroIff P₁ P₀ hAc a).mp (le_antisymm hle hge)
  · intro h
    refine le_antisymm ?_ (maxActionKlNonneg P₁ P₀ hAc)
    unfold maxActionKl
    exact Finset.sup'_le Finset.univ_nonempty (actionKl P₁ P₀) fun a _ =>
      le_of_eq ((actionKlEqZeroIff P₁ P₀ hAc a).mpr (h a))

theorem binaryKlPosOfNe {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hne : p ≠ q) :
    0 < binaryKl p q := by
  have hnn : 0 ≤ binaryKl p q :=
    binaryKlNonneg hp0 hp1 hq0.le hq1.le
      (fun h => absurd h hq0.ne') (fun h => absurd h hq1.ne)
  exact lt_of_le_of_ne hnn fun heq =>
    hne ((binaryKlEqZeroIff hp0 hp1 hq0.le hq1.le
      (fun h => absurd h hq0.ne') (fun h => absurd h hq1.ne)).mp heq.symm)

theorem binaryKlAntiRight {p q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hqle : q₁ ≤ q₂)
    (hqp : q₂ ≤ p) (hp1 : p ≤ 1) :
    binaryKl p q₂ ≤ binaryKl p q₁ := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hqle
  have hp0 : 0 < p := lt_of_lt_of_le hq₂ hqp
  rcases eq_or_lt_of_le hp1 with rfl | hplt1
  · rw [binaryKlEqSub, binaryKlEqSub]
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
    rw [binaryKlEqSub, binaryKlEqSub]
    linarith

theorem binaryKlMonoLeft {p₁ p₂ q : ℝ} (hq : 0 < q) (hqp₁ : q ≤ p₁)
    (hp : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    binaryKl p₁ q ≤ binaryKl p₂ q := by
  rcases eq_or_lt_of_le (le_trans hp hp₂) with rfl | hp₁lt1
  · have heq : p₂ = 1 := le_antisymm hp₂ hp
    rw [heq]
  · have hp₁pos : 0 < p₁ := lt_of_lt_of_le hq hqp₁
    have h1p₁ : 0 < 1 - p₁ := by linarith
    have hdivNonneg : 0 ≤ binaryKl p₂ p₁ :=
      binaryKlNonneg (le_trans hp₁pos.le hp) hp₂ hp₁pos.le hp₁lt1.le
        (fun h => absurd h hp₁pos.ne') (fun h => absurd h hp₁lt1.ne)
    have hlog1 : 0 ≤ Real.log p₁ - Real.log q :=
      sub_nonneg.mpr (Real.log_le_log hq hqp₁)
    have hlog2 : Real.log (1 - p₁) - Real.log (1 - q) ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log h1p₁ (by linarith))
    have htan : 0 ≤ (p₂ - p₁) * ((Real.log p₁ - Real.log q) - (Real.log (1 - p₁) - Real.log (1 - q))) :=
      mul_nonneg (by linarith) (by linarith)
    have hident : binaryKl p₂ q - binaryKl p₁ q =
        binaryKl p₂ p₁ +
          (p₂ - p₁) * ((Real.log p₁ - Real.log q) - (Real.log (1 - p₁) - Real.log (1 - q))) := by
      rw [binaryKlEqSub, binaryKlEqSub, binaryKlEqSub]
      ring
    linarith

theorem binaryKlMonoErrorBounds {α β αBar βBar : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ αBar) (hβ0 : 0 ≤ β) (hβ : β ≤ βBar)
    (hsum : αBar + βBar ≤ 1) (hsupp0 : α = 0 → 1 - β = 0) :
    binaryKl (1 - βBar) αBar ≤ binaryKl (1 - β) α := by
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
      have hself : binaryKl (1 - 0) 1 = 0 := by
        rw [binaryKlEqSub]
        norm_num
      rw [hself]
      exact binaryKlNonneg (by norm_num) (by norm_num) hα0 (by linarith)
        (fun h => by have := hsupp0 h; linarith) (fun _ => by norm_num)
    · have hαPos : 0 < α := by
        rcases eq_or_lt_of_le hα0 with h0 | hpos
        · have h1β : 1 - β = 0 := hsupp0 h0.symm
          linarith
        · exact hpos
      have hstep1 : binaryKl (1 - β) αBar ≤ binaryKl (1 - β) α :=
        binaryKlAntiRight hαPos hα (by linarith) (by linarith)
      have hstep2 : binaryKl (1 - βBar) αBar ≤ binaryKl (1 - β) αBar :=
        binaryKlMonoLeft hαBarPos (by linarith) (by linarith) (by linarith)
      exact le_trans hstep2 hstep1

/-- Causal adaptive sequential test over actions `Act` and observations `Obs`. -/
structure SeqTest (Act Obs : Type) where
  stop : List Obs → Bool
  act : List Obs → Act
  decide : List Obs → Bool

/-- Finite set of all stopped observation branches reachable from `h` within horizon `n`. -/
noncomputable def stoppedLeaves {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) : Finset (List Obs) :=
  Nat.rec (motive := fun _ => List Obs → Finset (List Obs))
    (fun h' => {h'})
    (fun _ ih h' =>
      if test.stop h' then {h'}
      else Finset.univ.biUnion fun o : Obs => ih (o :: h'))
    n h

theorem stoppedLeavesZero {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) (h : List Obs) :
    stoppedLeaves test h 0 = {h} := rfl

theorem stoppedLeavesSucc {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    stoppedLeaves test h (n + 1) =
      if test.stop h then {h}
      else Finset.univ.biUnion fun o : Obs => stoppedLeaves test (o :: h) n := rfl

theorem reversePrefixOfMemStoppedLeaves {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h leaf : List Obs), leaf ∈ stoppedLeaves test h n →
      ∃ ext : List Obs, h.reverse ++ ext = leaf.reverse
  | 0, h, leaf, hmem => by
    rw [stoppedLeavesZero, Finset.mem_singleton] at hmem
    exact ⟨[], by simp [hmem]⟩
  | n + 1, h, leaf, hmem => by
    rw [stoppedLeavesSucc] at hmem
    split_ifs at hmem with hstop
    · rw [Finset.mem_singleton] at hmem
      exact ⟨[], by simp [hmem]⟩
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
      obtain ⟨o, ho⟩ := hmem
      obtain ⟨ext, hext⟩ := reversePrefixOfMemStoppedLeaves test n (o :: h) leaf ho
      refine ⟨o :: ext, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using hext

theorem lengthLeOfMemStoppedLeaves {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) {n : ℕ} {h leaf : List Obs}
    (hmem : leaf ∈ stoppedLeaves test h n) :
    h.length ≤ leaf.length := by
  obtain ⟨ext, hext⟩ := reversePrefixOfMemStoppedLeaves test n h leaf hmem
  have hlen : (h.reverse ++ ext).length = leaf.reverse.length := congrArg List.length hext
  simp only [List.length_append, List.length_reverse] at hlen
  omega

theorem stoppedLeavesDisjoint {Act Obs : Type} [Fintype Obs]
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) {o₁ o₂ : Obs} (hne : o₁ ≠ o₂) :
    Disjoint (stoppedLeaves test (o₁ :: h) n) (stoppedLeaves test (o₂ :: h) n) := by
  rw [Finset.disjoint_left]
  intro leaf hmem1 hmem2
  obtain ⟨ext1, hext1⟩ := reversePrefixOfMemStoppedLeaves test n (o₁ :: h) leaf hmem1
  obtain ⟨ext2, hext2⟩ := reversePrefixOfMemStoppedLeaves test n (o₂ :: h) leaf hmem2
  have h1 : h.reverse ++ (o₁ :: ext1) = leaf.reverse := by
    simpa [List.reverse_cons, List.append_assoc] using hext1
  have h2 : h.reverse ++ (o₂ :: ext2) = leaf.reverse := by
    simpa [List.reverse_cons, List.append_assoc] using hext2
  have hcons : o₁ :: ext1 = o₂ :: ext2 := List.append_cancel_left (h1.trans h2.symm)
  exact hne (List.cons.inj hcons).1

/-- Exact stopped-transcript probability mass assigned to `leaf` from `h` within `n` steps. -/
noncomputable def leafWeight {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) (leaf : List Obs) : ℝ :=
  Nat.rec (motive := fun _ => List Obs → List Obs → ℝ)
    (fun h' lf => if lf = h' then 1 else 0)
    (fun _ ih h' lf =>
      if test.stop h' then (if lf = h' then 1 else 0)
      else ∑ o : Obs, (P (test.act h')).w o * ih (o :: h') lf)
    n h leaf

theorem leafWeightZero {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) (h leaf : List Obs) :
    leafWeight P test h 0 leaf = if leaf = h then 1 else 0 := rfl

theorem leafWeightSucc {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (n : ℕ) (leaf : List Obs) :
    leafWeight P test h (n + 1) leaf =
      if test.stop h then (if leaf = h then 1 else 0)
      else ∑ o : Obs, (P (test.act h)).w o * leafWeight P test (o :: h) n leaf := rfl

theorem leafWeightEqZeroOfNotMem {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h leaf : List Obs), leaf ∉ stoppedLeaves test h n →
      leafWeight P test h n leaf = 0
  | 0, h, leaf, hnot => by
    rw [stoppedLeavesZero, Finset.mem_singleton] at hnot
    rw [leafWeightZero, if_neg hnot]
  | n + 1, h, leaf, hnot => by
    cases hstop : test.stop h
    · rw [stoppedLeavesSucc, hstop] at hnot
      simp only [Bool.false_eq_true, ↓reduceIte,
        Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hnot
      rw [leafWeightSucc, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun o _ => ?_
      rw [leafWeightEqZeroOfNotMem P test n (o :: h) leaf (hnot o), mul_zero]
    · rw [stoppedLeavesSucc, hstop] at hnot
      simp only [↓reduceIte, Finset.mem_singleton] at hnot
      rw [leafWeightSucc, hstop]
      simp [hnot]

theorem leafWeightNonneg {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h leaf : List Obs), 0 ≤ leafWeight P test h n leaf
  | 0, h, leaf => by
    rw [leafWeightZero]
    split_ifs <;> norm_num
  | n + 1, h, leaf => by
    cases hstop : test.stop h
    · rw [leafWeightSucc, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_nonneg fun o _ =>
        mul_nonneg ((P (test.act h)).nonneg o) (leafWeightNonneg P test n (o :: h) leaf)
    · rw [leafWeightSucc, hstop]
      simp only [↓reduceIte]
      split_ifs <;> norm_num

theorem leafWeightStepOfMem {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs)
    {h leaf : List Obs} {n : ℕ} {o : Obs}
    (hstop : test.stop h = false) (hmem : leaf ∈ stoppedLeaves test (o :: h) n) :
    leafWeight P test h (n + 1) leaf =
      (P (test.act h)).w o * leafWeight P test (o :: h) n leaf := by
  rw [leafWeightSucc, hstop]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single o]
  · intro o' _ hne
    have hdisj := stoppedLeavesDisjoint test h n hne.symm
    have hnot : leaf ∉ stoppedLeaves test (o' :: h) n := Finset.disjoint_left.mp hdisj hmem
    rw [leafWeightEqZeroOfNotMem P test n (o' :: h) leaf hnot, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ o) hnot

theorem sumLeafWeightEqOne {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs),
      ∑ leaf ∈ stoppedLeaves test h n, leafWeight P test h n leaf = 1
  | 0, h => by simp [stoppedLeavesZero, leafWeightZero]
  | n + 1, h => by
    rw [stoppedLeavesSucc]
    cases hstop : test.stop h
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_biUnion fun _ _ _ _ hne => stoppedLeavesDisjoint test h n hne]
      calc ∑ o : Obs, ∑ leaf ∈ stoppedLeaves test (o :: h) n, leafWeight P test h (n + 1) leaf
          = ∑ o : Obs, ∑ leaf ∈ stoppedLeaves test (o :: h) n,
              (P (test.act h)).w o * leafWeight P test (o :: h) n leaf :=
            Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun leaf hmem =>
              leafWeightStepOfMem P test hstop hmem
        _ = ∑ o : Obs, (P (test.act h)).w o *
              ∑ leaf ∈ stoppedLeaves test (o :: h) n, leafWeight P test (o :: h) n leaf :=
            Finset.sum_congr rfl fun o _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ o : Obs, (P (test.act h)).w o * 1 :=
            Finset.sum_congr rfl fun o _ => by rw [sumLeafWeightEqOne P test n (o :: h)]
        _ = 1 := by
            simp only [mul_one]
            exact (P (test.act h)).sumEqOne
    · simp [leafWeightSucc, hstop]

theorem leafWeightAbsCont {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h leaf : List Obs),
      leafWeight P₀ test h n leaf = 0 → leafWeight P₁ test h n leaf = 0
  | 0, h, leaf, hz => by simpa [leafWeightZero] using hz
  | n + 1, h, leaf, hz => by
    cases hstop : test.stop h
    · by_cases hmem : leaf ∈ stoppedLeaves test h (n + 1)
      · rw [stoppedLeavesSucc, hstop] at hmem
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at hmem
        obtain ⟨o, ho⟩ := hmem
        rw [leafWeightStepOfMem P₀ test hstop ho] at hz
        rw [leafWeightStepOfMem P₁ test hstop ho]
        rcases mul_eq_zero.mp hz with hpo | hwo
        · rw [hAc (test.act h) o hpo, zero_mul]
        · rw [leafWeightAbsCont P₁ P₀ hAc test n (o :: h) leaf hwo, mul_zero]
      · exact leafWeightEqZeroOfNotMem P₁ test (n + 1) h leaf hmem
    · rw [leafWeightSucc, hstop] at hz ⊢
      simpa using hz

/-- Recursive alarm probability (`decide = true`) from `h` within remaining horizon `n`. -/
noncomputable def alarmProb {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => List Obs → ℝ)
    (fun h' => if test.decide h' then 1 else 0)
    (fun _ ih h' =>
      if test.stop h' then (if test.decide h' then 1 else 0)
      else ∑ o : Obs, (P (test.act h')).w o * ih (o :: h'))
    n h

theorem alarmProbZero {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) :
    alarmProb P test h 0 = if test.decide h then 1 else 0 := rfl

theorem alarmProbSucc {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    alarmProb P test h (n + 1) =
      if test.stop h then (if test.decide h then 1 else 0)
      else ∑ o : Obs, (P (test.act h)).w o * alarmProb P test (o :: h) n := rfl

theorem alarmProbEqSumStoppedLeaves {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs),
      alarmProb P test h n =
        ∑ leaf ∈ stoppedLeaves test h n, if test.decide leaf then leafWeight P test h n leaf else 0
  | 0, h => by simp [alarmProbZero, stoppedLeavesZero, leafWeightZero]
  | n + 1, h => by
    cases hstop : test.stop h
    · rw [alarmProbSucc, stoppedLeavesSucc, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_biUnion fun _ _ _ _ hne => stoppedLeavesDisjoint test h n hne]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [alarmProbEqSumStoppedLeaves P test n (o :: h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun leaf hmem => ?_
      rw [leafWeightStepOfMem P test hstop hmem]
      split_ifs <;> ring
    · simp [alarmProbSucc, stoppedLeavesSucc, leafWeightSucc, hstop]

theorem oneSubAlarmProbEqSumStoppedLeaves {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    1 - alarmProb P test h n =
      ∑ leaf ∈ stoppedLeaves test h n,
        if test.decide leaf = false then leafWeight P test h n leaf else 0 := by
  have htot := sumLeafWeightEqOne P test n h
  rw [alarmProbEqSumStoppedLeaves P test n h]
  have hsplit :
      (∑ leaf ∈ stoppedLeaves test h n, if test.decide leaf then leafWeight P test h n leaf else 0) +
      (∑ leaf ∈ stoppedLeaves test h n,
        if test.decide leaf = false then leafWeight P test h n leaf else 0) =
      ∑ leaf ∈ stoppedLeaves test h n, leafWeight P test h n leaf := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun leaf _ => ?_
    cases test.decide leaf <;> simp
  linarith

theorem alarmProbNonneg {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    0 ≤ alarmProb P test h n := by
  rw [alarmProbEqSumStoppedLeaves]
  exact Finset.sum_nonneg fun leaf _ => by
    split_ifs
    · exact leafWeightNonneg P test n h leaf
    · exact le_rfl

theorem alarmProbLeOne {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    alarmProb P test h n ≤ 1 := by
  have hcomp : 0 ≤ 1 - alarmProb P test h n := by
    rw [oneSubAlarmProbEqSumStoppedLeaves]
    exact Finset.sum_nonneg fun leaf _ => by
      split_ifs
      · exact leafWeightNonneg P test n h leaf
      · exact le_rfl
  linarith

theorem alarmProbZeroOfZero {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀)
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) (hz : alarmProb P₀ test h n = 0) :
    alarmProb P₁ test h n = 0 := by
  rw [alarmProbEqSumStoppedLeaves] at hz ⊢
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun leaf _ => by
    split_ifs
    · exact leafWeightNonneg P₀ test n h leaf
    · exact le_rfl).mp hz
  refine Finset.sum_eq_zero fun leaf hmem => ?_
  have hl := hall leaf hmem
  split_ifs at hl ⊢
  · exact leafWeightAbsCont P₁ P₀ hAc test n h leaf hl
  · rfl

/-- Exact recursive expected remaining stopping time from `h` within remaining horizon `n`. -/
noncomputable def expectedStop {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => List Obs → ℝ)
    (fun _ => 0)
    (fun _ ih h' =>
      if test.stop h' then 0
      else 1 + ∑ o : Obs, (P (test.act h')).w o * ih (o :: h'))
    n h

theorem expectedStopZero {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) :
    expectedStop P test h 0 = 0 := rfl

theorem expectedStopSucc {Act Obs : Type} [Fintype Obs]
    (P : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    expectedStop P test h (n + 1) =
      if test.stop h then 0
      else 1 + ∑ o : Obs, (P (test.act h)).w o * expectedStop P test (o :: h) n := rfl

/-- Exact leaf-level KL divergence between stopped-transcript laws induced by `P₁` and `P₀`. -/
noncomputable def leafKl {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) : ℝ :=
  klDivFinset (stoppedLeaves test h n) (leafWeight P₁ test h n) (leafWeight P₀ test h n)

/-- Recursive adaptive chain-rule KL expectation accumulated along live prefixes of `test`. -/
noncomputable def treeKl {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => List Obs → ℝ)
    (fun _ => 0)
    (fun _ ih h' =>
      if test.stop h' then 0
      else actionKl P₁ P₀ (test.act h') + ∑ o : Obs, (P₁ (test.act h')).w o * ih (o :: h'))
    n h

theorem treeKlZero {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) :
    treeKl P₁ P₀ test h 0 = 0 := rfl

theorem treeKlSucc {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    treeKl P₁ P₀ test h (n + 1) =
      if test.stop h then 0
      else actionKl P₁ P₀ (test.act h) +
        ∑ o : Obs, (P₁ (test.act h)).w o * treeKl P₁ P₀ test (o :: h) n := rfl

/-- **Adaptive KL Chain Rule (`adaptiveKlChainRule`):**
under actionwise absolute continuity, leaf-level KL divergence between stopped-transcript laws
equals the recursive expected cumulative per-action KL along live prefixes. -/
theorem adaptiveKlChainRule {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs), leafKl P₁ P₀ test h n = treeKl P₁ P₀ test h n
  | 0, h => by
    simp [leafKl, treeKlZero, klDivFinset, stoppedLeavesZero, leafWeightZero]
  | n + 1, h => by
    cases hstop : test.stop h
    · unfold leafKl klDivFinset
      rw [stoppedLeavesSucc, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_biUnion fun _ _ _ _ hne => stoppedLeavesDisjoint test h n hne]
      have hbranch : ∀ o : Obs,
          ∑ leaf ∈ stoppedLeaves test (o :: h) n,
            leafWeight P₁ test h (n + 1) leaf *
              (Real.log (leafWeight P₁ test h (n + 1) leaf) -
                Real.log (leafWeight P₀ test h (n + 1) leaf)) =
          (P₁ (test.act h)).w o *
              (Real.log ((P₁ (test.act h)).w o) - Real.log ((P₀ (test.act h)).w o)) +
            (P₁ (test.act h)).w o * treeKl P₁ P₀ test (o :: h) n := by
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
          rw [leafWeightStepOfMem P₁ test hstop hmem, leafWeightStepOfMem P₀ test hstop hmem]
          by_cases hp1 : (P₁ (test.act h)).w o = 0
          · simp [hp1]
          · by_cases hw1 : leafWeight P₁ test (o :: h) n leaf = 0
            · simp [hw1]
            · have hp0 : (P₀ (test.act h)).w o ≠ 0 := fun h0 => hp1 (hAc (test.act h) o h0)
              have hw0 : leafWeight P₀ test (o :: h) n leaf ≠ 0 :=
                fun h0 => hw1 (leafWeightAbsCont P₁ P₀ hAc test n (o :: h) leaf h0)
              rw [Real.log_mul hp1 hw1, Real.log_mul hp0 hw0]
              ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
          sumLeafWeightEqOne P₁ test n (o :: h), one_mul, ← Finset.mul_sum]
        have hih := adaptiveKlChainRule P₁ P₀ hAc test n (o :: h)
        unfold leafKl klDivFinset at hih
        rw [hih]
      rw [Finset.sum_congr rfl fun o _ => hbranch o, Finset.sum_add_distrib]
      rw [treeKlSucc, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte, actionKl, klDiv, klDivFinset]
    · simp [leafKl, treeKlSucc, klDivFinset, stoppedLeavesSucc, leafWeightSucc, hstop]

theorem treeKlLeExpectedStopMulMaxActionKl {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs),
      treeKl P₁ P₀ test h n ≤ expectedStop P₁ test h n * maxActionKl P₁ P₀
  | 0, _ => by rw [treeKlZero, expectedStopZero, zero_mul]
  | n + 1, h => by
    rw [treeKlSucc, expectedStopSucc]
    cases hstop : test.stop h
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      have hact : actionKl P₁ P₀ (test.act h) ≤ maxActionKl P₁ P₀ :=
        actionKlLeMaxActionKl P₁ P₀ (test.act h)
      have hsum :
          ∑ o : Obs, (P₁ (test.act h)).w o * treeKl P₁ P₀ test (o :: h) n ≤
          ∑ o : Obs, (P₁ (test.act h)).w o *
            (expectedStop P₁ test (o :: h) n * maxActionKl P₁ P₀) :=
        Finset.sum_le_sum fun o _ =>
          mul_le_mul_of_nonneg_left
            (treeKlLeExpectedStopMulMaxActionKl P₁ P₀ test n (o :: h))
            ((P₁ (test.act h)).nonneg o)
      have hfac :
          ∑ o : Obs, (P₁ (test.act h)).w o *
            (expectedStop P₁ test (o :: h) n * maxActionKl P₁ P₀) =
          (∑ o : Obs, (P₁ (test.act h)).w o * expectedStop P₁ test (o :: h) n) *
            maxActionKl P₁ P₀ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun o _ => by ring
      calc actionKl P₁ P₀ (test.act h) +
              ∑ o : Obs, (P₁ (test.act h)).w o * treeKl P₁ P₀ test (o :: h) n
          ≤ maxActionKl P₁ P₀ +
              (∑ o : Obs, (P₁ (test.act h)).w o * expectedStop P₁ test (o :: h) n) *
                maxActionKl P₁ P₀ := by linarith
        _ = (1 + ∑ o : Obs, (P₁ (test.act h)).w o * expectedStop P₁ test (o :: h) n) *
              maxActionKl P₁ P₀ := by ring
    · rw [if_pos rfl, if_pos rfl, zero_mul]

theorem binaryKlDpi {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀)
    (test : SeqTest Act Obs) (h : List Obs) (n : ℕ) :
    binaryKl (alarmProb P₁ test h n) (alarmProb P₀ test h n) ≤ leafKl P₁ P₀ test h n := by
  let S : Finset (List Obs) := stoppedLeaves test h n
  let Strue : Finset (List Obs) := S.filter fun leaf => test.decide leaf = true
  let Sfalse : Finset (List Obs) := S.filter fun leaf => test.decide leaf = false
  have htrue : ∀ P : Act → FinDist Obs,
      ∑ leaf ∈ Strue, leafWeight P test h n leaf = alarmProb P test h n := by
    intro P
    rw [alarmProbEqSumStoppedLeaves, Finset.sum_filter]
  have hfalse : ∀ P : Act → FinDist Obs,
      ∑ leaf ∈ Sfalse, leafWeight P test h n leaf = 1 - alarmProb P test h n := by
    intro P
    rw [oneSubAlarmProbEqSumStoppedLeaves, Finset.sum_filter]
  have hineqT := logSumIneq Strue (leafWeight P₁ test h n) (leafWeight P₀ test h n)
    (fun leaf _ => leafWeightNonneg P₁ test n h leaf)
    (fun leaf _ => leafWeightNonneg P₀ test n h leaf)
    (fun leaf _ hz => leafWeightAbsCont P₁ P₀ hAc test n h leaf hz)
  have hineqF := logSumIneq Sfalse (leafWeight P₁ test h n) (leafWeight P₀ test h n)
    (fun leaf _ => leafWeightNonneg P₁ test n h leaf)
    (fun leaf _ => leafWeightNonneg P₀ test n h leaf)
    (fun leaf _ hz => leafWeightAbsCont P₁ P₀ hAc test n h leaf hz)
  rw [htrue P₁, htrue P₀] at hineqT
  rw [hfalse P₁, hfalse P₀] at hineqF
  have hpart :
      (∑ leaf ∈ Strue, leafWeight P₁ test h n leaf *
        (Real.log (leafWeight P₁ test h n leaf) - Real.log (leafWeight P₀ test h n leaf))) +
      (∑ leaf ∈ Sfalse, leafWeight P₁ test h n leaf *
        (Real.log (leafWeight P₁ test h n leaf) - Real.log (leafWeight P₀ test h n leaf))) =
      leafKl P₁ P₀ test h n := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    unfold leafKl klDivFinset
    refine Finset.sum_congr rfl fun leaf _ => ?_
    cases test.decide leaf <;> simp
  rw [binaryKlEqSub]
  linarith

/-- **Wald–Chernoff Active Detection Lower Bound (`waldChernoffLowerBound`, P1 construction):**
any adaptive sequential test achieving false-alarm rate `α_T ≤ αBar` and missed-detection rate
`β_T ≤ βBar` (with `αBar + βBar ≤ 1`) under channels with `0 < maxActionKl P₁ P₀` incurs
expected stopping time at least `binaryKl (1 - βBar) αBar / maxActionKl P₁ P₀` under `P₁`. -/
@[pillar P1 construction]
theorem waldChernoffLowerBound {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀)
    (test : SeqTest Act Obs) (T : ℕ) {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar)
    (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1)
    (hKlPos : 0 < maxActionKl P₁ P₀) :
    binaryKl (1 - βBar) αBar / maxActionKl P₁ P₀ ≤ expectedStop P₁ test [] T := by
  have hmono :
      binaryKl (1 - βBar) αBar ≤
        binaryKl (1 - (1 - alarmProb P₁ test [] T)) (alarmProb P₀ test [] T) :=
    binaryKlMonoErrorBounds
      (alarmProbNonneg P₀ test [] T) hα
      (by linarith [alarmProbLeOne P₁ test [] T]) hβ
      hsum
      (fun hz => by
        have h1 := alarmProbZeroOfZero P₁ P₀ hAc test [] T hz
        linarith)
  have hdpi := binaryKlDpi P₁ P₀ hAc test [] T
  rw [adaptiveKlChainRule P₁ P₀ hAc test T []] at hdpi
  have h1 : 1 - (1 - alarmProb P₁ test [] T) = alarmProb P₁ test [] T := by ring
  rw [h1] at hmono
  have hbound := treeKlLeExpectedStopMulMaxActionKl P₁ P₀ test T []
  have hle : binaryKl (1 - βBar) αBar ≤ expectedStop P₁ test [] T * maxActionKl P₁ P₀ :=
    le_trans hmono (le_trans hdpi hbound)
  exact (div_le_iff₀ hKlPos).mpr hle

theorem alarmProbEqOfChannelsEq {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (heq : ∀ a : Act, P₁ a = P₀ a) (test : SeqTest Act Obs) :
    ∀ (n : ℕ) (h : List Obs), alarmProb P₀ test h n = alarmProb P₁ test h n
  | 0, _ => rfl
  | n + 1, h => by
    cases hstop : test.stop h
    · rw [alarmProbSucc, alarmProbSucc, hstop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [heq (test.act h), alarmProbEqOfChannelsEq P₁ P₀ heq test n (o :: h)]
    · rw [alarmProbSucc, alarmProbSucc, hstop]
      simp only [↓reduceIte]

theorem zeroMaxActionKlForcesBlindness {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀)
    (hzero : maxActionKl P₁ P₀ = 0) (test : SeqTest Act Obs) (T : ℕ) :
    alarmProb P₀ test [] T = alarmProb P₁ test [] T ∧
      alarmProb P₀ test [] T + (1 - alarmProb P₁ test [] T) = 1 := by
  have hch := (maxActionKlEqZeroIff P₁ P₀ hAc).mp hzero
  have halarm := alarmProbEqOfChannelsEq P₁ P₀ hch test T []
  exact ⟨halarm, by linarith⟩

/-- Expected stopping time `expectedStop` is always nonnegative. -/
theorem stopNonneg {Act Obs : Type} [Fintype Obs] (P : Act → FinDist Obs)
    (test : SeqTest Act Obs) (n : ℕ) (h : List Obs) : 0 ≤ expectedStop P test h n := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    rw [expectedStopSucc]
    split
    · exact le_rfl
    · exact add_nonneg zero_le_one (Finset.sum_nonneg (fun o _ =>
        mul_nonneg ((P (test.act h)).nonneg o) (ih (o :: h))))

/-- **Mixture Wald–Chernoff Lower Bound (`mixedWald`):**
when both observation channels `P₁, P₀` mix active channels `Q₁ ≪ Q₀` with a shared baseline `B`
at weight `w ∈ (0, 1]` (`Mixed w (B a) (Qᵢ a) (Pᵢ a)`), `mixedKl` dilutes the per-step KL
capacity by `w` and scales the Wald–Chernoff stopping-time lower bound by `1 / w`. -/
theorem mixedWald {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (B Q₁ Q₀ P₁ P₀ : Act → FinDist Obs)
    (h₁ : ∀ a, Mixed w (B a) (Q₁ a) (P₁ a))
    (h₀ : ∀ a, Mixed w (B a) (Q₀ a) (P₀ a)) (hQ : ActionAbsCont Q₁ Q₀)
    (test : SeqTest Act Obs) (T : ℕ) {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar) (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1) (hD : 0 < maxActionKl Q₁ Q₀) :
    binaryKl (1 - βBar) αBar / (w * maxActionKl Q₁ Q₀) ≤ expectedStop P₁ test [] T := by
  have hP : ActionAbsCont P₁ P₀ := fun a =>
    mixedAc hw hw1 (h₁ a) (h₀ a) (hQ a)
  have hDP : 0 < maxActionKl P₁ P₀ := by
    apply lt_of_le_of_ne (maxActionKlNonneg P₁ P₀ hP)
    intro he
    have eq := (maxActionKlEqZeroIff P₁ P₀ hP).mp he.symm
    apply hD.ne'
    apply (maxActionKlEqZeroIff Q₁ Q₀ hQ).mpr
    intro a
    apply FinDist.ext
    intro o
    have ho := congrArg (fun p : FinDist Obs => p.w o) (eq a)
    change (P₁ a).w o = (P₀ a).w o at ho
    rw [h₁ a o, h₀ a o] at ho
    exact mul_left_cancel₀ hw.ne' (add_left_cancel ho)
  have bound : maxActionKl P₁ P₀ ≤ w * maxActionKl Q₁ Q₀ := by
    exact Finset.sup'_le Finset.univ_nonempty (actionKl P₁ P₀) fun a _ =>
      (mixedKl hw hw1 (h₁ a) (h₀ a) (hQ a)).trans
        (mul_le_mul_of_nonneg_left (actionKlLeMaxActionKl Q₁ Q₀ a) hw.le)
  have old := waldChernoffLowerBound P₁ P₀ hP test T hα hβ hsum hDP
  exact (div_le_iff₀ (mul_pos hw hD)).mpr (((div_le_iff₀ hDP).mp old).trans
    (mul_le_mul_of_nonneg_left bound (stopNonneg P₁ test T [])))

/-- Exponential weight `exp s₁ / (exp s₁ + N * exp s₀)` of one distinguished slot competing
against `N` uniform distractor slots with score `s₀`. -/
noncomputable def expSlotWeight (N : ℕ) (s₁ s₀ : ℝ) : ℝ :=
  Real.exp s₁ / (Real.exp s₁ + (N : ℝ) * Real.exp s₀)

theorem expSlotWeightPos (N : ℕ) (s₁ s₀ : ℝ) : 0 < expSlotWeight N s₁ s₀ := by
  unfold expSlotWeight
  have hden : 0 < Real.exp s₁ + (N : ℝ) * Real.exp s₀ := by positivity
  exact div_pos (Real.exp_pos s₁) hden

theorem expSlotWeightLeOne (N : ℕ) (s₁ s₀ : ℝ) : expSlotWeight N s₁ s₀ ≤ 1 := by
  unfold expSlotWeight
  have hden : 0 < Real.exp s₁ + (N : ℝ) * Real.exp s₀ := by positivity
  exact (div_le_one hden).mpr (by linarith [mul_nonneg (Nat.cast_nonneg N) (Real.exp_pos s₀).le])

theorem expSlotWeightFactor (N : ℕ) (s₁ s₀ : ℝ) :
    expSlotWeight N s₁ s₀ * (1 + (N : ℝ) * Real.exp (s₀ - s₁)) = 1 := by
  have hden : 0 < Real.exp s₁ + (N : ℝ) * Real.exp s₀ := by positivity
  unfold expSlotWeight
  rw [Real.exp_sub]
  field_simp [hden.ne', (Real.exp_pos s₁).ne']

/-- **Exponential-Slot Mixture Wald Lower Bound (`expSlotMixtureWald`):**
when the distinguished channel `Q₁, Q₀` enters the observation law with exponential slot weight
`expSlotWeight N s₁ s₀` against `N` uniform distractors at score `s₀`, the Wald–Chernoff expected
stopping time lower bound scales linearly by `1 + N * exp (s₀ - s₁)`. -/
theorem expSlotMixtureWald (N : ℕ) (s₁ s₀ : ℝ)
    {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (B Q₁ Q₀ P₁ P₀ : Act → FinDist Obs)
    (h₁ : ∀ a, Mixed (expSlotWeight N s₁ s₀) (B a) (Q₁ a) (P₁ a))
    (h₀ : ∀ a, Mixed (expSlotWeight N s₁ s₀) (B a) (Q₀ a) (P₀ a))
    (hQ : ActionAbsCont Q₁ Q₀) (test : SeqTest Act Obs) (T : ℕ) {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar) (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1) (hD : 0 < maxActionKl Q₁ Q₀) :
    (1 + (N : ℝ) * Real.exp (s₀ - s₁)) * (binaryKl (1 - βBar) αBar / maxActionKl Q₁ Q₀) ≤
      expectedStop P₁ test [] T := by
  let w := expSlotWeight N s₁ s₀
  let factor := 1 + (N : ℝ) * Real.exp (s₀ - s₁)
  have hw : 0 < w := expSlotWeightPos N s₁ s₀
  have hw1 : w ≤ 1 := expSlotWeightLeOne N s₁ s₀
  have inv : w * factor = 1 := expSlotWeightFactor N s₁ s₀
  have factorEq : factor = 1 / w := (eq_div_iff hw.ne').mpr ((mul_comm factor w).trans inv)
  change factor * _ ≤ _
  calc
    _ = binaryKl (1 - βBar) αBar / (w * maxActionKl Q₁ Q₀) := by
      rw [factorEq]
      ring
    _ ≤ _ := mixedWald hw hw1 B Q₁ Q₀ P₁ P₀ h₁ h₀ hQ test T hα hβ hsum hD

/-- Fair coin observation law `Bern(1/2)`. -/
noncomputable def fairCoin : FinDist Bool := bernDist (1 / 2) (by norm_num) (by norm_num)

/-- Active probe observation law under `H₀`: `Bern(1/4)`. -/
noncomputable def probeDist0 : FinDist Bool := bernDist (1 / 4) (by norm_num) (by norm_num)

/-- Active probe observation law under `H₁`: `Bern(3/4)`. -/
noncomputable def probeDist1 : FinDist Bool := bernDist (3 / 4) (by norm_num) (by norm_num)

noncomputable def passiveChannel0 : Unit → FinDist Bool := fun _ => fairCoin
noncomputable def passiveChannel1 : Unit → FinDist Bool := fun _ => fairCoin

noncomputable def activeChannel0 (a : Bool) : FinDist Bool :=
  if a then probeDist0 else fairCoin

noncomputable def activeChannel1 (a : Bool) : FinDist Bool :=
  if a then probeDist1 else fairCoin

def oneStepProbeTest : SeqTest Bool Bool where
  stop h := !h.isEmpty
  act _ := true
  decide h := h.headD false

theorem passiveActionAbsCont : ActionAbsCont passiveChannel1 passiveChannel0 :=
  fun _ _ h => h

theorem activeActionAbsCont : ActionAbsCont activeChannel1 activeChannel0 := by
  intro a o h
  cases a <;> cases o <;>
    simp [activeChannel0, activeChannel1, fairCoin, probeDist0, probeDist1,
      bernDist, bernWeight] at h ⊢ <;>
    norm_num at h

theorem activeProbeActionKlEq :
    actionKl activeChannel1 activeChannel0 true = (1 / 2 : ℝ) * Real.log 3 := by
  unfold actionKl klDiv klDivFinset
  simp only [activeChannel1, activeChannel0, probeDist1, probeDist0, bernDist, bernWeight,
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

theorem activeMaxActionKlEq :
    maxActionKl activeChannel1 activeChannel0 = (1 / 2 : ℝ) * Real.log 3 := by
  have hpass : actionKl activeChannel1 activeChannel0 false = 0 :=
    (actionKlEqZeroIff activeChannel1 activeChannel0 activeActionAbsCont false).mpr rfl
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hle : maxActionKl activeChannel1 activeChannel0 ≤ (1 / 2 : ℝ) * Real.log 3 := by
    unfold maxActionKl
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ => ?_
    cases a
    · rw [hpass]
      linarith
    · rw [activeProbeActionKlEq]
  have hge : (1 / 2 : ℝ) * Real.log 3 ≤ maxActionKl activeChannel1 activeChannel0 := by
    rw [← activeProbeActionKlEq]
    exact actionKlLeMaxActionKl activeChannel1 activeChannel0 true
  exact le_antisymm hle hge

/-- **Passive Blindness vs. Active Probe Separation (`passiveVsActiveSeparation`):**
1. Any passive channel with `maxActionKl = 0` forces `α_T + β_T = 1` for every test and horizon.
2. Adjoining an active probing action (`Bern(1/4)` vs. `Bern(3/4)`) achieves `0 < actionKl`,
   `α₁ = β₁ = 1/4`, `expectedStop = 1`, and attains equality in `waldChernoffLowerBound`. -/
theorem passiveVsActiveSeparation :
    (∀ {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
      (P₁ P₀ : Act → FinDist Obs),
      ActionAbsCont P₁ P₀ → maxActionKl P₁ P₀ = 0 →
      ∀ (test : SeqTest Act Obs) (T : ℕ),
        alarmProb P₀ test [] T + (1 - alarmProb P₁ test [] T) = 1) ∧
    (maxActionKl passiveChannel1 passiveChannel0 = 0 ∧
      ∀ (test : SeqTest Unit Bool) (T : ℕ),
        alarmProb passiveChannel0 test [] T = alarmProb passiveChannel1 test [] T ∧
        alarmProb passiveChannel0 test [] T + (1 - alarmProb passiveChannel1 test [] T) = 1) ∧
    (0 < actionKl activeChannel1 activeChannel0 true ∧
      alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 ∧
      1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 ∧
      expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 ∧
      binaryKl (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) / maxActionKl activeChannel1 activeChannel0 =
        expectedStop activeChannel1 oneStepProbeTest [] 1) := by
  have hpass0 : maxActionKl passiveChannel1 passiveChannel0 = 0 :=
    (maxActionKlEqZeroIff passiveChannel1 passiveChannel0 passiveActionAbsCont).mpr fun _ => rfl
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hklPos : 0 < actionKl activeChannel1 activeChannel0 true := by
    rw [activeProbeActionKlEq]
    linarith
  have hα1 : alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 := by
    rw [alarmProbSucc]
    simp [alarmProbZero, oneStepProbeTest, activeChannel0, probeDist0, bernDist, bernWeight]
  have hβ1 : 1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 := by
    have h1 : alarmProb activeChannel1 oneStepProbeTest [] 1 = 3 / 4 := by
      rw [alarmProbSucc]
      simp [alarmProbZero, oneStepProbeTest, activeChannel1, probeDist1, bernDist, bernWeight]
    linarith
  have hstop1 : expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 := by
    rw [expectedStopSucc]
    simp [expectedStopZero, oneStepProbeTest]
  have hbin : binaryKl (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 3 := by
    have hsub : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
    rw [hsub]
    have hEq : binaryKl (3 / 4 : ℝ) (1 / 4 : ℝ) =
        actionKl activeChannel1 activeChannel0 true := by
      simp [binaryKl, actionKl, klDiv, activeChannel1, activeChannel0,
        probeDist1, probeDist0, bernDist]
    exact hEq.trans activeProbeActionKlEq
  have hattain :
      binaryKl (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) / maxActionKl activeChannel1 activeChannel0 =
        expectedStop activeChannel1 oneStepProbeTest [] 1 := by
    rw [hbin, activeMaxActionKlEq, hstop1]
    exact div_self (by linarith)
  exact ⟨fun P₁ P₀ hAc hz test T => (zeroMaxActionKlForcesBlindness P₁ P₀ hAc hz test T).2,
    ⟨hpass0, fun test T =>
      zeroMaxActionKlForcesBlindness passiveChannel1 passiveChannel0
        passiveActionAbsCont hpass0 test T⟩,
    ⟨hklPos, hα1, hβ1, hstop1, hattain⟩⟩

/-! ## 4. Abreu–Pearce–Stacchetti (APS) Self-Generation Fixed-Point Equivalence -/

/-- Invariant hypercube `[-M, M]^n` of bounded discounted return vectors. -/
abbrev BoxVec (n : ℕ) (M : ℝ) : Type :=
  { v : Fin n → ℝ // ∀ i : Fin n, |v i| ≤ M }

/-- Finite repeated system with imperfect public monitoring and uniform stage bound `bound`. -/
structure PublicSystem (n : ℕ) (A : Fin n → Type) (Y : Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y] where
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  bound : ℝ
  hbound : 0 ≤ bound
  stageReturn : Fin n → (∀ i, A i) → ℝ
  hstageBound : ∀ i a, |stageReturn i a| ≤ bound
  sigDist : (∀ i, A i) → FinDist Y

/-- Continuation-discounted return for coordinate `i` under action profile `a` and
continuation map `w : Y → BoxVec n G.bound`. -/
noncomputable def discountedReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) (i : Fin n) : ℝ :=
  (1 - G.δ) * G.stageReturn i a + G.δ * ∑ y : Y, (G.sigDist a).w y * (w y).1 i

theorem absDiscountedReturnLe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) (i : Fin n) :
    |discountedReturn G a w i| ≤ G.bound := by
  unfold discountedReturn
  have h1δ : 0 ≤ 1 - G.δ := by linarith [G.hδ1]
  have hδ0 : 0 ≤ G.δ := le_of_lt G.hδ0
  have hsum : |∑ y : Y, (G.sigDist a).w y * (w y).1 i| ≤ G.bound := by
    calc |∑ y : Y, (G.sigDist a).w y * (w y).1 i|
        ≤ ∑ y : Y, |(G.sigDist a).w y * (w y).1 i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Y, (G.sigDist a).w y * |(w y).1 i| :=
          Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg ((G.sigDist a).nonneg y)]
      _ ≤ ∑ y : Y, (G.sigDist a).w y * G.bound :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ((w y).2 i) ((G.sigDist a).nonneg y)
      _ = (∑ y : Y, (G.sigDist a).w y) * G.bound := (Finset.sum_mul _ _ _).symm
      _ = G.bound := by rw [(G.sigDist a).sumEqOne, one_mul]
  calc |(1 - G.δ) * G.stageReturn i a + G.δ * ∑ y : Y, (G.sigDist a).w y * (w y).1 i|
      ≤ |(1 - G.δ) * G.stageReturn i a| + |G.δ * ∑ y : Y, (G.sigDist a).w y * (w y).1 i| :=
        abs_add_le _ _
    _ = (1 - G.δ) * |G.stageReturn i a| + G.δ * |∑ y : Y, (G.sigDist a).w y * (w y).1 i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1δ, abs_of_nonneg hδ0]
    _ ≤ (1 - G.δ) * G.bound + G.δ * G.bound :=
        add_le_add (mul_le_mul_of_nonneg_left (G.hstageBound i a) h1δ)
          (mul_le_mul_of_nonneg_left hsum hδ0)
    _ = G.bound := by ring

/-- Unilateral one-period incentive compatibility. -/
def UnilateralIC {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) : Prop :=
  ∀ (i : Fin n) (a' : A i),
    discountedReturn G (Function.update a i a') w i ≤ discountedReturn G a w i

/-- One-period `k`-strong coalition incentive compatibility. -/
def CoalitionStrongIC {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) : Prop :=
  ∀ (C : Finset (Fin n)), 1 ≤ C.card → C.card ≤ k →
    ∀ (a' : ∀ i, A i), (∀ j, j ∉ C → a' j = a j) →
      ¬ (∀ i ∈ C, discountedReturn G a w i < discountedReturn G a' w i)

theorem coalitionStrongICOfLe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    {G : PublicSystem n A Y} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {a : ∀ i, A i} {w : Y → BoxVec n G.bound}
    (h : CoalitionStrongIC G k₂ a w) : CoalitionStrongIC G k₁ a w :=
  fun C h1 hle => h C h1 (le_trans hle hk)

theorem coalitionStrongICOneIffUnilateralIC {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) :
    CoalitionStrongIC G 1 a w ↔ UnilateralIC G a w := by
  constructor
  · intro hC i a'
    by_contra hlt
    replace hlt : discountedReturn G a w i < discountedReturn G (Function.update a i a') w i :=
      lt_of_not_ge hlt
    have hcard : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    refine hC {i} (le_of_eq hcard.symm) (le_of_eq hcard) (Function.update a i a') ?_ ?_
    · intro j hj
      have hne : j ≠ i := by simpa using hj
      exact Function.update_of_ne hne a' a
    · intro j hj
      have hji : j = i := by simpa using hj
      subst hji
      exact hlt
  · intro hU C h1 hle a' hagree hstrict
    have hcard : C.card = 1 := le_antisymm hle h1
    rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩
    have ha' : a' = Function.update a i (a' i) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hagree j (by simpa using hji)
    have hlt : discountedReturn G a w i < discountedReturn G (Function.update a i (a' i)) w i := by
      rw [← ha']
      exact hstrict i (Finset.mem_singleton_self i)
    exact not_lt_of_ge (hU i (a' i)) hlt

/-- Abreu–Pearce–Stacchetti (1990) self-generation operator `B_k(W)`. -/
def apsOp {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (W : Set (BoxVec n G.bound)) : Set (BoxVec n G.bound) :=
  { v | ∃ (α : ∀ i, A i) (w : Y → BoxVec n G.bound),
      (∀ y, w y ∈ W) ∧
      (∀ i, v.1 i = discountedReturn G α w i) ∧
      UnilateralIC G α w ∧
      CoalitionStrongIC G k α w }

theorem apsOpMono {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) : Monotone (apsOp G k) := by
  intro _ _ hsub _ ⟨α, w, hw, heq, hU, hC⟩
  exact ⟨α, w, fun y => hsub (hw y), heq, hU, hC⟩

/-- Bundled monotone order homomorphism on `Set (BoxVec n G.bound)`. -/
def apsOrderHom {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) :
    Set (BoxVec n G.bound) →o Set (BoxVec n G.bound) where
  toFun := apsOp G k
  monotone' := apsOpMono G k

/-- Greatest self-generating value set `E_k(G) := OrderHom.gfp (apsOrderHom G k)`. -/
def SelfGenSet {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) : Set (BoxVec n G.bound) :=
  OrderHom.gfp (apsOrderHom G k)

theorem selfGenSetEqApsOp {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) :
    SelfGenSet G k = apsOp G k (SelfGenSet G k) :=
  (apsOrderHom G k).map_gfp.symm

theorem apsSelfGenerationSubset {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) {W : Set (BoxVec n G.bound)}
    (hW : W ⊆ apsOp G k W) : W ⊆ SelfGenSet G k :=
  (apsOrderHom G k).le_gfp hW

theorem selfGenSetIffCoreGfp {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (v : BoxVec n G.bound) :
    v ∈ SelfGenSet G k ↔ Gfp (fun W u => u ∈ apsOp G k W) v :=
  Iff.rfl

/-- A public strategy assigns an action profile to every finite public signal history. -/
abbrev PublicStrategy {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (_G : PublicSystem n A Y) : Type :=
  List Y → (∀ i, A i)

/-- Discounted `T`-horizon expected return from public history `h` under `σ`. -/
noncomputable def horizonReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G)
    (h : List Y) (T : ℕ) (i : Fin n) : ℝ :=
  Nat.rec (motive := fun _ => List Y → Fin n → ℝ)
    (fun _ _ => 0)
    (fun _ rec h' i' =>
      (1 - G.δ) * G.stageReturn i' (σ h') +
        G.δ * ∑ y : Y, (G.sigDist (σ h')).w y * rec (h' ++ [y]) i')
    T h i

theorem horizonReturnZero {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (h : List Y) (i : Fin n) :
    horizonReturn G σ h 0 i = 0 := rfl

theorem horizonReturnSucc {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (h : List Y) (T : ℕ) (i : Fin n) :
    horizonReturn G σ h (T + 1) i =
      (1 - G.δ) * G.stageReturn i (σ h) +
        G.δ * ∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i := rfl

/-- Infinite-horizon discounted return `v` from public history `h` under strategy `σ`. -/
def InfiniteReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (h : List Y) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, Filter.Tendsto (fun T => horizonReturn G σ h T i) Filter.atTop (nhds (v i))

/-- Public Perfect Equilibrium `(σ, V)` of `G`. -/
def IsPublicPerfectEq {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound) : Prop :=
  (∀ h, InfiniteReturn G σ h (V h).1) ∧
  (∀ h, UnilateralIC G (σ h) (fun y => V (h ++ [y])))

/-- One-period `k`-strong coalition Public Perfect Equilibrium `(σ, V)`. -/
def IsOnePeriodCoalitionPpe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (σ : PublicStrategy G)
    (V : List Y → BoxVec n G.bound) : Prop :=
  IsPublicPerfectEq G σ V ∧
  (∀ h, CoalitionStrongIC G k (σ h) (fun y => V (h ++ [y])))

theorem isOnePeriodCoalitionPpeOneIff {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound) :
    IsOnePeriodCoalitionPpe G 1 σ V ↔ IsPublicPerfectEq G σ V := by
  constructor
  · exact And.left
  · intro hPpe
    exact ⟨hPpe, fun h => (coalitionStrongICOneIffUnilateralIC G _ _).mpr (hPpe.2 h)⟩

theorem absHorizonReturnSubLeOfBellman {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hBell : ∀ h i, (V h).1 i = discountedReturn G (σ h) (fun y => V (h ++ [y])) i) :
    ∀ (T : ℕ) (h : List Y) (i : Fin n),
      |horizonReturn G σ h T i - (V h).1 i| ≤ G.bound * G.δ ^ T
  | 0, h, i => by
    rw [horizonReturnZero, zero_sub, abs_neg, pow_zero, mul_one]
    exact (V h).2 i
  | T + 1, h, i => by
    have hdiff :
        horizonReturn G σ h (T + 1) i - (V h).1 i =
          G.δ * ∑ y : Y, (G.sigDist (σ h)).w y *
            (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i) := by
      rw [hBell h i, horizonReturnSucc]
      unfold discountedReturn
      dsimp only
      have hsub :
          (∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i) -
            (∑ y : Y, (G.sigDist (σ h)).w y * (V (h ++ [y])).1 i) =
            ∑ y : Y, (G.sigDist (σ h)).w y *
              (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [← hsub]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (le_of_lt G.hδ0)]
    have hsum :
        |∑ y : Y, (G.sigDist (σ h)).w y *
            (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)| ≤
          G.bound * G.δ ^ T := by
      calc |∑ y : Y, (G.sigDist (σ h)).w y *
              (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)|
          ≤ ∑ y : Y, |(G.sigDist (σ h)).w y *
              (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : Y, (G.sigDist (σ h)).w y *
              |horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i| :=
            Finset.sum_congr rfl fun y _ => by
              rw [abs_mul, abs_of_nonneg ((G.sigDist (σ h)).nonneg y)]
        _ ≤ ∑ y : Y, (G.sigDist (σ h)).w y * (G.bound * G.δ ^ T) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left
                (absHorizonReturnSubLeOfBellman G σ V hBell T (h ++ [y]) i)
                ((G.sigDist (σ h)).nonneg y)
        _ = (∑ y : Y, (G.sigDist (σ h)).w y) * (G.bound * G.δ ^ T) :=
            (Finset.sum_mul _ _ _).symm
        _ = G.bound * G.δ ^ T := by rw [(G.sigDist (σ h)).sumEqOne, one_mul]
    calc G.δ * |∑ y : Y, (G.sigDist (σ h)).w y *
            (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)|
        ≤ G.δ * (G.bound * G.δ ^ T) := mul_le_mul_of_nonneg_left hsum (le_of_lt G.hδ0)
      _ = G.bound * G.δ ^ (T + 1) := by rw [pow_succ]; ring

theorem infiniteReturnOfBellman {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hBell : ∀ h i, (V h).1 i = discountedReturn G (σ h) (fun y => V (h ++ [y])) i)
    (h : List Y) : InfiniteReturn G σ h (V h).1 := by
  intro i
  have hpow : Filter.Tendsto (fun T : ℕ => G.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1
  have htail : Filter.Tendsto (fun T : ℕ => G.bound * G.δ ^ T) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hpow.const_mul G.bound
  have hlo : Filter.Tendsto (fun T : ℕ => (V h).1 i - G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V h).1 i)) := by
    simpa [sub_zero] using tendsto_const_nhds.sub htail
  have hhi : Filter.Tendsto (fun T : ℕ => (V h).1 i + G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V h).1 i)) := by
    simpa [add_zero] using tendsto_const_nhds.add htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro T
    have hb := abs_sub_le_iff.mp (absHorizonReturnSubLeOfBellman G σ V hBell T h i)
    linarith [hb.2]
  · intro T
    have hb := abs_sub_le_iff.mp (absHorizonReturnSubLeOfBellman G σ V hBell T h i)
    linarith [hb.1]

theorem bellmanOfInfiniteReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hInf : ∀ h, InfiniteReturn G σ h (V h).1) (h : List Y) (i : Fin n) :
    (V h).1 i = discountedReturn G (σ h) (fun y => V (h ++ [y])) i := by
  have hL : Filter.Tendsto (fun T => horizonReturn G σ h (T + 1) i)
      Filter.atTop (nhds ((V h).1 i)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (hInf h i)
  have hR : Filter.Tendsto (fun T => horizonReturn G σ h (T + 1) i)
      Filter.atTop (nhds (discountedReturn G (σ h) (fun y => V (h ++ [y])) i)) := by
    simp_rw [horizonReturnSucc]
    unfold discountedReturn
    refine tendsto_const_nhds.add ?_
    refine Filter.Tendsto.const_mul G.δ ?_
    refine tendsto_finsetSum Finset.univ fun y _ => ?_
    exact (hInf (h ++ [y]) i).const_mul ((G.sigDist (σ h)).w y)
  exact tendsto_nhds_unique hL hR

theorem horizonReturnLeOfUnilateralDev {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ σ' : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hPpe : IsPublicPerfectEq G σ V) (i : Fin n)
    (hdev : ∀ h j, j ≠ i → σ' h j = σ h j) :
    ∀ (T : ℕ) (h : List Y),
      horizonReturn G σ' h T i ≤ (V h).1 i + G.bound * G.δ ^ T
  | 0, h => by
    rw [horizonReturnZero, pow_zero, mul_one]
    have hneg := (abs_le.mp ((V h).2 i)).1
    linarith
  | T + 1, h => by
    rw [horizonReturnSucc]
    have hupd : σ' h = Function.update (σ h) i (σ' h i) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hdev h j hji
    have hsum :
        ∑ y : Y, (G.sigDist (σ' h)).w y * horizonReturn G σ' (h ++ [y]) T i ≤
          (∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) + G.bound * G.δ ^ T := by
      calc ∑ y : Y, (G.sigDist (σ' h)).w y * horizonReturn G σ' (h ++ [y]) T i
          ≤ ∑ y : Y, (G.sigDist (σ' h)).w y * ((V (h ++ [y])).1 i + G.bound * G.δ ^ T) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left
                (horizonReturnLeOfUnilateralDev G σ σ' V hPpe i hdev T (h ++ [y]))
                ((G.sigDist (σ' h)).nonneg y)
        _ = (∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) +
              (∑ y : Y, (G.sigDist (σ' h)).w y) * (G.bound * G.δ ^ T) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = (∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) + G.bound * G.δ ^ T := by
            rw [(G.sigDist (σ' h)).sumEqOne, one_mul]
    have hIc : discountedReturn G (σ' h) (fun y => V (h ++ [y])) i ≤ (V h).1 i := by
      rw [bellmanOfInfiniteReturn G σ V hPpe.1 h i, hupd]
      exact hPpe.2 h i (σ' h i)
    have hmul :
        G.δ * ∑ y : Y, (G.sigDist (σ' h)).w y * horizonReturn G σ' (h ++ [y]) T i ≤
          G.δ * ((∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) + G.bound * G.δ ^ T) :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt G.hδ0)
    have hev : discountedReturn G (σ' h) (fun y => V (h ++ [y])) i =
        (1 - G.δ) * G.stageReturn i (σ' h) +
          G.δ * ∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i := rfl
    have hpow : G.δ * (G.bound * G.δ ^ T) = G.bound * G.δ ^ (T + 1) := by
      rw [pow_succ]; ring
    linarith

/-- One-Shot Deviation Principle against arbitrary history-dependent unilateral deviations. -/
theorem oneShotDeviationPrinciple {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ σ' : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hPpe : IsPublicPerfectEq G σ V) (i : Fin n)
    (hdev : ∀ h j, j ≠ i → σ' h j = σ h j)
    (h : List Y) (v' : Fin n → ℝ) (hInf' : InfiniteReturn G σ' h v') :
    v' i ≤ (V h).1 i := by
  have hpow : Filter.Tendsto (fun T : ℕ => G.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1
  have htail : Filter.Tendsto (fun T : ℕ => (V h).1 i + G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V h).1 i)) := by
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hpow.const_mul G.bound)
  exact le_of_tendsto_of_tendsto' (hInf' i) htail
    (fun T => horizonReturnLeOfUnilateralDev G σ σ' V hPpe i hdev T h)

theorem apsSelfGenerationExtractsCoalitionPpe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) {W : Set (BoxVec n G.bound)}
    (hW : W ⊆ apsOp G k W) {v₀ : BoxVec n G.bound} (hv₀ : v₀ ∈ W) :
    ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
      V [] = v₀ ∧ (∀ h, V h ∈ W) ∧ IsOnePeriodCoalitionPpe G k σ V := by
  let S := { v : BoxVec n G.bound // v ∈ W }
  let actOf : S → (∀ i, A i) := fun x => Classical.choose (hW x.2)
  let contOf : S → (Y → BoxVec n G.bound) :=
    fun x => Classical.choose (Classical.choose_spec (hW x.2))
  have hSpec : ∀ x : S,
      (∀ y, contOf x y ∈ W) ∧
      (∀ i, x.1.1 i = discountedReturn G (actOf x) (contOf x) i) ∧
      UnilateralIC G (actOf x) (contOf x) ∧
      CoalitionStrongIC G k (actOf x) (contOf x) :=
    fun x => Classical.choose_spec (Classical.choose_spec (hW x.2))
  let stepState : S → Y → S := fun x y => ⟨contOf x y, (hSpec x).1 y⟩
  let stateAt : List Y → S := fun h => h.foldl stepState ⟨v₀, hv₀⟩
  let σ : PublicStrategy G := fun h => actOf (stateAt h)
  let V : List Y → BoxVec n G.bound := fun h => (stateAt h).1
  have hStep : ∀ h y, V (h ++ [y]) = contOf (stateAt h) y := by
    intro h y
    show ((h ++ [y]).foldl stepState ⟨v₀, hv₀⟩).1 = contOf (stateAt h) y
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hBell : ∀ h i, (V h).1 i = discountedReturn G (σ h) (fun y => V (h ++ [y])) i := by
    intro h i
    have hfun : (fun y => V (h ++ [y])) = contOf (stateAt h) := funext (hStep h)
    rw [hfun]
    exact (hSpec (stateAt h)).2.1 i
  refine ⟨σ, V, rfl, fun h => (stateAt h).2, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact infiniteReturnOfBellman G σ V hBell h
  · intro h
    have hfun : (fun y => V (h ++ [y])) = contOf (stateAt h) := funext (hStep h)
    rw [hfun]
    exact (hSpec (stateAt h)).2.2.1
  · intro h
    have hfun : (fun y => V (h ++ [y])) = contOf (stateAt h) := funext (hStep h)
    rw [hfun]
    exact (hSpec (stateAt h)).2.2.2

theorem coalitionPpeValuesSelfGenerating {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hCppe : IsOnePeriodCoalitionPpe G k σ V) :
    let W : Set (BoxVec n G.bound) := { u | ∃ h : List Y, V h = u }
    W ⊆ apsOp G k W ∧ V [] ∈ SelfGenSet G k := by
  intro W
  have hW : W ⊆ apsOp G k W := by
    intro u ⟨h, hu⟩
    subst hu
    refine ⟨σ h, fun y => V (h ++ [y]), fun y => ⟨h ++ [y], rfl⟩, ?_, hCppe.1.2 h, hCppe.2 h⟩
    exact fun i => bellmanOfInfiniteReturn G σ V hCppe.1.1 h i
  refine ⟨hW, (selfGenSetIffCoreGfp G k (V [])).mpr ?_⟩
  exact gfpGreatest (K := W) (fun _ hu => hW hu) (V []) ⟨[], rfl⟩

/-- **APS Self-Generation Fixed-Point Equivalence (`memSelfGenIffPpe`, P3 construction):**
refines `Dao.Core.Kernel.Fixpoint.gfpFixed`: `v₀ ∈ SelfGenSet G k` if and only if `v₀` is realized
as the initial return vector of a one-period `k`-strong coalition Public Perfect Equilibrium `(σ, V)`. -/
@[pillar P3 construction, refines Dao.Core.Kernel.Fixpoint.gfpFixed]
theorem memSelfGenIffPpe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (v₀ : BoxVec n G.bound) :
    v₀ ∈ SelfGenSet G k ↔
      ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
        V [] = v₀ ∧ IsOnePeriodCoalitionPpe G k σ V := by
  constructor
  · intro hv₀
    let F := fun (W : Set (BoxVec n G.bound)) u => u ∈ apsOp G k W
    have hMono : MonotoneOp F :=
      fun _ _ hsub _ hu => apsOpMono G k (fun {_} hx => hsub _ hx) hu
    let W : Set (BoxVec n G.bound) := Gfp F
    have hW : W ⊆ apsOp G k W := fun {v} => (gfpFixed hMono v).mp
    have hv : v₀ ∈ W := (selfGenSetIffCoreGfp G k v₀).mp hv₀
    rcases apsSelfGenerationExtractsCoalitionPpe G k hW hv with ⟨σ, V, h0, _, hCppe⟩
    exact ⟨σ, V, h0, hCppe⟩
  · rintro ⟨σ, V, h0, hCppe⟩
    rw [← h0]
    exact (coalitionPpeValuesSelfGenerating G k σ V hCppe).2

/-- Unilateral (`k = 1`) specialization of `memSelfGenIffPpe`. -/
theorem memSelfGenIffUnilateralPpe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (v₀ : BoxVec n G.bound) :
    v₀ ∈ SelfGenSet G 1 ↔
      ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
        V [] = v₀ ∧ IsPublicPerfectEq G σ V := by
  rw [memSelfGenIffPpe G 1 v₀]
  constructor
  · rintro ⟨σ, V, h0, hCppe⟩
    exact ⟨σ, V, h0, hCppe.1⟩
  · rintro ⟨σ, V, h0, hPpe⟩
    exact ⟨σ, V, h0, (isOnePeriodCoalitionPpeOneIff G σ V).mpr hPpe⟩

end StochasticSynthesis

/-! ## 5. Partial-Observation Belief Synthesis -/

universe u v w

/-- A partial-observation transition system with invariant predicate `Guard`. -/
structure ObsTransitionSystem (X : Type u) (Act : Type v) (Obs : Type w) where
  Step : X → Act → X → Prop
  obs : X → Obs
  Guard : X → Prop

/-- Anti-deadlock admissibility: action `a` admits at least one successor from every state in `B`. -/
def AdmissibleAct {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B : Set X) (a : Act) : Prop :=
  ∀ x ∈ B, ∃ x', G.Step x a x'

theorem admissibleActMono {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₁ B₂ : Set X} {a : Act}
    (hsub : B₁ ⊆ B₂) (hadm : AdmissibleAct G B₂ a) : AdmissibleAct G B₁ a :=
  fun x hx => hadm x (hsub hx)

/-- Belief update along action `a` and resulting observation `o`. -/
def beliefNext {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B : Set X) (a : Act) (o : Obs) : Set X :=
  { x' | G.obs x' = o ∧ ∃ x ∈ B, G.Step x a x' }

theorem beliefNextMono {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂) (a : Act) (o : Obs) :
    beliefNext G B₁ a o ⊆ beliefNext G B₂ a o :=
  fun _ ⟨ho, x, hx, hstep⟩ => ⟨ho, x, hsub hx, hstep⟩

theorem beliefNonemptyOfBeliefNextNonempty {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B : Set X} {a : Act} {o : Obs}
    (hne : (beliefNext G B a o).Nonempty) : B.Nonempty := by
  obtain ⟨_, _, x, hx, _⟩ := hne
  exact ⟨x, hx⟩

/-- Belief-space one-step guard operator on sets of belief states. -/
def guardOp {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (W : Set (Set X)) : Set (Set X) :=
  { B | (∀ x ∈ B, G.Guard x) ∧
        ∃ a : Act, AdmissibleAct G B a ∧
          ∀ o : Obs, (beliefNext G B a o).Nonempty → beliefNext G B a o ∈ W }

theorem guardOpMono {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) : Monotone (guardOp G) := by
  intro _ _ hW _ ⟨hguard, a, hadm, hnext⟩
  exact ⟨hguard, a, hadm, fun o hne => hW (hnext o hne)⟩

/-- Monotone order homomorphism packaging `guardOp G` for Knaster–Tarski. -/
def guardOrderHom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) : Set (Set X) →o Set (Set X) :=
  ⟨guardOp G, guardOpMono G⟩

/-- Greatest fixed point of the belief-space guard operator. -/
def WinningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) : Set (Set X) :=
  OrderHom.gfp (guardOrderHom G)

/-- 信念算子的两种最大不动点都由它的后不动集取并而成。 -/
theorem winningBeliefIffCoreGfp {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B : Set X) :
    B ∈ WinningBelief G ↔ Gfp (fun W B' => B' ∈ guardOp G W) B :=
  Iff.rfl

theorem winningBeliefUnfold {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) :
    WinningBelief G = guardOp G (WinningBelief G) :=
  (OrderHom.map_gfp (guardOrderHom G)).symm

theorem postfixedSubsetWinningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {W : Set (Set X)}
    (hpost : W ⊆ guardOp G W) : W ⊆ WinningBelief G :=
  OrderHom.le_gfp (guardOrderHom G) hpost

theorem winningBeliefGuard {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B : Set X} (hB : B ∈ WinningBelief G) :
    ∀ x ∈ B, G.Guard x := by
  rw [winningBeliefUnfold] at hB
  exact hB.1

/-- Pure observation-history policy choosing actions solely from observed history `List Obs`. -/
abbrev ObsPolicy (Obs : Type w) (Act : Type v) : Type (max w v) :=
  List Obs → Act

/-- Operational execution relation under observation-history policy `π` from initial belief `B₀`. -/
inductive ObsRun {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    List Obs → X → Prop where
  | init {x₀ : X} : x₀ ∈ B₀ → ObsRun G B₀ π [] x₀
  | step {hist : List Obs} {x x' : X} :
      ObsRun G B₀ π hist x → G.Step x (π hist) x' →
      ObsRun G B₀ π (hist ++ [G.obs x']) x'

/-- Policy `π` preserves `G.Guard` and avoids deadlock along every compatible observation run
from initial belief `B₀`. -/
def GuardPreserving {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) : Prop :=
  ∀ hist x, ObsRun G B₀ π hist x → G.Guard x ∧ ∃ x', G.Step x (π hist) x'

def beliefFrom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (π : ObsPolicy Obs Act) :
    List Obs → Set X → List Obs → Set X
  | _, B, [] => B
  | pre, B, o :: rest => beliefFrom G π (pre ++ [o]) (beliefNext G B (π pre) o) rest

def beliefAlong {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act)
    (hist : List Obs) : Set X :=
  beliefFrom G π [] B₀ hist

theorem beliefFromAppend {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (π : ObsPolicy Obs Act) (xs ys : List Obs) :
    ∀ (pre : List Obs) (B : Set X),
      beliefFrom G π pre B (xs ++ ys) =
        beliefFrom G π (pre ++ xs) (beliefFrom G π pre B xs) ys := by
  induction xs with
  | nil =>
    intro pre B
    simp [beliefFrom]
  | cons o xs ih =>
    intro pre B
    simp only [List.cons_append, beliefFrom]
    rw [ih (pre ++ [o]) (beliefNext G B (π pre) o), List.append_assoc]
    rfl

theorem beliefAlongNil {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    beliefAlong G B₀ π [] = B₀ := rfl

theorem beliefAlongSnoc {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act)
    (hist : List Obs) (o : Obs) :
    beliefAlong G B₀ π (hist ++ [o]) = beliefNext G (beliefAlong G B₀ π hist) (π hist) o := by
  unfold beliefAlong
  rw [beliefFromAppend]
  simp [beliefFrom]

theorem memBeliefAlongIffObsRun {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act)
    (hist : List Obs) (x : X) :
    x ∈ beliefAlong G B₀ π hist ↔ ObsRun G B₀ π hist x := by
  constructor
  · induction hist using List.reverseRecOn generalizing x with
    | nil =>
      intro hx
      rw [beliefAlongNil] at hx
      exact ObsRun.init hx
    | append_singleton hist o ih =>
      intro hx'
      rw [beliefAlongSnoc] at hx'
      obtain ⟨ho, x₀, hx₀, hstep⟩ := hx'
      rw [← ho]
      exact ObsRun.step (ih x₀ hx₀) hstep
  · intro hrun
    induction hrun with
    | init hx₀ =>
      rw [beliefAlongNil]
      exact hx₀
    | step _ hstep ih =>
      rw [beliefAlongSnoc]
      exact ⟨rfl, _, ih, hstep⟩

noncomputable def chooseWinningAct {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (B : Set X) : Act :=
  @dite _ (B ∈ WinningBelief G) (Classical.propDecidable _)
    (fun h => Classical.choose ((winningBeliefUnfold G ▸ h : B ∈ guardOp G (WinningBelief G)).2))
    (fun _ => fallback)

theorem chooseWinningActSpec {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act)
    {B : Set X} (hB : B ∈ WinningBelief G) :
    AdmissibleAct G B (chooseWinningAct G fallback B) ∧
      ∀ o : Obs, (beliefNext G B (chooseWinningAct G fallback B) o).Nonempty →
        beliefNext G B (chooseWinningAct G fallback B) o ∈ WinningBelief G := by
  unfold chooseWinningAct
  rw [dif_pos hB]
  exact Classical.choose_spec ((winningBeliefUnfold G ▸ hB : B ∈ guardOp G (WinningBelief G)).2)

noncomputable def trackBeliefFrom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) : Set X → List Obs → Set X
  | B, [] => B
  | B, o :: rest => trackBeliefFrom G fallback (beliefNext G B (chooseWinningAct G fallback B) o) rest

theorem trackBeliefFromAppend {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (xs ys : List Obs) :
    ∀ B : Set X,
      trackBeliefFrom G fallback B (xs ++ ys) =
        trackBeliefFrom G fallback (trackBeliefFrom G fallback B xs) ys := by
  induction xs with
  | nil => intro B; rfl
  | cons o xs ih =>
    intro B
    simp only [List.cons_append, trackBeliefFrom]
    exact ih (beliefNext G B (chooseWinningAct G fallback B) o)

noncomputable def synthBelief {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (B₀ : Set X)
    (hist : List Obs) : Set X :=
  trackBeliefFrom G fallback B₀ hist

noncomputable def synthPolicy {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (B₀ : Set X) : ObsPolicy Obs Act :=
  fun hist => chooseWinningAct G fallback (synthBelief G fallback B₀ hist)

theorem synthBeliefSnoc {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (B₀ : Set X)
    (hist : List Obs) (o : Obs) :
    synthBelief G fallback B₀ (hist ++ [o]) =
      beliefNext G (synthBelief G fallback B₀ hist) (synthPolicy G fallback B₀ hist) o := by
  unfold synthBelief synthPolicy
  rw [trackBeliefFromAppend]
  rfl

theorem beliefAlongSynthPolicy {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act) (B₀ : Set X) (hist : List Obs) :
    beliefAlong G B₀ (synthPolicy G fallback B₀) hist = synthBelief G fallback B₀ hist := by
  induction hist using List.reverseRecOn with
  | nil => rfl
  | append_singleton hist o ih => rw [beliefAlongSnoc, synthBeliefSnoc, ih]

theorem synthBeliefMemWinningOfNonempty {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act)
    {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    ∀ hist : List Obs, (synthBelief G fallback B₀ hist).Nonempty →
      synthBelief G fallback B₀ hist ∈ WinningBelief G := by
  intro hist
  induction hist using List.reverseRecOn with
  | nil => intro _; exact hB₀
  | append_singleton hist o ih =>
    intro hne
    rw [synthBeliefSnoc] at hne ⊢
    have hprevNe : (synthBelief G fallback B₀ hist).Nonempty :=
      beliefNonemptyOfBeliefNextNonempty hne
    have hprevWin : synthBelief G fallback B₀ hist ∈ WinningBelief G := ih hprevNe
    exact (chooseWinningActSpec G fallback hprevWin).2 o hne

/-- Closed-loop `Dao.Core.Kernel.Unfolding.Process` pairing observation history `List Obs` with state `X`. -/
def closedLoopProcess {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (π : ObsPolicy Obs Act) :
    Process (List Obs × X) Unit where
  step s _ s' := G.Step s.2 (π s.1) s'.2 ∧ s'.1 = s.1 ++ [G.obs s'.2]

/-- 合成信念包含实际状态的闭环不变量，同时保证守卫成立且闭环还能走一步。 -/
theorem synthPolicyClosedLoopCert {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act)
    {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    let P := closedLoopProcess G (synthPolicy G fallback B₀)
    ViabilityCert P (fun p => G.Guard p.2 ∧ ∃ q, P.step p () q)
      (fun p => p.2 ∈ synthBelief G fallback B₀ p.1) := by
  intro P
  constructor
  · intro p hx
    have hwin := synthBeliefMemWinningOfNonempty G fallback hB₀ p.1 ⟨p.2, hx⟩
    obtain ⟨x', hstep⟩ := (chooseWinningActSpec G fallback hwin).1 p.2 hx
    exact ⟨winningBeliefGuard hwin p.2 hx, (p.1 ++ [G.obs x'], x'), hstep, rfl⟩
  · intro s _ t hstep hx
    rw [hstep.2, synthBeliefSnoc]
    exact ⟨rfl, s.2, hx, hstep.1⟩

theorem synthPolicyGuardPreserving {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (fallback : Act)
    {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    GuardPreserving G B₀ (synthPolicy G fallback B₀) := by
  let P := closedLoopProcess G (synthPolicy G fallback B₀)
  have cert := synthPolicyClosedLoopCert G fallback hB₀
  intro hist x hrun
  have hreach : ∃ x₀ ∈ B₀, Reach P ([], x₀) (hist, x) := by
    induction hrun with
    | init hx => exact ⟨_, hx, Reach.refl P _⟩
    | step _ hstep ih =>
      obtain ⟨x₀, hx₀, hr⟩ := ih
      exact ⟨x₀, hx₀, hr.trans (Reach.ofStep (a := ()) ⟨hstep, rfl⟩)⟩
  obtain ⟨_, hx₀, hr⟩ := hreach
  obtain ⟨hg, q, hstep⟩ := cert.kernel (s := ([], _)) hx₀ _ hr
  exact ⟨hg, q.2, hstep.1⟩

/-- **Partial-Observation Belief Synthesis (`winningBeliefIffSafePolicy`, P4 construction):**
refines `Dao.Core.Kernel.Fixpoint.kernelIffGfp`: an initial belief `B₀` lies in the Knaster–Tarski
greatest fixed point `WinningBelief G` if and only if there exists a pure observation-history
policy `π : ObsPolicy Obs Act` satisfying `GuardPreserving G B₀ π`. -/
@[pillar P4 construction, refines Dao.Core.Kernel.Fixpoint.kernelIffGfp]
theorem winningBeliefIffSafePolicy {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) :
    B₀ ∈ WinningBelief G ↔ ∃ π : ObsPolicy Obs Act, GuardPreserving G B₀ π := by
  constructor
  · intro hB₀
    obtain ⟨fallback, _, _⟩ := ((winningBeliefUnfold G).subset hB₀).2
    exact ⟨synthPolicy G fallback B₀, synthPolicyGuardPreserving G fallback hB₀⟩
  · rintro ⟨π, hsafe⟩
    let W : Set (Set X) := { B | ∃ hist : List Obs, B = beliefAlong G B₀ π hist }
    have hpost : W ⊆ guardOp G W := by
      rintro B ⟨hist, rfl⟩
      refine ⟨fun x hx => (hsafe hist x ((memBeliefAlongIffObsRun G B₀ π hist x).mp hx)).1,
        π hist,
        fun x hx => (hsafe hist x ((memBeliefAlongIffObsRun G B₀ π hist x).mp hx)).2,
        fun o _ => ⟨hist ++ [o], (beliefAlongSnoc G B₀ π hist o).symm⟩⟩
    apply (winningBeliefIffCoreGfp G B₀).mpr
    exact gfpGreatest (K := W) (fun _ hB => hpost hB) B₀ ⟨[], rfl⟩

theorem existsRunOfNonblockingInvariant {S : Type u}
    {P : Process S Unit} {K : S → Prop}
    (hinv : Invariant P K) (hstep : ∀ s, K s → ∃ s', P.step s () s')
    {s₀ : S} (hs₀ : K s₀) :
    ∃ r : Run P, r.state 0 = s₀ ∧ ∀ n, K (r.state n) := by
  let nextSub : { s : S // K s } → { s : S // K s } := fun p =>
    let s' := Classical.choose (hstep p.1 p.2)
    have hps : P.step p.1 () s' := Classical.choose_spec (hstep p.1 p.2)
    ⟨s', hinv p.1 () s' hps p.2⟩
  let seq : ℕ → { s : S // K s } := Nat.rec ⟨s₀, hs₀⟩ (fun _ cur => nextSub cur)
  refine ⟨⟨fun n => (seq n).1, fun _ => (), fun n => ?_⟩, rfl, fun n => (seq n).2⟩
  exact Classical.choose_spec (hstep (seq n).1 (seq n).2)

theorem guardPreservingClosedLoopCert {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} {π : ObsPolicy Obs Act}
    (hsafe : GuardPreserving G B₀ π) :
    ViabilityCert (closedLoopProcess G π)
      (fun p => G.Guard p.2) (fun p => ObsRun G B₀ π p.1 p.2) := by
  refine ⟨fun p hp => (hsafe p.1 p.2 hp).1, fun s _ s' hstep hs => ?_⟩
  rcases hstep with ⟨hgstep, hhist⟩
  rw [hhist]
  exact ObsRun.step hs hgstep

/-- Every belief in `WinningBelief G` induces a closed-loop `ViabilityKernel`, `Gfp` certificate
via `kernelIffGfp`, and infinite guarded `Run`. -/
theorem winningBeliefClosedLoopKernel {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    ∃ π : ObsPolicy Obs Act,
      (∀ x₀ ∈ B₀, ViabilityKernel (closedLoopProcess G π) (fun p => G.Guard p.2) ([], x₀) ∧
        Gfp (guardBoxOp (stepRel (closedLoopProcess G π)) (fun p => G.Guard p.2)) ([], x₀)) ∧
      (∀ x₀ ∈ B₀, ∃ r : Run (closedLoopProcess G π),
        r.state 0 = ([], x₀) ∧ ∀ n, G.Guard (r.state n).2) := by
  obtain ⟨fallback, _, _⟩ := ((winningBeliefUnfold G).subset hB₀).2
  let π := synthPolicy G fallback B₀
  have cert := synthPolicyClosedLoopCert G fallback hB₀
  refine ⟨π, fun x₀ hx₀ => ?_, fun x₀ hx₀ => ?_⟩
  · have hk : ViabilityKernel (closedLoopProcess G π) (fun p => G.Guard p.2) ([], x₀) :=
      fun t ht => (cert.kernel (s := ([], x₀)) hx₀ t ht).1
    exact ⟨hk, kernelIffGfp.mp hk⟩
  · obtain ⟨r, hr0, hrK⟩ := existsRunOfNonblockingInvariant cert.closed
      (fun s hs => (cert.within s hs).2) (s₀ := ([], x₀)) hx₀
    exact ⟨r, hr0, fun n => (cert.within (r.state n) (hrK n)).1⟩

/-! ### `Core.JointKernel` Bridge (`KnowsAlways` / `JointKernel` on Belief-Consistent Histories) -/

/-- States reachable along observation histories consistent with `ObsRun G B₀ π`. -/
abbrev ObsRunState {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    Type (max u w) :=
  { p : List Obs × X // ObsRun G B₀ π p.1 p.2 }

/-- Closed-loop `Dao.Core.Kernel.Unfolding.Process` restricted to `ObsRunState G B₀ π`. -/
def obsRunProcess {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    Process (ObsRunState G B₀ π) Unit where
  step s _ s' := G.Step s.1.2 (π s.1.1) s'.1.2 ∧ s'.1.1 = s.1.1 ++ [G.obs s'.1.2]

/-- Live guard predicate on `ObsRunState G B₀ π`: guard holds and a closed-loop step exists. -/
def obsRunLiveGuard {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act)
    (s : ObsRunState G B₀ π) : Prop :=
  G.Guard s.1.2 ∧ Dao.Core.Kernel.JointKernel.CanStep (obsRunProcess G B₀ π) s

private theorem obsRunReachOfObsRun {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} {π : ObsPolicy Obs Act}
    {hist : List Obs} {x : X} (hrun : ObsRun G B₀ π hist x) :
    ∃ (x₀ : X) (hx₀ : x₀ ∈ B₀),
      Reach (obsRunProcess G B₀ π) ⟨([], x₀), ObsRun.init hx₀⟩ ⟨(hist, x), hrun⟩ := by
  induction hrun with
  | init hx₀ => exact ⟨_, hx₀, Reach.refl _ _⟩
  | @step hist x x' hprev hstep ih =>
    obtain ⟨x₀, hx₀, hr⟩ := ih
    exact ⟨x₀, hx₀, hr.trans (Reach.ofStep (a := ()) ⟨hstep, rfl⟩)⟩

private theorem obsRunOfClosedLoopTrace {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} {π : ObsPolicy Obs Act}
    {s p : List Obs × X} {l : List Unit} (htr : Trace (closedLoopProcess G π) s l p)
    (hs : ObsRun G B₀ π s.1 s.2) : ObsRun G B₀ π p.1 p.2 := by
  induction htr with
  | nil _ => exact hs
  | cons hstep _ ih =>
    rcases hstep with ⟨hgstep, hhist⟩
    exact ih (hhist ▸ ObsRun.step hs hgstep)

private theorem reachClosedLoopOfObsRunReach {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} {π : ObsPolicy Obs Act}
    {s t : ObsRunState G B₀ π} (hr : Reach (obsRunProcess G B₀ π) s t) :
    Reach (closedLoopProcess G π) s.1 t.1 := by
  rcases hr with ⟨l, tr⟩
  induction tr with
  | nil _ => exact Reach.refl _ _
  | cons hstep _ ih => exact Reach.trans (Reach.ofStep (a := ()) hstep) ih

/-- `GuardPreserving G B₀ π` is equivalent to every initial belief state lying in the
`Core.JointKernel` of `obsRunProcess G B₀ π` read through its observation-history window `s ↦ s.1.1`. -/
theorem guardPreservingIffObsRunJointKernel {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    GuardPreserving G B₀ π ↔
      ∀ x₀ (hx₀ : x₀ ∈ B₀),
        Dao.Core.Kernel.JointKernel.JointKernel (obsRunProcess G B₀ π)
          (fun s => s.1.1) (obsRunLiveGuard G B₀ π) ⟨([], x₀), ObsRun.init hx₀⟩ := by
  constructor
  · intro hsafe x₀ hx₀
    let P := obsRunProcess G B₀ π
    let q : ObsRunState G B₀ π → List Obs := fun s => s.1.1
    let guard := obsRunLiveGuard G B₀ π
    have cert : ViabilityCert P guard (fun _ => True) := by
      refine ⟨fun s _ => ?_, fun _ _ _ _ _ => trivial⟩
      obtain ⟨hg, x', hstep⟩ := hsafe s.1.1 s.1.2 s.2
      exact ⟨hg, (), ⟨(s.1.1 ++ [G.obs x'], x'), ObsRun.step s.2 hstep⟩, hstep, rfl⟩
    have hCl : Dao.Core.Kernel.Observation.Closed (fun a b => q a = q b) (fun _ => True) :=
      fun _ _ _ _ => trivial
    exact Dao.Core.Kernel.JointKernel.jointKernelLargest cert hCl ⟨([], x₀), ObsRun.init hx₀⟩ trivial
  · intro hJoint hist x hrun
    obtain ⟨x₀, hx₀, hr⟩ := obsRunReachOfObsRun hrun
    have hKern := Dao.Core.Kernel.JointKernel.jointKernelSubKernel
      (obsRunProcess G B₀ π) (fun s => s.1.1) (obsRunLiveGuard G B₀ π) _ (hJoint x₀ hx₀)
    obtain ⟨hg, _, s', hstep, _⟩ := hKern ⟨(hist, x), hrun⟩ hr
    exact ⟨hg, s'.1.2, hstep⟩

/-- **Bridge (`winningBeliefIffJointKernel`):**
`B₀ ∈ WinningBelief G` iff there exists an observation-history policy `π` placing every
initial belief state in `Core.JointKernel` for `obsRunProcess G B₀ π` through the history window. -/
theorem winningBeliefIffJointKernel {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) :
    B₀ ∈ WinningBelief G ↔
      ∃ π : ObsPolicy Obs Act, ∀ x₀ (hx₀ : x₀ ∈ B₀),
        Dao.Core.Kernel.JointKernel.JointKernel (obsRunProcess G B₀ π)
          (fun s => s.1.1) (obsRunLiveGuard G B₀ π) ⟨([], x₀), ObsRun.init hx₀⟩ :=
  (winningBeliefIffSafePolicy G B₀).trans
    (exists_congr fun π => guardPreservingIffObsRunJointKernel G B₀ π)

/-- **Bridge (`winningBeliefIffKnowsAlways`):**
`B₀ ∈ WinningBelief G` iff there exists an observation-history policy `π` placing every
initial belief state in `Core.JointKernel.KnowsAlways` through the history window. -/
theorem winningBeliefIffKnowsAlways {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B₀ : Set X) :
    B₀ ∈ WinningBelief G ↔
      ∃ π : ObsPolicy Obs Act, ∀ x₀ (hx₀ : x₀ ∈ B₀),
        Dao.Core.Kernel.JointKernel.KnowsAlways (obsRunProcess G B₀ π)
          (fun s => s.1.1) (obsRunLiveGuard G B₀ π) ⟨([], x₀), ObsRun.init hx₀⟩ := by
  rw [winningBeliefIffJointKernel]
  constructor
  · rintro ⟨π, hJoint⟩
    refine ⟨π, fun x₀ hx₀ => ?_⟩
    have h4 := Dao.Core.Kernel.JointKernel.fourLevels (obsRunProcess G B₀ π)
      (fun s => s.1.1) (obsRunLiveGuard G B₀ π) ⟨([], x₀), ObsRun.init hx₀⟩
    exact h4.2.1 (h4.1 (hJoint x₀ hx₀))
  · rintro ⟨π, hKnows⟩
    refine ⟨π, (guardPreservingIffObsRunJointKernel G B₀ π).mp ?_⟩
    intro hist x hrun
    obtain ⟨x₀, hx₀, hr⟩ := obsRunReachOfObsRun hrun
    have hKern := (Dao.Core.Kernel.JointKernel.knowsAlwaysCert (obsRunProcess G B₀ π)
      (fun s => s.1.1) (obsRunLiveGuard G B₀ π)).1 _ (hKnows x₀ hx₀)
    obtain ⟨hg, _, s', hstep, _⟩ := hKern ⟨(hist, x), hrun⟩ hr
    exact ⟨hg, s'.1.2, hstep⟩

/-- Every winning belief `B₀ ∈ WinningBelief G` yields a policy `π` where all four levels of
`Core.JointKernel.fourLevels` hold at every `x₀ ∈ B₀`, `ViabilityKernel` is fiber-closed
(`jointKernelExactIff`), the observed-process kernel (`jointKernelIffObservedKernel`) holds for
observable history invariants, and `closedLoopProcess G π` is viable (`ViabilityKernel`). -/
theorem winningBeliefJointKernelBridge {X : Type u} {Act : Type v} {Obs : Type w}
    {G : ObsTransitionSystem X Act Obs} {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    ∃ π : ObsPolicy Obs Act,
      let P := obsRunProcess G B₀ π
      let q : ObsRunState G B₀ π → List Obs := fun s => s.1.1
      let guard := obsRunLiveGuard G B₀ π
      (∀ x₀ (hx₀ : x₀ ∈ B₀),
        let s₀ : ObsRunState G B₀ π := ⟨([], x₀), ObsRun.init hx₀⟩
        Dao.Core.Kernel.JointKernel.JointKernel P q guard s₀ ∧
        ViabilityKernel P (Dao.Core.Kernel.JointKernel.KnowsAlways P q guard) s₀ ∧
        Dao.Core.Kernel.JointKernel.KnowsAlways P q guard s₀ ∧
        ViabilityKernel P guard s₀ ∧
        ViabilityKernel (Dao.Core.Kernel.JointKernel.observedProcess P q) (fun _ => True) [] ∧
        ViabilityKernel (closedLoopProcess G π) (fun p => G.Guard p.2) ([], x₀)) ∧
      Dao.Core.Kernel.Observation.Closed (fun a b => q a = q b) (ViabilityKernel P guard) := by
  obtain ⟨π, hJoint⟩ := (winningBeliefIffJointKernel G B₀).mp hB₀
  refine ⟨π, ?_, ?_⟩
  · dsimp only
    intro x₀ hx₀
    let P := obsRunProcess G B₀ π
    let q : ObsRunState G B₀ π → List Obs := fun s => s.1.1
    let guard := obsRunLiveGuard G B₀ π
    let s₀ : ObsRunState G B₀ π := ⟨([], x₀), ObsRun.init hx₀⟩
    have hj : Dao.Core.Kernel.JointKernel.JointKernel P q guard s₀ := hJoint x₀ hx₀
    have h4 := Dao.Core.Kernel.JointKernel.fourLevels P q guard s₀
    have hvk : ViabilityKernel P guard s₀ :=
      Dao.Core.Kernel.JointKernel.jointKernelSubKernel P q guard s₀ hj
    have hObs : ViabilityKernel (Dao.Core.Kernel.JointKernel.observedProcess P q) (fun _ => True) [] :=
      (Dao.Core.Kernel.JointKernel.jointKernelIffObservedKernel P q (fun _ => True) s₀).mp
        (fun _ _ => trivial)
    have hClosedLoop : ViabilityKernel (closedLoopProcess G π) (fun p => G.Guard p.2) ([], x₀) := by
      intro p hr
      have hsafe := (guardPreservingIffObsRunJointKernel G B₀ π).mpr hJoint
      have hrun : ObsRun G B₀ π p.1 p.2 := by
        rcases hr with ⟨l, tr⟩
        exact obsRunOfClosedLoopTrace tr (ObsRun.init hx₀)
      exact (hsafe p.1 p.2 hrun).1
    exact ⟨hj, h4.1 hj, h4.2.1 (h4.1 hj), hvk, hObs, hClosedLoop⟩
  · refine (Dao.Core.Kernel.JointKernel.jointKernelExactIff (obsRunProcess G B₀ π)
      (fun s => s.1.1) (obsRunLiveGuard G B₀ π)).mp ?_
    intro s _
    have hsafe := (guardPreservingIffObsRunJointKernel G B₀ π).mpr hJoint
    let P := obsRunProcess G B₀ π
    have cert : ViabilityCert P (obsRunLiveGuard G B₀ π) (fun _ => True) := by
      refine ⟨fun u _ => ?_, fun _ _ _ _ _ => trivial⟩
      obtain ⟨hg, x', hstep⟩ := hsafe u.1.1 u.1.2 u.2
      exact ⟨hg, (), ⟨(u.1.1 ++ [G.obs x'], x'), ObsRun.step u.2 hstep⟩, hstep, rfl⟩
    exact Dao.Core.Kernel.JointKernel.jointKernelLargest cert (fun _ _ _ _ => trivial) s trivial

/-! ### Computable Finite-State Belief Stabilization (`≤ 2 ^ |X|` Steps) -/

def allBeliefs (X : Type u) [Fintype X] : Finset (Finset X) :=
  (Finset.univ : Finset X).powerset

theorem cardAllBeliefs (X : Type u) [Fintype X] :
    (allBeliefs X).card = 2 ^ Fintype.card X := by
  unfold allBeliefs
  rw [Finset.card_powerset, Finset.card_univ]

def finBeliefNext {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [∀ x a x', Decidable (G.Step x a x')]
    (B : Finset X) (a : Act) (o : Obs) : Finset X :=
  Finset.univ.filter (fun x' => G.obs x' = o ∧ ∃ x ∈ B, G.Step x a x')

theorem coeFinBeliefNext {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [∀ x a x', Decidable (G.Step x a x')]
    (B : Finset X) (a : Act) (o : Obs) :
    (finBeliefNext G B a o : Set X) = beliefNext G (B : Set X) a o := by
  ext x'
  simp [finBeliefNext, beliefNext]

abbrev FinAdmissibleAct {X : Type u} {Act : Type v} {Obs : Type w}
    (G : ObsTransitionSystem X Act Obs) (B : Finset X) (a : Act) : Prop :=
  ∀ x ∈ B, ∃ x' : X, G.Step x a x'

abbrev FinGoodAct {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [∀ x a x', Decidable (G.Step x a x')]
    (W : Finset (Finset X)) (B : Finset X) (a : Act) : Prop :=
  FinAdmissibleAct G B a ∧ ∀ o : Obs, finBeliefNext G B a o ≠ ∅ → finBeliefNext G B a o ∈ W

def finGuardStep {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (W : Finset (Finset X)) : Finset (Finset X) :=
  (allBeliefs X).filter (fun B => (∀ x ∈ B, G.Guard x) ∧ ∃ a : Act, FinGoodAct G W B a)

theorem finGuardStepSubsetAllBeliefs {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (W : Finset (Finset X)) :
    finGuardStep G W ⊆ allBeliefs X :=
  Finset.filter_subset _ _

theorem finGuardStepMono {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {W₁ W₂ : Finset (Finset X)} (hsub : W₁ ⊆ W₂) :
    finGuardStep G W₁ ⊆ finGuardStep G W₂ := by
  intro B hB
  simp only [finGuardStep, Finset.mem_filter] at hB ⊢
  rcases hB with ⟨hmem, hguard, a, hadm, hnext⟩
  exact ⟨hmem, hguard, a, hadm, fun o hne => hsub (hnext o hne)⟩

def iterFinGuard {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ℕ → Finset (Finset X)
  | 0 => allBeliefs X
  | n + 1 => finGuardStep G (iterFinGuard G n)

theorem iterFinGuardAntitoneStep {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ∀ n : ℕ, iterFinGuard G (n + 1) ⊆ iterFinGuard G n
  | 0 => finGuardStepSubsetAllBeliefs G (allBeliefs X)
  | n + 1 => finGuardStepMono G (iterFinGuardAntitoneStep G n)

theorem iterFinGuardStationary {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {j : ℕ} (hfix : iterFinGuard G (j + 1) = iterFinGuard G j) :
    ∀ m : ℕ, iterFinGuard G (j + m) = iterFinGuard G j
  | 0 => rfl
  | m + 1 => by
    change finGuardStep G (iterFinGuard G (j + m)) = iterFinGuard G j
    rw [iterFinGuardStationary G hfix m]
    exact hfix

theorem iterFinGuardCardDrop {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ∀ k : ℕ, (∀ j < k, iterFinGuard G (j + 1) ≠ iterFinGuard G j) →
      (iterFinGuard G k).card + k ≤ (allBeliefs X).card
  | 0, _ => by simp [iterFinGuard]
  | k + 1, hne => by
    have hih : (iterFinGuard G k).card + k ≤ (allBeliefs X).card :=
      iterFinGuardCardDrop G k (fun j hj => hne j (Nat.lt_succ_of_lt hj))
    have hsub : iterFinGuard G (k + 1) ⊆ iterFinGuard G k := iterFinGuardAntitoneStep G k
    have hstrict : iterFinGuard G (k + 1) ⊂ iterFinGuard G k :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne k (Nat.lt_succ_self k)⟩
    have hlt : (iterFinGuard G (k + 1)).card < (iterFinGuard G k).card :=
      Finset.card_lt_card hstrict
    omega

def finWinningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    Finset (Finset X) :=
  iterFinGuard G (2 ^ Fintype.card X)

theorem finGuardStepStabilizes {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    finGuardStep G (finWinningBelief G) = finWinningBelief G := by
  unfold finWinningBelief
  set N := 2 ^ Fintype.card X
  have hN : (allBeliefs X).card = N := cardAllBeliefs X
  by_cases h : ∃ j < N, iterFinGuard G (j + 1) = iterFinGuard G j
  · obtain ⟨j, hj, hfix⟩ := h
    have h1 : iterFinGuard G (j + (N - j)) = iterFinGuard G j :=
      iterFinGuardStationary G hfix (N - j)
    have h2 : iterFinGuard G (j + (N + 1 - j)) = iterFinGuard G j :=
      iterFinGuardStationary G hfix (N + 1 - j)
    have heq1 : j + (N - j) = N := Nat.add_sub_cancel' (Nat.le_of_lt hj)
    have heq2 : j + (N + 1 - j) = N + 1 := Nat.add_sub_cancel' (Nat.le_succ_of_le (Nat.le_of_lt hj))
    rw [heq1] at h1
    rw [heq2] at h2
    change iterFinGuard G (N + 1) = iterFinGuard G N
    exact h2.trans h1.symm
  · have hne : ∀ j < N, iterFinGuard G (j + 1) ≠ iterFinGuard G j :=
      fun j hj hfix => h ⟨j, hj, hfix⟩
    have hdrop : (iterFinGuard G N).card + N ≤ (allBeliefs X).card :=
      iterFinGuardCardDrop G N hne
    rw [hN] at hdrop
    have hcard0 : (iterFinGuard G N).card = 0 := by omega
    have hempty : iterFinGuard G N = ∅ := Finset.card_eq_zero.mp hcard0
    have hsub : iterFinGuard G (N + 1) ⊆ iterFinGuard G N := iterFinGuardAntitoneStep G N
    rw [hempty] at hsub
    change iterFinGuard G (N + 1) = iterFinGuard G N
    rw [hempty]
    exact Finset.subset_empty.mp hsub

theorem memIterFinGuardOfWinningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ∀ (n : ℕ) (B : Finset X), (B : Set X) ∈ WinningBelief G → B ∈ iterFinGuard G n
  | 0, B, _ => by simp [iterFinGuard, allBeliefs]
  | n + 1, B, hB => by
    have hB' : (B : Set X) ∈ guardOp G (WinningBelief G) := by
      rwa [← winningBeliefUnfold]
    obtain ⟨hguard, a, hadm, hnext⟩ := hB'
    simp only [iterFinGuard, finGuardStep, Finset.mem_filter]
    refine ⟨by simp [allBeliefs], fun x hx => hguard x hx, a, hadm, fun o hne => ?_⟩
    have hneSet : (beliefNext G (B : Set X) a o).Nonempty := by
      rw [← coeFinBeliefNext G B a o]
      exact Finset.nonempty_iff_ne_empty.mpr hne
    have hwinNext : (finBeliefNext G B a o : Set X) ∈ WinningBelief G := by
      rw [coeFinBeliefNext]
      exact hnext o hneSet
    exact memIterFinGuardOfWinningBelief G n (finBeliefNext G B a o) hwinNext

theorem memFinWinningBeliefIff {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (B : Finset X) :
    B ∈ finWinningBelief G ↔ (B : Set X) ∈ WinningBelief G := by
  constructor
  · intro hB
    let W : Set (Set X) := { S | ∃ U ∈ finWinningBelief G, S = (U : Set X) }
    have hpost : W ⊆ guardOp G W := by
      rintro S ⟨U, hU, rfl⟩
      rw [← finGuardStepStabilizes G] at hU
      simp only [finGuardStep, Finset.mem_filter] at hU
      rcases hU with ⟨_, hguard, a, hadm, hnext⟩
      refine ⟨fun x hx => hguard x hx, a, hadm, fun o hne => ?_⟩
      have hneFin : finBeliefNext G U a o ≠ ∅ := by
        rw [← coeFinBeliefNext G U a o] at hne
        exact Finset.nonempty_iff_ne_empty.mp hne
      exact ⟨finBeliefNext G U a o, hnext o hneFin, (coeFinBeliefNext G U a o).symm⟩
    exact postfixedSubsetWinningBelief hpost ⟨B, hB, rfl⟩
  · intro hB
    exact memIterFinGuardOfWinningBelief G (2 ^ Fintype.card X) B hB

def execChooseAct {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (B : Finset X) : Act :=
  (acts.find? (fun a => decide (FinGoodAct G (finWinningBelief G) B a))).getD fallback

theorem execChooseActSpec {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {acts : List Act} (hacts : ∀ a : Act, a ∈ acts) (fallback : Act)
    {B : Finset X} (hB : B ∈ finWinningBelief G) :
    FinGoodAct G (finWinningBelief G) B (execChooseAct G acts fallback B) := by
  have hB' : B ∈ finGuardStep G (finWinningBelief G) := by
    rwa [finGuardStepStabilizes G]
  simp only [finGuardStep, Finset.mem_filter] at hB'
  obtain ⟨_, _, a₀, hgood₀⟩ := hB'
  unfold execChooseAct
  cases hfind : acts.find? (fun a => decide (FinGoodAct G (finWinningBelief G) B a)) with
  | none =>
    have hfalse := (List.find?_eq_none.mp hfind) a₀ (hacts a₀)
    exact absurd (decide_eq_true hgood₀) hfalse
  | some a =>
    have hdec := List.find?_some (p := fun x => decide (FinGoodAct G (finWinningBelief G) B x)) hfind
    simpa only [Option.getD_some] using of_decide_eq_true hdec

def execTrackBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) : Finset X → List Obs → Finset X
  | B, [] => B
  | B, o :: rest =>
    execTrackBelief G acts fallback (finBeliefNext G B (execChooseAct G acts fallback B) o) rest

theorem execTrackBeliefAppend {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (xs ys : List Obs) :
    ∀ B : Finset X,
      execTrackBelief G acts fallback B (xs ++ ys) =
        execTrackBelief G acts fallback (execTrackBelief G acts fallback B xs) ys := by
  induction xs with
  | nil => intro B; rfl
  | cons o xs ih =>
    intro B
    simp only [List.cons_append, execTrackBelief]
    exact ih (finBeliefNext G B (execChooseAct G acts fallback B) o)

def execSynthPolicy {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (B₀ : Finset X) : ObsPolicy Obs Act :=
  fun hist => execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)

theorem coeExecTrackBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (B₀ : Finset X) (hist : List Obs) :
    (execTrackBelief G acts fallback B₀ hist : Set X) =
      beliefAlong G (B₀ : Set X) (execSynthPolicy G acts fallback B₀) hist := by
  induction hist using List.reverseRecOn with
  | nil => rfl
  | append_singleton hist o ih =>
    rw [execTrackBeliefAppend, beliefAlongSnoc, ← ih]
    simpa [execTrackBelief, execSynthPolicy] using
      coeFinBeliefNext G (execTrackBelief G acts fallback B₀ hist)
        (execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)) o

theorem execTrackBeliefMemFinWinningOfNonempty {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {acts : List Act} (hacts : ∀ a : Act, a ∈ acts) (fallback : Act)
    {B₀ : Finset X} (hB₀ : B₀ ∈ finWinningBelief G) :
    ∀ hist : List Obs, (execTrackBelief G acts fallback B₀ hist).Nonempty →
      execTrackBelief G acts fallback B₀ hist ∈ finWinningBelief G := by
  intro hist
  induction hist using List.reverseRecOn with
  | nil => intro _; exact hB₀
  | append_singleton hist o ih =>
    intro hne
    rw [execTrackBeliefAppend] at hne ⊢
    change (finBeliefNext G (execTrackBelief G acts fallback B₀ hist)
      (execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)) o).Nonempty at hne
    have hprevNe : (execTrackBelief G acts fallback B₀ hist).Nonempty := by
      have hneSet : (beliefNext G (execTrackBelief G acts fallback B₀ hist : Set X)
          (execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)) o).Nonempty := by
        rw [← coeFinBeliefNext]
        exact hne
      exact beliefNonemptyOfBeliefNextNonempty hneSet
    have hprevWin : execTrackBelief G acts fallback B₀ hist ∈ finWinningBelief G := ih hprevNe
    exact (execChooseActSpec G hacts fallback hprevWin).2 o
      (Finset.nonempty_iff_ne_empty.mp hne)

/-- Executable finite-state policy synthesis stabilizing in at most `2 ^ Fintype.card X` steps. -/
theorem finiteExecSynthesis {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : ObsTransitionSystem X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {acts : List Act} (hacts : ∀ a : Act, a ∈ acts) (fallback : Act)
    (B₀ : Finset X) :
    (B₀ : Set X) ∈ WinningBelief G →
      B₀ ∈ finWinningBelief G ∧
        GuardPreserving G (B₀ : Set X) (execSynthPolicy G acts fallback B₀) := by
  intro hwin
  have hB₀ : B₀ ∈ finWinningBelief G := (memFinWinningBeliefIff G B₀).mpr hwin
  refine ⟨hB₀, ?_⟩
  intro hist x hrun
  have hx : x ∈ execTrackBelief G acts fallback B₀ hist := by
    have hxSet : x ∈ (execTrackBelief G acts fallback B₀ hist : Set X) := by
      rw [coeExecTrackBelief]
      exact (memBeliefAlongIffObsRun G (B₀ : Set X)
        (execSynthPolicy G acts fallback B₀) hist x).mpr hrun
    exact hxSet
  have hcur : execTrackBelief G acts fallback B₀ hist ∈ finWinningBelief G :=
    execTrackBeliefMemFinWinningOfNonempty G hacts fallback hB₀ hist ⟨x, hx⟩
  have hcur' : execTrackBelief G acts fallback B₀ hist ∈ finGuardStep G (finWinningBelief G) := by
    rwa [finGuardStepStabilizes G]
  simp only [finGuardStep, Finset.mem_filter] at hcur'
  refine ⟨hcur'.2.1 x hx, ?_⟩
  exact (execChooseActSpec G hacts fallback hcur).1 x hx

end Dao.Analysis.Synthesis
