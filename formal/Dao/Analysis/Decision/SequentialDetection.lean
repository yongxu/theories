import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unfolding
import Dao.Core.Meta
import Dao.Analysis.Dynamics.ContractionAndTracking
import Dao.Analysis.Probability.Divergences
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Anytime-Valid Ville, Exponential Barriers & Sequential Detection (`Dao.Analysis.Decision.SequentialDetection`)

Proved inside this model:
- Anytime-valid Ville supermartingale inequality and Donsker–Varadhan exponential barrier crossing.
- Wald–Chernoff sequential detection lower bounds, slot-mixture bounds (`expSlotMixtureWald`), and
  zero-KL blindness.

External assumptions & scope (DE-30):
- Split from the former `Synthesis.lean` (§§1–3).
- Standard Mathlib axioms only (`0 sorryAx`).

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Decision`).
-/

namespace Dao.Analysis.Decision.SequentialDetection

open scoped BigOperators
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Analysis.Probability.Divergences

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


end StochasticSynthesis

end Dao.Analysis.Decision.SequentialDetection
