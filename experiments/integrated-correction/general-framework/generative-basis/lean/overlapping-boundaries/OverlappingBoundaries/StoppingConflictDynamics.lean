import OverlappingBoundaries.StoppingConflictCore
import OverlappingBoundaries.DynamicsAndRegimes
import OperationalSpace.WillemsDissipative
import ConstructiveSynthesis.APSSelfGeneration
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Stopping Conflict (`止戈`) — Saturated Deadband & Forgiving Reopening Dynamics (`OverlappingBoundaries.StoppingConflictDynamics`)

2 December 2026 (Row `OB2`). Mathlib L2 operational & strategic formalization of **止戈**
(*stopping the halberd*), joining `OverlappingBoundaries.StoppingConflictCore` (`L1`, `0` axioms)
with `OperationalSpace.Willems` and `ConstructiveSynthesis.APS`:

1. **Saturated Deadband 止戈 Pushback vs. Linear Escalation (`zhigePush`, `saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop`):**
   - `zhigePush cap τ k x` applies zero retaliation inside tolerance deadband `|x| ≤ τ`, linear
     proportional pushback `k * x` beyond `τ`, and hard cap `±cap` at the ceiling.
   - Proves:
     1. *Bounded ceiling*: `∀ x, |zhigePush cap τ k x| ≤ cap`.
     2. *Deadband stillness (`止`)*: any perturbation inside `[-τ, τ]` settles to `(0, 0)` in one step.
     3. *Firm deterrence*: any intrusion `|x| > τ` with `deter ≤ k * |x|` and `deter ≤ cap` receives
        response `deter ≤ |zhigePush cap τ k x|`.
     4. *Eternal `Viability.Kernel` even when `1 < k₁ * k₂`*: the box `|p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂`
        is eternally invariant under the coupled `zhigePush` process even where linear pushback
        (`gainComp k₁` / `gainComp k₂` via `overlap_pushback_undamped_escapes`) blows up past every
        finite bound!

2. **Forgiving Reopening 止戈 Equilibrium in Repeated Games (`zhigeHoldVec`, `forgiving_zhige_reopening_in_selfGenSet`):**
   - Directly inside `ConstructiveSynthesis.APS.SelfGenSet (gc2Game P) 1`:
   - Defines `zhigeHoldVec P := (δ, δ)` (one tick of firm hold `(D, D)` followed by automatic
     reopening to cooperative peace `(1, 1)`).
   - Proves that whenever `P.g ≤ P.δ * (1 - P.γ)` (equivalently `P.g / (1 - P.γ) ≤ P.δ`):
     - `{gc2CoopVec P, zhigeHoldVec P} ⊆ apsOp (gc2Game P) 1 {gc2CoopVec P, zhigeHoldVec P}`;
     - BOTH `gc2CoopVec P` and `zhigeHoldVec P` lie in `SelfGenSet (gc2Game P) 1` and extract genuine
       repeated-game PPEs (`IsPublicPerfectEq`);
     - every state in `{gc2CoopVec P, zhigeHoldVec P}` stays strictly positive (`≥ P.δ > 0`), never
       locking into permanent war `(0, 0)`;
     - `gc2DeltaCrit P.g P.γ < P.g / (1 - P.γ)` quantifies the exact patience premium required to
       replace permanent grim trigger with 1-step forgiving reopening!

3. **Unified 止戈 Synthesis (`zhige_stopping_conflict_synthesis`):**
   - Joins all four **止戈** pillars (`StoppingConflictCore` L1 3-way separation + `zhigePush`
     saturated deadband + `forgiving_zhige_reopening_in_selfGenSet` + `coexistence_preserves_not_entails`)
     in one theorem by proof term.

All declarations depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with `0` `sorry`/`admit`, `0` `private`/`lemma`/`class`, and `0` disallowed market terms.
-/

namespace OverlappingBoundaries

open Becoming
open OperationalSpace.Willems
open ConstructiveSynthesis.APS
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Saturated Deadband 止戈 Pushback vs. Linear Escalation -/

/-- Bounded, deadband-tolerant 止戈 pushback response:
- inside tolerance `|x| ≤ τ`: `0` (`止`, absorbing small perturbations without escalating);
- outside tolerance `|x| > τ`: proportional response `k * x` clamped to `[-cap, cap]` (firm
  deterrence without unbounded arms-race escalation). -/
noncomputable def zhigePush (cap τ k x : ℝ) : ℝ :=
  if |x| ≤ τ then 0 else max (-cap) (min cap (k * x))

/-- Every `zhigePush` output remains inside `[-cap, cap]`. -/
theorem abs_zhigePush_le {cap τ k : ℝ} (hcap : 0 ≤ cap) (x : ℝ) :
    |zhigePush cap τ k x| ≤ cap := by
  unfold zhigePush
  split_ifs with h
  · simpa [abs_zero] using hcap
  · rw [abs_le]
    constructor
    · exact le_max_left (-cap) _
    · exact max_le (by linarith) (min_le_left cap _)

/-- Inside the tolerance band `|x| ≤ τ`, `zhigePush` outputs `0` (no reflexive retaliation). -/
theorem zhigePush_eq_zero_of_abs_le {cap τ k x : ℝ} (hx : |x| ≤ τ) :
    zhigePush cap τ k x = 0 := by
  unfold zhigePush
  exact if_pos hx

/-- Beyond the tolerance band (`τ < |x|`), any intrusion with `deter ≤ k * |x|` and `deter ≤ cap`
receives deterrence magnitude at least `deter`. -/
theorem zhigePush_deters_of_gt {cap τ k x deter : ℝ}
    (hcap : 0 ≤ cap) (hk : 0 ≤ k) (hOut : τ < |x|) (hSlope : deter ≤ k * |x|) (hCap : deter ≤ cap) :
    deter ≤ |zhigePush cap τ k x| := by
  unfold zhigePush
  rw [if_neg (not_le_of_gt hOut)]
  by_cases hx : 0 ≤ x
  · have hkx0 : 0 ≤ k * x := mul_nonneg hk hx
    have hAbsX : |x| = x := abs_of_nonneg hx
    have hMin0 : 0 ≤ min cap (k * x) := le_min hcap hkx0
    have hVal : max (-cap) (min cap (k * x)) = min cap (k * x) := by
      apply max_eq_right
      linarith
    rw [hAbsX] at hSlope
    have hMin : deter ≤ min cap (k * x) := le_min hCap hSlope
    have hNonneg : 0 ≤ max (-cap) (min cap (k * x)) := by
      rw [hVal]
      exact hMin0
    rw [abs_of_nonneg hNonneg, hVal]
    exact hMin
  · have hxlt : x < 0 := lt_of_not_ge hx
    have hAbsX : |x| = -x := abs_of_neg hxlt
    rw [hAbsX] at hSlope
    have hkxNonpos : k * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk (le_of_lt hxlt)
    have hMinEq : min cap (k * x) = k * x := min_eq_right (le_trans hkxNonpos hcap)
    have hMaxNonpos : max (-cap) (min cap (k * x)) ≤ 0 := by
      rw [hMinEq]
      exact max_le (by linarith) hkxNonpos
    rw [abs_of_nonpos hMaxNonpos, hMinEq]
    have hNegLe : max (-cap) (k * x) ≤ -deter := max_le (by linarith) (by linarith)
    linarith

/-- Coupled two-system deterministic `zhigePush` cross-feedback process. -/
noncomputable def zhigeCoupledProcess (cap₁ τ₁ k₁ cap₂ τ₂ k₂ : ℝ) :
    _root_.Generative.Process (ℝ × ℝ) Unit :=
  ⟨fun p _ p' => p' = (zhigePush cap₁ τ₁ k₁ p.2, zhigePush cap₂ τ₂ k₂ p.1)⟩

/-- **Saturated Deadband 止戈 vs. Linear Escalation Theorem:**
For ANY sensitivities `k₁, k₂ > 0` — EVEN IN THE UNSTABLE LINEAR REGIME `1 < k₁ * k₂` where
undamped linear pushback (`gainComp k₁` / `gainComp k₂`) escapes every finite bound — replacing
linear pushback with bounded deadband `zhigePush` (`0 ≤ capᵢ`, `0 ≤ τᵢ`):
1. keeps every state inside `|p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂` as an eternal `Becoming.Viability.Kernel`
   from ANY initial state inside that box;
2. collapses any disturbance inside the tolerance band `|p.2| ≤ τ₁ ∧ |p.1| ≤ τ₂` to `(0, 0)` in
   one step;
3. delivers firm deterrence `≥ deter` against any intrusion `τ < |x|` up to ceiling `cap`;
4. contrasts directly against linear pushback `gainComp k₁` / `gainComp k₂`, which fails
   `Viability.Kernel` on every nonzero start (`overlap_pushback_undamped_escapes`). -/
theorem saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop
    {cap₁ τ₁ k₁ cap₂ τ₂ k₂ : ℝ}
    (hcap₁ : 0 ≤ cap₁) (hcap₂ : 0 ≤ cap₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hEsc : 1 < k₁ * k₂)
    {p₀ : ℝ × ℝ} (hp₀Box : |p₀.1| ≤ cap₁ ∧ |p₀.2| ≤ cap₂)
    (hp₀Ne : p₀ ≠ (0, 0)) (R : ℝ) :
    Becoming.Viability.Kernel (zhigeCoupledProcess cap₁ τ₁ k₁ cap₂ τ₂ k₂)
      (fun p => |p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂) p₀ ∧
    (∀ p : ℝ × ℝ, |p.2| ≤ τ₁ → |p.1| ≤ τ₂ →
      (zhigePush cap₁ τ₁ k₁ p.2, zhigePush cap₂ τ₂ k₂ p.1) = (0, 0)) ∧
    (∀ x deter : ℝ, τ₁ < |x| → deter ≤ k₁ * |x| → deter ≤ cap₁ →
      deter ≤ |zhigePush cap₁ τ₁ k₁ x|) ∧
    ¬ Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0)))
        (fun x => smallGainStorage (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0))
          (effectiveGain k₁ 0) (effectiveGain k₂ 0) x ≤ R) p₀ := by
  have hCert : Becoming.Viability.Certificate (zhigeCoupledProcess cap₁ τ₁ k₁ cap₂ τ₂ k₂)
      (fun p => |p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂)
      (fun p => |p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂) :=
    ⟨fun _ h => h, fun p _ p' hstep _ => by
      subst hstep
      exact ⟨abs_zhigePush_le hcap₁ p.2, abs_zhigePush_le hcap₂ p.1⟩⟩
  have hEsc0 : 1 < effectiveGain k₁ 0 * effectiveGain k₂ 0 := by
    rw [effectiveGain_zero_friction, effectiveGain_zero_friction]
    exact hEsc
  have hUndamped := overlap_pushback_undamped_escapes hk₁ hk₂ le_rfl le_rfl hEsc0 hp₀Ne
    zero_lt_one (smallGainWeight₂_pos (effectiveGain k₁ 0) (effectiveGain k₂ 0)) R
  have hNotKern :
      ¬ Becoming.Viability.Kernel
          (crossFeedbackProcess (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0)))
          (fun x => smallGainStorage (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0))
            (effectiveGain k₁ 0) (effectiveGain k₂ 0) x ≤ R) p₀ := by
    simpa [smallGainStorage] using hUndamped.2
  exact ⟨hCert.kernel hp₀Box,
    fun p h2 h1 => Prod.ext (zhigePush_eq_zero_of_abs_le h2) (zhigePush_eq_zero_of_abs_le h1),
    fun x deter hOut hSl hCp => zhigePush_deters_of_gt hcap₁ (le_of_lt hk₁) hOut hSl hCp,
    hNotKern⟩

/-! ## 2. Forgiving Reopening 止戈 Equilibrium in Repeated Games (`APS` Join) -/

/-- One-step 止戈 hold value vector `(δ, δ)`: one period of mutual halt `(D, D)` with stage
return `(0, 0)` followed by automatic reopening to cooperative peace `(1, 1)`. -/
def zhigeHoldVec (P : GuardedCommons2Spec) : BoxVec 2 (gc2Game P).bound :=
  ⟨fun _ => P.δ, fun _ => by
    change |P.δ| ≤ 1 + P.g + P.l
    rw [abs_of_pos P.hδ0]
    linarith [P.hδ1, P.hg, P.hgl]⟩

/-- Critical patience threshold `g / (1 - γ)` for 1-step forgiving reopening 止戈. -/
noncomputable def zhigeReopenDeltaCrit (g γ : ℝ) : ℝ :=
  g / (1 - γ)

/-- 1-step forgiving reopening strictly requires more patience than permanent grim trigger:
`gc2DeltaCrit g γ < zhigeReopenDeltaCrit g γ`. -/
theorem gc2DeltaCrit_lt_zhigeReopenDeltaCrit {g γ : ℝ} (hg : 0 < g) (hγ : γ < 1) :
    gc2DeltaCrit g γ < zhigeReopenDeltaCrit g γ := by
  unfold gc2DeltaCrit zhigeReopenDeltaCrit
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hd1 : 0 < g + 1 - γ := by linarith
  rw [div_lt_div_iff₀ hd1 h1γ]
  nlinarith

/-- Threshold equivalence: `P.g ≤ P.δ * (1 - P.γ) ↔ zhigeReopenDeltaCrit P.g P.γ ≤ P.δ`. -/
theorem zhigeReopen_threshold_iff (P : GuardedCommons2Spec) :
    P.g ≤ P.δ * (1 - P.γ) ↔ zhigeReopenDeltaCrit P.g P.γ ≤ P.δ := by
  unfold zhigeReopenDeltaCrit
  have h1γ : 0 < 1 - P.γ := sub_pos.mpr P.hγ1
  rw [div_le_iff₀ h1γ]

/-- **1-Step Forgiving Reopening 止戈 Equilibrium (`forgiving_zhige_reopening_in_selfGenSet`):**
Whenever `P.g ≤ P.δ * (1 - P.γ)` (equivalently `zhigeReopenDeltaCrit P.g P.γ ≤ P.δ`):
1. The two-point reopening set `W_zhige := {gc2CoopVec P, zhigeHoldVec P}` is self-generating:
   `W_zhige ⊆ apsOp (gc2Game P) 1 W_zhige` (`zhigeHoldVec` plays `(D, D)` and reopens directly
   to `(1, 1)`; `gc2CoopVec` plays `(C, C)`, keeps `(1, 1)` on `good`, and steps to `zhigeHoldVec`
   for one tick on `bad` rather than permanent `(0, 0)` war!).
2. BOTH `gc2CoopVec P` and `zhigeHoldVec P` lie in `SelfGenSet (gc2Game P) 1` and extract genuine
   repeated-game PPEs (`IsPublicPerfectEq`).
3. Every value in `W_zhige` stays strictly above `0` (`∀ v ∈ W_zhige, ∀ i, P.δ ≤ v.1 i`), so
   permanent war `(0, 0)` is excluded from the reopening self-generating cycle.
4. `gc2DeltaCrit P.g P.γ < zhigeReopenDeltaCrit P.g P.γ` measures the exact patience margin that buys
   forgiving reopening over permanent grim trigger. -/
theorem forgiving_zhige_reopening_in_selfGenSet (P : GuardedCommons2Spec)
    (hReopen : P.g ≤ P.δ * (1 - P.γ)) :
    let W_zhige : Set (BoxVec 2 (gc2Game P).bound) := {gc2CoopVec P, zhigeHoldVec P}
    W_zhige ⊆ apsOp (gc2Game P) 1 W_zhige ∧
    gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
    zhigeHoldVec P ∈ SelfGenSet (gc2Game P) 1 ∧
    (∃ σC VC, VC [] = gc2CoopVec P ∧ IsPublicPerfectEq (gc2Game P) σC VC) ∧
    (∃ σH VH, VH [] = zhigeHoldVec P ∧ IsPublicPerfectEq (gc2Game P) σH VH) ∧
    (∀ v ∈ W_zhige, ∀ i : Fin 2, P.δ ≤ v.1 i) ∧
    gc2DeltaCrit P.g P.γ < zhigeReopenDeltaCrit P.g P.γ := by
  intro W_zhige
  have hW : W_zhige ⊆ apsOp (gc2Game P) 1 W_zhige := by
    intro v hv
    have hδeq : (gc2Game P).δ = P.δ := rfl
    rcases hv with rfl | rfl
    · -- Case 1: `v = gc2CoopVec P`, action `(C, C)`, continuation `good ↦ (1, 1)`, `bad ↦ (δ, δ)`
      let wC : Bool → BoxVec 2 (gc2Game P).bound :=
        fun y => if y then gc2CoopVec P else zhigeHoldVec P
      have hwC : ∀ y, wC y ∈ W_zhige := fun y => by
        cases y
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hEvalC : ∀ i : Fin 2, evalReturn (gc2Game P) (pairAct true true) wC i = 1 := by
        intro i
        have hsig : (gc2Game P).sigDist (pairAct true true) =
            boolDist 1 (by norm_num) (by norm_num) := by
          dsimp only [gc2Game, gc2SigDist]
          exact if_pos ⟨rfl, rfl⟩
        have hstage : (gc2Game P).stageReturn i (pairAct true true) = 1 := by
          fin_cases i <;> rfl
        unfold evalReturn
        rw [hsig, hstage, sum_boolDist_mul]
        simp [wC, gc2CoopVec, zhigeHoldVec]
      have hUC : UnilateralIC (gc2Game P) (pairAct true true) wC := by
        intro i a'
        rw [hEvalC i]
        have h1δ0 : 0 ≤ 1 - P.δ := by linarith [P.hδ1]
        have hBound : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) * (1 - P.δ) := by nlinarith
        fin_cases i
        · change evalReturn (gc2Game P) (Function.update (pairAct true true) 0 a') wC 0 ≤ 1
          rw [update_pairAct_zero]
          cases a'
          · have hsig : (gc2Game P).sigDist (pairAct false true) =
                boolDist P.γ P.hγ0 (le_of_lt P.hγ1) := by
              dsimp only [gc2Game, gc2SigDist]
              exact if_neg (by decide)
            have hstage : (gc2Game P).stageReturn 0 (pairAct false true) = 1 + P.g := rfl
            unfold evalReturn
            rw [hsig, hstage, sum_boolDist_mul, hδeq]
            simp only [wC, ↓reduceIte, Bool.false_eq_true, gc2CoopVec, zhigeHoldVec]
            linarith
          · rw [hEvalC 0]
        · change evalReturn (gc2Game P) (Function.update (pairAct true true) 1 a') wC 1 ≤ 1
          rw [update_pairAct_one]
          cases a'
          · have hsig : (gc2Game P).sigDist (pairAct true false) =
                boolDist P.γ P.hγ0 (le_of_lt P.hγ1) := by
              dsimp only [gc2Game, gc2SigDist]
              exact if_neg (by decide)
            have hstage : (gc2Game P).stageReturn 1 (pairAct true false) = 1 + P.g := rfl
            unfold evalReturn
            rw [hsig, hstage, sum_boolDist_mul, hδeq]
            simp only [wC, ↓reduceIte, Bool.false_eq_true, gc2CoopVec, zhigeHoldVec]
            linarith
          · rw [hEvalC 1]
      exact ⟨pairAct true true, wC, hwC, fun i => (hEvalC i).symm, hUC,
        fun _ => (coalitionStrongIC_one_iff_unilateralIC (gc2Game P) (pairAct true true) wC).mpr hUC⟩
    · -- Case 2: `v = zhigeHoldVec P`, action `(D, D)`, continuation `w _ = (1, 1)` (reopening!)
      let wH : Bool → BoxVec 2 (gc2Game P).bound := fun _ => gc2CoopVec P
      have hwH : ∀ y, wH y ∈ W_zhige := fun _ => Or.inl rfl
      have hEvalH : ∀ i : Fin 2, evalReturn (gc2Game P) (pairAct false false) wH i = P.δ := by
        intro i
        have hstage : (gc2Game P).stageReturn i (pairAct false false) = 0 := by
          fin_cases i <;> rfl
        have hsum : ∑ y : Bool, ((gc2Game P).sigDist (pairAct false false)).w y * (wH y).1 i = 1 := by
          calc ∑ y : Bool, ((gc2Game P).sigDist (pairAct false false)).w y * (wH y).1 i
              = ∑ y : Bool, ((gc2Game P).sigDist (pairAct false false)).w y * 1 := by
                  refine Finset.sum_congr rfl fun y _ => ?_; rfl
            _ = ∑ y : Bool, ((gc2Game P).sigDist (pairAct false false)).w y := by
                  refine Finset.sum_congr rfl fun y _ => mul_one _
            _ = 1 := ((gc2Game P).sigDist (pairAct false false)).sum_eq_one
        unfold evalReturn
        rw [hstage, hsum, hδeq]
        ring
      have hUH : UnilateralIC (gc2Game P) (pairAct false false) wH := by
        intro i a'
        rw [hEvalH i]
        have hsum : ∀ a, ∑ y : Bool, ((gc2Game P).sigDist a).w y * (wH y).1 i = 1 := by
          intro a
          calc ∑ y : Bool, ((gc2Game P).sigDist a).w y * (wH y).1 i
              = ∑ y : Bool, ((gc2Game P).sigDist a).w y * 1 := by
                  refine Finset.sum_congr rfl fun y _ => ?_; rfl
            _ = ∑ y : Bool, ((gc2Game P).sigDist a).w y := by
                  refine Finset.sum_congr rfl fun y _ => mul_one _
            _ = 1 := ((gc2Game P).sigDist a).sum_eq_one
        unfold evalReturn
        rw [hsum, hδeq]
        have h1δ : 0 ≤ 1 - P.δ := by linarith [P.hδ1]
        have hStageLe : (gc2Game P).stageReturn i (Function.update (pairAct false false) i a') ≤ 0 := by
          fin_cases i
          · change (gc2Game P).stageReturn 0 (Function.update (pairAct false false) 0 a') ≤ 0
            rw [update_pairAct_zero]
            cases a'
            · simp [gc2Game, gc2StageReturn, pairAct]
            · simp [gc2Game, gc2StageReturn, pairAct]; linarith [P.hg, P.hgl]
          · change (gc2Game P).stageReturn 1 (Function.update (pairAct false false) 1 a') ≤ 0
            rw [update_pairAct_one]
            cases a'
            · simp [gc2Game, gc2StageReturn, pairAct]
            · simp [gc2Game, gc2StageReturn, pairAct]; linarith [P.hg, P.hgl]
        nlinarith
      exact ⟨pairAct false false, wH, hwH, fun i => (hEvalH i).symm, hUH,
        fun _ => (coalitionStrongIC_one_iff_unilateralIC (gc2Game P) (pairAct false false) wH).mpr hUH⟩
  have hCoopMem : gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 :=
    aps_self_generation_subset (gc2Game P) 1 hW (Or.inl rfl)
  have hHoldMem : zhigeHoldVec P ∈ SelfGenSet (gc2Game P) 1 :=
    aps_self_generation_subset (gc2Game P) 1 hW (Or.inr rfl)
  have hCoopPPE := (mem_selfGenSet_iff_ppe (gc2Game P) (gc2CoopVec P)).mp hCoopMem
  have hHoldPPE := (mem_selfGenSet_iff_ppe (gc2Game P) (zhigeHoldVec P)).mp hHoldMem
  have hPos : ∀ v ∈ W_zhige, ∀ i : Fin 2, P.δ ≤ v.1 i := by
    intro v hv i
    rcases hv with rfl | rfl
    · change P.δ ≤ 1
      exact le_of_lt P.hδ1
    · exact le_rfl
  exact ⟨hW, hCoopMem, hHoldMem, hCoopPPE, hHoldPPE, hPos,
    gc2DeltaCrit_lt_zhigeReopenDeltaCrit P.hg P.hγ1⟩

/-! ## 3. Unified 止戈 Synthesis (`zhige_stopping_conflict_synthesis`) -/

/-- **Unified 止戈 (`StoppingConflict`) Synthesis Theorem:**
Joins the L1 zero-axiom three-way separation (`stopping_conflict_three_way_separation_l1`),
the L2 saturated deadband `zhigePush` deterrence-and-stillness kernel
(`saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop`), the L2 1-step forgiving
reopening APS equilibrium (`forgiving_zhige_reopening_in_selfGenSet`), and Firewall 2
(`coexistence_preserves_not_entails`) by proof term. -/
theorem zhige_stopping_conflict_synthesis
    (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool)
    (hFloorPos : 0 < floor) (hInit : floor ≤ R₀) (hSurplus : dBase + vulnCap ≤ Y)
    (dPred cPred : Nat) (hPredOver : Y + cPred < dBase + dPred)
    (mOut mMed : EvaluativeIndependence.ScopeContinuationModel)
    (hOutlay : 0 < mOut.downstreamSupport) (hNoRet : mOut.feedbackSupport = 0)
    (hMedRet : mMed.downstreamSupport < mMed.feedbackSupport)
    {cap₁ τ₁ k₁ cap₂ τ₂ k₂ : ℝ}
    (hcap₁ : 0 ≤ cap₁) (hcap₂ : 0 ≤ cap₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hEsc : 1 < k₁ * k₂)
    {p₀ : ℝ × ℝ} (hp₀Box : |p₀.1| ≤ cap₁ ∧ |p₀.2| ≤ cap₂) (hp₀Ne : p₀ ≠ (0, 0)) (R : ℝ)
    (P : GuardedCommons2Spec) (hReopen : P.g ≤ P.δ * (1 - P.γ)) :
    (Viability.Kernel
       (GenerativeViability.SharedPoolProcess (GenerativeViability.careFieldStep floor Y dBase vulnCap d c isVuln))
       (fun r => R₀ ≤ r ∧ floor ≤ r) R₀ ∧
     OpenFuture zhigeReopeningProcess peaceTarget .peace ∧
     ¬ OpenFuture grimTriggerWarProcess peaceTarget .peace) ∧
    (Becoming.Viability.Kernel (zhigeCoupledProcess cap₁ τ₁ k₁ cap₂ τ₂ k₂)
       (fun p => |p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂) p₀ ∧
     ¬ Becoming.Viability.Kernel
         (crossFeedbackProcess (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0)))
         (fun x => smallGainStorage (gainComp (effectiveGain k₁ 0)) (gainComp (effectiveGain k₂ 0))
           (effectiveGain k₁ 0) (effectiveGain k₂ 0) x ≤ R) p₀) ∧
    (gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
     zhigeHoldVec P ∈ SelfGenSet (gc2Game P) 1 ∧
     gc2DeltaCrit P.g P.γ < zhigeReopenDeltaCrit P.g P.γ) ∧
    (let law : GuardedCommons2Spec → (Fin 2 → ℝ) → Prop :=
      fun Q _ => gc2CoopVec Q ∈ SelfGenSet (gc2Game Q) 1 ∧
                 gc2DefectVec Q ∈ SelfGenSet (gc2Game Q) 1
     Becoming.EvaluativeIndependence.Independent law ∧
     ¬ (∀ Q v, law Q v →
         (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
         v = fun _ => 1)) := by
  have hL1 := stopping_conflict_three_way_separation_l1
    floor R₀ Y dBase vulnCap d c isVuln hFloorPos hInit hSurplus dPred cPred hPredOver
    mOut mMed hOutlay hNoRet hMedRet
  have hSat := saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop
    (τ₁ := τ₁) (τ₂ := τ₂) hcap₁ hcap₂ hk₁ hk₂ hEsc hp₀Box hp₀Ne R
  have hForg := forgiving_zhige_reopening_in_selfGenSet P hReopen
  have hTh : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) := by
    have h1δ : 0 ≤ 1 - P.δ := by linarith [P.hδ1]
    have hLe : (1 - P.δ) * P.g ≤ (1 - P.δ) * (P.δ * (1 - P.γ)) :=
      mul_le_mul_of_nonneg_left hReopen h1δ
    have hSub : (1 - P.δ) * (P.δ * (1 - P.γ)) ≤ P.δ * (1 - P.γ) := by
      have hnonneg : 0 ≤ P.δ * (1 - P.γ) := mul_nonneg (le_of_lt P.hδ0) (by linarith [P.hγ1])
      nlinarith [P.hδ0]
    exact le_trans hLe hSub
  have hFire := coexistence_preserves_not_entails P hTh
  exact ⟨⟨hL1.2.2.2.1, hL1.2.2.2.2, hL1.2.1.2⟩,
    ⟨hSat.1, hSat.2.2.2⟩,
    ⟨hForg.2.1, hForg.2.2.1, hForg.2.2.2.2.2.2⟩,
    ⟨hFire.2.2.2.1, hFire.2.2.2.2.1⟩⟩

end OverlappingBoundaries
