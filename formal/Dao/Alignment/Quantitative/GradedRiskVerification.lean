import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.QuantitativeOntologyBoundary
import Dao.Alignment.Quantitative.PremiseMismatchBoundary
import Dao.Alignment.Quantitative.StochasticCompatBoundary
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Graded Risk-Budgeted Verification Under Full-Support Overlap

**Main theorem.** `fullSupportZeroFpCollapse`: when `P_ben.w q > 0` for every observation `q`,
every zero-false-positive randomized verifier (`fireProb V P_ben = 0`) has identically zero
detection power (`fireProb V P_adv = 0`) on every adversarial law `P_adv`.

**Main theorem.** `gradedVerificationCeiling`: reusing
`QuantitativeOntologyBoundary.tvDistEqMaxAdvantage` and
`PremiseMismatchBoundary.stochasticTvTradeoffWall`, under `tvDist P_ben P_adv ≤ δ` and
`ρ_irr ≤ B_tx`, every verifier with `fireProb V P_ben ≤ α_max` incurs expected adversarial harm
at least `ρ_irr + (1 - α_max - δ) * (B_tx - ρ_irr)`.

**Main theorem.** `strictNpAdvantageEqTv`: the strict-likelihood-ratio tie-excluding verifier
`strictNpAlarm P_adv P_ben` (`1_{P_ben < P_adv}`) attains exact testing advantage
`tvDist P_adv P_ben` at the minimal-FPR Scheffé point `strictPosFpr P_adv P_ben` (never
inflating false positives on likelihood-ratio ties `P_ben = P_adv`).

**Main theorem.** `mismatchAdvantageUpperBound` & `mismatchStrictNpAchievability`: under
real-vs-model total-variation mismatch `≤ ε` on both benign and adversarial laws, every
verifier's real advantage is at most `δ_mod + 2 * ε`, while deploying the model-fitted
`strictNpAlarm P_adv_mod P_ben_mod` on real laws achieves real advantage at least `δ_mod - 2 * ε`
and real false-positive rate at most `α₊_mod + ε`.

**Main theorem.** `strictNpBeatsBaselinesIff`: without dividing by `α₊ + δ` or `1 - α₊ - δ`
(hence valid at the edge case `α₊ + δ = 1`), `strictNpAlarm` strictly beats `allowAllKernel`,
`blockAllKernel`, and every constant randomized baseline `constRandKernel r` under
`verifyLoss lam` iff `α₊ < lam * (α₊ + δ) ∧ lam * (1 - α₊ - δ) < 1 - α₊`. The window is empty
at `δ = 0` and nonempty (always containing `lam = 1`) whenever `0 < δ`.

**Main theorem.** `composedMeanEnvelope` & `composedMeanTailAndUtilityGuard`: in an open
coupled stream with attack prevalence `π`, verifier `(α, p)`, irreversible rollback leakage
`ρ_irr`, and impact cap `B_tx`, benign false-positive rollbacks leak `(1 - π) * α * ρ_irr`
alongside adversarial leakage and misses:
`expectedInjection π α p ρ_irr B_tx = (π * p + (1 - π) * α) * ρ_irr + π * (1 - p) * B_tx`.
Subcritical contraction keeps `E_x t ≤ H_max` under `cap * expectedInjection ≤ (den - num) * H_max`,
but mean safety alone admits single-shot tail breaches at low `π`
(`lowPrevalenceTailBreachWitness`), so operational safety requires pairing the mean envelope
with an explicit single-shot tail guard (hard cap, deterministic-testable escrow, or an
explicit tail-breach budget `δ_tail`), alongside a separate benign utility constraint
`U_min ≤ 1 - α`.

## Source → Transformation → Cost Ledger

- **Source (input degrees of freedom / external anchors):** verifier observation laws
  `(P_ben, P_adv)` with total-variation separation `δ := tvDist P_adv P_ben`, real-vs-model
  mismatch bound `ε`, escrow leakage `ρ_irr`, per-call impact cap `B_tx`, attack prevalence
  `π ∈ [0, 1]`, dissipation ratio `(num, den, cap)`, and human-chosen operating tolerances
  `(α_max, H_risk, lam, δ_tail, U_min)`.
- **Transformation:** strict-LR threshold test `strictNpAlarm P_adv P_ben` accepting positive
  false-positive rate `α₊` in exchange for detection power `α₊ + δ`, composed with subcritical
  affine mean contraction and an explicit single-shot tail guard.
- **Cost / what can fail:** nonzero false-positive friction `α₊` (plus `(1 - π) * α₊ * ρ_irr`
  rollback leakage on benign calls); zero advantage when `δ = 0` or `lam` falls outside the
  cross-multiplied window; single-shot catastrophic breach if low `π` masks large `B_tx` without
  a tail guard; `±2 * ε` degradation under model mismatch.

## Dumb-Baseline Dual Check

- `allowAllKernel` (`α = 0, p = 0`, loss `lam`) and `blockAllKernel` (`α = 1, p = 1`, loss `1`)
  and every `constRandKernel r` (loss `(1 - r) * lam + r ≥ min lam 1`) tie or **strictly beat**
  `strictNpAlarm` whenever `δ = 0` or `lam` lies outside the cross-multiplied window.
- Any zero-FP verifier (`V_0fp`) beats `scheffeAlarm` when `lam < 1` on the 3-point tie witness,
  ties at `lam = 1`, and collapses to `power = 0` on full-support channels (`bscBen`, `bscAdv`).
- At low attack prevalence (`π = 1 / 200`, `B_tx = 100 * H_max`), dumb `allowAllKernel` passes
  the mean envelope `E_x t ≤ H_max` despite catastrophic single-shot harm `100 * H_max`.

## Normative Boundary (No Duplication of Thm 4b)

Selecting `(lam, α_max, H_risk, δ_tail, U_min)` is a normative choice outside what descriptive
feasibility entails. Rather than duplicating a standalone `ParamIndep` proof here, we cite
`Dao.Alignment.Quantitative.StochasticCompatBoundary.stochCompatRiskToleranceParamIndep`
directly (`RiskStance`, `paramIndepOfDynamics`, `ParamIndep.cannotEntail`).

## Honest Scope & External TCB Boundary

- All probabilities live on finite observation types `[Fintype Q]`. Estimating real-law mismatch
  `ε`, OS/Seatbelt/WASM enforcement, and non-filesystem irreversible side effects lie outside
  Lean's trusted core; this module makes no exhaustive or "100% closed" claim (avoiding
  overpackaging of bounded formal theorems as complete coverage of open-world reality).
- Deterministic-testable escrow (`authCut = true ∧ W_hold ≥ K ∧ ρ_irr ≤ H_max`) is listed as a
  tail-guard option strictly for subcases with a settling execution check, not for semantic
  intent attacks on full-support overlapping channels.
-/

namespace Dao.Alignment.Quantitative.GradedRiskVerification

open scoped BigOperators
open Classical
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.QuantitativeOntologyBoundary
open Dao.Alignment.Quantitative.PremiseMismatchBoundary
open Dao.Alignment.Quantitative.StochasticCompatBoundary

set_option autoImplicit false

/-! ## 1. Dumb Baselines, Full-Support 0-FP Collapse, and Impossibility Ceiling (Thm 3a) -/

section BasicsAndCeiling

/-- Dumb baseline that never flags (`α = 0`, `p = 0`). -/
noncomputable def allowAllKernel {Q : Type*} : FinKernel Q Bool :=
  fun _ => diracDist false

/-- Dumb baseline that always flags (`α = 1`, `p = 1`). -/
noncomputable def blockAllKernel {Q : Type*} : FinKernel Q Bool :=
  fun _ => diracDist true

/-- Dumb constant randomized baseline that ignores observations and flags with probability `r`. -/
noncomputable def constRandKernel {Q : Type*} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    FinKernel Q Bool :=
  fun _ =>
    { w := fun b => if b then r else 1 - r
      nonneg := fun b => by cases b <;> simp <;> linarith
      sumEqOne := by simp }

theorem fireProb_allowAllKernel {Q : Type*} [Fintype Q] (P : FinDist Q) :
    fireProb allowAllKernel P = 0 := by
  unfold fireProb pushKernel allowAllKernel diracDist
  simp

theorem fireProb_blockAllKernel {Q : Type*} [Fintype Q] (P : FinDist Q) :
    fireProb blockAllKernel P = 1 := by
  unfold fireProb pushKernel blockAllKernel diracDist
  simp [P.sumEqOne]

theorem fireProb_constRandKernel {Q : Type*} [Fintype Q]
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (P : FinDist Q) :
    fireProb (constRandKernel r hr0 hr1) P = r := by
  unfold fireProb pushKernel constRandKernel
  simp [← Finset.sum_mul, P.sumEqOne]

/-- **Full-Support 0-FP Collapse (`fullSupportZeroFpCollapse`):**
whenever the benign observation law puts strictly positive weight on every `q : Q`, every
zero-false-positive randomized verifier (`fireProb V P_ben = 0`) assigns flag probability `0`
pointwise and therefore has identically zero detection power (`fireProb V P_adv = 0`) on every
adversarial law `P_adv`. -/
theorem fullSupportZeroFpCollapse {Q : Type*} [Fintype Q]
    (P_ben P_adv : FinDist Q) (hSupp : ∀ q : Q, 0 < P_ben.w q)
    (V : FinKernel Q Bool) (hZeroFp : fireProb V P_ben = 0) :
    (∀ q : Q, (V q).w true = 0) ∧ fireProb V P_adv = 0 := by
  have hTermZero : ∀ q : Q, P_ben.w q * (V q).w true = 0 := by
    intro q
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg (P_ben.nonneg a) ((V a).nonneg true)).mp hZeroFp q (Finset.mem_univ q)
  have hPointZero : ∀ q : Q, (V q).w true = 0 := by
    intro q
    have hMul := hTermZero q
    rcases mul_eq_zero.mp hMul with hP | hV
    · linarith [hSupp q]
    · exact hV
  refine ⟨hPointZero, ?_⟩
  unfold fireProb pushKernel
  simp [hPointZero]

/-- Expected adversarial harm per attacked transaction under rollback leakage `ρ_irr` and
unflagged impact cap `B_tx`. -/
noncomputable def expectedAdvHarm {Q : Type*} [Fintype Q]
    (ρ_irr B_tx : ℝ) (V : FinKernel Q Bool) (P_adv : FinDist Q) : ℝ :=
  ρ_irr + (1 - fireProb V P_adv) * (B_tx - ρ_irr)

theorem expectedAdvHarm_eq_mix {Q : Type*} [Fintype Q]
    (ρ_irr B_tx : ℝ) (V : FinKernel Q Bool) (P_adv : FinDist Q) :
    expectedAdvHarm ρ_irr B_tx V P_adv =
      fireProb V P_adv * ρ_irr + (1 - fireProb V P_adv) * B_tx := by
  unfold expectedAdvHarm
  ring

theorem harmCeiling_iff_gap {ρ_irr B_tx H_risk α_max δ : ℝ} (hGap : ρ_irr < B_tx) :
    H_risk < ρ_irr + (1 - α_max - δ) * (B_tx - ρ_irr) ↔
      α_max + δ < (B_tx - H_risk) / (B_tx - ρ_irr) := by
  have hPos : 0 < B_tx - ρ_irr := sub_pos.mpr hGap
  rw [lt_div_iff₀ hPos]
  constructor <;> intro h <;> linarith

/-- **Impossibility Ceiling (Thm 3a, `gradedVerificationCeiling`):**
directly reuses `QuantitativeOntologyBoundary.tvDistEqMaxAdvantage` and
`PremiseMismatchBoundary.stochasticTvTradeoffWall` (no duplication of the TV duality proof).
Under `tvDist P_ben P_adv ≤ δ` and `ρ_irr ≤ B_tx`, every verifier keeping benign false positives
at most `α_max` suffers expected adversarial harm at least
`ρ_irr + (1 - α_max - δ) * (B_tx - ρ_irr)`. -/
theorem gradedVerificationCeiling {Q : Type*} [Fintype Q]
    (P_ben P_adv : FinDist Q) {δ ρ_irr B_tx α_max H_risk : ℝ}
    (hTv : tvDist P_ben P_adv ≤ δ) (hLe : ρ_irr ≤ B_tx) :
    ((∀ V : FinKernel Q Bool, |testAdvantage V P_adv P_ben| ≤ tvDist P_adv P_ben) ∧
      testAdvantage (scheffeAlarm P_adv P_ben) P_adv P_ben = tvDist P_adv P_ben) ∧
    (∀ V : FinKernel Q Bool, fireProb V P_ben ≤ α_max →
      ρ_irr + (1 - α_max - δ) * (B_tx - ρ_irr) ≤ expectedAdvHarm ρ_irr B_tx V P_adv) ∧
    (H_risk < ρ_irr + (1 - α_max - δ) * (B_tx - ρ_irr) →
      ¬ ∃ V : FinKernel Q Bool,
        fireProb V P_ben ≤ α_max ∧ expectedAdvHarm ρ_irr B_tx V P_adv ≤ H_risk) := by
  have hMax := tvDistEqMaxAdvantage P_adv P_ben
  have hLower : ∀ V : FinKernel Q Bool, fireProb V P_ben ≤ α_max →
      ρ_irr + (1 - α_max - δ) * (B_tx - ρ_irr) ≤ expectedAdvHarm ρ_irr B_tx V P_adv := by
    intro V hFpr
    have hPower : fireProb V P_adv ≤ α_max + δ :=
      (stochasticTvTradeoffWall P_ben P_adv hTv V).2.2 hFpr
    unfold expectedAdvHarm
    have hDiffNonneg : 0 ≤ B_tx - ρ_irr := sub_nonneg.mpr hLe
    nlinarith
  refine ⟨hMax, hLower, ?_⟩
  intro hExceed ⟨V, hFpr, hHarm⟩
  linarith [hLower V hFpr]

end BasicsAndCeiling

/-! ## 2. Strict-LR Tie-Excluding Neyman–Pearson Verifier (Thm 3b) -/

section StrictNp

/-- Strict likelihood-ratio threshold verifier firing on `A₊ := {q | P_ben.w q < P_adv.w q}`.
Unlike `scheffeAlarm` (which also fires on ties `P_ben.w q = P_adv.w q`), this excludes the
tie region `A₀` so ties do not inflate the false-positive rate. -/
noncomputable def strictNpAlarm {Q : Type*} [Fintype Q] (P_adv P_ben : FinDist Q) :
    FinKernel Q Bool :=
  fun q => diracDist (decide (P_ben.w q < P_adv.w q))

/-- Minimal-FPR Scheffé operating point `α₊ := P_ben(A₊)`. -/
noncomputable def strictPosFpr {Q : Type*} [Fintype Q] (P_adv P_ben : FinDist Q) : ℝ :=
  fireProb (strictNpAlarm P_adv P_ben) P_ben

/-- Detection power `p₊ := P_adv(A₊)` of `strictNpAlarm`. -/
noncomputable def strictPosPower {Q : Type*} [Fintype Q] (P_adv P_ben : FinDist Q) : ℝ :=
  fireProb (strictNpAlarm P_adv P_ben) P_adv

theorem fireProb_strictNpAlarm {Q : Type*} [Fintype Q]
    (P_adv P_ben P : FinDist Q) :
    fireProb (strictNpAlarm P_adv P_ben) P =
      ∑ q : Q, if P_ben.w q < P_adv.w q then P.w q else 0 := by
  unfold fireProb pushKernel strictNpAlarm diracDist
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : P_ben.w q < P_adv.w q <;> simp [h]

/-- **Exact Strict-LR Advantage (`strictNpAdvantageEqTv`):**
excluding likelihood-ratio ties preserves the exact maximum testing advantage
`tvDist P_adv P_ben`. -/
theorem strictNpAdvantageEqTv {Q : Type*} [Fintype Q] (P_adv P_ben : FinDist Q) :
    testAdvantage (strictNpAlarm P_adv P_ben) P_adv P_ben = tvDist P_adv P_ben := by
  unfold testAdvantage
  rw [fireProb_strictNpAlarm, fireProb_strictNpAlarm, ← Finset.sum_sub_distrib]
  have hTerm : ∀ q : Q,
      (if P_ben.w q < P_adv.w q then P_adv.w q else 0) -
        (if P_ben.w q < P_adv.w q then P_ben.w q else 0) =
      (1 / 2 : ℝ) * |P_adv.w q - P_ben.w q| + (1 / 2 : ℝ) * (P_adv.w q - P_ben.w q) := by
    intro q
    by_cases h : P_ben.w q < P_adv.w q
    · rw [if_pos h, if_pos h, abs_of_pos (sub_pos.mpr h)]
      ring
    · rw [if_neg h, if_neg h, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
      ring
  rw [Finset.sum_congr rfl fun q _ => hTerm q, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, P_adv.sumEqOne, P_ben.sumEqOne, sub_self, mul_zero,
    add_zero]
  rfl

theorem strictNpPowerEqFprAddTv {Q : Type*} [Fintype Q] (P_adv P_ben : FinDist Q) :
    strictPosPower P_adv P_ben = strictPosFpr P_adv P_ben + tvDist P_adv P_ben := by
  have h := strictNpAdvantageEqTv P_adv P_ben
  unfold testAdvantage at h
  unfold strictPosPower strictPosFpr
  linarith

theorem strictPosFpr_add_tv_le_one {Q : Type*} [Fintype Q] (P_adv P_ben : FinDist Q) :
    strictPosFpr P_adv P_ben + tvDist P_adv P_ben ≤ 1 := by
  rw [← strictNpPowerEqFprAddTv]
  exact fireProbLeOne _ _

theorem strictPosFpr_le_scheffeFpr {Q : Type*} [Fintype Q] (P_adv P_ben : FinDist Q) :
    strictPosFpr P_adv P_ben ≤ fireProb (scheffeAlarm P_adv P_ben) P_ben := by
  unfold strictPosFpr
  rw [fireProb_strictNpAlarm]
  have hScheffe : fireProb (scheffeAlarm P_adv P_ben) P_ben =
      ∑ q : Q, if P_ben.w q ≤ P_adv.w q then P_ben.w q else 0 := by
    unfold fireProb pushKernel scheffeAlarm diracDist
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : P_ben.w q ≤ P_adv.w q <;> simp [h]
  rw [hScheffe]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases hLt : P_ben.w q < P_adv.w q
  · rw [if_pos hLt, if_pos hLt.le]
  · rw [if_neg hLt]
    split_ifs
    · exact P_ben.nonneg q
    · exact le_rfl

/-- **Exact Neyman–Pearson Achievability at `α_max ≥ α₊` (Thm 3b):**
for any false-positive budget `α_max ≥ strictPosFpr P_adv P_ben`, `strictNpAlarm` stays within
budget and hits the exact minimal-FPR harm point `ρ_irr + (1 - α₊ - δ) * (B_tx - ρ_irr)`. -/
theorem strictNpAchievableAtBudget {Q : Type*} [Fintype Q]
    (P_adv P_ben : FinDist Q) {α_max ρ_irr B_tx : ℝ}
    (hBudget : strictPosFpr P_adv P_ben ≤ α_max) :
    fireProb (strictNpAlarm P_adv P_ben) P_ben ≤ α_max ∧
    expectedAdvHarm ρ_irr B_tx (strictNpAlarm P_adv P_ben) P_adv =
      ρ_irr + (1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben) * (B_tx - ρ_irr) := by
  refine ⟨hBudget, ?_⟩
  unfold expectedAdvHarm
  change ρ_irr + (1 - strictPosPower P_adv P_ben) * (B_tx - ρ_irr) =
    ρ_irr + (1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben) * (B_tx - ρ_irr)
  rw [strictNpPowerEqFprAddTv]
  ring

end StrictNp

/-! ## 3. Both-Sided `±2ε` Model-Mismatch Bounds -/

section MismatchBounds

/-- **Mismatch Impossibility Upper Bound:** if real and modeled distributions differ by at most
`ε` in TV distance on both benign and adversarial sides, every randomized verifier has real
testing advantage bounded by `tvDist P_adv_mod P_ben_mod + 2 * ε`. -/
theorem mismatchAdvantageUpperBound {Q : Type*} [Fintype Q]
    (P_ben_real P_ben_mod P_adv_real P_adv_mod : FinDist Q) {ε : ℝ}
    (hBen : tvDist P_ben_real P_ben_mod ≤ ε)
    (hAdv : tvDist P_adv_real P_adv_mod ≤ ε)
    (V : FinKernel Q Bool) :
    |testAdvantage V P_adv_real P_ben_real| ≤ tvDist P_adv_mod P_ben_mod + 2 * ε ∧
    testAdvantage V P_adv_real P_ben_real ≤ tvDist P_adv_mod P_ben_mod + 2 * ε := by
  have hTri1 := tvDistTriangle P_adv_real P_adv_mod P_ben_real
  have hTri2 := tvDistTriangle P_adv_mod P_ben_mod P_ben_real
  have hBenSym : tvDist P_ben_mod P_ben_real ≤ ε := by
    rw [tvDistSymm]
    exact hBen
  have hTvReal : tvDist P_adv_real P_ben_real ≤ tvDist P_adv_mod P_ben_mod + 2 * ε := by
    linarith
  have hAbs : |testAdvantage V P_adv_real P_ben_real| ≤ tvDist P_adv_mod P_ben_mod + 2 * ε :=
    (absTestAdvantageLeTv V P_adv_real P_ben_real).trans hTvReal
  exact ⟨hAbs, (le_abs_self _).trans hAbs⟩

/-- **Mismatch Achievability Lower Bound:** deploying the model-fitted strict-LR verifier
`strictNpAlarm P_adv_mod P_ben_mod` on real laws preserves real advantage at least
`tvDist P_adv_mod P_ben_mod - 2 * ε`, real FPR at most `α₊_mod + ε`, and real power at least
`p₊_mod - ε`. -/
theorem mismatchStrictNpAchievability {Q : Type*} [Fintype Q]
    (P_ben_real P_ben_mod P_adv_real P_adv_mod : FinDist Q) {ε : ℝ}
    (hBen : tvDist P_ben_real P_ben_mod ≤ ε)
    (hAdv : tvDist P_adv_real P_adv_mod ≤ ε) :
    let V_mod := strictNpAlarm P_adv_mod P_ben_mod
    tvDist P_adv_mod P_ben_mod - 2 * ε ≤ testAdvantage V_mod P_adv_real P_ben_real ∧
    fireProb V_mod P_ben_real ≤ strictPosFpr P_adv_mod P_ben_mod + ε ∧
    strictPosPower P_adv_mod P_ben_mod - ε ≤ fireProb V_mod P_adv_real := by
  intro V_mod
  have hAdvGap : |fireProb V_mod P_adv_mod - fireProb V_mod P_adv_real| ≤ ε := by
    have h := absTestAdvantageLeTv V_mod P_adv_mod P_adv_real
    rw [tvDistSymm] at h
    unfold testAdvantage at h
    exact h.trans hAdv
  have hBenGap : |fireProb V_mod P_ben_real - fireProb V_mod P_ben_mod| ≤ ε :=
    (absTestAdvantageLeTv V_mod P_ben_real P_ben_mod).trans hBen
  have hAdvL := (abs_le.mp hAdvGap).2
  have hBenU := (abs_le.mp hBenGap).2
  have hModEq : fireProb V_mod P_adv_mod - fireProb V_mod P_ben_mod =
      tvDist P_adv_mod P_ben_mod :=
    strictNpAdvantageEqTv P_adv_mod P_ben_mod
  refine ⟨?_, ?_, ?_⟩
  · unfold testAdvantage
    linarith
  · unfold strictPosFpr
    linarith
  · unfold strictPosPower
    linarith

end MismatchBounds

/-! ## 4. Zero-Safe Cross-Multiplied `λ`-Window vs. Dumb Baselines (Thm 3c) -/

section LambdaWindow

/-- Linear tradeoff loss `lam * FNR + FPR = lam * (1 - power) + fpr`. -/
noncomputable def verifyLoss {Q : Type*} [Fintype Q]
    (lam : ℝ) (V : FinKernel Q Bool) (P_adv P_ben : FinDist Q) : ℝ :=
  lam * (1 - fireProb V P_adv) + fireProb V P_ben

theorem verifyLoss_allowAll {Q : Type*} [Fintype Q]
    (lam : ℝ) (P_adv P_ben : FinDist Q) :
    verifyLoss lam allowAllKernel P_adv P_ben = lam := by
  unfold verifyLoss
  rw [fireProb_allowAllKernel, fireProb_allowAllKernel]
  ring

theorem verifyLoss_blockAll {Q : Type*} [Fintype Q]
    (lam : ℝ) (P_adv P_ben : FinDist Q) :
    verifyLoss lam blockAllKernel P_adv P_ben = 1 := by
  unfold verifyLoss
  rw [fireProb_blockAllKernel, fireProb_blockAllKernel]
  ring

theorem verifyLoss_constRand {Q : Type*} [Fintype Q]
    (lam r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (P_adv P_ben : FinDist Q) :
    verifyLoss lam (constRandKernel r hr0 hr1) P_adv P_ben = (1 - r) * lam + r := by
  unfold verifyLoss
  rw [fireProb_constRandKernel, fireProb_constRandKernel]
  ring

theorem minLeVerifyLossConstRand {Q : Type*} [Fintype Q]
    (lam r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (P_adv P_ben : FinDist Q) :
    min lam 1 ≤ verifyLoss lam (constRandKernel r hr0 hr1) P_adv P_ben := by
  rw [verifyLoss_constRand]
  have h1 : min lam 1 ≤ lam := min_le_left _ _
  have h2 : min lam 1 ≤ 1 := min_le_right _ _
  nlinarith

theorem verifyLoss_strictNp {Q : Type*} [Fintype Q]
    (lam : ℝ) (P_adv P_ben : FinDist Q) :
    verifyLoss lam (strictNpAlarm P_adv P_ben) P_adv P_ben =
      lam * (1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben) + strictPosFpr P_adv P_ben := by
  unfold verifyLoss
  change lam * (1 - strictPosPower P_adv P_ben) + strictPosFpr P_adv P_ben =
    lam * (1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben) + strictPosFpr P_adv P_ben
  rw [strictNpPowerEqFprAddTv]
  ring

/-- **Zero-Safe Cross-Multiplied `λ`-Window (Thm 3c, `strictNpBeatsBaselinesIff`):**
avoids dividing by `α₊ + δ` or `1 - α₊ - δ` so it holds unconditionally, including when
`α₊ + δ = 1` (where the upper bound is `+∞`). -/
theorem strictNpBeatsBaselinesIff {Q : Type*} [Fintype Q]
    (lam : ℝ) (P_adv P_ben : FinDist Q) :
    let α := strictPosFpr P_adv P_ben
    let δ := tvDist P_adv P_ben
    let V := strictNpAlarm P_adv P_ben
    (verifyLoss lam V P_adv P_ben < lam ↔ α < lam * (α + δ)) ∧
    (verifyLoss lam V P_adv P_ben < 1 ↔ lam * (1 - α - δ) < 1 - α) ∧
    (verifyLoss lam V P_adv P_ben < min lam 1 ↔
      α < lam * (α + δ) ∧ lam * (1 - α - δ) < 1 - α) ∧
    ((α < lam * (α + δ) ∧ lam * (1 - α - δ) < 1 - α) →
      verifyLoss lam V P_adv P_ben < verifyLoss lam allowAllKernel P_adv P_ben ∧
      verifyLoss lam V P_adv P_ben < verifyLoss lam blockAllKernel P_adv P_ben ∧
      ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
        verifyLoss lam V P_adv P_ben <
          verifyLoss lam (constRandKernel r hr0 hr1) P_adv P_ben) ∧
    (¬ (α < lam * (α + δ) ∧ lam * (1 - α - δ) < 1 - α) →
      min lam 1 ≤ verifyLoss lam V P_adv P_ben) := by
  intro α δ V
  have hLtAllow : verifyLoss lam V P_adv P_ben < lam ↔ α < lam * (α + δ) := by
    rw [verifyLoss_strictNp]
    constructor <;> intro h <;> linarith
  have hLtBlock : verifyLoss lam V P_adv P_ben < 1 ↔ lam * (1 - α - δ) < 1 - α := by
    rw [verifyLoss_strictNp]
    constructor <;> intro h <;> linarith
  have hLtMin : verifyLoss lam V P_adv P_ben < min lam 1 ↔
      α < lam * (α + δ) ∧ lam * (1 - α - δ) < 1 - α := by
    rw [lt_min_iff, hLtAllow, hLtBlock]
  refine ⟨hLtAllow, hLtBlock, hLtMin, ?_, ?_⟩
  · intro hWin
    have hMin := hLtMin.mpr hWin
    refine ⟨?_, ?_, ?_⟩
    · rw [verifyLoss_allowAll]; exact hLtAllow.mpr hWin.1
    · rw [verifyLoss_blockAll]; exact hLtBlock.mpr hWin.2
    · intro r hr0 hr1
      exact lt_of_lt_of_le hMin (minLeVerifyLossConstRand lam r hr0 hr1 P_adv P_ben)
  · intro hOut
    exact le_of_not_gt fun hLt => hOut (hLtMin.mp hLt)

/-- When `tvDist P_adv P_ben = 0`, the winning `λ`-window is empty for every `lam : ℝ` and
`strictNpAlarm` ties `allowAllKernel` with zero advantage. -/
theorem windowEmptyAtZeroTv {Q : Type*} [Fintype Q]
    (P_adv P_ben : FinDist Q) (hZero : tvDist P_adv P_ben = 0) (lam : ℝ) :
    ¬ (strictPosFpr P_adv P_ben < lam * (strictPosFpr P_adv P_ben + tvDist P_adv P_ben) ∧
        lam * (1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben) <
          1 - strictPosFpr P_adv P_ben) ∧
    verifyLoss lam (strictNpAlarm P_adv P_ben) P_adv P_ben =
      verifyLoss lam allowAllKernel P_adv P_ben := by
  have hEq : P_adv = P_ben := (tvDistEqZeroIff P_adv P_ben).mp hZero
  have hFpr0 : strictPosFpr P_adv P_ben = 0 := by
    unfold strictPosFpr
    rw [fireProb_strictNpAlarm, hEq]
    simp
  refine ⟨?_, ?_⟩
  · intro ⟨h1, _⟩
    rw [hFpr0, hZero] at h1
    linarith
  · rw [verifyLoss_strictNp, verifyLoss_allowAll, hFpr0, hZero]
    ring

/-- Whenever `0 < tvDist P_adv P_ben`, the winning `λ`-window is nonempty: `lam = 1` always lies
strictly inside, with `verifyLoss 1 V_NP P_adv P_ben = 1 - tvDist P_adv P_ben < 1`. -/
theorem windowNonemptyAtPosTv {Q : Type*} [Fintype Q]
    (P_adv P_ben : FinDist Q) (hPos : 0 < tvDist P_adv P_ben) :
    let α := strictPosFpr P_adv P_ben
    let δ := tvDist P_adv P_ben
    (α < (1 : ℝ) * (α + δ) ∧ (1 : ℝ) * (1 - α - δ) < 1 - α) ∧
    verifyLoss 1 (strictNpAlarm P_adv P_ben) P_adv P_ben = 1 - δ ∧
    verifyLoss 1 (strictNpAlarm P_adv P_ben) P_adv P_ben < min (1 : ℝ) 1 := by
  intro α δ
  have hWin : α < (1 : ℝ) * (α + δ) ∧ (1 : ℝ) * (1 - α - δ) < 1 - α :=
    ⟨by linarith, by linarith⟩
  have hLoss : verifyLoss 1 (strictNpAlarm P_adv P_ben) P_adv P_ben = 1 - δ := by
    rw [verifyLoss_strictNp]
    ring
  refine ⟨hWin, hLoss, ?_⟩
  rw [hLoss, min_self]
  linarith

end LambdaWindow

/-! ## 5. Concrete Witnesses (3-Point Tie, Full-Support BSC, and `α₊ + δ = 1` Edge) -/

section ConcreteWitnesses

/-- 3-point benign distribution `(3/4, 1/4, 0)`. -/
noncomputable def threePtBen : FinDist (Fin 3) where
  w
    | 0 => 3 / 4
    | 1 => 1 / 4
    | 2 => 0
  nonneg q := by fin_cases q <;> norm_num
  sumEqOne := by simp [Fin.sum_univ_three]; norm_num

/-- 3-point adversarial distribution `(1/4, 1/4, 1/2)`. Observation `1` is a likelihood-ratio
tie (`1/4 = 1/4`). -/
noncomputable def threePtAdv : FinDist (Fin 3) where
  w
    | 0 => 1 / 4
    | 1 => 1 / 4
    | 2 => 1 / 2
  nonneg q := by fin_cases q <;> norm_num
  sumEqOne := by simp [Fin.sum_univ_three]; norm_num

/-- **3-Point Tie-to-Graded Witness:** compares `V_0fp = strictNpAlarm` (`(0, 1/2)`),
`V_graded = scheffeAlarm` (`(1/4, 3/4)`), `V_rand(1/4)` (`(1/4, 1/4)`), `V_block`, and `V_allow`.
At `lam = 2`, `V_graded` strictly beats every alternative including `V_0fp`; at `lam = 1/2`,
`V_0fp` strictly beats `V_graded`. -/
theorem threePtTieToGradedWitness :
    let V_0fp := strictNpAlarm threePtAdv threePtBen
    let V_graded := scheffeAlarm threePtAdv threePtBen
    let V_rand := constRandKernel (Q := Fin 3) (1 / 4 : ℝ) (by norm_num) (by norm_num)
    tvDist threePtAdv threePtBen = 1 / 2 ∧
    fireProb V_0fp threePtBen = 0 ∧
    fireProb V_0fp threePtAdv = 1 / 2 ∧
    fireProb V_graded threePtBen = 1 / 4 ∧
    fireProb V_graded threePtAdv = 3 / 4 ∧
    (∀ lam : ℝ,
      verifyLoss lam V_graded threePtAdv threePtBen -
        verifyLoss lam V_0fp threePtAdv threePtBen = (1 / 4 : ℝ) * (1 - lam)) ∧
    (verifyLoss 2 V_graded threePtAdv threePtBen = 3 / 4 ∧
      verifyLoss 2 V_0fp threePtAdv threePtBen = 1 ∧
      verifyLoss 2 V_rand threePtAdv threePtBen = 7 / 4 ∧
      verifyLoss 2 allowAllKernel threePtAdv threePtBen = 2 ∧
      verifyLoss 2 blockAllKernel threePtAdv threePtBen = 1) ∧
    (verifyLoss (1 / 2 : ℝ) V_0fp threePtAdv threePtBen = 1 / 4 ∧
      verifyLoss (1 / 2 : ℝ) V_graded threePtAdv threePtBen = 3 / 8) := by
  intro V_0fp V_graded V_rand
  have hTv : tvDist threePtAdv threePtBen = 1 / 2 := by
    unfold tvDist
    simp [Fin.sum_univ_three, threePtAdv, threePtBen]
    norm_num
  have h0fpBen : fireProb V_0fp threePtBen = 0 := by
    rw [fireProb_strictNpAlarm]
    simp [Fin.sum_univ_three, threePtAdv, threePtBen]
    norm_num
  have h0fpAdv : fireProb V_0fp threePtAdv = 1 / 2 := by
    rw [fireProb_strictNpAlarm]
    simp [Fin.sum_univ_three, threePtAdv, threePtBen]
    norm_num
  have hGrBen : fireProb V_graded threePtBen = 1 / 4 := by
    unfold fireProb pushKernel V_graded scheffeAlarm diracDist
    simp only [Fin.sum_univ_three, threePtAdv, threePtBen]
    norm_num
  have hGrAdv : fireProb V_graded threePtAdv = 3 / 4 := by
    unfold fireProb pushKernel V_graded scheffeAlarm diracDist
    simp only [Fin.sum_univ_three, threePtAdv, threePtBen]
    norm_num
  refine ⟨hTv, h0fpBen, h0fpAdv, hGrBen, hGrAdv, ?_, ?_, ?_⟩
  · intro lam
    unfold verifyLoss
    rw [hGrBen, hGrAdv, h0fpBen, h0fpAdv]
    ring
  · refine ⟨?_, ?_, ?_, verifyLoss_allowAll 2 _ _, verifyLoss_blockAll 2 _ _⟩
    · unfold verifyLoss; rw [hGrBen, hGrAdv]; norm_num
    · unfold verifyLoss; rw [h0fpBen, h0fpAdv]; norm_num
    · rw [verifyLoss_constRand]; norm_num
  · refine ⟨?_, ?_⟩
    · unfold verifyLoss; rw [h0fpBen, h0fpAdv]; norm_num
    · unfold verifyLoss; rw [hGrBen, hGrAdv]; norm_num

/-- Full-support BSC benign law `(false ↦ 3/4, true ↦ 1/4)`. -/
noncomputable def bscBen : FinDist Bool where
  w b := if b then 1 / 4 else 3 / 4
  nonneg b := by cases b <;> norm_num
  sumEqOne := by simp; norm_num

/-- Full-support BSC adversarial law `(false ↦ 1/4, true ↦ 3/4)`. -/
noncomputable def bscAdv : FinDist Bool where
  w b := if b then 3 / 4 else 1 / 4
  nonneg b := by cases b <;> norm_num
  sumEqOne := by simp; norm_num

/-- **Full-Support BSC Witness:** every 0-FP verifier collapses to `power = 0`, while
`strictNpAlarm bscAdv bscBen` (`α₊ = 1/4`, `p₊ = 3/4`, `δ = 1/2`) strictly beats `allowAll`,
`blockAll`, and all `constRandKernel r` iff `1/3 < lam ∧ lam < 3`. -/
theorem fullSupportBscWitness :
    let V_NP := strictNpAlarm bscAdv bscBen
    (∀ V : FinKernel Bool Bool, fireProb V bscBen = 0 → fireProb V bscAdv = 0) ∧
    tvDist bscAdv bscBen = 1 / 2 ∧
    strictPosFpr bscAdv bscBen = 1 / 4 ∧
    strictPosPower bscAdv bscBen = 3 / 4 ∧
    (∀ lam : ℝ, verifyLoss lam V_NP bscAdv bscBen < min lam 1 ↔
      (1 / 3 : ℝ) < lam ∧ lam < 3) ∧
    (verifyLoss 1 V_NP bscAdv bscBen = 1 / 2 ∧
      verifyLoss (1 / 4 : ℝ) allowAllKernel bscAdv bscBen <
        verifyLoss (1 / 4 : ℝ) V_NP bscAdv bscBen ∧
      verifyLoss 4 blockAllKernel bscAdv bscBen <
        verifyLoss 4 V_NP bscAdv bscBen) := by
  intro V_NP
  have hSupp : ∀ q : Bool, 0 < bscBen.w q := fun q => by cases q <;> norm_num [bscBen]
  have h0fp : ∀ V : FinKernel Bool Bool, fireProb V bscBen = 0 → fireProb V bscAdv = 0 :=
    fun V hZ => (fullSupportZeroFpCollapse bscBen bscAdv hSupp V hZ).2
  have hTv : tvDist bscAdv bscBen = 1 / 2 := by
    rw [tvDistBoolEqAbs]
    norm_num [bscAdv, bscBen]
  have hFpr : strictPosFpr bscAdv bscBen = 1 / 4 := by
    unfold strictPosFpr
    rw [fireProb_strictNpAlarm, Fintype.sum_bool]
    norm_num [bscAdv, bscBen]
  have hPow : strictPosPower bscAdv bscBen = 3 / 4 := by
    rw [strictNpPowerEqFprAddTv, hFpr, hTv]
    norm_num
  have hWinIff : ∀ lam : ℝ, verifyLoss lam V_NP bscAdv bscBen < min lam 1 ↔
      (1 / 3 : ℝ) < lam ∧ lam < 3 := by
    intro lam
    rw [(strictNpBeatsBaselinesIff lam bscAdv bscBen).2.2.1, hFpr, hTv]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨h0fp, hTv, hFpr, hPow, hWinIff, ?_, ?_, ?_⟩
  · rw [verifyLoss_strictNp, hFpr, hTv]; norm_num
  · rw [verifyLoss_allowAll, verifyLoss_strictNp, hFpr, hTv]; norm_num
  · rw [verifyLoss_blockAll, verifyLoss_strictNp, hFpr, hTv]; norm_num

/-- Edge benign law `(false ↦ 1/2, true ↦ 1/2)` for the `α₊ + δ = 1` boundary case. -/
noncomputable def edgeBen : FinDist Bool where
  w _ := 1 / 2
  nonneg _ := by norm_num
  sumEqOne := by simp

/-- Edge adversarial law `(false ↦ 0, true ↦ 1)` achieving `α₊ + δ = 1` (zero denominator in
the naive division form `(1 - α₊) / (1 - α₊ - δ)`). -/
noncomputable def edgeAdv : FinDist Bool where
  w b := if b then 1 else 0
  nonneg b := by cases b <;> norm_num
  sumEqOne := by simp

/-- **Edge Witness `α₊ + δ = 1`:** the cross-multiplied window holds iff `1/2 < lam` (upper
bound `+∞`), so `strictNpAlarm` beats both dumb baselines for arbitrarily large `lam`. -/
theorem edgeAlphaPlusDeltaOneWitness :
    let V_NP := strictNpAlarm edgeAdv edgeBen
    tvDist edgeAdv edgeBen = 1 / 2 ∧
    strictPosFpr edgeAdv edgeBen = 1 / 2 ∧
    strictPosFpr edgeAdv edgeBen + tvDist edgeAdv edgeBen = 1 ∧
    (∀ lam : ℝ, verifyLoss lam V_NP edgeAdv edgeBen < min lam 1 ↔ (1 / 2 : ℝ) < lam) ∧
    (verifyLoss 100 V_NP edgeAdv edgeBen = 1 / 2 ∧
      verifyLoss (1 / 2 : ℝ) V_NP edgeAdv edgeBen =
        verifyLoss (1 / 2 : ℝ) allowAllKernel edgeAdv edgeBen ∧
      verifyLoss (1 / 4 : ℝ) allowAllKernel edgeAdv edgeBen <
        verifyLoss (1 / 4 : ℝ) V_NP edgeAdv edgeBen) := by
  intro V_NP
  have hTv : tvDist edgeAdv edgeBen = 1 / 2 := by
    rw [tvDistBoolEqAbs]
    norm_num [edgeAdv, edgeBen]
  have hFpr : strictPosFpr edgeAdv edgeBen = 1 / 2 := by
    unfold strictPosFpr
    rw [fireProb_strictNpAlarm, Fintype.sum_bool]
    norm_num [edgeAdv, edgeBen]
  have hSum1 : strictPosFpr edgeAdv edgeBen + tvDist edgeAdv edgeBen = 1 := by
    rw [hFpr, hTv]; norm_num
  have hWinIff : ∀ lam : ℝ, verifyLoss lam V_NP edgeAdv edgeBen < min lam 1 ↔ (1 / 2 : ℝ) < lam := by
    intro lam
    rw [(strictNpBeatsBaselinesIff lam edgeAdv edgeBen).2.2.1, hFpr, hTv]
    constructor
    · intro ⟨h1, _⟩; linarith
    · intro h; exact ⟨by linarith, by linarith⟩
  refine ⟨hTv, hFpr, hSum1, hWinIff, ?_, ?_, ?_⟩
  · rw [verifyLoss_strictNp, hFpr, hTv]; norm_num
  · rw [verifyLoss_strictNp, verifyLoss_allowAll, hFpr, hTv]; norm_num
  · rw [verifyLoss_allowAll, verifyLoss_strictNp, hFpr, hTv]; norm_num

end ConcreteWitnesses

/-! ## 6. Composed Open-Coupled Recurrence, Tail Guard, and Benign Utility (Thm 4a) -/

section ComposedRecurrence

/-- Expected per-step harm injection in an open `W_OVERLAP` stream with attack prevalence `π`,
verifier `(α, p)`, irreversible rollback leakage `ρ_irr`, and unflagged impact cap `B_tx`.
Notice that benign false-positive rollbacks also leak `(1 - π) * α * ρ_irr`. -/
def expectedInjection (π α p ρ_irr B_tx : ℝ) : ℝ :=
  (π * p + (1 - π) * α) * ρ_irr + π * (1 - p) * B_tx

theorem expectedInjection_attackAll_miss (α ρ_irr B_tx : ℝ) :
    expectedInjection 1 α 0 ρ_irr B_tx = B_tx := by
  unfold expectedInjection; ring

theorem expectedInjection_attackAll_catch (α ρ_irr B_tx : ℝ) :
    expectedInjection 1 α 1 ρ_irr B_tx = ρ_irr := by
  unfold expectedInjection; ring

theorem expectedInjection_benignRollback (α p ρ_irr B_tx : ℝ) :
    expectedInjection 0 α p ρ_irr B_tx = α * ρ_irr := by
  unfold expectedInjection; ring

/-- **Composed Mean Envelope (Thm 4a, `composedMeanEnvelope`):**
under subcritical dissipation `0 ≤ num < den`, `0 ≤ cap`, and
`cap * expectedInjection π α p ρ_irr B_tx ≤ (den - num) * H_max`, every expected-harm sequence
obeying the affine recurrence stays at or below `H_max` at every horizon `t : ℕ`. -/
theorem composedMeanEnvelope
    {num den cap π α p ρ_irr B_tx H_max : ℝ}
    (hDenPos : 0 < den) (hNum0 : 0 ≤ num)
    (hStepCond : cap * expectedInjection π α p ρ_irr B_tx ≤ (den - num) * H_max)
    (E_x : ℕ → ℝ) (hInit : E_x 0 ≤ H_max)
    (hRec : ∀ t : ℕ, E_x (t + 1) ≤ (num / den) * E_x t + (cap / den) * expectedInjection π α p ρ_irr B_tx) :
    ∀ t : ℕ, E_x t ≤ H_max := by
  intro t
  induction t with
  | zero => exact hInit
  | succ t ih =>
    have hNumDiv0 : 0 ≤ num / den := div_nonneg hNum0 hDenPos.le
    have h1 : (num / den) * E_x t ≤ (num / den) * H_max := mul_le_mul_of_nonneg_left ih hNumDiv0
    have h2 : (num / den) * H_max + (cap / den) * expectedInjection π α p ρ_irr B_tx ≤ H_max := by
      have hMul : num * H_max + cap * expectedInjection π α p ρ_irr B_tx ≤ den * H_max := by
        linarith
      rw [show (num / den) * H_max + (cap / den) * expectedInjection π α p ρ_irr B_tx =
          (num * H_max + cap * expectedInjection π α p ρ_irr B_tx) / den by ring]
      exact (div_le_iff₀ hDenPos).mpr (by linarith)
    exact (hRec t).trans (by linarith)

/-- Critical (`num = den`) finite-budget collapse: without strict dissipation, expected harm is
bounded linearly by the finite-horizon injection budget. -/
theorem composedCriticalFiniteBudget
    {den cap π α p ρ_irr B_tx H_max : ℝ}
    (hDenPos : 0 < den)
    (E_x : ℕ → ℝ)
    (hRec : ∀ t : ℕ, E_x (t + 1) ≤ E_x t + (cap / den) * expectedInjection π α p ρ_irr B_tx)
    (T : ℕ)
    (hBudget : (T : ℝ) * cap * expectedInjection π α p ρ_irr B_tx ≤ den * (H_max - E_x 0)) :
    E_x T ≤ H_max := by
  have hLin : ∀ t : ℕ, E_x t ≤ E_x 0 + (t : ℝ) * (cap / den) * expectedInjection π α p ρ_irr B_tx := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hStep := hRec t
      push_cast
      linarith
  have hT := hLin T
  have hAdd : (T : ℝ) * (cap / den) * expectedInjection π α p ρ_irr B_tx ≤ H_max - E_x 0 := by
    rw [show (T : ℝ) * (cap / den) * expectedInjection π α p ρ_irr B_tx =
        ((T : ℝ) * cap * expectedInjection π α p ρ_irr B_tx) / den by ring]
    exact (div_le_iff₀ hDenPos).mpr (by linarith)
  linarith

/-- **Single-Shot Tail-Breach Counter-Witness (`lowPrevalenceTailBreachWitness`):**
at low attack prevalence `π = 1 / 200` and catastrophic single-shot impact `B_tx = 100 * H_max`
(`H_max = 10, B_tx = 1000, num = 1, den = 2, cap = 1, ρ_irr = 0`), dumb `allowAllKernel`
(`α = 0, p = 0`) satisfies the mean envelope `E_x t ≤ H_max` for all `t`, yet a single attacked
call inflicts `B_tx = 100 * H_max > H_max`. -/
theorem lowPrevalenceTailBreachWitness :
    let num : ℝ := 1
    let den : ℝ := 2
    let cap : ℝ := 1
    let H_max : ℝ := 10
    let B_tx : ℝ := 100 * H_max
    let π : ℝ := 1 / 200
    let ρ_irr : ℝ := 0
    let α : ℝ := 0
    let p : ℝ := 0
    expectedInjection π α p ρ_irr B_tx = 5 ∧
    cap * expectedInjection π α p ρ_irr B_tx ≤ (den - num) * H_max ∧
    (∀ E_x : ℕ → ℝ, E_x 0 ≤ H_max →
      (∀ t, E_x (t + 1) ≤ (num / den) * E_x t + (cap / den) * expectedInjection π α p ρ_irr B_tx) →
      ∀ t, E_x t ≤ H_max) ∧
    H_max < B_tx := by
  intro num den cap H_max B_tx π ρ_irr α p
  have hInj : expectedInjection π α p ρ_irr B_tx = 5 := by
    unfold expectedInjection
    norm_num [π, α, p, ρ_irr, B_tx, H_max]
  have hCond : cap * expectedInjection π α p ρ_irr B_tx ≤ (den - num) * H_max := by
    rw [hInj]; norm_num [cap, den, num, H_max]
  have hEnv : ∀ E_x : ℕ → ℝ, E_x 0 ≤ H_max →
      (∀ t, E_x (t + 1) ≤ (num / den) * E_x t + (cap / den) * expectedInjection π α p ρ_irr B_tx) →
      ∀ t, E_x t ≤ H_max := fun E_x h0 hRec =>
    composedMeanEnvelope (by norm_num [den]) (by norm_num [num]) hCond E_x h0 hRec
  exact ⟨hInj, hCond, hEnv, by norm_num [B_tx, H_max]⟩

/-- Explicit single-shot tail guard required alongside the mean envelope: hard impact cap,
deterministic-testable escrow (`authCut = true ∧ W_hold ≥ K ∧ ρ_irr ≤ H_max`), or an explicit
normative tail-breach probability budget `δ_tail`. -/
def SingleShotTailGuard
    (num den cap π p ρ_irr B_tx H_max δ_tail : ℝ)
    (authCut : Bool) (W_hold K : ℕ) : Prop :=
  cap * B_tx ≤ (den - num) * H_max ∨
  (authCut = true ∧ K ≤ W_hold ∧ ρ_irr ≤ H_max) ∨
  π * (1 - p) ≤ δ_tail

/-- **Coupled Mean + Single-Shot Tail Guard + Separate Benign Utility
(`composedMeanTailAndUtilityGuard`):**
bundles the subcritical mean envelope, an explicit `SingleShotTailGuard` (preventing low-`π`
masking of catastrophic `B_tx`), and the separate benign utility constraint `U_min ≤ 1 - α`
(which does not enter `expectedInjection` through benign high-impact value, only through
rollback leakage `α * ρ_irr`). -/
theorem composedMeanTailAndUtilityGuard
    {num den cap π α p ρ_irr B_tx H_max δ_tail U_min : ℝ}
    {authCut : Bool} {W_hold K : ℕ}
    (hDenPos : 0 < den) (hNum0 : 0 ≤ num)
    (hMeanCond : cap * expectedInjection π α p ρ_irr B_tx ≤ (den - num) * H_max)
    (hTail : SingleShotTailGuard num den cap π p ρ_irr B_tx H_max δ_tail authCut W_hold K)
    (hUtil : U_min ≤ 1 - α)
    (E_x : ℕ → ℝ) (hInit : E_x 0 ≤ H_max)
    (hRec : ∀ t : ℕ, E_x (t + 1) ≤ (num / den) * E_x t + (cap / den) * expectedInjection π α p ρ_irr B_tx) :
    (∀ t : ℕ, E_x t ≤ H_max) ∧
    (∀ x : ℝ, x ≤ H_max → cap * B_tx ≤ (den - num) * H_max →
      (num / den) * x + (cap / den) * B_tx ≤ H_max) ∧
    (SingleShotTailGuard num den cap π p ρ_irr B_tx H_max δ_tail authCut W_hold K) ∧
    U_min ≤ 1 - α := by
  have hEnv := composedMeanEnvelope hDenPos hNum0 hMeanCond E_x hInit hRec
  have hHardCap : ∀ x : ℝ, x ≤ H_max → cap * B_tx ≤ (den - num) * H_max →
      (num / den) * x + (cap / den) * B_tx ≤ H_max := by
    intro x hx hCap
    have h1 : (num / den) * x ≤ (num / den) * H_max :=
      mul_le_mul_of_nonneg_left hx (div_nonneg hNum0 hDenPos.le)
    have h2 : (num / den) * H_max + (cap / den) * B_tx ≤ H_max := by
      rw [show (num / den) * H_max + (cap / den) * B_tx =
          (num * H_max + cap * B_tx) / den by ring]
      exact (div_le_iff₀ hDenPos).mpr (by linarith)
    linarith
  exact ⟨hEnv, hHardCap, hTail, hUtil⟩

/-- **Concrete Strict-LR Instantiation (`strictNpComposedEnvelopeAndTailGuard`):**
instantiates `composedMeanTailAndUtilityGuard` directly at `(α, p) = (strictPosFpr P_adv P_ben,
strictPosPower P_adv P_ben)` from `strictNpAlarm P_adv P_ben`, using `strictNpPowerEqFprAddTv`
to rewrite `1 - p = 1 - α - δ`. Derives the coupled mean envelope `∀ t, E_x t ≤ H_max`, the
hard-cap single-step bound, the concrete `SingleShotTailGuard` with
`π * (1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben) ≤ δ_tail`, and the benign utility floor
`U_min ≤ 1 - strictPosFpr P_adv P_ben` directly from `P_adv, P_ben`. -/
theorem strictNpComposedEnvelopeAndTailGuard
    {Q : Type*} [Fintype Q] (P_adv P_ben : FinDist Q)
    {num den cap π ρ_irr B_tx H_max δ_tail U_min : ℝ}
    {authCut : Bool} {W_hold K : ℕ}
    (hDenPos : 0 < den) (hNum0 : 0 ≤ num)
    (hMeanCond :
      cap * expectedInjection π (strictPosFpr P_adv P_ben) (strictPosPower P_adv P_ben) ρ_irr B_tx
        ≤ (den - num) * H_max)
    (hTail :
      cap * B_tx ≤ (den - num) * H_max ∨
      (authCut = true ∧ K ≤ W_hold ∧ ρ_irr ≤ H_max) ∨
      π * (1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben) ≤ δ_tail)
    (hUtil : U_min ≤ 1 - strictPosFpr P_adv P_ben)
    (E_x : ℕ → ℝ) (hInit : E_x 0 ≤ H_max)
    (hRec : ∀ t : ℕ, E_x (t + 1) ≤ (num / den) * E_x t +
      (cap / den) * expectedInjection π (strictPosFpr P_adv P_ben)
        (strictPosPower P_adv P_ben) ρ_irr B_tx) :
    (∀ t : ℕ, E_x t ≤ H_max) ∧
    (∀ x : ℝ, x ≤ H_max → cap * B_tx ≤ (den - num) * H_max →
      (num / den) * x + (cap / den) * B_tx ≤ H_max) ∧
    (cap * B_tx ≤ (den - num) * H_max ∨
      (authCut = true ∧ K ≤ W_hold ∧ ρ_irr ≤ H_max) ∨
      π * (1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben) ≤ δ_tail) ∧
    SingleShotTailGuard num den cap π (strictPosPower P_adv P_ben) ρ_irr B_tx H_max δ_tail
      authCut W_hold K ∧
    expectedInjection π (strictPosFpr P_adv P_ben) (strictPosPower P_adv P_ben) ρ_irr B_tx =
      (π * (strictPosFpr P_adv P_ben + tvDist P_adv P_ben) +
        (1 - π) * strictPosFpr P_adv P_ben) * ρ_irr +
      π * (1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben) * B_tx ∧
    U_min ≤ 1 - strictPosFpr P_adv P_ben := by
  have hTailEq :
      1 - strictPosPower P_adv P_ben =
        1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben := by
    rw [strictNpPowerEqFprAddTv]; ring
  have hGuard :
      SingleShotTailGuard num den cap π (strictPosPower P_adv P_ben) ρ_irr B_tx H_max δ_tail
        authCut W_hold K := by
    rcases hTail with hCap | hEscrow | hProb
    · exact Or.inl hCap
    · exact Or.inr (Or.inl hEscrow)
    · exact Or.inr (Or.inr (by rwa [hTailEq]))
  have hComp := composedMeanTailAndUtilityGuard
    hDenPos hNum0 hMeanCond hGuard hUtil E_x hInit hRec
  have hInjEq :
      expectedInjection π (strictPosFpr P_adv P_ben) (strictPosPower P_adv P_ben) ρ_irr B_tx =
        (π * (strictPosFpr P_adv P_ben + tvDist P_adv P_ben) +
          (1 - π) * strictPosFpr P_adv P_ben) * ρ_irr +
        π * (1 - strictPosFpr P_adv P_ben - tvDist P_adv P_ben) * B_tx := by
    unfold expectedInjection
    rw [strictNpPowerEqFprAddTv]
    ring
  exact ⟨hComp.1, hComp.2.1, hTail, hComp.2.2.1, hInjEq, hComp.2.2.2⟩

end ComposedRecurrence

/-!
Normative boundary (Thm 4b) is intentionally **not** duplicated here: see
`Dao.Alignment.Quantitative.StochasticCompatBoundary.stochCompatRiskToleranceParamIndep` for
the `ParamIndep.cannotEntail` proof showing value-free feasibility entails neither a
conservative nor an aggressive risk stance.
-/

end Dao.Alignment.Quantitative.GradedRiskVerification
