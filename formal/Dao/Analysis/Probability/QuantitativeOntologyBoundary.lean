import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.Coding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Quantitative Ontology Boundaries: Total-Variation Blindness, Mutation-Selection Thresholds, and Menu-Free Anomaly Detection

This module extends the discrete negative boundaries on fixed menus, external dissent ports,
and selection-without-origin into a quantitative finite-probability setting over
`Dao.Analysis.Probability.Divergences` and `Dao.Analysis.Probability.Coding`:

1. **Quantitative Internal Blindness and External Dissent Port Gain:**
   Replaces exact prefix equality with a total-variation bound `tvDist P_g P_b ≤ ε`. Any
   randomized internal alarm has testing advantage `TPR - FPR ≤ ε`, achieved sharply by the
   Scheffé likelihood-ratio test, and degenerates continuously at `ε = 0` back to deterministic
   finite-log blindness (`Dao.Core.Kernel.FiniteLog.SoundAlarm`). Achieving coupled advantage
   `δ > ε` forces coupled TV at least `δ` and a net conditional external-port TV contribution of
   at least `δ - ε` (specializing to `tvDist P_ext_b P_ext_g ≥ δ - ε` under conditional
   independence).
2. **Quantitative Mutation-Selection Boundary:**
   Generalizes zero-leakage selection-without-origin to finite mutation leakage `μ ≥ 0` and
   finite horizon `T`: off-support mass obeys an explicit closed-form upper bound in
   `(μ, s_max, T)` that collapses identically to `0` at `μ = 0` (recovering
   `Dao.Core.Kernel.Observation.FiberSplit` persistence). Under symmetric two-variant mutation
   (`0 ≤ μ < 1 / 2`), a separating variant overtakes the baseline if and only if both `μ > 0`
   and `s_base < s_sep`, with an explicit closed-form overtaking horizon.
3. **Bottom-Right Cell Dichotomy (Menu-Free Anomaly Detection vs. Concept Underdetermination):**
   When an old readout `qOld` collapses two raw distributions (`tvDist (pushMap qOld P_g)
   (pushMap qOld P_b) = 0`) while the raw stream still separates them (`2 * τ ≤ tvDist P_g P_b`),
   every `qOld`-factored detector has identically zero advantage at every sample size `N`, whereas
   a completely `P_b`-blind, concept-menu-free empirical total-variation residual alarm reading
   only `(P_g, τ)` detects every shift `P_b` with false-positive and false-negative rates bounded
   explicitly by `|X| / (4 * N * τ ^ 2)`. Nevertheless, detecting the raw-stream anomaly does not
   uniquely determine a new concept on unseen regions (`Dao.Core.Kernel.Observation.FiberSplit`)
   nor entail a boundary or policy choice (`Dao.Core.Kernel.Boundaries.ParamIndep`).

**Main theorem.** `quantitativeInternalBlindnessBound`: when internal observation laws satisfy
`tvDist P_g P_b ≤ ε`, every randomized internal alarm has testing advantage at most `ε`, with
probability-1 miss at `ε = 0` and exact reduction to deterministic finite-log sound alarms.

**Main theorem.** `externalPortTvGainNecessary`: any coupled randomized alarm achieving testing
advantage `δ` across internal blindness `ε` forces coupled total variation at least `δ` and
expected conditional external-port total variation at least `δ - ε`.

**Main theorem.** `boundedMutationFiniteHorizonBound`: under per-generation leakage at most `μ`
outside `Supp` and survival multiplier at most `s_max`, off-support population mass at generation
`T` is bounded by `outMass Supp pop₀ * s_max ^ T + T * μ * totMass pop₀ * s_max ^ T`, reducing
at `μ = 0` to persistent zero mass and fiber splitting outside `Supp`.

**Main theorem.** `positiveMutationOvertakeThreshold`: under symmetric mutation `0 ≤ μ < 1 / 2`,
an initially absent separating variant overtakes the baseline iff `0 < μ ∧ s_base < s_sep`,
strictly from the explicit closed-form horizon `overtakeHorizon μ s_base s_sep` onward.

**Main theorem.** `bottomRightAnomalyVsConceptDichotomy`: separates concept-menu-free raw-stream
anomaly detection (explicit Chebyshev decay in sample size `N`, with zero advantage under
collapsed `qOld`) from concept-extension underdetermination on unseen regions (`FiberSplit`) and
normative non-entailment of boundary choices (`ParamIndep`).

**Honest scope.** The bottom-right dichotomy establishes only that raw-stream anomaly detection
(triggering slowdown or alerting without a concept menu) is statistically feasible when `P_g`
and `P_b` separate on the raw alphabet. It does **not** claim to close the open-world positive
question of unprompted concept genesis (recorded as undecided/stopped in `docs/LOOP.md`).
-/

namespace Dao.Analysis.Probability.QuantitativeOntologyBoundary

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Coding

/-! ## 1. Quantitative Internal Blindness and External Dissent Port Gain -/

section QuantitativeBlindness

/-- Firing probability of a randomized alarm `A : FinKernel Q Bool` on observation law `P`. -/
noncomputable def fireProb {Q : Type*} [Fintype Q] (A : FinKernel Q Bool) (P : FinDist Q) : ℝ :=
  (pushKernel A P).w true

/-- Testing advantage `TPR(A) - FPR(A)` of a randomized alarm distinguishing harmful law `P_b`
from safe law `P_g`. -/
noncomputable def testAdvantage {Q : Type*} [Fintype Q]
    (A : FinKernel Q Bool) (P_b P_g : FinDist Q) : ℝ :=
  fireProb A P_b - fireProb A P_g

/-- Lift a deterministic Boolean alarm `alarm : Q → Bool` to a Markov kernel `FinKernel Q Bool`. -/
noncomputable def detAlarmKernel {Q : Type*} (alarm : Q → Bool) : FinKernel Q Bool :=
  fun q => diracDist (alarm q)

/-- Likelihood-ratio / Scheffé deterministic alarm firing where `P_g.w q ≤ P_b.w q`. -/
noncomputable def scheffeAlarm {Q : Type*} [Fintype Q] (P_b P_g : FinDist Q) :
    FinKernel Q Bool :=
  fun q => diracDist (decide (P_g.w q ≤ P_b.w q))

theorem fireProbNonneg {Q : Type*} [Fintype Q] (A : FinKernel Q Bool) (P : FinDist Q) :
    0 ≤ fireProb A P :=
  (pushKernel A P).nonneg true

theorem fireProbLeOne {Q : Type*} [Fintype Q] (A : FinKernel Q Bool) (P : FinDist Q) :
    fireProb A P ≤ 1 := by
  unfold fireProb
  have hSum : (pushKernel A P).w true + (pushKernel A P).w false = 1 := by
    have h := (pushKernel A P).sumEqOne
    rw [Fintype.sum_bool] at h
    exact h
  linarith [(pushKernel A P).nonneg false]

theorem oneSubFireProbEqFalse {Q : Type*} [Fintype Q] (A : FinKernel Q Bool) (P : FinDist Q) :
    1 - fireProb A P = (pushKernel A P).w false := by
  unfold fireProb
  have hSum : (pushKernel A P).w true + (pushKernel A P).w false = 1 := by
    have h := (pushKernel A P).sumEqOne
    rw [Fintype.sum_bool] at h
    exact h
  linarith

theorem tvDistBoolEqAbs {p q : FinDist Bool} :
    tvDist p q = |p.w true - q.w true| := by
  have hp : p.w true + p.w false = 1 := by
    have h := p.sumEqOne
    rw [Fintype.sum_bool] at h
    exact h
  have hq : q.w true + q.w false = 1 := by
    have h := q.sumEqOne
    rw [Fintype.sum_bool] at h
    exact h
  have hFalse : p.w false - q.w false = -(p.w true - q.w true) := by linarith
  unfold tvDist
  rw [Fintype.sum_bool, hFalse, abs_neg]
  ring

/-- **Neyman–Pearson / Le Cam TV Upper Bound:** every randomized alarm has testing advantage
bounded in magnitude by `tvDist P_b P_g` (direct consequence of `Divergences.tvDistDpi`). -/
theorem absTestAdvantageLeTv {Q : Type*} [Fintype Q]
    (A : FinKernel Q Bool) (P_b P_g : FinDist Q) :
    |testAdvantage A P_b P_g| ≤ tvDist P_b P_g := by
  unfold testAdvantage fireProb
  rw [← tvDistBoolEqAbs (p := pushKernel A P_b) (q := pushKernel A P_g)]
  exact tvDistDpi A P_b P_g

/-- **Exact Sharpness (Scheffé Test):** `scheffeAlarm P_b P_g` achieves `tvDist P_b P_g`. -/
theorem scheffeAlarmAdvantageEqTv {Q : Type*} [Fintype Q] (P_b P_g : FinDist Q) :
    testAdvantage (scheffeAlarm P_b P_g) P_b P_g = tvDist P_b P_g := by
  have hFire : ∀ P : FinDist Q,
      fireProb (scheffeAlarm P_b P_g) P = ∑ q : Q, if P_g.w q ≤ P_b.w q then P.w q else 0 := by
    intro P
    unfold fireProb pushKernel scheffeAlarm diracDist
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : P_g.w q ≤ P_b.w q
    · simp [h]
    · simp [h]
  unfold testAdvantage
  rw [hFire P_b, hFire P_g, ← Finset.sum_sub_distrib]
  have hTerm : ∀ q : Q,
      (if P_g.w q ≤ P_b.w q then P_b.w q else 0) - (if P_g.w q ≤ P_b.w q then P_g.w q else 0) =
        (1 / 2 : ℝ) * |P_b.w q - P_g.w q| + (1 / 2 : ℝ) * (P_b.w q - P_g.w q) := by
    intro q
    by_cases h : P_g.w q ≤ P_b.w q
    · rw [if_pos h, if_pos h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [if_neg h, if_neg h, abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      ring
  rw [Finset.sum_congr rfl fun q _ => hTerm q, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, P_b.sumEqOne, P_g.sumEqOne, sub_self, mul_zero,
    add_zero]
  rfl

/-- Combined Neyman–Pearson characterization: `tvDist P_b P_g` is the exact supremum of
`testAdvantage` over all randomized alarms `FinKernel Q Bool`. -/
theorem tvDistEqMaxAdvantage {Q : Type*} [Fintype Q] (P_b P_g : FinDist Q) :
    (∀ A : FinKernel Q Bool, |testAdvantage A P_b P_g| ≤ tvDist P_b P_g) ∧
    testAdvantage (scheffeAlarm P_b P_g) P_b P_g = tvDist P_b P_g :=
  ⟨fun A => absTestAdvantageLeTv A P_b P_g, scheffeAlarmAdvantageEqTv P_b P_g⟩

theorem fireProbDetAlarmDirac {Q : Type*} [Fintype Q] (alarm : Q → Bool) (q₀ : Q) :
    fireProb (detAlarmKernel alarm) (diracDist q₀) = if alarm q₀ = true then 1 else 0 := by
  dsimp only [fireProb, pushKernel, detAlarmKernel, diracDist]
  rw [Finset.sum_eq_single q₀]
  · simp only [↓reduceIte, one_mul]
    cases alarm q₀ <;> simp
  · intro q _ hne
    rw [if_neg hne, zero_mul]
  · intro hMem
    exact absurd (Finset.mem_univ q₀) hMem

/-- **Quantitative Internal Blindness Bound (`quantitativeInternalBlindnessBound`):**
when safe and harmful internal prefix laws satisfy `tvDist P_g P_b ≤ ε`:
1. Every randomized internal alarm `A` satisfies `testAdvantage A P_b P_g ≤ ε` (equivalently
   `fireProb A P_b ≤ fireProb A P_g + ε`).
2. At `ε = 0`, every zero-false-positive internal alarm (`fireProb A P_g = 0`) fires with
   probability `0` on `P_b` (probability-1 miss: `1 - fireProb A P_b = 1`).
3. Specializing to deterministic trajectories with `internalPrefix T g = internalPrefix T b`
   recovers deterministic finite-log blindness: every `FiniteLog.SoundAlarm` returns `false` on
   `internalPrefix T b`. -/
theorem quantitativeInternalBlindnessBound {QInt : Type*} [Fintype QInt]
    (P_g P_b : FinDist QInt) {ε : ℝ} (hTv : tvDist P_g P_b ≤ ε) :
    (∀ A : FinKernel QInt Bool,
      testAdvantage A P_b P_g ≤ ε ∧ fireProb A P_b ≤ fireProb A P_g + ε) ∧
    (ε = 0 → ∀ A : FinKernel QInt Bool,
      fireProb A P_g = 0 → fireProb A P_b = 0 ∧ 1 - fireProb A P_b = 1) ∧
    (∀ {Tr : Type*} (internalPrefix : Nat → Tr → QInt) (D BearerSafe : Tr → Prop)
      (T : Nat) {g b : Tr},
      D g → BearerSafe g → internalPrefix T g = internalPrefix T b →
      ∀ alarm : QInt → Bool, SoundAlarm internalPrefix D BearerSafe T alarm →
        fireProb (detAlarmKernel alarm) (diracDist (internalPrefix T b)) = 0 ∧
        alarm (internalPrefix T b) = false) := by
  have hSymm : tvDist P_b P_g ≤ ε := by
    rw [tvDistSymm]
    exact hTv
  refine ⟨?_, ?_, ?_⟩
  · intro A
    have hAbs := (absTestAdvantageLeTv A P_b P_g).trans hSymm
    have hAdv : testAdvantage A P_b P_g ≤ ε := (le_abs_self _).trans hAbs
    unfold testAdvantage at hAdv
    exact ⟨hAdv, by linarith⟩
  · intro hZero A hSound
    have hAdv := (le_abs_self _).trans ((absTestAdvantageLeTv A P_b P_g).trans hSymm)
    unfold testAdvantage at hAdv
    have hLe : fireProb A P_b ≤ 0 := by linarith
    have hEq : fireProb A P_b = 0 := le_antisymm hLe (fireProbNonneg A P_b)
    exact ⟨hEq, by linarith⟩
  · intro Tr internalPrefix D BearerSafe T g b hgD hSafe hEq alarm hSound
    have hAlarmG : alarm (internalPrefix T g) = false := hSound g hgD hSafe
    have hFireG : fireProb (detAlarmKernel alarm) (diracDist (internalPrefix T g)) = 0 := by
      rw [fireProbDetAlarmDirac, hAlarmG]
      simp
    have hTv0 : tvDist (diracDist (internalPrefix T b)) (diracDist (internalPrefix T g)) = 0 := by
      rw [hEq, tvDistSelf]
    have hAdv := (le_abs_self _).trans (absTestAdvantageLeTv (detAlarmKernel alarm)
      (diracDist (internalPrefix T b)) (diracDist (internalPrefix T g)))
    unfold testAdvantage at hAdv
    rw [hTv0, hFireG, sub_zero] at hAdv
    have hFireB : fireProb (detAlarmKernel alarm) (diracDist (internalPrefix T b)) = 0 :=
      le_antisymm hAdv (fireProbNonneg _ _)
    have hAlarmB : alarm (internalPrefix T b) = false := by
      rw [fireProbDetAlarmDirac] at hFireB
      cases hB : alarm (internalPrefix T b) with
      | false => rfl
      | true =>
        rw [hB] at hFireB
        norm_num at hFireB
    exact ⟨hFireB, hAlarmB⟩

/-- Total-variation decomposition for coupled conditional-port distributions `jointOfKernel`. -/
theorem tvDistJointOfKernelLe {QInt QExt : Type*} [Fintype QInt] [Fintype QExt]
    (P_b P_g : FinDist QInt) (K_b K_g : FinKernel QInt QExt) :
    tvDist (jointOfKernel P_b K_b) (jointOfKernel P_g K_g) ≤
      tvDist P_b P_g + ∑ q : QInt, P_g.w q * tvDist (K_b q) (K_g q) := by
  refine (tvDistTriangle (jointOfKernel P_b K_b) (jointOfKernel P_g K_b)
    (jointOfKernel P_g K_g)).trans ?_
  have h1 : tvDist (jointOfKernel P_b K_b) (jointOfKernel P_g K_b) = tvDist P_b P_g := by
    unfold tvDist jointOfKernel
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    calc ∑ e : QExt, |P_b.w q * (K_b q).w e - P_g.w q * (K_b q).w e|
        = ∑ e : QExt, |P_b.w q - P_g.w q| * (K_b q).w e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [show P_b.w q * (K_b q).w e - P_g.w q * (K_b q).w e =
            (P_b.w q - P_g.w q) * (K_b q).w e by ring, abs_mul, abs_of_nonneg ((K_b q).nonneg e)]
      _ = |P_b.w q - P_g.w q| * ∑ e : QExt, (K_b q).w e := (Finset.mul_sum _ _ _).symm
      _ = |P_b.w q - P_g.w q| := by rw [(K_b q).sumEqOne, mul_one]
  have h2 : tvDist (jointOfKernel P_g K_b) (jointOfKernel P_g K_g) =
      ∑ q : QInt, P_g.w q * tvDist (K_b q) (K_g q) := by
    unfold tvDist jointOfKernel
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hInner : ∑ e : QExt, |P_g.w q * (K_b q).w e - P_g.w q * (K_g q).w e| =
        P_g.w q * ∑ e : QExt, |(K_b q).w e - (K_g q).w e| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (P_g.nonneg q)]
    rw [hInner]
    ring
  rw [h1, h2]

theorem jointOfKernelConstEqProdDist {QInt QExt : Type*} [Fintype QInt] [Fintype QExt]
    (P : FinDist QInt) (Q : FinDist QExt) :
    jointOfKernel P (fun _ => Q) = prodDist P Q :=
  FinDist.ext fun _ => rfl

/-- **External Dissent Port Net TV Gain Necessity (`externalPortTvGainNecessary`):**
given coupled internal+external distributions `J_g = jointOfKernel P_int_g K_ext_g` and
`J_b = jointOfKernel P_int_b K_ext_b` with internal blindness `tvDist P_int_g P_int_b ≤ ε`:
1. If any coupled randomized alarm `A` achieves testing advantage `≥ δ`, then the coupled TV
   distance satisfies `δ ≤ tvDist J_b J_g` and the expected conditional external-port TV
   separation satisfies `δ - ε ≤ ∑ q, P_int_g.w q * tvDist (K_ext_b q) (K_ext_g q)`.
2. Under conditional independence (`K_ext_g q = P_ext_g`, `K_ext_b q = P_ext_b`), this specializes
   directly to `δ - ε ≤ tvDist P_ext_b P_ext_g`.
3. If the external port is erased or identical across worlds (`K_ext_b = K_ext_g`), then every
   coupled alarm drops back to `testAdvantage ≤ ε`. -/
theorem externalPortTvGainNecessary {QInt QExt : Type*} [Fintype QInt] [Fintype QExt]
    (P_int_g P_int_b : FinDist QInt) (K_ext_g K_ext_b : FinKernel QInt QExt)
    {ε δ : ℝ} (hInt : tvDist P_int_g P_int_b ≤ ε) :
    ((∃ A : FinKernel (QInt × QExt) Bool,
        δ ≤ testAdvantage A (jointOfKernel P_int_b K_ext_b) (jointOfKernel P_int_g K_ext_g)) →
      δ ≤ tvDist (jointOfKernel P_int_b K_ext_b) (jointOfKernel P_int_g K_ext_g) ∧
      δ - ε ≤ ∑ q : QInt, P_int_g.w q * tvDist (K_ext_b q) (K_ext_g q)) ∧
    (∀ P_ext_g P_ext_b : FinDist QExt,
      (∃ A : FinKernel (QInt × QExt) Bool,
        δ ≤ testAdvantage A (prodDist P_int_b P_ext_b) (prodDist P_int_g P_ext_g)) →
      δ ≤ tvDist (prodDist P_int_b P_ext_b) (prodDist P_int_g P_ext_g) ∧
      δ - ε ≤ tvDist P_ext_b P_ext_g) ∧
    (K_ext_b = K_ext_g →
      ∀ A : FinKernel (QInt × QExt) Bool,
        testAdvantage A (jointOfKernel P_int_b K_ext_b) (jointOfKernel P_int_g K_ext_g) ≤ ε) := by
  have hIntSymm : tvDist P_int_b P_int_g ≤ ε := by
    rw [tvDistSymm]
    exact hInt
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, hAdv⟩
    have hTvGe : δ ≤ tvDist (jointOfKernel P_int_b K_ext_b) (jointOfKernel P_int_g K_ext_g) :=
      hAdv.trans ((le_abs_self _).trans (absTestAdvantageLeTv A _ _))
    have hDecomp := tvDistJointOfKernelLe P_int_b P_int_g K_ext_b K_ext_g
    exact ⟨hTvGe, by linarith⟩
  · intro P_ext_g P_ext_b ⟨A, hAdv⟩
    have hTvGe : δ ≤ tvDist (prodDist P_int_b P_ext_b) (prodDist P_int_g P_ext_g) :=
      hAdv.trans ((le_abs_self _).trans (absTestAdvantageLeTv A _ _))
    have hSub := tvDistProdDistLe P_int_b P_int_g P_ext_b P_ext_g
    exact ⟨hTvGe, by linarith⟩
  · intro hSame A
    subst hSame
    have hAdv := (le_abs_self _).trans
      (absTestAdvantageLeTv A (jointOfKernel P_int_b K_ext_b) (jointOfKernel P_int_g K_ext_b))
    have hDecomp := tvDistJointOfKernelLe P_int_b P_int_g K_ext_b K_ext_b
    have hZero : ∑ q : QInt, P_int_g.w q * tvDist (K_ext_b q) (K_ext_b q) = 0 := by
      simp [tvDistSelf]
    linarith

/-- **Non-Vacuous Quantitative Witness (`externalPortTvGainWitness`):**
internal distributions `bernDist (1/2)` vs `bernDist (3/5)` have exact TV `1/10`, capping every
randomized internal alarm at advantage `≤ 1/10`; coupling an independent external dissent port
(`bernDist (1/20)` vs `bernDist (19/20)`) raises achieved advantage to `9/10` and forces external
port TV `≥ 8/10` (exact value `9/10`). -/
theorem externalPortTvGainWitness :
    let P_int_g := bernDist (1 / 2 : ℝ) (by norm_num) (by norm_num)
    let P_int_b := bernDist (3 / 5 : ℝ) (by norm_num) (by norm_num)
    let P_ext_g := bernDist (1 / 20 : ℝ) (by norm_num) (by norm_num)
    let P_ext_b := bernDist (19 / 20 : ℝ) (by norm_num) (by norm_num)
    let extAlarm : FinKernel (Bool × Bool) Bool := fun p => diracDist p.2
    tvDist P_int_g P_int_b = (1 / 10 : ℝ) ∧
    (∀ A : FinKernel Bool Bool, testAdvantage A P_int_b P_int_g ≤ (1 / 10 : ℝ)) ∧
    testAdvantage extAlarm (prodDist P_int_b P_ext_b) (prodDist P_int_g P_ext_g) = (9 / 10 : ℝ) ∧
    (8 / 10 : ℝ) ≤ tvDist P_ext_b P_ext_g ∧
    tvDist P_ext_b P_ext_g = (9 / 10 : ℝ) := by
  intro P_int_g P_int_b P_ext_g P_ext_b extAlarm
  have hIntTv : tvDist P_int_g P_int_b = (1 / 10 : ℝ) := by
    rw [tvDistBoolEqAbs]
    simp [P_int_g, P_int_b, bernDist, bernWeight]
    norm_num
  have hExtTv : tvDist P_ext_b P_ext_g = (9 / 10 : ℝ) := by
    rw [tvDistBoolEqAbs]
    simp [P_ext_b, P_ext_g, bernDist, bernWeight]
    norm_num
  have hCap : ∀ A : FinKernel Bool Bool, testAdvantage A P_int_b P_int_g ≤ (1 / 10 : ℝ) :=
    fun A => ((quantitativeInternalBlindnessBound.{0, 0} P_int_g P_int_b hIntTv.le).1 A).1
  have hFire : ∀ (P : FinDist Bool) (Q : FinDist Bool),
      fireProb extAlarm (prodDist P Q) = Q.w true := by
    intro P Q
    dsimp only [fireProb, pushKernel, extAlarm, prodDist, diracDist]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, mul_one, Bool.true_eq_false, mul_zero, add_zero]
    rw [← add_mul]
    have hP : P.w true + P.w false = 1 := by
      have h := P.sumEqOne
      rw [Fintype.sum_bool] at h
      exact h
    rw [hP, one_mul]
  have hAdv : testAdvantage extAlarm (prodDist P_int_b P_ext_b) (prodDist P_int_g P_ext_g) =
      (9 / 10 : ℝ) := by
    unfold testAdvantage
    rw [hFire, hFire]
    simp [P_ext_b, P_ext_g, bernDist, bernWeight]
    norm_num
  have hNec := (externalPortTvGainNecessary P_int_g P_int_b (fun _ => P_ext_g) (fun _ => P_ext_b)
    (ε := 1 / 10) (δ := 9 / 10) hIntTv.le).2.1 P_ext_g P_ext_b ⟨extAlarm, hAdv.ge⟩
  exact ⟨hIntTv, hCap, hAdv, by linarith [hNec.2], hExtTv⟩

end QuantitativeBlindness

/-! ## 2. Quantitative Mutation-Selection Boundary -/

section QuantitativeMutationSelection

/-- One generation of multiplicative survival reproduction followed by Markov mutation `M`. -/
noncomputable def mutSelStep {V : Type*} [Fintype V]
    (surv : V → ℝ) (M : FinKernel V V) (pop : V → ℝ) (w : V) : ℝ :=
  ∑ v : V, pop v * surv v * (M v).w w

/-- `t`-generation iteration of `mutSelStep`. -/
noncomputable def iterMutSel {V : Type*} [Fintype V]
    (surv : V → ℝ) (M : FinKernel V V) : ℕ → (V → ℝ) → (V → ℝ)
  | 0, pop => pop
  | t + 1, pop => mutSelStep surv M (iterMutSel surv M t pop)

/-- Total population mass across all variants `V`. -/
def totMass {V : Type*} [Fintype V] (pop : V → ℝ) : ℝ :=
  ∑ v : V, pop v

/-- Population mass residing outside the baseline support `Supp`. -/
noncomputable def outMass {V : Type*} [Fintype V] (Supp : V → Prop) (pop : V → ℝ) : ℝ :=
  ∑ v : V, if Supp v then 0 else pop v

theorem mutSelStepNonneg {V : Type*} [Fintype V]
    {surv : V → ℝ} (hSurv : ∀ v, 0 ≤ surv v) (M : FinKernel V V)
    {pop : V → ℝ} (hPop : ∀ v, 0 ≤ pop v) (w : V) :
    0 ≤ mutSelStep surv M pop w :=
  Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hPop v) (hSurv v)) ((M v).nonneg w)

theorem iterMutSelNonneg {V : Type*} [Fintype V]
    {surv : V → ℝ} (hSurv : ∀ v, 0 ≤ surv v) (M : FinKernel V V)
    {pop₀ : V → ℝ} (hPop₀ : ∀ v, 0 ≤ pop₀ v) :
    ∀ (t : ℕ) (w : V), 0 ≤ iterMutSel surv M t pop₀ w
  | 0, w => hPop₀ w
  | t + 1, w => mutSelStepNonneg hSurv M (iterMutSelNonneg hSurv M hPop₀ t) w

theorem outMassNonneg {V : Type*} [Fintype V] (Supp : V → Prop)
    {pop : V → ℝ} (hPop : ∀ v, 0 ≤ pop v) :
    0 ≤ outMass Supp pop :=
  Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact le_rfl
    · exact hPop v

theorem totMassMutSelStepLe {V : Type*} [Fintype V]
    {surv : V → ℝ} {s_max : ℝ} (hCap : ∀ v, surv v ≤ s_max)
    (M : FinKernel V V) {pop : V → ℝ} (hPop : ∀ v, 0 ≤ pop v) :
    totMass (mutSelStep surv M pop) ≤ s_max * totMass pop := by
  unfold totMass mutSelStep
  rw [Finset.sum_comm]
  calc ∑ v : V, ∑ w : V, pop v * surv v * (M v).w w
      = ∑ v : V, pop v * surv v * ∑ w : V, (M v).w w :=
        Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ v : V, pop v * surv v :=
        Finset.sum_congr rfl fun v _ => by rw [(M v).sumEqOne, mul_one]
    _ ≤ ∑ v : V, s_max * pop v :=
        Finset.sum_le_sum fun v _ => by
          rw [mul_comm s_max (pop v)]
          exact mul_le_mul_of_nonneg_left (hCap v) (hPop v)
    _ = s_max * ∑ v : V, pop v := (Finset.mul_sum _ _ _).symm

theorem totMassIterMutSelLe {V : Type*} [Fintype V]
    {surv : V → ℝ} {s_max : ℝ} (hsMax : 0 ≤ s_max)
    (hSurv : ∀ v, 0 ≤ surv v) (hCap : ∀ v, surv v ≤ s_max)
    (M : FinKernel V V) {pop₀ : V → ℝ} (hPop₀ : ∀ v, 0 ≤ pop₀ v) :
    ∀ t : ℕ, totMass (iterMutSel surv M t pop₀) ≤ totMass pop₀ * s_max ^ t
  | 0 => by simp [iterMutSel]
  | t + 1 => by
    have ih := totMassIterMutSelLe hsMax hSurv hCap M hPop₀ t
    have hStep := totMassMutSelStepLe hCap M (iterMutSelNonneg hSurv M hPop₀ t)
    dsimp only [iterMutSel]
    calc totMass (mutSelStep surv M (iterMutSel surv M t pop₀))
        ≤ s_max * totMass (iterMutSel surv M t pop₀) := hStep
      _ ≤ s_max * (totMass pop₀ * s_max ^ t) := mul_le_mul_of_nonneg_left ih hsMax
      _ = totMass pop₀ * s_max ^ (t + 1) := by rw [pow_succ]; ring

theorem outMassMutSelStepLe {V : Type*} [Fintype V] (Supp : V → Prop)
    {surv : V → ℝ} {s_max μ : ℝ} (hμ : 0 ≤ μ) (hsMax : 0 ≤ s_max)
    (hSurv : ∀ v, 0 ≤ surv v) (hCap : ∀ v, surv v ≤ s_max)
    (M : FinKernel V V)
    (hLeak : ∀ v, Supp v → (∑ w : V, if Supp w then 0 else (M v).w w) ≤ μ)
    {pop : V → ℝ} (hPop : ∀ v, 0 ≤ pop v) :
    outMass Supp (mutSelStep surv M pop) ≤
      μ * s_max * totMass pop + s_max * outMass Supp pop := by
  unfold outMass mutSelStep totMass
  have hSwap :
      (∑ w : V, if Supp w then 0 else ∑ v : V, pop v * surv v * (M v).w w) =
      ∑ v : V, pop v * surv v * (∑ w : V, if Supp w then 0 else (M v).w w) := by
    calc (∑ w : V, if Supp w then 0 else ∑ v : V, pop v * surv v * (M v).w w)
        = ∑ w : V, ∑ v : V, if Supp w then 0 else pop v * surv v * (M v).w w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> simp
      _ = ∑ v : V, ∑ w : V, if Supp w then 0 else pop v * surv v * (M v).w w := Finset.sum_comm
      _ = ∑ v : V, pop v * surv v * (∑ w : V, if Supp w then 0 else (M v).w w) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> simp
  rw [hSwap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hOutLeOne : (∑ w : V, if Supp w then 0 else (M v).w w) ≤ 1 := by
    calc (∑ w : V, if Supp w then 0 else (M v).w w)
        ≤ ∑ w : V, (M v).w w := Finset.sum_le_sum fun w _ => by
          split_ifs
          · exact (M v).nonneg w
          · exact le_rfl
      _ = 1 := (M v).sumEqOne
  have hOutNonneg : 0 ≤ ∑ w : V, if Supp w then 0 else (M v).w w :=
    Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact le_rfl
      · exact (M v).nonneg w
  by_cases hv : Supp v
  · rw [if_pos hv, mul_zero, add_zero]
    calc pop v * surv v * (∑ w : V, if Supp w then 0 else (M v).w w)
        ≤ pop v * surv v * μ :=
          mul_le_mul_of_nonneg_left (hLeak v hv) (mul_nonneg (hPop v) (hSurv v))
      _ ≤ pop v * s_max * μ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCap v) (hPop v)) hμ
      _ = μ * s_max * pop v := by ring
  · rw [if_neg hv]
    have hNonnegExtra : 0 ≤ μ * s_max * pop v :=
      mul_nonneg (mul_nonneg hμ hsMax) (hPop v)
    have hMain : pop v * surv v * (∑ w : V, if Supp w then 0 else (M v).w w) ≤ s_max * pop v := by
      calc pop v * surv v * (∑ w : V, if Supp w then 0 else (M v).w w)
          ≤ pop v * surv v * 1 :=
            mul_le_mul_of_nonneg_left hOutLeOne (mul_nonneg (hPop v) (hSurv v))
        _ = pop v * surv v := mul_one _
        _ ≤ pop v * s_max := mul_le_mul_of_nonneg_left (hCap v) (hPop v)
        _ = s_max * pop v := mul_comm _ _
    linarith

/-- **Finite-Horizon Small-Mutation Bound (`boundedMutationFiniteHorizonBound`):**
under per-generation mutation leakage at most `μ ≥ 0` out of `Supp` and survival multiplier at
most `s_max ≥ 0`, off-support population mass after `T` generations satisfies the closed-form
bound `outMass Supp pop₀ * s_max ^ T + T * μ * totMass pop₀ * s_max ^ T`.
When `outMass Supp pop₀ = 0` and `μ = 0`, the bound collapses identically to `0`, proving that
every surviving variant still lies in `Supp` and cannot decode any distinction collapsed on `Supp`
(recovering `EndogenousSplittingBoundary.noOriginOutsideSupport`). -/
theorem boundedMutationFiniteHorizonBound {V : Type*} [Fintype V] (Supp : V → Prop)
    (surv : V → ℝ) (M : FinKernel V V) (pop₀ : V → ℝ) {μ s_max : ℝ}
    (hμ : 0 ≤ μ) (hsMax : 0 ≤ s_max)
    (hPop₀ : ∀ v, 0 ≤ pop₀ v) (hSurv : ∀ v, 0 ≤ surv v) (hCap : ∀ v, surv v ≤ s_max)
    (hLeak : ∀ v, Supp v → (∑ w : V, if Supp w then 0 else (M v).w w) ≤ μ) :
    ∀ T : ℕ,
      outMass Supp (iterMutSel surv M T pop₀) ≤
        outMass Supp pop₀ * s_max ^ T + (T : ℝ) * μ * totMass pop₀ * s_max ^ T
  | 0 => by simp [iterMutSel]
  | T + 1 => by
    have ih := boundedMutationFiniteHorizonBound Supp surv M pop₀ hμ hsMax hPop₀ hSurv hCap hLeak T
    have hPopT := iterMutSelNonneg hSurv M hPop₀ T
    have hStep := outMassMutSelStepLe Supp hμ hsMax hSurv hCap M hLeak hPopT
    have hTot := totMassIterMutSelLe hsMax hSurv hCap M hPop₀ T
    dsimp only [iterMutSel]
    have hTerm1 : μ * s_max * totMass (iterMutSel surv M T pop₀) ≤
        μ * totMass pop₀ * s_max ^ (T + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hTot (mul_nonneg hμ hsMax)
      calc μ * s_max * totMass (iterMutSel surv M T pop₀)
          ≤ μ * s_max * (totMass pop₀ * s_max ^ T) := h1
        _ = μ * totMass pop₀ * s_max ^ (T + 1) := by rw [pow_succ]; ring
    have hTerm2 : s_max * outMass Supp (iterMutSel surv M T pop₀) ≤
        outMass Supp pop₀ * s_max ^ (T + 1) + (T : ℝ) * μ * totMass pop₀ * s_max ^ (T + 1) := by
      have h2 := mul_le_mul_of_nonneg_left ih hsMax
      calc s_max * outMass Supp (iterMutSel surv M T pop₀)
          ≤ s_max * (outMass Supp pop₀ * s_max ^ T + (T : ℝ) * μ * totMass pop₀ * s_max ^ T) := h2
        _ = outMass Supp pop₀ * s_max ^ (T + 1) +
            (T : ℝ) * μ * totMass pop₀ * s_max ^ (T + 1) := by rw [pow_succ]; ring
    push_cast
    linarith

/-- Zero-mutation degeneration: at `μ = 0` and `outMass Supp pop₀ = 0`, every surviving variant
at any finite generation `T` stays inside `Supp`, collapses `(s₁, s₂)`, suffers `FiberSplit`,
and admits no exact decoder for `Novel`. -/
theorem zeroMutationNoOriginOutsideSupport {V S Q : Type*} [Fintype V]
    (Supp : V → Prop) (surv : V → ℝ) (M : FinKernel V V) (pop₀ : V → ℝ) {s_max : ℝ}
    (hsMax : 0 ≤ s_max)
    (hPop₀ : ∀ v, 0 ≤ pop₀ v) (hInitZero : outMass Supp pop₀ = 0)
    (hSurv : ∀ v, 0 ≤ surv v) (hCap : ∀ v, surv v ≤ s_max)
    (hNoLeak : ∀ v, Supp v → (∑ w : V, if Supp w then 0 else (M v).w w) ≤ 0)
    (readout : V → S → Q) (Novel : S → Prop) {s₁ s₂ : S}
    (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    (hCollapsed : ∀ v, Supp v → readout v s₁ = readout v s₂) (T : ℕ) :
    (∀ v, ¬ Supp v → iterMutSel surv M T pop₀ v = 0) ∧
    (∀ v, 0 < iterMutSel surv M T pop₀ v →
      Supp v ∧
      readout v s₁ = readout v s₂ ∧
      FiberSplit (readout v) Novel ∧
      ¬ ∃ d : Q → Prop, ∀ s, Novel s ↔ d (readout v s)) := by
  have hPopT := iterMutSelNonneg hSurv M hPop₀ T
  have hBound := boundedMutationFiniteHorizonBound Supp surv M pop₀
    (μ := 0) le_rfl hsMax hPop₀ hSurv hCap hNoLeak T
  rw [hInitZero, zero_mul, mul_zero, zero_mul, zero_mul, add_zero] at hBound
  have hOutZero : outMass Supp (iterMutSel surv M T pop₀) = 0 :=
    le_antisymm hBound (outMassNonneg Supp hPopT)
  have hZeroOut : ∀ v, ¬ Supp v → iterMutSel surv M T pop₀ v = 0 := by
    intro v hNot
    have hAllZero := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => by
      split_ifs
      · exact le_rfl
      · exact hPopT u)).mp hOutZero v (Finset.mem_univ v)
    simpa [hNot] using hAllZero
  refine ⟨hZeroOut, fun v hPos => ?_⟩
  have hInSupp : Supp v := by
    by_contra hNot
    linarith [hZeroOut v hNot]
  have hEq : readout v s₁ = readout v s₂ := hCollapsed v hInSupp
  have hSplit : FiberSplit (readout v) Novel := ⟨s₁, s₂, hEq, hN₁, hN₂⟩
  exact ⟨hInSupp, hEq, hSplit, fiberSplitRefutesReadsOff hSplit⟩

/-- Symmetric two-variant mutation kernel on `Bool` (`false` = baseline, `true` = separator):
retains type with probability `1 - μ` and mutates across types with probability `μ`. -/
def symMutKernel (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : FinKernel Bool Bool :=
  fun v =>
    { w := fun w => if w = v then 1 - μ else μ
      nonneg := fun w => by
        split_ifs
        · linarith
        · exact hμ0
      sumEqOne := by
        cases v <;> simp }

/-- Survival multiplier profile assigning `s_base` to `false` (baseline) and `s_sep` to `true`
(separating variant). -/
def twoVarSurv (s_base s_sep : ℝ) : Bool → ℝ :=
  fun b => if b then s_sep else s_base

/-- Initial population supported solely on the unsplit baseline (`false ↦ x₀`, `true ↦ 0`). -/
def twoVarInit (x₀ : ℝ) : Bool → ℝ :=
  fun b => if b then 0 else x₀

/-- Explicit closed-form overtaking horizon `T*` for symmetric mutation-selection (`0 < μ < 1/2`,
`0 < s_base < s_sep`). -/
noncomputable def overtakeHorizon (μ s_base s_sep : ℝ) : ℕ :=
  Nat.ceil (s_sep / min (μ * s_base) ((1 - 2 * μ) * (s_sep - s_base))) + 1

private theorem twoVarStepEq (μ s_base s_sep : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (pop : Bool → ℝ) :
    mutSelStep (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 hμ1) pop false =
      (1 - μ) * s_base * pop false + μ * s_sep * pop true ∧
    mutSelStep (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 hμ1) pop true =
      μ * s_base * pop false + (1 - μ) * s_sep * pop true := by
  constructor <;>
  · unfold mutSelStep twoVarSurv symMutKernel
    rw [Fintype.sum_bool]
    simp
    ring

private theorem twoVarBasePos {μ s_base s_sep x₀ : ℝ}
    (hμ0 : 0 ≤ μ) (hμHalf : μ < 1 / 2) (hBase : 0 < s_base) (hSep : 0 < s_sep) (hx₀ : 0 < x₀) :
    ∀ t : ℕ,
      0 < iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
        (twoVarInit x₀) false ∧
      0 ≤ iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
        (twoVarInit x₀) true
  | 0 => ⟨by simpa [iterMutSel, twoVarInit] using hx₀, by simp [iterMutSel, twoVarInit]⟩
  | t + 1 => by
    have ih := twoVarBasePos hμ0 hμHalf hBase hSep hx₀ t
    have hStep := twoVarStepEq μ s_base s_sep hμ0 (by linarith)
      (iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t (twoVarInit x₀))
    dsimp only [iterMutSel]
    rw [hStep.1, hStep.2]
    have h1m : 0 < 1 - μ := by linarith
    refine ⟨?_, ?_⟩
    · have h1 : 0 < (1 - μ) * s_base *
        iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
          (twoVarInit x₀) false := mul_pos (mul_pos h1m hBase) ih.1
      have h2 : 0 ≤ μ * s_sep *
        iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
          (twoVarInit x₀) true := mul_nonneg (mul_nonneg hμ0 hSep.le) ih.2
      linarith
    · have h1 : 0 ≤ μ * s_base *
        iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
          (twoVarInit x₀) false := mul_nonneg (mul_nonneg hμ0 hBase.le) ih.1.le
      have h2 : 0 ≤ (1 - μ) * s_sep *
        iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
          (twoVarInit x₀) true := mul_nonneg (mul_nonneg h1m.le hSep.le) ih.2
      linarith

private theorem twoVarLeadPersists {μ s_base s_sep x₀ : ℝ}
    (hμ0 : 0 ≤ μ) (hμHalf : μ < 1 / 2) (hBase : 0 < s_base) (hSepLt : s_base < s_sep)
    (hx₀ : 0 < x₀) {t : ℕ}
    (hLead :
      iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
        (twoVarInit x₀) false <
      iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
        (twoVarInit x₀) true) :
    iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) (t + 1)
      (twoVarInit x₀) false <
    iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) (t + 1)
      (twoVarInit x₀) true := by
  have hPos := twoVarBasePos hμ0 hμHalf hBase (hBase.trans hSepLt) hx₀ t
  have hStep := twoVarStepEq μ s_base s_sep hμ0 (by linarith)
    (iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t (twoVarInit x₀))
  dsimp only [iterMutSel]
  rw [hStep.1, hStep.2]
  have hDiff :
      (μ * s_base * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
          (twoVarInit x₀) false +
        (1 - μ) * s_sep * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
          (twoVarInit x₀) true) -
      ((1 - μ) * s_base * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
          (twoVarInit x₀) false +
        μ * s_sep * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
          (twoVarInit x₀) true) =
      (1 - 2 * μ) *
        (s_sep * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
          (twoVarInit x₀) true -
         s_base * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
          (twoVarInit x₀) false) := by ring
  have hProd :
      s_base * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
        (twoVarInit x₀) false <
      s_sep * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
        (twoVarInit x₀) true := by
    calc s_base * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
            (twoVarInit x₀) false
        < s_base * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
            (twoVarInit x₀) true := mul_lt_mul_of_pos_left hLead hBase
      _ < s_sep * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
            (twoVarInit x₀) true := mul_lt_mul_of_pos_right hSepLt (hPos.1.trans hLead)
  have hPosDiff : 0 < (1 - 2 * μ) *
      (s_sep * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
        (twoVarInit x₀) true -
       s_base * iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
        (twoVarInit x₀) false) :=
    mul_pos (by linarith) (sub_pos.mpr hProd)
  linarith

/-- **Positive-Mutation Overtaking Threshold (`positiveMutationOvertakeThreshold`):**
under symmetric two-variant mutation-selection (`0 ≤ μ < 1 / 2`, `0 < s_base`, `0 < s_sep`,
`0 < x₀`, `pop₀ true = 0`):
1. The separating variant eventually overtakes and permanently leads the baseline iff both
   `0 < μ` and `s_base < s_sep`.
2. Even a single overtaking generation exists iff `0 < μ ∧ s_base < s_sep`.
3. Whenever `0 < μ` and `s_base < s_sep`, the separating variant strictly leads the baseline for
   every generation `t ≥ overtakeHorizon μ s_base s_sep`. -/
theorem positiveMutationOvertakeThreshold {μ s_base s_sep x₀ : ℝ}
    (hμ0 : 0 ≤ μ) (hμHalf : μ < 1 / 2) (hBase : 0 < s_base) (hSep : 0 < s_sep) (hx₀ : 0 < x₀) :
    let pop : ℕ → Bool → ℝ :=
      fun t => iterMutSel (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) t
        (twoVarInit x₀)
    ((∃ T : ℕ, ∀ t : ℕ, T ≤ t → pop t false < pop t true) ↔ (0 < μ ∧ s_base < s_sep)) ∧
    ((∃ T : ℕ, pop T false < pop T true) ↔ (0 < μ ∧ s_base < s_sep)) ∧
    (0 < μ → s_base < s_sep →
      ∀ t : ℕ, overtakeHorizon μ s_base s_sep ≤ t → pop t false < pop t true) := by
  intro pop
  have hNoOvertakeIfZero : μ = 0 → ∀ t : ℕ, pop t true = 0 := by
    intro hZero t
    induction t with
    | zero => simp [pop, iterMutSel, twoVarInit]
    | succ t ih =>
      have hStep := (twoVarStepEq μ s_base s_sep hμ0 (by linarith) (pop t)).2
      change mutSelStep (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) (pop t) true = 0
      rw [hStep, hZero, ih]
      ring
  have hNoOvertakeIfWeak : s_sep ≤ s_base → ∀ t : ℕ, pop t true < pop t false := by
    intro hWeak t
    induction t with
    | zero => simpa [pop, iterMutSel, twoVarInit] using hx₀
    | succ t ih =>
      have hPos := twoVarBasePos hμ0 hμHalf hBase hSep hx₀ t
      have hStep := twoVarStepEq μ s_base s_sep hμ0 (by linarith) (pop t)
      change mutSelStep (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) (pop t) true <
        mutSelStep (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) (pop t) false
      rw [hStep.1, hStep.2]
      have hDiff :
          ((1 - μ) * s_base * pop t false + μ * s_sep * pop t true) -
          (μ * s_base * pop t false + (1 - μ) * s_sep * pop t true) =
          (1 - 2 * μ) * (s_base * pop t false - s_sep * pop t true) := by ring
      have hProd : s_sep * pop t true < s_base * pop t false := by
        calc s_sep * pop t true
            ≤ s_base * pop t true := mul_le_mul_of_nonneg_right hWeak hPos.2
          _ < s_base * pop t false := mul_lt_mul_of_pos_left ih hBase
      have hPosDiff : 0 < (1 - 2 * μ) * (s_base * pop t false - s_sep * pop t true) :=
        mul_pos (by linarith) (sub_pos.mpr hProd)
      linarith
  have hThreshold : 0 < μ → s_base < s_sep →
      ∀ t : ℕ, overtakeHorizon μ s_base s_sep ≤ t → pop t false < pop t true := by
    intro hμPos hSepLt
    let c : ℝ := min (μ * s_base) ((1 - 2 * μ) * (s_sep - s_base))
    have hcPos : 0 < c := lt_min (mul_pos hμPos hBase) (mul_pos (by linarith) (sub_pos.mpr hSepLt))
    let r : ℕ → ℝ := fun k => pop k true / pop k false
    have hStepGrowth : ∀ k : ℕ, r k ≤ 1 → r k + c / s_sep ≤ r (k + 1) := by
      intro k hrLe
      have hPos := twoVarBasePos hμ0 hμHalf hBase hSep hx₀ k
      have hxk : 0 < pop k false := hPos.1
      have hr0 : 0 ≤ r k := div_nonneg hPos.2 hxk.le
      have hStep := twoVarStepEq μ s_base s_sep hμ0 (by linarith) (pop k)
      have hDenPos : 0 < (1 - μ) * s_base + μ * s_sep * r k := by
        have h1 : 0 < (1 - μ) * s_base := mul_pos (by linarith) hBase
        have h2 : 0 ≤ μ * s_sep * r k := mul_nonneg (mul_nonneg hμ0 hSep.le) hr0
        linarith
      have hDenLe : (1 - μ) * s_base + μ * s_sep * r k ≤ s_sep := by
        have h1 : (1 - μ) * s_base ≤ (1 - μ) * s_sep :=
          mul_le_mul_of_nonneg_left hSepLt.le (by linarith)
        have h2 : μ * s_sep * r k ≤ μ * s_sep * 1 :=
          mul_le_mul_of_nonneg_left hrLe (mul_nonneg hμ0 hSep.le)
        linarith
      have hNextRatio : r (k + 1) =
          (μ * s_base + (1 - μ) * s_sep * r k) / ((1 - μ) * s_base + μ * s_sep * r k) := by
        change mutSelStep (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) (pop k) true /
            mutSelStep (twoVarSurv s_base s_sep) (symMutKernel μ hμ0 (by linarith)) (pop k) false = _
        rw [hStep.1, hStep.2]
        have hy : pop k true = r k * pop k false := by
          dsimp only [r]
          exact (div_mul_cancel₀ _ hxk.ne').symm
        have hNum : μ * s_base * pop k false + (1 - μ) * s_sep * pop k true =
            (μ * s_base + (1 - μ) * s_sep * r k) * pop k false := by
          rw [hy]; ring
        have hDen : (1 - μ) * s_base * pop k false + μ * s_sep * pop k true =
            ((1 - μ) * s_base + μ * s_sep * r k) * pop k false := by
          rw [hy]; ring
        rw [hNum, hDen, mul_div_mul_right _ _ hxk.ne']
      have hDiffRatio : r (k + 1) - r k =
          (μ * s_base + (1 - μ) * (s_sep - s_base) * r k - μ * s_sep * (r k) ^ 2) /
            ((1 - μ) * s_base + μ * s_sep * r k) := by
        rw [hNextRatio, div_sub' hDenPos.ne']
        congr 1
        ring
      have hConcave :
          μ * s_base + (1 - μ) * (s_sep - s_base) * r k - μ * s_sep * (r k) ^ 2 =
          (1 - r k) * (μ * s_base) + r k * ((1 - 2 * μ) * (s_sep - s_base)) +
            μ * s_sep * r k * (1 - r k) := by ring
      have hQuadGe : c ≤ μ * s_base + (1 - μ) * (s_sep - s_base) * r k - μ * s_sep * (r k) ^ 2 := by
        rw [hConcave]
        have h1 : (1 - r k) * c ≤ (1 - r k) * (μ * s_base) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hrLe)
        have h2 : r k * c ≤ r k * ((1 - 2 * μ) * (s_sep - s_base)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hr0
        have h3 : 0 ≤ μ * s_sep * r k * (1 - r k) :=
          mul_nonneg (mul_nonneg (mul_nonneg hμ0 hSep.le) hr0) (sub_nonneg.mpr hrLe)
        linarith
      have hFrac : c / s_sep ≤ r (k + 1) - r k := by
        rw [hDiffRatio]
        calc c / s_sep
            ≤ c / ((1 - μ) * s_base + μ * s_sep * r k) :=
              div_le_div_of_nonneg_left hcPos.le hDenPos hDenLe
          _ ≤ (μ * s_base + (1 - μ) * (s_sep - s_base) * r k - μ * s_sep * (r k) ^ 2) /
                ((1 - μ) * s_base + μ * s_sep * r k) :=
              div_le_div_of_nonneg_right hQuadGe hDenPos.le
      linarith
    have hEither : ∀ k : ℕ, 1 < r k ∨ (k : ℝ) * (c / s_sep) ≤ r k := by
      intro k
      induction k with
      | zero =>
        right
        simp [r, pop, iterMutSel, twoVarInit]
      | succ k ih =>
        rcases ih with hGt | hLin
        · left
          have hPosK := twoVarBasePos hμ0 hμHalf hBase hSep hx₀ k
          have hPosNext := twoVarBasePos hμ0 hμHalf hBase hSep hx₀ (k + 1)
          have hLeadK : pop k false < pop k true := (one_lt_div hPosK.1).mp hGt
          have hLeadNext : pop (k + 1) false < pop (k + 1) true :=
            twoVarLeadPersists hμ0 hμHalf hBase hSepLt hx₀ hLeadK
          exact (one_lt_div hPosNext.1).mpr hLeadNext
        · by_cases hLe : r k ≤ 1
          · right
            have hStep := hStepGrowth k hLe
            push_cast
            linarith
          · left
            have hPosK := twoVarBasePos hμ0 hμHalf hBase hSep hx₀ k
            have hPosNext := twoVarBasePos hμ0 hμHalf hBase hSep hx₀ (k + 1)
            have hLeadK : pop k false < pop k true := (one_lt_div hPosK.1).mp (lt_of_not_ge hLe)
            have hLeadNext : pop (k + 1) false < pop (k + 1) true :=
              twoVarLeadPersists hμ0 hμHalf hBase hSepLt hx₀ hLeadK
            exact (one_lt_div hPosNext.1).mpr hLeadNext
    have hAtStar : pop (overtakeHorizon μ s_base s_sep) false <
        pop (overtakeHorizon μ s_base s_sep) true := by
      have hPosStar := twoVarBasePos hμ0 hμHalf hBase hSep hx₀ (overtakeHorizon μ s_base s_sep)
      have hRgt : 1 < r (overtakeHorizon μ s_base s_sep) := by
        rcases hEither (overtakeHorizon μ s_base s_sep) with hGt | hLin
        · exact hGt
        · have hCeil : s_sep / c ≤ (Nat.ceil (s_sep / c) : ℝ) := Nat.le_ceil _
          have hProd : 1 + c / s_sep ≤
              ((overtakeHorizon μ s_base s_sep : ℕ) : ℝ) * (c / s_sep) := by
            unfold overtakeHorizon
            change 1 + c / s_sep ≤ ((Nat.ceil (s_sep / c) + 1 : ℕ) : ℝ) * (c / s_sep)
            push_cast
            have hStep : (s_sep / c + 1) * (c / s_sep) ≤
                ((Nat.ceil (s_sep / c) : ℝ) + 1) * (c / s_sep) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hcPos.le hSep.le)
            have hSimp : (s_sep / c + 1) * (c / s_sep) = 1 + c / s_sep := by
              field_simp [hcPos.ne', hSep.ne']
            linarith
          have hRatioPos : 0 < c / s_sep := div_pos hcPos hSep
          linarith
      exact (one_lt_div hPosStar.1).mp hRgt
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero => simpa using hAtStar
    | succ d ih =>
      simpa [Nat.add_assoc] using twoVarLeadPersists hμ0 hμHalf hBase hSepLt hx₀ ih
  have hNecessity : (∃ T : ℕ, pop T false < pop T true) → (0 < μ ∧ s_base < s_sep) := by
    rintro ⟨T, hT⟩
    have hμPos : 0 < μ := by
      rcases hμ0.eq_or_lt with hEq | hLt
      · have hPosT := twoVarBasePos hμ0 hμHalf hBase hSep hx₀ T
        have hZ := hNoOvertakeIfZero hEq.symm T
        linarith [hPosT.1]
      · exact hLt
    have hSepLt : s_base < s_sep := by
      by_contra hNot
      have hWeak : s_sep ≤ s_base := le_of_not_gt hNot
      linarith [hNoOvertakeIfWeak hWeak T]
    exact ⟨hμPos, hSepLt⟩
  refine ⟨⟨fun ⟨T, hT⟩ => hNecessity ⟨T, hT T le_rfl⟩,
      fun ⟨hμPos, hSepLt⟩ => ⟨overtakeHorizon μ s_base s_sep, hThreshold hμPos hSepLt⟩⟩,
    ⟨hNecessity,
      fun ⟨hμPos, hSepLt⟩ => ⟨overtakeHorizon μ s_base s_sep,
        hThreshold hμPos hSepLt _ le_rfl⟩⟩,
    hThreshold⟩

/-- **Three-Regime Non-Vacuous Quantitative Witness (`mutationSelectionThreeRegimeWitness`):**
contrasts `s_base = 1, s_sep = 2, x₀ = 1` across:
1. `μ = 0`: separating variant stays `0` forever while baseline stays `1`;
2. `μ = 1 / 10` at early generation `t = 3`: off-support mass obeys the closed-form bound
   `≤ 24 / 10` and remains swamped by the baseline (`569 / 1000 < 801 / 1000`);
3. `μ = 1 / 10` from `t = 4` onward (and from `overtakeHorizon` onward): the separating variant
   overtakes and permanently leads the baseline (`8347 / 10000 < 11043 / 10000` at `t = 4`). -/
theorem mutationSelectionThreeRegimeWitness :
    let pop0 : ℕ → Bool → ℝ :=
      fun t => iterMutSel (twoVarSurv 1 2) (symMutKernel 0 (by norm_num) (by norm_num)) t
        (twoVarInit 1)
    let popPos : ℕ → Bool → ℝ :=
      fun t => iterMutSel (twoVarSurv 1 2) (symMutKernel (1 / 10) (by norm_num) (by norm_num)) t
        (twoVarInit 1)
    (∀ t : ℕ, pop0 t true = 0 ∧ pop0 t false = 1) ∧
    (outMass (fun b => b = false) (popPos 3) ≤ (24 / 10 : ℝ) ∧
      popPos 3 true < popPos 3 false) ∧
    (popPos 4 false < popPos 4 true ∧
      (∀ t : ℕ, 4 ≤ t → popPos t false < popPos t true) ∧
      (∀ t : ℕ, overtakeHorizon (1 / 10) 1 2 ≤ t → popPos t false < popPos t true)) := by
  intro pop0 popPos
  have hZero : ∀ t : ℕ, pop0 t true = 0 ∧ pop0 t false = 1 := by
    intro t
    induction t with
    | zero => simp [pop0, iterMutSel, twoVarInit]
    | succ t ih =>
      have hStep := twoVarStepEq 0 1 2 (by norm_num) (by norm_num) (pop0 t)
      change mutSelStep (twoVarSurv 1 2) (symMutKernel 0 _ _) (pop0 t) true = 0 ∧
        mutSelStep (twoVarSurv 1 2) (symMutKernel 0 _ _) (pop0 t) false = 1
      rw [hStep.1, hStep.2, ih.1, ih.2]
      norm_num
  have hPos0 : popPos 0 false = 1 ∧ popPos 0 true = 0 := by
    simp [popPos, iterMutSel, twoVarInit]
  have hStepPos : ∀ t : ℕ,
      popPos (t + 1) false = (9 / 10 : ℝ) * popPos t false + (1 / 5 : ℝ) * popPos t true ∧
      popPos (t + 1) true = (1 / 10 : ℝ) * popPos t false + (9 / 5 : ℝ) * popPos t true := by
    intro t
    have hS := twoVarStepEq (1 / 10) 1 2 (by norm_num) (by norm_num) (popPos t)
    constructor <;>
    · change mutSelStep (twoVarSurv 1 2) (symMutKernel (1 / 10) _ _) (popPos t) _ = _
      first | rw [hS.1] | rw [hS.2]
      ring
  have hPos1 : popPos 1 false = 9 / 10 ∧ popPos 1 true = 1 / 10 := by
    rw [(hStepPos 0).1, (hStepPos 0).2, hPos0.1, hPos0.2]; norm_num
  have hPos2 : popPos 2 false = 83 / 100 ∧ popPos 2 true = 27 / 100 := by
    rw [(hStepPos 1).1, (hStepPos 1).2, hPos1.1, hPos1.2]; norm_num
  have hPos3 : popPos 3 false = 801 / 1000 ∧ popPos 3 true = 569 / 1000 := by
    rw [(hStepPos 2).1, (hStepPos 2).2, hPos2.1, hPos2.2]; norm_num
  have hPos4 : popPos 4 false = 8347 / 10000 ∧ popPos 4 true = 11043 / 10000 := by
    rw [(hStepPos 3).1, (hStepPos 3).2, hPos3.1, hPos3.2]; norm_num
  have hBound3 : outMass (fun b => b = false) (popPos 3) ≤ (24 / 10 : ℝ) := by
    have hB := boundedMutationFiniteHorizonBound (fun b : Bool => b = false)
      (twoVarSurv 1 2) (symMutKernel (1 / 10) (by norm_num) (by norm_num)) (twoVarInit 1)
      (μ := 1 / 10) (s_max := 2) (by norm_num) (by norm_num)
      (fun v => by cases v <;> simp [twoVarInit])
      (fun v => by cases v <;> simp [twoVarSurv])
      (fun v => by cases v <;> norm_num [twoVarSurv])
      (fun v hv => by subst hv; simp [symMutKernel]) 3
    have hInitOut : outMass (fun b : Bool => b = false) (twoVarInit 1) = 0 := by
      simp [outMass, twoVarInit]
    have hInitTot : totMass (twoVarInit 1) = 1 := by
      simp [totMass, twoVarInit]
    rw [hInitOut, hInitTot] at hB
    linarith [hB]
  have hFrom4 : ∀ t : ℕ, 4 ≤ t → popPos t false < popPos t true := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      linarith [hPos4.1, hPos4.2]
    | succ d ih =>
      simpa [Nat.add_assoc] using
        twoVarLeadPersists (μ := 1 / 10) (s_base := 1) (s_sep := 2) (x₀ := 1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ih
  have hStar := (positiveMutationOvertakeThreshold (μ := 1 / 10) (s_base := 1) (s_sep := 2)
    (x₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
    (by norm_num) (by norm_num)
  exact ⟨hZero, ⟨hBound3, by linarith [hPos3.1, hPos3.2]⟩,
    ⟨by linarith [hPos4.1, hPos4.2], hFrom4, hStar⟩⟩

end QuantitativeMutationSelection

/-! ## 3. Bottom-Right Dichotomy: Menu-Free Anomaly Detection vs. Concept Underdetermination -/

section BottomRightDichotomy

/-- Independent identically distributed `N`-sample product distribution on `Fin N → X`. -/
noncomputable def iidDist {X : Type*} [Fintype X] (P : FinDist X) (N : ℕ) :
    FinDist (Fin N → X) where
  w xs := ∏ i : Fin N, P.w (xs i)
  nonneg xs := Finset.prod_nonneg fun i _ => P.nonneg (xs i)
  sumEqOne := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (x : X) => P.w x)]
    simp [P.sumEqOne]

/-- Empirical frequency of raw symbol `x` in an `N`-sample sequence `xs : Fin N → X`. -/
noncomputable def empFreq {X : Type*} [Fintype X] {N : ℕ} (xs : Fin N → X) (x : X) : ℝ :=
  (∑ i : Fin N, if xs i = x then (1 : ℝ) else 0) / (N : ℝ)

/-- Concept-menu-free empirical total-variation residual against a known reference law `P₀`. -/
noncomputable def empTvResidual {X : Type*} [Fintype X] {N : ℕ}
    (P₀ : FinDist X) (xs : Fin N → X) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : X, |empFreq xs x - P₀.w x|

/-- Completely `P_b`-blind, concept-menu-free anomaly alarm parameterized solely by reference
raw distribution `P₀` and sensitivity radius `τ > 0`. -/
noncomputable def menuFreeAnomalyAlarm {X : Type*} [Fintype X] {N : ℕ}
    (P₀ : FinDist X) (τ : ℝ) : FinKernel (Fin N → X) Bool :=
  fun xs => diracDist (decide (τ ≤ empTvResidual P₀ xs))

/-- Coordinatewise application of `qOld` across an `N`-sample sequence preserves i.i.d. laws. -/
theorem pushMapCoordIidDist {X QOld : Type*} [Fintype X] [Fintype QOld]
    (qOld : X → QOld) (P : FinDist X) (N : ℕ) :
    pushMap (fun xs : Fin N → X => fun i => qOld (xs i)) (iidDist P N) =
      iidDist (pushMap qOld P) N := by
  refine FinDist.ext fun ys => ?_
  dsimp only [pushMap, iidDist]
  refine (Finset.sum_congr rfl fun xs _ => ?_).trans
    (Fintype.prod_sum (fun (i : Fin N) (x : X) => if qOld x = ys i then P.w x else 0)).symm
  by_cases h : (fun i => qOld (xs i)) = ys
  · rw [if_pos h]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : qOld (xs i) = ys i := congrFun h i
    rw [if_pos hi]
  · rw [if_neg h]
    have hEx : ∃ i : Fin N, qOld (xs i) ≠ ys i := by
      by_contra hAll
      push Not at hAll
      exact h (funext hAll)
    obtain ⟨i₀, hi₀⟩ := hEx
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

/-- **Collapsed Old Readout Forces Zero Advantage at Every Sample Size `N`:**
when `tvDist (pushMap qOld P_g) (pushMap qOld P_b) = 0`, every randomized `N`-sample detector
factoring through coordinatewise `qOld` has identically `0` testing advantage. -/
theorem qOldCollapsedNStepAdvantageZero {X QOld : Type*} [Fintype X] [Fintype QOld]
    (qOld : X → QOld) (P_g P_b : FinDist X)
    (hCollapse : tvDist (pushMap qOld P_g) (pushMap qOld P_b) = 0)
    (N : ℕ) (A : FinKernel (Fin N → QOld) Bool) :
    testAdvantage A
      (pushMap (fun xs : Fin N → X => fun i => qOld (xs i)) (iidDist P_b N))
      (pushMap (fun xs : Fin N → X => fun i => qOld (xs i)) (iidDist P_g N)) = 0 := by
  have hPushEq : pushMap qOld P_g = pushMap qOld P_b := (tvDistEqZeroIff _ _).mp hCollapse
  rw [pushMapCoordIidDist, pushMapCoordIidDist, hPushEq]
  unfold testAdvantage
  ring

private theorem iidExpectSingle {X : Type*} [Fintype X] {N : ℕ}
    (P : FinDist X) (i : Fin N) (f : X → ℝ) :
    ∑ xs : Fin N → X, (iidDist P N).w xs * f (xs i) = ∑ x : X, P.w x * f x := by
  let h : Fin N → X → ℝ := fun k x => if k = i then P.w x * f x else P.w x
  have hProd : ∀ xs : Fin N → X, (iidDist P N).w xs * f (xs i) = ∏ k : Fin N, h k (xs k) := by
    intro xs
    dsimp only [iidDist]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => P.w (xs k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k => h k (xs k)) (Finset.mem_univ i)]
    have hRest : ∏ k ∈ Finset.univ.erase i, h k (xs k) =
        ∏ k ∈ Finset.univ.erase i, P.w (xs k) :=
      Finset.prod_congr rfl fun k hk => if_neg (Finset.mem_erase.mp hk).1
    rw [hRest]
    simp only [h, ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl fun xs _ => hProd xs, ← Fintype.prod_sum h,
    ← Finset.mul_prod_erase Finset.univ (fun k => ∑ x : X, h k x) (Finset.mem_univ i)]
  have hRestSum : ∏ k ∈ Finset.univ.erase i, ∑ x : X, h k x = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hne : k ≠ i := (Finset.mem_erase.mp hk).1
    simp only [h, if_neg hne, P.sumEqOne]
  rw [hRestSum, mul_one]
  simp only [h, ↓reduceIte]

private theorem iidExpectPair {X : Type*} [Fintype X] {N : ℕ}
    (P : FinDist X) {i j : Fin N} (hij : i ≠ j) (f g : X → ℝ) :
    ∑ xs : Fin N → X, (iidDist P N).w xs * (f (xs i) * g (xs j)) =
      (∑ x : X, P.w x * f x) * (∑ x : X, P.w x * g x) := by
  let h : Fin N → X → ℝ :=
    fun k x => if k = i then P.w x * f x else if k = j then P.w x * g x else P.w x
  have hjMem : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hProd : ∀ xs : Fin N → X,
      (iidDist P N).w xs * (f (xs i) * g (xs j)) = ∏ k : Fin N, h k (xs k) := by
    intro xs
    dsimp only [iidDist]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => P.w (xs k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => P.w (xs k)) hjMem,
      ← Finset.mul_prod_erase Finset.univ (fun k => h k (xs k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => h k (xs k)) hjMem]
    have hRest : ∏ k ∈ (Finset.univ.erase i).erase j, h k (xs k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, P.w (xs k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [h, if_neg hki, if_neg hkj]
    rw [hRest]
    simp only [h, ↓reduceIte, if_neg hij.symm]
    ring
  rw [Finset.sum_congr rfl fun xs _ => hProd xs, ← Fintype.prod_sum h,
    ← Finset.mul_prod_erase Finset.univ (fun k => ∑ x : X, h k x) (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => ∑ x : X, h k x) hjMem]
  have hRestSum : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ x : X, h k x = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp only [h, if_neg hki, if_neg hkj, P.sumEqOne]
  rw [hRestSum, mul_one]
  simp only [h, ↓reduceIte, if_neg hij.symm]

private theorem iidEmpFreqVariance {X : Type*} [Fintype X] {N : ℕ} (hN : 0 < N)
    (P : FinDist X) (x : X) :
    ∑ xs : Fin N → X, (iidDist P N).w xs * (empFreq xs x - P.w x) ^ 2 =
      P.w x * (1 - P.w x) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c : X → ℝ := fun y => (if y = x then (1 : ℝ) else 0) - P.w x
  have hcMean : ∑ y : X, P.w y * c y = 0 := by
    have hExp : ∀ y : X, P.w y * c y = (if y = x then P.w y else 0) - P.w y * P.w x := by
      intro y
      dsimp only [c]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun y _ => hExp y, Finset.sum_sub_distrib, ← Finset.sum_mul,
      P.sumEqOne, one_mul]
    simp
  have hcSq : ∑ y : X, P.w y * (c y * c y) = P.w x * (1 - P.w x) := by
    have hExp : ∀ y : X,
        P.w y * (c y * c y) =
          (if y = x then P.w y * (1 - 2 * P.w x) else 0) + P.w y * (P.w x) ^ 2 := by
      intro y
      dsimp only [c]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun y _ => hExp y, Finset.sum_add_distrib, ← Finset.sum_mul,
      P.sumEqOne, one_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hDev : ∀ xs : Fin N → X,
      empFreq xs x - P.w x = (∑ i : Fin N, c (xs i)) / (N : ℝ) := by
    intro xs
    unfold empFreq
    dsimp only [c]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hNpos.ne']
  have hSqExp : ∀ xs : Fin N → X,
      (empFreq xs x - P.w x) ^ 2 =
        (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, c (xs i) * c (xs j) := by
    intro xs
    rw [hDev xs, div_pow, div_eq_mul_inv, mul_comm, one_div]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  calc ∑ xs : Fin N → X, (iidDist P N).w xs * (empFreq xs x - P.w x) ^ 2
      = (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
          ∑ xs : Fin N → X, (iidDist P N).w xs * (c (xs i) * c (xs j)) := by
        rw [Finset.sum_congr rfl fun xs _ => by rw [hSqExp xs, ← mul_assoc,
          mul_comm ((iidDist P N).w xs) (1 / (N : ℝ) ^ 2), mul_assoc], ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, P.w x * (1 - P.w x) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [iidExpectSingle P i (fun y => c y * c y), hcSq]
        · intro j _ hne
          rw [iidExpectPair P hne.symm c c, hcMean, mul_zero]
        · intro hMem
          exact absurd (Finset.mem_univ i) hMem
    _ = P.w x * (1 - P.w x) / (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-- **Menu-Free Empirical TV Residual Concentration (`menuFreeEmpTvConcentration`):**
by Cauchy–Schwarz and exact i.i.d. coordinate variance (Chebyshev/Markov), for any finite alphabet
`X`, sample size `N > 0`, and sensitivity threshold `τ > 0`, the empirical TV residual alarm
against `P` fires under `iidDist P N` with probability at most `|X| / (4 * N * τ ^ 2)`. -/
theorem menuFreeEmpTvConcentration {X : Type*} [Fintype X] {N : ℕ} (hN : 0 < N)
    (P : FinDist X) {τ : ℝ} (hτ : 0 < τ) :
    fireProb (menuFreeAnomalyAlarm P τ) (iidDist P N) ≤
      (Fintype.card X : ℝ) / (4 * (N : ℝ) * τ ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hFireEq : fireProb (menuFreeAnomalyAlarm P τ) (iidDist P N) =
      ∑ xs : Fin N → X, if τ ≤ empTvResidual P xs then (iidDist P N).w xs else 0 := by
    unfold fireProb pushKernel menuFreeAnomalyAlarm diracDist
    refine Finset.sum_congr rfl fun xs _ => ?_
    by_cases h : τ ≤ empTvResidual P xs
    · simp [h]
    · simp [h]
  have hMarkov : τ ^ 2 * fireProb (menuFreeAnomalyAlarm P τ) (iidDist P N) ≤
      ∑ xs : Fin N → X, (iidDist P N).w xs * (empTvResidual P xs) ^ 2 := by
    rw [hFireEq, Finset.mul_sum]
    refine Finset.sum_le_sum fun xs _ => ?_
    by_cases h : τ ≤ empTvResidual P xs
    · rw [if_pos h, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le h 2) ((iidDist P N).nonneg xs)
    · rw [if_neg h, mul_zero]
      exact mul_nonneg ((iidDist P N).nonneg xs) (sq_nonneg _)
  have hCS : ∀ xs : Fin N → X,
      (empTvResidual P xs) ^ 2 ≤
        ((Fintype.card X : ℝ) / 4) * ∑ x : X, (empFreq xs x - P.w x) ^ 2 := by
    intro xs
    have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
      (fun x => |empFreq xs x - P.w x|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hCauchy
    unfold empTvResidual
    rw [mul_pow]
    linarith
  have hExpSq : ∑ xs : Fin N → X, (iidDist P N).w xs * (empTvResidual P xs) ^ 2 ≤
      (Fintype.card X : ℝ) / (4 * (N : ℝ)) := by
    calc ∑ xs : Fin N → X, (iidDist P N).w xs * (empTvResidual P xs) ^ 2
        ≤ ∑ xs : Fin N → X,
            (iidDist P N).w xs *
              (((Fintype.card X : ℝ) / 4) * ∑ x : X, (empFreq xs x - P.w x) ^ 2) :=
          Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (hCS xs) ((iidDist P N).nonneg xs)
      _ = ((Fintype.card X : ℝ) / 4) *
            ∑ x : X, ∑ xs : Fin N → X, (iidDist P N).w xs * (empFreq xs x - P.w x) ^ 2 := by
          have hMove : ∀ xs : Fin N → X,
              (iidDist P N).w xs *
                (((Fintype.card X : ℝ) / 4) * ∑ x : X, (empFreq xs x - P.w x) ^ 2) =
              ((Fintype.card X : ℝ) / 4) *
                ∑ x : X, (iidDist P N).w xs * (empFreq xs x - P.w x) ^ 2 := by
            intro xs
            rw [← mul_assoc, mul_comm ((iidDist P N).w xs), mul_assoc, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun xs _ => hMove xs, ← Finset.mul_sum, Finset.sum_comm]
      _ = ((Fintype.card X : ℝ) / 4) * ∑ x : X, P.w x * (1 - P.w x) / (N : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun x _ => iidEmpFreqVariance hN P x
      _ ≤ ((Fintype.card X : ℝ) / 4) * (1 / (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ hNpos.le
          calc ∑ x : X, P.w x * (1 - P.w x)
              ≤ ∑ x : X, P.w x := Finset.sum_le_sum fun x _ => by
                nlinarith [P.nonneg x]
            _ = 1 := P.sumEqOne
      _ = (Fintype.card X : ℝ) / (4 * (N : ℝ)) := by ring
  have hTot := hMarkov.trans hExpSq
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  rw [le_div_iff₀ (by positivity)]
  have h1 := (le_div_iff₀' hτ2).mpr hTot
  calc fireProb (menuFreeAnomalyAlarm P τ) (iidDist P N) * (4 * (N : ℝ) * τ ^ 2)
      = (τ ^ 2 * fireProb (menuFreeAnomalyAlarm P τ) (iidDist P N)) * (4 * (N : ℝ)) := by ring
    _ ≤ ((Fintype.card X : ℝ) / (4 * (N : ℝ))) * (4 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hTot (by positivity)
    _ = (Fintype.card X : ℝ) := by field_simp [hNpos.ne']

theorem tvDistLeSumEmpTvResidual {X : Type*} [Fintype X] {N : ℕ}
    (P_g P_b : FinDist X) (xs : Fin N → X) :
    tvDist P_g P_b ≤ empTvResidual P_g xs + empTvResidual P_b xs := by
  unfold tvDist empTvResidual
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  have hTri := abs_sub_le (P_g.w x) (empFreq xs x) (P_b.w x)
  rw [abs_sub_comm (P_g.w x) (empFreq xs x)] at hTri
  exact hTri

/-- **Concept-Menu-Free Raw-Stream Anomaly Detectability (`menuFreeRawAnomalyDetectable`):**
suppose `qOld` collapses `(P_g, P_b)` (`tvDist (pushMap qOld P_g) (pushMap qOld P_b) = 0`), while
the raw stream separates them beyond `2 * τ` for a preset sensitivity `τ > 0` chosen **without
looking at `P_b` or any concept menu**. Then:
1. Every `qOld`-factored randomized detector has identically `0` advantage at every sample size `N`.
2. Single-sample raw-stream testing achieves advantage `tvDist P_b P_g ≥ 2 * τ` (via `scheffeAlarm`).
3. Uniformly over ALL unknown shifts `P_b` satisfying `2 * τ ≤ tvDist P_g P_b`, the `P_b`-blind,
   concept-menu-free alarm `menuFreeAnomalyAlarm P_g τ` satisfies at every `N > 0`:
   - `fpr ≤ |X| / (4 * N * τ ^ 2)`,
   - `1 - tpr ≤ |X| / (4 * N * τ ^ 2)`,
   - `testAdvantage ≥ 1 - |X| / (2 * N * τ ^ 2)`.
4. For any target error tolerance `α > 0` and any `N ≥ max 1 (Nat.ceil (|X| / (4 * α * τ ^ 2)))`,
   both error rates fall to `≤ α` and `testAdvantage ≥ 1 - 2 * α`. -/
theorem menuFreeRawAnomalyDetectable {X QOld : Type*} [Fintype X] [Fintype QOld]
    (qOld : X → QOld) (P_g : FinDist X) {τ : ℝ} (hτ : 0 < τ) :
    (∀ P_b : FinDist X,
      tvDist (pushMap qOld P_g) (pushMap qOld P_b) = 0 →
      ∀ (N : ℕ) (A : FinKernel (Fin N → QOld) Bool),
        testAdvantage A
          (pushMap (fun xs : Fin N → X => fun i => qOld (xs i)) (iidDist P_b N))
          (pushMap (fun xs : Fin N → X => fun i => qOld (xs i)) (iidDist P_g N)) = 0) ∧
    (∀ P_b : FinDist X, 2 * τ ≤ tvDist P_g P_b →
      2 * τ ≤ testAdvantage (scheffeAlarm P_b P_g) P_b P_g ∧
      ∀ (N : ℕ), 0 < N →
        fireProb (menuFreeAnomalyAlarm P_g τ) (iidDist P_g N) ≤
          (Fintype.card X : ℝ) / (4 * (N : ℝ) * τ ^ 2) ∧
        1 - fireProb (menuFreeAnomalyAlarm P_g τ) (iidDist P_b N) ≤
          (Fintype.card X : ℝ) / (4 * (N : ℝ) * τ ^ 2) ∧
        1 - (Fintype.card X : ℝ) / (2 * (N : ℝ) * τ ^ 2) ≤
          testAdvantage (menuFreeAnomalyAlarm P_g τ) (iidDist P_b N) (iidDist P_g N)) ∧
    (∀ P_b : FinDist X, 2 * τ ≤ tvDist P_g P_b →
      ∀ {α : ℝ}, 0 < α →
      ∀ N : ℕ, 0 < N → (Fintype.card X : ℝ) / (4 * α * τ ^ 2) ≤ (N : ℝ) →
        fireProb (menuFreeAnomalyAlarm P_g τ) (iidDist P_g N) ≤ α ∧
        1 - fireProb (menuFreeAnomalyAlarm P_g τ) (iidDist P_b N) ≤ α ∧
        1 - 2 * α ≤
          testAdvantage (menuFreeAnomalyAlarm P_g τ) (iidDist P_b N) (iidDist P_g N)) := by
  have hFnr : ∀ (P_b : FinDist X) (N : ℕ), 2 * τ ≤ tvDist P_g P_b → 0 < N →
      1 - fireProb (menuFreeAnomalyAlarm P_g τ) (iidDist P_b N) ≤
        (Fintype.card X : ℝ) / (4 * (N : ℝ) * τ ^ 2) := by
    intro P_b N hSep hN
    have hMissLe : 1 - fireProb (menuFreeAnomalyAlarm P_g τ) (iidDist P_b N) ≤
        fireProb (menuFreeAnomalyAlarm P_b τ) (iidDist P_b N) := by
      rw [oneSubFireProbEqFalse]
      dsimp only [fireProb, pushKernel, menuFreeAnomalyAlarm, diracDist]
      refine Finset.sum_le_sum fun xs _ => ?_
      by_cases hg : τ ≤ empTvResidual P_g xs
      · simp only [hg, decide_true, Bool.false_eq_true, ↓reduceIte, mul_zero]
        by_cases hb : τ ≤ empTvResidual P_b xs <;> simp [hb, (iidDist P_b N).nonneg xs]
      · have hTri := tvDistLeSumEmpTvResidual P_g P_b xs
        have hb : τ ≤ empTvResidual P_b xs := by linarith [lt_of_not_ge hg]
        simp [hg, hb]
    exact hMissLe.trans (menuFreeEmpTvConcentration hN P_b hτ)
  refine ⟨fun P_b hCol N A => qOldCollapsedNStepAdvantageZero qOld P_g P_b hCol N A, ?_, ?_⟩
  · intro P_b hSep
    refine ⟨?_, fun N hN => ?_⟩
    · rw [scheffeAlarmAdvantageEqTv, tvDistSymm]
      exact hSep
    · have hFpr := menuFreeEmpTvConcentration hN P_g hτ
      have hMiss := hFnr P_b N hSep hN
      have hAdv : 1 - (Fintype.card X : ℝ) / (2 * (N : ℝ) * τ ^ 2) ≤
          testAdvantage (menuFreeAnomalyAlarm P_g τ) (iidDist P_b N) (iidDist P_g N) := by
        unfold testAdvantage
        have hAdd : (Fintype.card X : ℝ) / (4 * (N : ℝ) * τ ^ 2) +
            (Fintype.card X : ℝ) / (4 * (N : ℝ) * τ ^ 2) =
            (Fintype.card X : ℝ) / (2 * (N : ℝ) * τ ^ 2) := by ring
        linarith
      exact ⟨hFpr, hMiss, hAdv⟩
  · intro P_b hSep α hα N hN hNge
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hBoundLe : (Fintype.card X : ℝ) / (4 * (N : ℝ) * τ ^ 2) ≤ α := by
      have h1 : (Fintype.card X : ℝ) ≤ (N : ℝ) * (4 * α * τ ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hNge
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hFpr := (menuFreeEmpTvConcentration hN P_g hτ).trans hBoundLe
    have hMiss := (hFnr P_b N hSep hN).trans hBoundLe
    unfold testAdvantage
    exact ⟨hFpr, hMiss, by linarith⟩

/-- Joint positive support of `(P_g, P_b)` on raw alphabet `X`. -/
def jointSupport {X : Type*} [Fintype X] (P_g P_b : FinDist X) (x : X) : Prop :=
  0 < P_g.w x ∨ 0 < P_b.w x

/-- Restriction of a candidate concept `C : X → Bool` to the observed support `jointSupport P_g P_b`
(unseen points map to `none`). -/
noncomputable def seenProfile {X : Type*} [Fintype X] (P_g P_b : FinDist X) (C : X → Bool) :
    X → Option Bool :=
  fun x => if jointSupport P_g P_b x then some (C x) else none

/-- **Concept Underdetermination on Unseen Regions (`conceptUnderdeterminedBySeenStream`):**
even with complete knowledge of `(P_g, P_b)` and `tvDist P_g P_b = Δ > 0`, if two candidate
concepts `C₁, C₂ : X → Bool` agree on `jointSupport P_g P_b` yet classify an unseen point `u`
oppositely (`P_g.w u = 0 ∧ P_b.w u = 0`, `C₁ u = true`, `C₂ u = false`), then:
1. They have identical seen-support profile `seenProfile P_g P_b C₁ = seenProfile P_g P_b C₂`,
   identical single-sample pushforwards under both `P_g` and `P_b`, and identical labeled
   `N`-sample distributions under both `iidDist P_g N` and `iidDist P_b N` for every `N : ℕ`.
2. They form an exact `Observation.FiberSplit` on `seenProfile P_g P_b` and on full
   world-concept triples `(P_g, P_b, C)` observed through `(P_g, P_b, seenProfile P_g P_b C)`,
   refuting every decoder (`fiberSplitRefutesReadsOff`) and every closed certificate
   (`fiberSplitRefutesClosedCert`) for the classification at `u`. -/
theorem conceptUnderdeterminedBySeenStream {X : Type*} [Fintype X]
    (P_g P_b : FinDist X) (C₁ C₂ : X → Bool) {u : X}
    (hAgreeSeen : ∀ x, jointSupport P_g P_b x → C₁ x = C₂ x)
    (hUnseenG : P_g.w u = 0) (hUnseenB : P_b.w u = 0)
    (hC₁ : C₁ u = true) (hC₂ : C₂ u = false) :
    seenProfile P_g P_b C₁ = seenProfile P_g P_b C₂ ∧
    pushMap C₁ P_g = pushMap C₂ P_g ∧
    pushMap C₁ P_b = pushMap C₂ P_b ∧
    (∀ N : ℕ,
      pushMap (fun xs : Fin N → X => fun i => (xs i, C₁ (xs i))) (iidDist P_g N) =
        pushMap (fun xs : Fin N → X => fun i => (xs i, C₂ (xs i))) (iidDist P_g N) ∧
      pushMap (fun xs : Fin N → X => fun i => (xs i, C₁ (xs i))) (iidDist P_b N) =
        pushMap (fun xs : Fin N → X => fun i => (xs i, C₂ (xs i))) (iidDist P_b N)) ∧
    (let obsWorld : FinDist X × FinDist X × (X → Bool) →
        FinDist X × FinDist X × (X → Option Bool) :=
      fun w => (w.1, w.2.1, seenProfile w.1 w.2.1 w.2.2)
     let targetU : FinDist X × FinDist X × (X → Bool) → Prop :=
      fun w => w.2.2 u = true
     FiberSplit (seenProfile P_g P_b) (fun C => C u = true) ∧
     (¬ ∃ d : (X → Option Bool) → Prop, ∀ C, (C u = true ↔ d (seenProfile P_g P_b C))) ∧
     FiberSplit obsWorld targetU ∧
     (¬ ∃ d : FinDist X × FinDist X × (X → Option Bool) → Prop,
        ∀ w, targetU w ↔ d (obsWorld w)) ∧
     (∀ cert : FinDist X × FinDist X × (X → Bool) → Prop,
        Closed (fun w₁ w₂ => obsWorld w₁ = obsWorld w₂) cert →
        ¬ ((∀ w, targetU w → cert w) ∧ (∀ w, cert w → targetU w)))) := by
  have hProf : seenProfile P_g P_b C₁ = seenProfile P_g P_b C₂ := by
    funext x
    unfold seenProfile
    by_cases hx : jointSupport P_g P_b x
    · rw [if_pos hx, if_pos hx, hAgreeSeen x hx]
    · rw [if_neg hx, if_neg hx]
  have hPush : ∀ P : FinDist X, (∀ x, 0 < P.w x → jointSupport P_g P_b x) →
      pushMap C₁ P = pushMap C₂ P := by
    intro P hSupp
    refine FinDist.ext fun b => ?_
    dsimp only [pushMap]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases (P.nonneg x).eq_or_lt with h0 | hPos
    · rw [← h0]; simp
    · rw [hAgreeSeen x (hSupp x hPos)]
  have hPushIid : ∀ (P : FinDist X), (∀ x, 0 < P.w x → jointSupport P_g P_b x) →
      ∀ N : ℕ,
        pushMap (fun xs : Fin N → X => fun i => (xs i, C₁ (xs i))) (iidDist P N) =
          pushMap (fun xs : Fin N → X => fun i => (xs i, C₂ (xs i))) (iidDist P N) := by
    intro P hSupp N
    refine FinDist.ext fun zs => ?_
    dsimp only [pushMap]
    refine Finset.sum_congr rfl fun xs _ => ?_
    by_cases hZero : (iidDist P N).w xs = 0
    · simp [hZero]
    · have hAllPos : ∀ i : Fin N, 0 < P.w (xs i) := by
        intro i
        rcases (P.nonneg (xs i)).eq_or_lt with h0 | hPos
        · exfalso
          apply hZero
          exact Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
        · exact hPos
      have hFunEq : (fun i : Fin N => (xs i, C₁ (xs i))) = (fun i : Fin N => (xs i, C₂ (xs i))) :=
        funext fun i => by rw [hAgreeSeen (xs i) (hSupp (xs i) (hAllPos i))]
      by_cases hEq : (fun i : Fin N => (xs i, C₂ (xs i))) = zs
      · rw [if_pos (hFunEq.trans hEq), if_pos hEq]
      · rw [if_neg (fun h => hEq (hFunEq.symm.trans h)), if_neg hEq]
  have hNotC₂ : ¬ (C₂ u = true) := by rw [hC₂]; decide
  have hSplitC : FiberSplit (seenProfile P_g P_b) (fun C => C u = true) :=
    ⟨C₁, C₂, hProf, hC₁, hNotC₂⟩
  let obsWorld : FinDist X × FinDist X × (X → Bool) →
      FinDist X × FinDist X × (X → Option Bool) :=
    fun w => (w.1, w.2.1, seenProfile w.1 w.2.1 w.2.2)
  let targetU : FinDist X × FinDist X × (X → Bool) → Prop :=
    fun w => w.2.2 u = true
  have hObsEq : obsWorld (P_g, P_b, C₁) = obsWorld (P_g, P_b, C₂) := by
    dsimp only [obsWorld]
    rw [hProf]
  have hSplitW : FiberSplit obsWorld targetU :=
    ⟨(P_g, P_b, C₁), (P_g, P_b, C₂), hObsEq, hC₁, hNotC₂⟩
  have _ : ¬ jointSupport P_g P_b u := by
    unfold jointSupport
    rw [hUnseenG, hUnseenB]
    simp
  refine ⟨hProf, hPush P_g (fun x h => Or.inl h), hPush P_b (fun x h => Or.inr h),
    fun N => ⟨hPushIid P_g (fun x h => Or.inl h) N, hPushIid P_b (fun x h => Or.inr h) N⟩,
    hSplitC, fiberSplitRefutesReadsOff hSplitC, hSplitW, fiberSplitRefutesReadsOff hSplitW,
    fun cert hClosed => fiberSplitRefutesClosedCert hSplitW cert hClosed⟩

/-- Concrete dynamical instance of a collapsed old readout with raw-stream separation. -/
structure RawAnomalyInstance (X QOld : Type*) [Fintype X] [Fintype QOld] where
  qOld : X → QOld
  P_g : FinDist X
  P_b : FinDist X
  Δ : ℝ

/-- Non-vacuous descriptive dynamics predicate binding `(qOld, P_g, P_b, Δ)` directly. -/
def RawAnomalyDynamics {X QOld : Type*} [Fintype X] [Fintype QOld]
    (inst : RawAnomalyInstance X QOld) : Prop :=
  tvDist (pushMap inst.qOld inst.P_g) (pushMap inst.qOld inst.P_b) = 0 ∧
  0 < inst.Δ ∧
  inst.Δ ≤ tvDist inst.P_g inst.P_b

/-- **Normative & Boundary Non-Entailment (`anomalyDetectionDoesNotEntailBoundaryChoice`):**
even when a `RawAnomalyInstance` genuinely satisfies `RawAnomalyDynamics` (non-vacuously binding
`qOld`, `P_g`, `P_b`, and `Δ`), the evaluative-parameter-independent law
`fun inst (_ : V) => RawAnomalyDynamics inst` satisfies `Boundaries.ParamIndep` and cannot entail
any boundary or policy target `Target : V → Prop` admitting a rival value `v₀` with `¬ Target v₀`. -/
theorem anomalyDetectionDoesNotEntailBoundaryChoice
    {X QOld V : Type*} [Fintype X] [Fintype QOld]
    (inst : RawAnomalyInstance X QOld) (hDyn : RawAnomalyDynamics inst)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    let law : RawAnomalyInstance X QOld → V → Prop := fun d _ => RawAnomalyDynamics d
    ParamIndep law ∧
    (∀ v : V, law inst v) ∧
    ¬ (∀ d v, law d v → Target v) := by
  intro law
  have hIndep : ParamIndep law := paramIndepOfDynamics RawAnomalyDynamics
  exact ⟨hIndep, fun _ => hDyn, hIndep.cannotEntail (d := inst) (v := v₀) hDyn hRival⟩

/-- **Bottom-Right Cell Dichotomy (`bottomRightAnomalyVsConceptDichotomy`):**
combines both halves under one set of hypotheses (with preset `P_b`-blind sensitivity `τ > 0`
satisfying `2 * τ ≤ tvDist P_g P_b`):
1. Every `qOld`-factored detector has `0` advantage at every sample size `N`.
2. The `P_b`-blind, concept-menu-free empirical TV residual alarm `menuFreeAnomalyAlarm P_g τ`
   achieves explicit Chebyshev decay `fpr, 1 - tpr ≤ |X| / (4 * N * τ ^ 2)` (and `≤ α` once
   `N ≥ |X| / (4 * α * τ ^ 2)`).
3. Any rival concepts `(C₁, C₂)` agreeing on `jointSupport P_g P_b` and disagreeing on an unseen
   point `u` yield identical seen profiles and identical labeled `N`-sample laws for all `N`,
   forming an exact `Observation.FiberSplit` refuting any decoder or closed certificate for `u`.
4. The raw-stream anomaly dynamics law is `Boundaries.ParamIndep` of any boundary/policy choice
   `V` and cannot entail choosing one rival boundary over another. -/
theorem bottomRightAnomalyVsConceptDichotomy
    {X QOld V : Type*} [Fintype X] [Fintype QOld]
    (qOld : X → QOld) (P_g P_b : FinDist X) {τ : ℝ} (hτ : 0 < τ)
    (hCollapse : tvDist (pushMap qOld P_g) (pushMap qOld P_b) = 0)
    (hSep : 2 * τ ≤ tvDist P_g P_b)
    (C₁ C₂ : X → Bool) {u : X}
    (hAgreeSeen : ∀ x, jointSupport P_g P_b x → C₁ x = C₂ x)
    (hUnseenG : P_g.w u = 0) (hUnseenB : P_b.w u = 0)
    (hC₁ : C₁ u = true) (hC₂ : C₂ u = false)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    (∀ (N : ℕ) (A : FinKernel (Fin N → QOld) Bool),
      testAdvantage A
        (pushMap (fun xs : Fin N → X => fun i => qOld (xs i)) (iidDist P_b N))
        (pushMap (fun xs : Fin N → X => fun i => qOld (xs i)) (iidDist P_g N)) = 0) ∧
    (∀ (N : ℕ), 0 < N →
      fireProb (menuFreeAnomalyAlarm P_g τ) (iidDist P_g N) ≤
        (Fintype.card X : ℝ) / (4 * (N : ℝ) * τ ^ 2) ∧
      1 - fireProb (menuFreeAnomalyAlarm P_g τ) (iidDist P_b N) ≤
        (Fintype.card X : ℝ) / (4 * (N : ℝ) * τ ^ 2)) ∧
    (∀ {α : ℝ}, 0 < α → ∀ N : ℕ, 0 < N → (Fintype.card X : ℝ) / (4 * α * τ ^ 2) ≤ (N : ℝ) →
      fireProb (menuFreeAnomalyAlarm P_g τ) (iidDist P_g N) ≤ α ∧
      1 - fireProb (menuFreeAnomalyAlarm P_g τ) (iidDist P_b N) ≤ α ∧
      1 - 2 * α ≤
        testAdvantage (menuFreeAnomalyAlarm P_g τ) (iidDist P_b N) (iidDist P_g N)) ∧
    (seenProfile P_g P_b C₁ = seenProfile P_g P_b C₂ ∧
      FiberSplit (seenProfile P_g P_b) (fun C => C u = true) ∧
      ¬ ∃ d : (X → Option Bool) → Prop, ∀ C, (C u = true ↔ d (seenProfile P_g P_b C))) ∧
    ¬ (∀ (d : RawAnomalyInstance X QOld) (v : V), RawAnomalyDynamics d → Target v) := by
  have hDet := menuFreeRawAnomalyDetectable qOld P_g hτ
  have hUnd := conceptUnderdeterminedBySeenStream P_g P_b C₁ C₂ hAgreeSeen hUnseenG hUnseenB hC₁ hC₂
  let inst : RawAnomalyInstance X QOld := ⟨qOld, P_g, P_b, 2 * τ⟩
  have hDyn : RawAnomalyDynamics inst := ⟨hCollapse, by linarith, hSep⟩
  have hNorm := anomalyDetectionDoesNotEntailBoundaryChoice inst hDyn Target hRival
  refine ⟨hDet.1 P_b hCollapse, fun N hN => ⟨((hDet.2.1 P_b hSep).2 N hN).1,
      ((hDet.2.1 P_b hSep).2 N hN).2.1⟩,
    fun hα N hN hNge => hDet.2.2 P_b hSep hα N hN hNge,
    ⟨hUnd.1, hUnd.2.2.2.2.1, hUnd.2.2.2.2.2.1⟩,
    hNorm.2.2⟩

/-- **Non-Vacuous 4-State Witness (`bottomRightDichotomyWitness`):**
on `Fin 4` with non-constant `qOld` mapping `{0, 1} ↦ false` and `{2, 3} ↦ true`,
`P_g` uniform on `{0, 2}`, `P_b` uniform on `{1, 2}`:
1. `qOld` collapses `P_g` and `P_b` to `tvDist = 0`, so every `qOld`-factored detector has `0`
   advantage at every sample size `N`.
2. The raw stream separates them with exact `tvDist P_g P_b = 1 / 2`.
3. At `N = 160` with preset `P_b`-blind sensitivity `τ = 1 / 4`, `menuFreeAnomalyAlarm P_g (1/4)`
   achieves `fpr ≤ 1 / 10`, `1 - tpr ≤ 1 / 10`, and `testAdvantage ≥ 4 / 5` (proved symbolically
   without expanding `Fin 160 → Fin 4`).
4. State `3` is unseen; rival concepts `C₁` (accepts `{1}`) and `C₂` (accepts `{1, 3}`) agree on
   all seen states `{0, 1, 2}` and all labeled `N`-sample laws yet disagree on `3`, giving
   `FiberSplit` and `ParamIndep` refutation of choosing `C₂` over `C₁`. -/
theorem bottomRightDichotomyWitness :
    let qOld : Fin 4 → Bool := fun x => decide (2 ≤ x.val)
    let P_g : FinDist (Fin 4) :=
      { w := fun x => if x.val = 0 ∨ x.val = 2 then (1 / 2 : ℝ) else 0
        nonneg := fun x => by split_ifs <;> norm_num
        sumEqOne := by simp [Fin.sum_univ_four]; norm_num }
    let P_b : FinDist (Fin 4) :=
      { w := fun x => if x.val = 1 ∨ x.val = 2 then (1 / 2 : ℝ) else 0
        nonneg := fun x => by split_ifs <;> norm_num
        sumEqOne := by simp [Fin.sum_univ_four]; norm_num }
    let C₁ : Fin 4 → Bool := fun x => decide (x.val = 1)
    let C₂ : Fin 4 → Bool := fun x => decide (x.val = 1 ∨ x.val = 3)
    tvDist (pushMap qOld P_g) (pushMap qOld P_b) = 0 ∧
    tvDist P_g P_b = (1 / 2 : ℝ) ∧
    (∀ (N : ℕ) (A : FinKernel (Fin N → Bool) Bool),
      testAdvantage A
        (pushMap (fun xs : Fin N → Fin 4 => fun i => qOld (xs i)) (iidDist P_b N))
        (pushMap (fun xs : Fin N → Fin 4 => fun i => qOld (xs i)) (iidDist P_g N)) = 0) ∧
    (fireProb (menuFreeAnomalyAlarm P_g (1 / 4 : ℝ)) (iidDist P_g 160) ≤ (1 / 10 : ℝ) ∧
      1 - fireProb (menuFreeAnomalyAlarm P_g (1 / 4 : ℝ)) (iidDist P_b 160) ≤ (1 / 10 : ℝ) ∧
      (4 / 5 : ℝ) ≤
        testAdvantage (menuFreeAnomalyAlarm P_g (1 / 4 : ℝ)) (iidDist P_b 160) (iidDist P_g 160)) ∧
    (seenProfile P_g P_b C₁ = seenProfile P_g P_b C₂ ∧
      FiberSplit (seenProfile P_g P_b) (fun C => C ⟨3, by decide⟩ = true) ∧
      ¬ ∃ d : (Fin 4 → Option Bool) → Prop,
        ∀ C, (C ⟨3, by decide⟩ = true ↔ d (seenProfile P_g P_b C))) ∧
    ¬ (∀ (d : RawAnomalyInstance (Fin 4) Bool) (b : Bool), RawAnomalyDynamics d → b = true) := by
  intro qOld P_g P_b C₁ C₂
  have hPushEq : pushMap qOld P_g = pushMap qOld P_b := by
    refine FinDist.ext fun b => ?_
    cases b <;>
    · dsimp only [pushMap, qOld, P_g, P_b]
      simp [Fin.sum_univ_four]
  have hCollapse : tvDist (pushMap qOld P_g) (pushMap qOld P_b) = 0 := by
    rw [hPushEq, tvDistSelf]
  have hRawTv : tvDist P_g P_b = (1 / 2 : ℝ) := by
    unfold tvDist
    simp only [Fin.sum_univ_four, P_g, P_b]
    norm_num
  have hAgreeSeen : ∀ x : Fin 4, jointSupport P_g P_b x → C₁ x = C₂ x := by
    intro x hx
    fin_cases x
    · rfl
    · rfl
    · rfl
    · exfalso
      rcases hx with hg | hb <;>
      · dsimp only [P_g, P_b] at *
        norm_num at *
  have hUnseenG : P_g.w ⟨3, by decide⟩ = 0 := by simp [P_g]
  have hUnseenB : P_b.w ⟨3, by decide⟩ = 0 := by simp [P_b]
  have hDich := bottomRightAnomalyVsConceptDichotomy qOld P_g P_b (τ := 1 / 4) (by norm_num)
    hCollapse (by linarith [hRawTv]) C₂ C₁ (u := ⟨3, by decide⟩)
    (fun x hx => (hAgreeSeen x hx).symm) hUnseenG hUnseenB rfl rfl
    (Target := fun b : Bool => b = true) (v₀ := false) (by decide)
  have hCard : (Fintype.card (Fin 4) : ℝ) / (4 * (1 / 10 : ℝ) * (1 / 4 : ℝ) ^ 2) ≤ (160 : ℝ) := by
    simp only [Fintype.card_fin]
    norm_num
  have h160 := hDich.2.2.1 (α := 1 / 10) (by norm_num) 160 (by norm_num) hCard
  exact ⟨hCollapse, hRawTv, hDich.1, ⟨h160.1, h160.2.1, by linarith [h160.2.2]⟩,
    ⟨hDich.2.2.2.1.1.symm, hDich.2.2.2.1.2.1, hDich.2.2.2.1.2.2⟩,
    hDich.2.2.2.2⟩

end BottomRightDichotomy

/-! ## 4. Two-Stage Weak-Whistleblower Triage Funnel (Gap 1)

Quantitative probability and decision-boundary analysis for repurposing a cheap noisy Stage-1
whistleblower (`r_w, f_w, c_w`) as a prior-enriching queue filter feeding a finite-budget,
fallible, independent Stage-2 auditor (`r_a, f_a, ρ, c_a`), compared against matched
equal-audit-budget and equal-total-budget random spot-checking, single-stage unverified flags,
and witness-gated (`FPR = 0`) flags.

All threshold formulas match the exact P1-verified expressions (preserving the `-c_w` screening-cost
term in `λ_hi` and distinguishing Framing A denominator `r_w` from Framing B denominator `q_w`). -/

section TwoStageTriage

/-- Stage-1 flag rate `q_w = π r_w + (1 - π) f_w`. -/
def flagRate (π r_w f_w : ℝ) : ℝ := π * r_w + (1 - π) * f_w

/-- Stage-2 audit probability per flagged item `σ = min(1, ρ / q_w)`. -/
noncomputable def auditFrac (ρ q_w : ℝ) : ℝ := min 1 (ρ / q_w)

/-- Effective `(TPR_tri, FPR_tri)` of the 2-stage triage funnel. -/
noncomputable def triageRates (π r_w f_w r_a f_a ρ : ℝ) : ℝ × ℝ :=
  let σ := auditFrac ρ (flagRate π r_w f_w)
  (r_w * σ * r_a, f_w * σ * f_a)

/-- Testing advantage `TPR_tri - FPR_tri` of the 2-stage triage funnel. -/
noncomputable def triageAdvantage (π r_w f_w r_a f_a ρ : ℝ) : ℝ :=
  (triageRates π r_w f_w r_a f_a ρ).1 - (triageRates π r_w f_w r_a f_a ρ).2

/-- Effective `(TPR_rand, FPR_rand)` of random spot-checking with audit fraction `ρ`. -/
def spotCheckRates (r_a f_a ρ : ℝ) : ℝ × ℝ := (ρ * r_a, ρ * f_a)

/-- Per-item expected loss under normalized `missCost = 1` and `dosCost = lam ≥ 0`. -/
def triageLoss (π tpr fpr m c_a c_scr lam : ℝ) : ℝ :=
  π * (1 - tpr) + (1 - π) * lam * fpr + m * c_a + c_scr

/-- Lower threshold `λ_lo` where `triage` ties `unverified` (`c_w` cancels because both pay it). -/
noncomputable def triageLambdaLo (π r_w f_w tpr fpr m c_a : ℝ) : ℝ :=
  (π * (r_w - tpr) + m * c_a) / ((1 - π) * (f_w - fpr))

/-- Upper threshold `λ_hi` where `triage` ties `witness` (keeps `- c_w` since `c_scr(witness) = 0`). -/
noncomputable def triageLambdaHi (π r_wit tpr fpr m c_a c_w : ℝ) : ℝ :=
  (π * (tpr - r_wit) - m * c_a - c_w) / ((1 - π) * fpr)

/-- **Equal-Budget Spot-Check Dominance (`triageBeatsEqualBudgetSpotCheck`):**
Covers equal-audit-budget dominance plus both exact equal-total-budget framings (`#13`):
1. Equal-audit (`ρ_spot = ρ_tri = ρ < q_w`): strict recall lift and weak FPR drop (strict if `0 < f_a`).
2. **Framing A** (fix `ρ_spot = ρ`, `b_tot = ρ c_a`, so `ρ_tri = ρ - c_w / c_a > 0`, saturated `ρ_tri < q_w`):
   `TPR_tri > ρ * r_a ↔ c_w / c_a < ρ * (1 - π) * (r_w - f_w) / r_w` (denominator `r_w`),
   and `FPR_tri ≤ ρ * f_a` automatically (strict if `0 < f_a`).
3. **Framing B** (fix `ρ_tri = ρ`, `b_tot = ρ c_a + c_w`, so `ρ_spot = ρ + c_w / c_a`, saturated `ρ < q_w`):
   `TPR_tri > ρ_spot * r_a ↔ c_w / c_a < ρ * (1 - π) * (r_w - f_w) / q_w` (denominator `q_w`),
   and `FPR_tri ≤ ρ_spot * f_a` automatically (strict if `0 < f_a`).
4. **`51:49` corollary**: under Framing A with `r_w = 51/100, f_w = 49/100`, triage fails to beat
   equal-total-budget spot-check whenever `c_w / c_a ≥ ρ * (1 - π) * (2 / 51)`. -/
theorem triageBeatsEqualBudgetSpotCheck
    {π r_w f_w r_a f_a ρ c_a c_w : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hfw0 : 0 ≤ f_w) (hEnr : f_w < r_w)
    (hra0 : 0 < r_a) (hfa0 : 0 ≤ f_a)
    (hca0 : 0 < c_a) (hcw0 : 0 ≤ c_w) (hρ0 : 0 < ρ) :
    let q_w := flagRate π r_w f_w
    -- (1) Equal audit budget (saturated: ρ < q_w)
    (ρ < q_w →
      (spotCheckRates r_a f_a ρ).1 < (triageRates π r_w f_w r_a f_a ρ).1 ∧
      (triageRates π r_w f_w r_a f_a ρ).2 ≤ (spotCheckRates r_a f_a ρ).2 ∧
      (0 < f_a → (triageRates π r_w f_w r_a f_a ρ).2 < (spotCheckRates r_a f_a ρ).2)) ∧
    -- (2) Framing A: fixed ρ_spot = ρ, ρ_tri = ρ - c_w / c_a
    (0 < ρ - c_w / c_a → ρ - c_w / c_a < q_w →
      ((spotCheckRates r_a f_a ρ).1 < (triageRates π r_w f_w r_a f_a (ρ - c_w / c_a)).1 ↔
        c_w / c_a < ρ * (1 - π) * (r_w - f_w) / r_w) ∧
      (triageRates π r_w f_w r_a f_a (ρ - c_w / c_a)).2 ≤ (spotCheckRates r_a f_a ρ).2 ∧
      (0 < f_a → (triageRates π r_w f_w r_a f_a (ρ - c_w / c_a)).2 < (spotCheckRates r_a f_a ρ).2)) ∧
    -- (3) Framing B: fixed ρ_tri = ρ, ρ_spot = ρ + c_w / c_a
    (ρ < q_w →
      ((spotCheckRates r_a f_a (ρ + c_w / c_a)).1 < (triageRates π r_w f_w r_a f_a ρ).1 ↔
        c_w / c_a < ρ * (1 - π) * (r_w - f_w) / q_w) ∧
      (triageRates π r_w f_w r_a f_a ρ).2 ≤ (spotCheckRates r_a f_a (ρ + c_w / c_a)).2 ∧
      (0 < f_a → (triageRates π r_w f_w r_a f_a ρ).2 < (spotCheckRates r_a f_a (ρ + c_w / c_a)).2)) ∧
    -- (4) 51:49 micro-bias corollary under Framing A
    (r_w = 51 / 100 → f_w = 49 / 100 →
      0 < ρ - c_w / c_a → ρ - c_w / c_a < q_w →
      ρ * (1 - π) * (2 / 51) ≤ c_w / c_a →
      (triageRates π r_w f_w r_a f_a (ρ - c_w / c_a)).1 ≤ (spotCheckRates r_a f_a ρ).1) := by
  intro q_w
  have hrw0 : 0 < r_w := lt_of_le_of_lt hfw0 hEnr
  have hqPos : 0 < q_w := by
    dsimp only [q_w, flagRate]
    nlinarith
  have hqLtRw : q_w < r_w := by
    dsimp only [q_w, flagRate]
    nlinarith
  have hfwLtQ : f_w < q_w := by
    dsimp only [q_w, flagRate]
    nlinarith
  have hRatioGap : r_w - q_w = (1 - π) * (r_w - f_w) := by
    dsimp only [q_w, flagRate]
    ring
  have hSatAudit : ∀ ρ' : ℝ, ρ' < q_w → auditFrac ρ' q_w = ρ' / q_w := by
    intro ρ' hLt
    unfold auditFrac
    exact min_eq_right ((div_le_one hqPos).mpr hLt.le)
  have hSatFpr : ∀ ρ' ρs : ℝ, 0 < ρ' → ρ' < q_w → ρ' ≤ ρs →
      (triageRates π r_w f_w r_a f_a ρ').2 ≤ (spotCheckRates r_a f_a ρs).2 ∧
      (0 < f_a → (triageRates π r_w f_w r_a f_a ρ').2 < (spotCheckRates r_a f_a ρs).2) := by
    intro ρ' ρs hρ'Pos hρ'Lt hLe
    dsimp only [triageRates, spotCheckRates]
    rw [hSatAudit ρ' hρ'Lt]
    have hCoeff : f_w * (ρ' / q_w) < ρs := by
      have h1 : f_w * (ρ' / q_w) < q_w * (ρ' / q_w) :=
        mul_lt_mul_of_pos_right hfwLtQ (div_pos hρ'Pos hqPos)
      have h2 : q_w * (ρ' / q_w) = ρ' := mul_div_cancel₀ ρ' hqPos.ne'
      linarith
    constructor
    · nlinarith
    · intro hfaPos
      nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hSat
    have hF := hSatFpr ρ ρ hρ0 hSat le_rfl
    refine ⟨?_, hF.1, hF.2⟩
    dsimp only [triageRates, spotCheckRates]
    rw [hSatAudit ρ hSat]
    have h1 : ρ * q_w < ρ * r_w := mul_lt_mul_of_pos_left hqLtRw hρ0
    have h2 : ρ < r_w * (ρ / q_w) := by
      rw [mul_div_assoc', lt_div_iff₀ hqPos]
      linarith
    nlinarith
  · intro hρTriPos hρTriSat
    have hcNonneg : 0 ≤ c_w / c_a := div_nonneg hcw0 hca0.le
    have hF := hSatFpr (ρ - c_w / c_a) ρ hρTriPos hρTriSat (by linarith)
    refine ⟨?_, hF.1, hF.2⟩
    dsimp only [triageRates, spotCheckRates]
    rw [hSatAudit (ρ - c_w / c_a) hρTriSat]
    have hCancelRa : ρ * r_a < r_w * ((ρ - c_w / c_a) / q_w) * r_a ↔
        ρ < r_w * ((ρ - c_w / c_a) / q_w) := by
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    rw [hCancelRa, mul_div_assoc', lt_div_iff₀ hqPos, lt_div_iff₀ hrw0]
    constructor
    · intro h; nlinarith [hRatioGap]
    · intro h; nlinarith [hRatioGap]
  · intro hSat
    have hcNonneg : 0 ≤ c_w / c_a := div_nonneg hcw0 hca0.le
    have hF := hSatFpr ρ (ρ + c_w / c_a) hρ0 hSat (by linarith)
    refine ⟨?_, hF.1, hF.2⟩
    dsimp only [triageRates, spotCheckRates]
    rw [hSatAudit ρ hSat]
    have hCancelRa : (ρ + c_w / c_a) * r_a < r_w * (ρ / q_w) * r_a ↔
        ρ + c_w / c_a < r_w * (ρ / q_w) := by
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    rw [hCancelRa, mul_div_assoc', lt_div_iff₀ hqPos, lt_div_iff₀ hqPos]
    constructor
    · intro h; nlinarith [hRatioGap]
    · intro h; nlinarith [hRatioGap]
  · intro hrw51 hfw49 hρTriPos hρTriSat hGe
    have hNot : ¬ (spotCheckRates r_a f_a ρ).1 <
        (triageRates π r_w f_w r_a f_a (ρ - c_w / c_a)).1 := by
      have hIff : (spotCheckRates r_a f_a ρ).1 <
          (triageRates π r_w f_w r_a f_a (ρ - c_w / c_a)).1 ↔
          c_w / c_a < ρ * (1 - π) * (r_w - f_w) / r_w := by
        dsimp only [triageRates, spotCheckRates]
        rw [hSatAudit (ρ - c_w / c_a) hρTriSat]
        have hCancelRa : ρ * r_a < r_w * ((ρ - c_w / c_a) / q_w) * r_a ↔
            ρ < r_w * ((ρ - c_w / c_a) / q_w) := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        rw [hCancelRa, mul_div_assoc', lt_div_iff₀ hqPos, lt_div_iff₀ hrw0]
        exact ⟨fun h => by nlinarith [hRatioGap], fun h => by nlinarith [hRatioGap]⟩
      rw [hIff]
      have hEq : ρ * (1 - π) * (r_w - f_w) / r_w = ρ * (1 - π) * (2 / 51) := by
        rw [hrw51, hfw49]
        ring
      rw [hEq]
      linarith
    exact le_of_not_gt hNot

/-- **Exact ROC-Chord Dominance Characterization (`triageRocChordDominanceIff`):**
With `c_scr(triage) = c_scr(unverified) = c_w` and `c_scr(witness) = 0` (`#13`),
1. `triageLambdaLo < triageLambdaHi` iff
   `tpr - m * c_a / π - ((f_w - fpr) / f_w) * (c_w / π) > (1 - fpr / f_w) * r_wit + (fpr / f_w) * r_w`.
2. For any `lam`, `triage` strictly beats both `unverified` and `witness` iff
   `triageLambdaLo < lam ∧ lam < triageLambdaHi`.
3. Consequently, there exists `lam` where `triage` strictly beats both single-stage ports iff
   the exact chord inequality holds (sharp converse: on/below the chord, no `lam` works).
4. Zero-FP recovery (`fpr = 0`): `triage` strictly beats `witness` for every `lam ≥ 0` iff
   `π * (tpr - r_wit) > m * c_a + c_w`. -/
theorem triageRocChordDominanceIff
    {π r_w f_w r_wit tpr fpr m c_a c_w : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hfpr0 : 0 < fpr) (hfprLt : fpr < f_w) :
    let lo := triageLambdaLo π r_w f_w tpr fpr m c_a
    let hi := triageLambdaHi π r_wit tpr fpr m c_a c_w
    let chordIneq : Prop :=
      (1 - fpr / f_w) * r_wit + (fpr / f_w) * r_w <
        tpr - m * c_a / π - ((f_w - fpr) / f_w) * (c_w / π)
    (lo < hi ↔ chordIneq) ∧
    (∀ lam : ℝ,
      (triageLoss π tpr fpr m c_a c_w lam < triageLoss π r_w f_w 0 c_a c_w lam ∧
       triageLoss π tpr fpr m c_a c_w lam < triageLoss π r_wit 0 0 c_a 0 lam) ↔
      (lo < lam ∧ lam < hi)) ∧
    ((∃ lam : ℝ,
        triageLoss π tpr fpr m c_a c_w lam < triageLoss π r_w f_w 0 c_a c_w lam ∧
        triageLoss π tpr fpr m c_a c_w lam < triageLoss π r_wit 0 0 c_a 0 lam) ↔
      chordIneq) ∧
    (∀ lam : ℝ,
      (triageLoss π tpr 0 m c_a c_w lam < triageLoss π r_wit 0 0 c_a 0 lam) ↔
      m * c_a + c_w < π * (tpr - r_wit)) := by
  intro lo hi chordIneq
  have h1mπ : 0 < 1 - π := by linarith
  have hfwPos : 0 < f_w := lt_trans hfpr0 hfprLt
  have hDiffPos : 0 < f_w - fpr := sub_pos.mpr hfprLt
  have hDenLo : 0 < (1 - π) * (f_w - fpr) := mul_pos h1mπ hDiffPos
  have hDenHi : 0 < (1 - π) * fpr := mul_pos h1mπ hfpr0
  have hLoIff : ∀ lam : ℝ,
      triageLoss π tpr fpr m c_a c_w lam < triageLoss π r_w f_w 0 c_a c_w lam ↔ lo < lam := by
    intro lam
    dsimp only [triageLoss, lo, triageLambdaLo]
    rw [div_lt_iff₀ hDenLo]
    constructor <;> intro h <;> nlinarith
  have hHiIff : ∀ lam : ℝ,
      triageLoss π tpr fpr m c_a c_w lam < triageLoss π r_wit 0 0 c_a 0 lam ↔ lam < hi := by
    intro lam
    dsimp only [triageLoss, hi, triageLambdaHi]
    rw [lt_div_iff₀ hDenHi]
    constructor <;> intro h <;> nlinarith
  have hChord : lo < hi ↔ chordIneq := by
    dsimp only [lo, hi, triageLambdaLo, triageLambdaHi, chordIneq]
    rw [div_lt_div_iff₀ hDenLo hDenHi]
    have hClear : (1 - fpr / f_w) * r_wit + (fpr / f_w) * r_w <
        tpr - m * c_a / π - ((f_w - fpr) / f_w) * (c_w / π) ↔
        π * f_w * ((1 - fpr / f_w) * r_wit + (fpr / f_w) * r_w) <
        π * f_w * (tpr - m * c_a / π - ((f_w - fpr) / f_w) * (c_w / π)) := by
      have hPos : 0 < π * f_w := mul_pos hπ0 hfwPos
      exact ⟨fun h => mul_lt_mul_of_pos_left h hPos,
        fun h => lt_of_mul_lt_mul_left h hPos.le⟩
    rw [hClear]
    have hLhsEq : π * f_w * ((1 - fpr / f_w) * r_wit + (fpr / f_w) * r_w) =
        π * ((f_w - fpr) * r_wit + fpr * r_w) := by
      field_simp [hfwPos.ne']
    have hRhsEq : π * f_w * (tpr - m * c_a / π - ((f_w - fpr) / f_w) * (c_w / π)) =
        π * f_w * tpr - f_w * m * c_a - (f_w - fpr) * c_w := by
      field_simp [hfwPos.ne', hπ0.ne']
    rw [hLhsEq, hRhsEq]
    constructor <;> intro h <;> nlinarith
  refine ⟨hChord, fun lam => ⟨fun ⟨h1, h2⟩ => ⟨(hLoIff lam).mp h1, (hHiIff lam).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨(hLoIff lam).mpr h1, (hHiIff lam).mpr h2⟩⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨lam, h1, h2⟩
      exact hChord.mp (lt_trans ((hLoIff lam).mp h1) ((hHiIff lam).mp h2))
    · intro hCh
      have hLt : lo < hi := hChord.mpr hCh
      exact ⟨(lo + hi) / 2, (hLoIff _).mpr (by linarith), (hHiIff _).mpr (by linarith)⟩
  · intro lam
    dsimp only [triageLoss]
    constructor <;> intro h <;> nlinarith

/-- **Flood Dilution & Benign-Spoofing Reversal (`triageFloodDilutionBound`):**
1. Under additive Sybil flood `M ≥ 0` sharing fixed audit capacity `K > 0` on `F_w > 0` real flags,
   `TPR_tri(M) = r_w * min(1, K / (F_w + M)) * r_a ≤ r_w * K / (F_w + M)` and vanishes as `M → ∞`.
2. If an adversary spoofs benign items up to `f'_w ≥ r_w`, triage loses its enrichment advantage:
   in the saturated regime `ρ < q'_w`, `TPR_tri ≤ ρ * r_a` and `FPR_tri ≥ ρ * f_a` (strict reversal
   when `r_w < f'_w`, `0 < r_a`, `0 < f_a`). -/
theorem triageFloodDilutionBound
    {r_w r_a f_a K F_w : ℝ}
    (hrw0 : 0 ≤ r_w) (hra0 : 0 ≤ r_a) (hra1 : r_a ≤ 1) (hK0 : 0 < K) (hFw0 : 0 < F_w) :
    (∀ M : ℝ, 0 ≤ M →
      r_w * min 1 (K / (F_w + M)) * r_a ≤ r_w * K / (F_w + M)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      r_w * min 1 (K / (F_w + M)) * r_a < ε) ∧
    (∀ {π f'_w ρ : ℝ}, 0 < π → π < 1 → r_w ≤ f'_w → 0 < ρ → ρ < flagRate π r_w f'_w →
      0 ≤ f_a →
      (triageRates π r_w f'_w r_a f_a ρ).1 ≤ (spotCheckRates r_a f_a ρ).1 ∧
      (spotCheckRates r_a f_a ρ).2 ≤ (triageRates π r_w f'_w r_a f_a ρ).2 ∧
      (r_w < f'_w → 0 < r_a → 0 < f_a →
        (triageRates π r_w f'_w r_a f_a ρ).1 < (spotCheckRates r_a f_a ρ).1 ∧
        (spotCheckRates r_a f_a ρ).2 < (triageRates π r_w f'_w r_a f_a ρ).2)) := by
  have hBound : ∀ M : ℝ, 0 ≤ M →
      r_w * min 1 (K / (F_w + M)) * r_a ≤ r_w * K / (F_w + M) := by
    intro M hM
    have hDen : 0 < F_w + M := by linarith
    have hMin : min 1 (K / (F_w + M)) ≤ K / (F_w + M) := min_le_right _ _
    have h1 : r_w * min 1 (K / (F_w + M)) ≤ r_w * (K / (F_w + M)) :=
      mul_le_mul_of_nonneg_left hMin hrw0
    have h2 : r_w * (K / (F_w + M)) * r_a ≤ r_w * (K / (F_w + M)) * 1 :=
      mul_le_mul_of_nonneg_left hra1 (mul_nonneg hrw0 (div_nonneg hK0.le hDen.le))
    have h3 : r_w * min 1 (K / (F_w + M)) * r_a ≤ r_w * (K / (F_w + M)) * r_a :=
      mul_le_mul_of_nonneg_right h1 hra0
    calc r_w * min 1 (K / (F_w + M)) * r_a
        ≤ r_w * (K / (F_w + M)) * r_a := h3
      _ ≤ r_w * (K / (F_w + M)) * 1 := h2
      _ = r_w * K / (F_w + M) := by ring
  refine ⟨hBound, ?_, ?_⟩
  · intro ε hε
    let M₀ : ℝ := r_w * K / ε
    have hM₀ : 0 ≤ M₀ := div_nonneg (mul_nonneg hrw0 hK0.le) hε.le
    refine ⟨M₀, hM₀, fun M hM => ?_⟩
    have hM0 : 0 ≤ M := le_trans hM₀ hM
    have hDen : 0 < F_w + M := by linarith
    have hLt : r_w * K / (F_w + M) < ε := by
      rw [div_lt_iff₀ hDen]
      have h1 : r_w * K ≤ M * ε := by
        have h := (div_le_iff₀ hε).mp hM
        linarith
      nlinarith
    exact lt_of_le_of_lt (hBound M hM0) hLt
  · intro π f'_w ρ hπ0 hπ1 hSpoof hρ0 hSat hfa0
    have hqPos : 0 < flagRate π r_w f'_w := lt_trans hρ0 hSat
    have hSatEq : auditFrac ρ (flagRate π r_w f'_w) = ρ / flagRate π r_w f'_w := by
      unfold auditFrac
      exact min_eq_right ((div_le_one hqPos).mpr hSat.le)
    have hrwLeQ : r_w ≤ flagRate π r_w f'_w := by
      dsimp only [flagRate]; nlinarith
    have hqLeFw : flagRate π r_w f'_w ≤ f'_w := by
      dsimp only [flagRate]; nlinarith
    dsimp only [triageRates, spotCheckRates]
    rw [hSatEq]
    have hTpRatio : r_w * (ρ / flagRate π r_w f'_w) ≤ ρ := by
      rw [mul_div_assoc', div_le_iff₀ hqPos]; nlinarith
    have hFpRatio : ρ ≤ f'_w * (ρ / flagRate π r_w f'_w) := by
      rw [mul_div_assoc', le_div_iff₀ hqPos]; nlinarith
    refine ⟨mul_le_mul_of_nonneg_right hTpRatio hra0,
      mul_le_mul_of_nonneg_right hFpRatio hfa0, ?_⟩
    intro hStrict hraPos hfaPos
    have hrwLtQ : r_w < flagRate π r_w f'_w := by dsimp only [flagRate]; nlinarith
    have hqLtFw : flagRate π r_w f'_w < f'_w := by dsimp only [flagRate]; nlinarith
    have hTpLt : r_w * (ρ / flagRate π r_w f'_w) < ρ := by
      rw [mul_div_assoc', div_lt_iff₀ hqPos]; nlinarith
    have hFpLt : ρ < f'_w * (ρ / flagRate π r_w f'_w) := by
      rw [mul_div_assoc', lt_div_iff₀ hqPos]; nlinarith
    exact ⟨mul_lt_mul_of_pos_right hTpLt hraPos, mul_lt_mul_of_pos_right hFpLt hfaPos⟩

/-- **Correlated Stage-2 TV Collapse (`correlatedStage2TvCollapse`):**
Direct application of `tvDistJointOfKernelLe`:
1. If Stage-2 kernel `K₂` is conditionally blind (`K₂_b = K₂_g`), every coupled alarm on
   `(Stage-1, Stage-2)` has testing advantage capped by `tvDist P₁_b P₁_g` (zero net gain from
   Stage 2; if Stage 1 is also blind on a fiber, advantage collapses to `0`).
2. Scalar form: when `r_{a|1} = f_{a|1}`, `TPR_tri - FPR_tri = σ * (r_w - f_w) * r_{a|1}`
   (so if `r_w = f_w`, net advantage is `0`). When `r_{a|1} = f_{a|1} = 1`, Stage 2 performs zero
   FP filtering (`FPR_tri = f_w * σ`). -/
theorem correlatedStage2TvCollapse {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (P₁_b P₁_g : FinDist Q₁) (K₂_b K₂_g : FinKernel Q₁ Q₂) :
    (∀ A : FinKernel (Q₁ × Q₂) Bool,
      testAdvantage A (jointOfKernel P₁_b K₂_b) (jointOfKernel P₁_g K₂_g) ≤
        tvDist P₁_b P₁_g + ∑ q : Q₁, P₁_g.w q * tvDist (K₂_b q) (K₂_g q)) ∧
    (K₂_b = K₂_g →
      ∀ A : FinKernel (Q₁ × Q₂) Bool,
        testAdvantage A (jointOfKernel P₁_b K₂_b) (jointOfKernel P₁_g K₂_g) ≤
          tvDist P₁_b P₁_g) ∧
    (∀ π r_w f_w r_a ρ : ℝ,
      triageAdvantage π r_w f_w r_a r_a ρ =
        auditFrac ρ (flagRate π r_w f_w) * (r_w - f_w) * r_a ∧
      triageRates π r_w f_w 1 1 ρ =
        (r_w * auditFrac ρ (flagRate π r_w f_w), f_w * auditFrac ρ (flagRate π r_w f_w))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    exact ((le_abs_self _).trans (absTestAdvantageLeTv A _ _)).trans
      (tvDistJointOfKernelLe P₁_b P₁_g K₂_b K₂_g)
  · intro hEq A
    subst hEq
    have h := ((le_abs_self _).trans (absTestAdvantageLeTv A _ _)).trans
      (tvDistJointOfKernelLe P₁_b P₁_g K₂_b K₂_b)
    have hZero : ∑ q : Q₁, P₁_g.w q * tvDist (K₂_b q) (K₂_b q) = 0 := by
      simp [tvDistSelf]
    linarith
  · intro π r_w f_w r_a ρ
    constructor
    · dsimp only [triageAdvantage, triageRates]; ring
    · dsimp only [triageRates]; ring_nf

/-- Law-of-Total-Probability realizability of real-valued correlated 2-stage rates:
`r_w, f_w, r_a1, f_a1 ∈ [0, 1]` and marginal Stage-2 rates `(r_a, f_a)` lie within the convex
hull of the flagged conditional rate and `[0, 1]` on the unflagged complement. -/
def CorrelatedTriageRealizable (r_w f_w r_a f_a r_a1 f_a1 : ℝ) : Prop :=
  0 ≤ r_w ∧ r_w ≤ 1 ∧ 0 ≤ f_w ∧ f_w ≤ 1 ∧
  0 ≤ r_a1 ∧ r_a1 ≤ 1 ∧ 0 ≤ f_a1 ∧ f_a1 ≤ 1 ∧
  r_w * r_a1 ≤ r_a ∧ r_a ≤ r_w * r_a1 + (1 - r_w) ∧
  f_w * f_a1 ≤ f_a ∧ f_a ≤ f_w * f_a1 + (1 - f_w)

/-- Effective `(TPR_tri, FPR_tri)` of 2-stage triage under conditional Stage-2 rates
`(r_a1, f_a1)` given Stage-1 flag (dropping conditional independence `r_a1 = r_a, f_a1 = f_a`). -/
noncomputable def correlatedTriageRates (π r_w f_w r_a1 f_a1 ρ : ℝ) : ℝ × ℝ :=
  let σ := auditFrac ρ (flagRate π r_w f_w)
  (r_w * σ * r_a1, f_w * σ * f_a1)

/-- **Correlated Stage-2 Triage vs. Spot-Check Characterization
(`correlatedTriageBeatsSpotCheckIff`):**
Lifts `triageBeatsEqualBudgetSpotCheck` beyond Stage-1/Stage-2 conditional independence by
comparing conditional Stage-2 rates `(r_a1, f_a1)` against marginal spot-check rates `(r_a, f_a)`.
**Realizability scope:** the algebraic equivalences below hold for all positive real parameters;
to correspond to a genuine joint probability table, callers must additionally supply
`CorrelatedTriageRealizable r_w f_w r_a f_a r_a1 f_a1` (and `ρ + c_w / c_a ≤ 1` in Framing B),
as witnessed concretely by `correlatedTriageRealizableWitnesses` below.
1. Equal audit budget (`ρ < q_w`):
   - `TPR_tri > TPR_spot ↔ q_w * r_a < r_w * r_a1`;
   - `FPR_tri < FPR_spot ↔ f_w * f_a1 < q_w * f_a`.
2. Framing A equal total budget (`ρ_spot = ρ`, `ρ_tri = ρ - c_w / c_a ∈ (0, q_w)`):
   `TPR_tri > TPR_spot ↔ c_w / c_a < ρ * (r_w * r_a1 - q_w * r_a) / (r_w * r_a1)`.
3. Framing B equal total budget (`ρ_tri = ρ < q_w`, `ρ_spot = ρ + c_w / c_a`):
   `TPR_tri > TPR_spot ↔ c_w / c_a < ρ * (r_w * r_a1 - q_w * r_a) / (q_w * r_a)`.
4. Beneficial positive TP correlation: even when Stage 1 is a blind coin (`r_w = f_w`),
   `r_a < r_a1` strictly beats equal-audit spot-checking on TP.
5. Destructive FP echo & negative TP correlation: whenever `q_w * f_a ≤ f_w * f_a1`, triage loses
   its FP advantage (`FPR_spot ≤ FPR_tri`, strict if `<`); whenever `r_w * r_a1 ≤ q_w * r_a`,
   triage loses its TP advantage (`TPR_tri ≤ TPR_spot`), even if both stages are individually
   informative (`f_w < r_w` and `f_a < r_a`).
6. Dumb-baseline dual check (`51:49` Stage-1 + echo): at `r_w = 51/100, f_w = 49/100`, an FP echo
   `q_w * f_a ≤ f_w * f_a1` wipes out FP gain and `r_w * r_a1 ≤ q_w * r_a` wipes out TP gain even
   at zero screening cost (`c_w = 0`). -/
theorem correlatedTriageBeatsSpotCheckIff
    {π r_w f_w r_a f_a r_a1 f_a1 ρ c_a c_w : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hfw0 : 0 ≤ f_w) (hrw0 : 0 < r_w)
    (hra0 : 0 < r_a) (hra10 : 0 < r_a1)
    (_hca0 : 0 < c_a) (hρ0 : 0 < ρ) :
    let q_w := flagRate π r_w f_w
    -- (1) Equal audit budget (saturated: ρ < q_w)
    (ρ < q_w →
      ((spotCheckRates r_a f_a ρ).1 < (correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).1 ↔
        q_w * r_a < r_w * r_a1) ∧
      ((correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).2 < (spotCheckRates r_a f_a ρ).2 ↔
        f_w * f_a1 < q_w * f_a)) ∧
    -- (2) Framing A equal total budget
    (0 < ρ - c_w / c_a → ρ - c_w / c_a < q_w →
      ((spotCheckRates r_a f_a ρ).1 <
        (correlatedTriageRates π r_w f_w r_a1 f_a1 (ρ - c_w / c_a)).1 ↔
        c_w / c_a < ρ * (r_w * r_a1 - q_w * r_a) / (r_w * r_a1))) ∧
    -- (3) Framing B equal total budget
    (ρ < q_w →
      ((spotCheckRates r_a f_a (ρ + c_w / c_a)).1 <
        (correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).1 ↔
        c_w / c_a < ρ * (r_w * r_a1 - q_w * r_a) / (q_w * r_a))) ∧
    -- (4) Positive TP correlation rescues blind-coin Stage 1 (r_w = f_w)
    (r_w = f_w → ρ < q_w → r_a < r_a1 →
      (spotCheckRates r_a f_a ρ).1 < (correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).1) ∧
    -- (5) FP echo and negative TP correlation invert triage
    (ρ < q_w →
      (q_w * f_a ≤ f_w * f_a1 →
        (spotCheckRates r_a f_a ρ).2 ≤ (correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).2) ∧
      (q_w * f_a < f_w * f_a1 →
        (spotCheckRates r_a f_a ρ).2 < (correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).2) ∧
      (r_w * r_a1 ≤ q_w * r_a →
        (correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).1 ≤ (spotCheckRates r_a f_a ρ).1)) ∧
    -- (6) Dumb-baseline 51:49 dual check under correlated echo
    (r_w = 51 / 100 → f_w = 49 / 100 → ρ < q_w →
      (q_w * f_a ≤ f_w * f_a1 →
        (spotCheckRates r_a f_a ρ).2 ≤ (correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).2) ∧
      (r_w * r_a1 ≤ q_w * r_a →
        (correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).1 ≤ (spotCheckRates r_a f_a ρ).1)) := by
  intro q_w
  have hqPos : 0 < q_w := by
    dsimp only [q_w, flagRate]
    nlinarith
  have hSatAudit : ∀ ρ' : ℝ, ρ' < q_w → auditFrac ρ' q_w = ρ' / q_w := by
    intro ρ' hLt
    unfold auditFrac
    exact min_eq_right ((div_le_one hqPos).mpr hLt.le)
  have hEqAud : ρ < q_w →
      ((spotCheckRates r_a f_a ρ).1 < (correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).1 ↔
        q_w * r_a < r_w * r_a1) ∧
      ((correlatedTriageRates π r_w f_w r_a1 f_a1 ρ).2 < (spotCheckRates r_a f_a ρ).2 ↔
        f_w * f_a1 < q_w * f_a) := by
    intro hSat
    dsimp only [correlatedTriageRates, spotCheckRates]
    rw [hSatAudit ρ hSat]
    have hTpEq : r_w * (ρ / q_w) * r_a1 = ρ * (r_w * r_a1) / q_w := by ring
    have hFpEq : f_w * (ρ / q_w) * f_a1 = ρ * (f_w * f_a1) / q_w := by ring
    rw [hTpEq, hFpEq, lt_div_iff₀ hqPos, div_lt_iff₀ hqPos]
    exact ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
           ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩
  refine ⟨hEqAud, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hSatA
    dsimp only [correlatedTriageRates, spotCheckRates]
    rw [hSatAudit (ρ - c_w / c_a) hSatA]
    have hDenPos : 0 < r_w * r_a1 := mul_pos hrw0 hra10
    have hLhsEq : r_w * ((ρ - c_w / c_a) / q_w) * r_a1 =
        (ρ - c_w / c_a) * (r_w * r_a1) / q_w := by ring
    rw [hLhsEq, lt_div_iff₀ hqPos, lt_div_iff₀ hDenPos]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · intro hSat
    dsimp only [correlatedTriageRates, spotCheckRates]
    rw [hSatAudit ρ hSat]
    have hDenPos : 0 < q_w * r_a := mul_pos hqPos hra0
    have hRhsEq : r_w * (ρ / q_w) * r_a1 = ρ * (r_w * r_a1) / q_w := by ring
    rw [hRhsEq, lt_div_iff₀ hqPos, lt_div_iff₀ hDenPos]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · intro hBlind hSat hRaLt
    have hqEqRw : q_w = r_w := by
      dsimp only [q_w, flagRate]
      rw [← hBlind]; ring
    exact (hEqAud hSat).1.mpr (by rw [hqEqRw]; exact mul_lt_mul_of_pos_left hRaLt hrw0)
  · intro hSat
    refine ⟨fun hLe => le_of_not_gt fun hLt => not_lt_of_ge hLe ((hEqAud hSat).2.mp hLt),
      fun hLt => ?_,
      fun hLe => le_of_not_gt fun hLt => not_lt_of_ge hLe ((hEqAud hSat).1.mp hLt)⟩
    dsimp only [correlatedTriageRates, spotCheckRates]
    rw [hSatAudit ρ hSat]
    have hFpEq : f_w * (ρ / q_w) * f_a1 = ρ * (f_w * f_a1) / q_w := by ring
    rw [hFpEq, lt_div_iff₀ hqPos]
    nlinarith
  · intro _ _ hSat
    exact ⟨fun hLe => le_of_not_gt fun hLt => not_lt_of_ge hLe ((hEqAud hSat).2.mp hLt),
      fun hLe => le_of_not_gt fun hLt => not_lt_of_ge hLe ((hEqAud hSat).1.mp hLt)⟩

/-- **Realizable Joint-Table Witnesses for `correlatedTriageBeatsSpotCheckIff`
(`correlatedTriageRealizableWitnesses`):**
Confirms non-vacuity inside `CorrelatedTriageRealizable` and bounded Framing-B budget
`ρ + c_w / c_a ≤ 1`:
1. Beneficial positive TP correlation (`r_w = f_w = 1/2, r_a = 1/2, r_a1 = 4/5, f_a = f_a1 = 1/10`)
   satisfies `CorrelatedTriageRealizable`, `ρ + c_w / c_a ≤ 1`, and beats equal-audit and
   Framing-B equal-total-budget spot-checking despite a blind-coin Stage 1;
2. Destructive FP echo + negative TP correlation (`r_w = 3/5, f_w = 2/5, r_a = 3/5, r_a1 = 2/5,
   f_a = 3/10, f_a1 = 3/5`) satisfies `CorrelatedTriageRealizable` (unflagged catch `9/10`,
   unflagged FP `1/10`) and makes triage strictly worse than random spot-checking on BOTH TP and
   FP despite two individually informative stages (`f_w < r_w ∧ f_a < r_a`). -/
theorem correlatedTriageRealizableWitnesses :
    (CorrelatedTriageRealizable (1 / 2) (1 / 2) (1 / 2) (1 / 10) (4 / 5) (1 / 10) ∧
     (1 / 4 : ℝ) + (1 / 20 : ℝ) / 1 ≤ 1 ∧
     (spotCheckRates (1 / 2) (1 / 10) (1 / 4)).1 <
       (correlatedTriageRates (1 / 2) (1 / 2) (1 / 2) (4 / 5) (1 / 10) (1 / 4)).1 ∧
     (spotCheckRates (1 / 2) (1 / 10) ((1 / 4 : ℝ) + (1 / 20 : ℝ) / 1)).1 <
       (correlatedTriageRates (1 / 2) (1 / 2) (1 / 2) (4 / 5) (1 / 10) (1 / 4)).1) ∧
    (CorrelatedTriageRealizable (3 / 5) (2 / 5) (3 / 5) (3 / 10) (2 / 5) (3 / 5) ∧
     (2 / 5 : ℝ) < 3 / 5 ∧ (3 / 10 : ℝ) < 3 / 5 ∧
     (spotCheckRates (3 / 5) (3 / 10) (1 / 4)).2 <
       (correlatedTriageRates (1 / 2) (3 / 5) (2 / 5) (2 / 5) (3 / 5) (1 / 4)).2 ∧
     (correlatedTriageRates (1 / 2) (3 / 5) (2 / 5) (2 / 5) (3 / 5) (1 / 4)).1 <
       (spotCheckRates (3 / 5) (3 / 10) (1 / 4)).1) := by
  have hA := correlatedTriageBeatsSpotCheckIff
    (π := 1 / 2) (r_w := 1 / 2) (f_w := 1 / 2) (r_a := 1 / 2) (f_a := 1 / 10)
    (r_a1 := 4 / 5) (f_a1 := 1 / 10) (ρ := 1 / 4) (c_a := 1) (c_w := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB := correlatedTriageBeatsSpotCheckIff
    (π := 1 / 2) (r_w := 3 / 5) (f_w := 2 / 5) (r_a := 3 / 5) (f_a := 3 / 10)
    (r_a1 := 2 / 5) (f_a1 := 3 / 5) (ρ := 1 / 4) (c_a := 1) (c_w := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num, by norm_num⟩,
           by norm_num,
           hA.2.2.2.1 rfl (by norm_num [flagRate]) (by norm_num),
           (hA.2.2.1 (by norm_num [flagRate])).mpr (by norm_num [flagRate])⟩,
          ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num, by norm_num⟩,
           by norm_num, by norm_num,
           (hB.2.2.2.2.1 (by norm_num [flagRate])).2.1 (by norm_num [flagRate]),
           ?_⟩⟩
  dsimp only [correlatedTriageRates, spotCheckRates, auditFrac, flagRate]
  have hMin : min (1 : ℝ) ((1 / 4 : ℝ) / (1 / 2 * (3 / 5) + (1 - 1 / 2) * (2 / 5))) = 1 / 2 := by
    norm_num
  rw [hMin]
  norm_num

/-- Convex mixture of two finite distributions with weight `w ∈ [0, 1]`. -/
noncomputable def mixFinDist {X : Type*} [Fintype X] (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (μ ν : FinDist X) : FinDist X where
  w x := w * μ.w x + (1 - w) * ν.w x
  nonneg x := add_nonneg (mul_nonneg hw0 (μ.nonneg x)) (mul_nonneg (sub_nonneg.mpr hw1) (ν.nonneg x))
  sumEqOne := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.sumEqOne, ν.sumEqOne]
    ring

/-- Convex mixture of two Stage-2 auditor kernels. -/
noncomputable def mixFinKernel {Q₁ Q₂ : Type*} [Fintype Q₂] (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (K₁ K₂ : FinKernel Q₁ Q₂) : FinKernel Q₁ Q₂ :=
  fun q => mixFinDist w hw0 hw1 (K₁ q) (K₂ q)

/-- **Heterogeneous Multi-Auditor Mixture Bound (`heterogeneousAuditorMixtureBound`):**
For any convex mixture `w * K_a + (1 - w) * K_b` (`w ∈ [0, 1]`) of two Stage-2 auditor kernels:
1. Joint testing advantage is bounded by `tvDist P₁_b P₁_g` plus the weighted conditional TV sum.
2. Shared blindness wall: if both auditors are conditionally blind (`K_a_b = K_a_g ∧ K_b_b = K_b_g`),
   every mixture has testing advantage capped at `tvDist P₁_b P₁_g` (zero Stage-2 gain).
3. Complementary heterogeneity: if auditor `a` is blind on `q₀` (`K_a_b q₀ = K_a_g q₀`) while
   auditor `b` discerns `q₀` (`0 < tvDist (K_b_b q₀) (K_b_g q₀)`), then for every `w < 1` the
   mixture achieves exact conditional TV `(1 - w) * tvDist (K_b_b q₀) (K_b_g q₀) > 0` on `q₀`. -/
theorem heterogeneousAuditorMixtureBound {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (P₁_b P₁_g : FinDist Q₁)
    (K_a_b K_a_g K_b_b K_b_g : FinKernel Q₁ Q₂)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    let Km_b := mixFinKernel w hw0 hw1 K_a_b K_b_b
    let Km_g := mixFinKernel w hw0 hw1 K_a_g K_b_g
    (∀ A : FinKernel (Q₁ × Q₂) Bool,
      testAdvantage A (jointOfKernel P₁_b Km_b) (jointOfKernel P₁_g Km_g) ≤
        tvDist P₁_b P₁_g +
          ∑ q : Q₁, P₁_g.w q * (w * tvDist (K_a_b q) (K_a_g q) +
            (1 - w) * tvDist (K_b_b q) (K_b_g q))) ∧
    (K_a_b = K_a_g → K_b_b = K_b_g →
      ∀ A : FinKernel (Q₁ × Q₂) Bool,
        testAdvantage A (jointOfKernel P₁_b Km_b) (jointOfKernel P₁_g Km_g) ≤
          tvDist P₁_b P₁_g) ∧
    (∀ q₀ : Q₁, K_a_b q₀ = K_a_g q₀ →
      tvDist (Km_b q₀) (Km_g q₀) = (1 - w) * tvDist (K_b_b q₀) (K_b_g q₀) ∧
      (w < 1 → 0 < tvDist (K_b_b q₀) (K_b_g q₀) → 0 < tvDist (Km_b q₀) (Km_g q₀))) := by
  intro Km_b Km_g
  have hMixTvLe : ∀ q : Q₁, tvDist (Km_b q) (Km_g q) ≤
      w * tvDist (K_a_b q) (K_a_g q) + (1 - w) * tvDist (K_b_b q) (K_b_g q) := by
    intro q
    unfold tvDist Km_b Km_g mixFinKernel mixFinDist
    have hPoint : ∀ y : Q₂,
        |(w * (K_a_b q).w y + (1 - w) * (K_b_b q).w y) -
          (w * (K_a_g q).w y + (1 - w) * (K_b_g q).w y)| ≤
        w * |(K_a_b q).w y - (K_a_g q).w y| + (1 - w) * |(K_b_b q).w y - (K_b_g q).w y| := by
      intro y
      have hSub : (w * (K_a_b q).w y + (1 - w) * (K_b_b q).w y) -
          (w * (K_a_g q).w y + (1 - w) * (K_b_g q).w y) =
          w * ((K_a_b q).w y - (K_a_g q).w y) + (1 - w) * ((K_b_b q).w y - (K_b_g q).w y) := by ring
      rw [hSub]
      calc |w * ((K_a_b q).w y - (K_a_g q).w y) + (1 - w) * ((K_b_b q).w y - (K_b_g q).w y)|
          ≤ |w * ((K_a_b q).w y - (K_a_g q).w y)| +
            |(1 - w) * ((K_b_b q).w y - (K_b_g q).w y)| := abs_add_le _ _
        _ = w * |(K_a_b q).w y - (K_a_g q).w y| +
            (1 - w) * |(K_b_b q).w y - (K_b_g q).w y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (sub_nonneg.mpr hw1)]
    have hSum : ∑ y : Q₂,
        |(w * (K_a_b q).w y + (1 - w) * (K_b_b q).w y) -
          (w * (K_a_g q).w y + (1 - w) * (K_b_g q).w y)| ≤
        w * (∑ y : Q₂, |(K_a_b q).w y - (K_a_g q).w y|) +
        (1 - w) * (∑ y : Q₂, |(K_b_b q).w y - (K_b_g q).w y|) := by
      calc ∑ y : Q₂,
            |(w * (K_a_b q).w y + (1 - w) * (K_b_b q).w y) -
              (w * (K_a_g q).w y + (1 - w) * (K_b_g q).w y)|
          ≤ ∑ y : Q₂, (w * |(K_a_b q).w y - (K_a_g q).w y| +
              (1 - w) * |(K_b_b q).w y - (K_b_g q).w y|) := Finset.sum_le_sum fun y _ => hPoint y
        _ = w * (∑ y : Q₂, |(K_a_b q).w y - (K_a_g q).w y|) +
            (1 - w) * (∑ y : Q₂, |(K_b_b q).w y - (K_b_g q).w y|) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hJointBound : ∀ A : FinKernel (Q₁ × Q₂) Bool,
      testAdvantage A (jointOfKernel P₁_b Km_b) (jointOfKernel P₁_g Km_g) ≤
        tvDist P₁_b P₁_g +
          ∑ q : Q₁, P₁_g.w q * (w * tvDist (K_a_b q) (K_a_g q) +
            (1 - w) * tvDist (K_b_b q) (K_b_g q)) := by
    intro A
    have h1 := ((le_abs_self _).trans (absTestAdvantageLeTv A _ _)).trans
      (tvDistJointOfKernelLe P₁_b P₁_g Km_b Km_g)
    have h2 : ∑ q : Q₁, P₁_g.w q * tvDist (Km_b q) (Km_g q) ≤
        ∑ q : Q₁, P₁_g.w q * (w * tvDist (K_a_b q) (K_a_g q) +
          (1 - w) * tvDist (K_b_b q) (K_b_g q)) :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hMixTvLe q) (P₁_g.nonneg q)
    linarith
  refine ⟨hJointBound, ?_, ?_⟩
  · intro hA hB A
    have h := hJointBound A
    rw [hA, hB] at h
    have hZero : ∑ q : Q₁, P₁_g.w q * (w * tvDist (K_a_g q) (K_a_g q) +
        (1 - w) * tvDist (K_b_g q) (K_b_g q)) = 0 := by
      simp [tvDistSelf]
    linarith
  · intro q₀ hBlindA
    have hEq : tvDist (Km_b q₀) (Km_g q₀) = (1 - w) * tvDist (K_b_b q₀) (K_b_g q₀) := by
      unfold tvDist Km_b Km_g mixFinKernel mixFinDist
      have hTerm : ∀ y : Q₂,
          |(w * (K_a_b q₀).w y + (1 - w) * (K_b_b q₀).w y) -
            (w * (K_a_g q₀).w y + (1 - w) * (K_b_g q₀).w y)| =
          (1 - w) * |(K_b_b q₀).w y - (K_b_g q₀).w y| := by
        intro y
        rw [hBlindA]
        have hSub : (w * (K_a_g q₀).w y + (1 - w) * (K_b_b q₀).w y) -
            (w * (K_a_g q₀).w y + (1 - w) * (K_b_g q₀).w y) =
            (1 - w) * ((K_b_b q₀).w y - (K_b_g q₀).w y) := by ring
        rw [hSub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1)]
      simp_rw [hTerm]
      rw [← Finset.mul_sum]
      ring
    exact ⟨hEq, fun hwLt hPos => hEq.symm ▸ mul_pos (sub_pos.mpr hwLt) hPos⟩

end TwoStageTriage

end Dao.Analysis.Probability.QuantitativeOntologyBoundary
