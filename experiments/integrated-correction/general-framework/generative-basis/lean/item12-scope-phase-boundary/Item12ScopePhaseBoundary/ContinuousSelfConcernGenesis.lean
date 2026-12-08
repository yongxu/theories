import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.Weightings
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Item12ScopePhaseBoundary.EndogenousCouplingEvolution

/-!
# Continuous & Adaptive Universal Dynamical Genesis of Self-Concerned Order
(`Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis`)

Row `IT12E`, Pillar 2/3. `L2` Mathlib Std-3 module (`{propext, Classical.choice, Quot.sound}`,
zero `sorry`/`admit`/`axiom`/`lemma`/`private`/`class`/`instance`, zero `UniversalKernel`,
zero restricted-word identifiers, zero market vocabulary).

Closes the gap between discrete threshold-switching (`StochasticOrderThreshold`, `EndogenousOrderEscape`)
and real-valued continuous adaptive dynamics:
1. **Exact Bridge to Core `Becoming.Weighting.IncreasingInOwn`:**
   - `realCourseScore`, `realWeightOrder`: continuous real-valued linear evaluator over courses
     `c : Fin m → Bool`.
   - `realWeightOrder_increasingInOwn_of_pos_on_own`: Whenever every `own` coordinate has strictly
     positive weight (`0 < w i`) and non-`own` coordinates are nonnegative (`0 ≤ w i`),
     `Becoming.Weighting.IncreasingInOwn (List.finRange m) own (realWeightOrder w)` holds!
2. **Universal Finite-Time Gradient Genesis from Arbitrary Initial Weights:**
   - `gradient_weight_linear_lower_bound`, `exists_finite_crossing_time`: From **any** initial weight
     vector `w 0 : Fin m → ℝ` (zero, indifferent, or hostile negative on `own`), under positive
     causal-return margin `0 < η * (γ - ε)` and nonnegative non-`own` projection, gradient ascent
     universally enters and remains inside `Becoming.Weighting.IncreasingInOwn` in finite time
     `T` (`universal_gradient_genesis_of_increasingInOwn`).
3. **Continuous Replicator-Selection Genesis:**
   - `replicator_selection_generates_self_concern_dominance`: Multiplicative replicator odds
     `ratio (t + 1) = ratio t * (rSelf / rBlind)` (`0 < rBlind < rSelf`, `0 < ratio 0`) exceed
     any target share `1 - δ` (`0 < δ < 1`) in finite time `T`.
4. **Three Exact Failure Walls + Dual Boundaries (`验 ⊭`, `独 ⊭`):**
   - `proxy_overpowering_destroys_self_concern_wall` (`Wall G1`): Adversarial proxy drift
     `g t i₀ ≤ γ - b` (`b > γ`) drives `w t i₀ < 0` and refutes `IncreasingInOwn`.
   - `steep_discount_horizon_blinds_delayed_return_wall` (`Wall G2`): Steep discounting
     `β ^ τ * γ ≤ ε` traps `w t i₀ ≤ 0` forever from `w 0 i₀ ≤ 0`, blocking `IncreasingInOwn`.
   - `zero_return_outside_own_invariant_wall` & `continuous_genesis_paramIndep_nonentailment`
     (`Wall G3` + `独 ⊭`): Zero-return outsiders remain invariant (`w t j₀ = w 0 j₀`), and via
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail` universal gradient genesis never entails
     counting one-way outsiders.
   - `continuous_genesis_finite_prefix_wall` (`验 ⊭`): Finite positive-weight prefixes never
     certify eternal `IncreasingInOwn` against post-horizon proxy takeover.

## Limitations & Failure Walls
Theorems hold inside explicit finite-dimensional real-valued gradient/replicator models; whether
actual neural networks or organisms meet the causal-return lower bound `γ > ε` remains an empirical
Rule 2 question.
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis

open Becoming
open Becoming.Kernel.Modal
open Item12ScopePhaseBoundary.EndogenousCouplingEvolution

/-! ## Section 1: Real-Valued Weight Orders & `Becoming.Weighting.IncreasingInOwn` -/

/-- Continuous real-valued course evaluation over `m` binary items `c : Fin m → Bool`. -/
def realCourseScore {m : ℕ} (w : Fin m → ℝ) (c : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, if c i = true then w i else 0

/-- Course order induced by `realCourseScore w` (`realWeightOrder w b a` means `a` ranks strictly
above `b`). -/
def realWeightOrder {m : ℕ} (w : Fin m → ℝ) (b a : Fin m → Bool) : Prop :=
  realCourseScore w b < realCourseScore w a

/-- Helper: whenever `own` coordinates carry strictly positive weights and non-`own` coordinates
carry nonnegative weights, `realWeightOrder w` is `Becoming.Weighting.IncreasingInOwn`. -/
theorem realWeightOrder_increasingInOwn_of_pos_on_own {m : ℕ}
    (own : Fin m → Bool) (w : Fin m → ℝ)
    (hPosOwn : ∀ i, own i = true → 0 < w i)
    (hNonnegOther : ∀ i, own i = false → 0 ≤ w i) :
    Weighting.IncreasingInOwn (List.finRange m) own (realWeightOrder w) := by
  intro a b hWidens hAdds
  obtain ⟨hIncl, _⟩ := hWidens
  obtain ⟨i₀, _, hOwn0, hA0, hB0⟩ := hAdds
  have hTermLe : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (if b i = true then w i else 0) ≤ (if a i = true then w i else 0) := by
    intro i _
    cases hbi : b i with
    | false =>
      cases hai : a i with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        cases ho : own i with
        | true => exact le_of_lt (hPosOwn i ho)
        | false => exact hNonnegOther i ho
    | true =>
      have hai : a i = true := hIncl i (List.mem_finRange i) hbi
      simp [hai]
  have hTermLt : ∃ i ∈ (Finset.univ : Finset (Fin m)),
      (if b i = true then w i else 0) < (if a i = true then w i else 0) := by
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    simp [hA0, hB0]
    exact hPosOwn i₀ hOwn0
  exact Finset.sum_lt_sum hTermLe hTermLt

/-! ## Section 2: Universal Finite-Time Gradient Genesis from Arbitrary Initial Weights -/

/-- Discrete-time continuous adaptive weight trajectory `w (t + 1) i = w t i + η * g t i`. -/
structure AdaptiveWeightTrajectory (m : ℕ) where
  w : ℕ → Fin m → ℝ
  g : ℕ → Fin m → ℝ
  η : ℝ
  η_pos : 0 < η
  step_eq : ∀ t i, w (t + 1) i = w t i + η * g t i

/-- Linear lower bound under uniform return drift `γ - ε ≤ g t i`. -/
theorem gradient_weight_linear_lower_bound {m : ℕ} (tr : AdaptiveWeightTrajectory m)
    {i : Fin m} {γ ε : ℝ} (hDrift : ∀ t, γ - ε ≤ tr.g t i) :
    ∀ t : ℕ, tr.w 0 i + (t : ℝ) * (tr.η * (γ - ε)) ≤ tr.w t i
  | 0 => by simp
  | t + 1 => by
    have ih := gradient_weight_linear_lower_bound tr hDrift t
    have hStep := tr.step_eq t i
    have hGain : tr.η * (γ - ε) ≤ tr.η * tr.g t i :=
      mul_le_mul_of_nonneg_left (hDrift t) (le_of_lt tr.η_pos)
    rw [hStep, Nat.cast_add, Nat.cast_one]
    linarith

/-- Finite crossing time `T` after which `0 < tr.w t i` holds for all `t ≥ T`, from ANY initial
weight `tr.w 0 i` (even negative or hostile). -/
theorem exists_finite_crossing_time {m : ℕ} (tr : AdaptiveWeightTrajectory m)
    {i : Fin m} {γ ε : ℝ} (hGap : 0 < γ - ε) (hDrift : ∀ t, γ - ε ≤ tr.g t i) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 0 < tr.w t i := by
  have hStepPos : 0 < tr.η * (γ - ε) := mul_pos tr.η_pos hGap
  obtain ⟨T, hT⟩ := exists_nat_gt (-tr.w 0 i / (tr.η * (γ - ε)))
  refine ⟨T, fun t ht => ?_⟩
  have hLin := gradient_weight_linear_lower_bound tr hDrift t
  have hTLe : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have hMul : (-tr.w 0 i / (tr.η * (γ - ε))) * (tr.η * (γ - ε)) < (t : ℝ) * (tr.η * (γ - ε)) :=
    mul_lt_mul_of_pos_right (lt_of_lt_of_le hT hTLe) hStepPos
  rw [div_mul_cancel₀ _ (ne_of_gt hStepPos)] at hMul
  linarith

/-- **Universal Finite-Time Gradient Genesis of `Becoming.Weighting.IncreasingInOwn`:**
From ANY initial weight vector `tr.w 0 : Fin m → ℝ` (zero, indifferent, or hostile negative on `own`),
under causal-return drift `γ - ε ≤ tr.g t i` (`0 < γ - ε`) on `own` and nonnegative weights outside
`own`, there exists a finite horizon `T : ℕ` such that for ALL `t ≥ T`,
`Becoming.Weighting.IncreasingInOwn (List.finRange m) own (realWeightOrder (tr.w t))` holds. -/
theorem universal_gradient_genesis_of_increasingInOwn {m : ℕ}
    (own : Fin m → Bool) (tr : AdaptiveWeightTrajectory m)
    {γ ε : ℝ} (hGap : 0 < γ - ε)
    (hDriftOwn : ∀ i, own i = true → ∀ t, γ - ε ≤ tr.g t i)
    (hNonnegOther : ∀ i, own i = false → ∀ t, 0 ≤ tr.w t i) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      Weighting.IncreasingInOwn (List.finRange m) own (realWeightOrder (tr.w t)) := by
  have hEach : ∀ i : Fin m, ∃ Ti : ℕ, own i = true → ∀ t, Ti ≤ t → 0 < tr.w t i := by
    intro i
    by_cases ho : own i = true
    · obtain ⟨Ti, hTi⟩ := exists_finite_crossing_time tr hGap (hDriftOwn i ho)
      exact ⟨Ti, fun _ => hTi⟩
    · exact ⟨0, fun h => absurd h ho⟩
  choose Ti hTi using hEach
  let T : ℕ := Finset.sup Finset.univ Ti
  refine ⟨T, fun t ht => realWeightOrder_increasingInOwn_of_pos_on_own own (tr.w t) ?_ ?_⟩
  · intro i hi
    have hLe : Ti i ≤ T := Finset.le_sup (Finset.mem_univ i)
    exact hTi i hi t (le_trans hLe ht)
  · intro i hi
    exact hNonnegOther i hi t

/-! ## Section 3: Continuous Replicator-Selection Genesis -/

/-- Multiplicative replicator odds `ratio (t + 1) = ratio t * (rSelf / rBlind)` converge past any
target dominance share `1 - δ` in finite time `T` whenever `0 < rBlind < rSelf` and `0 < ratio 0`. -/
theorem replicator_selection_generates_self_concern_dominance
    {rSelf rBlind ratio0 δ : ℝ} (hBlindPos : 0 < rBlind) (hAdv : rBlind < rSelf)
    (hInitPos : 0 < ratio0) (hDeltaPos : 0 < δ) (hDeltaLt : δ < 1) :
    let ratio : ℕ → ℝ := fun t => ratio0 * (rSelf / rBlind) ^ t
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 1 - δ < ratio t / (1 + ratio t) := by
  intro ratio
  have hOneLt : 1 < rSelf / rBlind := (one_lt_div hBlindPos).mpr hAdv
  let target : ℝ := (1 - δ) / (δ * ratio0)
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt target hOneLt
  refine ⟨T, fun t ht => ?_⟩
  have hPowLe : (rSelf / rBlind) ^ T ≤ (rSelf / rBlind) ^ t :=
    pow_le_pow_right₀ (le_of_lt hOneLt) ht
  have hPowGt : target < (rSelf / rBlind) ^ t := lt_of_lt_of_le hT hPowLe
  have hDenPos : 0 < δ * ratio0 := mul_pos hDeltaPos hInitPos
  have hTargetMul : (1 - δ) / δ < ratio0 * (rSelf / rBlind) ^ t := by
    have h1 : target * (δ * ratio0) < (rSelf / rBlind) ^ t * (δ * ratio0) :=
      mul_lt_mul_of_pos_right hPowGt hDenPos
    have hL : target * (δ * ratio0) = 1 - δ := by
      dsimp [target]
      field_simp [ne_of_gt hDeltaPos, ne_of_gt hInitPos]
    have hR : (rSelf / rBlind) ^ t * (δ * ratio0) = δ * (ratio0 * (rSelf / rBlind) ^ t) := by ring
    rw [hL, hR] at h1
    exact (div_lt_iff₀ hDeltaPos).mpr (by linarith)
  have hRatioPos : 0 < ratio t := mul_pos hInitPos (pow_pos (div_pos (lt_trans hBlindPos hAdv) hBlindPos) t)
  have hOnePlus : 0 < 1 + ratio t := by linarith
  rw [lt_div_iff₀ hOnePlus]
  have hMulDelta : 1 - δ < ratio t * δ := (div_lt_iff₀ hDeltaPos).mp hTargetMul
  dsimp [ratio] at hMulDelta ⊢
  linarith

/-! ## Section 4: Three Sharp Failure Walls + Dual Boundaries (`验 ⊭`, `独 ⊭`) -/

/-- **Failure Wall G1 (`proxy_overpowering_destroys_self_concern_wall`):**
If adversarial proxy gradient `tr.g t i₀ ≤ γ - b` with `b > γ` hits an `own` item `i₀`, then
in finite time `w t i₀ < 0` and `Becoming.Weighting.IncreasingInOwn` fails for all `t ≥ T`. -/
theorem proxy_overpowering_destroys_self_concern_wall {m : ℕ}
    (own : Fin m → Bool) (tr : AdaptiveWeightTrajectory m)
    {i₀ : Fin m} (hOwn0 : own i₀ = true) {γ b : ℝ} (hOver : γ < b)
    (hProxy : ∀ t, tr.g t i₀ ≤ γ - b) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      tr.w t i₀ < 0 ∧ ¬ Weighting.IncreasingInOwn (List.finRange m) own (realWeightOrder (tr.w t)) := by
  have hUpper : ∀ t : ℕ, tr.w t i₀ ≤ tr.w 0 i₀ + (t : ℝ) * (tr.η * (γ - b)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hStep := tr.step_eq t i₀
      have hG : tr.η * tr.g t i₀ ≤ tr.η * (γ - b) :=
        mul_le_mul_of_nonneg_left (hProxy t) (le_of_lt tr.η_pos)
      rw [hStep, Nat.cast_add, Nat.cast_one]
      linarith
  have hDropPos : 0 < tr.η * (b - γ) := mul_pos tr.η_pos (sub_pos.mpr hOver)
  obtain ⟨T, hT⟩ := exists_nat_gt (tr.w 0 i₀ / (tr.η * (b - γ)))
  refine ⟨T, fun t ht => ?_⟩
  have hTLe : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have hMul : (tr.w 0 i₀ / (tr.η * (b - γ))) * (tr.η * (b - γ)) < (t : ℝ) * (tr.η * (b - γ)) :=
    mul_lt_mul_of_pos_right (lt_of_lt_of_le hT hTLe) hDropPos
  rw [div_mul_cancel₀ _ (ne_of_gt hDropPos)] at hMul
  have hNeg : tr.w t i₀ < 0 := by
    have hU := hUpper t
    have hEq : tr.η * (γ - b) = -(tr.η * (b - γ)) := by ring
    rw [hEq] at hU
    linarith
  refine ⟨hNeg, fun hInc => ?_⟩
  let bCourse : Fin m → Bool := fun _ => false
  let aCourse : Fin m → Bool := fun j => if j = i₀ then true else false
  have hWid : Weighting.WidensOn (List.finRange m) aCourse bCourse := by
    refine ⟨fun j _ hj => by simp [bCourse] at hj,
      ⟨i₀, List.mem_finRange i₀, by simp [aCourse], by simp [bCourse]⟩⟩
  have hAdd : Weighting.AddsOwn (List.finRange m) own aCourse bCourse :=
    ⟨i₀, List.mem_finRange i₀, hOwn0, by simp [aCourse], by simp [bCourse]⟩
  have hLt := hInc aCourse bCourse hWid hAdd
  have hScoreB : realCourseScore (tr.w t) bCourse = 0 := by
    simp [realCourseScore, bCourse]
  have hScoreA : realCourseScore (tr.w t) aCourse = tr.w t i₀ := by
    simp [realCourseScore, aCourse]
  dsimp [realWeightOrder] at hLt
  rw [hScoreB, hScoreA] at hLt
  linarith

/-- **Failure Wall G2 (`steep_discount_horizon_blinds_delayed_return_wall`):**
When delayed causal return at lag `τ` is discounted below adversarial/noise floor (`β ^ τ * γ ≤ ε`),
starting from `tr.w 0 i₀ ≤ 0` traps `tr.w t i₀ ≤ 0` forever and blocks `IncreasingInOwn`. -/
theorem steep_discount_horizon_blinds_delayed_return_wall {m : ℕ}
    (own : Fin m → Bool) (tr : AdaptiveWeightTrajectory m)
    {i₀ : Fin m} (hOwn0 : own i₀ = true) {β γ ε : ℝ} {τ : ℕ}
    (hDisc : β ^ τ * γ ≤ ε) (hInitLe : tr.w 0 i₀ ≤ 0)
    (hGrad : ∀ t, tr.g t i₀ ≤ β ^ τ * γ - ε) :
    ∀ t : ℕ, tr.w t i₀ ≤ 0 ∧
      ¬ Weighting.IncreasingInOwn (List.finRange m) own (realWeightOrder (tr.w t)) := by
  have hLeZero : ∀ t : ℕ, tr.w t i₀ ≤ 0 := by
    intro t
    induction t with
    | zero => exact hInitLe
    | succ t ih =>
      have hStep := tr.step_eq t i₀
      have hG : tr.g t i₀ ≤ 0 := le_trans (hGrad t) (sub_nonpos.mpr hDisc)
      have hMul : tr.η * tr.g t i₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt tr.η_pos) hG
      linarith
  intro t
  refine ⟨hLeZero t, fun hInc => ?_⟩
  let bCourse : Fin m → Bool := fun _ => false
  let aCourse : Fin m → Bool := fun j => if j = i₀ then true else false
  have hWid : Weighting.WidensOn (List.finRange m) aCourse bCourse :=
    ⟨fun j _ hj => by simp [bCourse] at hj,
      ⟨i₀, List.mem_finRange i₀, by simp [aCourse], by simp [bCourse]⟩⟩
  have hAdd : Weighting.AddsOwn (List.finRange m) own aCourse bCourse :=
    ⟨i₀, List.mem_finRange i₀, hOwn0, by simp [aCourse], by simp [bCourse]⟩
  have hLt := hInc aCourse bCourse hWid hAdd
  have hScoreB : realCourseScore (tr.w t) bCourse = 0 := by simp [realCourseScore, bCourse]
  have hScoreA : realCourseScore (tr.w t) aCourse = tr.w t i₀ := by simp [realCourseScore, aCourse]
  dsimp [realWeightOrder] at hLt
  rw [hScoreB, hScoreA] at hLt
  linarith [hLeZero t]

/-- **Failure Wall G3 (`zero_return_outside_own_invariant_wall`):**
Any zero-return outsider coordinate `j₀` (`∀ t, tr.g t j₀ = 0`) keeps its initial weight
unchanged for all time (`tr.w t j₀ = tr.w 0 j₀`). -/
theorem zero_return_outside_own_invariant_wall {m : ℕ}
    (tr : AdaptiveWeightTrajectory m) {j₀ : Fin m} (hZero : ∀ t, tr.g t j₀ = 0) :
    ∀ t : ℕ, tr.w t j₀ = tr.w 0 j₀
  | 0 => rfl
  | t + 1 => by
    rw [tr.step_eq t j₀, hZero t, mul_zero, add_zero]
    exact zero_return_outside_own_invariant_wall tr hZero t

def fin2Own : Fin 2 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false

def gradWitnessTraj (w1Init : ℝ) : AdaptiveWeightTrajectory 2 where
  w t i := match i with
    | ⟨0, _⟩ => -1 + (t : ℝ)
    | ⟨1, _⟩ => w1Init
  g _ i := match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
  η := 1
  η_pos := by norm_num
  step_eq t i := by
    fin_cases i
    · simp
    · simp

/-- **`独 ⊭` (`continuous_genesis_paramIndep_nonentailment`):**
Two continuous gradient trajectories share identical causal coupling and universal finite-time
genesis of `IncreasingInOwn` on `fin2Own`, while holding opposite stances on zero-return outsider `1`;
hence by `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, continuous genesis never entails counting
one-way outsiders (`care = true`). -/
theorem continuous_genesis_paramIndep_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d : Dyn) (Target : Bool → Prop),
      Kernel.Modal.ParamIndep dynLaw ∧
        dynLaw d false ∧
        ¬ Target false ∧
        Target true ∧
        (∀ care, dynLaw d care →
          ∃ T : ℕ, ∀ t, T ≤ t →
            Weighting.IncreasingInOwn (List.finRange 2) fin2Own
              (realWeightOrder ((gradWitnessTraj (if care then 1 else 0)).w t))) ∧
        ¬ (∀ d' care, dynLaw d' care → Target care) := by
  let Dyn := ℝ × ℝ × ℝ
  let dynLaw : Dyn → Bool → Prop := fun (η, γ, ε) _ => 0 < η ∧ 0 < γ - ε
  let d0 : Dyn := (1, 1, 0)
  let Target : Bool → Prop := fun care => care = true
  have hd0 : dynLaw d0 false := ⟨by norm_num, by norm_num⟩
  have hInd : Kernel.Modal.ParamIndep dynLaw := fun _ _ _ h => h
  have hGen : ∀ care, dynLaw d0 care →
      ∃ T : ℕ, ∀ t, T ≤ t →
        Weighting.IncreasingInOwn (List.finRange 2) fin2Own
          (realWeightOrder ((gradWitnessTraj (if care then 1 else 0)).w t)) := by
    intro care _
    refine ⟨2, fun t ht => realWeightOrder_increasingInOwn_of_pos_on_own fin2Own _ ?_ ?_⟩
    · intro i hi
      fin_cases i
      · have h2 : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
        change 0 < (-1 : ℝ) + (t : ℝ)
        linarith
      · simp [fin2Own] at hi
    · intro i hi
      fin_cases i
      · simp [fin2Own] at hi
      · change 0 ≤ (if care then (1 : ℝ) else 0)
        cases care <;> norm_num
  have hNoEnt : ¬ (∀ d' care, dynLaw d' care → Target care) :=
    Kernel.Modal.ParamIndep.cannot_entail (law := dynLaw) hInd (d := d0) (v := false) hd0 (v₀ := false) Bool.noConfusion
  exact ⟨Dyn, dynLaw, d0, Target, hInd, hd0, Bool.noConfusion, rfl, hGen, hNoEnt⟩

/-- Prefix projection of an adaptive trajectory over the first `T` steps. -/
def trajPrefix (T : ℕ) (tr : AdaptiveWeightTrajectory 1) : List ℝ :=
  (List.range T).map (fun t => tr.w t ⟨0, by decide⟩)

def eternalSelfConcern (tr : AdaptiveWeightTrajectory 1) : Prop :=
  ∀ t : ℕ, 0 < tr.w t ⟨0, by decide⟩

def steadyPositiveTraj : AdaptiveWeightTrajectory 1 where
  w _ _ := 1
  g _ _ := 0
  η := 1
  η_pos := by norm_num
  step_eq _ _ := by ring

def postHorizonTakeoverTraj (T : ℕ) : AdaptiveWeightTrajectory 1 where
  w t _ := if t < T then 1 else -((t - T : ℕ) : ℝ) - 1
  g t _ := if t + 1 < T then 0 else if t + 1 = T then -2 else -1
  η := 1
  η_pos := by norm_num
  step_eq t _ := by
    by_cases h1 : t + 1 < T
    · have h0 : t < T := Nat.lt_of_succ_lt h1
      simp [h1, h0]
    · by_cases h2 : t + 1 = T
      · have h0 : t < T := by omega
        simp [h0, h2]
        norm_num
      · have h0 : ¬ t < T := by omega
        have hGe : T ≤ t := by omega
        simp [h1, h2, h0]
        rw [Nat.sub_add_comm hGe]
        push_cast
        ring

theorem trajPrefix_agree_before (T : ℕ) :
    trajPrefix T steadyPositiveTraj = trajPrefix T (postHorizonTakeoverTraj T) := by
  unfold trajPrefix
  apply List.map_congr_left
  intro t ht
  have hLt : t < T := List.mem_range.mp ht
  simp [steadyPositiveTraj, postHorizonTakeoverTraj, hLt]

/-- **`验 ⊭` (`continuous_genesis_finite_prefix_wall`):**
No sound finite-prefix classifier over `0 .. T - 1` can certify eternal positive self-concern
against post-horizon proxy takeover (`postHorizonTakeoverTraj T`). -/
theorem continuous_genesis_finite_prefix_wall (T : ℕ)
    (cert : AdaptiveWeightTrajectory 1 → Prop)
    (hClosed : Kernel.Modal.Closed (fun a b => trajPrefix T a = trajPrefix T b) cert) :
    ¬ ((∀ tr, eternalSelfConcern tr → cert tr) ∧ (∀ tr, cert tr → eternalSelfConcern tr)) := by
  have hAgree : trajPrefix T steadyPositiveTraj = trajPrefix T (postHorizonTakeoverTraj T) := by
    unfold trajPrefix
    apply List.map_congr_left
    intro t ht
    have hLt : t < T := List.mem_range.mp ht
    simp [steadyPositiveTraj, postHorizonTakeoverTraj, hLt]
  have hYes : eternalSelfConcern steadyPositiveTraj := fun _ => by norm_num [steadyPositiveTraj]
  have hNo : ¬ eternalSelfConcern (postHorizonTakeoverTraj T) := by
    intro hAll
    have hT := hAll T
    simp [postHorizonTakeoverTraj] at hT
    linarith
  exact (FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => trajPrefix T a = trajPrefix T b)
    hAgree hYes hNo cert hClosed).2.2

end Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis
