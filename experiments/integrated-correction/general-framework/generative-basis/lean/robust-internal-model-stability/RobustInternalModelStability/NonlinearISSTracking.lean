import OperationalSpace.WillemsDissipative
import Becoming.Viability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Nonlinear Quadratic-ISS Small-Gain Tracking & Eternal Viability (Pillar C)

Couples two discrete-time nonlinear (relational) input-to-state stable (ISS) subsystems in
cross-feedback under bounded external disturbances `|d t| ≤ ε`, using the division-free
Willems small-gain weight `OperationalSpace.Willems.smallGainWeight₂ γ₁ γ₂ = (1 + γ₁ ^ 2) / (1 + γ₂ ^ 2)`.

Under strict small-gain `γ₁ * γ₂ < 1` and explicit output coercivity
`0 ≤ W x ≤ b * (y₁ ^ 2 + y₂ ^ 2)` (`b > 0`), we set:
- `a := (1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2) > 0`,
- `lam := min 1 (a / b) ∈ (0, 1]`,
- `K := κ₁ + smallGainWeight₂ γ₁ γ₂ * κ₂ ≥ 0`,
- `R_inf := K * ε ^ 2 / lam ≥ 0`,

and prove (`iss_small_gain_tracking_and_viability`):
1. One-step ISS storage contraction `W(x') ≤ (1 - lam) * W(x) + K * ε ^ 2`.
2. Finite-time decay envelope `W(x_t) ≤ (1 - lam) ^ t * W(x_0) + (1 - (1 - lam) ^ t) * R_inf`.
3. Eternal `Becoming.Viability.Kernel` on every sublevel `R ≥ R_inf` via a zero-supply
   `OperationalSpace.Willems.RelDissipative` excess storage, paired with non-deadlocked
   continuing admissible runs for every bounded disturbance stream `|d t| ≤ ε`.
4. Uniform boundedness (`Filter.IsBoundedUnder`) AND non-vacuous asymptotic tracking bound
   `∀ η > 0, ∀ᶠ t in atTop, ‖trackErr (r.state t)‖ ≤ √(k * K / lam) * ε + η` whenever
   `‖trackErr x‖ ^ 2 ≤ k * W x`.

Scope & Limitations:
- Output coercivity `W ≤ b * (y₁ ^ 2 + y₂ ^ 2)` is required explicitly so that output
  dissipation `-a * (y₁ ^ 2 + y₂ ^ 2)` yields geometric storage decay `-lam * W`; without
  coercivity, unobservable internal modes can fail to contract.
- The strict threshold `γ₁ * γ₂ < 1` is sharp: `SynthesisAndWalls.small_gain_and_perturbation_escape_wall`
  exhibits exponential divergence whenever `γ₁ * γ₂ > 1`.
-/

namespace RobustInternalModelStability

open OperationalSpace.Willems
open Filter

section NonlinearISS

variable {X₁ X₂ E_err : Type*}

/-- A discrete-time nonlinear (relational) subsystem satisfying a quadratic ISS dissipation
inequality `V(x') - V(x) ≤ γ ^ 2 * u ^ 2 - (out x) ^ 2 + κ * d ^ 2` with nonnegative storage
`V ≥ 0`, `L₂`-gain `γ ≥ 0`, and disturbance gain `κ ≥ 0`. -/
structure QuadISSSubsystem (X : Type*) where
  step : X → ℝ → ℝ → X → Prop
  out : X → ℝ
  storage : X → ℝ
  gain : ℝ
  distGain : ℝ
  gain_nonneg : 0 ≤ gain
  distGain_nonneg : 0 ≤ distGain
  storage_nonneg : ∀ x, 0 ≤ storage x
  iss_step : ∀ x u d x', step x u d x' →
    storage x' - storage x ≤ gain ^ 2 * u ^ 2 - (out x) ^ 2 + distGain * d ^ 2

/-- Weighted composite ISS storage `V₁(x₁) + smallGainWeight₂ γ₁ γ₂ * V₂(x₂)`. -/
noncomputable def issTotalStorage (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂)
    (x : X₁ × X₂) : ℝ :=
  S₁.storage x.1 + smallGainWeight₂ S₁.gain S₂.gain * S₂.storage x.2

/-- The composite ISS storage is everywhere nonnegative. -/
theorem issTotalStorage_nonneg (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂)
    (x : X₁ × X₂) : 0 ≤ issTotalStorage S₁ S₂ x := by
  unfold issTotalStorage
  exact add_nonneg (S₁.storage_nonneg x.1)
    (mul_nonneg (smallGainWeight₂_nonneg S₁.gain S₂.gain) (S₂.storage_nonneg x.2))

/-- Cross-feedback coupled transition process of two `QuadISSSubsystem`s driven by admissible
disturbances `|d| ≤ ε`. -/
def issCoupledProcess (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂) (ε : ℝ) :
    Generative.Process (X₁ × X₂) ℝ :=
  ⟨fun x d x' =>
    |d| ≤ ε ∧ S₁.step x.1 (S₂.out x.2) d x'.1 ∧ S₂.step x.2 (S₁.out x.1) d x'.2⟩

/-- Exact output-dissipation coefficient `a = (1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2)`. -/
noncomputable def issMarginCoeff (γ₁ γ₂ : ℝ) : ℝ :=
  (1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2)

/-- Effective geometric contraction rate `lam = min 1 (a / b) ∈ (0, 1]`. -/
noncomputable def issDecayRate (γ₁ γ₂ b : ℝ) : ℝ :=
  min 1 (issMarginCoeff γ₁ γ₂ / b)

/-- Weighted disturbance gain `K = κ₁ + smallGainWeight₂ γ₁ γ₂ * κ₂`. -/
noncomputable def issTotalDistGain (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂) : ℝ :=
  S₁.distGain + smallGainWeight₂ S₁.gain S₂.gain * S₂.distGain

/-- Asymptotic ISS invariant-ball radius `R_inf = K * ε ^ 2 / lam`. -/
noncomputable def issAsymptoticRadius (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂)
    (b ε : ℝ) : ℝ :=
  issTotalDistGain S₁ S₂ * ε ^ 2 / issDecayRate S₁.gain S₂.gain b

/-- Under strict small-gain `0 ≤ γ₁, 0 ≤ γ₂, γ₁ * γ₂ < 1`, the output dissipation coefficient
`a` is strictly positive. -/
theorem issMarginCoeff_pos {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ < 1) :
    0 < issMarginCoeff γ₁ γ₂ := by
  unfold issMarginCoeff
  have hnn : 0 ≤ γ₁ * γ₂ := mul_nonneg hγ₁ hγ₂
  have hsq : (γ₁ * γ₂) ^ 2 < 1 := by nlinarith
  have hnum : 0 < 1 - (γ₁ * γ₂) ^ 2 := sub_pos.mpr hsq
  have hden : 0 < 1 + γ₂ ^ 2 := by positivity
  exact div_pos hnum hden

/-- Under strict small-gain and positive coercivity constant `b > 0`, `lam ∈ (0, 1]`. -/
theorem issDecayRate_bounds {γ₁ γ₂ b : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hProd : γ₁ * γ₂ < 1) (hb : 0 < b) :
    0 < issDecayRate γ₁ γ₂ b ∧ issDecayRate γ₁ γ₂ b ≤ 1 := by
  unfold issDecayRate
  refine ⟨lt_min zero_lt_one (div_pos (issMarginCoeff_pos hγ₁ hγ₂ hProd) hb), min_le_left _ _⟩

/-- `lam * b ≤ a` directly from `lam = min 1 (a / b)`. -/
theorem issDecayRate_mul_le {γ₁ γ₂ b : ℝ} (hb : 0 < b) :
    issDecayRate γ₁ γ₂ b * b ≤ issMarginCoeff γ₁ γ₂ := by
  have hle : issDecayRate γ₁ γ₂ b ≤ issMarginCoeff γ₁ γ₂ / b := min_le_right _ _
  exact (le_div_iff₀ hb).mp hle

/-- The weighted disturbance gain `K` is nonnegative. -/
theorem issTotalDistGain_nonneg (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂) :
    0 ≤ issTotalDistGain S₁ S₂ :=
  add_nonneg S₁.distGain_nonneg
    (mul_nonneg (smallGainWeight₂_nonneg S₁.gain S₂.gain) S₂.distGain_nonneg)

/-- The asymptotic ISS radius `R_inf` is nonnegative whenever `0 < lam`. -/
theorem issAsymptoticRadius_nonneg (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂)
    {b : ℝ} (hProd : S₁.gain * S₂.gain < 1) (hb : 0 < b) (ε : ℝ) :
    0 ≤ issAsymptoticRadius S₁ S₂ b ε := by
  unfold issAsymptoticRadius
  have hlam : 0 < issDecayRate S₁.gain S₂.gain b :=
    (issDecayRate_bounds S₁.gain_nonneg S₂.gain_nonneg hProd hb).1
  exact div_nonneg (mul_nonneg (issTotalDistGain_nonneg S₁ S₂) (sq_nonneg ε)) hlam.le

/-- **One-Step ISS Storage Contraction:**
Along every step of `issCoupledProcess S₁ S₂ ε`, weighted storage contracts as
`W(x') ≤ (1 - lam) * W(x) + K * ε ^ 2`. -/
theorem iss_one_step_contraction (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂)
    {b ε : ℝ} (hProd : S₁.gain * S₂.gain < 1) (hb : 0 < b) (hε : 0 ≤ ε)
    (hCoerc : ∀ x : X₁ × X₂,
      issTotalStorage S₁ S₂ x ≤ b * ((S₁.out x.1) ^ 2 + (S₂.out x.2) ^ 2))
    {x x' : X₁ × X₂} {d : ℝ} (hstep : (issCoupledProcess S₁ S₂ ε).step x d x') :
    issTotalStorage S₁ S₂ x' ≤
      (1 - issDecayRate S₁.gain S₂.gain b) * issTotalStorage S₁ S₂ x +
        issTotalDistGain S₁ S₂ * ε ^ 2 := by
  rcases hstep with ⟨hd, hstep₁, hstep₂⟩
  set w₂ : ℝ := smallGainWeight₂ S₁.gain S₂.gain
  set y₁ : ℝ := S₁.out x.1
  set y₂ : ℝ := S₂.out x.2
  have hw₂ : 0 ≤ w₂ := smallGainWeight₂_nonneg S₁.gain S₂.gain
  have h1 := S₁.iss_step x.1 y₂ d x'.1 hstep₁
  have h2 := S₂.iss_step x.2 y₁ d x'.2 hstep₂
  have h2w : w₂ * (S₂.storage x'.2 - S₂.storage x.2) ≤
      w₂ * (S₂.gain ^ 2 * y₁ ^ 2 - y₂ ^ 2 + S₂.distGain * d ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hw₂
  have hCancel := quadratic_small_gain_supply_eq S₁.gain S₂.gain y₁ y₂
  have hSum : issTotalStorage S₁ S₂ x' - issTotalStorage S₁ S₂ x ≤
      -issMarginCoeff S₁.gain S₂.gain * (y₁ ^ 2 + y₂ ^ 2) +
        issTotalDistGain S₁ S₂ * d ^ 2 := by
    unfold issTotalStorage issMarginCoeff issTotalDistGain
    linarith
  have hlam_pos : 0 < issDecayRate S₁.gain S₂.gain b :=
    (issDecayRate_bounds S₁.gain_nonneg S₂.gain_nonneg hProd hb).1
  have hCoercScaled :
      issDecayRate S₁.gain S₂.gain b * issTotalStorage S₁ S₂ x ≤
        issMarginCoeff S₁.gain S₂.gain * (y₁ ^ 2 + y₂ ^ 2) :=
    calc issDecayRate S₁.gain S₂.gain b * issTotalStorage S₁ S₂ x
        ≤ issDecayRate S₁.gain S₂.gain b * (b * (y₁ ^ 2 + y₂ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hCoerc x) hlam_pos.le
      _ = (issDecayRate S₁.gain S₂.gain b * b) * (y₁ ^ 2 + y₂ ^ 2) := by ring
      _ ≤ issMarginCoeff S₁.gain S₂.gain * (y₁ ^ 2 + y₂ ^ 2) :=
            mul_le_mul_of_nonneg_right (issDecayRate_mul_le hb) (by positivity)
  have hd2 : d ^ 2 ≤ ε ^ 2 := by
    have habs : |d| ^ 2 ≤ ε ^ 2 := by nlinarith [abs_nonneg d]
    rwa [sq_abs] at habs
  have hDist : issTotalDistGain S₁ S₂ * d ^ 2 ≤ issTotalDistGain S₁ S₂ * ε ^ 2 :=
    mul_le_mul_of_nonneg_left hd2 (issTotalDistGain_nonneg S₁ S₂)
  linarith

/-- Zero-supply Willems `RelDissipative` component on excess storage `max (W x) R` for any
threshold `R ≥ R_inf`, connecting ISS sublevel invariance directly to
`OperationalSpace.Willems.RelDissipative`. -/
noncomputable def issExcessRelDissipative (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂)
    {b ε R : ℝ} (hProd : S₁.gain * S₂.gain < 1) (hb : 0 < b) (hε : 0 ≤ ε)
    (hCoerc : ∀ x : X₁ × X₂,
      issTotalStorage S₁ S₂ x ≤ b * ((S₁.out x.1) ^ 2 + (S₂.out x.2) ^ 2))
    (hR : issAsymptoticRadius S₁ S₂ b ε ≤ R) :
    RelDissipative (X₁ × X₂) ℝ Unit where
  step := (issCoupledProcess S₁ S₂ ε).step
  out := fun _ _ => ()
  storage := fun x => max (issTotalStorage S₁ S₂ x) R
  supplyRate := fun _ _ => 0
  dissipative := fun x d x' hstep => by
    have hcon := iss_one_step_contraction S₁ S₂ hProd hb hε hCoerc hstep
    obtain ⟨hlam_pos, hlam_le⟩ := issDecayRate_bounds S₁.gain_nonneg S₂.gain_nonneg hProd hb
    set lam := issDecayRate S₁.gain S₂.gain b
    set Rinf := issAsymptoticRadius S₁ S₂ b ε
    have hKeq : issTotalDistGain S₁ S₂ * ε ^ 2 = lam * Rinf := by
      dsimp only [Rinf, issAsymptoticRadius, lam]
      exact (mul_div_cancel₀ _ (ne_of_gt hlam_pos)).symm
    have hNextLe : issTotalStorage S₁ S₂ x' ≤ max (issTotalStorage S₁ S₂ x) R := by
      have h1 : (1 - lam) * issTotalStorage S₁ S₂ x ≤
          (1 - lam) * max (issTotalStorage S₁ S₂ x) R :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hlam_le)
      have h2 : lam * Rinf ≤ lam * max (issTotalStorage S₁ S₂ x) R :=
        mul_le_mul_of_nonneg_left (le_trans hR (le_max_right _ _)) hlam_pos.le
      linarith
    have hMax : max (issTotalStorage S₁ S₂ x') R ≤ max (issTotalStorage S₁ S₂ x) R :=
      max_le hNextLe (le_max_right _ _)
    linarith

/-- Finite-time geometric decay envelope along every run of `issCoupledProcess S₁ S₂ ε`. -/
theorem iss_finite_time_storage_bound (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂)
    {b ε : ℝ} (hProd : S₁.gain * S₂.gain < 1) (hb : 0 < b) (hε : 0 ≤ ε)
    (hCoerc : ∀ x : X₁ × X₂,
      issTotalStorage S₁ S₂ x ≤ b * ((S₁.out x.1) ^ 2 + (S₂.out x.2) ^ 2))
    (r : Becoming.Run (issCoupledProcess S₁ S₂ ε)) :
    ∀ t : ℕ,
      issTotalStorage S₁ S₂ (r.state t) ≤
        (1 - issDecayRate S₁.gain S₂.gain b) ^ t * issTotalStorage S₁ S₂ (r.state 0) +
          (1 - (1 - issDecayRate S₁.gain S₂.gain b) ^ t) * issAsymptoticRadius S₁ S₂ b ε := by
  obtain ⟨hlam_pos, hlam_le⟩ := issDecayRate_bounds S₁.gain_nonneg S₂.gain_nonneg hProd hb
  set lam := issDecayRate S₁.gain S₂.gain b
  set Rinf := issAsymptoticRadius S₁ S₂ b ε
  have hKeq : issTotalDistGain S₁ S₂ * ε ^ 2 = lam * Rinf := by
    dsimp only [Rinf, issAsymptoticRadius, lam]
    exact (mul_div_cancel₀ _ (ne_of_gt hlam_pos)).symm
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hcon := iss_one_step_contraction S₁ S₂ hProd hb hε hCoerc (r.step t)
    have h1 : (1 - lam) * issTotalStorage S₁ S₂ (r.state t) ≤
        (1 - lam) * ((1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0) +
          (1 - (1 - lam) ^ t) * Rinf) :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hlam_le)
    have hAlg :
        (1 - lam) * ((1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0) +
            (1 - (1 - lam) ^ t) * Rinf) + lam * Rinf =
          (1 - lam) ^ (t + 1) * issTotalStorage S₁ S₂ (r.state 0) +
            (1 - (1 - lam) ^ (t + 1)) * Rinf := by
      rw [pow_succ']
      ring
    linarith

/-- Given one-step seriality for admissible disturbances `|d| ≤ ε`, every bounded disturbance
sequence `d : ℕ → ℝ` and every initial state `x₀` generates an explicit continuing admissible
`Becoming.Run` of `issCoupledProcess S₁ S₂ ε`. -/
theorem iss_exists_continuing_run (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂)
    {ε : ℝ}
    (hSerial : ∀ x : X₁ × X₂, ∀ d : ℝ, |d| ≤ ε →
      ∃ x' : X₁ × X₂, S₁.step x.1 (S₂.out x.2) d x'.1 ∧ S₂.step x.2 (S₁.out x.1) d x'.2)
    (x₀ : X₁ × X₂) (d : ℕ → ℝ) (hd : ∀ t : ℕ, |d t| ≤ ε) :
    ∃ r : Becoming.Run (issCoupledProcess S₁ S₂ ε),
      r.state 0 = x₀ ∧ ∀ t : ℕ, r.act t = d t := by
  let chooseNext : (X₁ × X₂) → (t : ℕ) → X₁ × X₂ :=
    fun x t => Classical.choose (hSerial x (d t) (hd t))
  let states : ℕ → X₁ × X₂ :=
    Nat.rec x₀ (fun t cur => chooseNext cur t)
  refine ⟨⟨states, d, fun t => ?_⟩, rfl, fun _ => rfl⟩
  have hSpec := Classical.choose_spec (hSerial (states t) (d t) (hd t))
  exact ⟨hd t, hSpec.1, hSpec.2⟩

/-- **Pillar C (Nonlinear Quadratic-ISS Small-Gain Tracking & Eternal Viability):**
For two cross-coupled quadratic-ISS subsystems satisfying strict small-gain `γ₁ * γ₂ < 1`,
output coercivity `W ≤ b * (y₁ ^ 2 + y₂ ^ 2)` (`b > 0`), tracking error domination
`‖trackErr x‖ ^ 2 ≤ k * W x` (`k ≥ 0`), admissible disturbance bound `ε ≥ 0`, and seriality:
1. Effective contraction rate `lam = min 1 (a / b) ∈ (0, 1]`.
2. One-step ISS storage contraction `W(x') ≤ (1 - lam) * W(x) + K * ε ^ 2`.
3. Eternal `Becoming.Viability.Kernel` on every sublevel `R ≥ R_inf = K * ε ^ 2 / lam`
   (certified via the zero-supply Willems component `issExcessRelDissipative`).
4. Non-deadlocked continuing admissible runs for every bounded disturbance stream `|d t| ≤ ε`.
5. For EVERY run: finite-time geometric decay envelope, uniform boundedness
   (`Filter.IsBoundedUnder`), AND non-vacuous asymptotic tracking bound
   `∀ η > 0, ∀ᶠ t in atTop, ‖trackErr (r.state t)‖ ≤ √(k * K / lam) * ε + η`. -/
theorem iss_small_gain_tracking_and_viability
    [NormedAddCommGroup E_err]
    (S₁ : QuadISSSubsystem X₁) (S₂ : QuadISSSubsystem X₂)
    {b ε k R : ℝ}
    (hProd : S₁.gain * S₂.gain < 1) (hb : 0 < b) (hε : 0 ≤ ε) (hk : 0 ≤ k)
    (hCoerc : ∀ x : X₁ × X₂,
      issTotalStorage S₁ S₂ x ≤ b * ((S₁.out x.1) ^ 2 + (S₂.out x.2) ^ 2))
    (trackErr : X₁ × X₂ → E_err)
    (hErr : ∀ x : X₁ × X₂, ‖trackErr x‖ ^ 2 ≤ k * issTotalStorage S₁ S₂ x)
    (hR : issAsymptoticRadius S₁ S₂ b ε ≤ R)
    {guard : (X₁ × X₂) → Prop}
    (hGuard : ∀ x : X₁ × X₂, issTotalStorage S₁ S₂ x ≤ R → guard x)
    (hSerial : ∀ x : X₁ × X₂, ∀ d : ℝ, |d| ≤ ε →
      ∃ x' : X₁ × X₂, S₁.step x.1 (S₂.out x.2) d x'.1 ∧ S₂.step x.2 (S₁.out x.1) d x'.2)
    {x₀ : X₁ × X₂} (hInit : issTotalStorage S₁ S₂ x₀ ≤ R) :
    let lam := issDecayRate S₁.gain S₂.gain b
    let K := issTotalDistGain S₁ S₂
    let Rinf := issAsymptoticRadius S₁ S₂ b ε
    (0 < lam ∧ lam ≤ 1) ∧
    (∀ x d x', (issCoupledProcess S₁ S₂ ε).step x d x' →
        issTotalStorage S₁ S₂ x' ≤ (1 - lam) * issTotalStorage S₁ S₂ x + K * ε ^ 2) ∧
    Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ ε) guard x₀ ∧
    (∀ d : ℕ → ℝ, (∀ t : ℕ, |d t| ≤ ε) →
        ∃ r : Becoming.Run (issCoupledProcess S₁ S₂ ε),
          r.state 0 = x₀ ∧ (∀ t : ℕ, r.act t = d t) ∧
          ∀ t : ℕ, issTotalStorage S₁ S₂ (r.state t) ≤ R ∧ guard (r.state t)) ∧
    (∀ r : Becoming.Run (issCoupledProcess S₁ S₂ ε),
        (∀ t : ℕ, issTotalStorage S₁ S₂ (r.state t) ≤
            (1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0) +
              (1 - (1 - lam) ^ t) * Rinf) ∧
        IsBoundedUnder (· ≤ ·) atTop (fun t : ℕ => ‖trackErr (r.state t)‖) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop,
          ‖trackErr (r.state t)‖ ≤ Real.sqrt (k * K / lam) * ε + η) := by
  intro lam K Rinf
  obtain ⟨hlam_pos, hlam_le⟩ := issDecayRate_bounds S₁.gain_nonneg S₂.gain_nonneg hProd hb
  have hOneStep : ∀ x d x', (issCoupledProcess S₁ S₂ ε).step x d x' →
      issTotalStorage S₁ S₂ x' ≤ (1 - lam) * issTotalStorage S₁ S₂ x + K * ε ^ 2 :=
    fun _ _ _ hstep => iss_one_step_contraction S₁ S₂ hProd hb hε hCoerc hstep
  let excessComp := issExcessRelDissipative S₁ S₂ hProd hb hε hCoerc hR
  have hExcessStep : ∀ x d x', (issCoupledProcess S₁ S₂ ε).step x d x' →
      max (issTotalStorage S₁ S₂ x') R ≤ max (issTotalStorage S₁ S₂ x) R :=
    fun x d x' hstep =>
      excessComp.storage_step_le_of_nonpos_supply (Allowed := fun _ _ => True)
        (fun _ _ _ => le_rfl) ⟨trivial, hstep⟩
  have hSubCert : Becoming.Viability.Certificate (issCoupledProcess S₁ S₂ ε)
      (fun x => issTotalStorage S₁ S₂ x ≤ R)
      (fun x => max (issTotalStorage S₁ S₂ x) R ≤ R) :=
    ⟨fun x hx => le_trans (le_max_left _ _) hx,
     fun x d x' hstep hx => le_trans (hExcessStep x d x' hstep) hx⟩
  have hSubKern : Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ ε)
      (fun x => issTotalStorage S₁ S₂ x ≤ R) x₀ :=
    hSubCert.kernel (max_le hInit le_rfl)
  have hKern : Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ ε) guard x₀ :=
    hSubKern.mono hGuard
  have hCont : ∀ d : ℕ → ℝ, (∀ t : ℕ, |d t| ≤ ε) →
      ∃ r : Becoming.Run (issCoupledProcess S₁ S₂ ε),
        r.state 0 = x₀ ∧ (∀ t : ℕ, r.act t = d t) ∧
        ∀ t : ℕ, issTotalStorage S₁ S₂ (r.state t) ≤ R ∧ guard (r.state t) := by
    intro d hd
    obtain ⟨r, hr0, hract⟩ := iss_exists_continuing_run S₁ S₂ hSerial x₀ d hd
    refine ⟨r, hr0, hract, fun t => ?_⟩
    have hsub : issTotalStorage S₁ S₂ (r.state t) ≤ R :=
      (hr0 ▸ hSubKern : Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ ε)
        (fun x => issTotalStorage S₁ S₂ x ≤ R) (r.state 0)).run r t
    exact ⟨hsub, hGuard (r.state t) hsub⟩
  have hRunBounds : ∀ r : Becoming.Run (issCoupledProcess S₁ S₂ ε),
      (∀ t : ℕ, issTotalStorage S₁ S₂ (r.state t) ≤
          (1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0) +
            (1 - (1 - lam) ^ t) * Rinf) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t : ℕ => ‖trackErr (r.state t)‖) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop,
        ‖trackErr (r.state t)‖ ≤ Real.sqrt (k * K / lam) * ε + η := by
    intro r
    have hFin : ∀ t : ℕ, issTotalStorage S₁ S₂ (r.state t) ≤
        (1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0) + (1 - (1 - lam) ^ t) * Rinf :=
      iss_finite_time_storage_bound S₁ S₂ hProd hb hε hCoerc r
    have hq_nonneg : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
    have hq_lt : 1 - lam < 1 := by linarith
    have hRinf_nonneg : 0 ≤ Rinf := issAsymptoticRadius_nonneg S₁ S₂ hProd hb ε
    have hW0_nonneg : 0 ≤ issTotalStorage S₁ S₂ (r.state 0) :=
      issTotalStorage_nonneg S₁ S₂ (r.state 0)
    have hUnif : IsBoundedUnder (· ≤ ·) atTop (fun t : ℕ => ‖trackErr (r.state t)‖) := by
      let M : ℝ := max (issTotalStorage S₁ S₂ (r.state 0)) Rinf
      refine isBoundedUnder_of ⟨Real.sqrt (k * M), fun t => ?_⟩
      have hpow_nonneg : 0 ≤ (1 - lam) ^ t := pow_nonneg hq_nonneg t
      have hpow_le : (1 - lam) ^ t ≤ 1 := pow_le_one₀ hq_nonneg hq_lt.le
      have hWt_le_M : issTotalStorage S₁ S₂ (r.state t) ≤ M := by
        have h1 : (1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0) ≤ (1 - lam) ^ t * M :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hpow_nonneg
        have h2 : (1 - (1 - lam) ^ t) * Rinf ≤ (1 - (1 - lam) ^ t) * M :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hpow_le)
        linarith [hFin t]
      have hM_nonneg : 0 ≤ M := le_trans hW0_nonneg (le_max_left _ _)
      have hSq : ‖trackErr (r.state t)‖ ^ 2 ≤ (Real.sqrt (k * M)) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hk hM_nonneg)]
        exact le_trans (hErr (r.state t)) (mul_le_mul_of_nonneg_left hWt_le_M hk)
      have hNorm_nonneg : 0 ≤ ‖trackErr (r.state t)‖ := norm_nonneg _
      have hSqrt_nonneg : 0 ≤ Real.sqrt (k * M) := Real.sqrt_nonneg _
      nlinarith
    have hAsymp : ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop,
        ‖trackErr (r.state t)‖ ≤ Real.sqrt (k * K / lam) * ε + η := by
      intro η hη
      let L : ℝ := Real.sqrt (k * K / lam) * ε
      have hK_nonneg : 0 ≤ K := issTotalDistGain_nonneg S₁ S₂
      have hRad_nonneg : 0 ≤ k * K / lam := div_nonneg (mul_nonneg hk hK_nonneg) hlam_pos.le
      have hL_nonneg : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) hε
      have hL_sq : L ^ 2 = k * Rinf := by
        dsimp only [L, Rinf, issAsymptoticRadius]
        rw [mul_pow, Real.sq_sqrt hRad_nonneg]
        ring
      have hTendsto : Tendsto (fun t : ℕ => k * (1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0))
          atTop (nhds 0) := by
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt
        simpa [mul_zero, zero_mul] using
          (hpow.const_mul k).mul_const (issTotalStorage S₁ S₂ (r.state 0))
      have hEv : ∀ᶠ t : ℕ in atTop,
          k * (1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0) < η ^ 2 :=
        hTendsto.eventually (Iio_mem_nhds (sq_pos_of_pos hη))
      refine hEv.mono fun t ht => ?_
      have hpow_nonneg : 0 ≤ (1 - lam) ^ t := pow_nonneg hq_nonneg t
      have hWt : issTotalStorage S₁ S₂ (r.state t) ≤
          (1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0) + Rinf := by
        have hdrop : (1 - (1 - lam) ^ t) * Rinf ≤ Rinf := by nlinarith
        linarith [hFin t]
      have hErrSq : ‖trackErr (r.state t)‖ ^ 2 ≤ (L + η) ^ 2 := by
        have h1 : ‖trackErr (r.state t)‖ ^ 2 ≤
            k * ((1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0) + Rinf) :=
          le_trans (hErr (r.state t)) (mul_le_mul_of_nonneg_left hWt hk)
        nlinarith
      have hNorm_nonneg : 0 ≤ ‖trackErr (r.state t)‖ := norm_nonneg _
      nlinarith
    exact ⟨hFin, hUnif, hAsymp⟩
  exact ⟨⟨hlam_pos, hlam_le⟩, hOneStep, hKern, hCont, hRunBounds⟩

end NonlinearISS

end RobustInternalModelStability
