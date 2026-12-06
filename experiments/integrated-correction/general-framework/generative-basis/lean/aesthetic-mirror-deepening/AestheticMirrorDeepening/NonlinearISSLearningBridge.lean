import RobustInternalModelStability.NonlinearISSTracking
import RobustInternalModelStability.SynthesisAndWalls
import AestheticCognitionMirror.AestheticCognitiveLearningBridge
import HarmonyAesthetics.SixWordBoundaryFirewall
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall
import Mathlib.Tactic

/-!
# Nonlinear ISS Learning Bridge: Contraction, Disturbance Tube & Sharp Walls (`NonlinearISSLearningBridge`)

HA3 Route A, 6 December 2026. Standard-3-axiom Mathlib L2 module
(`{propext, Classical.choice, Quot.sound}`, zero custom axioms, zero `sorry`) lifting HA2 Track 5's
scalar linear plasticity loop (`AestheticCognitionMirror.AestheticCognitiveLearningBridge` §2)
to coupled nonlinear quadratic-ISS dynamics (`RobustInternalModelStability.NonlinearISSTracking`).

## What is proved
1. `nonlinear_iss_plasticity_contraction_and_tube`: direct package wrapper around
   `RobustInternalModelStability.iss_small_gain_tracking_and_viability` over coupled
   `QuadISSSubsystem`s (`S₁`, `S₂`) under strict nonlinear small-gain `S₁.gain * S₂.gain < 1`,
   output coercivity, and bounded external disturbance `|d| ≤ ε`, yielding one-step geometric
   storage contraction, eternal `Becoming.Viability.Kernel` on every sublevel `R ≥ R_inf`,
   continuing admissible runs, finite-time decay envelope, `Filter.IsBoundedUnder`, and asymptotic
   tracking error bound `‖trackErr (r.state t)‖ ≤ √(k * K / lam) * ε + η`.
2. `saturating_nonlinear_plasticity_witness`: explicit symmetric non-affine rational saturating scalar
   subsystems (`saturatingPhi x := (1 / 2) * x / (1 + x ^ 2)`) satisfying every hypothesis
   of Theorem 1 whenever `4 * |a₁| * |a₂| < 1`, with explicit non-linearity witness
   (`saturatingPhi 2 ≠ 2 * saturatingPhi 1`).
3. `linear_plasticity_sandwich_as_iss_case`: embeds HA2's `plasticityErrorOrbit g e₀` (`0 < g < 2`)
   as a zero-gain `QuadISSSubsystem` (`linearPlasticitySub`), proving geometric storage decay
   alongside HA2's `plasticity_gain_sharp_sandwich` (for `g = 0` and `g > 2`).
4. `nonlinear_iss_sharp_breakdown_walls`: three instance counterexample breakdown walls —
   (a) runaway linear-gain instances exceeding `1` (`γ₁ * γ₂ > 1`), (b) `DualTimescale` frozen slow
   plasticity (`λ = 1`, `ε = 0`) under positive drift `Δ > 0`, and (c) single-step disturbance shock
   exceeding the reserve radius (`R < ε ^ 2` at `c₁ = 1`, `a₁ = a₂ = 0`).
5. `nonlinear_iss_boundary_separations`: `独 ⊭` (`Becoming.EvaluativeIndependence.Independent`
   showing nonlinear ISS parameters never entail `EvalTriple` value targets) and `验 ⊭`
   (sound finite-prefix refuters on `syntheticLossPrefix T` never refute `closedEcho` from HA2).

## Limitations & Failure Walls
What is not proved: (1) empirical correspondence between any live neural optimizer, biological
synapse, or curriculum and the quadratic-ISS coercivity/small-gain hypotheses is outside this
module (Rule 2 correspondence boundary); (2) output coercivity `W ≤ b * (y₁^2 + y₂^2)` is
assumed explicitly so unobservable internal modes cannot escape unseen; (3) the strict small-gain
(`γ₁ * γ₂ < 1`), nonzero plasticity coupling, and bounded-disturbance hypotheses cannot be dropped
globally (`nonlinear_iss_sharp_breakdown_walls` gives instance counterexamples violating `Viability.Kernel`,
without treating the borderline `γ₁ * γ₂ = 1` or intermediate gap between `ε ^ 2` and `R_inf`);
(4) finite passing error logs never certify `RealTracking` (`验 ⊭`), and nonlinear ISS mechanics never
entail evaluative commitments (`独 ⊭`).
-/

namespace AestheticMirrorDeepeningDynamics

open Becoming
open OperationalSpace.Willems
open RobustInternalModelStability
open NeuralCognitiveDynamics.DualTimescale
open AestheticCognitionMirrorDynamics
open HarmonyAesthetics
open Filter

/-! ## §1. Nonlinear Sector-Bounded & Saturating `QuadISSSubsystem` Models -/

/-- Rational saturating nonlinearity `φ(x) = (1/2) * x / (1 + x^2)` (non-affine, bounded slope). -/
noncomputable def saturatingPhi (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x / (1 + x ^ 2)

/-- `saturatingPhi` satisfies the quadratic sector bound `(φ x)^2 ≤ (1/4) * x^2`. -/
theorem saturatingPhi_sector (x : ℝ) : (saturatingPhi x) ^ 2 ≤ (1 / 4 : ℝ) * x ^ 2 := by
  unfold saturatingPhi
  have hdenPos : (0 : ℝ) < (1 + x ^ 2) ^ 2 := by positivity
  rw [div_pow, div_le_iff₀ hdenPos]
  have hDiff : (1 / 4 : ℝ) * x ^ 2 * (1 + x ^ 2) ^ 2 - ((1 / 2 : ℝ) * x) ^ 2 =
      (1 / 4 : ℝ) * x ^ 2 * (2 * x ^ 2 + x ^ 4) := by ring
  have hPos : 0 ≤ (1 / 4 : ℝ) * x ^ 2 * (2 * x ^ 2 + x ^ 4) := by positivity
  linarith

/-- Explicit witness that `saturatingPhi` is strictly nonlinear (`saturatingPhi 2 ≠ 2 * saturatingPhi 1`). -/
theorem saturatingPhi_nonlinear : saturatingPhi 2 ≠ 2 * saturatingPhi 1 := by
  unfold saturatingPhi
  norm_num

/-- General Lur'e / sector-bounded nonlinear `QuadISSSubsystem ℝ` with dynamics
`x' = phi x + a * u + c_d * d`, output `(1/2) * x`, storage `x^2`, gain `2 * |a|`,
and disturbance gain `3 * c_d^2`. -/
noncomputable def sectorNonlinearSub (phi : ℝ → ℝ)
    (hPhi : ∀ x : ℝ, (phi x) ^ 2 ≤ (1 / 4 : ℝ) * x ^ 2)
    (a c_d : ℝ) : QuadISSSubsystem ℝ where
  step := fun x u d x' => x' = phi x + a * u + c_d * d
  out := fun x => (1 / 2 : ℝ) * x
  storage := fun x => x ^ 2
  gain := 2 * |a|
  distGain := 3 * c_d ^ 2
  gain_nonneg := mul_nonneg (by norm_num) (abs_nonneg a)
  distGain_nonneg := by positivity
  storage_nonneg := fun x => sq_nonneg x
  iss_step := fun x u d x' hx' => by
    subst hx'
    have h3 : (phi x + a * u + c_d * d) ^ 2 ≤
        3 * ((phi x) ^ 2 + (a * u) ^ 2 + (c_d * d) ^ 2) := by
      nlinarith [sq_nonneg (phi x - a * u), sq_nonneg (a * u - c_d * d),
        sq_nonneg (c_d * d - phi x)]
    have hphi := hPhi x
    have ha : 3 * (a * u) ^ 2 ≤ (2 * |a|) ^ 2 * u ^ 2 := by
      have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
      nlinarith [sq_nonneg u, hsq]
    linarith

/-- Coupled `sectorNonlinearSub` pair satisfies output coercivity with constant
`b = 4 * max 1 (smallGainWeight₂ (2 * |a₁|) (2 * |a₂|))`. -/
theorem sectorNonlinearSub_coercive
    (phi₁ phi₂ : ℝ → ℝ)
    (hPhi₁ : ∀ x : ℝ, (phi₁ x) ^ 2 ≤ (1 / 4 : ℝ) * x ^ 2)
    (hPhi₂ : ∀ x : ℝ, (phi₂ x) ^ 2 ≤ (1 / 4 : ℝ) * x ^ 2)
    (a₁ a₂ c₁ c₂ : ℝ) :
    let S₁ := sectorNonlinearSub phi₁ hPhi₁ a₁ c₁
    let S₂ := sectorNonlinearSub phi₂ hPhi₂ a₂ c₂
    let b := 4 * max (1 : ℝ) (smallGainWeight₂ S₁.gain S₂.gain)
    0 < b ∧ ∀ x : ℝ × ℝ,
      issTotalStorage S₁ S₂ x ≤ b * ((S₁.out x.1) ^ 2 + (S₂.out x.2) ^ 2) := by
  intro S₁ S₂ b
  have hb : 0 < b := by
    have h1 : (1 : ℝ) ≤ max 1 (smallGainWeight₂ S₁.gain S₂.gain) := le_max_left _ _
    linarith
  refine ⟨hb, fun x => ?_⟩
  dsimp only [S₁, S₂, issTotalStorage, sectorNonlinearSub]
  set M := max (1 : ℝ) (smallGainWeight₂ (2 * |a₁|) (2 * |a₂|))
  have h1M : (1 : ℝ) ≤ M := le_max_left _ _
  have hwM : smallGainWeight₂ (2 * |a₁|) (2 * |a₂|) ≤ M := le_max_right _ _
  have hx1 : x.1 ^ 2 ≤ M * x.1 ^ 2 :=
    by nlinarith [sq_nonneg x.1, h1M]
  have hx2 : smallGainWeight₂ (2 * |a₁|) (2 * |a₂|) * x.2 ^ 2 ≤ M * x.2 ^ 2 :=
    mul_le_mul_of_nonneg_right hwM (sq_nonneg x.2)
  have hAlg : 4 * M * (((1 / 2 : ℝ) * x.1) ^ 2 + ((1 / 2 : ℝ) * x.2) ^ 2) =
      M * x.1 ^ 2 + M * x.2 ^ 2 := by ring
  have hbEq : b = 4 * M := rfl
  rw [hbEq, hAlg]
  linarith

/-- Coupled `sectorNonlinearSub` pair satisfies one-step seriality for every disturbance `d`. -/
theorem sectorNonlinearSub_serial
    (phi₁ phi₂ : ℝ → ℝ)
    (hPhi₁ : ∀ x : ℝ, (phi₁ x) ^ 2 ≤ (1 / 4 : ℝ) * x ^ 2)
    (hPhi₂ : ∀ x : ℝ, (phi₂ x) ^ 2 ≤ (1 / 4 : ℝ) * x ^ 2)
    (a₁ a₂ c₁ c₂ ε : ℝ) :
    let S₁ := sectorNonlinearSub phi₁ hPhi₁ a₁ c₁
    let S₂ := sectorNonlinearSub phi₂ hPhi₂ a₂ c₂
    ∀ x : ℝ × ℝ, ∀ d : ℝ, |d| ≤ ε →
      ∃ x' : ℝ × ℝ, S₁.step x.1 (S₂.out x.2) d x'.1 ∧ S₂.step x.2 (S₁.out x.1) d x'.2 := by
  intro S₁ S₂ x d _
  exact ⟨(phi₁ x.1 + a₁ * S₂.out x.2 + c₁ * d, phi₂ x.2 + a₂ * S₁.out x.1 + c₂ * d), rfl, rfl⟩

/-! ## §2. General Nonlinear ISS Contraction & Bounded Disturbance Tube -/

/-- **Theorem 1 (`nonlinear_iss_plasticity_contraction_and_tube`):**
General nonlinear ISS plasticity lift of HA2 T5: for ANY coupled `QuadISSSubsystem` pair
`(S₁, S₂)` satisfying strict nonlinear small-gain `S₁.gain * S₂.gain < 1`, output coercivity `b`,
tracking error domination `‖trackErr x‖^2 ≤ k * W x`, bounded disturbance `|d| ≤ ε`, seriality,
and initial sublevel `W(x₀) ≤ R` (`R ≥ R_inf`):
1. effective contraction rate `lam ∈ (0, 1]` and one-step contraction `W(x') ≤ (1 - lam) * W(x) + K * ε^2`;
2. eternal `Becoming.Viability.Kernel` on `guard` and continuing admissible runs for every
   bounded disturbance stream `|d t| ≤ ε`;
3. finite-time geometric decay envelope, uniform boundedness (`Filter.IsBoundedUnder`), and
   asymptotic tracking bound `‖trackErr (r.state t)‖ ≤ √(k * K / lam) * ε + η`. -/
theorem nonlinear_iss_plasticity_contraction_and_tube
    {X₁ X₂ E_err : Type*} [NormedAddCommGroup E_err]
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
  exact iss_small_gain_tracking_and_viability S₁ S₂ hProd hb hε hk hCoerc trackErr hErr
    hR hGuard hSerial hInit

/-- **Theorem 2 (`saturating_nonlinear_plasticity_witness`):**
Non-vacuous non-affine saturating neural plasticity witness (`saturatingPhi`) satisfying all
hypotheses of `nonlinear_iss_plasticity_contraction_and_tube` whenever `4 * |a₁| * |a₂| < 1`. -/
theorem saturating_nonlinear_plasticity_witness
    (a₁ a₂ c₁ c₂ ε R : ℝ)
    (hGain : 4 * |a₁| * |a₂| < 1) (hε : 0 ≤ ε)
    {x₀ : ℝ × ℝ}
    (hInit :
      let S₁ := sectorNonlinearSub saturatingPhi saturatingPhi_sector a₁ c₁
      let S₂ := sectorNonlinearSub saturatingPhi saturatingPhi_sector a₂ c₂
      issTotalStorage S₁ S₂ x₀ ≤ R)
    (hR :
      let S₁ := sectorNonlinearSub saturatingPhi saturatingPhi_sector a₁ c₁
      let S₂ := sectorNonlinearSub saturatingPhi saturatingPhi_sector a₂ c₂
      let b := 4 * max (1 : ℝ) (smallGainWeight₂ S₁.gain S₂.gain)
      issAsymptoticRadius S₁ S₂ b ε ≤ R) :
    let S₁ := sectorNonlinearSub saturatingPhi saturatingPhi_sector a₁ c₁
    let S₂ := sectorNonlinearSub saturatingPhi saturatingPhi_sector a₂ c₂
    let b := 4 * max (1 : ℝ) (smallGainWeight₂ S₁.gain S₂.gain)
    let lam := issDecayRate S₁.gain S₂.gain b
    let K := issTotalDistGain S₁ S₂
    let Rinf := issAsymptoticRadius S₁ S₂ b ε
    let k := max (1 : ℝ) (1 / smallGainWeight₂ S₁.gain S₂.gain)
    (saturatingPhi 2 ≠ 2 * saturatingPhi 1) ∧
    (0 < lam ∧ lam ≤ 1) ∧
    Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ ε)
      (fun x => issTotalStorage S₁ S₂ x ≤ R) x₀ ∧
    (∀ r : Becoming.Run (issCoupledProcess S₁ S₂ ε),
      (∀ t : ℕ, issTotalStorage S₁ S₂ (r.state t) ≤
          (1 - lam) ^ t * issTotalStorage S₁ S₂ (r.state 0) +
            (1 - (1 - lam) ^ t) * Rinf) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop,
        ‖r.state t‖ ≤ Real.sqrt (k * K / lam) * ε + η) := by
  intro S₁ S₂ b lam K Rinf k
  have hProd : S₁.gain * S₂.gain < 1 := by
    show (2 * |a₁|) * (2 * |a₂|) < 1
    linarith
  have hCoercPair := sectorNonlinearSub_coercive saturatingPhi saturatingPhi
    saturatingPhi_sector saturatingPhi_sector a₁ a₂ c₁ c₂
  have hb : 0 < b := hCoercPair.1
  have hCoerc := hCoercPair.2
  have hwPos : 0 < smallGainWeight₂ S₁.gain S₂.gain := smallGainWeight₂_pos S₁.gain S₂.gain
  have hk : 0 ≤ k := le_trans zero_le_one (le_max_left _ _)
  have hErr : ∀ x : ℝ × ℝ, ‖x‖ ^ 2 ≤ k * issTotalStorage S₁ S₂ x := by
    intro x
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hk1 : (1 : ℝ) ≤ k := le_max_left _ _
    have hkw : 1 / smallGainWeight₂ S₁.gain S₂.gain ≤ k := le_max_right _ _
    have hSt : issTotalStorage S₁ S₂ x =
        x.1 ^ 2 + smallGainWeight₂ S₁.gain S₂.gain * x.2 ^ 2 := rfl
    rw [hSt]
    cases le_total |x.1| |x.2| with
    | inl hle =>
      rw [max_eq_right hle, sq_abs]
      have hW2 : x.2 ^ 2 = (1 / smallGainWeight₂ S₁.gain S₂.gain) *
          (smallGainWeight₂ S₁.gain S₂.gain * x.2 ^ 2) := by
        field_simp [ne_of_gt hwPos]
      have hMul : (1 / smallGainWeight₂ S₁.gain S₂.gain) *
          (smallGainWeight₂ S₁.gain S₂.gain * x.2 ^ 2) ≤
          k * (smallGainWeight₂ S₁.gain S₂.gain * x.2 ^ 2) :=
        mul_le_mul_of_nonneg_right hkw (mul_nonneg hwPos.le (sq_nonneg x.2))
      have hAdd : smallGainWeight₂ S₁.gain S₂.gain * x.2 ^ 2 ≤
          x.1 ^ 2 + smallGainWeight₂ S₁.gain S₂.gain * x.2 ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg x.1)
      exact le_trans (le_of_eq hW2) (le_trans hMul (mul_le_mul_of_nonneg_left hAdd hk))
    | inr hle =>
      rw [max_eq_left hle, sq_abs]
      have hAdd : x.1 ^ 2 ≤ x.1 ^ 2 + smallGainWeight₂ S₁.gain S₂.gain * x.2 ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg hwPos.le (sq_nonneg x.2))
      have h1 : x.1 ^ 2 ≤ k * x.1 ^ 2 := by nlinarith [sq_nonneg x.1, hk1]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hAdd hk)
  have hSerial := sectorNonlinearSub_serial saturatingPhi saturatingPhi
    saturatingPhi_sector saturatingPhi_sector a₁ a₂ c₁ c₂ ε
  have hMain := nonlinear_iss_plasticity_contraction_and_tube S₁ S₂ hProd hb hε hk hCoerc
    (fun x : ℝ × ℝ => x) hErr hR (fun _ hx => hx) hSerial hInit
  refine ⟨saturatingPhi_nonlinear, hMain.1, hMain.2.2.1, fun r => ?_⟩
  have hr := hMain.2.2.2.2 r
  exact ⟨hr.1, hr.2.2⟩

/-! ## §3. Recovering HA2's Linear Plasticity Sandwich as a Special Case -/

/-- Scalar linear plasticity orbit `e' = (1 - g) * e` (`0 < g < 2`) packaged as a zero-gain
`QuadISSSubsystem ℝ`. -/
noncomputable def linearPlasticitySub (g : ℝ) (hg0 : 0 < g) (hg2 : g < 2) :
    QuadISSSubsystem ℝ where
  step := fun x _ _ x' => x' = (1 - g) * x
  out := fun x => Real.sqrt (1 - (1 - g) ^ 2) * x
  storage := fun x => x ^ 2
  gain := 0
  distGain := 0
  gain_nonneg := le_rfl
  distGain_nonneg := le_rfl
  storage_nonneg := fun x => sq_nonneg x
  iss_step := fun x _ _ x' hx' => by
    subst hx'
    have hSqLt : (1 - g) ^ 2 < 1 := by nlinarith
    have hNonneg : 0 ≤ 1 - (1 - g) ^ 2 := sub_nonneg.mpr hSqLt.le
    have hOutSq : (Real.sqrt (1 - (1 - g) ^ 2) * x) ^ 2 = (1 - (1 - g) ^ 2) * x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hNonneg]
    rw [hOutSq]
    nlinarith

/-- Trivial zero-state `QuadISSSubsystem ℝ` for embedding scalar systems into coupled ISS pairs. -/
noncomputable def trivialZeroISSSub : QuadISSSubsystem ℝ where
  step := fun _ _ _ x' => x' = 0
  out := fun x => x
  storage := fun x => x ^ 2
  gain := 0
  distGain := 0
  gain_nonneg := le_rfl
  distGain_nonneg := le_rfl
  storage_nonneg := fun x => sq_nonneg x
  iss_step := fun x _ _ x' hx' => by
    subst hx'
    nlinarith [sq_nonneg x]

/-- **Theorem 3 (`linear_plasticity_sandwich_as_iss_case`):**
HA2 T5's scalar linear plasticity sandwich (`plasticity_gain_sharp_sandwich`) sits inside the
nonlinear ISS framework:
1. for `0 < g < 2`, `linearPlasticitySub g` contracts geometrically via
   `iss_finite_time_storage_bound` along the `plasticityErrorOrbit` run, with `|1 - g| < 1` and
   `|plasticityErrorOrbit g e₀ t| ≤ |e₀|`;
2. `g = 0` locks the error at `e₀` forever;
3. `2 < g` drives any nonzero error past every bound `R`. -/
theorem linear_plasticity_sandwich_as_iss_case (e₀ : ℝ) :
    (∀ g : ℝ, ∀ (hg0 : 0 < g) (hg2 : g < 2),
      let S₁ := linearPlasticitySub g hg0 hg2
      let S₂ := trivialZeroISSSub
      let b := max (1 / (1 - (1 - g) ^ 2)) 1
      0 < b ∧
      (∀ t : ℕ, (plasticityErrorOrbit g e₀ t) ^ 2 ≤
        (1 - issDecayRate S₁.gain S₂.gain b) ^ t * e₀ ^ 2) ∧
      |1 - g| < 1 ∧ ∀ t : ℕ, |plasticityErrorOrbit g e₀ t| ≤ |e₀|) ∧
    (∀ t : ℕ, plasticityErrorOrbit 0 e₀ t = e₀) ∧
    (∀ g : ℝ, 2 < g → e₀ ≠ 0 → ∀ R : ℝ, ∃ t : ℕ, R < |plasticityErrorOrbit g e₀ t|) := by
  have hSand := plasticity_gain_sharp_sandwich e₀
  refine ⟨fun g hg0 hg2 => ?_, hSand.1, hSand.2.2⟩
  intro S₁ S₂ b
  have hSqLt : (1 - g) ^ 2 < 1 := by nlinarith
  have hDenPos : 0 < 1 - (1 - g) ^ 2 := sub_pos.mpr hSqLt
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hProd : S₁.gain * S₂.gain < 1 := by
    show (0 : ℝ) * 0 < 1
    norm_num
  have hCoerc : ∀ x : ℝ × ℝ,
      issTotalStorage S₁ S₂ x ≤ b * ((S₁.out x.1) ^ 2 + (S₂.out x.2) ^ 2) := by
    intro x
    unfold issTotalStorage S₁ S₂ linearPlasticitySub trivialZeroISSSub
    dsimp only
    have hw : smallGainWeight₂ (0 : ℝ) 0 = 1 := by
      unfold smallGainWeight₂
      norm_num
    rw [hw, one_mul]
    have hOut1 : (Real.sqrt (1 - (1 - g) ^ 2) * x.1) ^ 2 = (1 - (1 - g) ^ 2) * x.1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hDenPos.le]
    rw [hOut1]
    have hb1 : 1 / (1 - (1 - g) ^ 2) ≤ b := le_max_left _ _
    have hb2 : (1 : ℝ) ≤ b := le_max_right _ _
    have hx1 : x.1 ^ 2 ≤ b * ((1 - (1 - g) ^ 2) * x.1 ^ 2) := by
      have hEq : x.1 ^ 2 = (1 / (1 - (1 - g) ^ 2)) * ((1 - (1 - g) ^ 2) * x.1 ^ 2) := by
        field_simp [ne_of_gt hDenPos]
      have hMul : (1 / (1 - (1 - g) ^ 2)) * ((1 - (1 - g) ^ 2) * x.1 ^ 2) ≤
          b * ((1 - (1 - g) ^ 2) * x.1 ^ 2) :=
        mul_le_mul_of_nonneg_right hb1 (mul_nonneg hDenPos.le (sq_nonneg x.1))
      exact le_trans (le_of_eq hEq) hMul
    have hx2 : x.2 ^ 2 ≤ b * x.2 ^ 2 := by nlinarith [sq_nonneg x.2, hb2]
    nlinarith
  let r : Becoming.Run (issCoupledProcess S₁ S₂ 0) :=
    { state := fun t => (plasticityErrorOrbit g e₀ t, 0)
      act := fun _ => 0
      step := fun t => ⟨by simp, rfl, rfl⟩ }
  have hBound := iss_finite_time_storage_bound S₁ S₂ hProd hb le_rfl hCoerc r
  have hLin : ∀ t : ℕ, (plasticityErrorOrbit g e₀ t) ^ 2 ≤
      (1 - issDecayRate S₁.gain S₂.gain b) ^ t * e₀ ^ 2 := by
    intro t
    have ht := hBound t
    have hR0 : issAsymptoticRadius S₁ S₂ b 0 = 0 := by
      unfold issAsymptoticRadius issTotalDistGain S₁ S₂ linearPlasticitySub trivialZeroISSSub
      simp
    have hSt0 : issTotalStorage S₁ S₂ (r.state 0) = e₀ ^ 2 := by
      unfold issTotalStorage S₁ S₂ linearPlasticitySub trivialZeroISSSub
      simp [r, plasticityErrorOrbit]
    have hStT : issTotalStorage S₁ S₂ (r.state t) = (plasticityErrorOrbit g e₀ t) ^ 2 := by
      unfold issTotalStorage S₁ S₂ linearPlasticitySub trivialZeroISSSub
      simp [r]
    rw [hStT, hSt0, hR0, mul_zero, add_zero] at ht
    exact ht
  have hC := hSand.2.1 g hg0 hg2
  exact ⟨hb, hLin, hC.1, hC.2⟩

/-! ## §4. Sharp Runaway, Frozen Plasticity, and Over-Disturbance Breakdown Walls -/

/-- **Theorem 4 (`nonlinear_iss_sharp_breakdown_walls`):**
Instance counterexamples showing that none of the three hypotheses can be dropped globally:
1. **Runaway Gain Wall (`γ₁ * γ₂ > 1`):** `issCoupledProcess (issGainSub 2) (issGainSub 1) 0`
   diverges as `4 ^ k → ∞`, and linear gain components (`gainComp`) with `γ₁ > 0, γ₂ > 0` and
   `1 < γ₁ * γ₂` escape every finite storage ball `R`, refuting `Becoming.Viability.Kernel`;
2. **Frozen Plasticity Wall (`λ = 1, ε = 0`):** in `DualTimescale` under any positive drift
   `Δ > 0`, frozen slow weights (`dualTrackingStep α_f β_fw 0 0 1`) exit every finite tracking
   radius `R`, refuting `Becoming.Viability.Kernel`;
3. **Disturbance-Budget Breach Wall (`R < ε ^ 2`):** even with `a₁ = a₂ = 0`, a single disturbance
   step `d = ε` with `R < ε ^ 2` and `c₁ = 1` breaches `issTotalStorage ≤ R` from `(0, 0)`, refuting
   `Becoming.Viability.Kernel`. -/
theorem nonlinear_iss_sharp_breakdown_walls
    (α_f β_fw Δ : ℝ) (hΔ : 0 < Δ) (s₀ : DualTrackingState) (R : ℝ) :
    ((let S₁ := issGainSub 2 (by norm_num)
      let S₂ := issGainSub 1 (by norm_num)
      ∃ r : Becoming.Run (issCoupledProcess S₁ S₂ 0),
        r.state 0 = (1, 0) ∧
        (∀ k : ℕ, issTotalStorage S₁ S₂ (r.state (2 * k)) = (4 : ℝ) ^ k) ∧
        ∀ R' : ℝ, ¬ Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ 0)
          (fun x => issTotalStorage S₁ S₂ x ≤ R') (1, 0)) ∧
     ∀ (γ₁ γ₂ : ℝ), 0 < γ₁ → 0 < γ₂ → 1 < γ₁ * γ₂ → ∀ R' : ℝ,
       ¬ Becoming.Viability.Kernel
         (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂))
         (fun x => smallGainStorage (gainComp γ₁) (gainComp γ₂) γ₁ γ₂ x ≤ R') (1, 0)) ∧
    ¬ Becoming.Viability.Kernel
        (Becoming.Viability.disturbed (dualTrackingStep α_f β_fw 0 0 1)
          (fun u : ℝ × ℝ => |u.1| ≤ 0 ∧ |u.2| ≤ Δ))
        (fun s : DualTrackingState => |s.2.1 - s.2.2| ≤ R) s₀ ∧
    (∀ (ε : ℝ), 0 ≤ ε → R < ε ^ 2 →
      let S₁ := sectorNonlinearSub saturatingPhi saturatingPhi_sector 0 1
      let S₂ := sectorNonlinearSub saturatingPhi saturatingPhi_sector 0 0
      ¬ Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ ε)
        (fun x => issTotalStorage S₁ S₂ x ≤ R) (0, 0)) := by
  have hWall2 := small_gain_and_perturbation_escape_wall
  have hFrozen := (dualTimescale_frozen_plasticity_wall (α_f := α_f) (β_fw := β_fw) hΔ s₀ R).2
  have hDistWall : ∀ (ε : ℝ), 0 ≤ ε → R < ε ^ 2 →
      let S₁ := sectorNonlinearSub saturatingPhi saturatingPhi_sector 0 1
      let S₂ := sectorNonlinearSub saturatingPhi saturatingPhi_sector 0 0
      ¬ Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ ε)
        (fun x => issTotalStorage S₁ S₂ x ≤ R) (0, 0) := by
    intro ε hε hLt S₁ S₂ hKern
    have hPhi0 : saturatingPhi 0 = 0 := by
      unfold saturatingPhi
      norm_num
    have hStep : (issCoupledProcess S₁ S₂ ε).step (0, 0) ε (ε, 0) := by
      refine ⟨by rw [abs_of_nonneg hε], ?_, ?_⟩
      · show ε = saturatingPhi 0 + 0 * S₂.out 0 + 1 * ε
        rw [hPhi0]
        ring
      · show (0 : ℝ) = saturatingPhi 0 + 0 * S₁.out 0 + 0 * ε
        rw [hPhi0]
        ring
    have hReach : Becoming.Reach (issCoupledProcess S₁ S₂ ε) (0, 0) (ε, 0) :=
      Becoming.Reach.of_step hStep
    have hBound := hKern (ε, 0) hReach
    have hStorage : issTotalStorage S₁ S₂ (ε, 0) = ε ^ 2 := by
      unfold issTotalStorage S₁ S₂ sectorNonlinearSub
      simp
    dsimp only at hBound
    rw [hStorage] at hBound
    linarith
  exact ⟨⟨hWall2.1, hWall2.2.1⟩, hFrozen, hDistWall⟩

/-! ## §5. Non-Entailment Walls: `独 ⊭` and `验 ⊭` -/

/-- Parameters of a nonlinear saturating coupled ISS plasticity system. -/
structure ISSLearningParams where
  a₁ : ℝ
  a₂ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  ε : ℝ
  R : ℝ

/-- Mechanical nonlinear ISS viability law on `ISSLearningParams`: strict small-gain and
bounded asymptotic radius `R_inf ≤ R`. Independent of `HarmonyAesthetics.EvalTriple`. -/
def issLearningMechanicsLaw (p : ISSLearningParams) (_ : EvalTriple) : Prop :=
  4 * |p.a₁| * |p.a₂| < 1 ∧ 0 ≤ p.ε ∧
  let S₁ := sectorNonlinearSub saturatingPhi saturatingPhi_sector p.a₁ p.c₁
  let S₂ := sectorNonlinearSub saturatingPhi saturatingPhi_sector p.a₂ p.c₂
  let b := 4 * max (1 : ℝ) (smallGainWeight₂ S₁.gain S₂.gain)
  issAsymptoticRadius S₁ S₂ b p.ε ≤ p.R

/-- Reference parameters satisfying `issLearningMechanicsLaw`. -/
noncomputable def issReferenceParams : ISSLearningParams :=
  { a₁ := 1 / 4, a₂ := 1 / 4, c₁ := 0, c₂ := 0, ε := 0, R := 1 }

/-- Reference parameters satisfy `issLearningMechanicsLaw` for every evaluative triple. -/
theorem issReferenceParams_satisfies (v : EvalTriple) :
    issLearningMechanicsLaw issReferenceParams v := by
  unfold issLearningMechanicsLaw issReferenceParams
  have hGain : 4 * |(1 / 4 : ℝ)| * |(1 / 4 : ℝ)| < 1 := by norm_num
  have hEps : (0 : ℝ) ≤ 0 := le_rfl
  have hRad :
      let S₁ := sectorNonlinearSub saturatingPhi saturatingPhi_sector (1 / 4) 0
      let S₂ := sectorNonlinearSub saturatingPhi saturatingPhi_sector (1 / 4) 0
      let b := 4 * max (1 : ℝ) (smallGainWeight₂ S₁.gain S₂.gain)
      issAsymptoticRadius S₁ S₂ b 0 ≤ 1 := by
    unfold issAsymptoticRadius
    simp
  exact ⟨hGain, hEps, hRad⟩

/-- Evaluative target on `ISSLearningParams × EvalTriple`: preference, aesthetic, and ethical seats hold. -/
def issPrefTarget (_ : ISSLearningParams) (v : EvalTriple) : Prop := v.prefOk = true
def issAesthTarget (_ : ISSLearningParams) (v : EvalTriple) : Prop := v.aesthOk = true
def issEthTarget (_ : ISSLearningParams) (v : EvalTriple) : Prop := v.ethOk = true

/-- **Non-Entailment Walls (`nonlinear_iss_boundary_separations`):**
1. `独 ⊭` (`Becoming.EvaluativeIndependence.Independent`): `issLearningMechanicsLaw` is
   independent of `EvalTriple`, is satisfiable (`issReferenceParams`), and therefore never entails
   `issPrefTarget`, `issAesthTarget`, or `issEthTarget`;
2. `验 ⊭`: every sound finite-prefix refuter reading `syntheticLossPrefix T` passes `closedEcho`
   from HA2 (without requiring `¬ RealTracking closedEcho` inside this re-exported clause). -/
theorem nonlinear_iss_boundary_separations :
    EvaluativeIndependence.Independent issLearningMechanicsLaw ∧
    (¬ ∀ p v, issLearningMechanicsLaw p v → issPrefTarget p v) ∧
    (¬ ∀ p v, issLearningMechanicsLaw p v → issAesthTarget p v) ∧
    (¬ ∀ p v, issLearningMechanicsLaw p v → issEthTarget p v) ∧
    (∀ (T : Nat) (refutes : List Nat → Bool),
      (∀ tr, RealTracking tr → refutes (syntheticLossPrefix T tr) = false) →
      refutes (syntheticLossPrefix T closedEcho) = false) := by
  have hInd : EvaluativeIndependence.Independent issLearningMechanicsLaw := fun _ _ _ h => h
  have hSat : issLearningMechanicsLaw issReferenceParams ⟨true, true, true⟩ :=
    issReferenceParams_satisfies ⟨true, true, true⟩
  let v₀ : EvalTriple := ⟨false, false, false⟩
  have hPref : ¬ ∀ p v, issLearningMechanicsLaw p v → issPrefTarget p v := fun hEnt =>
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := issPrefTarget) hSat (v₀ := v₀) (fun h => Bool.noConfusion h) hEnt
  have hAesth : ¬ ∀ p v, issLearningMechanicsLaw p v → issAesthTarget p v := fun hEnt =>
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := issAesthTarget) hSat (v₀ := v₀) (fun h => Bool.noConfusion h) hEnt
  have hEth : ¬ ∀ p v, issLearningMechanicsLaw p v → issEthTarget p v := fun hEnt =>
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := issEthTarget) hSat (v₀ := v₀) (fun h => Bool.noConfusion h) hEnt
  have hPrefix := synthetic_prefix_monitor_passes_closed_echo.2.2.2
  exact ⟨hInd, hPref, hAesth, hEth, hPrefix⟩

end AestheticMirrorDeepeningDynamics
