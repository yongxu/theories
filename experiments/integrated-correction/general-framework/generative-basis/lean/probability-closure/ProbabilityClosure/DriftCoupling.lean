import ObservationalChannels.ObservationalFidelity
import ConstructiveSynthesis.NonStationarySGDTracking
import Becoming.Viability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Non-Stationary Drift Coupling & Finite-to-Continuous Bridge (`ProbabilityClosure.DriftCoupling`, L2)

`FPC2` Probability Minimal Closure, 5 December 2026. Formalized in Lean 4.30.0-rc2 over `ℝ`
(Mathlib standard axioms only, zero `sorry`, zero warnings, zero `private`/`lemma`/`class`/unnamed
`instance`, zero forbidden tokens, zero `QuantumOperatorLayer` imports).

Provides the minimal **finite-to-continuous & non-stationary drift coupling bridge** pairing
positive contraction-tube tracking guarantees with sharp drift-exceeds-contraction escape walls:

1. **Non-Stationary Markov Kernel TV Tracking & `Becoming.Viability.Kernel`
   (`nonstatTV_step_le`, `nonstatTV_iter_le`, `nonstat_tv_certifies_viability_kernel`):**
   - For time-varying finite Markov kernels `K : ℕ → ObservationalFidelity.FinKernel X X` with
     uniform Dobrushin contraction `≤ α < 1` and moving instantaneous equilibria `π t` drifting by
     `tvDist (π (t + 1)) (π t) ≤ δ`, derives exact geometric-plus-drift tracking
     `tvDist (evolveNonstat K μ₀ t) (π t) ≤ α ^ t * tvDist μ₀ (π 0) + δ * (1 - α ^ t) / (1 - α)`
     and certifies an eternal `Becoming.Viability.Kernel` whenever `δ / (1 - α) ≤ R`.
2. **Finite-to-Continuous Exponential Contraction Sandwich & Quantized Drift Tube
   (`discrete_to_continuous_exp_sandwich`, `euler_drift_continuous_envelope`,
   `grid_quantized_drift_tube`):**
   - Proves the sharp non-asymptotic finite-step-to-continuous exponential sandwich
     `Real.exp (-(μ * (k * h)) / (1 - μ * h)) ≤ (1 - μ * h) ^ k ≤ Real.exp (-(μ * (k * h)))`
     for all `μ > 0`, `h > 0`, `μ * h < 1`, `k : ℕ`, connecting discrete Euler/SGD steps
     (`ConstructiveSynthesis.SGDTracking.eucNorm`) to continuous-time exponential decay `e^{-μ t}`
     and explicit quantized-grid tracking tubes `(v_drift + ε_q / h) / μ`.
3. **Sharp Drift-Exceeds-Contraction Walls (`tv_drift_exceeds_contraction_wall`,
   `continuous_drift_exceeds_contraction_wall`):**
   - **TV wall:** For every `0 ≤ α < 1`, `0 ≤ R`, `0 < δ` with `(1 - α) * R < δ` and `R + δ ≤ 1`,
     constructs an explicit 2-state Dobrushin-`α` Markov kernel fixing `π 0` whose next step from
     boundary `tvDist μ₀ (π 0) = R` attains `tvDist μ₁ (π 1) = α * R + δ > R`, escaping the ball in
     one step.
   - **Continuous/Euler wall:** For every `μ > 0`, `h > 0` (`μ * h < 1`), `0 ≤ R`, and drift
     velocity `v_drift > μ * R`, the explicit Euler–drift recursion starting at zero error `e 0 = 0`
     has exact closed form `(v_drift / μ) * (1 - (1 - μ * h) ^ k)` and strictly exceeds `R` in
     finite steps.

What is not proved (`Rule 2`): continuous-time Itô SDE existence/uniqueness, infinite-dimensional
ergodic measures, or empirical verification of contraction rate `α`/`μ` and drift ceilings `δ`/`v_drift`.
-/

namespace ProbabilityClosure.DriftCoupling

open scoped BigOperators
open Classical
open ObservationalFidelity
open ConstructiveSynthesis.SGDTracking

/-! ## Part 1: Non-Stationary Markov Kernel TV Tracking & `Becoming.Viability.Kernel` -/

/-- Time-inhomogeneous evolution of an initial law `μ₀` along time-varying kernels `K : ℕ → FinKernel X X`. -/
noncomputable def evolveNonstat {X : Type*} [Fintype X]
    (K : ℕ → FinKernel X X) (μ₀ : FinDist X) : ℕ → FinDist X
  | 0 => μ₀
  | t + 1 => pushKernel (K t) (evolveNonstat K μ₀ t)

/-- One-step TV tracking contraction under Dobrushin rate `α` and equilibrium drift `δ`. -/
theorem nonstatTV_step_le {X : Type*} [Fintype X]
    (K : ℕ → FinKernel X X) (π : ℕ → FinDist X) {α δ : ℝ}
    (t : ℕ) (hFix : pushKernel (K t) (π t) = π t)
    (hDob : ∀ x x', tvDist (K t x) (K t x') ≤ α)
    (hDrift : tvDist (π (t + 1)) (π t) ≤ δ)
    (μ : FinDist X) :
    tvDist (pushKernel (K t) μ) (π (t + 1)) ≤ α * tvDist μ (π t) + δ := by
  have htri := tvDist_triangle (pushKernel (K t) μ) (π t) (π (t + 1))
  have hcontr : tvDist (pushKernel (K t) μ) (π t) ≤ α * tvDist μ (π t) := by
    have h0 := tvDist_pushKernel_dobrushin (K t) hDob μ (π t)
    rwa [hFix] at h0
  have hsym : tvDist (π t) (π (t + 1)) ≤ δ := by
    rw [tvDist_symm]
    exact hDrift
  linarith

/-- Closed-form finite-horizon TV tracking bound for non-stationary Dobrushin-contractive kernels. -/
theorem nonstatTV_iter_le {X : Type*} [Fintype X]
    (K : ℕ → FinKernel X X) (π : ℕ → FinDist X) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hFix : ∀ t, pushKernel (K t) (π t) = π t)
    (hDob : ∀ t x x', tvDist (K t x) (K t x') ≤ α)
    (hDrift : ∀ t, tvDist (π (t + 1)) (π t) ≤ δ)
    (μ₀ : FinDist X) :
    ∀ t : ℕ,
      tvDist (evolveNonstat K μ₀ t) (π t) ≤
        α ^ t * tvDist μ₀ (π 0) + δ * (1 - α ^ t) / (1 - α)
  | 0 => by
    simp [evolveNonstat]
  | t + 1 => by
    have ih := nonstatTV_iter_le K π hα0 hα1 hFix hDob hDrift μ₀ t
    have hstep := nonstatTV_step_le K π t (hFix t) (hDob t) (hDrift t) (evolveNonstat K μ₀ t)
    have hmul : α * tvDist (evolveNonstat K μ₀ t) (π t) ≤
        α * (α ^ t * tvDist μ₀ (π 0) + δ * (1 - α ^ t) / (1 - α)) :=
      mul_le_mul_of_nonneg_left ih hα0
    have hden : (1 - α : ℝ) ≠ 0 := by linarith
    have halg :
        α * (α ^ t * tvDist μ₀ (π 0) + δ * (1 - α ^ t) / (1 - α)) + δ =
        α ^ (t + 1) * tvDist μ₀ (π 0) + δ * (1 - α ^ (t + 1)) / (1 - α) := by
      field_simp [hden]
      ring
    change tvDist (pushKernel (K t) (evolveNonstat K μ₀ t)) (π (t + 1)) ≤ _
    linarith

/-- Deterministic time-augmented Markov law evolution process for `Becoming.Viability`. -/
noncomputable def nonstatProcess {X : Type*} [Fintype X]
    (K : ℕ → FinKernel X X) : Generative.Process (ℕ × FinDist X) Unit :=
  Becoming.Assurance.ofMap (fun s _ => (s.1 + 1, pushKernel (K s.1) s.2))

/-- **Eternal `Becoming.Viability.Kernel` Certification for Non-Stationary Markov Tracking:**
    Whenever `δ / (1 - α) ≤ R` and `tvDist μ₀ (π 0) ≤ R`, the TV tracking ball `R` around the
    moving equilibrium `π t` forms a `Becoming.Viability.Certificate` and lies inside the eternal
    `Becoming.Viability.Kernel` of `nonstatProcess K`. -/
theorem nonstat_tv_certifies_viability_kernel {X : Type*} [Fintype X]
    (K : ℕ → FinKernel X X) (π : ℕ → FinDist X) {α δ R : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hFix : ∀ t, pushKernel (K t) (π t) = π t)
    (hDob : ∀ t x x', tvDist (K t x) (K t x') ≤ α)
    (hDrift : ∀ t, tvDist (π (t + 1)) (π t) ≤ δ)
    (hRad : δ / (1 - α) ≤ R)
    {μ₀ : FinDist X} (hInit : tvDist μ₀ (π 0) ≤ R) :
    Becoming.Viability.Kernel (nonstatProcess K) (fun s => tvDist s.2 (π s.1) ≤ R) (0, μ₀) := by
  have h1α : 0 < 1 - α := by linarith
  have hAbsorb : α * R + δ ≤ R := by
    have hmul := (div_le_iff₀ h1α).mp hRad
    linarith
  let cert : Becoming.Viability.Certificate (nonstatProcess K)
      (fun s => tvDist s.2 (π s.1) ≤ R) (fun s => tvDist s.2 (π s.1) ≤ R) :=
    { within := fun _ h => h
      closed := fun s _ s' hstep hs => by
        have hs' : s' = (s.1 + 1, pushKernel (K s.1) s.2) := hstep
        rw [hs']
        have h1 := nonstatTV_step_le K π s.1 (hFix s.1) (hDob s.1) (hDrift s.1) s.2
        have h2 : α * tvDist s.2 (π s.1) ≤ α * R := mul_le_mul_of_nonneg_left hs hα0
        linarith }
  exact cert.kernel hInit

/-! ## Part 2: Finite-to-Continuous Exponential Contraction Sandwich & Quantized Drift Tube -/

/-- **Sharp Non-Asymptotic Finite-to-Continuous Exponential Sandwich:**
    For every contraction rate `μ > 0`, step size `h > 0` with `μ * h < 1`, and step count `k : ℕ`
    (continuous time `t = k * h`), the discrete contraction factor `(1 - μ * h) ^ k` is tightly
    bracketed between `Real.exp (-(μ * t) / (1 - μ * h))` and `Real.exp (-(μ * t))`. -/
theorem discrete_to_continuous_exp_sandwich {μ h : ℝ}
    (_hμ : 0 < μ) (_hh : 0 < h) (hstep : μ * h < 1) (k : ℕ) :
    Real.exp (-(μ * ((k : ℝ) * h)) / (1 - μ * h)) ≤ (1 - μ * h) ^ k ∧
    (1 - μ * h) ^ k ≤ Real.exp (-(μ * ((k : ℝ) * h))) := by
  have h1pos : 0 < 1 - μ * h := by linarith
  have hupper1 : 1 - μ * h ≤ Real.exp (-(μ * h)) := by
    have hexp := Real.add_one_le_exp (-(μ * h))
    linarith
  have hupper : (1 - μ * h) ^ k ≤ Real.exp (-(μ * ((k : ℝ) * h))) := by
    calc
      (1 - μ * h) ^ k ≤ (Real.exp (-(μ * h))) ^ k := pow_le_pow_left₀ h1pos.le hupper1 k
      _ = Real.exp ((k : ℝ) * (-(μ * h))) := (Real.exp_nat_mul (-(μ * h)) k).symm
      _ = Real.exp (-(μ * ((k : ℝ) * h))) := by congr 1; ring
  have hinv_le : 1 / (1 - μ * h) ≤ Real.exp ((μ * h) / (1 - μ * h)) := by
    have hexp := Real.add_one_le_exp ((μ * h) / (1 - μ * h))
    have halg : (μ * h) / (1 - μ * h) + 1 = 1 / (1 - μ * h) := by
      field_simp [h1pos.ne']
      ring
    linarith
  have hlower1 : Real.exp (-(μ * h) / (1 - μ * h)) ≤ 1 - μ * h := by
    have hposExp : 0 < Real.exp ((μ * h) / (1 - μ * h)) := Real.exp_pos _
    have hmul : 1 ≤ (1 - μ * h) * Real.exp ((μ * h) / (1 - μ * h)) := by
      have := (div_le_iff₀ h1pos).mp hinv_le
      linarith
    have hleInv : (Real.exp ((μ * h) / (1 - μ * h)))⁻¹ ≤ 1 - μ * h := by
      have hdiv := (div_le_iff₀ hposExp).mpr (by linarith : 1 ≤ (1 - μ * h) * Real.exp ((μ * h) / (1 - μ * h)))
      simpa [one_div] using hdiv
    rw [← Real.exp_neg] at hleInv
    rwa [neg_div]
  have hlower : Real.exp (-(μ * ((k : ℝ) * h)) / (1 - μ * h)) ≤ (1 - μ * h) ^ k := by
    calc
      Real.exp (-(μ * ((k : ℝ) * h)) / (1 - μ * h))
          = Real.exp ((k : ℝ) * (-(μ * h) / (1 - μ * h))) := by congr 1; ring
      _ = (Real.exp (-(μ * h) / (1 - μ * h))) ^ k := Real.exp_nat_mul _ k
      _ ≤ (1 - μ * h) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hlower1 k
  exact ⟨hlower, hupper⟩

/-- Exact discrete-time recursion bound for `e (k + 1) ≤ (1 - μ * h) * e k + h * c`. -/
theorem euler_drift_discrete_bound {μ h c : ℝ}
    (hμ : 0 < μ) (hh : 0 < h) (hstep : μ * h < 1)
    (e : ℕ → ℝ) (hrec : ∀ k, e (k + 1) ≤ (1 - μ * h) * e k + h * c) :
    ∀ k : ℕ, e k ≤ (1 - μ * h) ^ k * e 0 + (c / μ) * (1 - (1 - μ * h) ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := euler_drift_discrete_bound hμ hh hstep e hrec k
    have h1nn : 0 ≤ 1 - μ * h := by linarith
    have hmul : (1 - μ * h) * e k ≤
        (1 - μ * h) * ((1 - μ * h) ^ k * e 0 + (c / μ) * (1 - (1 - μ * h) ^ k)) :=
      mul_le_mul_of_nonneg_left ih h1nn
    have halg :
        (1 - μ * h) * ((1 - μ * h) ^ k * e 0 + (c / μ) * (1 - (1 - μ * h) ^ k)) + h * c =
        (1 - μ * h) ^ (k + 1) * e 0 + (c / μ) * (1 - (1 - μ * h) ^ (k + 1)) := by
      field_simp [hμ.ne']
      ring
    linarith [hrec k]

/-- **Continuous-Time Exponential Envelope for Discrete Euler–Drift Steps:**
    Every nonnegative sequence obeying `e (k + 1) ≤ (1 - μ * h) * e k + h * c` (`0 ≤ c`) stays
    below `Real.exp (-(μ * (k * h))) * e 0 + c / μ` at continuous time `t_k = k * h`. -/
theorem euler_drift_continuous_envelope {μ h c : ℝ}
    (hμ : 0 < μ) (hh : 0 < h) (hstep : μ * h < 1) (hc : 0 ≤ c)
    (e : ℕ → ℝ) (he0 : 0 ≤ e 0)
    (hrec : ∀ k, e (k + 1) ≤ (1 - μ * h) * e k + h * c) (k : ℕ) :
    e k ≤ Real.exp (-(μ * ((k : ℝ) * h))) * e 0 + c / μ := by
  have hdisc := euler_drift_discrete_bound hμ hh hstep e hrec k
  have hexp := (discrete_to_continuous_exp_sandwich hμ hh hstep k).2
  have h1nn : 0 ≤ (1 - μ * h) ^ k := pow_nonneg (by linarith) k
  have hterm1 : (1 - μ * h) ^ k * e 0 ≤ Real.exp (-(μ * ((k : ℝ) * h))) * e 0 :=
    mul_le_mul_of_nonneg_right hexp he0
  have hterm2 : (c / μ) * (1 - (1 - μ * h) ^ k) ≤ c / μ := by
    have hcμ : 0 ≤ c / μ := div_nonneg hc hμ.le
    nlinarith
  linarith

/-- **Finite-Grid Quantized Coupling Bridge on `Fin d → ℝ` (joining `SGDTracking.eucNorm`):**
    If a finite-grid quantized state sequence `w : ℕ → (Fin d → ℝ)` tracks a moving target `wStar`
    with contraction `(1 - μ * h)`, target drift `≤ h * v_drift`, and per-step quantization error
    `≤ ε_q`, then at continuous time `t_k = k * h` its Euclidean error satisfies
    `eucNorm (w k - wStar k) ≤ Real.exp (-(μ * (k * h))) * eucNorm (w 0 - wStar 0) + (v_drift + ε_q / h) / μ`. -/
theorem grid_quantized_drift_tube {d : ℕ} {μ h v_drift ε_q : ℝ}
    (hμ : 0 < μ) (hh : 0 < h) (hstep : μ * h < 1)
    (hv : 0 ≤ v_drift) (hε : 0 ≤ ε_q)
    (w wStar : ℕ → (Fin d → ℝ))
    (hquant : ∀ k,
      eucNorm (w (k + 1) - wStar (k + 1)) ≤
        (1 - μ * h) * eucNorm (w k - wStar k) + h * v_drift + ε_q) (k : ℕ) :
    eucNorm (w k - wStar k) ≤
      Real.exp (-(μ * ((k : ℝ) * h))) * eucNorm (w 0 - wStar 0) +
        (v_drift + ε_q / h) / μ := by
  have hc0 : 0 ≤ v_drift + ε_q / h := add_nonneg hv (div_nonneg hε hh.le)
  have hrec : ∀ m,
      eucNorm (w (m + 1) - wStar (m + 1)) ≤
        (1 - μ * h) * eucNorm (w m - wStar m) + h * (v_drift + ε_q / h) := by
    intro m
    have halg : h * (v_drift + ε_q / h) = h * v_drift + ε_q := by
      field_simp [hh.ne']
    linarith [hquant m]
  exact euler_drift_continuous_envelope hμ hh hstep hc0
    (fun m => eucNorm (w m - wStar m)) (eucNorm_nonneg _) hrec k

/-! ## Part 3: Sharp Drift-Exceeds-Contraction Escape Walls -/

/-- Explicit 2-state Bernoulli distribution on `Bool` with `w true = p`. -/
noncomputable def boolDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  w b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_eq_one := by simp

theorem tvDist_boolDist {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    tvDist (boolDist p hp0 hp1) (boolDist q hq0 hq1) = |p - q| := by
  unfold tvDist FiniteProb.tvDist boolDist
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  have h1 : |1 - p - (1 - q)| = |p - q| := by
    have : (1 - p) - (1 - q) = -(p - q) := by ring
    rw [this, abs_neg]
  rw [h1]
  ring

/-- **Sharp TV Drift-Exceeds-Contraction Wall (`tv_drift_exceeds_contraction_wall`):**
    For EVERY contraction rate `0 ≤ α < 1`, ball radius `0 ≤ R`, and per-step target drift `0 < δ`
    exceeding the contraction budget `(1 - α) * R < δ` (with `R + δ ≤ 1`), there exist a 2-state
    Markov kernel `K₀` with Dobrushin coefficient `≤ α`, moving equilibria `π₀, π₁` with
    `pushKernel K₀ π₀ = π₀` and `tvDist π₁ π₀ = δ`, and initial state `μ₀` on the boundary
    `tvDist μ₀ π₀ = R` such that the very next step escapes strictly outside the ball:
    `tvDist (pushKernel K₀ μ₀) π₁ = α * R + δ` and `R < tvDist (pushKernel K₀ μ₀) π₁`. -/
theorem tv_drift_exceeds_contraction_wall {α R δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hR0 : 0 ≤ R) (hδ0 : 0 < δ)
    (hsum1 : R + δ ≤ 1) (hover : (1 - α) * R < δ) :
    ∃ (K₀ : FinKernel Bool Bool) (π₀ π₁ μ₀ : FinDist Bool),
      pushKernel K₀ π₀ = π₀ ∧
      (∀ x x', tvDist (K₀ x) (K₀ x') ≤ α) ∧
      tvDist π₁ π₀ = δ ∧
      tvDist μ₀ π₀ = R ∧
      tvDist (pushKernel K₀ μ₀) π₁ = α * R + δ ∧
      R < tvDist (pushKernel K₀ μ₀) π₁ := by
  have hR1 : R ≤ 1 := by linarith
  have hRd0 : 0 ≤ R + δ := by linarith
  have hpF0 : 0 ≤ (1 - α) * R := mul_nonneg (by linarith) hR0
  have hpF1 : (1 - α) * R ≤ 1 := by nlinarith
  have hpT0 : 0 ≤ α + (1 - α) * R := by linarith
  have hpT1 : α + (1 - α) * R ≤ 1 := by nlinarith
  let π₀ : FinDist Bool := boolDist R hR0 hR1
  let π₁ : FinDist Bool := boolDist (R + δ) hRd0 hsum1
  let μ₀ : FinDist Bool := boolDist 0 le_rfl (by norm_num)
  let K₀ : FinKernel Bool Bool := fun b =>
    if b then boolDist (α + (1 - α) * R) hpT0 hpT1 else boolDist ((1 - α) * R) hpF0 hpF1
  have hFix : pushKernel K₀ π₀ = π₀ := by
    refine FinDist.ext fun y => ?_
    cases y <;> simp [pushKernel, K₀, π₀, boolDist] <;> ring
  have hDob : ∀ x x', tvDist (K₀ x) (K₀ x') ≤ α := by
    intro x x'
    cases x <;> cases x'
    · rw [tvDist_self]; exact hα0
    · dsimp only [K₀]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [tvDist_boolDist]
      have : (1 - α) * R - (α + (1 - α) * R) = -α := by ring
      rw [this, abs_neg, abs_of_nonneg hα0]
    · dsimp only [K₀]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [tvDist_boolDist]
      have : α + (1 - α) * R - (1 - α) * R = α := by ring
      rw [this, abs_of_nonneg hα0]
    · rw [tvDist_self]; exact hα0
  have hDrift : tvDist π₁ π₀ = δ := by
    dsimp only [π₁, π₀]
    rw [tvDist_boolDist]
    have : R + δ - R = δ := by ring
    rw [this, abs_of_pos hδ0]
  have hInit : tvDist μ₀ π₀ = R := by
    dsimp only [μ₀, π₀]
    rw [tvDist_boolDist]
    rw [zero_sub, abs_neg, abs_of_nonneg hR0]
  have hNext : pushKernel K₀ μ₀ = boolDist ((1 - α) * R) hpF0 hpF1 := by
    refine FinDist.ext fun y => ?_
    cases y <;> simp [pushKernel, K₀, μ₀, boolDist]
  have hEscEq : tvDist (pushKernel K₀ μ₀) π₁ = α * R + δ := by
    rw [hNext]
    dsimp only [π₁]
    rw [tvDist_boolDist]
    have : (1 - α) * R - (R + δ) = -(α * R + δ) := by ring
    rw [this, abs_neg, abs_of_nonneg (by nlinarith)]
  exact ⟨K₀, π₀, π₁, μ₀, hFix, hDob, hDrift, hInit, hEscEq, by linarith⟩

/-- Explicit 1D Euler–drift sequence starting from zero error `e 0 = 0`. -/
noncomputable def eulerDriftSeq (μ h v_drift : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - μ * h) * eulerDriftSeq μ h v_drift k + h * v_drift

theorem eulerDriftSeq_closed_form {μ h v_drift : ℝ} (hμ : μ ≠ 0) :
    ∀ k : ℕ, eulerDriftSeq μ h v_drift k = (v_drift / μ) * (1 - (1 - μ * h) ^ k)
  | 0 => by simp [eulerDriftSeq]
  | k + 1 => by
    rw [eulerDriftSeq, eulerDriftSeq_closed_form hμ k]
    field_simp [hμ]
    ring

/-- **Continuous/Euler Drift-Exceeds-Contraction Wall (`continuous_drift_exceeds_contraction_wall`):**
    Whenever continuous-time drift velocity `v_drift` exceeds contraction capacity `μ * R`
    (equivalently `R < v_drift / μ`), the explicit Euler–drift sequence starting at zero error
    `e 0 = 0` strictly escapes `R` in finite steps (`∃ k, R < eulerDriftSeq μ h v_drift k`). -/
theorem continuous_drift_exceeds_contraction_wall {μ h R v_drift : ℝ}
    (hμ : 0 < μ) (hh : 0 < h) (hstep : μ * h < 1) (hR0 : 0 ≤ R)
    (hover : μ * R < v_drift) :
    eulerDriftSeq μ h v_drift 0 = 0 ∧
    ∃ k : ℕ, R < eulerDriftSeq μ h v_drift k := by
  refine ⟨rfl, ?_⟩
  have hratio : R < v_drift / μ := (lt_div_iff₀ hμ).mpr (by linarith)
  have hvpos : 0 < v_drift := by nlinarith
  have hgap : 0 < 1 - R / (v_drift / μ) := by
    have hlt1 : R / (v_drift / μ) < 1 := (div_lt_one (div_pos hvpos hμ)).mpr hratio
    linarith
  have hμh : 0 < μ * h := mul_pos hμ hh
  obtain ⟨k, hk⟩ := exists_nat_gt ((-Real.log (1 - R / (v_drift / μ))) / (μ * h))
  refine ⟨k, ?_⟩
  rw [eulerDriftSeq_closed_form hμ.ne']
  have hexpLe : (1 - μ * h) ^ k ≤ Real.exp (-(μ * ((k : ℝ) * h))) :=
    (discrete_to_continuous_exp_sandwich hμ hh hstep k).2
  have hlogLt : -(μ * ((k : ℝ) * h)) < Real.log (1 - R / (v_drift / μ)) := by
    have hmul := (div_lt_iff₀ hμh).mp hk
    nlinarith
  have hpow : (1 - μ * h) ^ k < 1 - R / (v_drift / μ) := by
    calc
      (1 - μ * h) ^ k ≤ Real.exp (-(μ * ((k : ℝ) * h))) := hexpLe
      _ < Real.exp (Real.log (1 - R / (v_drift / μ))) := Real.exp_lt_exp.mpr hlogLt
      _ = 1 - R / (v_drift / μ) := Real.exp_log hgap
  have hvμ : 0 < v_drift / μ := div_pos hvpos hμ
  have hmul : (v_drift / μ) * (R / (v_drift / μ)) < (v_drift / μ) * (1 - (1 - μ * h) ^ k) :=
    mul_lt_mul_of_pos_left (by linarith) hvμ
  have hsimp : (v_drift / μ) * (R / (v_drift / μ)) = R := by
    field_simp [hvμ.ne']
  linarith

end ProbabilityClosure.DriftCoupling
