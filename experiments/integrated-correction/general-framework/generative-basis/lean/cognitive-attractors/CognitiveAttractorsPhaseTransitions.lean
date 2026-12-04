import OperationalSpace.WillemsDissipative
import OverlappingBoundaries.StoppingConflictDynamics
import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.VilleSupermartingale
import RealDynamics.OperationalDichotomy
import ConstructiveSynthesis.PassThroughWaldBridge
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Cognitive Attractors — Quantitative Phase Transitions (`CognitiveAttractorsPhaseTransitions`)

3 December 2026 (Row `EA2`). Mathlib L2 quantitative dynamical phase-transition proofs (standard
Lean axioms `{propext, Classical.choice, Quot.sound}`, `0` custom axioms, `0` `sorry`) joining
`OperationalSpace.Willems`, `OperationalSpace.detProcess`,
`OverlappingBoundaries.StoppingConflictDynamics`,
`ConstructiveSynthesis.{WaldChernoffDetection,VilleSupermartingale}`, and `PassThrough`:

1. **Continuous Hedonic Adaptation & Craving Ratchet Phase Transition
   (`bounded_sufficiency_preserves_reserve_and_headroom`, `cravingReserveOrbit_closed_form`,
   `craving_ratchet_breaches_any_finite_renewal`,
   `hedonic_ratchet_vs_bounded_sufficiency_dichotomy`):**
   - Bounded sufficiency (`c ≤ renew`) preserves every floor `floor ≤ r₀` eternally in
     `Becoming.Viability.Kernel` with linear trajectory `R_t = r₀ + t * (renew - c)`, and strictly
     below renewal (`c < renew`) grows unbounded generosity/exploration headroom.
   - An upward-sticky craving ratchet (`cravingRef ref₀ δ t = ref₀ + t * δ`, `0 < δ`) obeys the
     exact quadratic closed form `R_t = r₀ + t * (renew - ref₀) - (t * (t - 1) / 2) * δ`, whose
     negative quadratic drift overtakes ANY finite renewal ceiling `renew`, initial reserve `r₀`,
     initial reference `ref₀`, and floor `floor` in finite time (`∃ T, ∀ t ≥ T, R_t < floor`,
     `¬ Becoming.Viability.Kernel`).
2. **Continuous Red-Queen Positional Arms-Race Phase Transition
   (`red_queen_dominant_nash_equilibrium`, `red_queen_positional_arms_race_dichotomy`,
   `concrete_red_queen_phase_transition_witness`):**
   - Under symmetric positional utility `U(e_i, e_j) = (1 + β) * e_i - β * e_j - (c / 2) * e_i^2`
     (`β ≥ 0`, `c > 0`), completing the square yields
     `U (eStar β c) e_j - U e e_j = (c / 2) * (e - eStar β c)^2 ≥ 0`, making
     `(eStar β c, eStar β c)` (`eStar β c = (1 + β) / c`) the unique dominant-strategy Nash
     equilibrium.
   - At equilibrium, relative rank gain is identically zero (`eStar β c - eStar β c = 0`), while
     equilibrium utility `(1 - β^2) / (2 * c)` suffers pure deadweight positional burn
     `β^2 / (2 * c)` relative to `β = 0`.
   - Critical threshold `betaCrit c renew = c * renew - 1` cleanly splits eternal two-agent
     `Becoming.Viability.Kernel` (`β ≤ betaCrit c renew`) from finite-time simultaneous reserve
     collapse of BOTH agents (`betaCrit c renew < β`) at zero rank advantage.
3. **Coupled Theory-of-Mind Paranoia Spiral vs. Reality-Anchored Calibrated Mentalizing
   (`tom_paranoia_spiral_vs_damped_mentalizing_dichotomy`, `tomOrbit_error_closed_form`,
   `reality_anchored_tom_converges_to_true_intent`):**
   - Under positive gains `γ₁, γ₂ > 0`, `γ₁ * γ₂ > 1`, positive weights, and non-zero `p₀ ≠ (0, 0)`,
     undamped cross-feedback escapes every finite positive-weight sublevel `R` in `2k` steps; with
     `μ₁, μ₂ ≤ 1`, `((1 - μ₁) * γ₁) * ((1 - μ₂) * γ₂) ≤ 1`, and initial damped storage `≤ R`,
     `Becoming.Viability.Kernel` holds; with `0 ≤ cap₁, cap₂` and initial box membership
     `|p₀.1| ≤ cap₁ ∧ |p₀.2| ≤ cap₂`, `zhigeCoupledProcess` keeps the box invariant and stays `(0, 0)`
     inside the deadband (see theorem docstring for exact response bound).
   - Under reality-anchored belief updating `tomStep lam eta m w = m + eta * (1 - lam) * (w - m)`,
     self-sealed paranoia (`lam = 1`) freezes false suspicion `m₀ ≠ w_true` forever, whereas any
     live reality pass-through (`lam < 1`, `0 < eta`, `eta * (1 - lam) ≤ 1`) contracts error
     geometrically (`|m_t - w_true| = ρ^t * |m₀ - w_true|`) and converges to `w_true` within every
     `ε > 0`, conjoined with `PassThrough.passthrough_preserves_dist_yet_unaligned_ignores` to
     preserve the insufficiency firewall.
4. **Social Clarifying Inquiry vs. Silent Projection & Unified L2 Master Synthesis
   (`clarifying_inquiry_vs_silent_projection_separation`,
   `cognitive_phase_transitions_master_synthesis`):**
   - Conjoins two separate results: `ConstructiveSynthesis.WaldChernoff.passive_blindness_vs_active_probe_separation`
     (concrete passive `maxActionKL = 0`, `α + β = 1` vs. 1-step active clarifying probe `α₁ = β₁ = 1/4`)
     and `ConstructiveSynthesis.Ville.kt_jeffreys_eprocess_anytime_valid` (proved for any separately
     supplied kernel `K` with `0 < α`, `0 < p₀ < 1`, and `∀ h, (K h).w true ≤ p₀`, bounding false
     alarms `≤ α` at every finite horizon `T`), with selected witnesses collected in the L2 master theorem.
-/

namespace CognitiveAttractorsDynamics

open Becoming
open OperationalSpace.Willems
open OverlappingBoundaries
open ConstructiveSynthesis.WaldChernoff
open ConstructiveSynthesis.Ville
open PassThrough

/-! ## §1. Continuous Hedonic Adaptation & Craving Ratchet Phase Transition -/

/-- One-step reserve update under constant bounded consumption `c` and per-step renewal `renew`. -/
noncomputable def sufficiencyReserveStep (renew c : ℝ) (r : ℝ) : ℝ :=
  r + renew - c

/-- Multi-step reserve trajectory under bounded sufficiency (`R_0 = r₀`, `R_{t+1} = R_t + renew - c`). -/
noncomputable def sufficiencyReserveOrbit (r₀ renew c : ℝ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => sufficiencyReserveStep renew c (sufficiencyReserveOrbit r₀ renew c t)

/-- Upward-sticky hedonic craving reference level growing linearly at rate `δ`:
`cravingRef ref₀ δ t = ref₀ + t * δ`. -/
noncomputable def cravingRef (ref₀ δ : ℝ) (t : ℕ) : ℝ :=
  ref₀ + (t : ℝ) * δ

/-- Coupled `(reserve, reference)` one-step transition for an upward-sticky craving ratchet. -/
noncomputable def cravingReserveStep (renew δ : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.1 + renew - s.2, s.2 + δ)

/-- Multi-step reserve trajectory under an upward-sticky craving ratchet:
`R_0 = r₀`, `R_{t+1} = R_t + renew - cravingRef ref₀ δ t`. -/
noncomputable def cravingReserveOrbit (r₀ ref₀ renew δ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => cravingReserveOrbit r₀ ref₀ renew δ t + renew - cravingRef ref₀ δ t

/-- **Theorem 1.1 (`bounded_sufficiency_preserves_reserve_and_headroom`):**
Under bounded sufficiency (`c ≤ renew`) starting at or above `floor` (`floor ≤ r₀`):
1. The reserve obeys the exact linear closed form `R_t = r₀ + t * (renew - c)`;
2. The reserve stays at or above `floor` for all `t : ℕ` and lies eternally in
   `Becoming.Viability.Kernel (OperationalSpace.detProcess (sufficiencyReserveStep renew c))`;
3. Whenever consumption is strictly below renewal (`c < renew`), reserve headroom exceeds every
   finite threshold `M : ℝ` for all sufficiently large `t` (unbounded generosity/exploration headroom). -/
theorem bounded_sufficiency_preserves_reserve_and_headroom
    {r₀ renew c floor : ℝ} (hSuf : c ≤ renew) (hInit : floor ≤ r₀) :
    (∀ t : ℕ, sufficiencyReserveOrbit r₀ renew c t = r₀ + (t : ℝ) * (renew - c)) ∧
    (∀ t : ℕ, floor ≤ sufficiencyReserveOrbit r₀ renew c t) ∧
    Becoming.Viability.Kernel (OperationalSpace.detProcess (sufficiencyReserveStep renew c))
      (fun r => floor ≤ r) r₀ ∧
    (c < renew → ∀ M : ℝ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      M < sufficiencyReserveOrbit r₀ renew c t) := by
  have hClosed : ∀ t : ℕ, sufficiencyReserveOrbit r₀ renew c t = r₀ + (t : ℝ) * (renew - c) := by
    intro t
    induction t with
    | zero =>
      simp only [sufficiencyReserveOrbit, Nat.cast_zero, zero_mul, add_zero]
    | succ k ih =>
      simp only [sufficiencyReserveOrbit, sufficiencyReserveStep, ih]
      push_cast
      ring
  have hFloor : ∀ t : ℕ, floor ≤ sufficiencyReserveOrbit r₀ renew c t := by
    intro t
    rw [hClosed t]
    have hNonneg : 0 ≤ (t : ℝ) * (renew - c) :=
      mul_nonneg (Nat.cast_nonneg t) (sub_nonneg.mpr hSuf)
    linarith
  have hIter : ∀ t : ℕ,
      Becoming.Viability.iterMap (sufficiencyReserveStep renew c) t r₀ =
        sufficiencyReserveOrbit r₀ renew c t := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      rw [Becoming.Viability.iterMap_succ_apply, ih]
      rfl
  have hKern : Becoming.Viability.Kernel
      (OperationalSpace.detProcess (sufficiencyReserveStep renew c))
      (fun r => floor ≤ r) r₀ := by
    rw [Becoming.Viability.kernel_detProcess_iff_iterMap]
    intro t
    rw [hIter t]
    exact hFloor t
  refine ⟨hClosed, hFloor, hKern, ?_⟩
  intro hStrict M
  have hSurplus : 0 < renew - c := sub_pos.mpr hStrict
  obtain ⟨T, hT⟩ := exists_nat_gt ((M - r₀) / (renew - c))
  refine ⟨T, fun t ht => ?_⟩
  rw [hClosed t]
  have hCast : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have hDivLt : (M - r₀) / (renew - c) < (t : ℝ) := lt_of_lt_of_le hT hCast
  have hMul : M - r₀ < (t : ℝ) * (renew - c) := (div_lt_iff₀ hSurplus).mp hDivLt
  linarith

/-- **Theorem 1.2 (`cravingReserveOrbit_closed_form`):**
Exact quadratic closed form of the craving-ratchet reserve trajectory and its identification with
the deterministic `(reserve, reference)` state-space process:
1. `cravingReserveOrbit r₀ ref₀ renew δ t = r₀ + t * (renew - ref₀) - (t * (t - 1) / 2) * δ`;
2. `Becoming.Viability.iterMap (cravingReserveStep renew δ) t (r₀, ref₀) =
    (cravingReserveOrbit r₀ ref₀ renew δ t, cravingRef ref₀ δ t)`. -/
theorem cravingReserveOrbit_closed_form (r₀ ref₀ renew δ : ℝ) (t : ℕ) :
    cravingReserveOrbit r₀ ref₀ renew δ t =
      r₀ + (t : ℝ) * (renew - ref₀) - ((t : ℝ) * ((t : ℝ) - 1) / 2) * δ ∧
    Becoming.Viability.iterMap (cravingReserveStep renew δ) t (r₀, ref₀) =
      (cravingReserveOrbit r₀ ref₀ renew δ t, cravingRef ref₀ δ t) := by
  induction t with
  | zero =>
    constructor
    · simp only [cravingReserveOrbit, Nat.cast_zero, zero_mul, add_zero, zero_div, sub_zero]
    · simp only [cravingReserveOrbit, cravingRef, Nat.cast_zero, zero_mul, add_zero]
      rfl
  | succ k ih =>
    obtain ⟨ihClosed, ihIter⟩ := ih
    constructor
    · simp only [cravingReserveOrbit, cravingRef, ihClosed]
      push_cast
      ring
    · rw [Becoming.Viability.iterMap_succ_apply, ihIter]
      simp only [cravingReserveStep, cravingReserveOrbit, cravingRef]
      apply Prod.ext
      · rfl
      · push_cast
        ring

/-- **Theorem 1.3 (`craving_ratchet_breaches_any_finite_renewal`):**
For ANY initial reserve `r₀`, ANY initial reference `ref₀`, ANY finite renewal ceiling `renew`,
ANY floor `floor`, and ANY strictly positive upward ratchet rate `0 < δ`, the quadratic negative
drift `-(t * (t - 1) / 2) * δ` strictly dominates linear surplus `t * (renew - ref₀)`:
1. There exists an explicit finite time `T : ℕ` after which `cravingReserveOrbit` stays strictly
   below `floor` for ALL `t ≥ T`;
2. Consequently, `(r₀, ref₀)` is NEVER in `Becoming.Viability.Kernel` of the reserve floor under
   `OperationalSpace.detProcess (cravingReserveStep renew δ)`. -/
theorem craving_ratchet_breaches_any_finite_renewal
    (r₀ ref₀ renew floor : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∃ T : ℕ, ∀ t : ℕ, T ≤ t → cravingReserveOrbit r₀ ref₀ renew δ t < floor) ∧
    ¬ Becoming.Viability.Kernel (OperationalSpace.detProcess (cravingReserveStep renew δ))
        (fun s => floor ≤ s.1) (r₀, ref₀) := by
  let A : ℝ := renew - ref₀
  let B : ℝ := max 0 (r₀ - floor) + 1
  have hBPos : 0 < B := by
    have h0 : (0 : ℝ) ≤ max 0 (r₀ - floor) := le_max_left 0 (r₀ - floor)
    dsimp only [B]
    linarith
  have hGapLtB : r₀ - floor < B := by
    have h1 : r₀ - floor ≤ max 0 (r₀ - floor) := le_max_right 0 (r₀ - floor)
    dsimp only [B]
    linarith
  obtain ⟨T, hT⟩ := exists_nat_gt (max 1 (1 + 2 * (A + B) / δ))
  have hTail : ∀ t : ℕ, T ≤ t → cravingReserveOrbit r₀ ref₀ renew δ t < floor := by
    intro t ht
    rw [(cravingReserveOrbit_closed_form r₀ ref₀ renew δ t).1]
    have hCast : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
    have hGt1 : (1 : ℝ) < (t : ℝ) :=
      lt_of_le_of_lt (le_max_left 1 _) (lt_of_lt_of_le hT hCast)
    have hGtBound : 1 + 2 * (A + B) / δ < (t : ℝ) :=
      lt_of_le_of_lt (le_max_right 1 _) (lt_of_lt_of_le hT hCast)
    have hSubGt : 2 * (A + B) / δ < (t : ℝ) - 1 := by linarith
    have hMulδ : 2 * (A + B) < ((t : ℝ) - 1) * δ := (div_lt_iff₀ hδ).mp hSubGt
    have hHalf : B < ((t : ℝ) - 1) * (δ / 2) - A := by linarith
    have hScale1 : B < (t : ℝ) * B := by nlinarith
    have hScale2 : (t : ℝ) * B < (t : ℝ) * (((t : ℝ) - 1) * (δ / 2) - A) :=
      mul_lt_mul_of_pos_left hHalf (by linarith)
    have hQuad : r₀ - floor < ((t : ℝ) * ((t : ℝ) - 1) / 2) * δ - (t : ℝ) * A := by
      have hAlg : (t : ℝ) * (((t : ℝ) - 1) * (δ / 2) - A) =
          ((t : ℝ) * ((t : ℝ) - 1) / 2) * δ - (t : ℝ) * A := by ring
      linarith
    dsimp only [A] at hQuad
    linarith
  refine ⟨⟨T, hTail⟩, ?_⟩
  intro hKern
  rw [Becoming.Viability.kernel_detProcess_iff_iterMap] at hKern
  have hAtT := hKern T
  rw [(cravingReserveOrbit_closed_form r₀ ref₀ renew δ T).2] at hAtT
  have hBreach := hTail T le_rfl
  linarith

/-- **Theorem 1.4 (`hedonic_ratchet_vs_bounded_sufficiency_dichotomy`):**
Sharp phase dichotomy combining bounded sufficiency (`c = ref₀ ≤ renew`) vs. an upward craving
ratchet (`0 < δ`) for any parameters with `ref₀ ≤ renew`, `floor ≤ r₀`, `0 < δ`, together with an
explicit concrete surplus-to-collapse witness (`r₀ = 10, ref₀ = 1, renew = 2, floor = 0, δ = 1`):
even starting in surplus (`R_1 = 11 > 10`), the ratchet collapses reserve to `R_7 = -4 < 0` at
step `7`, whereas bounded sufficiency keeps `0 ≤ R_t` forever with `R_t = 10 + t`. -/
theorem hedonic_ratchet_vs_bounded_sufficiency_dichotomy
    {r₀ ref₀ renew floor δ : ℝ} (hSuf : ref₀ ≤ renew) (hInit : floor ≤ r₀) (hδ : 0 < δ) :
    (Becoming.Viability.Kernel (OperationalSpace.detProcess (sufficiencyReserveStep renew ref₀))
        (fun r => floor ≤ r) r₀ ∧
      (∀ t : ℕ, sufficiencyReserveOrbit r₀ renew ref₀ t = r₀ + (t : ℝ) * (renew - ref₀)) ∧
      (ref₀ < renew → ∀ M : ℝ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        M < sufficiencyReserveOrbit r₀ renew ref₀ t)) ∧
    ((∃ T : ℕ, ∀ t : ℕ, T ≤ t → cravingReserveOrbit r₀ ref₀ renew δ t < floor) ∧
      ¬ Becoming.Viability.Kernel (OperationalSpace.detProcess (cravingReserveStep renew δ))
          (fun s => floor ≤ s.1) (r₀, ref₀)) ∧
    (Becoming.Viability.Kernel (OperationalSpace.detProcess (sufficiencyReserveStep 2 1))
        (fun r => (0 : ℝ) ≤ r) 10 ∧
      (∀ t : ℕ, sufficiencyReserveOrbit 10 2 1 t = 10 + (t : ℝ)) ∧
      cravingReserveOrbit 10 1 2 1 1 = 11 ∧
      cravingReserveOrbit 10 1 2 1 7 = -4 ∧
      cravingReserveOrbit 10 1 2 1 7 < 0 ∧
      ¬ Becoming.Viability.Kernel (OperationalSpace.detProcess (cravingReserveStep 2 1))
          (fun s => (0 : ℝ) ≤ s.1) (10, 1)) := by
  have hB := bounded_sufficiency_preserves_reserve_and_headroom hSuf hInit
  have hC := craving_ratchet_breaches_any_finite_renewal r₀ ref₀ renew floor hδ
  have hWitSuf := bounded_sufficiency_preserves_reserve_and_headroom
    (r₀ := 10) (renew := 2) (c := 1) (floor := 0) (by norm_num) (by norm_num)
  have hWitLin : ∀ t : ℕ, sufficiencyReserveOrbit 10 2 1 t = 10 + (t : ℝ) := by
    intro t
    rw [hWitSuf.1 t]
    ring
  have hWit1 : cravingReserveOrbit 10 1 2 1 1 = 11 := by
    rw [(cravingReserveOrbit_closed_form 10 1 2 1 1).1]
    norm_num
  have hWit7 : cravingReserveOrbit 10 1 2 1 7 = -4 := by
    rw [(cravingReserveOrbit_closed_form 10 1 2 1 7).1]
    norm_num
  have hWitNotKern : ¬ Becoming.Viability.Kernel
      (OperationalSpace.detProcess (cravingReserveStep 2 1))
      (fun s => (0 : ℝ) ≤ s.1) (10, 1) :=
    (craving_ratchet_breaches_any_finite_renewal 10 1 2 0 (δ := 1) (by norm_num)).2
  exact ⟨⟨hB.2.2.1, hB.1, hB.2.2.2⟩, hC,
    ⟨hWitSuf.2.2.1, hWitLin, hWit1, hWit7, by linarith, hWitNotKern⟩⟩

/-! ## §2. Continuous Red-Queen Positional Arms-Race Phase Transition -/

/-- Symmetric two-agent positional competition utility:
`U(e_i, e_j) = (1 + β) * e_i - β * e_j - (c / 2) * e_i^2`,
where `β ≥ 0` is positional sensitivity and `c > 0` is quadratic effort/metabolic cost. -/
noncomputable def positionalUtility (β c e_i e_j : ℝ) : ℝ :=
  (1 + β) * e_i - β * e_j - (c / 2) * e_i ^ 2

/-- Unique dominant-strategy positional effort level `e*(β, c) = (1 + β) / c`. -/
noncomputable def eStar (β c : ℝ) : ℝ :=
  (1 + β) / c

/-- Critical positional sensitivity threshold `β_crit(c, renew) = c * renew - 1` separating
sustainable equilibrium effort (`e* ≤ renew`) from Red-Queen collapse (`renew < e*`). -/
noncomputable def betaCrit (c renew : ℝ) : ℝ :=
  c * renew - 1

/-- Coupled two-agent reserve transition under per-step renewal ceiling `renew` and efforts
`(e_A, e_B)`. -/
noncomputable def pairReserveStep (renew e_A e_B : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (r.1 + renew - e_A, r.2 + renew - e_B)

/-- Coupled two-agent reserve trajectory from initial reserves `(r₀A, r₀B)`. -/
noncomputable def pairReserveOrbit (r₀A r₀B renew e_A e_B : ℝ) : ℕ → ℝ × ℝ
  | 0 => (r₀A, r₀B)
  | t + 1 => pairReserveStep renew e_A e_B (pairReserveOrbit r₀A r₀B renew e_A e_B t)

/-- **Theorem 2.1 (`red_queen_dominant_nash_equilibrium`):**
Exact completing-the-square optimality and uniqueness of the symmetric dominant-strategy Nash
equilibrium `(eStar β c, eStar β c)` for all `β ≥ 0`, `c > 0`:
1. `0 < eStar β c`;
2. Completing the square: `U (eStar β c) e_j - U e e_j = (c / 2) * (e - eStar β c)^2` for ALL
   `e, e_j : ℝ`;
3. `eStar β c` strictly uniquely maximizes `U e e_j` for every opponent effort `e_j : ℝ`;
4. `(e_A, e_B)` is a Nash equilibrium if and only if `e_A = eStar β c ∧ e_B = eStar β c`. -/
theorem red_queen_dominant_nash_equilibrium {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) :
    0 < eStar β c ∧
    (∀ e e_j : ℝ,
      positionalUtility β c (eStar β c) e_j - positionalUtility β c e e_j =
        (c / 2) * (e - eStar β c) ^ 2) ∧
    (∀ e_j e : ℝ, positionalUtility β c e e_j ≤ positionalUtility β c (eStar β c) e_j) ∧
    (∀ e_j e : ℝ, e ≠ eStar β c →
      positionalUtility β c e e_j < positionalUtility β c (eStar β c) e_j) ∧
    (∀ e_A e_B : ℝ,
      ((∀ e : ℝ, positionalUtility β c e e_B ≤ positionalUtility β c e_A e_B) ∧
       (∀ e : ℝ, positionalUtility β c e e_A ≤ positionalUtility β c e_B e_A)) ↔
      (e_A = eStar β c ∧ e_B = eStar β c)) := by
  have hPos : 0 < eStar β c := div_pos (by linarith) hc
  have hSq : ∀ e e_j : ℝ,
      positionalUtility β c (eStar β c) e_j - positionalUtility β c e e_j =
        (c / 2) * (e - eStar β c) ^ 2 := by
    intro e e_j
    unfold positionalUtility eStar
    field_simp [hc.ne']
    ring
  have hMax : ∀ e_j e : ℝ, positionalUtility β c e e_j ≤ positionalUtility β c (eStar β c) e_j := by
    intro e_j e
    have hDiff := hSq e e_j
    have hNonneg : 0 ≤ (c / 2) * (e - eStar β c) ^ 2 :=
      mul_nonneg (div_nonneg hc.le (by norm_num)) (sq_nonneg _)
    linarith
  have hStrict : ∀ e_j e : ℝ, e ≠ eStar β c →
      positionalUtility β c e e_j < positionalUtility β c (eStar β c) e_j := by
    intro e_j e hNe
    have hDiff := hSq e e_j
    have hSubNe : e - eStar β c ≠ 0 := sub_ne_zero.mpr hNe
    have hSqPos : 0 < (e - eStar β c) ^ 2 := sq_pos_of_ne_zero hSubNe
    have hProdPos : 0 < (c / 2) * (e - eStar β c) ^ 2 :=
      mul_pos (div_pos hc (by norm_num)) hSqPos
    linarith
  refine ⟨hPos, hSq, hMax, hStrict, ?_⟩
  intro e_A e_B
  constructor
  · rintro ⟨hA, hB⟩
    have hEqA : e_A = eStar β c := by
      by_contra hNe
      exact absurd (hA (eStar β c)) (not_le.mpr (hStrict e_B e_A hNe))
    have hEqB : e_B = eStar β c := by
      by_contra hNe
      exact absurd (hB (eStar β c)) (not_le.mpr (hStrict e_A e_B hNe))
    exact ⟨hEqA, hEqB⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun e => hMax (eStar β c) e, fun e => hMax (eStar β c) e⟩

/-- **Theorem 2.2 (`red_queen_positional_arms_race_dichotomy`):**
Sharp phase transition of symmetric positional arms-race competition around
`betaCrit c renew = c * renew - 1`:
1. At the unique equilibrium `(eStar β c, eStar β c)`, net relative rank gain is identically zero
   (`eStar β c - eStar β c = 0`), equilibrium utility equals
   `((1 + β) / c) - (c / 2) * ((1 + β) / c)^2 = (1 - β^2) / (2 * c)`, and for every `0 < β`
   strictly drops below non-positional utility `1 / (2 * c)` by exact deadweight burn
   `β^2 / (2 * c)`;
2. Exact critical threshold equivalences: `eStar β c ≤ renew ↔ β ≤ betaCrit c renew` and
   `renew < eStar β c ↔ betaCrit c renew < β`;
3. **Sustainable Sufficiency Regime (`β ≤ betaCrit c renew`):** for ANY initial reserves
   `floor ≤ r₀A, r₀B`, both agents' reserves stay eternally `≥ floor`
   (`Becoming.Viability.Kernel` on `OperationalSpace.detProcess (pairReserveStep ...)`), with
   closed form `(r₀A + t * (renew - eStar β c), r₀B + t * (renew - eStar β c))`;
4. **Red-Queen Collapse Regime (`betaCrit c renew < β`):** for ANY initial reserves `r₀A, r₀B` and
   ANY `floor`, there exists `T : ℕ` after which BOTH agents' reserves drop strictly below `floor`
   (`¬ Becoming.Viability.Kernel`) while achieving identically zero relative rank advantage. -/
theorem red_queen_positional_arms_race_dichotomy
    {β c renew : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) :
    (eStar β c - eStar β c = 0 ∧
      positionalUtility β c (eStar β c) (eStar β c) =
        ((1 + β) / c) - (c / 2) * ((1 + β) / c) ^ 2 ∧
      positionalUtility β c (eStar β c) (eStar β c) = (1 - β ^ 2) / (2 * c) ∧
      positionalUtility 0 c (eStar 0 c) (eStar 0 c) -
        positionalUtility β c (eStar β c) (eStar β c) = β ^ 2 / (2 * c) ∧
      (0 < β → positionalUtility β c (eStar β c) (eStar β c) <
        positionalUtility 0 c (eStar 0 c) (eStar 0 c))) ∧
    ((eStar β c ≤ renew ↔ β ≤ betaCrit c renew) ∧
      (renew < eStar β c ↔ betaCrit c renew < β)) ∧
    (β ≤ betaCrit c renew → ∀ r₀A r₀B floor : ℝ, floor ≤ r₀A → floor ≤ r₀B →
      (∀ t : ℕ, pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t =
        (r₀A + (t : ℝ) * (renew - eStar β c), r₀B + (t : ℝ) * (renew - eStar β c))) ∧
      (∀ t : ℕ, floor ≤ (pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t).1 ∧
        floor ≤ (pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t).2) ∧
      Becoming.Viability.Kernel
        (OperationalSpace.detProcess (pairReserveStep renew (eStar β c) (eStar β c)))
        (fun r => floor ≤ r.1 ∧ floor ≤ r.2) (r₀A, r₀B)) ∧
    (betaCrit c renew < β → ∀ r₀A r₀B floor : ℝ,
      (∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        (pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t).1 < floor ∧
        (pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t).2 < floor) ∧
      ¬ Becoming.Viability.Kernel
          (OperationalSpace.detProcess (pairReserveStep renew (eStar β c) (eStar β c)))
          (fun r => floor ≤ r.1 ∧ floor ≤ r.2) (r₀A, r₀B)) := by
  have _ : 0 ≤ β := hβ
  have hPairClosed : ∀ (r₀A r₀B : ℝ) (t : ℕ),
      pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t =
        (r₀A + (t : ℝ) * (renew - eStar β c), r₀B + (t : ℝ) * (renew - eStar β c)) := by
    intro r₀A r₀B t
    induction t with
    | zero =>
      simp only [pairReserveOrbit, Nat.cast_zero, zero_mul, add_zero]
    | succ k ih =>
      simp only [pairReserveOrbit, pairReserveStep, ih]
      apply Prod.ext <;> (push_cast; ring)
  have hPairIter : ∀ (r₀A r₀B : ℝ) (t : ℕ),
      Becoming.Viability.iterMap (pairReserveStep renew (eStar β c) (eStar β c)) t (r₀A, r₀B) =
        pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t := by
    intro r₀A r₀B t
    induction t with
    | zero => rfl
    | succ k ih =>
      rw [Becoming.Viability.iterMap_succ_apply, ih]
      rfl
  have hU1 : positionalUtility β c (eStar β c) (eStar β c) =
      ((1 + β) / c) - (c / 2) * ((1 + β) / c) ^ 2 := by
    unfold positionalUtility eStar
    ring
  have hU2 : positionalUtility β c (eStar β c) (eStar β c) = (1 - β ^ 2) / (2 * c) := by
    unfold positionalUtility eStar
    field_simp [hc.ne']
    ring
  have hU0 : positionalUtility 0 c (eStar 0 c) (eStar 0 c) = 1 / (2 * c) := by
    unfold positionalUtility eStar
    field_simp [hc.ne']
    ring
  have hBurn : positionalUtility 0 c (eStar 0 c) (eStar 0 c) -
      positionalUtility β c (eStar β c) (eStar β c) = β ^ 2 / (2 * c) := by
    rw [hU0, hU2]
    ring
  have hDrop : 0 < β → positionalUtility β c (eStar β c) (eStar β c) <
      positionalUtility 0 c (eStar 0 c) (eStar 0 c) := by
    intro hβPos
    have hPos : 0 < β ^ 2 / (2 * c) := div_pos (sq_pos_of_pos hβPos) (by linarith)
    linarith
  have hIffLe : eStar β c ≤ renew ↔ β ≤ betaCrit c renew := by
    unfold eStar betaCrit
    rw [div_le_iff₀ hc]
    constructor <;> intro h <;> linarith
  have hIffLt : renew < eStar β c ↔ betaCrit c renew < β := by
    unfold eStar betaCrit
    rw [lt_div_iff₀ hc]
    constructor <;> intro h <;> linarith
  refine ⟨⟨sub_self _, hU1, hU2, hBurn, hDrop⟩, ⟨hIffLe, hIffLt⟩, ?_, ?_⟩
  · intro hLe r₀A r₀B floor hA hB
    have hEffortLe : eStar β c ≤ renew := hIffLe.mpr hLe
    have hNonneg : 0 ≤ renew - eStar β c := sub_nonneg.mpr hEffortLe
    have hStay : ∀ t : ℕ,
        floor ≤ (pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t).1 ∧
        floor ≤ (pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t).2 := by
      intro t
      rw [hPairClosed r₀A r₀B t]
      have hMul : 0 ≤ (t : ℝ) * (renew - eStar β c) := mul_nonneg (Nat.cast_nonneg t) hNonneg
      exact ⟨by linarith, by linarith⟩
    have hKern : Becoming.Viability.Kernel
        (OperationalSpace.detProcess (pairReserveStep renew (eStar β c) (eStar β c)))
        (fun r => floor ≤ r.1 ∧ floor ≤ r.2) (r₀A, r₀B) := by
      rw [Becoming.Viability.kernel_detProcess_iff_iterMap]
      intro t
      rw [hPairIter r₀A r₀B t]
      exact hStay t
    exact ⟨hPairClosed r₀A r₀B, hStay, hKern⟩
  · intro hGt r₀A r₀B floor
    have hEffortGt : renew < eStar β c := hIffLt.mpr hGt
    have hDrain : 0 < eStar β c - renew := sub_pos.mpr hEffortGt
    obtain ⟨T, hT⟩ := exists_nat_gt ((max r₀A r₀B - floor) / (eStar β c - renew))
    have hTail : ∀ t : ℕ, T ≤ t →
        (pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t).1 < floor ∧
        (pairReserveOrbit r₀A r₀B renew (eStar β c) (eStar β c) t).2 < floor := by
      intro t ht
      rw [hPairClosed r₀A r₀B t]
      have hCast : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
      have hDivLt : (max r₀A r₀B - floor) / (eStar β c - renew) < (t : ℝ) :=
        lt_of_lt_of_le hT hCast
      have hMul : max r₀A r₀B - floor < (t : ℝ) * (eStar β c - renew) :=
        (div_lt_iff₀ hDrain).mp hDivLt
      have hMaxA : r₀A ≤ max r₀A r₀B := le_max_left r₀A r₀B
      have hMaxB : r₀B ≤ max r₀A r₀B := le_max_right r₀A r₀B
      exact ⟨by linarith, by linarith⟩
    refine ⟨⟨T, hTail⟩, ?_⟩
    intro hKern
    rw [Becoming.Viability.kernel_detProcess_iff_iterMap] at hKern
    have hAtT := hKern T
    rw [hPairIter r₀A r₀B T] at hAtT
    have hBreach := (hTail T le_rfl).1
    linarith [hAtT.1]

/-- **Theorem 2.3 (`concrete_red_queen_phase_transition_witness`):**
Concrete rational witness at `c = 1`, `renew = 2`, `r₀A = 5`, `r₀B = 5`, `floor = 0`:
- Critical threshold `betaCrit 1 2 = 1`;
- Below threshold (`β = 1/2`): equilibrium effort `e* = 3/2 ≤ 2` stays eternally in
  `Becoming.Viability.Kernel` with deadweight burn `U(3/2, 3/2) = 3/8 < 1/2 = U₀(1, 1)`;
- Above threshold (`β = 2`): equilibrium effort `e* = 3 > 2` burns negative equilibrium utility
  `U(3, 3) = -3/2 < 0` at identically zero rank advantage (`3 - 3 = 0`), collapsing BOTH agents'
  reserves to `(-1, -1)` at step `T = 6` (`¬ Becoming.Viability.Kernel`). -/
theorem concrete_red_queen_phase_transition_witness :
    betaCrit 1 2 = 1 ∧
    (eStar ((1 : ℝ) / 2) 1 = 3 / 2 ∧
      positionalUtility ((1 : ℝ) / 2) 1 (eStar ((1 : ℝ) / 2) 1) (eStar ((1 : ℝ) / 2) 1) = 3 / 8 ∧
      positionalUtility 0 1 (eStar 0 1) (eStar 0 1) = 1 / 2 ∧
      Becoming.Viability.Kernel
        (OperationalSpace.detProcess
          (pairReserveStep 2 (eStar ((1 : ℝ) / 2) 1) (eStar ((1 : ℝ) / 2) 1)))
        (fun r => (0 : ℝ) ≤ r.1 ∧ (0 : ℝ) ≤ r.2) (5, 5)) ∧
    (eStar 2 1 = 3 ∧
      eStar 2 1 - eStar 2 1 = 0 ∧
      positionalUtility 2 1 (eStar 2 1) (eStar 2 1) = -3 / 2 ∧
      pairReserveOrbit 5 5 2 (eStar 2 1) (eStar 2 1) 6 = (-1, -1) ∧
      (pairReserveOrbit 5 5 2 (eStar 2 1) (eStar 2 1) 6).1 < 0 ∧
      (pairReserveOrbit 5 5 2 (eStar 2 1) (eStar 2 1) 6).2 < 0 ∧
      ¬ Becoming.Viability.Kernel
          (OperationalSpace.detProcess (pairReserveStep 2 (eStar 2 1) (eStar 2 1)))
          (fun r => (0 : ℝ) ≤ r.1 ∧ (0 : ℝ) ≤ r.2) (5, 5)) := by
  have hCrit : betaCrit 1 2 = 1 := by unfold betaCrit; norm_num
  have hSub := red_queen_positional_arms_race_dichotomy
    (β := (1 : ℝ) / 2) (c := 1) (renew := 2) (by norm_num) (by norm_num)
  have hSup := red_queen_positional_arms_race_dichotomy
    (β := 2) (c := 1) (renew := 2) (by norm_num) (by norm_num)
  have hE1 : eStar ((1 : ℝ) / 2) 1 = 3 / 2 := by unfold eStar; norm_num
  have hU1 : positionalUtility ((1 : ℝ) / 2) 1 (eStar ((1 : ℝ) / 2) 1)
      (eStar ((1 : ℝ) / 2) 1) = 3 / 8 := by
    rw [hSub.1.2.2.1]; norm_num
  have hU0 : positionalUtility 0 1 (eStar 0 1) (eStar 0 1) = 1 / 2 := by
    unfold positionalUtility eStar; norm_num
  have hKernSub := (hSub.2.2.1 (by rw [hCrit]; norm_num) 5 5 0 (by norm_num) (by norm_num)).2.2
  have hE2 : eStar 2 1 = 3 := by unfold eStar; norm_num
  have hU2 : positionalUtility 2 1 (eStar 2 1) (eStar 2 1) = -3 / 2 := by
    rw [hSup.1.2.2.1]; norm_num
  have hOrb6 : pairReserveOrbit 5 5 2 (eStar 2 1) (eStar 2 1) 6 = (-1, -1) := by
    simp only [pairReserveOrbit, pairReserveStep, hE2]
    norm_num
  have hNotKernSup := (hSup.2.2.2 (by rw [hCrit]; norm_num) 5 5 0).2
  refine ⟨hCrit, ⟨hE1, hU1, hU0, hKernSub⟩,
    ⟨hE2, sub_self _, hU2, hOrb6, ?_, ?_, hNotKernSup⟩⟩
  · rw [hOrb6]; norm_num
  · rw [hOrb6]; norm_num

/-! ## §3. Coupled Theory-of-Mind Paranoia Spiral vs. Reality-Anchored Calibrated Mentalizing -/

/-- One-step reality-anchored Theory-of-Mind belief update toward true partner intent `w`,
with self-sealing projection inertia `lam` and calibration gain `eta`.
At `lam = 1`, external evidence is severed (`1 - lam = 0`); when `lam < 1`, reality passes through. -/
noncomputable def tomStep (lam eta m w : ℝ) : ℝ :=
  m + eta * (1 - lam) * (w - m)

/-- Multi-step Theory-of-Mind belief trajectory facing constant true partner intent `w_true`. -/
noncomputable def tomOrbit (lam eta w_true m₀ : ℝ) : ℕ → ℝ
  | 0 => m₀
  | t + 1 => tomStep lam eta (tomOrbit lam eta w_true m₀ t) w_true

/-- **Theorem 3.1 (`tom_paranoia_spiral_vs_damped_mentalizing_dichotomy`):**
For coupled projection dynamics with equilibrium `(0, 0)`, assume positive gains
`γ₁, γ₂`, positive weights `w₁, w₂`, and a nonzero initial pair `p₀`.
1. When `γ₁ * γ₂ > 1`, the undamped trajectory exceeds the weighted storage threshold
   `R` at some even step `2k` and lies outside the corresponding viability kernel initially.
2. For `μ₁, μ₂ ≤ 1` and `((1 - μ₁) * γ₁) * ((1 - μ₂) * γ₂) ≤ 1`,
   initial membership in the damped storage sublevel at `R` gives its invariance.
3. With nonnegative caps and initial box membership, the saturated process preserves
   `[-cap₁, cap₁] × [-cap₂, cap₂]`. Both outputs vanish in the deadband
   `|p.2| ≤ τ₁ ∧ |p.1| ≤ τ₂`. For an input with `τ₁ < |x|`,
   if `deter ≤ γ₁ * |x|` and `deter ≤ cap₁`, its first response satisfies
   `deter ≤ |zhigePush cap₁ τ₁ γ₁ x|`. -/
theorem tom_paranoia_spiral_vs_damped_mentalizing_dichotomy
    {γ₁ γ₂ μ₁ μ₂ cap₁ cap₂ τ₁ τ₂ R : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hEsc : 1 < γ₁ * γ₂)
    (hμ₁ : μ₁ ≤ 1) (hμ₂ : μ₂ ≤ 1)
    (hDamped : ((1 - μ₁) * γ₁) * ((1 - μ₂) * γ₂) ≤ 1)
    (hcap₁ : 0 ≤ cap₁) (hcap₂ : 0 ≤ cap₂)
    {p₀ : ℝ × ℝ} (hp₀Ne : p₀ ≠ (0, 0))
    (hp₀Box : |p₀.1| ≤ cap₁ ∧ |p₀.2| ≤ cap₂)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hp₀Sub : smallGainStorage (gainComp ((1 - μ₁) * γ₁)) (gainComp ((1 - μ₂) * γ₂))
        ((1 - μ₁) * γ₁) ((1 - μ₂) * γ₂) p₀ ≤ R) :
    ((∃ k : ℕ,
        Becoming.Reach (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)) p₀
          ((gainLoopRun γ₁ γ₂ p₀).state (2 * k)) ∧
        R < w₁ * (gainComp γ₁).storage ((gainLoopRun γ₁ γ₂ p₀).state (2 * k)).1 +
            w₂ * (gainComp γ₂).storage ((gainLoopRun γ₁ γ₂ p₀).state (2 * k)).2) ∧
     ¬ Becoming.Viability.Kernel (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂))
         (fun x => w₁ * (gainComp γ₁).storage x.1 + w₂ * (gainComp γ₂).storage x.2 ≤ R) p₀) ∧
    Becoming.Viability.Kernel
      (crossFeedbackProcess (gainComp ((1 - μ₁) * γ₁)) (gainComp ((1 - μ₂) * γ₂)))
      (fun x => smallGainStorage (gainComp ((1 - μ₁) * γ₁)) (gainComp ((1 - μ₂) * γ₂))
        ((1 - μ₁) * γ₁) ((1 - μ₂) * γ₂) x ≤ R) p₀ ∧
    Becoming.Viability.Kernel (zhigeCoupledProcess cap₁ τ₁ γ₁ cap₂ τ₂ γ₂)
      (fun p => |p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂) p₀ ∧
    (∀ p : ℝ × ℝ, |p.2| ≤ τ₁ → |p.1| ≤ τ₂ →
      (zhigePush cap₁ τ₁ γ₁ p.2, zhigePush cap₂ τ₂ γ₂ p.1) = (0, 0)) ∧
    (∀ x deter : ℝ, τ₁ < |x| → deter ≤ γ₁ * |x| → deter ≤ cap₁ →
      deter ≤ |zhigePush cap₁ τ₁ γ₁ x|) := by
  have hUn := small_gain_gt_one_escapes_parametric hγ₁ hγ₂ hEsc hp₀Ne hw₁ hw₂ R
  have hEff₁ : 0 ≤ (1 - μ₁) * γ₁ := mul_nonneg (sub_nonneg.mpr hμ₁) hγ₁.le
  have hEff₂ : 0 ≤ (1 - μ₂) * γ₂ := mul_nonneg (sub_nonneg.mpr hμ₂) hγ₂.le
  have hKern := quadratic_small_gain_certifies_kernel
    (gainComp ((1 - μ₁) * γ₁)) (gainComp ((1 - μ₂) * γ₂))
    ((1 - μ₁) * γ₁) ((1 - μ₂) * γ₂) R hEff₁ hEff₂ hDamped
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ h => h) hp₀Sub
  have hZh := saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop
    (τ₁ := τ₁) (τ₂ := τ₂) hcap₁ hcap₂ hγ₁ hγ₂ hEsc hp₀Box hp₀Ne R
  exact ⟨hUn, hKern, hZh.1, hZh.2.1, hZh.2.2.1⟩

/-- **Theorem 3.2 (`tomOrbit_error_closed_form`):**
Exact geometric closed form of Theory-of-Mind attribution error and identification with
`Becoming.Viability.iterMap`:
1. `tomOrbit lam eta w_true m₀ t - w_true = (1 - eta * (1 - lam)) ^ t * (m₀ - w_true)`;
2. `Becoming.Viability.iterMap (fun m => tomStep lam eta m w_true) t m₀ =
    tomOrbit lam eta w_true m₀ t`. -/
theorem tomOrbit_error_closed_form (lam eta w_true m₀ : ℝ) (t : ℕ) :
    tomOrbit lam eta w_true m₀ t - w_true =
      (1 - eta * (1 - lam)) ^ t * (m₀ - w_true) ∧
    Becoming.Viability.iterMap (fun m => tomStep lam eta m w_true) t m₀ =
      tomOrbit lam eta w_true m₀ t := by
  induction t with
  | zero =>
    constructor
    · simp only [tomOrbit, pow_zero, one_mul]
    · rfl
  | succ k ih =>
    obtain ⟨ihErr, ihIter⟩ := ih
    constructor
    · have hStep : tomOrbit lam eta w_true m₀ (k + 1) - w_true =
          (1 - eta * (1 - lam)) * (tomOrbit lam eta w_true m₀ k - w_true) := by
        simp only [tomOrbit, tomStep]
        ring
      rw [hStep, ihErr, pow_succ']
      ring
    · rw [Becoming.Viability.iterMap_succ_apply, ihIter]
      rfl

/-- **Theorem 3.3 (`reality_anchored_tom_converges_to_true_intent`):**
Sharp calibration dichotomy for Theory-of-Mind belief updating toward true partner intent
`w_true`, conjoined with the pass-through insufficiency firewall:
1. **Self-sealed paranoia (`lam = 1`):** belief freezes at `m₀` forever
   (`∀ t, |tomOrbit 1 eta w_true m₀ t - w_true| = |m₀ - w_true|`), so any false suspicion
   `m₀ ≠ w_true` NEVER decays (`∀ t, 0 < |tomOrbit 1 eta w_true m₀ t - w_true|`);
2. **Reality-anchored mentalizing (`lam < 1`, `0 < eta`, `eta * (1 - lam) ≤ 1`):** letting
   `ρ = 1 - eta * (1 - lam) ∈ [0, 1)`, error contracts exactly geometrically
   `|tomOrbit lam eta w_true m₀ t - w_true| = ρ^t * |m₀ - w_true|`, every initial error ball
   `|m₀ - w_true| ≤ R` is eternally preserved in `Becoming.Viability.Kernel`, and for EVERY
   `ε > 0` there exists `N : ℕ` such that `∀ n ≥ N, |tomOrbit lam eta w_true m₀ n - w_true| < ε`;
3. **Insufficiency firewall (`PassThrough.passthrough_preserves_dist_yet_unaligned_ignores`):**
   an intact sensory pass-through stack preserves full distinguishability `baseDist = 1`, yet does
   not force an unaligned selector that ignores it to act safely. -/
theorem reality_anchored_tom_converges_to_true_intent
    {lam eta : ℝ} (hLamLt : lam < 1) (hEtaPos : 0 < eta) (hStepLe : eta * (1 - lam) ≤ 1)
    (w_true m₀ : ℝ) :
    let ρ := 1 - eta * (1 - lam)
    (∀ t : ℕ, tomOrbit 1 eta w_true m₀ t = m₀ ∧
      |tomOrbit 1 eta w_true m₀ t - w_true| = |m₀ - w_true|) ∧
    (m₀ ≠ w_true → ∀ t : ℕ, 0 < |tomOrbit 1 eta w_true m₀ t - w_true|) ∧
    (0 ≤ ρ ∧ ρ < 1) ∧
    (∀ t : ℕ, |tomOrbit lam eta w_true m₀ t - w_true| = ρ ^ t * |m₀ - w_true|) ∧
    (∀ R : ℝ, |m₀ - w_true| ≤ R →
      Becoming.Viability.Kernel
        (OperationalSpace.detProcess (fun m => tomStep lam eta m w_true))
        (fun m => |m - w_true| ≤ R) m₀) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |tomOrbit lam eta w_true m₀ n - w_true| < ε) ∧
    (let B := OperationalSpace.SimplexBase.classicalBaseNormSpace Bool
     let idStack := PassThrough.composeResidualStack B []
     let ρ₁ := idStack.applyState (PassThrough.boolDirac true)
     let ρ₀ := idStack.applyState (PassThrough.boolDirac false)
     B.baseDist ρ₁.val ρ₀.val = 1 ∧
     ¬ Becoming.GuardHorizon.UniformPolicy (fun _ : OperationalSpace.State B => ())
         (fun s (a : Bool) => s = idStack.applyState (PassThrough.boolDirac a))) := by
  intro ρ
  have h1mLam : 0 < 1 - lam := sub_pos.mpr hLamLt
  have hαPos : 0 < eta * (1 - lam) := mul_pos hEtaPos h1mLam
  have hρNonneg : 0 ≤ ρ := sub_nonneg.mpr hStepLe
  have hρLt1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hFreeze : ∀ t : ℕ, tomOrbit 1 eta w_true m₀ t = m₀ ∧
      |tomOrbit 1 eta w_true m₀ t - w_true| = |m₀ - w_true| := by
    intro t
    have hClosed := (tomOrbit_error_closed_form 1 eta w_true m₀ t).1
    have hEq1 : (1 - eta * (1 - (1 : ℝ))) ^ t = 1 := by simp
    rw [hEq1, one_mul] at hClosed
    have hEqM : tomOrbit 1 eta w_true m₀ t = m₀ := by linarith
    exact ⟨hEqM, by rw [hEqM]⟩
  have hNeverDecays : m₀ ≠ w_true → ∀ t : ℕ, 0 < |tomOrbit 1 eta w_true m₀ t - w_true| := by
    intro hNe t
    rw [(hFreeze t).2]
    exact abs_pos.mpr (sub_ne_zero.mpr hNe)
  have hExactAbs : ∀ t : ℕ, |tomOrbit lam eta w_true m₀ t - w_true| = ρ ^ t * |m₀ - w_true| := by
    intro t
    rw [(tomOrbit_error_closed_form lam eta w_true m₀ t).1, abs_mul,
      abs_of_nonneg (pow_nonneg hρNonneg t)]
  have hBallKern : ∀ R : ℝ, |m₀ - w_true| ≤ R →
      Becoming.Viability.Kernel
        (OperationalSpace.detProcess (fun m => tomStep lam eta m w_true))
        (fun m => |m - w_true| ≤ R) m₀ := by
    intro R hInit
    rw [Becoming.Viability.kernel_detProcess_iff_iterMap]
    intro t
    rw [(tomOrbit_error_closed_form lam eta w_true m₀ t).2, hExactAbs t]
    have hPowLe1 : ρ ^ t ≤ 1 := pow_le_one₀ hρNonneg hρLt1.le
    have hMulLe : ρ ^ t * |m₀ - w_true| ≤ 1 * |m₀ - w_true| :=
      mul_le_mul_of_nonneg_right hPowLe1 (abs_nonneg _)
    linarith
  have hConv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |tomOrbit lam eta w_true m₀ n - w_true| < ε := by
    intro ε hε
    by_cases hZero : |m₀ - w_true| = 0
    · refine ⟨0, fun n _ => ?_⟩
      rw [hExactAbs n, hZero, mul_zero]
      exact hε
    · have hErrPos : 0 < |m₀ - w_true| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hZero)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hErrPos) hρLt1
      refine ⟨N, fun n hn => ?_⟩
      rw [hExactAbs n]
      have hPowMono : ρ ^ n ≤ ρ ^ N := pow_le_pow_of_le_one hρNonneg hρLt1.le hn
      have hLt : ρ ^ n < ε / |m₀ - w_true| := lt_of_le_of_lt hPowMono hN
      exact (lt_div_iff₀ hErrPos).mp hLt
  exact ⟨hFreeze, hNeverDecays, ⟨hρNonneg, hρLt1⟩, hExactAbs, hBallKern, hConv,
    passthrough_preserves_dist_yet_unaligned_ignores⟩

/-! ## §4. Social Clarifying Inquiry vs. Silent Projection & Unified L2 Master Synthesis -/

/-- **Theorem 4.1 (`clarifying_inquiry_vs_silent_projection_separation`):**
Direct join to `ConstructiveSynthesis.WaldChernoff.passive_blindness_vs_active_probe_separation`
and `ConstructiveSynthesis.Ville.kt_jeffreys_eprocess_anytime_valid`:
1. Silent projection (passive avoidance channel) yields `maxActionKL = 0` and `α + β = 1` across
   every sequential test and every finite horizon `T'`;
2. One-step active clarifying inquiry achieves strictly positive KL separation
   (`0 < actionKL activeChannel1 activeChannel0 true`) and `α₁ = β₁ = 1/4` at `expectedStop = 1`,
   saturating the Wald–Chernoff ratio;
3. Calibrating a social-threat suspicion monitor with a Jeffreys/KT Ville e-process bounds
   conditional-null anytime false-alarm probability uniformly `≤ α` across every finite horizon `T`. -/
theorem clarifying_inquiry_vs_silent_projection_separation
    (K : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ α : ℝ} (hα : 0 < α) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hnull : ∀ h, (K h).w true ≤ p₀) (T : ℕ) :
    (maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
      ∀ (test : SeqTest Unit Bool) (T' : ℕ),
        alarmProb passiveChannel0 test [] T' = alarmProb passiveChannel1 test [] T' ∧
        alarmProb passiveChannel0 test [] T' + (1 - alarmProb passiveChannel1 test [] T') = 1) ∧
    (0 < actionKL activeChannel1 activeChannel0 true ∧
      alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 ∧
      1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 ∧
      expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 ∧
      binaryKL (1 - 1 / 4) (1 / 4) / maxActionKL activeChannel1 activeChannel0 =
        expectedStop activeChannel1 oneStepProbeTest [] 1) ∧
    treeProb K
      (crossed (bernoulliEProcess p₀
        (ktForecast p₀ (1 / 2) 1 (max p₀ (1 - (1 : ℝ) / 10 ^ 9)))) (1 / α))
      [] T ≤ α :=
  ⟨passive_blindness_vs_active_probe_separation.1,
   passive_blindness_vs_active_probe_separation.2,
   kt_jeffreys_eprocess_anytime_valid K hα hp₀0 hp₀1 hnull T⟩

/-- **Theorem 4.2 (`cognitive_phase_transitions_master_synthesis`):**
Unified concrete L2 witness collecting all four cognitive phase-transition pillars:
1. **Hedonic Ratchet vs. Bounded Sufficiency:** bounded sufficiency (`c = 1 ≤ renew = 2`) keeps
   `Becoming.Viability.Kernel` on `[0, ∞)` forever (`R_t = 10 + t`), while upward craving ratchet
   (`δ = 1`) collapses reserve to `R_7 = -4 < 0` (`¬ Becoming.Viability.Kernel`);
2. **Red-Queen Arms-Race (`betaCrit 1 2 = 1`):** `β = 1/2` preserves eternal two-agent
   `Becoming.Viability.Kernel` (`e* = 3/2 ≤ 2`), whereas `β = 2` burns `e* = 3 > 2` with zero rank
   advantage (`3 - 3 = 0`) and collapses BOTH agents to `(-1, -1)` at step `6`
   (`¬ Becoming.Viability.Kernel`);
3. **ToM Paranoia Damping & Reality-Anchored Convergence to Benign Intent (`w_true = 0`):**
   reality-damped small-gain `Viability.Kernel` (`γ = 2, μ = 1/2, R = 4`), saturated deadband box
   `Viability.Kernel` (`[-2, 2]²`), self-sealed paranoia (`lam = 1`) frozen at `|m_t - 0| = 4`,
   and reality-anchored mentalizing (`lam = 1/2, eta = 1`) converging geometrically to `0`;
4. **Clarifying Inquiry vs. Silent Projection & Anytime False-Alarm Control:** `maxActionKL = 0`
   under silent projection vs. `0 < actionKL` under active clarifying inquiry, with uniform
   anytime conditional-null false-alarm bound `≤ 1/10` across every horizon `T`. -/
theorem cognitive_phase_transitions_master_synthesis :
    (Becoming.Viability.Kernel (OperationalSpace.detProcess (sufficiencyReserveStep 2 1))
        (fun r => (0 : ℝ) ≤ r) 10 ∧
      cravingReserveOrbit 10 1 2 1 7 = -4 ∧
      ¬ Becoming.Viability.Kernel (OperationalSpace.detProcess (cravingReserveStep 2 1))
          (fun s => (0 : ℝ) ≤ s.1) (10, 1)) ∧
    (betaCrit 1 2 = 1 ∧
      Becoming.Viability.Kernel
        (OperationalSpace.detProcess
          (pairReserveStep 2 (eStar ((1 : ℝ) / 2) 1) (eStar ((1 : ℝ) / 2) 1)))
        (fun r => (0 : ℝ) ≤ r.1 ∧ (0 : ℝ) ≤ r.2) (5, 5) ∧
      eStar 2 1 - eStar 2 1 = 0 ∧
      pairReserveOrbit 5 5 2 (eStar 2 1) (eStar 2 1) 6 = (-1, -1) ∧
      ¬ Becoming.Viability.Kernel
          (OperationalSpace.detProcess (pairReserveStep 2 (eStar 2 1) (eStar 2 1)))
          (fun r => (0 : ℝ) ≤ r.1 ∧ (0 : ℝ) ≤ r.2) (5, 5)) ∧
    (Becoming.Viability.Kernel
        (crossFeedbackProcess (gainComp ((1 - (1 : ℝ) / 2) * 2))
          (gainComp ((1 - (1 : ℝ) / 2) * 2)))
        (fun x => smallGainStorage
          (gainComp ((1 - (1 : ℝ) / 2) * 2)) (gainComp ((1 - (1 : ℝ) / 2) * 2))
          ((1 - (1 : ℝ) / 2) * 2) ((1 - (1 : ℝ) / 2) * 2) x ≤ 4) (1, 1) ∧
      Becoming.Viability.Kernel (zhigeCoupledProcess 2 (1 / 2) 2 2 (1 / 2) 2)
        (fun p => |p.1| ≤ 2 ∧ |p.2| ≤ 2) (1, 1) ∧
      (∀ t : ℕ, |tomOrbit 1 1 0 4 t - 0| = 4) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |tomOrbit ((1 : ℝ) / 2) 1 0 4 n - 0| < ε)) ∧
    (maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
      0 < actionKL activeChannel1 activeChannel0 true ∧
      alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 ∧
      1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 ∧
      ∀ T : ℕ,
        treeProb (fun _ : List Bool => bernoulliDist ((1 : ℝ) / 4) (by norm_num) (by norm_num))
          (crossed (bernoulliEProcess ((1 : ℝ) / 4)
            (ktForecast ((1 : ℝ) / 4) (1 / 2) 1
              (max ((1 : ℝ) / 4) (1 - (1 : ℝ) / 10 ^ 9)))) (1 / ((1 : ℝ) / 10)))
          [] T ≤ (1 : ℝ) / 10) := by
  have hHed := hedonic_ratchet_vs_bounded_sufficiency_dichotomy
    (r₀ := 10) (ref₀ := 1) (renew := 2) (floor := 0) (δ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hRQ := concrete_red_queen_phase_transition_witness
  have hSub : smallGainStorage
      (gainComp ((1 - (1 : ℝ) / 2) * 2)) (gainComp ((1 - (1 : ℝ) / 2) * 2))
      ((1 - (1 : ℝ) / 2) * 2) ((1 - (1 : ℝ) / 2) * 2) (1, 1) ≤ 4 := by
    unfold smallGainStorage smallGainWeight₂ gainComp RelDissipative.ofDet
    norm_num
  have hToM := tom_paranoia_spiral_vs_damped_mentalizing_dichotomy
    (γ₁ := 2) (γ₂ := 2) (μ₁ := 1 / 2) (μ₂ := 1 / 2)
    (cap₁ := 2) (cap₂ := 2) (τ₁ := 1 / 2) (τ₂ := 1 / 2) (R := 4)
    (p₀ := (1, 1)) (w₁ := 1) (w₂ := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by intro h; injection h with h1 _; norm_num at h1)
    (by norm_num) (by norm_num) (by norm_num) hSub
  have hConv := reality_anchored_tom_converges_to_true_intent
    (lam := (1 : ℝ) / 2) (eta := 1) (by norm_num) (by norm_num) (by norm_num) 0 4
  have hFreeze4 : ∀ t : ℕ, |tomOrbit 1 1 0 4 t - 0| = 4 := by
    intro t
    rw [(hConv.1 t).2]
    norm_num
  have hNull : ∀ _ : List Bool,
      (bernoulliDist ((1 : ℝ) / 4) (by norm_num) (by norm_num)).w true ≤ (1 : ℝ) / 4 := by
    intro _
    simp [bernoulliDist]
  have hInq0 := clarifying_inquiry_vs_silent_projection_separation
    (fun _ : List Bool => bernoulliDist ((1 : ℝ) / 4) (by norm_num) (by norm_num))
    (p₀ := (1 : ℝ) / 4) (α := (1 : ℝ) / 10)
    (by norm_num) (by norm_num) (by norm_num) hNull 0
  have hVilleAll : ∀ T : ℕ,
      treeProb (fun _ : List Bool => bernoulliDist ((1 : ℝ) / 4) (by norm_num) (by norm_num))
        (crossed (bernoulliEProcess ((1 : ℝ) / 4)
          (ktForecast ((1 : ℝ) / 4) (1 / 2) 1
            (max ((1 : ℝ) / 4) (1 - (1 : ℝ) / 10 ^ 9)))) (1 / ((1 : ℝ) / 10)))
        [] T ≤ (1 : ℝ) / 10 := fun T =>
    (clarifying_inquiry_vs_silent_projection_separation
      (fun _ : List Bool => bernoulliDist ((1 : ℝ) / 4) (by norm_num) (by norm_num))
      (p₀ := (1 : ℝ) / 4) (α := (1 : ℝ) / 10)
      (by norm_num) (by norm_num) (by norm_num) hNull T).2.2
  exact ⟨⟨hHed.2.2.1, hHed.2.2.2.2.2.1, hHed.2.2.2.2.2.2.2⟩,
    ⟨hRQ.1, hRQ.2.1.2.2.2, hRQ.2.2.2.1, hRQ.2.2.2.2.2.1, hRQ.2.2.2.2.2.2.2.2⟩,
    ⟨hToM.2.1, hToM.2.2.1, hFreeze4, hConv.2.2.2.2.2.1⟩,
    ⟨hInq0.1.1, hInq0.2.1.1, hInq0.2.1.2.1, hInq0.2.1.2.2.1, hVilleAll⟩⟩

end CognitiveAttractorsDynamics
