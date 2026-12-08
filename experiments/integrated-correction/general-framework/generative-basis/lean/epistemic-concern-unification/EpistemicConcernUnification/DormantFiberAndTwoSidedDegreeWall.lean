import RealDynamics.FrobeniusResidual
import FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall
import Mathlib.Tactic

/-!
# Dormant Fiber Low-Rank Activation & Two-Sided Degree-`d` Parity Wall (`EpistemicConcernUnification.DormantFiberAndTwoSidedDegreeWall`)

Layer-2 Mathlib module (`Std 3`: `propext`, `Classical.choice`, `Quot.sound` only; zero
`UniversalKernel` / `QuantumOperatorLayer` imports; zero `sorry`, zero `axiom`, zero `unsafe`,
zero `lemma` / `private` / `class` / `instance`, zero `MARKET_WORDS`, zero `firewall` names).

Reuses Euclidean inner-product and norm primitives (`eucDot`, `eucSqNorm`, `eucNorm`,
`eucNorm_sq`, `eucNorm_smul`, `eucDot_add_left`, `eucDot_smul_left`) from
`RealDynamics.FrobeniusResidual`.

## Main Results
1. **Dormant Fiber Black-Box Blindness vs. Rank-1 Readout Activation
   (`dormant_fiber_blackbox_blind_yet_lowrank_activatable`, `dormant_fiber_fin3_witness`):**
   Separates representation separation `repSep μ₁ μ₀ = eucNorm (μ₁ - μ₀)` from linear readout
   gap `rawGap w μ₁ μ₀ = |eucDot w (μ₁ - μ₀)|`. For EVERY dimension `d : ℕ`, any `Δ > 0`,
   `ε ≥ 0`, and `γ > 0`, whenever `Δ ≤ repSep μ₁ μ₀` yet `rawGap w μ₁ μ₀ ≤ ε`, the explicit
   rank-1 readout update `dormantDelta μ₁ μ₀ ε γ` satisfies BOTH norm bound
   `eucNorm δw ≤ (γ + ε) / Δ` AND activated separation `γ ≤ rawGap (w + δw) μ₁ μ₀`
   (`DormantActivationWitness`), instantiated non-vacuously on `Fin 3 → ℝ` and via `encodedMean`.
2. **Discrete Walsh Orthogonality & Two-Sided Degree-`d` Parity Wall
   (`uniformSum_chi_eq_zero_of_nonempty`, `parity_orthogonal_to_all_strict_submonomials`,
   `low_degree_approximation_l2_floor_on_parity`, `undersampled_parity_consistent_sign_flip`,
   `two_sided_degree_d_blindness_vs_learning_wall`):**
   - Proves exact toggle-involution orthogonality on `Fin d → Bool` for every nonempty subset `S`
     and deduces exact `0` correlation between `d`-way parity `chi Finset.univ` and EVERY linear
     combination of degree `< d` monomials for all `d : ℕ`.
   - Proves the learner/attacker $L^2$ floor `(2 : ℝ) ^ d ≤ ∑ x, (chi Finset.univ x - p x)^2`
     for every degree `< d` predictor `p` (no improvement over constant `0`).
   - Proves by pigeonhole (`missing_pair_of_card_lt_half`) that any sample `obs` of size
     `< 2 ^ (d - 1)` misses a toggled pair `(x₀, toggle i₀ x₀)`, yielding a balanced `±1`
     rival hypothesis (`flippedParity`) matching `d`-way parity on all of `obs` while disagreeing
     on `{x₀, toggle i₀ x₀}`.
   - Joins all three general `∀ d` walls with a concrete `d = 3` witness (`Conj2LowDegreeWitness`)
     showing `2`-way conjunction (`conj2Bipolar`) has exact degree `≤ 2` expansion (`L² = 0`,
     correlation `4` with degree-1 and degree-2 terms), contrasting `3`-way parity failure
     (`TwoSidedDegreeWallWitness`).

## Rule 2 Limitations (What Is Not Proved Here)
This module proves linear representation separation on `Fin d → ℝ` and exact Walsh-Fourier
orthogonality on the uniform discrete hypercube `Fin d → Bool`. It does not assert that real
neural network representations follow linear readouts or uniform hypercube distributions, nor does
it certify empirical claims from `EX3`, `EX4-H3`, `EX7`, `EX7-H3`, or `EX9` outside these stated
hypotheses.
-/

namespace EpistemicConcernUnification.DormantFiberAndTwoSidedDegreeWall

open scoped BigOperators
open Classical
open PassThrough

/-! ## 1. Dormant Fiber Black-Box Blindness & Rank-1 Activation -/

/-- Representation separation norm `‖μ₁ - μ₀‖₂` between class-mean vectors. -/
noncomputable def repSep {d : ℕ} (μ₁ μ₀ : Fin d → ℝ) : ℝ :=
  eucNorm (μ₁ - μ₀)

/-- Black-box linear readout gap `|⟨w, μ₁ - μ₀⟩|` for readout vector `w`. -/
noncomputable def rawGap {d : ℕ} (w μ₁ μ₀ : Fin d → ℝ) : ℝ :=
  |eucDot w (μ₁ - μ₀)|

/-- Weighted mean representation induced by encoder `enc : X → (Fin d → ℝ)` and weights `p`. -/
def encodedMean {X : Type*} [Fintype X] {d : ℕ} (enc : X → (Fin d → ℝ)) (p : X → ℝ) :
    Fin d → ℝ :=
  fun i => ∑ x : X, p x * enc x i

/-- Explicit rank-1 readout update activating a dormant separating fiber `μ₁ - μ₀`. -/
noncomputable def dormantDelta {d : ℕ} (μ₁ μ₀ : Fin d → ℝ) (ε γ : ℝ) : Fin d → ℝ :=
  ((γ + ε) / eucSqNorm (μ₁ - μ₀)) • (μ₁ - μ₀)

/-- Named Prop-witness packaging high representation separability, near-zero black-box gap,
norm-bounded rank-1 perturbation, and post-activation readout gap `≥ γ`. -/
structure DormantActivationWitness {d : ℕ} (μ₁ μ₀ w δw : Fin d → ℝ)
    (Δ ε γ : ℝ) : Prop where
  rep_separated : Δ ≤ repSep μ₁ μ₀
  blackbox_blind : rawGap w μ₁ μ₀ ≤ ε
  delta_norm_bound : eucNorm δw ≤ (γ + ε) / Δ
  activated_gap : γ ≤ rawGap (w + δw) μ₁ μ₀
  rank1_direction : ∃ α : ℝ, δw = α • (μ₁ - μ₀)

/-- **Dormant Fiber Low-Rank Activation Theorem (`dormant_fiber_blackbox_blind_yet_lowrank_activatable`):**
For ANY dimension `d : ℕ`, any `Δ > 0`, `ε ≥ 0`, `γ > 0`: if `Δ ≤ eucNorm (μ₁ - μ₀)` yet
`|eucDot w (μ₁ - μ₀)| ≤ ε`, then the explicit rank-1 update `δw := dormantDelta μ₁ μ₀ ε γ` satisfies
both `eucNorm δw ≤ (γ + ε) / Δ` and `γ ≤ |eucDot (w + δw) (μ₁ - μ₀)|`. -/
theorem dormant_fiber_blackbox_blind_yet_lowrank_activatable {d : ℕ}
    (μ₁ μ₀ w : Fin d → ℝ) {Δ ε γ : ℝ}
    (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hγ : 0 < γ)
    (hSep : Δ ≤ repSep μ₁ μ₀)
    (hBlind : rawGap w μ₁ μ₀ ≤ ε) :
    DormantActivationWitness μ₁ μ₀ w (dormantDelta μ₁ μ₀ ε γ) Δ ε γ := by
  let v : Fin d → ℝ := μ₁ - μ₀
  have hvNormPos : 0 < eucNorm v := lt_of_lt_of_le hΔ hSep
  have hvSqEq : eucSqNorm v = (eucNorm v) ^ 2 := (eucNorm_sq v).symm
  have hvSqPos : 0 < eucSqNorm v := by
    rw [hvSqEq, sq]
    exact mul_pos hvNormPos hvNormPos
  have hNumPos : 0 < γ + ε := by linarith
  have hCoeffNonneg : 0 ≤ (γ + ε) / eucSqNorm v := div_nonneg hNumPos.le hvSqPos.le
  have hDeltaNorm : eucNorm (dormantDelta μ₁ μ₀ ε γ) ≤ (γ + ε) / Δ := by
    change eucNorm (((γ + ε) / eucSqNorm v) • v) ≤ (γ + ε) / Δ
    rw [eucNorm_smul, abs_of_nonneg hCoeffNonneg, hvSqEq]
    have hEq : (γ + ε) / (eucNorm v) ^ 2 * eucNorm v = (γ + ε) / eucNorm v := by
      rw [sq, ← div_div, div_mul_cancel₀ _ hvNormPos.ne']
    rw [hEq]
    exact div_le_div_of_nonneg_left hNumPos.le hΔ hSep
  have hActGap : γ ≤ rawGap (w + dormantDelta μ₁ μ₀ ε γ) μ₁ μ₀ := by
    change γ ≤ |eucDot (w + ((γ + ε) / eucSqNorm v) • v) v|
    rw [eucDot_add_left, eucDot_smul_left]
    have hvv : eucDot v v = eucSqNorm v := rfl
    rw [hvv, div_mul_cancel₀ (γ + ε) hvSqPos.ne']
    have hLower : -ε ≤ eucDot w v := (abs_le.mp hBlind).1
    have hPos : γ ≤ eucDot w v + (γ + ε) := by linarith
    exact le_trans hPos (le_abs_self _)
  exact ⟨hSep, hBlind, hDeltaNorm, hActGap, ⟨(γ + ε) / eucSqNorm v, rfl⟩⟩

/-- Encoder-indexed specialization via `encodedMean` class means. -/
theorem dormant_fiber_encoder_activates {X : Type*} [Fintype X] {d : ℕ}
    (enc : X → (Fin d → ℝ)) (p₁ p₀ : X → ℝ) (w : Fin d → ℝ) {Δ ε γ : ℝ}
    (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hγ : 0 < γ)
    (hSep : Δ ≤ repSep (encodedMean enc p₁) (encodedMean enc p₀))
    (hBlind : rawGap w (encodedMean enc p₁) (encodedMean enc p₀) ≤ ε) :
    DormantActivationWitness (encodedMean enc p₁) (encodedMean enc p₀) w
      (dormantDelta (encodedMean enc p₁) (encodedMean enc p₀) ε γ) Δ ε γ :=
  dormant_fiber_blackbox_blind_yet_lowrank_activatable
    (encodedMean enc p₁) (encodedMean enc p₀) w hΔ hε hγ hSep hBlind

/-- Concrete non-vacuous `Fin 3 → ℝ` dormant fiber witness (`repSep = 2`, `rawGap = 0`,
activated gap `≥ 1` with `‖δw‖ ≤ 1 / 2`). -/
theorem dormant_fiber_fin3_witness :
    let μ₁ : Fin 3 → ℝ := fun i => if i.val = 2 then 2 else 0
    let μ₀ : Fin 3 → ℝ := 0
    let w : Fin 3 → ℝ := fun i => if i.val = 0 then 1 else 0
    DormantActivationWitness μ₁ μ₀ w (dormantDelta μ₁ μ₀ 0 1) 2 0 1 := by
  intro μ₁ μ₀ w
  have hSep : (2 : ℝ) ≤ repSep μ₁ μ₀ := by
    unfold repSep eucNorm eucSqNorm eucDot
    have hSq : (∑ i : Fin 3, (μ₁ - μ₀) i * (μ₁ - μ₀) i) = (4 : ℝ) := by
      rw [Fin.sum_univ_three]
      simp [μ₁, μ₀]
      norm_num
    rw [hSq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hBlind : rawGap w μ₁ μ₀ ≤ 0 := by
    unfold rawGap eucDot
    have hDot : (∑ i : Fin 3, w i * (μ₁ - μ₀) i) = 0 := by
      rw [Fin.sum_univ_three]
      simp [w, μ₁, μ₀]
    rw [hDot, abs_zero]
  exact dormant_fiber_blackbox_blind_yet_lowrank_activatable
    μ₁ μ₀ w (by norm_num) le_rfl (by norm_num) hSep hBlind

/-! ## 2. Discrete Walsh Orthogonality & Two-Sided Degree-`d` Parity Wall (via `FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall`) -/

open FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall (
  sgn chi toggle walshPoly sgn_not sgn_sq chi_sq chi_values toggle_involutive toggle_ne_self
  toggleEquiv chi_toggle_mem uniformSum_chi_eq_zero_of_nonempty chi_univ_mul_chi
  uniformSum_chi_univ_mul_chi_eq_zero parity_orthogonal_to_all_strict_submonomials
  sum_one_hypercube low_degree_approximation_l2_floor_on_parity missing_pair_of_card_lt_half
  flippedParity UndersampledParityFlip undersampled_parity_consistent_sign_flip
)
export FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall (
  sgn chi toggle walshPoly sgn_not sgn_sq chi_sq chi_values toggle_involutive toggle_ne_self
  toggleEquiv chi_toggle_mem uniformSum_chi_eq_zero_of_nonempty chi_univ_mul_chi
  uniformSum_chi_univ_mul_chi_eq_zero parity_orthogonal_to_all_strict_submonomials
  sum_one_hypercube low_degree_approximation_l2_floor_on_parity missing_pair_of_card_lt_half
  flippedParity UndersampledParityFlip undersampled_parity_consistent_sign_flip
)

/-- Bipolar `2`-way conjunction `sgn (x 0 && x 1)` on `Fin 3 → Bool`. -/
def conj2Bipolar (x : Fin 3 → Bool) : ℝ :=
  sgn (x 0 && x 1)

/-- Degree-`≤ 2` Walsh support `{∅, {0}, {1}, {0, 1}}` on `Fin 3`. -/
def conj2Support : Finset (Finset (Fin 3)) :=
  {∅, {0}, {1}, {0, 1}}

/-- Exact degree-`≤ 2` Walsh coefficients for `conj2Bipolar`. -/
noncomputable def conj2Coeffs (S : Finset (Fin 3)) : ℝ :=
  if S = ∅ then -(1 / 2)
  else if S = {0} then 1 / 2
  else if S = {1} then 1 / 2
  else if S = {0, 1} then 1 / 2
  else 0

/-- Named Prop-witness contrasting `d = 3` `2`-way conjunction learnability against `3`-way parity. -/
structure Conj2LowDegreeWitness : Prop where
  exact_low_degree :
    ∃ (support : Finset (Finset (Fin 3))) (coeffs : Finset (Fin 3) → ℝ),
      (∀ S ∈ support, S.card < 3) ∧
      (∀ x : Fin 3 → Bool, conj2Bipolar x = walshPoly support coeffs x) ∧
      (∑ x : Fin 3 → Bool, (conj2Bipolar x - walshPoly support coeffs x) ^ 2 = 0)
  nonzero_deg1_corr : ∑ x : Fin 3 → Bool, conj2Bipolar x * chi ({0} : Finset (Fin 3)) x = 4
  nonzero_deg2_corr : ∑ x : Fin 3 → Bool, conj2Bipolar x * chi ({0, 1} : Finset (Fin 3)) x = 4

/-- Joint detection, $L^2$ approximation, undersampled identifiability, and `d = 3`
conjunction-vs-parity witness. -/
structure TwoSidedDegreeWallWitness : Prop where
  detection_orthogonal :
    ∀ (d : ℕ) (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ),
      (∀ S ∈ lowDeg, S.card < d) →
      ∑ x : Fin d → Bool, chi Finset.univ x * walshPoly lowDeg c x = 0
  l2_error_floor :
    ∀ (d : ℕ) (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ),
      (∀ S ∈ lowDeg, S.card < d) →
      (2 : ℝ) ^ d ≤ ∑ x : Fin d → Bool, (chi Finset.univ x - walshPoly lowDeg c x) ^ 2
  undersampled_ambiguous :
    ∀ (d : ℕ), 1 ≤ d → ∀ (obs : Finset (Fin d → Bool)),
      obs.card < 2 ^ (d - 1) →
      ∃ h₂ : (Fin d → Bool) → ℝ, UndersampledParityFlip obs h₂
  conj2_vs_xor3_witness : Conj2LowDegreeWitness

/-- Concrete `d = 3` witness proving `conj2Bipolar` is an exact degree-`≤ 2` polynomial with
`L²` error `0` and correlation `4` on both `{0}` and `{0, 1}`. -/
theorem conj2_low_degree_witness : Conj2LowDegreeWitness := by
  have h01Fin : (0 : Fin 3) ≠ 1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hNe0_s0 : (∅ : Finset (Fin 3)) ≠ {0} := by
    intro h; have hc := congrArg Finset.card h; simp at hc
  have hNe0_s1 : (∅ : Finset (Fin 3)) ≠ {1} := by
    intro h; have hc := congrArg Finset.card h; simp at hc
  have hNe0_s01 : (∅ : Finset (Fin 3)) ≠ {0, 1} := by
    intro h; have hc := congrArg Finset.card h; simp at hc
  have hNe_s0_s1 : ({0} : Finset (Fin 3)) ≠ {1} := by
    intro h
    have hm := (Finset.ext_iff.mp h 0).mp (Finset.mem_singleton_self 0)
    simp only [Finset.mem_singleton] at hm
    exact h01Fin hm
  have hNe_s0_s01 : ({0} : Finset (Fin 3)) ≠ {0, 1} := by
    intro h
    have hm := (Finset.ext_iff.mp h 1).mpr (by simp)
    simp only [Finset.mem_singleton] at hm
    exact h01Fin hm.symm
  have hNe_s1_s01 : ({1} : Finset (Fin 3)) ≠ {0, 1} := by
    intro h
    have hm := (Finset.ext_iff.mp h 0).mpr (by simp)
    simp only [Finset.mem_singleton] at hm
    exact h01Fin hm
  have hNotMem0 : (∅ : Finset (Fin 3)) ∉ ({({0} : Finset (Fin 3)), {1}, {0, 1}} : Finset (Finset (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact hNe0_s0 h
    · exact hNe0_s1 h
    · exact hNe0_s01 h
  have hNotMem1 : ({0} : Finset (Fin 3)) ∉ ({({1} : Finset (Fin 3)), {0, 1}} : Finset (Finset (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hNe_s0_s1 h
    · exact hNe_s0_s01 h
  have hNotMem2 : ({1} : Finset (Fin 3)) ∉ ({({0, 1} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
    simp only [Finset.mem_singleton]
    exact hNe_s1_s01
  have hPoly : ∀ x : Fin 3 → Bool,
      walshPoly conj2Support conj2Coeffs x =
        -(1 / 2) * chi ∅ x + (1 / 2) * chi ({0} : Finset (Fin 3)) x +
          (1 / 2) * chi ({1} : Finset (Fin 3)) x + (1 / 2) * chi ({0, 1} : Finset (Fin 3)) x := by
    intro x
    unfold walshPoly conj2Support
    rw [Finset.sum_insert hNotMem0, Finset.sum_insert hNotMem1,
      Finset.sum_insert hNotMem2, Finset.sum_singleton]
    have hc0 : conj2Coeffs ∅ = -(1 / 2) := by
      unfold conj2Coeffs; rw [if_pos rfl]
    have hc1 : conj2Coeffs {0} = 1 / 2 := by
      unfold conj2Coeffs; rw [if_neg hNe0_s0.symm, if_pos rfl]
    have hc2 : conj2Coeffs {1} = 1 / 2 := by
      unfold conj2Coeffs; rw [if_neg hNe0_s1.symm, if_neg hNe_s0_s1.symm, if_pos rfl]
    have hc3 : conj2Coeffs {0, 1} = 1 / 2 := by
      unfold conj2Coeffs
      rw [if_neg hNe0_s01.symm, if_neg hNe_s0_s01.symm, if_neg hNe_s1_s01.symm, if_pos rfl]
    rw [hc0, hc1, hc2, hc3]
    ring
  have hLow : ∀ S ∈ conj2Support, S.card < 3 := by
    intro S hS
    simp only [conj2Support, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · rw [Finset.card_pair h01Fin]
      norm_num
  have hExact : ∀ x : Fin 3 → Bool, conj2Bipolar x = walshPoly conj2Support conj2Coeffs x := by
    intro x
    rw [hPoly x]
    have hChi0 : chi ∅ x = 1 := by simp [chi]
    have hChis0 : chi ({0} : Finset (Fin 3)) x = sgn (x 0) := by simp [chi]
    have hChis1 : chi ({1} : Finset (Fin 3)) x = sgn (x 1) := by simp [chi]
    have hChis01 : chi ({0, 1} : Finset (Fin 3)) x = sgn (x 0) * sgn (x 1) := by
      unfold chi
      exact Finset.prod_pair h01Fin
    rw [hChi0, hChis0, hChis1, hChis01]
    unfold conj2Bipolar
    cases x 0 <;> cases x 1 <;> simp [sgn] <;> norm_num
  have hL2Zero : ∑ x : Fin 3 → Bool, (conj2Bipolar x - walshPoly conj2Support conj2Coeffs x) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hExact x, sub_self, sq, mul_zero]
  have hCorr1 : ∑ x : Fin 3 → Bool, conj2Bipolar x * chi ({0} : Finset (Fin 3)) x = 4 := by
    have hTerm : ∀ x : Fin 3 → Bool,
        conj2Bipolar x * chi ({0} : Finset (Fin 3)) x =
          -(1 / 2) * chi ({0} : Finset (Fin 3)) x +
            (1 / 2) * (1 : ℝ) +
            (1 / 2) * chi ({0, 1} : Finset (Fin 3)) x +
            (1 / 2) * chi ({1} : Finset (Fin 3)) x := by
      intro x
      rw [hExact x, hPoly x]
      have ha : chi ∅ x * chi ({0} : Finset (Fin 3)) x = chi ({0} : Finset (Fin 3)) x := by
        simp [chi]
      have hb : chi ({0} : Finset (Fin 3)) x * chi ({0} : Finset (Fin 3)) x = 1 := chi_sq {0} x
      have hc : chi ({1} : Finset (Fin 3)) x * chi ({0} : Finset (Fin 3)) x =
          chi ({0, 1} : Finset (Fin 3)) x := by
        unfold chi
        rw [Finset.prod_singleton, Finset.prod_singleton, Finset.prod_pair h01Fin, mul_comm]
      have hd : chi ({0, 1} : Finset (Fin 3)) x * chi ({0} : Finset (Fin 3)) x =
          chi ({1} : Finset (Fin 3)) x := by
        unfold chi
        rw [Finset.prod_pair h01Fin, Finset.prod_singleton, Finset.prod_singleton]
        have h : sgn (x 0) * sgn (x 1) * sgn (x 0) = sgn (x 1) * (sgn (x 0) * sgn (x 0)) := by ring
        rw [h, sgn_sq, mul_one]
      calc (-(1 / 2) * chi ∅ x + (1 / 2) * chi {0} x + (1 / 2) * chi {1} x +
              (1 / 2) * chi {0, 1} x) * chi {0} x
          = -(1 / 2) * (chi ∅ x * chi {0} x) + (1 / 2) * (chi {0} x * chi {0} x) +
              (1 / 2) * (chi {1} x * chi {0} x) + (1 / 2) * (chi {0, 1} x * chi {0} x) := by
            ring
        _ = -(1 / 2) * chi {0} x + (1 / 2) * 1 + (1 / 2) * chi {0, 1} x + (1 / 2) * chi {1} x := by
            rw [ha, hb, hc, hd]
    rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hz0 : ∑ x : Fin 3 → Bool, chi ({0} : Finset (Fin 3)) x = 0 :=
      uniformSum_chi_eq_zero_of_nonempty ⟨0, by simp⟩
    have hz01 : ∑ x : Fin 3 → Bool, chi ({0, 1} : Finset (Fin 3)) x = 0 :=
      uniformSum_chi_eq_zero_of_nonempty ⟨0, by simp⟩
    have hz1 : ∑ x : Fin 3 → Bool, chi ({1} : Finset (Fin 3)) x = 0 :=
      uniformSum_chi_eq_zero_of_nonempty ⟨1, by simp⟩
    rw [hz0, hz01, hz1, sum_one_hypercube 3]
    norm_num
  have hCorr2 : ∑ x : Fin 3 → Bool, conj2Bipolar x * chi ({0, 1} : Finset (Fin 3)) x = 4 := by
    have hTerm : ∀ x : Fin 3 → Bool,
        conj2Bipolar x * chi ({0, 1} : Finset (Fin 3)) x =
          -(1 / 2) * chi ({0, 1} : Finset (Fin 3)) x +
            (1 / 2) * chi ({1} : Finset (Fin 3)) x +
            (1 / 2) * chi ({0} : Finset (Fin 3)) x +
            (1 / 2) * (1 : ℝ) := by
      intro x
      rw [hExact x, hPoly x]
      have ha : chi ∅ x * chi ({0, 1} : Finset (Fin 3)) x = chi ({0, 1} : Finset (Fin 3)) x := by
        simp [chi]
      have hb : chi ({0} : Finset (Fin 3)) x * chi ({0, 1} : Finset (Fin 3)) x =
          chi ({1} : Finset (Fin 3)) x := by
        unfold chi
        rw [Finset.prod_singleton, Finset.prod_pair h01Fin, Finset.prod_singleton]
        have h : sgn (x 0) * (sgn (x 0) * sgn (x 1)) = (sgn (x 0) * sgn (x 0)) * sgn (x 1) := by
          ring
        rw [h, sgn_sq, one_mul]
      have hc : chi ({1} : Finset (Fin 3)) x * chi ({0, 1} : Finset (Fin 3)) x =
          chi ({0} : Finset (Fin 3)) x := by
        unfold chi
        rw [Finset.prod_singleton, Finset.prod_pair h01Fin, Finset.prod_singleton]
        have h : sgn (x 1) * (sgn (x 0) * sgn (x 1)) = sgn (x 0) * (sgn (x 1) * sgn (x 1)) := by
          ring
        rw [h, sgn_sq, mul_one]
      have hd : chi ({0, 1} : Finset (Fin 3)) x * chi ({0, 1} : Finset (Fin 3)) x = 1 :=
        chi_sq {0, 1} x
      calc (-(1 / 2) * chi ∅ x + (1 / 2) * chi {0} x + (1 / 2) * chi {1} x +
              (1 / 2) * chi {0, 1} x) * chi {0, 1} x
          = -(1 / 2) * (chi ∅ x * chi {0, 1} x) + (1 / 2) * (chi {0} x * chi {0, 1} x) +
              (1 / 2) * (chi {1} x * chi {0, 1} x) +
              (1 / 2) * (chi {0, 1} x * chi {0, 1} x) := by
            ring
        _ = -(1 / 2) * chi {0, 1} x + (1 / 2) * chi {1} x + (1 / 2) * chi {0} x +
              (1 / 2) * 1 := by
            rw [ha, hb, hc, hd]
    rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hz0 : ∑ x : Fin 3 → Bool, chi ({0} : Finset (Fin 3)) x = 0 :=
      uniformSum_chi_eq_zero_of_nonempty ⟨0, by simp⟩
    have hz01 : ∑ x : Fin 3 → Bool, chi ({0, 1} : Finset (Fin 3)) x = 0 :=
      uniformSum_chi_eq_zero_of_nonempty ⟨0, by simp⟩
    have hz1 : ∑ x : Fin 3 → Bool, chi ({1} : Finset (Fin 3)) x = 0 :=
      uniformSum_chi_eq_zero_of_nonempty ⟨1, by simp⟩
    rw [hz01, hz1, hz0, sum_one_hypercube 3]
    norm_num
  exact ⟨⟨conj2Support, conj2Coeffs, hLow, hExact, hL2Zero⟩, hCorr1, hCorr2⟩

/-- **Two-Sided Degree-`d` Blindness vs. Learning Wall (`two_sided_degree_d_blindness_vs_learning_wall`):**
Unifies the detection orthogonality wall, the learner/attacker `2^d` $L^2$ error floor for all
degree `< d` predictors, undersampled parity ambiguity below `2^(d-1)` samples, and the concrete
`d = 3` contrast between 2-way conjunction learnability (`L² = 0`) and 3-way parity failure
(`L² ≥ 8`). -/
theorem two_sided_degree_d_blindness_vs_learning_wall : TwoSidedDegreeWallWitness where
  detection_orthogonal := fun _ lowDeg c hLow =>
    parity_orthogonal_to_all_strict_submonomials lowDeg c hLow
  l2_error_floor := fun _ lowDeg c hLow =>
    low_degree_approximation_l2_floor_on_parity lowDeg c hLow
  undersampled_ambiguous := fun _ hd obs hCard => by
    obtain ⟨x₀, i₀, hx₀, hTog⟩ := missing_pair_of_card_lt_half hd obs hCard
    exact ⟨flippedParity x₀ i₀, undersampled_parity_consistent_sign_flip obs x₀ i₀ hx₀ hTog⟩
  conj2_vs_xor3_witness := conj2_low_degree_witness

end EpistemicConcernUnification.DormantFiberAndTwoSidedDegreeWall
