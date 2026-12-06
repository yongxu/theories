import RealDynamics.FrobeniusResidual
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
    rw [hEq, div_le_iff₀ hΔ, div_mul_eq_mul_div, div_le_iff₀ hvNormPos]
    exact mul_le_mul_of_nonneg_left hSep hNumPos.le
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
    exact le_rfl
  have hBlind : rawGap w μ₁ μ₀ ≤ 0 := by
    unfold rawGap eucDot
    have hDot : (∑ i : Fin 3, w i * (μ₁ - μ₀) i) = 0 := by
      rw [Fin.sum_univ_three]
      simp [w, μ₁, μ₀]
    rw [hDot, abs_zero]
    exact le_rfl
  exact dormant_fiber_blackbox_blind_yet_lowrank_activatable
    μ₁ μ₀ w (by norm_num) le_rfl (by norm_num) hSep hBlind

/-! ## 2. Discrete Walsh Orthogonality & Two-Sided Degree-`d` Parity Wall -/

/-- Bipolar sign encoding on `Bool`: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Walsh–Hadamard character `χ_S(x) = ∏ i ∈ S, sgn (x i)` on `Fin d → Bool`. -/
def chi {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- Toggle coordinate `i` of a Boolean vector `x : Fin d → Bool`. -/
def toggle {d : ℕ} (i : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  Function.update x i (!x i)

/-- Linear combination of Walsh characters over monomial index set `lowDeg`. -/
def walshPoly {d : ℕ} (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ)
    (x : Fin d → Bool) : ℝ :=
  ∑ S ∈ lowDeg, c S * chi S x

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> norm_num [sgn]

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

theorem chi_sq {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) :
    chi S x * chi S x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => sgn_sq (x i)

theorem chi_values {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) :
    chi S x = 1 ∨ chi S x = -1 := by
  have hsq : chi S x * chi S x = 1 := chi_sq S x
  have hfac : (chi S x - 1) * (chi S x + 1) = 0 := by
    calc (chi S x - 1) * (chi S x + 1) = chi S x * chi S x - 1 := by ring
      _ = 1 - 1 := by rw [hsq]
      _ = 0 := sub_self 1
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem toggle_involutive {d : ℕ} (i : Fin d) (x : Fin d → Bool) :
    toggle i (toggle i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj
    unfold toggle
    rw [Function.update_self, Function.update_self, Bool.not_not]
  · unfold toggle
    rw [Function.update_of_ne hj, Function.update_of_ne hj]

theorem toggle_ne_self {d : ℕ} (i : Fin d) (x : Fin d → Bool) :
    toggle i x ≠ x := by
  intro h
  have hi := congrFun h i
  unfold toggle at hi
  rw [Function.update_self] at hi
  cases hx : x i <;> rw [hx] at hi <;> cases hi

/-- Bijective involution toggling coordinate `i` on the Boolean hypercube `Fin d → Bool`. -/
def toggleEquiv {d : ℕ} (i : Fin d) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun := toggle i
  invFun := toggle i
  left_inv := toggle_involutive i
  right_inv := toggle_involutive i

theorem chi_toggle_mem {d : ℕ} {S : Finset (Fin d)} {i₀ : Fin d} (hi₀ : i₀ ∈ S)
    (x : Fin d → Bool) :
    chi S (toggle i₀ x) = -chi S x := by
  unfold chi
  rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
  have hhead : sgn (toggle i₀ x i₀) = -sgn (x i₀) := by
    unfold toggle
    rw [Function.update_self, sgn_not]
  have htail : (∏ j ∈ S.erase i₀, sgn (toggle i₀ x j)) = ∏ j ∈ S.erase i₀, sgn (x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    unfold toggle
    rw [Function.update_of_ne hne]
  rw [hhead, htail]
  ring

/-- Fundamental Walsh character orthogonality: `∑ x : Fin d → Bool, chi S x = 0` for every
nonempty coordinate set `S`. -/
theorem uniformSum_chi_eq_zero_of_nonempty {d : ℕ} {S : Finset (Fin d)}
    (hS : S.Nonempty) :
    ∑ x : Fin d → Bool, chi S x = 0 := by
  obtain ⟨i₀, hi₀⟩ := hS
  have hNeg : ∑ x : Fin d → Bool, chi S (toggle i₀ x) = -∑ x : Fin d → Bool, chi S x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => chi_toggle_mem hi₀ x
  have hSame : ∑ x : Fin d → Bool, chi S (toggle i₀ x) = ∑ x : Fin d → Bool, chi S x :=
    Fintype.sum_equiv (toggleEquiv i₀) (fun x => chi S (toggle i₀ x)) (fun x => chi S x)
      fun _ => rfl
  linarith

theorem chi_univ_mul_chi {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) :
    chi Finset.univ x * chi S x = chi (Finset.univ \ S) x := by
  unfold chi
  have hSplit : (Finset.univ : Finset (Fin d)) = (Finset.univ \ S) ∪ S := by
    ext i
    simp
  have hDisj : Disjoint (Finset.univ \ S) S :=
    Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_sdiff.mp hi1).2 hi2
  conv_lhs => rw [hSplit, Finset.prod_union hDisj, mul_assoc, ← Finset.prod_mul_distrib]
  have hOnes : (∏ i ∈ S, sgn (x i) * sgn (x i)) = 1 :=
    Finset.prod_eq_one fun i _ => sgn_sq (x i)
  rw [hOnes, mul_one]

theorem uniformSum_chi_univ_mul_chi_eq_zero {d : ℕ} {S : Finset (Fin d)}
    (hS : S.card < d) :
    ∑ x : Fin d → Bool, chi Finset.univ x * chi S x = 0 := by
  have hEx : ∃ i : Fin d, i ∉ S := by
    by_contra hAll
    push_neg at hAll
    have hSub : (Finset.univ : Finset (Fin d)) ⊆ S := fun i _ => hAll i
    have hCard : d ≤ S.card := by
      calc d = (Finset.univ : Finset (Fin d)).card := by rw [Finset.card_univ, Fintype.card_fin]
        _ ≤ S.card := Finset.card_le_card hSub
    omega
  obtain ⟨i₀, hi₀⟩ := hEx
  have hNonempty : (Finset.univ \ S).Nonempty :=
    ⟨i₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  calc ∑ x : Fin d → Bool, chi Finset.univ x * chi S x
      = ∑ x : Fin d → Bool, chi (Finset.univ \ S) x :=
        Finset.sum_congr rfl fun x _ => chi_univ_mul_chi S x
    _ = 0 := uniformSum_chi_eq_zero_of_nonempty hNonempty

/-- **Detection Wall (`parity_orthogonal_to_all_strict_submonomials`):**
For EVERY `d : ℕ`, EVERY linear combination of degree `< d` Walsh monomials has exact correlation
`0` with `d`-way parity `chi Finset.univ`. -/
theorem parity_orthogonal_to_all_strict_submonomials {d : ℕ}
    (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ)
    (hLow : ∀ S ∈ lowDeg, S.card < d) :
    ∑ x : Fin d → Bool, chi Finset.univ x * walshPoly lowDeg c x = 0 := by
  unfold walshPoly
  calc ∑ x : Fin d → Bool, chi Finset.univ x * ∑ S ∈ lowDeg, c S * chi S x
      = ∑ x : Fin d → Bool, ∑ S ∈ lowDeg, c S * (chi Finset.univ x * chi S x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        ring
    _ = ∑ S ∈ lowDeg, ∑ x : Fin d → Bool, c S * (chi Finset.univ x * chi S x) :=
        Finset.sum_comm
    _ = ∑ S ∈ lowDeg, c S * ∑ x : Fin d → Bool, chi Finset.univ x * chi S x := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ S ∈ lowDeg, c S * 0 := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [uniformSum_chi_univ_mul_chi_eq_zero (hLow S hS)]
    _ = 0 := by simp

theorem sum_one_hypercube (d : ℕ) :
    (∑ _x : Fin d → Bool, (1 : ℝ)) = (2 : ℝ) ^ d := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-- **Learner/Attacker $L^2$ Error Floor (`low_degree_approximation_l2_floor_on_parity`):**
Every degree `< d` predictor `walshPoly lowDeg c` incurs unnormalized squared error at least `2^d`
against `d`-way parity `chi Finset.univ` (no improvement over constant `0`). -/
theorem low_degree_approximation_l2_floor_on_parity {d : ℕ}
    (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ)
    (hLow : ∀ S ∈ lowDeg, S.card < d) :
    (2 : ℝ) ^ d ≤ ∑ x : Fin d → Bool, (chi Finset.univ x - walshPoly lowDeg c x) ^ 2 := by
  have hExpand :
      ∑ x : Fin d → Bool, (chi Finset.univ x - walshPoly lowDeg c x) ^ 2 =
        (∑ _x : Fin d → Bool, (1 : ℝ)) -
          2 * (∑ x : Fin d → Bool, chi Finset.univ x * walshPoly lowDeg c x) +
          ∑ x : Fin d → Bool, (walshPoly lowDeg c x) ^ 2 := by
    have hTerm : ∀ x : Fin d → Bool,
        (chi Finset.univ x - walshPoly lowDeg c x) ^ 2 =
          (1 : ℝ) - 2 * (chi Finset.univ x * walshPoly lowDeg c x) +
            (walshPoly lowDeg c x) ^ 2 := by
      intro x
      have hsq : chi Finset.univ x * chi Finset.univ x = 1 := chi_sq Finset.univ x
      rw [sub_sq, sq (chi Finset.univ x), hsq]
      ring
    calc ∑ x : Fin d → Bool, (chi Finset.univ x - walshPoly lowDeg c x) ^ 2
        = ∑ x : Fin d → Bool,
            ((1 : ℝ) - 2 * (chi Finset.univ x * walshPoly lowDeg c x) +
              (walshPoly lowDeg c x) ^ 2) :=
          Finset.sum_congr rfl fun x _ => hTerm x
      _ = (∑ x : Fin d → Bool, ((1 : ℝ) - 2 * (chi Finset.univ x * walshPoly lowDeg c x))) +
            ∑ x : Fin d → Bool, (walshPoly lowDeg c x) ^ 2 :=
          Finset.sum_add_distrib
      _ = ((∑ _x : Fin d → Bool, (1 : ℝ)) -
            ∑ x : Fin d → Bool, 2 * (chi Finset.univ x * walshPoly lowDeg c x)) +
            ∑ x : Fin d → Bool, (walshPoly lowDeg c x) ^ 2 := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ _x : Fin d → Bool, (1 : ℝ)) -
            2 * (∑ x : Fin d → Bool, chi Finset.univ x * walshPoly lowDeg c x) +
            ∑ x : Fin d → Bool, (walshPoly lowDeg c x) ^ 2 := by
          rw [← Finset.mul_sum]
  have hOrth := parity_orthogonal_to_all_strict_submonomials lowDeg c hLow
  have hNonneg : 0 ≤ ∑ x : Fin d → Bool, (walshPoly lowDeg c x) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  rw [hExpand, sum_one_hypercube d, hOrth]
  linarith

/-- Any observed sample `obs` of cardinality `< 2 ^ (d - 1)` (`1 ≤ d`) omits at least one full
toggled pair `(x₀, toggle i₀ x₀)`. -/
theorem missing_pair_of_card_lt_half {d : ℕ} (hd : 1 ≤ d)
    (obs : Finset (Fin d → Bool)) (hCard : obs.card < 2 ^ (d - 1)) :
    ∃ x₀ : Fin d → Bool, ∃ i₀ : Fin d, x₀ ∉ obs ∧ toggle i₀ x₀ ∉ obs := by
  let i₀ : Fin d := ⟨0, hd⟩
  let covered : Finset (Fin d → Bool) := obs ∪ obs.image (toggle i₀)
  have hCovLe : covered.card ≤ 2 * obs.card := by
    calc covered.card
        ≤ obs.card + (obs.image (toggle i₀)).card := Finset.card_union_le _ _
      _ ≤ obs.card + obs.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * obs.card := by omega
  have hPow : 2 * 2 ^ (d - 1) = 2 ^ d := by
    cases d with
    | zero => omega
    | succ m =>
        change 2 * 2 ^ m = 2 ^ (m + 1)
        ring
  have hLt : covered.card < (Finset.univ : Finset (Fin d → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← hPow]
    omega
  have hEx : ∃ x₀ : Fin d → Bool, x₀ ∉ covered := by
    by_contra hAll
    push_neg at hAll
    have hSub : (Finset.univ : Finset (Fin d → Bool)) ⊆ covered := fun x _ => hAll x
    have hGe := Finset.card_le_card hSub
    omega
  obtain ⟨x₀, hx₀⟩ := hEx
  have hx0NotObs : x₀ ∉ obs := fun h => hx₀ (Finset.mem_union_left _ h)
  have hTogNotObs : toggle i₀ x₀ ∉ obs := by
    intro hMem
    have hImg : x₀ ∈ obs.image (toggle i₀) :=
      Finset.mem_image.mpr ⟨toggle i₀ x₀, hMem, toggle_involutive i₀ x₀⟩
    exact hx₀ (Finset.mem_union_right _ hImg)
  exact ⟨x₀, i₀, hx0NotObs, hTogNotObs⟩

/-- Balanced sign-flipped parity rival reversing `chi Finset.univ` on `{x₀, toggle i₀ x₀}`. -/
noncomputable def flippedParity {d : ℕ} (x₀ : Fin d → Bool) (i₀ : Fin d) (x : Fin d → Bool) : ℝ :=
  if x = x₀ ∨ x = toggle i₀ x₀ then -chi Finset.univ x else chi Finset.univ x

/-- Named Prop-witness for a balanced `±1` rival matching `chi Finset.univ` on `obs` yet
disagreeing outside `obs`. -/
structure UndersampledParityFlip {d : ℕ} (obs : Finset (Fin d → Bool))
    (h₂ : (Fin d → Bool) → ℝ) : Prop where
  matches_observed : ∀ x ∈ obs, h₂ x = chi Finset.univ x
  bipolar_valued : ∀ x : Fin d → Bool, h₂ x = 1 ∨ h₂ x = -1
  zero_mean : ∑ x : Fin d → Bool, h₂ x = 0
  disagrees_unobserved : ∃ x₀ : Fin d → Bool, h₂ x₀ ≠ chi Finset.univ x₀

/-- **Undersampled Parity Ambiguity (`undersampled_parity_consistent_sign_flip`):**
Whenever `obs` misses a toggled pair `(x₀, toggle i₀ x₀)`, `flippedParity x₀ i₀` is a balanced
`±1` function agreeing identically with `chi Finset.univ` on `obs` and flipping sign on `{x₀, toggle i₀ x₀}`. -/
theorem undersampled_parity_consistent_sign_flip {d : ℕ}
    (obs : Finset (Fin d → Bool)) (x₀ : Fin d → Bool) (i₀ : Fin d)
    (hx₀ : x₀ ∉ obs) (hTog : toggle i₀ x₀ ∉ obs) :
    UndersampledParityFlip obs (flippedParity x₀ i₀) := by
  have hMatch : ∀ x ∈ obs, flippedParity x₀ i₀ x = chi Finset.univ x := by
    intro x hx
    unfold flippedParity
    have hne1 : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
    have hne2 : x ≠ toggle i₀ x₀ := fun h => hTog (h ▸ hx)
    rw [if_neg (not_or.mpr ⟨hne1, hne2⟩)]
  have hBipolar : ∀ x : Fin d → Bool, flippedParity x₀ i₀ x = 1 ∨ flippedParity x₀ i₀ x = -1 := by
    intro x
    unfold flippedParity
    rcases chi_values Finset.univ x with h1 | hm1
    · split_ifs
      · right; rw [h1]
      · left; exact h1
    · split_ifs
      · left; rw [hm1]; norm_num
      · right; exact hm1
  have hNePair : x₀ ≠ toggle i₀ x₀ := (toggle_ne_self i₀ x₀).symm
  have hDecomp : ∀ x : Fin d → Bool,
      flippedParity x₀ i₀ x =
        chi Finset.univ x -
          (if x = x₀ then 2 * chi Finset.univ x₀ else 0) -
          (if x = toggle i₀ x₀ then 2 * chi Finset.univ (toggle i₀ x₀) else 0) := by
    intro x
    unfold flippedParity
    by_cases h1 : x = x₀
    · subst h1
      rw [if_pos (Or.inl rfl), if_pos rfl, if_neg hNePair]
      ring
    · by_cases h2 : x = toggle i₀ x₀
      · subst h2
        rw [if_pos (Or.inr rfl), if_neg h1, if_pos rfl]
        ring
      · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2]
        ring
  have hSumZero : ∑ x : Fin d → Bool, flippedParity x₀ i₀ x = 0 := by
    calc ∑ x : Fin d → Bool, flippedParity x₀ i₀ x
        = ∑ x : Fin d → Bool,
            (chi Finset.univ x -
              (if x = x₀ then 2 * chi Finset.univ x₀ else 0) -
              (if x = toggle i₀ x₀ then 2 * chi Finset.univ (toggle i₀ x₀) else 0)) :=
          Finset.sum_congr rfl fun x _ => hDecomp x
      _ = (∑ x : Fin d → Bool, chi Finset.univ x) -
            (∑ x : Fin d → Bool, if x = x₀ then 2 * chi Finset.univ x₀ else 0) -
            (∑ x : Fin d → Bool,
              if x = toggle i₀ x₀ then 2 * chi Finset.univ (toggle i₀ x₀) else 0) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = 0 - 2 * chi Finset.univ x₀ - 2 * chi Finset.univ (toggle i₀ x₀) := by
          have hUniv : ∑ x : Fin d → Bool, chi Finset.univ x = 0 :=
            uniformSum_chi_eq_zero_of_nonempty ⟨i₀, Finset.mem_univ i₀⟩
          have hI1 : (∑ x : Fin d → Bool, if x = x₀ then 2 * chi Finset.univ x₀ else 0) =
              2 * chi Finset.univ x₀ := by
            rw [Finset.sum_ite_eq' Finset.univ x₀ (fun _ => 2 * chi Finset.univ x₀),
              if_pos (Finset.mem_univ x₀)]
          have hI2 :
              (∑ x : Fin d → Bool,
                if x = toggle i₀ x₀ then 2 * chi Finset.univ (toggle i₀ x₀) else 0) =
                2 * chi Finset.univ (toggle i₀ x₀) := by
            rw [Finset.sum_ite_eq' Finset.univ (toggle i₀ x₀)
                (fun _ => 2 * chi Finset.univ (toggle i₀ x₀)),
              if_pos (Finset.mem_univ (toggle i₀ x₀))]
          rw [hUniv, hI1, hI2]
      _ = 0 := by
          rw [chi_toggle_mem (Finset.mem_univ i₀) x₀]
          ring
  have hDisagree : ∃ x : Fin d → Bool, flippedParity x₀ i₀ x ≠ chi Finset.univ x := by
    refine ⟨x₀, ?_⟩
    unfold flippedParity
    rw [if_pos (Or.inl rfl)]
    rcases chi_values Finset.univ x₀ with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  exact ⟨hMatch, hBipolar, hSumZero, hDisagree⟩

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
    ∀ (d : ℕ) (hd : 1 ≤ d) (obs : Finset (Fin d → Bool)),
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
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [sgn, hx0, hx1] <;> norm_num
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
        rw [Finset.prod_pair h01Fin, Finset.prod_singleton]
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
        rw [Finset.prod_singleton, Finset.prod_pair h01Fin]
        have h : sgn (x 0) * (sgn (x 0) * sgn (x 1)) = (sgn (x 0) * sgn (x 0)) * sgn (x 1) := by
          ring
        rw [h, sgn_sq, one_mul]
      have hc : chi ({1} : Finset (Fin 3)) x * chi ({0, 1} : Finset (Fin 3)) x =
          chi ({0} : Finset (Fin 3)) x := by
        unfold chi
        rw [Finset.prod_singleton, Finset.prod_pair h01Fin]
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
