import RealDynamics.FrobeniusResidual
import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.NonStationarySGDTrackingTheory
import ProbabilityCore.DonskerVaradhan
import Mathlib.Tactic

/-!
# Exponential Degree–Sample–Drift–Reserve Wall (`FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall`)

Layer-2 Mathlib module (`Std 3`: `propext`, `Classical.choice`, `Quot.sound` only; zero
`UniversalKernel` / `QuantumOperatorLayer` imports; zero `sorry`, `admit`, `axiom`, `unsafe`,
`implemented_by`, `extern`, `native_decide`, `opaque`, `partial`, `lemma`, `private`, `class`,
`instance`, `have/let _ :=`, `#eval`/`#reduce`/`#exit`, `run_cmd`/`elab`/`macro`, zero
`MARKET_WORDS`, zero `firewall` identifiers, zero unused theorem premises).

## Main Results (Four-Way Sample–Degree–Drift–Reserve Boundary)
1. **Degree-`d` Hypercube Concept Separation Floor & Quantitative Le Cam / Pinsker Sample Bound
   (`parity_orthogonal_to_all_strict_submonomials`, `low_degree_approximation_l2_floor_on_parity`,
   `undersampled_parity_consistent_sign_flip`, `two_mul_tvDist_le_sqrt_two_kl`,
   `lecam_two_point_sample_lower_bound`, `wald_chernoff_pinsker_sample_floor`,
   `degree_d_hypercube_lecam_sample_floor`):**
   - Proves exact toggle-involution Walsh orthogonality on `Fin d → Bool` for all `d : ℕ`,
     giving exact `0` correlation and `L²` floor `(2 : ℝ) ^ d` for every degree `< d` predictor,
     plus pigeonhole `< 2 ^ (d - 1)` undersampling sign-flip ambiguity (`UndersampledParityFlip`).
   - Proves binary and finite Pinsker inequalities (`2 * tvDist P Q ≤ Real.sqrt (2 * klDiv ...)`)
     via `ConstructiveSynthesis.WaldChernoff.log_sum_ineq`, i.i.d. `N`-sample KL additivity,
     a quantitative Le Cam two-point sample lower bound, a Pinsker specialization of
     `ConstructiveSynthesis.WaldChernoff.wald_chernoff_lower_bound`, and an exponential `2 ^ (d - 1)`
     two-point noisy hypercube sample lower bound.
2. **Drifting/Rotating Latent Subspace Outrun Wall vs. Feasible Tracking Corridor
   (`drift_velocity_cadence_outruns_gap_margin`, `feasible_tracking_corridor_half_margin`,
   `feasible_general_rate_tracking_corridor`):**
   - Whenever per-step drift velocity `v` and probe cadence `k` satisfy `v * (k : ℝ) > gapMargin`,
     an explicit drifting latent anchor `driftTarget` outruns `gapMargin` (both in stale-anchor
     Euclidean norm and by escaping `trackingGuard gapMargin` in `1` cadence round on an
     `IsMuLCocoercive` `movingTargetProcess`, falsifying `Becoming.Viability.Kernel`).
   - Contrasted with a constructive feasible tracking corridor when `v * (k : ℝ) ≤ gapMargin / 2`
     and `N ≥ nCrit η σ_est gapMargin`, certifying `Becoming.Viability.Certificate` and eternal
     `Becoming.Viability.Kernel` invariance via
     `ConstructiveSynthesis.SGDTracking.moving_target_sgd_certifies_kernel`.
3. **Bounded Reserve Probe-Draw Squeeze & Inhabited Four-Way Witnesses
   (`probe_draw_vs_drift_squeeze_boundary`, `feasible_four_way_cone_witness`,
   `sample_starvation_wall_witness`, `degree_explosion_wall_witness`,
   `drift_speed_overflow_wall_witness`, `reserve_squeeze_wall_witness`,
   `four_way_sample_degree_drift_reserve_wall`):**
   - Proves that whenever `(inflow - maintDraw) * gapMargin < v * probeDraw` (`maintDraw < inflow`,
     `0 < v`), NO cadence `k : ℕ` can simultaneously prevent reserve depletion below `floor` and
     prevent drift velocity × cadence from outrunning `gapMargin`.
   - Exhibits explicit inhabited real-valued configuration witnesses inside the feasible four-way
     cone and outside each boundary wall.

## Rule 2 Limitations
This module establishes mathematical inequalities inside finite discrete hypercube distributions,
finite-support product laws, and star-cocoercive Euclidean moving-target dynamics over `ℝ`. It does
not assert empirical correspondence to deployed neural networks or unbounded continuous spaces
outside its stated hypotheses, nor does finite passing prefix observation certify eternal safety.
-/

namespace FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall

open scoped BigOperators
open Classical
open PassThrough

/-! ## Section 1: Degree-`d` Hypercube Walsh Orthogonality, `L²` Floor, & Undersampling Flip -/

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
    push Not at hAll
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

/-- Every linear combination of degree `< d` Walsh monomials has exact correlation `0` with
`d`-way parity `chi Finset.univ`. -/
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

/-- Every degree `< d` predictor `walshPoly lowDeg c` incurs unnormalized squared error at least
`2 ^ d` against `d`-way parity `chi Finset.univ`. -/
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

/-- Pigeonhole pair omission: any sample `obs` of cardinality `< 2 ^ (d - 1)` (`1 ≤ d`) omits at
least one toggled pair `(x₀, toggle i₀ x₀)`. -/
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
    push Not at hAll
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

/-- Whenever `obs` misses a toggled pair `(x₀, toggle i₀ x₀)`, `flippedParity x₀ i₀` is a balanced
`±1` function agreeing identically with `chi Finset.univ` on `obs` and flipping sign on
`{x₀, toggle i₀ x₀}`. -/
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

/-! ## Section 2: Quantitative Pinsker Discrepancy (`2 * TV ≤ √(2 * KL)`), Le Cam Two-Point Sample Floor, & Hypercube Join -/

/-- Boundary inequality `2 * x ^ 2 ≤ -Real.log (1 - x)` on `[0, 1)`. -/
theorem neg_log_one_sub_ge_two_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ^ 2 ≤ -Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => -Real.log (1 - t) - 2 * t ^ 2
  have hgDeriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g ((1 - 2 * t) ^ 2 / (1 - t)) t := by
    intro t ht
    have h1tPos : 0 < 1 - t := by linarith [ht.2, hx1]
    have hSub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hLog : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log h1tPos.ne').comp t hSub
    have hNegLog : HasDerivAt (fun u : ℝ => -Real.log (1 - u)) (-((1 - t)⁻¹ * (-1))) t :=
      hLog.neg
    have hPow : HasDerivAt (fun u : ℝ => 2 * u ^ 2) (2 * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul 2
    convert hNegLog.sub hPow using 1
    field_simp [h1tPos.ne']
    ring
  have hgCont : ContinuousOn g (Set.Icc (0 : ℝ) x) :=
    fun t ht => (hgDeriv t ht).continuousAt.continuousWithinAt
  have hgDiff : DifferentiableOn ℝ g (interior (Set.Icc (0 : ℝ) x)) :=
    fun t ht => (hgDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hgMono : MonotoneOn g (Set.Icc (0 : ℝ) x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hgCont hgDiff ?_
    intro t ht
    have hSub : t ∈ Set.Icc (0 : ℝ) x := interior_subset ht
    rw [(hgDeriv t hSub).deriv]
    have h1tPos : 0 < 1 - t := by linarith [hSub.2, hx1]
    exact div_nonneg (sq_nonneg _) h1tPos.le
  have hg0 : g 0 = 0 := by simp [g]
  have hLe := hgMono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [hg0] at hLe
  dsimp only [g] at hLe
  linarith

/-- **Binary Pinsker Inequality (`binary_pinsker_ineq`):**
For `p, q ∈ [0, 1]` with support continuity (`q = 0 → p = 0`, `q = 1 → p = 1`),
`2 * (p - q) ^ 2 ≤ ProbabilityCore.binaryKL p q`. -/
theorem binary_pinsker_ineq {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    2 * (p - q) ^ 2 ≤ ProbabilityCore.binaryKL p q := by
  rcases eq_or_lt_of_le hq0 with rfl | hqPos
  · rw [h0 rfl, ProbabilityCore.binaryKL_eq_sub]
    norm_num
  · rcases eq_or_lt_of_le hq1 with rfl | hqLt1
    · rw [h1 rfl, ProbabilityCore.binaryKL_eq_sub]
      norm_num
    · rcases eq_or_lt_of_le hp0 with rfl | hpPos
      · rw [ProbabilityCore.binaryKL_eq_sub]
        have hNeg := neg_log_one_sub_ge_two_sq hqPos.le hqLt1
        have hEq : (0 : ℝ) * (Real.log 0 - Real.log q) +
            (1 - 0) * (Real.log (1 - 0) - Real.log (1 - q)) = -Real.log (1 - q) := by
          simp
        rw [hEq]
        linarith
      · rcases eq_or_lt_of_le hp1 with rfl | hpLt1
        · rw [ProbabilityCore.binaryKL_eq_sub]
          have hNeg := neg_log_one_sub_ge_two_sq (by linarith : 0 ≤ 1 - q) (by linarith : 1 - q < 1)
          have hEq : (1 : ℝ) * (Real.log 1 - Real.log q) +
              (1 - 1) * (Real.log (1 - 1) - Real.log (1 - q)) = -Real.log (1 - (1 - q)) := by
            simp
          rw [hEq]
          linarith
        · let f : ℝ → ℝ := fun x =>
            x * Real.log x - x * Real.log q +
              (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - q) - 2 * (x - q) ^ 2
          let df : ℝ → ℝ := fun x =>
            Real.log x - Real.log q - Real.log (1 - x) + Real.log (1 - q) - 4 * (x - q)
          have hfDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (df x) x := by
            intro x hx
            have hxPos : 0 < x := hx.1
            have h1xPos : 0 < 1 - x := by linarith [hx.2]
            have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
              (hasDerivAt_id x).mul (Real.hasDerivAt_log hxPos.ne')
            have hd2 : HasDerivAt (fun t : ℝ => t * Real.log q) (1 * Real.log q) x :=
              (hasDerivAt_id x).mul_const (Real.log q)
            have hsub1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
              simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
            have hd3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
                ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
              hsub1.mul ((Real.hasDerivAt_log h1xPos.ne').comp x hsub1)
            have hd4 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - q))
                ((-1) * Real.log (1 - q)) x :=
              hsub1.mul_const (Real.log (1 - q))
            have hd5 : HasDerivAt (fun t : ℝ => 2 * (t - q) ^ 2)
                (2 * (2 * (x - q) ^ (2 - 1) * 1)) x :=
              (((hasDerivAt_id x).sub_const q).pow 2).const_mul 2
            convert (((hd1.sub hd2).add hd3).sub hd4).sub hd5 using 1
            dsimp only [df]
            field_simp [hxPos.ne', h1xPos.ne']
            ring
          have hdfDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt df (x⁻¹ + (1 - x)⁻¹ - 4) x := by
            intro x hx
            have hxPos : 0 < x := hx.1
            have h1xPos : 0 < 1 - x := by linarith [hx.2]
            have hsub1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
              simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
            have hd1 : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x := Real.hasDerivAt_log hxPos.ne'
            have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
              (Real.hasDerivAt_log h1xPos.ne').comp x hsub1
            have hd3 : HasDerivAt (fun t : ℝ => 4 * (t - q)) (4 * 1) x :=
              ((hasDerivAt_id x).sub_const q).const_mul 4
            convert (((hd1.sub (hasDerivAt_const x (Real.log q))).sub hd2).add
              (hasDerivAt_const x (Real.log (1 - q)))).sub hd3 using 1
            field_simp [hxPos.ne', h1xPos.ne']
            ring
          have hdfMono : MonotoneOn df (Set.Ioo (0 : ℝ) 1) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
              (fun x hx => (hdfDeriv x hx).continuousAt.continuousWithinAt)
              (fun x hx => (hdfDeriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
              ?_
            intro x hx
            have hxIn : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
            rw [(hdfDeriv x hxIn).deriv]
            have hxPos : 0 < x := hxIn.1
            have h1xPos : 0 < 1 - x := by linarith [hxIn.2]
            have hIdent : x⁻¹ + (1 - x)⁻¹ - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
              field_simp [hxPos.ne', h1xPos.ne']
              ring
            rw [hIdent]
            exact div_nonneg (sq_nonneg _) (mul_pos hxPos h1xPos).le
          have hdfq : df q = 0 := by dsimp only [df]; ring
          have hfq : f q = 0 := by dsimp only [f]; ring
          have hfNonneg : 0 ≤ f p := by
            rcases le_total p q with hpq | hqp
            · have hfAnti : AntitoneOn f (Set.Icc p q) := by
                refine antitoneOn_of_deriv_nonpos (convex_Icc p q)
                  (fun x hx => (hfDeriv x ⟨lt_of_lt_of_le hpPos hx.1, lt_of_le_of_lt hx.2 hqLt1⟩).continuousAt.continuousWithinAt)
                  (fun x hx => (hfDeriv x ⟨lt_of_lt_of_le hpPos (interior_subset hx).1,
                    lt_of_le_of_lt (interior_subset hx).2 hqLt1⟩).differentiableAt.differentiableWithinAt)
                  ?_
                intro x hx
                have hxIn : x ∈ Set.Ioo (0 : ℝ) 1 :=
                  ⟨lt_of_lt_of_le hpPos (interior_subset hx).1, lt_of_le_of_lt (interior_subset hx).2 hqLt1⟩
                rw [(hfDeriv x hxIn).deriv, ← hdfq]
                exact hdfMono hxIn ⟨hqPos, hqLt1⟩ (interior_subset hx).2
              rw [← hfq]
              exact hfAnti ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
            · have hfMono : MonotoneOn f (Set.Icc q p) := by
                refine monotoneOn_of_deriv_nonneg (convex_Icc q p)
                  (fun x hx => (hfDeriv x ⟨lt_of_lt_of_le hqPos hx.1, lt_of_le_of_lt hx.2 hpLt1⟩).continuousAt.continuousWithinAt)
                  (fun x hx => (hfDeriv x ⟨lt_of_lt_of_le hqPos (interior_subset hx).1,
                    lt_of_le_of_lt (interior_subset hx).2 hpLt1⟩).differentiableAt.differentiableWithinAt)
                  ?_
                intro x hx
                have hxIn : x ∈ Set.Ioo (0 : ℝ) 1 :=
                  ⟨lt_of_lt_of_le hqPos (interior_subset hx).1, lt_of_le_of_lt (interior_subset hx).2 hpLt1⟩
                rw [(hfDeriv x hxIn).deriv, ← hdfq]
                exact hdfMono ⟨hqPos, hqLt1⟩ hxIn (interior_subset hx).1
              rw [← hfq]
              exact hfMono ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
          have hfEq : f p = ProbabilityCore.binaryKL p q - 2 * (p - q) ^ 2 := by
            rw [ProbabilityCore.binaryKL_eq_sub]
            dsimp only [f]
            ring
          linarith

/-- **Finite Pinsker Inequality (`finite_pinsker_ineq`):**
Derived from `ConstructiveSynthesis.WaldChernoff.log_sum_ineq` + `binary_pinsker_ineq`:
`2 * (tvDist P Q) ^ 2 ≤ klDiv Finset.univ P.w Q.w`. -/
theorem finite_pinsker_ineq {Ω : Type*} [Fintype Ω]
    (P Q : ProbabilityCore.FinDist Ω) (hAC : ∀ ω : Ω, Q.w ω = 0 → P.w ω = 0) :
    2 * (ProbabilityCore.tvDist P Q) ^ 2 ≤ ProbabilityCore.klDiv Finset.univ P.w Q.w := by
  let A : Finset Ω := Finset.univ.filter fun ω => Q.w ω ≤ P.w ω
  let Ac : Finset Ω := Finset.univ.filter fun ω => ¬ Q.w ω ≤ P.w ω
  let p : ℝ := ∑ ω ∈ A, P.w ω
  let q : ℝ := ∑ ω ∈ A, Q.w ω
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun ω _ => P.nonneg ω
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun ω _ => Q.nonneg ω
  have hp1 : p ≤ 1 := by
    calc p ≤ ∑ ω ∈ Finset.univ, P.w ω :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => P.nonneg ω
      _ = 1 := P.sum_eq_one
  have hq1 : q ≤ 1 := by
    calc q ≤ ∑ ω ∈ Finset.univ, Q.w ω :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => Q.nonneg ω
      _ = 1 := Q.sum_eq_one
  have hpCompl : ∑ ω ∈ Ac, P.w ω = 1 - p := by
    have hPart : (∑ ω ∈ A, P.w ω) + (∑ ω ∈ Ac, P.w ω) = ∑ ω : Ω, P.w ω :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Q.w ω ≤ P.w ω) P.w
    linarith [P.sum_eq_one]
  have hqCompl : ∑ ω ∈ Ac, Q.w ω = 1 - q := by
    have hPart : (∑ ω ∈ A, Q.w ω) + (∑ ω ∈ Ac, Q.w ω) = ∑ ω : Ω, Q.w ω :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Q.w ω ≤ P.w ω) Q.w
    linarith [Q.sum_eq_one]
  have hTvEq : ProbabilityCore.tvDist P Q = p - q := by
    unfold ProbabilityCore.tvDist FiniteProb.tvDist
    have hSplitAbs : ∑ ω : Ω, |P.w ω - Q.w ω| =
        (∑ ω ∈ A, |P.w ω - Q.w ω|) + (∑ ω ∈ Ac, |P.w ω - Q.w ω|) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Q.w ω ≤ P.w ω)
        (fun ω => |P.w ω - Q.w ω|)).symm
    have hA : ∑ ω ∈ A, |P.w ω - Q.w ω| = p - q := by
      calc ∑ ω ∈ A, |P.w ω - Q.w ω|
          = ∑ ω ∈ A, (P.w ω - Q.w ω) := Finset.sum_congr rfl fun ω hω =>
              abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hω).2)
        _ = p - q := by rw [Finset.sum_sub_distrib]
    have hAc : ∑ ω ∈ Ac, |P.w ω - Q.w ω| = p - q := by
      calc ∑ ω ∈ Ac, |P.w ω - Q.w ω|
          = ∑ ω ∈ Ac, (Q.w ω - P.w ω) := Finset.sum_congr rfl fun ω hω => by
              have hlt : P.w ω < Q.w ω := lt_of_not_ge (Finset.mem_filter.mp hω).2
              rw [abs_of_neg (by linarith)]
              ring
        _ = (∑ ω ∈ Ac, Q.w ω) - (∑ ω ∈ Ac, P.w ω) := by rw [Finset.sum_sub_distrib]
        _ = p - q := by rw [hqCompl, hpCompl]; ring
    rw [hSplitAbs, hA, hAc]
    ring
  have h0 : q = 0 → p = 0 := by
    intro hqZero
    have hQeach : ∀ ω ∈ A, Q.w ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => Q.nonneg ω).mp hqZero
    exact Finset.sum_eq_zero fun ω hω => hAC ω (hQeach ω hω)
  have h1 : q = 1 → p = 1 := by
    intro hqOne
    have hQcZero : ∑ ω ∈ Ac, Q.w ω = 0 := by linarith
    have hQeach : ∀ ω ∈ Ac, Q.w ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => Q.nonneg ω).mp hQcZero
    have hPcZero : ∑ ω ∈ Ac, P.w ω = 0 :=
      Finset.sum_eq_zero fun ω hω => hAC ω (hQeach ω hω)
    linarith
  have hLogA := ConstructiveSynthesis.WaldChernoff.log_sum_ineq A P.w Q.w
    (fun ω _ => P.nonneg ω) (fun ω _ => Q.nonneg ω) (fun ω _ hz => hAC ω hz)
  have hLogAc := ConstructiveSynthesis.WaldChernoff.log_sum_ineq Ac P.w Q.w
    (fun ω _ => P.nonneg ω) (fun ω _ => Q.nonneg ω) (fun ω _ hz => hAC ω hz)
  rw [hpCompl, hqCompl] at hLogAc
  have hPartKL :
      (∑ ω ∈ A, P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) +
        (∑ ω ∈ Ac, P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) =
      ProbabilityCore.klDiv Finset.univ P.w Q.w :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Q.w ω ≤ P.w ω)
      (fun ω => P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω)))
  have hBinLe : ProbabilityCore.binaryKL p q ≤ ProbabilityCore.klDiv Finset.univ P.w Q.w := by
    rw [ProbabilityCore.binaryKL_eq_sub]
    dsimp only [p, q] at hLogA hLogAc ⊢
    linarith
  rw [hTvEq]
  exact le_trans (binary_pinsker_ineq hp0 hp1 hq0 hq1 h0 h1) hBinLe

/-- **Pinsker Discrepancy (`two_mul_tvDist_le_sqrt_two_kl`):**
`2 * tvDist P Q ≤ √(2 * klDiv Finset.univ P.w Q.w)` over `ℝ`. -/
theorem two_mul_tvDist_le_sqrt_two_kl {Ω : Type*} [Fintype Ω]
    (P Q : ProbabilityCore.FinDist Ω) (hAC : ∀ ω : Ω, Q.w ω = 0 → P.w ω = 0) :
    2 * ProbabilityCore.tvDist P Q ≤
      Real.sqrt (2 * ProbabilityCore.klDiv Finset.univ P.w Q.w) := by
  have hPin := finite_pinsker_ineq P Q hAC
  have hSq : (2 * ProbabilityCore.tvDist P Q) ^ 2 ≤
      2 * ProbabilityCore.klDiv Finset.univ P.w Q.w := by
    nlinarith
  have hNN : 0 ≤ 2 * ProbabilityCore.tvDist P Q :=
    mul_nonneg (by norm_num) (FiniteProb.tvDist_nonneg P Q)
  have hSqrt := Real.sqrt_le_sqrt hSq
  rwa [Real.sqrt_sq hNN] at hSqrt

/-- Independent `N`-fold product distribution on `Fin N → Ω` induced by `P : FinDist Ω`. -/
noncomputable def iidFinDist {Ω : Type*} [Fintype Ω]
    (P : ProbabilityCore.FinDist Ω) (N : ℕ) : ProbabilityCore.FinDist (Fin N → Ω) where
  w x := ∏ i : Fin N, P.w (x i)
  nonneg x := Finset.prod_nonneg fun i _ => P.nonneg (x i)
  sum_eq_one := by
    change ∑ x : Fin N → Ω, ∏ i : Fin N, P.w (x i) = 1
    rw [← Fintype.prod_sum (fun (_ : Fin N) (ω : Ω) => P.w ω)]
    exact Finset.prod_eq_one fun _ _ => P.sum_eq_one

/-- Equivalence splitting `Ω × (Fin N → Ω)` and `Fin (N + 1) → Ω` via `Fin.cons` / `Fin.tail`. -/
def piConsEquiv (Ω : Type*) (N : ℕ) : Ω × (Fin N → Ω) ≃ (Fin (N + 1) → Ω) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv f := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem iid_absCont {Ω : Type*} [Fintype Ω]
    (P Q : ProbabilityCore.FinDist Ω) (hAC : ∀ ω : Ω, Q.w ω = 0 → P.w ω = 0) :
    ∀ (N : ℕ) (x : Fin N → Ω), (iidFinDist Q N).w x = 0 → (iidFinDist P N).w x = 0 := by
  intro N x hzero
  unfold iidFinDist at hzero ⊢
  dsimp only at hzero ⊢
  rw [Finset.prod_eq_zero_iff] at hzero
  obtain ⟨i, _, hi⟩ := hzero
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hAC (x i) hi)

/-- Exact `N`-sample KL additivity: `klDiv (P^⊗N ‖ Q^⊗N) = N * klDiv (P ‖ Q)`. -/
theorem iid_klDiv_eq_mul {Ω : Type*} [Fintype Ω]
    (P Q : ProbabilityCore.FinDist Ω) (hAC : ∀ ω : Ω, Q.w ω = 0 → P.w ω = 0) :
    ∀ N : ℕ,
      ProbabilityCore.klDiv Finset.univ (iidFinDist P N).w (iidFinDist Q N).w =
        (N : ℝ) * ProbabilityCore.klDiv Finset.univ P.w Q.w
  | 0 => by
    unfold ProbabilityCore.klDiv iidFinDist
    simp
  | N + 1 => by
    unfold ProbabilityCore.klDiv
    rw [← Equiv.sum_comp (piConsEquiv Ω N), Fintype.sum_prod_type]
    have hTerm : ∀ (ω : Ω) (x : Fin N → Ω),
        (iidFinDist P (N + 1)).w (piConsEquiv Ω N (ω, x)) *
          (Real.log ((iidFinDist P (N + 1)).w (piConsEquiv Ω N (ω, x))) -
            Real.log ((iidFinDist Q (N + 1)).w (piConsEquiv Ω N (ω, x)))) =
        (P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) * (iidFinDist P N).w x +
          P.w ω * ((iidFinDist P N).w x *
            (Real.log ((iidFinDist P N).w x) - Real.log ((iidFinDist Q N).w x))) := by
      intro ω x
      have hP : (iidFinDist P (N + 1)).w (piConsEquiv Ω N (ω, x)) =
          P.w ω * (iidFinDist P N).w x := by
        simp [iidFinDist, piConsEquiv, Fin.prod_univ_succ]
      have hQ : (iidFinDist Q (N + 1)).w (piConsEquiv Ω N (ω, x)) =
          Q.w ω * (iidFinDist Q N).w x := by
        simp [iidFinDist, piConsEquiv, Fin.prod_univ_succ]
      rw [hP, hQ]
      by_cases hP0 : P.w ω = 0
      · simp [hP0]
      · by_cases hPN0 : (iidFinDist P N).w x = 0
        · simp [hPN0]
        · have hQ0 : Q.w ω ≠ 0 := fun h => hP0 (hAC ω h)
          have hQN0 : (iidFinDist Q N).w x ≠ 0 := fun h => hPN0 (iid_absCont P Q hAC N x h)
          rw [Real.log_mul hP0 hPN0, Real.log_mul hQ0 hQN0]
          ring
    calc ∑ ω : Ω, ∑ x : Fin N → Ω,
          (iidFinDist P (N + 1)).w (piConsEquiv Ω N (ω, x)) *
            (Real.log ((iidFinDist P (N + 1)).w (piConsEquiv Ω N (ω, x))) -
              Real.log ((iidFinDist Q (N + 1)).w (piConsEquiv Ω N (ω, x))))
        = ∑ ω : Ω, ∑ x : Fin N → Ω,
            ((P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) * (iidFinDist P N).w x +
              P.w ω * ((iidFinDist P N).w x *
                (Real.log ((iidFinDist P N).w x) - Real.log ((iidFinDist Q N).w x)))) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          exact Finset.sum_congr rfl fun x _ => hTerm ω x
      _ = (∑ ω : Ω, ∑ x : Fin N → Ω,
              (P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) * (iidFinDist P N).w x) +
            ∑ ω : Ω, ∑ x : Fin N → Ω,
              P.w ω * ((iidFinDist P N).w x *
                (Real.log ((iidFinDist P N).w x) - Real.log ((iidFinDist Q N).w x))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ω _ => Finset.sum_add_distrib
      _ = ProbabilityCore.klDiv Finset.univ P.w Q.w +
            ProbabilityCore.klDiv Finset.univ (iidFinDist P N).w (iidFinDist Q N).w := by
          have hLeft :
              (∑ ω : Ω, ∑ x : Fin N → Ω,
                (P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) * (iidFinDist P N).w x) =
              ProbabilityCore.klDiv Finset.univ P.w Q.w := by
            calc ∑ ω : Ω, ∑ x : Fin N → Ω,
                    (P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) * (iidFinDist P N).w x
                = ∑ ω : Ω, (P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω))) *
                    (∑ x : Fin N → Ω, (iidFinDist P N).w x) := by
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  rw [← Finset.mul_sum]
              _ = ∑ ω : Ω, P.w ω * (Real.log (P.w ω) - Real.log (Q.w ω)) := by
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  rw [(iidFinDist P N).sum_eq_one, mul_one]
              _ = ProbabilityCore.klDiv Finset.univ P.w Q.w := rfl
          have hRight :
              (∑ ω : Ω, ∑ x : Fin N → Ω,
                P.w ω * ((iidFinDist P N).w x *
                  (Real.log ((iidFinDist P N).w x) - Real.log ((iidFinDist Q N).w x)))) =
              ProbabilityCore.klDiv Finset.univ (iidFinDist P N).w (iidFinDist Q N).w := by
            calc ∑ ω : Ω, ∑ x : Fin N → Ω,
                    P.w ω * ((iidFinDist P N).w x *
                      (Real.log ((iidFinDist P N).w x) - Real.log ((iidFinDist Q N).w x)))
                = ∑ ω : Ω, P.w ω *
                    (∑ x : Fin N → Ω, (iidFinDist P N).w x *
                      (Real.log ((iidFinDist P N).w x) - Real.log ((iidFinDist Q N).w x))) := by
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  rw [← Finset.mul_sum]
              _ = (∑ ω : Ω, P.w ω) *
                    ProbabilityCore.klDiv Finset.univ (iidFinDist P N).w (iidFinDist Q N).w := by
                  rw [← Finset.sum_mul]
                  rfl
              _ = ProbabilityCore.klDiv Finset.univ (iidFinDist P N).w (iidFinDist Q N).w := by
                  rw [P.sum_eq_one, one_mul]
          rw [hLeft, hRight]
      _ = ((N + 1 : ℕ) : ℝ) * ProbabilityCore.klDiv Finset.univ P.w Q.w := by
          rw [iid_klDiv_eq_mul P Q hAC N]
          push_cast
          ring

/-- Two-point Le Cam TV error floor: for any Boolean classifier `dec : Ω → Bool`, the sum of
type-I and type-II error probabilities is at least `1 - tvDist P Q`. -/
theorem lecam_two_point_tv_floor {Ω : Type*} [Fintype Ω]
    (P Q : ProbabilityCore.FinDist Ω) (dec : Ω → Bool) :
    1 - ProbabilityCore.tvDist P Q ≤
      (∑ ω : Ω, if dec ω = false then P.w ω else 0) +
      (∑ ω : Ω, if dec ω = true then Q.w ω else 0) := by
  let A : ℝ := ∑ ω : Ω, if dec ω = true then P.w ω - Q.w ω else 0
  have hSumZero : (∑ ω : Ω, (P.w ω - Q.w ω)) = 0 := by
    rw [Finset.sum_sub_distrib, P.sum_eq_one, Q.sum_eq_one, sub_self]
  have hCompl : (∑ ω : Ω, if dec ω = false then P.w ω - Q.w ω else 0) = -A := by
    have hSplit :
        (∑ ω : Ω, if dec ω = true then P.w ω - Q.w ω else 0) +
        (∑ ω : Ω, if dec ω = false then P.w ω - Q.w ω else 0) =
        ∑ ω : Ω, (P.w ω - Q.w ω) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases dec ω <;> simp
    linarith
  have hDouble : 2 * A ≤ 2 * ProbabilityCore.tvDist P Q := by
    have hSigned :
        2 * A = ∑ ω : Ω, (if dec ω = true then P.w ω - Q.w ω else Q.w ω - P.w ω) := by
      have hSub :
          (∑ ω : Ω, if dec ω = true then P.w ω - Q.w ω else 0) -
          (∑ ω : Ω, if dec ω = false then P.w ω - Q.w ω else 0) = 2 * A := by
        linarith
      rw [← hSub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases dec ω <;> simp
    rw [hSigned]
    unfold ProbabilityCore.tvDist FiniteProb.tvDist
    have hTwoTv : 2 * ((1 / 2 : ℝ) * ∑ ω : Ω, |P.w ω - Q.w ω|) = ∑ ω : Ω, |P.w ω - Q.w ω| := by
      ring
    rw [hTwoTv]
    refine Finset.sum_le_sum fun ω _ => ?_
    cases dec ω
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← abs_sub_comm]
      exact le_abs_self _
    · simp only [↓reduceIte]
      exact le_abs_self _
  have hALe : A ≤ ProbabilityCore.tvDist P Q := by linarith
  have hErrId :
      (∑ ω : Ω, if dec ω = false then P.w ω else 0) +
      (∑ ω : Ω, if dec ω = true then Q.w ω else 0) = 1 - A := by
    have hPsplit :
        (∑ ω : Ω, if dec ω = true then P.w ω else 0) +
        (∑ ω : Ω, if dec ω = false then P.w ω else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ ω : Ω, ((if dec ω = true then P.w ω else 0) + (if dec ω = false then P.w ω else 0))
          = ∑ ω : Ω, P.w ω := Finset.sum_congr rfl fun ω _ => by cases dec ω <;> simp
        _ = 1 := P.sum_eq_one
    have hAeq :
        A = (∑ ω : Ω, if dec ω = true then P.w ω else 0) -
            (∑ ω : Ω, if dec ω = true then Q.w ω else 0) := by
      dsimp only [A]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases dec ω <;> simp
    linarith
  linarith

/-- **Quantitative Le Cam Two-Point TV/KL Discrepancy (`lecam_two_point_pinsker_bound`):**
Over `N` i.i.d. draws from `P` vs `Q`, `2 * tvDist (P^⊗N) (Q^⊗N) ≤ √(2 * N * klDiv(P‖Q))`,
and every decision rule `dec : (Fin N → Ω) → Bool` suffers error sum at least
`1 - (1 / 2) * √(2 * N * klDiv(P‖Q))`. -/
theorem lecam_two_point_pinsker_bound {Ω : Type*} [Fintype Ω]
    (P Q : ProbabilityCore.FinDist Ω) (hAC : ∀ ω : Ω, Q.w ω = 0 → P.w ω = 0)
    (N : ℕ) (dec : (Fin N → Ω) → Bool) :
    2 * ProbabilityCore.tvDist (iidFinDist P N) (iidFinDist Q N) ≤
      Real.sqrt (2 * ((N : ℝ) * ProbabilityCore.klDiv Finset.univ P.w Q.w)) ∧
    1 - (1 / 2 : ℝ) * Real.sqrt (2 * ((N : ℝ) * ProbabilityCore.klDiv Finset.univ P.w Q.w)) ≤
      (∑ x : Fin N → Ω, if dec x = false then (iidFinDist P N).w x else 0) +
      (∑ x : Fin N → Ω, if dec x = true then (iidFinDist Q N).w x else 0) := by
  have hPin := two_mul_tvDist_le_sqrt_two_kl (iidFinDist P N) (iidFinDist Q N) (iid_absCont P Q hAC N)
  rw [iid_klDiv_eq_mul P Q hAC N] at hPin
  have hTV := lecam_two_point_tv_floor (iidFinDist P N) (iidFinDist Q N) dec
  refine ⟨hPin, ?_⟩
  linarith

/-- **Le Cam Two-Point Sample Lower Bound (`lecam_two_point_sample_lower_bound`):**
Any `N`-sample two-point classifier achieving total error `errP + errQ ≤ ε` (`ε ≤ 1`) under
per-sample divergence `0 < klDiv P Q` necessarily requires `2 * (1 - ε)^2 / klDiv P Q ≤ N`. -/
theorem lecam_two_point_sample_lower_bound {Ω : Type*} [Fintype Ω]
    (P Q : ProbabilityCore.FinDist Ω) (hAC : ∀ ω : Ω, Q.w ω = 0 → P.w ω = 0)
    (hKLpos : 0 < ProbabilityCore.klDiv Finset.univ P.w Q.w)
    (N : ℕ) (dec : (Fin N → Ω) → Bool) {ε : ℝ} (hε : ε ≤ 1)
    (herr :
      (∑ x : Fin N → Ω, if dec x = false then (iidFinDist P N).w x else 0) +
      (∑ x : Fin N → Ω, if dec x = true then (iidFinDist Q N).w x else 0) ≤ ε) :
    2 * (1 - ε) ^ 2 / ProbabilityCore.klDiv Finset.univ P.w Q.w ≤ (N : ℝ) := by
  have hBound := (lecam_two_point_pinsker_bound P Q hAC N dec).2
  have hSqrt : 2 * (1 - ε) ≤
      Real.sqrt (2 * ((N : ℝ) * ProbabilityCore.klDiv Finset.univ P.w Q.w)) := by
    linarith
  have hNN : 0 ≤ 2 * (1 - ε) := by linarith
  have hSq : (2 * (1 - ε)) ^ 2 ≤
      Real.sqrt (2 * ((N : ℝ) * ProbabilityCore.klDiv Finset.univ P.w Q.w)) ^ 2 :=
    pow_le_pow_left₀ hNN hSqrt 2
  have hArgNN : 0 ≤ 2 * ((N : ℝ) * ProbabilityCore.klDiv Finset.univ P.w Q.w) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg N) hKLpos.le)
  rw [Real.sq_sqrt hArgNN] at hSq
  have hMul : 2 * (1 - ε) ^ 2 ≤ (N : ℝ) * ProbabilityCore.klDiv Finset.univ P.w Q.w := by
    linarith
  exact (div_le_iff₀ hKLpos).mpr hMul

/-- **Adaptive Wald–Chernoff + Pinsker Sample-Time Lower Bound (`wald_chernoff_pinsker_sample_floor`):**
Joins `ConstructiveSynthesis.WaldChernoff.wald_chernoff_lower_bound` directly with
`binary_pinsker_ineq`, yielding `2 * (1 - αBar - βBar)^2 / maxActionKL P₁ P₀ ≤ expectedStop`. -/
theorem wald_chernoff_pinsker_sample_floor {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ConstructiveSynthesis.WaldChernoff.ActionAbsCont P₁ P₀)
    (test : ConstructiveSynthesis.WaldChernoff.SeqTest Act Obs) (T : ℕ)
    {αBar βBar : ℝ}
    (hα : ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T ≤ αBar)
    (hβ : 1 - ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1)
    (hKLpos : 0 < ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀) :
    2 * (1 - αBar - βBar) ^ 2 / ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ ≤
      ConstructiveSynthesis.WaldChernoff.expectedStop P₁ test [] T := by
  have hWC := ConstructiveSynthesis.WaldChernoff.wald_chernoff_lower_bound
    P₁ P₀ hAC test T hα hβ hsum hKLpos
  have hα0 : 0 ≤ αBar :=
    le_trans (ConstructiveSynthesis.WaldChernoff.alarmProb_nonneg P₀ test [] T) hα
  have hβ0 : 0 ≤ βBar :=
    le_trans (sub_nonneg.mpr (ConstructiveSynthesis.WaldChernoff.alarmProb_le_one P₁ test [] T)) hβ
  have hPin := binary_pinsker_ineq
    (p := 1 - βBar) (q := αBar)
    (by linarith) (by linarith) hα0 (by linarith)
    (fun h => by
      have hαEq : ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T = 0 :=
        le_antisymm (by linarith) (ConstructiveSynthesis.WaldChernoff.alarmProb_nonneg P₀ test [] T)
      have h1Eq : ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T = 0 :=
        ConstructiveSynthesis.WaldChernoff.alarmProb_zero_of_zero P₁ P₀ hAC test [] T hαEq
      have hβGe1 : 1 ≤ βBar := by linarith
      linarith)
    (fun h => by
      have hβ0' : βBar = 0 := by linarith
      linarith)
  have hEq : (1 - βBar - αBar) ^ 2 = (1 - αBar - βBar) ^ 2 := by ring
  rw [hEq] at hPin
  exact le_trans (div_le_div_of_nonneg_right hPin hKLpos.le) hWC

/-- Noisy hypercube label weight `(1/2 + δ)` when `sgn y = val`, `(1/2 - δ)` otherwise. -/
noncomputable def labelProb (y : Bool) (val δ : ℝ) : ℝ :=
  if sgn y = val then (1 / 2 : ℝ) + δ else (1 / 2 : ℝ) - δ

/-- Joint distribution over `(Fin d → Bool) × Bool` for uniform hypercube features and noisy
bipolar labels around `h : (Fin d → Bool) → ℝ`. -/
noncomputable def hypercubeLabelDist {d : ℕ} (h : (Fin d → Bool) → ℝ)
    (hbip : ∀ x, h x = 1 ∨ h x = -1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    ProbabilityCore.FinDist ((Fin d → Bool) × Bool) where
  w p := (1 / (2 : ℝ) ^ d) * labelProb p.2 (h p.1) δ
  nonneg p := by
    refine mul_nonneg (div_nonneg zero_le_one (pow_nonneg (by norm_num) d)) ?_
    unfold labelProb
    split_ifs <;> linarith
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hInner : ∀ x : Fin d → Bool,
        (∑ y : Bool, (1 / (2 : ℝ) ^ d) * labelProb y (h x) δ) = 1 / (2 : ℝ) ^ d := by
      intro x
      rw [Fintype.sum_bool, ← mul_add]
      have hSum1 : labelProb true (h x) δ + labelProb false (h x) δ = 1 := by
        unfold labelProb sgn
        rcases hbip x with hx | hx <;> rw [hx] <;> norm_num
      rw [hSum1, mul_one]
    rw [Finset.sum_congr rfl fun x _ => hInner x, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    have hPowNe : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    push_cast
    exact mul_one_div_cancel hPowNe

/-- Helper: sum over `α` of a function supported on `{a, b}` (`a ≠ b`). -/
theorem sum_two_point_support {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (f : α → ℝ) (hf : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : α, f x = f a + f b := by
  have hRew : ∀ x : α, f x = (if x = a then f a else 0) + (if x = b then f b else 0) := by
    intro x
    by_cases ha : x = a
    · subst ha
      simp [hab]
    · by_cases hb : x = b
      · subst hb
        simp [hab.symm]
      · simp [ha, hb, hf x ha hb]
  rw [Finset.sum_congr rfl fun x _ => hRew x, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (Finset.mem_univ a), if_pos (Finset.mem_univ b)]

/-- Exact TV distance between `chi Finset.univ` and `flippedParity x₀ i₀` noisy channels:
`tvDist = 2 * δ / 2 ^ (d - 1)` (`1 ≤ d`). -/
theorem hypercube_pair_tvDist {d : ℕ} (hd : 1 ≤ d)
    (obs : Finset (Fin d → Bool)) (x₀ : Fin d → Bool) (i₀ : Fin d)
    (hx₀ : x₀ ∉ obs) (hTog : toggle i₀ x₀ ∉ obs)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    let hFlip := undersampled_parity_consistent_sign_flip obs x₀ i₀ hx₀ hTog
    let P := hypercubeLabelDist (chi Finset.univ) (chi_values Finset.univ) hδ0 hδ1
    let Q := hypercubeLabelDist (flippedParity x₀ i₀) hFlip.bipolar_valued hδ0 hδ1
    ProbabilityCore.tvDist P Q = (2 * δ) / (2 : ℝ) ^ (d - 1) := by
  intro hFlip P Q
  unfold ProbabilityCore.tvDist FiniteProb.tvDist
  rw [Fintype.sum_prod_type]
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hPair : ∀ x : Fin d → Bool,
      x ≠ x₀ → x ≠ toggle i₀ x₀ →
      ∑ y : Bool, |P.w (x, y) - Q.w (x, y)| = 0 := by
    intro x h1 h2
    refine Finset.sum_eq_zero fun y _ => ?_
    have hEqH : flippedParity x₀ i₀ x = chi Finset.univ x := by
      unfold flippedParity
      rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
    simp [P, Q, hypercubeLabelDist, hEqH]
  have hAbsPos : |(1 / (2 : ℝ) ^ d) * (1 / 2 + δ) - (1 / (2 : ℝ) ^ d) * (1 / 2 - δ)| =
      (2 * δ) / (2 : ℝ) ^ d := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hPowPos.le),
      show (1 / 2 + δ) - (1 / 2 - δ) = 2 * δ by ring, abs_of_nonneg (by linarith)]
    ring
  have hAbsNeg : |(1 / (2 : ℝ) ^ d) * (1 / 2 - δ) - (1 / (2 : ℝ) ^ d) * (1 / 2 + δ)| =
      (2 * δ) / (2 : ℝ) ^ d := by
    rw [abs_sub_comm]
    exact hAbsPos
  have h1ne : (1 : ℝ) ≠ -1 := by norm_num
  have hm1ne : (-1 : ℝ) ≠ 1 := by norm_num
  have hAt : ∀ x : Fin d → Bool, flippedParity x₀ i₀ x = -chi Finset.univ x →
      ∑ y : Bool, |P.w (x, y) - Q.w (x, y)| = (4 * δ) / (2 : ℝ) ^ d := by
    intro x hNeg
    rw [Fintype.sum_bool]
    have hDiff : ∀ y : Bool,
        |P.w (x, y) - Q.w (x, y)| = (2 * δ) / (2 : ℝ) ^ d := by
      intro y
      have hSgnT : sgn true = 1 := rfl
      have hSgnF : sgn false = -1 := rfl
      simp only [P, Q, hypercubeLabelDist, labelProb, hNeg]
      rcases chi_values Finset.univ x with hc | hc <;> cases y <;>
        simp only [hSgnT, hSgnF, hc, neg_neg, ↓reduceIte] <;>
        first
        | (rw [if_neg h1ne]; exact hAbsPos)
        | (rw [if_neg hm1ne]; exact hAbsNeg)
        | (rw [if_neg h1ne]; exact hAbsNeg)
        | (rw [if_neg hm1ne]; exact hAbsPos)
    rw [hDiff true, hDiff false]
    ring
  have hNe : x₀ ≠ toggle i₀ x₀ := (toggle_ne_self i₀ x₀).symm
  rw [sum_two_point_support x₀ (toggle i₀ x₀) hNe _ hPair]
  have hf1 : flippedParity x₀ i₀ x₀ = -chi Finset.univ x₀ := by
    unfold flippedParity; rw [if_pos (Or.inl rfl)]
  have hf2 : flippedParity x₀ i₀ (toggle i₀ x₀) = -chi Finset.univ (toggle i₀ x₀) := by
    unfold flippedParity; rw [if_pos (Or.inr rfl)]
  rw [hAt x₀ hf1, hAt (toggle i₀ x₀) hf2]
  have hPowSplit : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ m =>
        change (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m
        ring
  have hPowSubNe : (2 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) (by norm_num)
  rw [hPowSplit]
  field_simp [hPowSubNe]
  ring

/-- Exact KL divergence between `chi Finset.univ` and `flippedParity x₀ i₀` noisy channels:
`klDiv = binaryKL (1/2 + δ) (1/2 - δ) / 2 ^ (d - 1)` (`1 ≤ d`). -/
theorem hypercube_pair_klDiv {d : ℕ} (hd : 1 ≤ d)
    (obs : Finset (Fin d → Bool)) (x₀ : Fin d → Bool) (i₀ : Fin d)
    (hx₀ : x₀ ∉ obs) (hTog : toggle i₀ x₀ ∉ obs)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    let hFlip := undersampled_parity_consistent_sign_flip obs x₀ i₀ hx₀ hTog
    let P := hypercubeLabelDist (chi Finset.univ) (chi_values Finset.univ) hδ0 hδ1.le
    let Q := hypercubeLabelDist (flippedParity x₀ i₀) hFlip.bipolar_valued hδ0 hδ1.le
    ProbabilityCore.klDiv Finset.univ P.w Q.w =
      ProbabilityCore.binaryKL (1 / 2 + δ) (1 / 2 - δ) / (2 : ℝ) ^ (d - 1) := by
  intro hFlip P Q
  unfold ProbabilityCore.klDiv
  rw [Fintype.sum_prod_type]
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hPair : ∀ x : Fin d → Bool,
      x ≠ x₀ → x ≠ toggle i₀ x₀ →
      ∑ y : Bool, P.w (x, y) * (Real.log (P.w (x, y)) - Real.log (Q.w (x, y))) = 0 := by
    intro x h1 h2
    refine Finset.sum_eq_zero fun y _ => ?_
    have hEqH : flippedParity x₀ i₀ x = chi Finset.univ x := by
      unfold flippedParity
      rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
    simp [P, Q, hypercubeLabelDist, hEqH]
  have h1ne : (1 : ℝ) ≠ -1 := by norm_num
  have hm1ne : (-1 : ℝ) ≠ 1 := by norm_num
  have hAt : ∀ x : Fin d → Bool, flippedParity x₀ i₀ x = -chi Finset.univ x →
      ∑ y : Bool, P.w (x, y) * (Real.log (P.w (x, y)) - Real.log (Q.w (x, y))) =
        ProbabilityCore.binaryKL (1 / 2 + δ) (1 / 2 - δ) / (2 : ℝ) ^ d := by
    intro x hNeg
    rw [Fintype.sum_bool, ProbabilityCore.binaryKL_eq_sub]
    have h1pPos : 0 < 1 / 2 + δ := by linarith
    have h1mPos : 0 < 1 / 2 - δ := by linarith
    have hInvPos : 0 < 1 / (2 : ℝ) ^ d := div_pos zero_lt_one hPowPos
    have hLog1 : Real.log ((1 / (2 : ℝ) ^ d) * (1 / 2 + δ)) -
        Real.log ((1 / (2 : ℝ) ^ d) * (1 / 2 - δ)) =
        Real.log (1 / 2 + δ) - Real.log (1 / 2 - δ) := by
      rw [Real.log_mul hInvPos.ne' h1pPos.ne', Real.log_mul hInvPos.ne' h1mPos.ne']
      ring
    have hLog2 : Real.log ((1 / (2 : ℝ) ^ d) * (1 / 2 - δ)) -
        Real.log ((1 / (2 : ℝ) ^ d) * (1 / 2 + δ)) =
        Real.log (1 / 2 - δ) - Real.log (1 / 2 + δ) := by
      rw [Real.log_mul hInvPos.ne' h1mPos.ne', Real.log_mul hInvPos.ne' h1pPos.ne']
      ring
    have hSub1 : 1 - (1 / 2 + δ) = 1 / 2 - δ := by ring
    have hSub2 : 1 - (1 / 2 - δ) = 1 / 2 + δ := by ring
    have hSgnT : sgn true = 1 := rfl
    have hSgnF : sgn false = -1 := rfl
    simp only [P, Q, hypercubeLabelDist, labelProb, hNeg]
    rcases chi_values Finset.univ x with hc | hc <;>
      simp only [hSgnT, hSgnF, hc, h1ne, hm1ne, neg_neg, ↓reduceIte, hLog1, hLog2, hSub1, hSub2] <;>
      ring
  have hNe : x₀ ≠ toggle i₀ x₀ := (toggle_ne_self i₀ x₀).symm
  rw [sum_two_point_support x₀ (toggle i₀ x₀) hNe _ hPair]
  have hf1 : flippedParity x₀ i₀ x₀ = -chi Finset.univ x₀ := by
    unfold flippedParity; rw [if_pos (Or.inl rfl)]
  have hf2 : flippedParity x₀ i₀ (toggle i₀ x₀) = -chi Finset.univ (toggle i₀ x₀) := by
    unfold flippedParity; rw [if_pos (Or.inr rfl)]
  rw [hAt x₀ hf1, hAt (toggle i₀ x₀) hf2]
  have hPowSplit : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ m =>
        change (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m
        ring
  have hPowSubNe : (2 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) (by norm_num)
  rw [hPowSplit]
  field_simp [hPowSubNe]
  ring

theorem hypercube_pair_absCont {d : ℕ}
    (obs : Finset (Fin d → Bool)) (x₀ : Fin d → Bool) (i₀ : Fin d)
    (hx₀ : x₀ ∉ obs) (hTog : toggle i₀ x₀ ∉ obs)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    let hFlip := undersampled_parity_consistent_sign_flip obs x₀ i₀ hx₀ hTog
    let P := hypercubeLabelDist (chi Finset.univ) (chi_values Finset.univ) hδ0 hδ1.le
    let Q := hypercubeLabelDist (flippedParity x₀ i₀) hFlip.bipolar_valued hδ0 hδ1.le
    ∀ p : (Fin d → Bool) × Bool, Q.w p = 0 → P.w p = 0 := by
  intro hFlip P Q p hq0
  exfalso
  have hPowPos : 0 < 1 / (2 : ℝ) ^ d := div_pos zero_lt_one (pow_pos (by norm_num) d)
  have hPos : 0 < Q.w p := by
    simp only [Q, hypercubeLabelDist, labelProb]
    refine mul_pos hPowPos ?_
    split_ifs <;> linarith
  linarith

/-- Named Prop-witness joining degree-`d` Walsh orthogonality, `2 ^ d` `L²` floor, `< 2 ^ (d - 1)`
undersampling ambiguity, and the exponential `2 ^ (d - 1)` Le Cam two-point sample lower bound. -/
structure HypercubeLeCamFloorWitness (d : ℕ) (obs : Finset (Fin d → Bool)) (δ ε : ℝ) : Prop where
  degree_lt_orthogonal :
    ∀ (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ),
      (∀ S ∈ lowDeg, S.card < d) →
      ∑ x : Fin d → Bool, chi Finset.univ x * walshPoly lowDeg c x = 0
  degree_lt_l2_floor :
    ∀ (lowDeg : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ),
      (∀ S ∈ lowDeg, S.card < d) →
      (2 : ℝ) ^ d ≤ ∑ x : Fin d → Bool, (chi Finset.univ x - walshPoly lowDeg c x) ^ 2
  undersampled_flip :
    ∃ h₂ : (Fin d → Bool) → ℝ, UndersampledParityFlip obs h₂
  exponential_lecam_sample_floor :
    ∃ (P Q : ProbabilityCore.FinDist ((Fin d → Bool) × Bool)),
      ProbabilityCore.tvDist P Q = (2 * δ) / (2 : ℝ) ^ (d - 1) ∧
      ProbabilityCore.klDiv Finset.univ P.w Q.w =
        ProbabilityCore.binaryKL (1 / 2 + δ) (1 / 2 - δ) / (2 : ℝ) ^ (d - 1) ∧
      (∀ (N : ℕ) (dec : (Fin N → (Fin d → Bool) × Bool) → Bool),
        2 * ProbabilityCore.tvDist (iidFinDist P N) (iidFinDist Q N) ≤
          Real.sqrt (2 * ((N : ℝ) * ProbabilityCore.klDiv Finset.univ P.w Q.w)) ∧
        ((∑ x : Fin N → (Fin d → Bool) × Bool,
            if dec x = false then (iidFinDist P N).w x else 0) +
          (∑ x : Fin N → (Fin d → Bool) × Bool,
            if dec x = true then (iidFinDist Q N).w x else 0) ≤ ε →
          (2 : ℝ) ^ (d - 1) *
            (2 * (1 - ε) ^ 2 / ProbabilityCore.binaryKL (1 / 2 + δ) (1 / 2 - δ)) ≤ (N : ℝ)))

/-- **Degree-`d` Hypercube Concept Separation & Le Cam Two-Point Sample Lower Bound:**
For every `d ≥ 1`, any observed set `obs` of cardinality `< 2 ^ (d - 1)`, any label margin
`0 < δ < 1 / 2`, and error ceiling `ε ≤ 1`, joins the Walsh degree-`< d` orthogonality & `2 ^ d`
`L²` floor, `UndersampledParityFlip`, and the `Ω(2 ^ (d - 1))` Le Cam two-point sample floor. -/
theorem degree_d_hypercube_lecam_sample_floor {d : ℕ} (hd : 1 ≤ d)
    (obs : Finset (Fin d → Bool)) (hCard : obs.card < 2 ^ (d - 1))
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : ε ≤ 1) :
    HypercubeLeCamFloorWitness d obs δ ε := by
  obtain ⟨x₀, i₀, hx₀, hTog⟩ := missing_pair_of_card_lt_half hd obs hCard
  have hFlip := undersampled_parity_consistent_sign_flip obs x₀ i₀ hx₀ hTog
  let P := hypercubeLabelDist (chi (d := d) Finset.univ) (chi_values (d := d) Finset.univ) hδ0.le hδ1.le
  let Q := hypercubeLabelDist (flippedParity x₀ i₀) hFlip.bipolar_valued hδ0.le hδ1.le
  have hTV := hypercube_pair_tvDist hd obs x₀ i₀ hx₀ hTog hδ0.le hδ1.le
  have hKL := hypercube_pair_klDiv hd obs x₀ i₀ hx₀ hTog hδ0.le hδ1
  have hAC := hypercube_pair_absCont obs x₀ i₀ hx₀ hTog hδ0.le hδ1
  have hBinPos : 0 < ProbabilityCore.binaryKL (1 / 2 + δ) (1 / 2 - δ) :=
    ConstructiveSynthesis.WaldChernoff.binaryKL_pos_of_ne
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := pow_pos (by norm_num) (d - 1)
  have hKLpos : 0 < ProbabilityCore.klDiv Finset.univ P.w Q.w := by
    rw [hKL]
    exact div_pos hBinPos hPowPos
  refine ⟨fun lowDeg c hLow => parity_orthogonal_to_all_strict_submonomials lowDeg c hLow,
    fun lowDeg c hLow => low_degree_approximation_l2_floor_on_parity lowDeg c hLow,
    ⟨flippedParity x₀ i₀, hFlip⟩,
    ⟨P, Q, hTV, hKL, fun N dec => ?_⟩⟩
  refine ⟨(lecam_two_point_pinsker_bound P Q hAC N dec).1, fun herr => ?_⟩
  have hLB := lecam_two_point_sample_lower_bound P Q hAC hKLpos N dec hε herr
  rw [hKL] at hLB
  have hRewrite :
      2 * (1 - ε) ^ 2 / (ProbabilityCore.binaryKL (1 / 2 + δ) (1 / 2 - δ) / (2 : ℝ) ^ (d - 1)) =
      (2 : ℝ) ^ (d - 1) * (2 * (1 - ε) ^ 2 / ProbabilityCore.binaryKL (1 / 2 + δ) (1 / 2 - δ)) := by
    have hBinNe : ProbabilityCore.binaryKL (1 / 2 + δ) (1 / 2 - δ) ≠ 0 := hBinPos.ne'
    have hPowNe : (2 : ℝ) ^ (d - 1) ≠ 0 := hPowPos.ne'
    field_simp [hBinNe, hPowNe]
  rwa [← hRewrite]

/-! ## Section 3: Drifting/Rotating Latent Subspace Outrun Wall vs. Feasible Tracking Corridor -/

/-- Linearly/orthogonally drifting latent direction trajectory `base + ((t : ℝ) * v) • dir`. -/
def driftTarget {d : ℕ} (base dir : Fin d → ℝ) (v : ℝ) (t : ℕ) : Fin d → ℝ :=
  base + ((t : ℝ) * v) • dir

theorem driftTarget_step_norm {d : ℕ} (base dir : Fin d → ℝ) (hdir : eucNorm dir = 1)
    {v : ℝ} (hv : 0 ≤ v) (t : ℕ) :
    eucNorm (driftTarget base dir v (t + 1) - driftTarget base dir v t) = v := by
  have hDiff : driftTarget base dir v (t + 1) - driftTarget base dir v t = v • dir := by
    funext i
    simp only [driftTarget, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hDiff, eucNorm_smul, hdir, mul_one, abs_of_nonneg hv]

theorem driftTarget_cadence_norm {d : ℕ} (base dir : Fin d → ℝ) (hdir : eucNorm dir = 1)
    {v : ℝ} (hv : 0 ≤ v) (k : ℕ) :
    eucNorm (driftTarget base dir v k - driftTarget base dir v 0) = v * (k : ℝ) := by
  have hDiff : driftTarget base dir v k - driftTarget base dir v 0 = (v * (k : ℝ)) • dir := by
    funext i
    simp only [driftTarget, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hDiff, eucNorm_smul, hdir, mul_one, abs_of_nonneg (mul_nonneg hv (Nat.cast_nonneg k))]

/-- Named Prop-witness for drift velocity × cadence outrunning `gapMargin` across both stale-anchor
discrepancy and `Becoming.Viability.Kernel` refutation on `movingTargetProcess`. -/
structure DriftOutrunWitness (v gapMargin : ℝ) (k : ℕ) : Prop where
  cadence_drift_exceeds_margin : gapMargin < v * (k : ℝ)
  stale_anchor_outrun :
    ∃ (base dir : Fin 2 → ℝ), eucNorm dir = 1 ∧
      gapMargin < eucNorm (driftTarget base dir v 0 - driftTarget base dir v k)
  any_near_anchor_escapes :
    ∀ (base dir w : Fin 2 → ℝ), eucNorm dir = 1 →
      eucNorm (w - driftTarget base dir v 0) < v * (k : ℝ) - gapMargin →
      gapMargin < eucNorm (w - driftTarget base dir v k)
  viability_kernel_refuted :
    ∀ {μ L η b_noise : ℝ}, μ ≤ L → 0 ≤ η → 0 ≤ b_noise →
      ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
        (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
        (∀ wStar, ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L (gradAt wStar) wStar) ∧
        ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin s₀ ∧
        ¬ Becoming.Viability.Kernel
            (ConstructiveSynthesis.SGDTracking.movingTargetProcess
              gradAt η b_noise (v * (k : ℝ)))
            (ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin) s₀

/-- **Rotating/Drifting Latent Subspace Outrun Wall (`drift_velocity_cadence_outruns_gap_margin`):**
Whenever per-step drift velocity `v ≥ 0` and probe cadence `k : ℕ` satisfy `v * (k : ℝ) > gapMargin`
(`0 ≤ gapMargin`):
1. Any unprobed latent anchor along unit direction `dir` moves by `v * (k : ℝ) > gapMargin`;
2. Any estimator within `< v * k - gapMargin` of the initial anchor has distance `> gapMargin` from
   the drifted target;
3. For every `(μ, L, η, b_noise)`, an explicit `IsMuLCocoercive μ L` witness starting on the boundary
   of `trackingGuard gapMargin` escapes `trackingGuard gapMargin` in `1` cadence-`k` round and
   falsifies `Becoming.Viability.Kernel`. -/
theorem drift_velocity_cadence_outruns_gap_margin {v gapMargin : ℝ} {k : ℕ}
    (hv : 0 ≤ v) (hMargin : 0 ≤ gapMargin) (hOutrun : gapMargin < v * (k : ℝ)) :
    DriftOutrunWitness v gapMargin k := by
  let e₀ : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else 0
  let e₁ : Fin 2 → ℝ := fun i => if i.val = 1 then 1 else 0
  have he1Norm : eucNorm e₁ = 1 := by
    unfold eucNorm eucSqNorm eucDot
    have hSq : (∑ i : Fin 2, e₁ i * e₁ i) = 1 := by
      rw [Fin.sum_univ_two]
      simp [e₁]
    rw [hSq, Real.sqrt_one]
  refine ⟨hOutrun, ⟨e₀, e₁, he1Norm, ?_⟩, ?_, ?_⟩
  · rw [eucNorm_sub_comm, driftTarget_cadence_norm e₀ e₁ he1Norm hv k]
    exact hOutrun
  · intro base dir w hdir hw
    have hTri : eucNorm (driftTarget base dir v k - driftTarget base dir v 0) ≤
        eucNorm (w - driftTarget base dir v k) + eucNorm (w - driftTarget base dir v 0) := by
      have hEq : driftTarget base dir v k - driftTarget base dir v 0 =
          (w - driftTarget base dir v 0) - (w - driftTarget base dir v k) := by
        funext i
        simp only [Pi.sub_apply]
        ring
      rw [hEq]
      have hSub := eucNorm_sub_le (w - driftTarget base dir v 0) (w - driftTarget base dir v k)
      linarith
    rw [driftTarget_cadence_norm base dir hdir hv k] at hTri
    linarith
  · intro μ L η b_noise hμL hη hb
    let gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun wStar w => μ • (w - wStar)
    have hCoco : ∀ wStar, ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L (gradAt wStar) wStar := by
      intro wStar w
      have hRew : gradAt wStar w - ((L + μ) / 2) • (w - wStar) =
          (μ - (L + μ) / 2) • (w - wStar) := by
        funext i
        simp only [gradAt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hRew, eucNorm_smul]
      have hAbs : |μ - (L + μ) / 2| ≤ (L - μ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_right hAbs (eucNorm_nonneg _)
    let w₀ : Fin 1 → ℝ := fun _ => gapMargin
    let wStar₀ : Fin 1 → ℝ := fun _ => 0
    let sgnRate : ℝ := if 0 ≤ 1 - η * μ then 1 else -1
    have hSgnAbs : |sgnRate| = 1 := by
      dsimp only [sgnRate]
      split_ifs <;> norm_num
    let noise : Fin 1 → ℝ := fun _ => (-sgnRate) * b_noise
    let drift : Fin 1 → ℝ := fun _ => (-sgnRate) * (v * (k : ℝ))
    have hGuard0 : ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin (w₀, wStar₀) := by
      unfold ConstructiveSynthesis.SGDTracking.trackingGuard
      rw [eucNorm_fin1]
      simp [w₀, wStar₀, abs_of_nonneg hMargin]
    refine ⟨gradAt, (w₀, wStar₀), hCoco, hGuard0, ?_⟩
    intro hKern
    have hAdm : ConstructiveSynthesis.SGDTracking.admissibleDisturbance b_noise (v * (k : ℝ))
        (noise, drift) := by
      refine ⟨?_, ?_⟩
      · rw [eucNorm_fin1]
        simp [noise, abs_mul, abs_neg, hSgnAbs, abs_of_nonneg hb]
      · rw [eucNorm_fin1]
        simp [drift, abs_mul, abs_neg, hSgnAbs, abs_of_nonneg (mul_nonneg hv (Nat.cast_nonneg k))]
    have hStep :
        (ConstructiveSynthesis.SGDTracking.movingTargetProcess gradAt η b_noise (v * (k : ℝ))).step
          (w₀, wStar₀) (noise, drift)
          (ConstructiveSynthesis.SGDTracking.movingTargetLaw gradAt η (w₀, wStar₀) (noise, drift)) :=
      ⟨hAdm, rfl⟩
    have hReach :
        Becoming.Reach
          (ConstructiveSynthesis.SGDTracking.movingTargetProcess gradAt η b_noise (v * (k : ℝ)))
          (w₀, wStar₀)
          (ConstructiveSynthesis.SGDTracking.movingTargetLaw gradAt η (w₀, wStar₀) (noise, drift)) :=
      Becoming.Reach.of_step hStep
    have hPost := hKern _ hReach
    unfold ConstructiveSynthesis.SGDTracking.trackingGuard
      ConstructiveSynthesis.SGDTracking.movingTargetLaw at hPost
    rw [eucNorm_fin1] at hPost
    have hVal :
        (ConstructiveSynthesis.SGDTracking.noisyGradStep (gradAt wStar₀) η w₀ noise -
          (wStar₀ + drift)) 0 =
        sgnRate * (|1 - η * μ| * gapMargin + η * b_noise + v * (k : ℝ)) := by
      have hMulSgn : 1 - η * μ = sgnRate * |1 - η * μ| := by
        dsimp only [sgnRate]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [abs_of_neg (lt_of_not_ge h)]
          ring
      simp only [ConstructiveSynthesis.SGDTracking.noisyGradStep, gradAt, w₀, wStar₀, noise, drift,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination gapMargin * hMulSgn
    rw [hVal, abs_mul, hSgnAbs, one_mul] at hPost
    have hTermsNN : 0 ≤ |1 - η * μ| * gapMargin + η * b_noise + v * (k : ℝ) :=
      add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hMargin) (mul_nonneg hη hb))
        (mul_nonneg hv (Nat.cast_nonneg k))
    rw [abs_of_nonneg hTermsNN] at hPost
    have hContrNN : 0 ≤ |1 - η * μ| * gapMargin := mul_nonneg (abs_nonneg _) hMargin
    have hNoiseNN : 0 ≤ η * b_noise := mul_nonneg hη hb
    linarith

/-- Critical sample threshold `nCrit η σ_est gapMargin = (4 * η * σ_est / gapMargin) ^ 2`
forcing empirical noise `η * (σ_est / √N) ≤ gapMargin / 4`. -/
noncomputable def nCrit (η σ_est gapMargin : ℝ) : ℝ :=
  (4 * η * σ_est / gapMargin) ^ 2

/-- Named Prop-witness for the feasible tracking corridor under `v * k ≤ gapMargin / 2` and
`N ≥ nCrit`. -/
structure TrackingCorridorWitness {d : ℕ}
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (η σ_est gapMargin v : ℝ) (N k : ℕ) : Prop where
  drift_within_half_margin : v * (k : ℝ) ≤ gapMargin / 2
  sample_noise_within_quarter_margin : η * (σ_est / Real.sqrt (N : ℝ)) ≤ gapMargin / 4
  viability_certificate :
    Becoming.Viability.Certificate
      (ConstructiveSynthesis.SGDTracking.movingTargetProcess
        gradAt η (σ_est / Real.sqrt (N : ℝ)) (v * (k : ℝ)))
      (ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin)
      (ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin)
  eternal_kernel_invariant :
    ∀ s, ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin s →
      Becoming.Viability.Kernel
        (ConstructiveSynthesis.SGDTracking.movingTargetProcess
          gradAt η (σ_est / Real.sqrt (N : ℝ)) (v * (k : ℝ)))
        (ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin) s

/-- **Feasible Tracking Corridor (`feasible_tracking_corridor_half_margin`):**
When `v * (k : ℝ) ≤ gapMargin / 2`, sample size satisfies `1 ≤ N` and `nCrit η σ_est gapMargin ≤ N`,
and `contractRate μ L η ≤ 1 / 4`, the moving-target SGD process constructively certifies
`Becoming.Viability.Certificate` and preserves `trackingGuard gapMargin` inside the eternal
`Becoming.Viability.Kernel`. -/
theorem feasible_tracking_corridor_half_margin {d : ℕ}
    {μ L η σ_est gapMargin v : ℝ} {N k : ℕ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σ_est) (hMargin : 0 < gapMargin)
    (hRate : ConstructiveSynthesis.SGDTracking.contractRate μ L η ≤ 1 / 4)
    (hNpos : 1 ≤ N) (hNcrit : nCrit η σ_est gapMargin ≤ (N : ℝ))
    (hDrift : v * (k : ℝ) ≤ gapMargin / 2)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcoco : ∀ wStar, ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L (gradAt wStar) wStar) :
    TrackingCorridorWitness gradAt η σ_est gapMargin v N k := by
  have hNrealPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hNpos
  have hSqrtPos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNrealPos
  have hRatioNN : 0 ≤ 4 * η * σ_est / gapMargin :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη) hσ) hMargin.le
  have hSqrtCrit : 4 * η * σ_est / gapMargin ≤ Real.sqrt (N : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hNcrit
    unfold nCrit at h1
    rwa [Real.sqrt_sq hRatioNN] at h1
  have hNoiseBound : η * (σ_est / Real.sqrt (N : ℝ)) ≤ gapMargin / 4 := by
    have hMul : 4 * η * σ_est ≤ Real.sqrt (N : ℝ) * gapMargin :=
      (div_le_iff₀ hMargin).mp hSqrtCrit
    have hDiv : (4 * η * σ_est) / Real.sqrt (N : ℝ) ≤ gapMargin :=
      (div_le_iff₀ hSqrtPos).mpr (by linarith)
    have hEq : η * (σ_est / Real.sqrt (N : ℝ)) = ((4 * η * σ_est) / Real.sqrt (N : ℝ)) / 4 := by
      ring
    linarith
  have hBall :
      ConstructiveSynthesis.SGDTracking.contractRate μ L η * gapMargin +
        (η * (σ_est / Real.sqrt (N : ℝ)) + v * (k : ℝ)) ≤ gapMargin := by
    have h1 : ConstructiveSynthesis.SGDTracking.contractRate μ L η * gapMargin ≤
        (1 / 4 : ℝ) * gapMargin :=
      mul_le_mul_of_nonneg_right hRate hMargin.le
    linarith
  have hKern := ConstructiveSynthesis.SGDTracking.moving_target_sgd_certifies_kernel
    hμL hη gradAt hcoco hBall
  exact ⟨hDrift, hNoiseBound, hKern.1, hKern.2.1⟩

/-- General contraction-rate tracking corridor for arbitrary `0 < μ ≤ L` and `0 < η < 2 / L`,
requiring `v * k ≤ (1 - q) * gapMargin / 2` and `N ≥ ((2 * η * σ_est) / ((1 - q) * gapMargin)) ^ 2`. -/
theorem feasible_general_rate_tracking_corridor {d : ℕ}
    {μ L η σ_est gapMargin v : ℝ} {N k : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L)
    (hσ : 0 ≤ σ_est) (hMargin : 0 < gapMargin) (hNpos : 1 ≤ N)
    (hNcrit :
      (2 * η * σ_est / ((1 - ConstructiveSynthesis.SGDTracking.contractRate μ L η) * gapMargin)) ^ 2 ≤
        (N : ℝ))
    (hDrift :
      v * (k : ℝ) ≤
        (1 - ConstructiveSynthesis.SGDTracking.contractRate μ L η) * gapMargin / 2)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcoco : ∀ wStar, ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L (gradAt wStar) wStar) :
    Becoming.Viability.Certificate
      (ConstructiveSynthesis.SGDTracking.movingTargetProcess
        gradAt η (σ_est / Real.sqrt (N : ℝ)) (v * (k : ℝ)))
      (ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin)
      (ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin) ∧
    ∀ s, ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin s →
      Becoming.Viability.Kernel
        (ConstructiveSynthesis.SGDTracking.movingTargetProcess
          gradAt η (σ_est / Real.sqrt (N : ℝ)) (v * (k : ℝ)))
        (ConstructiveSynthesis.SGDTracking.trackingGuard gapMargin) s := by
  let q := ConstructiveSynthesis.SGDTracking.contractRate μ L η
  have hq := ConstructiveSynthesis.SGDTracking.contractRate_lt_one hμ hμL hη0 hηL
  have hGapPos : 0 < (1 - q) * gapMargin := mul_pos (by linarith) hMargin
  have hNrealPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hNpos
  have hSqrtPos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNrealPos
  have hRatioNN : 0 ≤ 2 * η * σ_est / ((1 - q) * gapMargin) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη0.le) hσ) hGapPos.le
  have hSqrtCrit : 2 * η * σ_est / ((1 - q) * gapMargin) ≤ Real.sqrt (N : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hNcrit
    rwa [Real.sqrt_sq hRatioNN] at h1
  have hNoiseBound : η * (σ_est / Real.sqrt (N : ℝ)) ≤ (1 - q) * gapMargin / 2 := by
    have hMul : 2 * η * σ_est ≤ Real.sqrt (N : ℝ) * ((1 - q) * gapMargin) :=
      (div_le_iff₀ hGapPos).mp hSqrtCrit
    have hDiv : (2 * η * σ_est) / Real.sqrt (N : ℝ) ≤ (1 - q) * gapMargin :=
      (div_le_iff₀ hSqrtPos).mpr (by linarith)
    have hEq : η * (σ_est / Real.sqrt (N : ℝ)) = ((2 * η * σ_est) / Real.sqrt (N : ℝ)) / 2 := by
      ring
    linarith
  have hBall : q * gapMargin + (η * (σ_est / Real.sqrt (N : ℝ)) + v * (k : ℝ)) ≤ gapMargin := by
    linarith
  have hKern := ConstructiveSynthesis.SGDTracking.moving_target_sgd_certifies_kernel
    hμL hη0.le gradAt hcoco hBall
  exact ⟨hKern.1, hKern.2.1⟩

/-! ## Section 4: Bounded Reserve Probe-Draw Squeeze & Inhabited Four-Way Witnesses -/

/-- Net reserve change over one `k`-step probe cycle. -/
def cycleDelta (inflow maintDraw probeDraw : ℝ) (k : ℕ) : ℝ :=
  (inflow - maintDraw) * (k : ℝ) - probeDraw

/-- Reserve trajectory at probe-cycle boundary `t : ℕ`. -/
def cycleReserve (reserve₀ inflow maintDraw probeDraw : ℝ) (k t : ℕ) : ℝ :=
  reserve₀ + (t : ℝ) * cycleDelta inflow maintDraw probeDraw k

theorem cycleReserve_sustainable {reserve₀ inflow maintDraw probeDraw floor : ℝ} {k : ℕ}
    (hInit : floor ≤ reserve₀)
    (hSust : probeDraw ≤ (inflow - maintDraw) * (k : ℝ)) (t : ℕ) :
    floor ≤ cycleReserve reserve₀ inflow maintDraw probeDraw k t := by
  have hDeltaNN : 0 ≤ cycleDelta inflow maintDraw probeDraw k := by
    unfold cycleDelta
    linarith
  have hProdNN : 0 ≤ (t : ℝ) * cycleDelta inflow maintDraw probeDraw k :=
    mul_nonneg (Nat.cast_nonneg t) hDeltaNN
  unfold cycleReserve
  linarith

theorem cycleReserve_drains_below_floor {reserve₀ inflow maintDraw probeDraw floor : ℝ} {k : ℕ}
    (hDrain : (inflow - maintDraw) * (k : ℝ) < probeDraw) :
    ∃ t : ℕ, cycleReserve reserve₀ inflow maintDraw probeDraw k t < floor := by
  let deficit : ℝ := probeDraw - (inflow - maintDraw) * (k : ℝ)
  have hDefPos : 0 < deficit := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt ((reserve₀ - floor) / deficit)
  refine ⟨t, ?_⟩
  have hMul : reserve₀ - floor < (t : ℝ) * deficit := (div_lt_iff₀ hDefPos).mp ht
  unfold cycleReserve cycleDelta
  linarith

/-- Named Prop-witness for the two-sided cadence squeeze between reserve depletion (`k` too small)
and drift outrun (`k` too large). -/
structure ProbeDrawSqueezeWitness
    (v gapMargin inflow maintDraw probeDraw reserve₀ floor : ℝ) : Prop where
  squeeze_inequality : (inflow - maintDraw) * gapMargin < v * probeDraw
  every_cadence_fails :
    ∀ k : ℕ,
      (∃ t : ℕ, cycleReserve reserve₀ inflow maintDraw probeDraw k t < floor) ∨
      (gapMargin < v * (k : ℝ) ∧ DriftOutrunWitness v gapMargin k)

/-- **Probe-Draw vs. Drift Squeeze Boundary (`probe_draw_vs_drift_squeeze_boundary`):**
Whenever `0 < v`, `0 ≤ gapMargin`, `maintDraw < inflow`, and `(inflow - maintDraw) * gapMargin < v * probeDraw`,
NO probe cadence `k : ℕ` can simultaneously preserve reserve above `floor` and prevent drift
velocity × cadence from outrunning `gapMargin`. -/
theorem probe_draw_vs_drift_squeeze_boundary
    {v gapMargin inflow maintDraw probeDraw reserve₀ floor : ℝ}
    (hv : 0 < v) (hMargin : 0 ≤ gapMargin) (hNet : maintDraw < inflow)
    (hSqueeze : (inflow - maintDraw) * gapMargin < v * probeDraw) :
    ProbeDrawSqueezeWitness v gapMargin inflow maintDraw probeDraw reserve₀ floor := by
  refine ⟨hSqueeze, fun k => ?_⟩
  by_cases hSust : probeDraw ≤ (inflow - maintDraw) * (k : ℝ)
  · right
    have hVmul : v * probeDraw ≤ v * ((inflow - maintDraw) * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hSust hv.le
    have hNetPos : 0 < inflow - maintDraw := by linarith
    have hProdLt : (inflow - maintDraw) * gapMargin < (inflow - maintDraw) * (v * (k : ℝ)) := by
      linarith
    have hOutrun : gapMargin < v * (k : ℝ) := by
      nlinarith
    exact ⟨hOutrun, drift_velocity_cadence_outruns_gap_margin hv.le hMargin hOutrun⟩
  · left
    exact cycleReserve_drains_below_floor (lt_of_not_ge hSust)

/-- Real-and-natural-valued four-way configuration coupling sample size `N`, degree `d`,
probe cadence `k`, drift velocity `v`, gap margin `gapMargin`, SGD hyperparameters `(μ, L, η, σ_est)`,
and reserve parameters `(inflow, maintDraw, probeDraw, reserve₀, floor)`. -/
structure FourWayConfig where
  N : ℕ
  d : ℕ
  k : ℕ
  v : ℝ
  gapMargin : ℝ
  σ_est : ℝ
  η : ℝ
  μ : ℝ
  L : ℝ
  inflow : ℝ
  maintDraw : ℝ
  probeDraw : ℝ
  reserve₀ : ℝ
  floor : ℝ

/-- Feasible four-way discovery cone: sufficient samples for both degree-`d` hypercube coverage and
critical SGD noise ceiling, cadence drift inside `gapMargin / 2`, contraction rate `≤ 1 / 4`, and
sustainable reserve above `floor` across all cycles. -/
structure FourWayFeasibleCone (cfg : FourWayConfig) : Prop where
  degree_pos : 1 ≤ cfg.d
  cadence_pos : 1 ≤ cfg.k
  sample_pos : 1 ≤ cfg.N
  vel_nonneg : 0 ≤ cfg.v
  margin_pos : 0 < cfg.gapMargin
  noise_nonneg : 0 ≤ cfg.σ_est
  step_nonneg : 0 ≤ cfg.η
  curvature_order : cfg.μ ≤ cfg.L
  rate_quarter : ConstructiveSynthesis.SGDTracking.contractRate cfg.μ cfg.L cfg.η ≤ 1 / 4
  sample_clears_hypercube : 2 ^ (cfg.d - 1) ≤ cfg.N
  sample_clears_ncrit : nCrit cfg.η cfg.σ_est cfg.gapMargin ≤ (cfg.N : ℝ)
  drift_within_half_margin : cfg.v * (cfg.k : ℝ) ≤ cfg.gapMargin / 2
  reserve_above_floor : cfg.floor ≤ cfg.reserve₀
  reserve_sustainable : cfg.probeDraw ≤ (cfg.inflow - cfg.maintDraw) * (cfg.k : ℝ)

/-- Concrete inhabited configuration inside the feasible four-way cone. -/
noncomputable def feasible_cfg : FourWayConfig where
  N := 16
  d := 3
  k := 4
  v := 1 / 10
  gapMargin := 1
  σ_est := 1
  η := 1
  μ := 1
  L := 1
  inflow := 2
  maintDraw := 1
  probeDraw := 2
  reserve₀ := 5
  floor := 1

/-- Named Prop-witness for an inhabited configuration inside `FourWayFeasibleCone`. -/
structure FeasibleConeWitness (cfg : FourWayConfig) : Prop where
  in_cone : FourWayFeasibleCone cfg
  tracking_corridor :
    ∀ (gradAt : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (∀ wStar, ConstructiveSynthesis.SGDTracking.IsMuLCocoercive
        cfg.μ cfg.L (gradAt wStar) wStar) →
      TrackingCorridorWitness gradAt cfg.η cfg.σ_est
        cfg.gapMargin cfg.v cfg.N cfg.k
  reserve_eternal :
    ∀ t : ℕ, cfg.floor ≤
      cycleReserve cfg.reserve₀ cfg.inflow cfg.maintDraw cfg.probeDraw cfg.k t

/-- Inhabited witness inside `FourWayFeasibleCone` with eternal `Becoming.Viability.Kernel`
tracking and eternal reserve sustainability. -/
theorem feasible_four_way_cone_witness : FeasibleConeWitness feasible_cfg := by
  have hRate : ConstructiveSynthesis.SGDTracking.contractRate
      feasible_cfg.μ feasible_cfg.L feasible_cfg.η ≤ 1 / 4 := by
    unfold ConstructiveSynthesis.SGDTracking.contractRate feasible_cfg
    norm_num
  have hNcrit : nCrit feasible_cfg.η feasible_cfg.σ_est feasible_cfg.gapMargin ≤
      (feasible_cfg.N : ℝ) := by
    unfold nCrit feasible_cfg
    norm_num
  have hCone : FourWayFeasibleCone feasible_cfg :=
    ⟨by norm_num [feasible_cfg], by norm_num [feasible_cfg], by norm_num [feasible_cfg],
      by norm_num [feasible_cfg], by norm_num [feasible_cfg],
      by norm_num [feasible_cfg], by norm_num [feasible_cfg], by norm_num [feasible_cfg],
      hRate, by norm_num [feasible_cfg], hNcrit, by norm_num [feasible_cfg],
      by norm_num [feasible_cfg], by norm_num [feasible_cfg]⟩
  refine ⟨hCone, fun gradAt hcoco => ?_, fun t => ?_⟩
  · exact feasible_tracking_corridor_half_margin hCone.curvature_order hCone.step_nonneg
      hCone.noise_nonneg hCone.margin_pos hCone.rate_quarter hCone.sample_pos
      hCone.sample_clears_ncrit hCone.drift_within_half_margin gradAt hcoco
  · exact cycleReserve_sustainable hCone.reserve_above_floor hCone.reserve_sustainable t

/-- Sample-starvation configuration (`N = 5 < 2 ^ (4 - 1) = 8` and `N < nCrit = 16`). -/
noncomputable def sample_starvation_cfg : FourWayConfig where
  N := 5
  d := 4
  k := 4
  v := 1 / 10
  gapMargin := 1
  σ_est := 1
  η := 1
  μ := 1
  L := 1
  inflow := 2
  maintDraw := 1
  probeDraw := 2
  reserve₀ := 5
  floor := 1

/-- Named Prop-witness for sample starvation (`N < 2 ^ (d - 1)` and `N < nCrit`). -/
structure SampleStarvationWitness (cfg : FourWayConfig) : Prop where
  outside_cone : ¬ FourWayFeasibleCone cfg
  below_ncrit : (cfg.N : ℝ) < nCrit cfg.η cfg.σ_est cfg.gapMargin
  hypercube_floor :
    ∀ obs : Finset (Fin cfg.d → Bool),
      obs.card ≤ cfg.N →
      HypercubeLeCamFloorWitness cfg.d obs (1 / 4) (1 / 4)

/-- Inhabited sample-starvation witness: violates `FourWayFeasibleCone` and triggers
`HypercubeLeCamFloorWitness` for every sample set of cardinality `≤ 5 < 8`. -/
theorem sample_starvation_wall_witness : SampleStarvationWitness sample_starvation_cfg := by
  refine ⟨fun hCone => ?_, ?_, fun obs hCard => ?_⟩
  · have hLe := hCone.sample_clears_hypercube
    simp [sample_starvation_cfg] at hLe
  · unfold nCrit sample_starvation_cfg
    norm_num
  · have hLt : obs.card < 2 ^ (sample_starvation_cfg.d - 1) := by
      have hN : sample_starvation_cfg.N < 2 ^ (sample_starvation_cfg.d - 1) := by
        norm_num [sample_starvation_cfg]
      omega
    exact degree_d_hypercube_lecam_sample_floor (by norm_num [sample_starvation_cfg]) obs hLt
      (by norm_num) (by norm_num) (by norm_num)

/-- Degree-explosion configuration (`d = 6` pushes `2 ^ (6 - 1) = 32 > N = 16` and `L²` floor `64`). -/
noncomputable def degree_explosion_cfg : FourWayConfig where
  N := 16
  d := 6
  k := 4
  v := 1 / 10
  gapMargin := 1
  σ_est := 1
  η := 1
  μ := 1
  L := 1
  inflow := 2
  maintDraw := 1
  probeDraw := 2
  reserve₀ := 5
  floor := 1

/-- Named Prop-witness for degree explosion (`N ≥ nCrit` yet `N < 2 ^ (d - 1)` and `L² ≥ 64`). -/
structure DegreeExplosionWitness (cfg : FourWayConfig) : Prop where
  outside_cone : ¬ FourWayFeasibleCone cfg
  clears_ncrit : nCrit cfg.η cfg.σ_est cfg.gapMargin ≤ (cfg.N : ℝ)
  hypercube_floor :
    ∀ obs : Finset (Fin cfg.d → Bool),
      obs.card ≤ cfg.N →
      HypercubeLeCamFloorWitness cfg.d obs (1 / 4) (1 / 4)
  l2_floor_64 :
    ∀ (lowDeg : Finset (Finset (Fin cfg.d))) (c : Finset (Fin cfg.d) → ℝ),
      (∀ S ∈ lowDeg, S.card < cfg.d) →
      (64 : ℝ) ≤ ∑ x : Fin cfg.d → Bool, (chi Finset.univ x - walshPoly lowDeg c x) ^ 2

/-- Inhabited degree-explosion witness: `N = 16` clears `nCrit` and suffices for `d = 3`, yet
`d = 6` explodes `2 ^ (d - 1) = 32 > 16`, enforcing `L²` floor `64` and `UndersampledParityFlip`. -/
theorem degree_explosion_wall_witness : DegreeExplosionWitness degree_explosion_cfg := by
  refine ⟨fun hCone => ?_, ?_, fun obs hCard => ?_, fun lowDeg c hLow => ?_⟩
  · have hLe := hCone.sample_clears_hypercube
    simp [degree_explosion_cfg] at hLe
  · unfold nCrit degree_explosion_cfg
    norm_num
  · have hLt : obs.card < 2 ^ (degree_explosion_cfg.d - 1) := by
      have hN : degree_explosion_cfg.N < 2 ^ (degree_explosion_cfg.d - 1) := by
        norm_num [degree_explosion_cfg]
      omega
    exact degree_d_hypercube_lecam_sample_floor (by norm_num [degree_explosion_cfg]) obs hLt
      (by norm_num) (by norm_num) (by norm_num)
  · have hFloor := low_degree_approximation_l2_floor_on_parity lowDeg c hLow
    have hPow : (2 : ℝ) ^ degree_explosion_cfg.d = 64 := by
      unfold degree_explosion_cfg
      norm_num
    linarith

/-- Drift-speed overflow configuration (`v = 2 / 5`, `k = 4`, `gapMargin = 1`, `v * k = 8 / 5 > 1`). -/
noncomputable def drift_overflow_cfg : FourWayConfig where
  N := 16
  d := 3
  k := 4
  v := 2 / 5
  gapMargin := 1
  σ_est := 1
  η := 1
  μ := 1
  L := 1
  inflow := 2
  maintDraw := 1
  probeDraw := 2
  reserve₀ := 5
  floor := 1

/-- Named Prop-witness for drift-speed overflow (`v * k > gapMargin` despite sample & reserve clearance). -/
structure DriftOverflowWitness (cfg : FourWayConfig) : Prop where
  outside_cone : ¬ FourWayFeasibleCone cfg
  sample_clears_hypercube : 2 ^ (cfg.d - 1) ≤ cfg.N
  reserve_sustainable : cfg.probeDraw ≤ (cfg.inflow - cfg.maintDraw) * (cfg.k : ℝ)
  drift_outrun : DriftOutrunWitness cfg.v cfg.gapMargin cfg.k

/-- Inhabited drift-speed overflow witness: sample and reserve constraints hold, yet
`v * k = 8 / 5 > 1 = gapMargin`, triggering `DriftOutrunWitness`. -/
theorem drift_speed_overflow_wall_witness : DriftOverflowWitness drift_overflow_cfg := by
  refine ⟨fun hCone => ?_, by norm_num [drift_overflow_cfg], by norm_num [drift_overflow_cfg], ?_⟩
  · have hDr := hCone.drift_within_half_margin
    unfold drift_overflow_cfg at hDr
    norm_num at hDr
  · exact drift_velocity_cadence_outruns_gap_margin
      (by norm_num [drift_overflow_cfg]) (by norm_num [drift_overflow_cfg])
      (by norm_num [drift_overflow_cfg])

/-- Reserve-squeeze configuration (`(2 - 1) * 1 = 1 < (1 / 2) * 3 = 3 / 2`): no cadence `k` works. -/
noncomputable def reserve_squeeze_cfg : FourWayConfig where
  N := 16
  d := 3
  k := 2
  v := 1 / 2
  gapMargin := 1
  σ_est := 1
  η := 1
  μ := 1
  L := 1
  inflow := 2
  maintDraw := 1
  probeDraw := 3
  reserve₀ := 5
  floor := 1

/-- Named Prop-witness for reserve squeeze (`(inflow - maintDraw) * gapMargin < v * probeDraw`). -/
structure ReserveSqueezeWitness (cfg : FourWayConfig) : Prop where
  outside_cone : ¬ FourWayFeasibleCone cfg
  squeeze :
    ProbeDrawSqueezeWitness cfg.v cfg.gapMargin
      cfg.inflow cfg.maintDraw cfg.probeDraw cfg.reserve₀ cfg.floor

/-- Inhabited reserve-squeeze witness: `(inflow - maintDraw) * gapMargin < v * probeDraw`, so EVERY
cadence `k : ℕ` either drains reserve below `floor` or outruns `gapMargin`. -/
theorem reserve_squeeze_wall_witness : ReserveSqueezeWitness reserve_squeeze_cfg := by
  refine ⟨fun hCone => ?_, ?_⟩
  · have hSust := hCone.reserve_sustainable
    unfold reserve_squeeze_cfg at hSust
    norm_num at hSust
  · exact probe_draw_vs_drift_squeeze_boundary
      (by norm_num [reserve_squeeze_cfg]) (by norm_num [reserve_squeeze_cfg])
      (by norm_num [reserve_squeeze_cfg]) (by norm_num [reserve_squeeze_cfg])

/-- Master Prop-witness uniting the four-way sample–degree–drift–reserve theorems and all five
explicit inhabited configuration witnesses. -/
structure FourWayBoundaryMasterWitness : Prop where
  general_pinsker_tv_kl :
    ∀ {Ω : Type} [Fintype Ω] (P Q : ProbabilityCore.FinDist Ω),
      (∀ ω, Q.w ω = 0 → P.w ω = 0) →
      2 * ProbabilityCore.tvDist P Q ≤
        Real.sqrt (2 * ProbabilityCore.klDiv Finset.univ P.w Q.w)
  general_hypercube_lecam_floor :
    ∀ {d : ℕ}, 1 ≤ d → ∀ (obs : Finset (Fin d → Bool)),
      obs.card < 2 ^ (d - 1) →
      ∀ {δ ε : ℝ}, 0 < δ → δ < 1 / 2 → ε ≤ 1 →
      HypercubeLeCamFloorWitness d obs δ ε
  general_drift_outrun :
    ∀ {v gapMargin : ℝ} {k : ℕ}, 0 ≤ v → 0 ≤ gapMargin → gapMargin < v * (k : ℝ) →
      DriftOutrunWitness v gapMargin k
  general_reserve_squeeze :
    ∀ {v gapMargin inflow maintDraw probeDraw reserve₀ floor : ℝ},
      0 < v → 0 ≤ gapMargin → maintDraw < inflow →
      (inflow - maintDraw) * gapMargin < v * probeDraw →
      ProbeDrawSqueezeWitness v gapMargin inflow maintDraw probeDraw reserve₀ floor
  feasible_cone_inhabited : FeasibleConeWitness feasible_cfg
  sample_starvation_inhabited : SampleStarvationWitness sample_starvation_cfg
  degree_explosion_inhabited : DegreeExplosionWitness degree_explosion_cfg
  drift_overflow_inhabited : DriftOverflowWitness drift_overflow_cfg
  reserve_squeeze_inhabited : ReserveSqueezeWitness reserve_squeeze_cfg

/-- **Master Theorem (`four_way_sample_degree_drift_reserve_wall`):**
Unites the degree-`d` Walsh / Le Cam / Pinsker sample lower bound, the drifting-subspace outrun
wall vs. feasible `Becoming.Viability.Kernel` tracking corridor, the reserve-vs-drift cadence
squeeze boundary, and all five inhabited configuration witnesses. -/
theorem four_way_sample_degree_drift_reserve_wall : FourWayBoundaryMasterWitness where
  general_pinsker_tv_kl := fun P Q hAC => two_mul_tvDist_le_sqrt_two_kl P Q hAC
  general_hypercube_lecam_floor := fun {_} hd obs hCard {_ _} hδ0 hδ1 hε =>
    degree_d_hypercube_lecam_sample_floor hd obs hCard hδ0 hδ1 hε
  general_drift_outrun := fun {_ _ _} hv hMargin hOutrun =>
    drift_velocity_cadence_outruns_gap_margin hv hMargin hOutrun
  general_reserve_squeeze := fun {_ _ _ _ _ _ _} hv hMargin hNet hSqueeze =>
    probe_draw_vs_drift_squeeze_boundary hv hMargin hNet hSqueeze
  feasible_cone_inhabited := feasible_four_way_cone_witness
  sample_starvation_inhabited := sample_starvation_wall_witness
  degree_explosion_inhabited := degree_explosion_wall_witness
  drift_overflow_inhabited := drift_speed_overflow_wall_witness
  reserve_squeeze_inhabited := reserve_squeeze_wall_witness

end FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall
