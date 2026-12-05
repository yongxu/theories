import OpenConcern.ReplicatorThresholdsTheory

/-!
# Horizon Discount, Minority-Harm Tube & Continuous Replicator Flows (`OpenConcern.ReplicatorThresholdsWitnesses`)

Split leaf for `OpenConcern.ReplicatorThresholds`.
-/

namespace OpenConcern.ReplicatorThresholds

open scoped BigOperators
open ObservationalFidelity
open OperationalSpace
open OpenOntology.ContinuousCondensation

/-! ## Section 3: Geometric Horizon Discount Threshold, One-Way Downstream Impossibility,
    and Pure-`L2` Myopia Non-Entailment -/

/-- Infinite discounted future stream value `∑_{t=1}^∞ b * γ ^ t = b * (γ / (1 - γ))`. -/
noncomputable def geometricStreamValue (γ b : ℝ) : ℝ :=
  b * (γ / (1 - γ))

/-- Finite `N`-round discounted future stream value `∑_{k=0}^{N-1} b * γ ^ (k + 1)`. -/
def finiteGeometricStreamValue (γ b : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, b * γ ^ (k + 1)

theorem finiteGeometricSum_eq (γ b : ℝ) (hγ1 : γ ≠ 1) :
    ∀ N : ℕ, finiteGeometricStreamValue γ b N = b * (γ * (1 - γ ^ N) / (1 - γ))
  | 0 => by simp [finiteGeometricStreamValue]
  | N + 1 => by
    unfold finiteGeometricStreamValue
    rw [Finset.sum_range_succ]
    change finiteGeometricStreamValue γ b N + b * γ ^ (N + 1) =
      b * (γ * (1 - γ ^ (N + 1)) / (1 - γ))
    rw [finiteGeometricSum_eq γ b hγ1 N]
    have hSubNe : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ1)
    field_simp [hSubNe]
    ring

/-- Positive mediated return `b > 0` and immediate protective outlay `c > 0`. -/
structure DiscountParams where
  b : ℝ
  c : ℝ
  hb : 0 < b
  hc : 0 < c

/-- Critical geometric discount threshold `γ_crit = c / (b + c)`. -/
noncomputable def discountCrit (b c : ℝ) : ℝ :=
  c / (b + c)

/-- **Geometric Horizon Discount Phase Threshold (`discount_myopia_phase_threshold_iff`):**
For any positive mediated return `b > 0` and protective outlay `c > 0`, `γ_crit = c / (b + c) ∈ (0, 1)`
governs the exact `< / = / >` trichotomy on `geometricStreamValue γ b` vs `c`, keeps EVERY
finite-horizon sum strictly `< c` whenever `γ ≤ γ_crit`, and achieves strict finite-horizon
dominance `c < finiteGeometricStreamValue γ b N` for all `N ≥ N₀` whenever `γ_crit < γ`. -/
theorem discount_myopia_phase_threshold_iff (D : DiscountParams) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (0 < discountCrit D.b D.c ∧ discountCrit D.b D.c < 1) ∧
    (geometricStreamValue γ D.b < D.c ↔ γ < discountCrit D.b D.c) ∧
    (geometricStreamValue γ D.b = D.c ↔ γ = discountCrit D.b D.c) ∧
    (D.c < geometricStreamValue γ D.b ↔ discountCrit D.b D.c < γ) ∧
    (γ ≤ discountCrit D.b D.c → ∀ N : ℕ, finiteGeometricStreamValue γ D.b N < D.c) ∧
    (discountCrit D.b D.c < γ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → D.c < finiteGeometricStreamValue γ D.b N) := by
  have hBC : 0 < D.b + D.c := add_pos D.hb D.hc
  have hOneSub : 0 < 1 - γ := sub_pos.mpr hγ1
  have hCrit0 : 0 < discountCrit D.b D.c := div_pos D.hc hBC
  have hCrit1 : discountCrit D.b D.c < 1 := (div_lt_one hBC).mpr (by linarith [D.hb])
  have hLtIff : geometricStreamValue γ D.b < D.c ↔ γ < discountCrit D.b D.c := by
    unfold geometricStreamValue discountCrit
    rw [mul_div_assoc', div_lt_iff₀ hOneSub, lt_div_iff₀ hBC]
    constructor <;> intro h <;> linarith
  have hEqIff : geometricStreamValue γ D.b = D.c ↔ γ = discountCrit D.b D.c := by
    unfold geometricStreamValue discountCrit
    rw [mul_div_assoc', div_eq_iff hOneSub.ne', eq_div_iff hBC.ne']
    constructor <;> intro h <;> linarith
  have hGtIff : D.c < geometricStreamValue γ D.b ↔ discountCrit D.b D.c < γ := by
    unfold geometricStreamValue discountCrit
    rw [mul_div_assoc', lt_div_iff₀ hOneSub, div_lt_iff₀ hBC]
    constructor <;> intro h <;> linarith
  refine ⟨⟨hCrit0, hCrit1⟩, hLtIff, hEqIff, hGtIff, ?_, ?_⟩
  · intro hLe N
    rw [finiteGeometricSum_eq γ D.b hγ1.ne N]
    by_cases hγZero : γ = 0
    · subst hγZero
      simp [D.hc]
    · have hγPos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγZero)
      have hPowPos : 0 < γ ^ N := pow_pos hγPos N
      have hStrict : D.b * (γ * (1 - γ ^ N) / (1 - γ)) < geometricStreamValue γ D.b := by
        unfold geometricStreamValue
        have hSub : D.b * (γ / (1 - γ)) - D.b * (γ * (1 - γ ^ N) / (1 - γ)) =
            D.b * (γ * γ ^ N / (1 - γ)) := by
          field_simp [hOneSub.ne']
          ring
        have hDiffPos : 0 < D.b * (γ * γ ^ N / (1 - γ)) :=
          mul_pos D.hb (div_pos (mul_pos hγPos hPowPos) hOneSub)
        linarith
      have hStreamLe : geometricStreamValue γ D.b ≤ D.c := by
        rcases lt_or_eq_of_le hLe with hLt | hEq
        · exact (hLtIff.mpr hLt).le
        · exact (hEqIff.mpr hEq).le
      exact lt_of_lt_of_le hStrict hStreamLe
  · intro hGt
    have hStreamGt : D.c < geometricStreamValue γ D.b := hGtIff.mpr hGt
    have hεPos : 0 < geometricStreamValue γ D.b - D.c := sub_pos.mpr hStreamGt
    have hStreamNonneg : 0 ≤ geometricStreamValue γ D.b :=
      mul_nonneg D.hb.le (div_nonneg hγ0 hOneSub.le)
    obtain ⟨N₀, hN₀⟩ := geom_pow_eventually_lt hγ0 hγ1 hStreamNonneg
      (geometricStreamValue γ D.b - D.c) hεPos
    refine ⟨N₀, fun N hN => ?_⟩
    rw [finiteGeometricSum_eq γ D.b hγ1.ne N]
    have hGap : geometricStreamValue γ D.b - D.b * (γ * (1 - γ ^ N) / (1 - γ)) =
        γ ^ N * geometricStreamValue γ D.b := by
      unfold geometricStreamValue
      field_simp [hOneSub.ne']
      ring
    have hTail := hN₀ N hN
    linarith

/-- **One-Way Downstream Zero-Return Impossibility (`oneway_downstream_no_discount_threshold`):**
When mediated return vanishes (`b = 0`) and protective outlay is positive (`0 < c`), both the
infinite discounted stream `geometricStreamValue γ 0 = 0 < c` and every finite-horizon sum
`finiteGeometricStreamValue γ 0 N = 0 < c` stay strictly below `c` for every `γ ∈ [0, 1)` (in
particular every `γ ∈ (0, 1)`) and every `N : ℕ`: zero causal return cannot be rescued by any
discount factor. -/
theorem oneway_downstream_no_discount_threshold {c : ℝ} (hc : 0 < c) :
    ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      geometricStreamValue γ 0 = 0 ∧
      geometricStreamValue γ 0 < c ∧
      (∀ N : ℕ, finiteGeometricStreamValue γ 0 N = 0 ∧ finiteGeometricStreamValue γ 0 N < c) := by
  intro γ _ _
  have hInf : geometricStreamValue γ 0 = 0 := by
    simp [geometricStreamValue]
  have hFin : ∀ N : ℕ, finiteGeometricStreamValue γ 0 N = 0 := by
    intro N
    simp [finiteGeometricStreamValue]
  exact ⟨hInf, by rw [hInf]; exact hc, fun N => ⟨hFin N, by rw [hFin N]; exact hc⟩⟩

/-- Strictly positive real-valued temporal weighting `w : ℕ → ℝ`. -/
def RealPositiveWeight (w : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 0 < w t

/-- A real temporal weighting is uniformly tail-myopic past horizon `T` at factor `K` when step `0`
outweighs `K` times EVERY finite future window sum `∑_{k=0}^{N-1} w (T + 1 + k)`. -/
def UniformlyTailMyopic (w : ℕ → ℝ) (T : ℕ) (K : ℝ) : Prop :=
  ∀ N : ℕ, K * (∑ k ∈ Finset.range N, w (T + 1 + k)) < w 0

/-- **Pure-`L2` Real-Myopia Non-Entailment (`l2_real_myopia_not_entails`):**
Self-contained in `L2` (via `Becoming.EvaluativeIndependence.independent_of_dynamics`, zero
project-`L3` imports):
1. *(Contrast with `Nat`-granularity):* For ANY horizon `T : ℕ` and positive multiplier `K > 0`, a
   SINGLE everywhere-positive geometric real weighting `w t = (1 / (K + 2)) ^ t` satisfies
   `RealPositiveWeight w` AND `UniformlyTailMyopic w T K` across ALL window lengths `N : ℕ`.
2. *(Non-entailment of non-myopic real weights):* No satisfiable dynamics-only law `law : D → Prop`
   entails avoiding `UniformlyTailMyopic w T K` even among strictly positive real weightings.
3. *(Non-entailment of supercritical discount patience):* For every `P : DiscountParams`, no
   satisfiable dynamics-only law entails `discountCrit P.b P.c < γ` among discount factors `γ ∈ [0, 1)`. -/
theorem l2_real_myopia_not_entails {D : Type*} {law : D → Prop} {d : D} (holds : law d)
    (T : ℕ) {K : ℝ} (hK : 0 < K) (P : DiscountParams) :
    (∃ w : ℕ → ℝ, RealPositiveWeight w ∧ UniformlyTailMyopic w T K) ∧
    ¬ (∀ d' (w : ℕ → ℝ), law d' → RealPositiveWeight w → ¬ UniformlyTailMyopic w T K) ∧
    ¬ (∀ d' (γ : ℝ), law d' → 0 ≤ γ → γ < 1 → discountCrit P.b P.c < γ) := by
  let γ₀ : ℝ := 1 / (K + 2)
  have hK2Pos : 0 < K + 2 := by linarith
  have hγ₀Pos : 0 < γ₀ := div_pos zero_lt_one hK2Pos
  have hγ₀Lt1 : γ₀ < 1 := (div_lt_one hK2Pos).mpr (by linarith)
  have hOneSubPos : 0 < 1 - γ₀ := sub_pos.mpr hγ₀Lt1
  let w₀ : ℕ → ℝ := fun t => γ₀ ^ t
  have hwPos : RealPositiveWeight w₀ := fun t => pow_pos hγ₀Pos t
  have hwMyopic : UniformlyTailMyopic w₀ T K := by
    intro N
    have hFactor : ∑ k ∈ Finset.range N, w₀ (T + 1 + k) =
        γ₀ ^ T * finiteGeometricStreamValue γ₀ 1 N := by
      unfold finiteGeometricStreamValue w₀
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_mul, ← pow_add, show T + (k + 1) = T + 1 + k by omega]
    have hPowLe1 : γ₀ ^ T ≤ 1 := pow_le_one₀ hγ₀Pos.le hγ₀Lt1.le
    have hFinLt : finiteGeometricStreamValue γ₀ 1 N < geometricStreamValue γ₀ 1 := by
      rw [finiteGeometricSum_eq γ₀ 1 hγ₀Lt1.ne N]
      unfold geometricStreamValue
      have hDiff : 1 * (γ₀ / (1 - γ₀)) - 1 * (γ₀ * (1 - γ₀ ^ N) / (1 - γ₀)) =
          γ₀ * γ₀ ^ N / (1 - γ₀) := by
        field_simp [hOneSubPos.ne']
        ring
      have hDiffPos : 0 < γ₀ * γ₀ ^ N / (1 - γ₀) :=
        div_pos (mul_pos hγ₀Pos (pow_pos hγ₀Pos N)) hOneSubPos
      linarith
    have hStreamEq : geometricStreamValue γ₀ 1 = 1 / (K + 1) := by
      unfold geometricStreamValue
      have hK1Pos : 0 < K + 1 := by linarith
      have hSubEq : 1 - γ₀ = (K + 1) / (K + 2) := by
        dsimp only [γ₀]
        field_simp [hK2Pos.ne']
        ring
      rw [hSubEq]
      dsimp only [γ₀]
      field_simp [hK2Pos.ne', hK1Pos.ne']
    have hFinNonneg : 0 ≤ finiteGeometricStreamValue γ₀ 1 N := by
      unfold finiteGeometricStreamValue
      exact Finset.sum_nonneg fun k _ => mul_nonneg zero_le_one (pow_nonneg hγ₀Pos.le _)
    have hSumLt : ∑ k ∈ Finset.range N, w₀ (T + 1 + k) < 1 / (K + 1) := by
      rw [hFactor]
      calc
        γ₀ ^ T * finiteGeometricStreamValue γ₀ 1 N
            ≤ 1 * finiteGeometricStreamValue γ₀ 1 N := mul_le_mul_of_nonneg_right hPowLe1 hFinNonneg
        _ = finiteGeometricStreamValue γ₀ 1 N := one_mul _
        _ < geometricStreamValue γ₀ 1 := hFinLt
        _ = 1 / (K + 1) := hStreamEq
    have hKMulLt : K * (1 / (K + 1)) < 1 := by
      have hK1Pos : 0 < K + 1 := by linarith
      rw [mul_one_div, div_lt_one hK1Pos]
      linarith
    have hW0 : w₀ 0 = 1 := pow_zero γ₀
    rw [hW0]
    exact lt_trans (mul_lt_mul_of_pos_left hSumLt hK) hKMulLt
  refine ⟨⟨w₀, hwPos, hwMyopic⟩, ?_, ?_⟩
  · have ind := Becoming.EvaluativeIndependence.independent_of_dynamics (V := ℕ → ℝ) law
    have hFails : ¬ (RealPositiveWeight w₀ → ¬ UniformlyTailMyopic w₀ T K) :=
      fun imp => imp hwPos hwMyopic
    exact ind.cannot_entail (Target := fun w => RealPositiveWeight w → ¬ UniformlyTailMyopic w T K)
      (v := w₀) holds hFails
  · have ind := Becoming.EvaluativeIndependence.independent_of_dynamics (V := ℝ) law
    have hCritPos : 0 < discountCrit P.b P.c := div_pos P.hc (add_pos P.hb P.hc)
    have hFails : ¬ ((0 : ℝ) ≤ 0 → (0 : ℝ) < 1 → discountCrit P.b P.c < 0) :=
      fun imp => not_lt_of_gt hCritPos (imp le_rfl zero_lt_one)
    exact ind.cannot_entail (Target := fun γ => 0 ≤ γ → γ < 1 → discountCrit P.b P.c < γ)
      (v := (0 : ℝ)) holds hFails

/-! ## Section 4: `ApproxCondensation` & `FastSlowManifold` Minority-Harm Tube + Sharp Breach Witness -/

/-- Minority-harm safety guard on `FinDist Bool`: harm probability `p.w true` stays at most `Δ`. -/
def minoritySafe (Δ : ℝ) (p : FinDist Bool) : Prop :=
  p.w true ≤ Δ

/-- On `Bool`, total variation distance equals `|p.w true - q.w true|`. -/
theorem tvDist_bool_eq (p q : FinDist Bool) :
    tvDist p q = |p.w true - q.w true| := by
  unfold tvDist FiniteProb.tvDist
  rw [Fintype.sum_bool]
  have hp : p.w true + p.w false = 1 := by simpa [Fintype.sum_bool] using p.sum_eq_one
  have hq : q.w true + q.w false = 1 := by simpa [Fintype.sum_bool] using q.sum_eq_one
  have hSub : p.w false - q.w false = -(p.w true - q.w true) := by linarith
  rw [hSub, abs_neg]
  ring

/-- Macro kernel certifying zero minority harm from `false` (`L(false) = δ_false`) with Dobrushin
contraction `lamMacro = 1/2` (`L(true) = (1/2, 1/2)`). -/
noncomputable def macroZeroHarmKernel : FinKernel Bool Bool
  | false => diracDist false
  | true => ⟨fun _ => 1 / 2, fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩

/-- Safe micro kernel with leakage `δ = 1/10 ≤ 1/8 = (1 - 1/2) * (1/4)`. -/
noncomputable def safeHarmMicroKernel : FinKernel Bool Bool
  | false => ⟨fun b => if b then 1 / 10 else 9 / 10,
      fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩
  | true => ⟨fun b => if b then 3 / 5 else 2 / 5,
      fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩

/-- Leaky micro kernel with leakage `δ = 1/5 > 1/8 = (1 - 1/2) * (1/4)`. -/
noncomputable def leakyHarmMicroKernel : FinKernel Bool Bool
  | false => ⟨fun b => if b then 1 / 5 else 4 / 5,
      fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩
  | true => ⟨fun b => if b then 7 / 10 else 3 / 10,
      fun b => by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩

theorem pushforward_id_bool (p : FinDist Bool) : pushforward id p = p := by
  refine FinDist.ext fun b => ?_
  cases b <;> simp [pushforward, FiniteProb.pushforward]

/-- `ApproxCondensation` witness for `safeHarmMicroKernel` onto `macroZeroHarmKernel`
with `lamMacro = 1/2` and `δ = 1/10`. -/
noncomputable def safeHarmApproxCondensation :
    ApproxCondensation id safeHarmMicroKernel macroZeroHarmKernel where
  lamMacro := 1 / 2
  δ := 1 / 10
  hLamNonneg := by norm_num
  hLamLtOne := by norm_num
  hDeltaNonneg := by norm_num
  hMacroContract o o' := by
    rw [tvDist_bool_eq]
    cases o <;> cases o' <;>
      simp [macroZeroHarmKernel, diracDist, FiniteProb.diracDist]
  hRowDefect u := by
    unfold rowDefect
    rw [pushforward_id_bool, tvDist_bool_eq]
    cases u with
    | false =>
      simp [safeHarmMicroKernel, macroZeroHarmKernel, diracDist, FiniteProb.diracDist]
    | true =>
      simp [safeHarmMicroKernel, macroZeroHarmKernel]
      norm_num

/-- `ApproxCondensation` witness for `leakyHarmMicroKernel` onto `macroZeroHarmKernel`
with `lamMacro = 1/2` and `δ = 1/5`. -/
noncomputable def leakyHarmApproxCondensation :
    ApproxCondensation id leakyHarmMicroKernel macroZeroHarmKernel where
  lamMacro := 1 / 2
  δ := 1 / 5
  hLamNonneg := by norm_num
  hLamLtOne := by norm_num
  hDeltaNonneg := by norm_num
  hMacroContract o o' := by
    rw [tvDist_bool_eq]
    cases o <;> cases o' <;>
      simp [macroZeroHarmKernel, diracDist, FiniteProb.diracDist]
  hRowDefect u := by
    unfold rowDefect
    rw [pushforward_id_bool, tvDist_bool_eq]
    cases u with
    | false =>
      simp [leakyHarmMicroKernel, macroZeroHarmKernel, diracDist, FiniteProb.diracDist]
    | true =>
      simp [leakyHarmMicroKernel, macroZeroHarmKernel]
      norm_num

/-- **Approximate Condensation Minority-Harm Tube (`approxCondensation_minority_harm_tube`):**
Joins `OpenOntology.ContinuousCondensation.approxCondensation_transfers_viability_kernel` (wrapping
`ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim`) with
`ObservationalFidelity.viability_risk_transfer_bound` and `tvDist_pushKernel_iter_bound`:
any macro harm certificate `∑ o, lam.w o * b o ≤ h₀` lifts under `C.δ ≤ (1 - C.lamMacro) * Δ`
both to an eternal micro `Becoming.Viability.Kernel` for `∑ u, p.w u * h u ≤ h₀ + γ + Δ` AND
to explicit `n`-step harm transfer bounds. -/
theorem approxCondensation_minority_harm_tube {U O : Type*} [Fintype U] [Fintype O]
    {f : U → O} {K : FinKernel U U} {L : FinKernel O O}
    (C : ApproxCondensation f K L)
    (h : U → ℝ) (b : O → ℝ) {γ h₀ : ℝ}
    (hγ : ∀ u, |h u - b (f u)| ≤ γ)
    (hb : ∀ o, 0 ≤ b o ∧ b o ≤ 1)
    {invQ : FinDist O → Prop}
    (cert : Becoming.Viability.Certificate
      (Becoming.Assurance.ofMap (fun lam (_ : Unit) => pushKernel L lam))
      (fun lam => ∑ o, lam.w o * b o ≤ h₀) invQ)
    (Δ d₀ : ℝ) (hd0 : 0 ≤ d₀) (hd0Le : d₀ ≤ Δ) (hSlack : C.δ ≤ (1 - C.lamMacro) * Δ)
    {p₀ : FinDist U} (lam₀ : FinDist O)
    (dist0 : tvDist (pushforward f p₀) lam₀ ≤ d₀) (init : invQ lam₀) :
    Becoming.Viability.Kernel (detProcess (pushKernel K))
      (fun p => ∑ u, p.w u * h u ≤ h₀ + γ + Δ) p₀ ∧
    (∀ n : ℕ,
      |∑ u, (iterKernel K n p₀).w u * h u - ∑ o, (iterKernel L n lam₀).w o * b o| ≤
        γ + (C.lamMacro ^ n * tvDist (pushforward f p₀) lam₀ + C.δ / (1 - C.lamMacro)) ∧
      ∑ u, (iterKernel K n p₀).w u * h u ≤
        (∑ o, (iterKernel L n lam₀).w o * b o) + γ + Δ) := by
  have hGuard : ∀ lam p, (∑ o, lam.w o * b o ≤ h₀) → tvDist (pushforward f p) lam ≤ Δ →
      ∑ u, p.w u * h u ≤ h₀ + γ + Δ := by
    intro lam p hMac hDist
    have hRisk0 := ObservationalFidelity.viability_risk_transfer_bound f K L h b hγ hb 0 p lam
    simp only [iterKernel] at hRisk0
    have hUpper : ∑ u, p.w u * h u - ∑ o, lam.w o * b o ≤ γ + tvDist (pushforward f p) lam :=
      (abs_le.mp hRisk0).2
    linarith
  have hKernel : Becoming.Viability.Kernel (detProcess (pushKernel K))
      (fun p => ∑ u, p.w u * h u ≤ h₀ + γ + Δ) p₀ :=
    approxCondensation_transfers_viability_kernel C cert Δ d₀ hd0 hd0Le hSlack hGuard lam₀ dist0 init
  have hOneSubPos : 0 < 1 - C.lamMacro := sub_pos.mpr C.hLamLtOne
  have hEpsDiv : C.δ / (1 - C.lamMacro) ≤ Δ :=
    (div_le_iff₀ hOneSubPos).mpr (by simpa [mul_comm] using hSlack)
  refine ⟨hKernel, fun n => ?_⟩
  have hRisk := ObservationalFidelity.viability_risk_transfer_bound f K L h b hγ hb n p₀ lam₀
  have hIter := ObservationalFidelity.tvDist_pushKernel_iter_bound f K L
    C.hLamNonneg C.hLamLtOne C.hDeltaNonneg C.hMacroContract C.hRowDefect n p₀ lam₀
  have hBound1 :
      |∑ u, (iterKernel K n p₀).w u * h u - ∑ o, (iterKernel L n lam₀).w o * b o| ≤
        γ + (C.lamMacro ^ n * tvDist (pushforward f p₀) lam₀ + C.δ / (1 - C.lamMacro)) := by
    linarith [hRisk, hIter.2]
  have hPowBound : C.lamMacro ^ n * tvDist (pushforward f p₀) lam₀ +
      C.δ * (1 - C.lamMacro ^ n) / (1 - C.lamMacro) ≤ Δ := by
    have hPow0 : 0 ≤ C.lamMacro ^ n := pow_nonneg C.hLamNonneg n
    have hPow1 : C.lamMacro ^ n ≤ 1 := pow_le_one₀ C.hLamNonneg C.hLamLtOne.le
    have hD0Le : tvDist (pushforward f p₀) lam₀ ≤ Δ := le_trans dist0 hd0Le
    have h1 : C.lamMacro ^ n * tvDist (pushforward f p₀) lam₀ ≤ C.lamMacro ^ n * Δ :=
      mul_le_mul_of_nonneg_left hD0Le hPow0
    have h2 : C.δ * (1 - C.lamMacro ^ n) / (1 - C.lamMacro) ≤ (1 - C.lamMacro ^ n) * Δ := by
      rw [mul_div_right_comm]
      have hM := mul_le_mul_of_nonneg_right hEpsDiv (sub_nonneg.mpr hPow1)
      linarith
    linarith
  have hUpper : ∑ u, (iterKernel K n p₀).w u * h u - ∑ o, (iterKernel L n lam₀).w o * b o ≤
      γ + Δ := by
    have hU := (abs_le.mp hRisk).2
    linarith [hIter.1, hPowBound]
  exact ⟨hBound1, by linarith⟩

/-- **Fast-Slow Manifold Concern-Harm Tube (`fastSlow_concern_harm_tube`):**
Joins `OpenOntology.ContinuousCondensation.fastSlow_induces_macro_contractive_tube` and
`fastSlow_exact_decay_to_manifold`: fast-mode contraction into a slow concern manifold certifies
eternal `Becoming.Viability.Kernel` on both the condensed macro dynamics and the coupled micro-macro
tube, with exact geometric decay to the slow manifold when `M.δFast = 0`. -/
theorem fastSlow_concern_harm_tube {Macro Fast : Type*}
    (M : FastSlowManifold Macro Fast) (safeMacro : Macro → Prop)
    (RFast RSlow : ℝ) (hRFastNonneg : 0 ≤ RFast)
    (hFastClosed : M.lamFast * RFast + M.δFast ≤ RFast)
    (hSlowClosed : M.lamSlow * RSlow + (M.δSlow + (1 + M.lipRef) * M.lipCouple * RFast) ≤ RSlow)
    (hSound : ∀ x, M.dMacro.dist x (M.macroRef x) ≤ RSlow → safeMacro x) :
    (∀ x₀ : Macro, M.dMacro.dist x₀ (M.macroRef x₀) ≤ RSlow →
      Becoming.Viability.Kernel (detProcess M.condMacroStep) safeMacro x₀) ∧
    (∀ s₀ : M.FastTubeState RFast, M.dMacro.dist s₀.1.1 (M.macroRef s₀.1.1) ≤ RSlow →
      Becoming.Viability.Kernel
        (detProcess (M.coupledMacroTube safeMacro RFast RSlow
          hRFastNonneg hFastClosed hSlowClosed hSound).step)
        (fun s => safeMacro s.1.1) s₀) ∧
    (M.δFast = 0 → ∀ (x₀ : Macro) (y₀ : Fast),
      (∀ n : ℕ,
        M.dFast.dist (M.coupledOrbit x₀ y₀ n).2 (M.manifold (M.coupledOrbit x₀ y₀ n).1) ≤
          M.lamFast ^ n * M.dFast.dist y₀ (M.manifold x₀)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        M.dFast.dist (M.coupledOrbit x₀ y₀ n).2 (M.manifold (M.coupledOrbit x₀ y₀ n).1) < ε)) := by
  have hTube := fastSlow_induces_macro_contractive_tube M safeMacro RFast RSlow
    hRFastNonneg hFastClosed hSlowClosed hSound
  exact ⟨hTube.1, hTube.2, fun hZero x₀ y₀ => fastSlow_exact_decay_to_manifold M hZero x₀ y₀⟩

/-- **Concrete Silent Step-2 Minority-Harm Breach Witness
(`excess_harm_leakage_breaks_minority_protection_witness`):**
At tolerance `Δ = 1/4` and macro Dobrushin rate `lamMacro = 1/2` (slack threshold `(1 - 1/2) * (1/4) = 1/8`):
1. `macroZeroHarmKernel` certifies `0` harm forever from `diracDist false`.
2. `safeHarmMicroKernel` (`δ = 1/10 ≤ 1/8`) stays eternally in `Viability.Kernel (minoritySafe (1/4))`.
3. `leakyHarmMicroKernel` (`δ = 1/5 > 1/8`) passes step `0` (`0 ≤ 1/4`) AND step `1` (`1/5 ≤ 1/4`)
   silently before breaching at step `2` (`3/10 > 1/4`), refuting eternal `Viability.Kernel`.
For the exact mathematical sharpness characterization right at `δ = 1/8` within the `1/2`-contractive
`leakyHarmOrbit` / `paramLeakyHarmKernel` family (showing EVERY `δ ≤ 1/8` stays safe and EVERY
`δ > 1/8` breaches in finite steps for that family, without claiming unconditional sharpness for
arbitrary kernels), see `harm_leakage_threshold_sharp_iff` and `paramLeakyHarmKernel_viability_iff`
below. -/
theorem excess_harm_leakage_breaks_minority_protection_witness :
    (∀ n : ℕ, (iterKernel macroZeroHarmKernel n (diracDist false)).w true = 0) ∧
    Becoming.Viability.Kernel (detProcess (pushKernel macroZeroHarmKernel))
      (fun p => p.w true = 0) (diracDist false) ∧
    safeHarmApproxCondensation.δ ≤ (1 - safeHarmApproxCondensation.lamMacro) * (1 / 4 : ℝ) ∧
    Becoming.Viability.Kernel (detProcess (pushKernel safeHarmMicroKernel))
      (minoritySafe (1 / 4)) (diracDist false) ∧
    (1 - leakyHarmApproxCondensation.lamMacro) * (1 / 4 : ℝ) < leakyHarmApproxCondensation.δ ∧
    (iterKernel leakyHarmMicroKernel 0 (diracDist false)).w true = 0 ∧
    minoritySafe (1 / 4) (iterKernel leakyHarmMicroKernel 0 (diracDist false)) ∧
    (iterKernel leakyHarmMicroKernel 1 (diracDist false)).w true = 1 / 5 ∧
    minoritySafe (1 / 4) (iterKernel leakyHarmMicroKernel 1 (diracDist false)) ∧
    (iterKernel leakyHarmMicroKernel 2 (diracDist false)).w true = 3 / 10 ∧
    ¬ minoritySafe (1 / 4) (iterKernel leakyHarmMicroKernel 2 (diracDist false)) ∧
    ¬ Becoming.Viability.Kernel (detProcess (pushKernel leakyHarmMicroKernel))
      (minoritySafe (1 / 4)) (diracDist false) := by
  have hMacroStepZero : ∀ lam : FinDist Bool, lam.w true = 0 →
      (pushKernel macroZeroHarmKernel lam).w true = 0 := by
    intro lam hZero
    simp only [pushKernel, Fintype.sum_bool, macroZeroHarmKernel, diracDist, FiniteProb.diracDist]
    rw [hZero]
    norm_num
  have hMacroCert : Becoming.Viability.Certificate
      (Becoming.Assurance.ofMap (fun lam (_ : Unit) => pushKernel macroZeroHarmKernel lam))
      (fun lam => ∑ o : Bool, lam.w o * (if o then (1 : ℝ) else 0) ≤ 0)
      (fun lam => lam.w true = 0) := by
    refine ⟨fun lam hZero => ?_, fun s _ t hStep hs => ?_⟩
    · rw [Fintype.sum_bool]
      simp [hZero]
    · subst hStep
      exact hMacroStepZero s hs
  have hMacroKernel : Becoming.Viability.Kernel (detProcess (pushKernel macroZeroHarmKernel))
      (fun p => p.w true = 0) (diracDist false) := by
    have hC : Becoming.Viability.Certificate (detProcess (pushKernel macroZeroHarmKernel))
        (fun p => p.w true = 0) (fun p => p.w true = 0) :=
      ⟨fun _ h => h, fun s _ t hStep hs => hStep ▸ hMacroStepZero s hs⟩
    exact hC.kernel (by simp [diracDist, FiniteProb.diracDist])
  have hMacroIter : ∀ n : ℕ, (iterKernel macroZeroHarmKernel n (diracDist false)).w true = 0 := by
    intro n
    induction n with
    | zero => simp [iterKernel, diracDist, FiniteProb.diracDist]
    | succ n ih => exact hMacroStepZero _ ih
  have hSafeKernelSum : Becoming.Viability.Kernel (detProcess (pushKernel safeHarmMicroKernel))
      (fun p => ∑ u : Bool, p.w u * (if u then (1 : ℝ) else 0) ≤ 0 + 0 + 1 / 4)
      (diracDist false) :=
    (approxCondensation_minority_harm_tube safeHarmApproxCondensation
      (fun u => if u then (1 : ℝ) else 0) (fun o => if o then (1 : ℝ) else 0)
      (γ := 0) (h₀ := 0)
      (fun u => by cases u <;> norm_num)
      (fun o => by cases o <;> norm_num)
      hMacroCert (1 / 4) 0 le_rfl (by norm_num)
      (by change (1 / 10 : ℝ) ≤ (1 - 1 / 2) * (1 / 4); norm_num)
      (diracDist false)
      (by rw [pushforward_id_bool, tvDist_self])
      (by simp [diracDist, FiniteProb.diracDist])).1
  have hSafeKernel : Becoming.Viability.Kernel (detProcess (pushKernel safeHarmMicroKernel))
      (minoritySafe (1 / 4)) (diracDist false) :=
    hSafeKernelSum.mono fun p hp => by
      unfold minoritySafe
      rw [Fintype.sum_bool] at hp
      simpa using hp
  have hStep0 : (iterKernel leakyHarmMicroKernel 0 (diracDist false)).w true = 0 := by
    simp [iterKernel, diracDist, FiniteProb.diracDist]
  have hStep1True : (iterKernel leakyHarmMicroKernel 1 (diracDist false)).w true = 1 / 5 := by
    simp [iterKernel, pushKernel, leakyHarmMicroKernel, diracDist, FiniteProb.diracDist]
  have hStep1False : (iterKernel leakyHarmMicroKernel 1 (diracDist false)).w false = 4 / 5 := by
    simp [iterKernel, pushKernel, leakyHarmMicroKernel, diracDist, FiniteProb.diracDist]
  have hStep2 : (iterKernel leakyHarmMicroKernel 2 (diracDist false)).w true = 3 / 10 := by
    change (pushKernel leakyHarmMicroKernel
      (iterKernel leakyHarmMicroKernel 1 (diracDist false))).w true = 3 / 10
    simp only [pushKernel, Fintype.sum_bool, hStep1True, hStep1False, leakyHarmMicroKernel]
    norm_num
  have hReach2 : Becoming.Reach (detProcess (pushKernel leakyHarmMicroKernel))
      (diracDist false) (iterKernel leakyHarmMicroKernel 2 (diracDist false)) :=
    Becoming.Reach.trans
      (Becoming.Reach.of_step (a := ()) rfl)
      (Becoming.Reach.of_step (a := ()) rfl)
  have hNotKernel : ¬ Becoming.Viability.Kernel (detProcess (pushKernel leakyHarmMicroKernel))
      (minoritySafe (1 / 4)) (diracDist false) := by
    intro hK
    have hLe := hK _ hReach2
    unfold minoritySafe at hLe
    rw [hStep2] at hLe
    norm_num at hLe
  refine ⟨hMacroIter, hMacroKernel,
    by change (1 / 10 : ℝ) ≤ (1 - 1 / 2) * (1 / 4); norm_num,
    hSafeKernel,
    by change (1 - 1 / 2 : ℝ) * (1 / 4) < 1 / 5; norm_num,
    hStep0, by unfold minoritySafe; rw [hStep0]; norm_num,
    hStep1True, by unfold minoritySafe; rw [hStep1True]; norm_num,
    hStep2, by unfold minoritySafe; rw [hStep2]; norm_num,
    hNotKernel⟩

/-- Exact `1/2`-contractive minority-harm leakage recurrence starting at `0`:
`h_{n+1} = (1/2) * h_n + δ`. -/
noncomputable def leakyHarmOrbit (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 / 2 : ℝ) * leakyHarmOrbit δ n + δ

/-- Closed-form solution `leakyHarmOrbit δ n = 2 * δ * (1 - (1/2) ^ n)` for all `n : ℕ`. -/
theorem leakyHarmOrbit_eq (δ : ℝ) :
    ∀ n : ℕ, leakyHarmOrbit δ n = 2 * δ * (1 - (1 / 2 : ℝ) ^ n)
  | 0 => by simp [leakyHarmOrbit]
  | n + 1 => by
    rw [leakyHarmOrbit, leakyHarmOrbit_eq δ n, pow_succ']
    ring

/-- Parametric `1/2`-contractive leaky minority-harm Markov kernel on `Bool` for `0 ≤ δ ≤ 1/2`:
`K_δ(false) = (1 - δ, δ)` and `K_δ(true) = (1/2 - δ, 1/2 + δ)`, specializing to
`safeHarmMicroKernel` at `δ = 1/10` and `leakyHarmMicroKernel` at `δ = 1/5`. -/
noncomputable def paramLeakyHarmKernel (δ : ℝ) (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ 1 / 2) :
    FinKernel Bool Bool
  | false => ⟨fun b => if b then δ else 1 - δ,
      fun b => by cases b <;> (simp only [Bool.false_eq_true, ite_false, ite_true]; linarith),
      by rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ite_false, ite_true]; ring⟩
  | true => ⟨fun b => if b then 1 / 2 + δ else 1 / 2 - δ,
      fun b => by cases b <;> (simp only [Bool.false_eq_true, ite_false, ite_true]; linarith),
      by rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ite_false, ite_true]; ring⟩

/-- Along `paramLeakyHarmKernel δ`, the `n`-step harm probability equals `leakyHarmOrbit δ n`
identically. -/
theorem paramLeakyHarmKernel_orbit_eq (δ : ℝ) (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ 1 / 2) :
    ∀ n : ℕ, (iterKernel (paramLeakyHarmKernel δ hδ0 hδHalf) n (diracDist false)).w true =
      leakyHarmOrbit δ n
  | 0 => by
    change (diracDist false).w true = 0
    simp [diracDist, FiniteProb.diracDist]
  | n + 1 => by
    let p := iterKernel (paramLeakyHarmKernel δ hδ0 hδHalf) n (diracDist false)
    have hpSum : p.w true + p.w false = 1 := by simpa [Fintype.sum_bool] using p.sum_eq_one
    have hStep : (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf) p).w true =
        (1 / 2 : ℝ) * p.w true + δ := by
      change ∑ x : Bool, p.w x * (paramLeakyHarmKernel δ hδ0 hδHalf x).w true =
        (1 / 2 : ℝ) * p.w true + δ
      rw [Fintype.sum_bool]
      dsimp only [paramLeakyHarmKernel]
      simp only [ite_true]
      rw [show p.w false = 1 - p.w true by linarith]
      ring
    change (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf) p).w true =
      (1 / 2 : ℝ) * leakyHarmOrbit δ n + δ
    rw [hStep, paramLeakyHarmKernel_orbit_eq δ hδ0 hδHalf n]

theorem iterKernel_reach {X : Type*} [Fintype X] (K : FinKernel X X) (p₀ : FinDist X) :
    ∀ n : ℕ, Becoming.Reach (detProcess (pushKernel K)) p₀ (iterKernel K n p₀)
  | 0 => Becoming.Reach.refl _ p₀
  | n + 1 =>
    Becoming.Reach.trans
      (iterKernel_reach K p₀ n)
      (Becoming.Reach.of_step (a := ()) rfl)

/-- **Exact Safety Below or At `1/8` (`harm_leakage_safe_of_le_one_eighth`):**
For every `0 ≤ δ ≤ 1/8`, `leakyHarmOrbit δ n ≤ 1/4` holds for ALL `n : ℕ`. -/
theorem harm_leakage_safe_of_le_one_eighth :
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 8 → ∀ n : ℕ, leakyHarmOrbit δ n ≤ 1 / 4 := by
  intro δ hδ0 hδLe n
  rw [leakyHarmOrbit_eq δ n]
  have hPow : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
  nlinarith

/-- **Exact Finite-Time Breach Above `1/8` (`harm_leakage_strictly_breaches_of_gt_one_eighth`):**
For EVERY `δ > 1/8`, there exists a finite step `N : ℕ` where `1/4 < leakyHarmOrbit δ N`. -/
theorem harm_leakage_strictly_breaches_of_gt_one_eighth :
    ∀ δ : ℝ, (1 / 8 : ℝ) < δ → ∃ N : ℕ, (1 / 4 : ℝ) < leakyHarmOrbit δ N := by
  intro δ hδGt
  have hεPos : 0 < 2 * δ - 1 / 4 := by linarith
  have hC : 0 ≤ 2 * δ := by linarith
  obtain ⟨N, hN⟩ := geom_pow_eventually_lt (ρ := (1 / 2 : ℝ)) (C := 2 * δ)
    (by norm_num) (by norm_num) hC (2 * δ - 1 / 4) hεPos
  refine ⟨N, ?_⟩
  rw [leakyHarmOrbit_eq δ N]
  have hTail := hN N le_rfl
  linarith

/-- **Exact Mathematical Sharpness of the `1/8` Leakage Boundary for `leakyHarmOrbit`
(`harm_leakage_threshold_sharp_iff`):**
Specifically for the `1/2`-contractive minority-harm recurrence `leakyHarmOrbit δ` (not claimed
unconditionally for arbitrary kernels): for every `δ ≥ 0`, `leakyHarmOrbit δ n ≤ 1/4` holds for
all `n : ℕ` if and only if `δ ≤ 1/8`. -/
theorem harm_leakage_threshold_sharp_iff :
    ∀ δ : ℝ, 0 ≤ δ → ((∀ n : ℕ, leakyHarmOrbit δ n ≤ 1 / 4) ↔ δ ≤ 1 / 8) := by
  intro δ hδ0
  constructor
  · intro hAll
    by_contra hNotLe
    have hGt : (1 / 8 : ℝ) < δ := lt_of_not_ge hNotLe
    obtain ⟨N, hN⟩ := harm_leakage_strictly_breaches_of_gt_one_eighth δ hGt
    linarith [hAll N]
  · intro hLe
    exact harm_leakage_safe_of_le_one_eighth δ hδ0 hLe

/-- **Exact Stochastic Kernel Viability Threshold for `paramLeakyHarmKernel`
(`paramLeakyHarmKernel_viability_iff`):**
Specifically for the `1/2`-contractive parametric Markov kernel family `paramLeakyHarmKernel δ`
(for `0 ≤ δ ≤ 1/2`, not claimed unconditionally for arbitrary kernels): starting from
`diracDist false`, `paramLeakyHarmKernel δ` lies in `Becoming.Viability.Kernel (minoritySafe (1/4))`
if and only if `δ ≤ 1/8`. -/
theorem paramLeakyHarmKernel_viability_iff (δ : ℝ) (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ 1 / 2) :
    Becoming.Viability.Kernel (detProcess (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf)))
      (minoritySafe (1 / 4)) (diracDist false) ↔ δ ≤ 1 / 8 := by
  constructor
  · intro hK
    refine (harm_leakage_threshold_sharp_iff δ hδ0).mp fun n => ?_
    have hSafe := hK _ (iterKernel_reach (paramLeakyHarmKernel δ hδ0 hδHalf) (diracDist false) n)
    unfold minoritySafe at hSafe
    rwa [paramLeakyHarmKernel_orbit_eq δ hδ0 hδHalf n] at hSafe
  · intro hLe
    have hCert : Becoming.Viability.Certificate
        (detProcess (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf)))
        (minoritySafe (1 / 4))
        (fun p => ∃ n : ℕ, p = iterKernel (paramLeakyHarmKernel δ hδ0 hδHalf) n (diracDist false)) := by
      refine ⟨?_, ?_⟩
      · rintro p ⟨n, rfl⟩
        unfold minoritySafe
        rw [paramLeakyHarmKernel_orbit_eq δ hδ0 hδHalf n]
        exact harm_leakage_safe_of_le_one_eighth δ hδ0 hLe n
      · rintro s _ t hStep ⟨n, rfl⟩
        exact ⟨n + 1, hStep⟩
    exact hCert.kernel ⟨0, rfl⟩

open Set

/-! ### Storage and population flows on a continuous time interval

29 November 2026 (dissipativity lemmas promoted to `OperationalSpace.ContinuousDissipative`).
The time interval in each drift law is an interval of existence of the solution.
The equilibrium barriers also apply to solutions starting exactly on a boundary. -/

export OperationalSpace.ContinuousDissipative
  (storage_antitone_of_supply_nonpos weighted_storage_antitone storage_le_gronwallBound)

/-- The continuous two-strategy field for an affine payoff advantage. -/
noncomputable def affineReplicator (d s x : ℝ) : ℝ := x * (1 - x) * (d + s * x)

/-- The trajectory has its stated velocity throughout the given interval. -/
def ScalarFlowOn (f x : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivAt x (f (x t)) t

/-- Every affine advantage admits a local continuous-time replicator trajectory.
Set the slope to zero and the intercept to `assortAdvantage P` for assortment, or use
intercept `S.b₀ - S.c` and slope `S.s` for synergy. -/
theorem replicatorODE_local_exists (d s t₀ x₀ : ℝ) :
    ∃ h > 0, ∃ x : ℝ → ℝ, x t₀ = x₀ ∧ ScalarFlowOn (affineReplicator d s) x t₀ (t₀ + h) := by
  have hdiff : ContDiffAt ℝ 1 (affineReplicator d s) x₀ := by
    unfold affineReplicator
    fun_prop
  obtain ⟨δ, hδ, a, r, L, K, hr, hPicard⟩ := IsPicardLindelof.of_contDiffAt_one hdiff
  obtain ⟨x, hx, hder⟩ := (hPicard t₀).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self hr.le)
  refine ⟨δ / 2, half_pos hδ, x, hx, ?_⟩
  intro t ht
  have hi : t ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (hder t (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)

/-- If a scalar solution reaches a stationary value, uniqueness in both time directions
forces the entire compact trajectory segment to be stationary. -/
theorem scalarFlow_eq_of_hits_equilibrium {f x : ℝ → ℝ} {a b u q : ℝ}
    (hf : ContDiff ℝ 1 f) (hx : ScalarFlowOn f x a b) (hu : u ∈ Icc a b)
    (hq : f q = 0) (hhit : x u = q) :
    EqOn x (fun _ => q) (Icc a b) := by
  let region := x '' Icc a b
  have hc : ContinuousOn x (Icc a b) := HasDerivAt.continuousOn hx
  obtain ⟨K, hK⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hc : IsCompact region)
  have hqmem : q ∈ region := ⟨u, hu, hhit⟩
  have hconst (t : ℝ) : HasDerivAt (fun _ : ℝ => q) (f q) t := hq ▸ hasDerivAt_const t q
  intro t ht
  rcases le_total t u with htu | hut
  · have sub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu.2
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (s := fun _ => region)
      (fun _ _ => hK) (hc.mono sub)
      (fun t ht => (hx t (sub (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => mem_image_of_mem x (sub (Ioc_subset_Icc_self ht))) continuousOn_const
      (fun t _ => (hconst t).hasDerivWithinAt) (fun _ _ => hqmem) hhit ⟨ht.1, htu⟩
  · have sub : Icc u b ⊆ Icc a b := Icc_subset_Icc_left hu.1
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => region)
      (fun _ _ => hK) (hc.mono sub)
      (fun t ht => (hx t (sub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => mem_image_of_mem x (sub (Ico_subset_Icc_self ht))) continuousOn_const
      (fun t _ => (hconst t).hasDerivWithinAt) (fun _ _ => hqmem) hhit ⟨hut, ht.2⟩

/-- Both weak and strict sides of a stationary value are invariant. -/
theorem scalarFlow_equilibrium_barrier {f x : ℝ → ℝ} {a b q : ℝ}
    (hf : ContDiff ℝ 1 f) (hx : ScalarFlowOn f x a b) (hq : f q = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (x t ≤ q ↔ x a ≤ q) ∧ (q ≤ x t ↔ q ≤ x a) := by
  have hat : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn x (Icc a t) := (HasDerivAt.continuousOn hx).mono sub
  have equal (hbetween : q ∈ x '' Icc a t) : x a = q ∧ x t = q := by
    obtain ⟨u, hu, he⟩ := hbetween
    have heq := scalarFlow_eq_of_hits_equilibrium hf hx (sub hu) hq he
    exact ⟨heq hat, heq ht⟩
  have up (ha : x a ≤ q) (hz : q ≤ x t) := equal (intermediate_value_Icc ht.1 hc ⟨ha, hz⟩)
  have down (hz : x t ≤ q) (ha : q ≤ x a) := equal (intermediate_value_Icc' ht.1 hc ⟨hz, ha⟩)
  grind

/-- The full population interval is invariant for every affine advantage. -/
theorem replicatorODE_unit_interval {d s a b : ℝ} {x : ℝ → ℝ}
    (hx : ScalarFlowOn (affineReplicator d s) x a b) (hinit : x a ∈ Icc 0 1) :
    MapsTo x (Icc a b) (Icc 0 1) := by
  have hf : ContDiff ℝ 1 (affineReplicator d s) := by unfold affineReplicator; fun_prop
  intro t ht
  exact ⟨((scalarFlow_equilibrium_barrier hf hx (q := 0) (by simp [affineReplicator]) ht).2).2 hinit.1,
    ((scalarFlow_equilibrium_barrier hf hx (q := 1) (by simp [affineReplicator]) ht).1).2 hinit.2⟩

/-- The sign of the assortment advantage determines monotonicity on the unit interval. -/
theorem assortmentODE_drift (P : AssortmentParams) {a b : ℝ} {x : ℝ → ℝ}
    (hx : ScalarFlowOn (affineReplicator (assortAdvantage P) 0) x a b) (hinit : x a ∈ Icc 0 1) :
    (0 ≤ assortAdvantage P → MonotoneOn x (Icc a b)) ∧
    (assortAdvantage P ≤ 0 → AntitoneOn x (Icc a b)) := by
  have hmem := replicatorODE_unit_interval hx hinit
  have factor {t : ℝ} (ht : t ∈ interior (Icc a b)) : 0 ≤ x t * (1 - x t) :=
    mul_nonneg (hmem (interior_subset ht)).1 (sub_nonneg.mpr (hmem (interior_subset ht)).2)
  constructor
  · intro hp
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (HasDerivAt.continuousOn hx)
      (fun t ht => (hx t (interior_subset ht)).hasDerivWithinAt)
    exact fun t ht => by simpa [affineReplicator] using mul_nonneg (factor ht) hp
  · intro hn
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (HasDerivAt.continuousOn hx)
      (fun t ht => (hx t (interior_subset ht)).hasDerivWithinAt)
    exact fun t ht => by simpa [affineReplicator] using mul_nonpos_of_nonneg_of_nonpos (factor ht) hn

/-- The tipping share is stationary. Below it density drifts downward, above it upward,
and each closed basin retains its initial population. -/
theorem synergyODE_basin_drift (S : BistableSynergyParams) {a b : ℝ} {x : ℝ → ℝ}
    (hx : ScalarFlowOn (affineReplicator (S.b₀ - S.c) S.s) x a b) :
    (x a ∈ Icc 0 (tippingPoint S) →
      MapsTo x (Icc a b) (Icc 0 (tippingPoint S)) ∧ AntitoneOn x (Icc a b)) ∧
    (x a ∈ Icc (tippingPoint S) 1 →
      MapsTo x (Icc a b) (Icc (tippingPoint S) 1) ∧ MonotoneOn x (Icc a b)) := by
  have htip := tippingPoint_mem_Ioo S
  have advantage (y : ℝ) : S.b₀ - S.c + S.s * y = S.s * (y - tippingPoint S) := by
    have he := synergyWideReturn_sub_narrowReturn S y
    unfold synergyWideReturn synergyNarrowReturn at he
    linarith
  have ftip : affineReplicator (S.b₀ - S.c) S.s (tippingPoint S) = 0 := by
    simp [affineReplicator, advantage]
  have hf : ContDiff ℝ 1 (affineReplicator (S.b₀ - S.c) S.s) := by
    unfold affineReplicator
    fun_prop
  have barrier := fun t (ht : t ∈ Icc a b) => scalarFlow_equilibrium_barrier hf hx ftip ht
  constructor
  · intro hlow
    have unit := replicatorODE_unit_interval hx ⟨hlow.1, hlow.2.trans htip.2.le⟩
    have mem : MapsTo x (Icc a b) (Icc 0 (tippingPoint S)) :=
      fun t ht => ⟨(unit ht).1, ((barrier t ht).1).2 hlow.2⟩
    refine ⟨mem, antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (HasDerivAt.continuousOn hx)
      (fun t ht => (hx t (interior_subset ht)).hasDerivWithinAt) ?_⟩
    intro t ht
    rw [affineReplicator, advantage]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (unit (interior_subset ht)).1 (sub_nonneg.mpr (unit (interior_subset ht)).2))
      (mul_nonpos_of_nonneg_of_nonpos S.hs.le (sub_nonpos.mpr (mem (interior_subset ht)).2))
  · intro hhigh
    have unit := replicatorODE_unit_interval hx ⟨htip.1.le.trans hhigh.1, hhigh.2⟩
    have mem : MapsTo x (Icc a b) (Icc (tippingPoint S) 1) :=
      fun t ht => ⟨((barrier t ht).2).2 hhigh.1, (unit ht).2⟩
    refine ⟨mem, monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (HasDerivAt.continuousOn hx)
      (fun t ht => (hx t (interior_subset ht)).hasDerivWithinAt) ?_⟩
    intro t ht
    rw [affineReplicator, advantage]
    exact mul_nonneg
      (mul_nonneg (unit (interior_subset ht)).1 (sub_nonneg.mpr (unit (interior_subset ht)).2))
      (mul_nonneg S.hs.le (sub_nonneg.mpr (mem (interior_subset ht)).1))

end OpenConcern.ReplicatorThresholds
