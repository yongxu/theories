import ResourceSpectrum.AsymptoticSpectrum
import OperationalSpace.Base
import OperationalSpace.RealScale
import OperationalSpace.WillemsDissipative
import Becoming.Kernel.DissipativeOpen
import Becoming.Viability
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Multi-Party Shared-Observation Geometry (`ResourceSpectrum.SharedObservationGeometry`)

Formalizes shared-observation rate geometry joined to `ResourceSpectrum.AsymptoticSpectrum`:

1. **Semiring-to-Rate Join (`SpectralLabelSystem` & `spectral_diag_log_scaling`):**
   Every `SpectralLabelSystem R U` over a `ResourceOrder R` and every `Φ : SpectralPoint R`
   satisfies the non-trivial multiplicative-alphabet log-scaling law
   `Real.logb 2 (Φ.eval (sys.diag A q)) = Real.logb 2 (Φ.eval (sys.diag A 2)) * Real.logb 2 q`
   (proved by sandwiching `q ^ m` between powers of `2` and passing `m → ∞`) and induces a
   `SharedLabelSystem U` (`toSharedLabelSystem`) placing `wireDistinguishability` inside
   `OperationalSpace.Distinguishability` and `Becoming.Viability.QuasiDist`.
2. **Eq. (2.1) Steiner Gluing-Tree Sandwich & Submodularity (Proposition 5.2):**
   `GluingTree`, `diam_le_sharedDraw`, `sharedDraw_le_gluingTree`, `HasCopyingBound`,
   `sharedDraw_submodular_of_copying` (deriving intersecting submodularity from the supplied
   copying premise `HasCopyingBound`), and the unconditional concrete witness `cutLabelSystem`.
3. **Euclidean Projection Width (`projWidth`) vs. Behrend Upper Bound:**
   - `projWidth` satisfies the **exact** 3-point half-perimeter identity
     `projWidth {a, b, c} = (d(a,b) + d(b,c) + d(a,c)) / 2` (`projWidth_triple_eq_half_perimeter`)
     and the Zero-Marginal-Cost Interior Observer Theorem (`projWidth_insert_convexComb_eq`).
   - Behrend 3-AP coding: `hasThreeAPTriangleBound_of_semiring` takes `HasSemiringThreeAPRestriction`
     as a supplied premise (`threeAP_triangle_local_bijection` separately proves the finite
     combinatorial bijection, not a concrete tensor restriction, and `treeExpLabelSystem_not_threeAPRestriction`
     shows `HasSemiringThreeAPRestriction` is independent of `SpectralLabelSystem`), yielding
     `HasThreeAPTriangleBound` via `spectral_diag_log_scaling` and the **upper bound**
     `sharedDraw {a, b, c} ≤ (wire a b + wire b c + wire a c) / 2`
     (`sharedDraw_triple_le_half_perimeter`, via `Behrend.roth_lower_bound`). As witnessed by the
     concrete Euclidean-diameter counterexample `euclidDiamLabelSystem` (which satisfies
     `SharedLabelSystem`, matches `euclidDist` on every pair, and satisfies
     `HasThreeAPTriangleBound`, yet achieves `sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃} = 1 < 3/2`),
     `SharedLabelSystem` + `HasThreeAPTriangleBound` alone gives an upper bound `≤ P / 2` and does
     not force equality `= P / 2`.
4. **Classical Steiner (`√3`) vs. Conditional Coded Upper Bound (`≤ 3/2`) Separation & Viability Window:**
   `equilateral_steiner_ge_sqrt_three`, `equilateral_steiner_attained`,
   `coded_vs_steiner_strict_separation`, and `coded_viable_where_steiner_breaches_floor`.
-/

namespace ResourceSpectrum.SharedObservationGeometry

open ResourceSpectrum.AsymptoticSpectrum

universe u v

/-! ## 1. Shared-Observation Label Systems, Semiring Join & Metric Join -/

/-- Axiomatic shared-observation rate system over a label/observer type `U`.
`sharedDraw A` is the asymptotic shared-observation rate `δ(A)` required to correlate the
observers in `A`. -/
structure SharedLabelSystem (U : Type*) [DecidableEq U] where
  sharedDraw : Finset U → ℝ
  empty_zero : sharedDraw ∅ = 0
  singleton_zero : ∀ u : U, sharedDraw {u} = 0
  mono : ∀ {A B : Finset U}, A ⊆ B → sharedDraw A ≤ sharedDraw B
  gluing : ∀ {A B : Finset U}, (A ∩ B).Nonempty →
    sharedDraw (A ∪ B) ≤ sharedDraw A + sharedDraw B

/-- Pairwise shared-observation wire between two observers `u` and `v`. -/
def SharedLabelSystem.wire {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) (u v : U) : ℝ :=
  S.sharedDraw {u, v}

/-- Shared-observation draw rate `δ(A)`. -/
def sharedDraw {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) (A : Finset U) : ℝ :=
  S.sharedDraw A

/-- Resource-semiring diagonal label system `∆_A(q)` valued in a `ResourceOrder R`.
Models finite-alphabet correlated label resources `diag A q` before passing to asymptotic
log-rates via a `SpectralPoint R`. -/
structure SpectralLabelSystem {α : Type u} (R : ResourceOrder α)
    (U : Type v) [DecidableEq U] where
  diag : Finset U → ℕ → α
  diag_singleton_le : ∀ (u : U) {q : ℕ}, 1 ≤ q → R.le (diag {u} q) R.one
  diag_one_le : ∀ {A : Finset U} {q : ℕ}, A.Nonempty → 1 ≤ q → R.le R.one (diag A q)
  diag_one_le_one : ∀ {A : Finset U}, A.Nonempty → R.le (diag A 1) R.one
  diag_mul_alphabet : ∀ {A : Finset U} {q₁ q₂ : ℕ}, A.Nonempty → 1 ≤ q₁ → 1 ≤ q₂ →
    R.le (diag A (q₁ * q₂)) (R.mul (diag A q₁) (diag A q₂)) ∧
      R.le (R.mul (diag A q₁) (diag A q₂)) (diag A (q₁ * q₂))
  diag_mono_alphabet : ∀ {A : Finset U} {q₁ q₂ : ℕ}, A.Nonempty → 1 ≤ q₁ → q₁ ≤ q₂ →
    R.le (diag A q₁) (diag A q₂)
  diag_mono_sites : ∀ {A B : Finset U} {q : ℕ}, A.Nonempty → A ⊆ B → 1 ≤ q →
    R.le (diag A q) (diag B q)
  diag_glue : ∀ {A B : Finset U} {q : ℕ}, (A ∩ B).Nonempty → 1 ≤ q →
    R.le (diag (A ∪ B) q) (R.mul (diag A q) (diag B q))

theorem SpectralLabelSystem.eval_diag_pow {α : Type u} {R : ResourceOrder α}
    {U : Type v} [DecidableEq U] (sys : SpectralLabelSystem R U)
    (Φ : SpectralPoint R) {A : Finset U} (hA : A.Nonempty) {b : ℕ} (hb : 1 ≤ b) :
    ∀ m : ℕ, Φ.eval (sys.diag A (b ^ m)) = (Φ.eval (sys.diag A b)) ^ m
  | 0 => by
    rw [pow_zero, pow_zero]
    exact le_antisymm (by simpa [Φ.map_one] using Φ.mono (sys.diag_one_le_one hA))
      (by simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hA le_rfl))
  | m + 1 => by
    have hPowGe : 1 ≤ b ^ m := Nat.one_le_pow m b hb
    have hMul := sys.diag_mul_alphabet hA hPowGe hb
    have hEq : Φ.eval (sys.diag A (b ^ m * b)) =
        Φ.eval (R.mul (sys.diag A (b ^ m)) (sys.diag A b)) :=
      le_antisymm (Φ.mono hMul.1) (Φ.mono hMul.2)
    rw [pow_succ, hEq, Φ.map_mul, sys.eval_diag_pow Φ hA hb m, pow_succ]

/-- **Spectral Diagonal Log-Scaling Theorem (`spectral_diag_log_scaling`):**
for any `SpectralLabelSystem R U`, `Φ : SpectralPoint R`, nonempty site set `A`, and alphabet
size `q ≥ 1`, `log₂ (Φ (diag A q)) = log₂ (Φ (diag A 2)) * log₂ q`. -/
theorem spectral_diag_log_scaling {α : Type u} {R : ResourceOrder α}
    {U : Type v} [DecidableEq U] (sys : SpectralLabelSystem R U)
    (Φ : SpectralPoint R) {A : Finset U} (hA : A.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    Real.logb 2 (Φ.eval (sys.diag A q)) =
      Real.logb 2 (Φ.eval (sys.diag A 2)) * Real.logb 2 (q : ℝ) := by
  rcases eq_or_lt_of_le hq with rfl | hqGt1
  · have h1 : Φ.eval (sys.diag A 1) = 1 :=
      le_antisymm (by simpa [Φ.map_one] using Φ.mono (sys.diag_one_le_one hA))
        (by simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hA le_rfl))
    simp [h1]
  · have h2Pos : (1 : ℝ) < 2 := by norm_num
    have hLog2Pos : 0 < Real.log 2 := Real.log_pos h2Pos
    have hEval2Ge : 1 ≤ Φ.eval (sys.diag A 2) := by
      simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hA (by omega))
    have hEvalQGe : 1 ≤ Φ.eval (sys.diag A q) := by
      simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hA hq)
    have hEval2Pos : 0 < Φ.eval (sys.diag A 2) := lt_of_lt_of_le one_pos hEval2Ge
    have hEvalQPos : 0 < Φ.eval (sys.diag A q) := lt_of_lt_of_le one_pos hEvalQGe
    let L2 : ℝ := Real.logb 2 (Φ.eval (sys.diag A 2))
    let Lq : ℝ := Real.logb 2 (Φ.eval (sys.diag A q))
    let B : ℝ := Real.logb 2 (q : ℝ)
    have hL2Nonneg : 0 ≤ L2 := Real.logb_nonneg h2Pos hEval2Ge
    have hQGt1R : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqGt1
    have hBPos : 0 < B := Real.logb_pos h2Pos hQGt1R
    have hErrBound : ∀ m : ℕ, 1 ≤ m → |Lq - L2 * B| ≤ L2 / (m : ℝ) := by
      intro m hm
      have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      let k : ℕ := Nat.floor ((m : ℝ) * B)
      have hmBNonneg : 0 ≤ (m : ℝ) * B := mul_nonneg hmPos.le hBPos.le
      have hkLe : (k : ℝ) ≤ (m : ℝ) * B := Nat.floor_le hmBNonneg
      have hLtK1 : (m : ℝ) * B < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2Pow : ∀ r : ℕ, ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ (r : ℝ) := fun r => by
        rw [Real.rpow_natCast]; norm_cast
      have hQPow : ((q ^ m : ℕ) : ℝ) = (2 : ℝ) ^ ((m : ℝ) * B) := by
        have hPow : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ (m : ℝ) := by
          rw [Real.rpow_natCast]; norm_cast
        have h2LogB : (2 : ℝ) ^ B = (q : ℝ) :=
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
        rw [hPow, mul_comm (m : ℝ) B, Real.rpow_mul (by norm_num), h2LogB, Real.rpow_natCast]
      have hNatLow : 2 ^ k ≤ q ^ m := by
        have hR : ((2 ^ k : ℕ) : ℝ) ≤ ((q ^ m : ℕ) : ℝ) := by
          rw [h2Pow k, hQPow]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hkLe
        exact_mod_cast hR
      have hNatHigh : q ^ m ≤ 2 ^ (k + 1) := by
        have hR : ((q ^ m : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
          rw [hQPow, h2Pow (k + 1), Nat.cast_add, Nat.cast_one]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hLtK1.le
        exact_mod_cast hR
      have hEvalLow : (Φ.eval (sys.diag A 2)) ^ k ≤ (Φ.eval (sys.diag A q)) ^ m := by
        rw [← sys.eval_diag_pow Φ hA (by omega) k, ← sys.eval_diag_pow Φ hA hq m]
        exact Φ.mono (sys.diag_mono_alphabet hA (Nat.one_le_pow k 2 (by omega)) hNatLow)
      have hEvalHigh : (Φ.eval (sys.diag A q)) ^ m ≤ (Φ.eval (sys.diag A 2)) ^ (k + 1) := by
        rw [← sys.eval_diag_pow Φ hA hq m, ← sys.eval_diag_pow Φ hA (by omega) (k + 1)]
        exact Φ.mono (sys.diag_mono_alphabet hA (Nat.one_le_pow m q hq) hNatHigh)
      have hLogLow : (k : ℝ) * L2 ≤ (m : ℝ) * Lq := by
        have h1 := Real.log_le_log (pow_pos hEval2Pos k) hEvalLow
        rw [Real.log_pow, Real.log_pow] at h1
        have h2 := div_le_div_of_nonneg_right h1 hLog2Pos.le
        simpa [L2, Lq, Real.logb, mul_div_assoc] using h2
      have hLogHigh : (m : ℝ) * Lq ≤ ((k : ℝ) + 1) * L2 := by
        have h1 := Real.log_le_log (pow_pos hEvalQPos m) hEvalHigh
        rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
        have h2 := div_le_div_of_nonneg_right h1 hLog2Pos.le
        simpa [L2, Lq, Real.logb, mul_div_assoc] using h2
      have hLowM : ((m : ℝ) * B - 1) * L2 ≤ (m : ℝ) * Lq := by
        have hKL : ((m : ℝ) * B - 1) * L2 ≤ (k : ℝ) * L2 :=
          mul_le_mul_of_nonneg_right (by linarith) hL2Nonneg
        exact hKL.trans hLogLow
      have hHighM : (m : ℝ) * Lq ≤ ((m : ℝ) * B + 1) * L2 := by
        have hKL : ((k : ℝ) + 1) * L2 ≤ ((m : ℝ) * B + 1) * L2 :=
          mul_le_mul_of_nonneg_right (by linarith) hL2Nonneg
        exact hLogHigh.trans hKL
      have hDivLow : B * L2 - L2 / (m : ℝ) ≤ Lq := by
        have h1 := div_le_div_of_nonneg_right hLowM hmPos.le
        have hmNe : (m : ℝ) ≠ 0 := hmPos.ne'
        calc B * L2 - L2 / (m : ℝ)
            = (((m : ℝ) * B - 1) * L2) / (m : ℝ) := by field_simp [hmNe]
          _ ≤ ((m : ℝ) * Lq) / (m : ℝ) := h1
          _ = Lq := by field_simp [hmNe]
      have hDivHigh : Lq ≤ B * L2 + L2 / (m : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hHighM hmPos.le
        have hmNe : (m : ℝ) ≠ 0 := hmPos.ne'
        calc Lq = ((m : ℝ) * Lq) / (m : ℝ) := by field_simp [hmNe]
          _ ≤ (((m : ℝ) * B + 1) * L2) / (m : ℝ) := h1
          _ = B * L2 + L2 / (m : ℝ) := by field_simp [hmNe]
      rw [abs_le]
      constructor <;> linarith
    by_contra hNe
    have hEpsPos : 0 < |Lq - L2 * B| := abs_pos.mpr (sub_ne_zero.mpr hNe)
    obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (L2 / |Lq - L2 * B|))
    have hm1 : 1 ≤ m := by
      have h1lt : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
      exact_mod_cast h1lt.le
    have hmBound : L2 / |Lq - L2 * B| < (m : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hm
    have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hSmall : L2 / (m : ℝ) < |Lq - L2 * B| := by
      rw [div_lt_iff₀ hmPos]
      have h1 : L2 < (m : ℝ) * |Lq - L2 * B| := (div_lt_iff₀ hEpsPos).mp hmBound
      linarith
    linarith [hErrBound m hm1]

/-- Every `SpectralLabelSystem R U` and spectral point `Φ : SpectralPoint R` induce a
`SharedLabelSystem U` with `sharedDraw A = log₂ (Φ (diag A 2))` for nonempty `A`. -/
noncomputable def SpectralLabelSystem.toSharedLabelSystem {α : Type u} {R : ResourceOrder α}
    {U : Type v} [DecidableEq U] (sys : SpectralLabelSystem R U)
    (Φ : SpectralPoint R) : SharedLabelSystem U where
  sharedDraw A := if A.Nonempty then Real.logb 2 (Φ.eval (sys.diag A 2)) else 0
  empty_zero := by simp
  singleton_zero u := by
    have hNe : ({u} : Finset U).Nonempty := Finset.singleton_nonempty u
    rw [if_pos hNe]
    have hEq : Φ.eval (sys.diag {u} 2) = 1 :=
      le_antisymm (by simpa [Φ.map_one] using Φ.mono (sys.diag_singleton_le u (by omega)))
        (by simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hNe (by omega)))
    simp [hEq]
  mono {A B} hAB := by
    have h2Pos : (1 : ℝ) < 2 := by norm_num
    by_cases hA : A.Nonempty
    · have hB : B.Nonempty := hA.mono hAB
      rw [if_pos hA, if_pos hB]
      have hEvalAPos : 0 < Φ.eval (sys.diag A 2) := by
        have h1 : 1 ≤ Φ.eval (sys.diag A 2) := by
          simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hA (by omega))
        linarith
      have hLe : Φ.eval (sys.diag A 2) ≤ Φ.eval (sys.diag B 2) :=
        Φ.mono (sys.diag_mono_sites hA hAB (by omega))
      have hLog := Real.log_le_log hEvalAPos hLe
      exact div_le_div_of_nonneg_right hLog (Real.log_pos h2Pos).le
    · rw [if_neg hA]
      by_cases hB : B.Nonempty
      · rw [if_pos hB]
        have h1 : 1 ≤ Φ.eval (sys.diag B 2) := by
          simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hB (by omega))
        exact Real.logb_nonneg h2Pos h1
      · rw [if_neg hB]
  gluing {A B} hInter := by
    have hA : A.Nonempty := hInter.mono Finset.inter_subset_left
    have hB : B.Nonempty := hInter.mono Finset.inter_subset_right
    have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
    rw [if_pos hAB, if_pos hA, if_pos hB]
    have hEvalAPos : 0 < Φ.eval (sys.diag A 2) := by
      have h1 : 1 ≤ Φ.eval (sys.diag A 2) := by
        simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hA (by omega))
      linarith
    have hEvalBPos : 0 < Φ.eval (sys.diag B 2) := by
      have h1 : 1 ≤ Φ.eval (sys.diag B 2) := by
        simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hB (by omega))
      linarith
    have hEvalABPos : 0 < Φ.eval (sys.diag (A ∪ B) 2) := by
      have h1 : 1 ≤ Φ.eval (sys.diag (A ∪ B) 2) := by
        simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hAB (by omega))
      linarith
    have hLe : Φ.eval (sys.diag (A ∪ B) 2) ≤
        Φ.eval (sys.diag A 2) * Φ.eval (sys.diag B 2) := by
      simpa [Φ.map_mul] using Φ.mono (sys.diag_glue hInter (by omega : 1 ≤ 2))
    have hLog := Real.log_le_log hEvalABPos hLe
    rw [Real.log_mul hEvalAPos.ne' hEvalBPos.ne'] at hLog
    have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simpa [Real.logb, add_div] using div_le_div_of_nonneg_right hLog hLog2Pos.le

theorem SharedLabelSystem.wire_self {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) (u : U) :
    S.wire u u = 0 := by
  unfold SharedLabelSystem.wire
  rw [Finset.pair_eq_singleton]
  exact S.singleton_zero u

theorem SharedLabelSystem.wire_symm {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) (u v : U) :
    S.wire u v = S.wire v u := by
  unfold SharedLabelSystem.wire
  rw [Finset.pair_comm]

theorem SharedLabelSystem.wire_nonneg {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) (u v : U) :
    0 ≤ S.wire u v := by
  unfold SharedLabelSystem.wire
  rw [← S.singleton_zero u]
  exact S.mono (by simp)

theorem SharedLabelSystem.wire_triangle {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) (u v w : U) :
    S.wire u w ≤ S.wire u v + S.wire v w := by
  unfold SharedLabelSystem.wire
  have hSub : ({u, w} : Finset U) ⊆ {u, v} ∪ {v, w} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hInter : (({u, v} : Finset U) ∩ {v, w}).Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
  exact (S.mono hSub).trans (S.gluing hInter)

theorem SharedLabelSystem.sharedDraw_nonneg {U : Type*} [DecidableEq U]
    (S : SharedLabelSystem U) (A : Finset U) :
    0 ≤ S.sharedDraw A := by
  rw [← S.empty_zero]
  exact S.mono (Finset.empty_subset A)

export SharedLabelSystem (wire wire_self wire_symm wire_nonneg wire_triangle sharedDraw_nonneg)

/-- **Metric Join (`wireDistinguishability`):**
every `SharedLabelSystem` induces an `OperationalSpace.Distinguishability` pseudometric
whose `toQuasiDist` places it inside `Becoming.Viability.QuasiDist OperationalSpace.realOrderedScale`. -/
def wireDistinguishability {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) :
    OperationalSpace.Distinguishability U where
  dist := S.wire
  dist_nonneg := S.wire_nonneg
  dist_self := S.wire_self
  dist_symm := S.wire_symm
  dist_triangle := fun u v w => S.wire_triangle u v w

theorem wireDistinguishability_toQuasiDist_eq {U : Type*} [DecidableEq U]
    (S : SharedLabelSystem U) (u v : U) :
    (wireDistinguishability S).toQuasiDist.d u v = S.wire u v :=
  rfl

/-! ## 2. Constructive `GluingTree` & Eq. (2.1) Steiner Tree Sandwich -/

/-- Rooted finite tree over label space `U` (allowing arbitrary Steiner auxiliary vertices
outside the target observer set `A`). -/
inductive GluingTree (U : Type*) : Type _ where
  | node (root : U) (children : List (GluingTree U)) : GluingTree U

/-- Root vertex of a `GluingTree`. -/
def GluingTree.root {U : Type*} : GluingTree U → U
  | .node r _ => r

/-- Finite vertex set spanned by a `GluingTree` (including any Steiner auxiliary vertices). -/
def GluingTree.verts {U : Type*} [DecidableEq U] : GluingTree U → Finset U
  | .node r cs => insert r (cs.foldr (fun c acc => c.verts ∪ acc) ∅)

theorem GluingTree.root_mem_verts {U : Type*} [DecidableEq U] (T : GluingTree U) :
    T.root ∈ T.verts := by
  cases T with
  | node r cs =>
    rw [GluingTree.root, GluingTree.verts]
    exact Finset.mem_insert_self r _

/-- Total pairwise wire sum along all edges of a `GluingTree`. -/
def GluingTree.totalWire {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) :
    GluingTree U → ℝ
  | .node r cs => (cs.map (fun c => S.wire r c.root + c.totalWire S)).sum

/-- Lower half of Eq. (2.1): every pairwise distance inside `A` is bounded by `sharedDraw A`. -/
theorem diam_le_sharedDraw {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) {A : Finset U}
    {u v : U} (hu : u ∈ A) (hv : v ∈ A) :
    S.wire u v ≤ S.sharedDraw A := by
  unfold wire
  refine S.mono ?_
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

theorem sharedDraw_gluingTree_verts {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) :
    ∀ T : GluingTree U, S.sharedDraw T.verts ≤ T.totalWire S
  | .node r [] => by
      simp only [GluingTree.verts, List.foldr_nil, insert_empty_eq]
      rw [S.singleton_zero]
      simp [GluingTree.totalWire]
  | .node r (c :: cs) => by
      have ihChild := sharedDraw_gluingTree_verts S c
      have ihRest := sharedDraw_gluingTree_verts S (.node r cs)
      have hVertsEq : (GluingTree.node r (c :: cs)).verts =
          c.verts ∪ (GluingTree.node r cs).verts := by
        ext x
        simp only [GluingTree.verts, List.foldr_cons, Finset.mem_insert, Finset.mem_union]
        tauto
      have hPairInter : (c.verts ∩ ({r, c.root} : Finset U)).Nonempty :=
        ⟨c.root, Finset.mem_inter.mpr ⟨c.root_mem_verts, by simp⟩⟩
      have hStep1 : S.sharedDraw (c.verts ∪ {r, c.root}) ≤
          S.sharedDraw c.verts + S.wire r c.root := by
        have hG := S.gluing hPairInter
        simpa [wire, Finset.pair_comm] using hG
      have hMainInter : ((c.verts ∪ {r, c.root}) ∩ (GluingTree.node r cs).verts).Nonempty :=
        ⟨r, Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (by simp), (GluingTree.node r cs).root_mem_verts⟩⟩
      have hSub : (GluingTree.node r (c :: cs)).verts ⊆
          (c.verts ∪ {r, c.root}) ∪ (GluingTree.node r cs).verts := by
        rw [hVertsEq]
        intro x hx
        rcases Finset.mem_union.mp hx with hxC | hxR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxC)
        · exact Finset.mem_union_right _ hxR
      have hStep2 : S.sharedDraw (GluingTree.node r (c :: cs)).verts ≤
          S.sharedDraw (c.verts ∪ {r, c.root}) + S.sharedDraw (GluingTree.node r cs).verts :=
        (S.mono hSub).trans (S.gluing hMainInter)
      have hTotalEq : (GluingTree.node r (c :: cs)).totalWire S =
          (S.wire r c.root + c.totalWire S) + (GluingTree.node r cs).totalWire S := by
        simp [GluingTree.totalWire]
      linarith

/-- **Upper Half of Eq. (2.1) Steiner Gluing Sandwich (`sharedDraw_le_gluingTree`):**
for any `GluingTree T` spanning `A` (`A ⊆ T.verts`, allowing Steiner auxiliary vertices
outside `A`), `sharedDraw A ≤ T.totalWire S`. -/
theorem sharedDraw_le_gluingTree {U : Type*} [DecidableEq U] (S : SharedLabelSystem U)
    {A : Finset U} (T : GluingTree U) (hSpan : A ⊆ T.verts) :
    S.sharedDraw A ≤ T.totalWire S :=
  (S.mono hSpan).trans (sharedDraw_gluingTree_verts S T)

/-! ## 3. Copying Bound & Submodularity (Proposition 5.2) + Cut-Indicator Model -/

/-- Copying / conditional marginal draw bound (OpenAI Proposition 5.2):
a conditional marginal rate `condDraw X K` obeying the chain rule `δ(X) = δ(K) + condDraw X K`
for `K ⊆ X` and data-processing monotonicity `condDraw (A ∪ B) B ≤ condDraw A (A ∩ B)` when
`(A ∩ B).Nonempty`. -/
structure HasCopyingBound {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) where
  condDraw : Finset U → Finset U → ℝ
  chain_rule : ∀ {K X : Finset U}, K ⊆ X →
    S.sharedDraw X = S.sharedDraw K + condDraw X K
  copy_mono : ∀ {A B : Finset U}, (A ∩ B).Nonempty →
    condDraw (A ∪ B) B ≤ condDraw A (A ∩ B)

/-- **Intersecting Submodularity from Supplied Copying Bound (`sharedDraw_submodular_of_copying`):**
derives intersecting submodularity `δ(A ∪ B) + δ(A ∩ B) ≤ δ(A) + δ(B)` (whenever
`(A ∩ B).Nonempty`) from the supplied copying premise `C : HasCopyingBound S`, with
`cutLabelSystem` (`cutLabelSystem_copyingBound` / `cutLabelSystem_submodular`) providing the
unconditional concrete witness. -/
theorem sharedDraw_submodular_of_copying {U : Type*} [DecidableEq U]
    {S : SharedLabelSystem U} (C : HasCopyingBound S) {A B : Finset U}
    (hInter : (A ∩ B).Nonempty) :
    S.sharedDraw (A ∪ B) + S.sharedDraw (A ∩ B) ≤ S.sharedDraw A + S.sharedDraw B := by
  have hAB : S.sharedDraw (A ∪ B) = S.sharedDraw B + C.condDraw (A ∪ B) B :=
    C.chain_rule Finset.subset_union_right
  have hA : S.sharedDraw A = S.sharedDraw (A ∩ B) + C.condDraw A (A ∩ B) :=
    C.chain_rule Finset.inter_subset_left
  have hCopy := C.copy_mono hInter
  linarith

/-- Cut-crossing indicator for a cut subset `K` against observer set `A`. -/
def cutCrosses {U : Type*} [DecidableEq U] (A K : Finset U) : Prop :=
  (A ∩ K).Nonempty ∧ (A \ K).Nonempty

noncomputable def cutIndicator {U : Type*} [DecidableEq U] (A K : Finset U) : ℝ := by
  classical
  exact if cutCrosses A K then 1 else 0

/-- Concrete cut-indicator realization of `SharedLabelSystem` from a finite weighted family of cuts. -/
noncomputable def cutLabelSystem {U ι : Type*} [DecidableEq U]
    (E : Finset ι) (C : ι → Finset U) (w : ι → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e) :
    SharedLabelSystem U where
  sharedDraw := fun A => ∑ e ∈ E, w e * cutIndicator A (C e)
  empty_zero := by
    refine Finset.sum_eq_zero fun e _ => ?_
    classical
    unfold cutIndicator cutCrosses
    simp
  singleton_zero := fun u => by
    refine Finset.sum_eq_zero fun e _ => ?_
    classical
    unfold cutIndicator cutCrosses
    have hNot : ¬ (({u} ∩ C e).Nonempty ∧ ({u} \ C e).Nonempty) := by
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      simp only [Finset.mem_inter, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hy
      rcases hx with ⟨rfl, hxC⟩
      rcases hy with ⟨rfl, hyC⟩
      exact hyC hxC
    simp [hNot]
  mono := fun {A B} hAB => by
    refine Finset.sum_le_sum fun e he => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hw e he)
    classical
    unfold cutIndicator cutCrosses
    split_ifs with hA hB hB
    · exact le_rfl
    · exfalso
      apply hB
      exact ⟨hA.1.mono (Finset.inter_subset_inter hAB Finset.Subset.rfl),
             hA.2.mono (Finset.sdiff_subset_sdiff hAB Finset.Subset.rfl)⟩
    · norm_num
    · exact le_rfl
  gluing := fun {A B} hInter => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw e he)
    classical
    unfold cutIndicator cutCrosses
    obtain ⟨z, hz⟩ := hInter
    rw [Finset.mem_inter] at hz
    by_cases hUnion : ((A ∪ B) ∩ C e).Nonempty ∧ ((A ∪ B) \ C e).Nonempty
    · obtain ⟨x, hx⟩ := hUnion.1
      obtain ⟨y, hy⟩ := hUnion.2
      rw [Finset.mem_inter, Finset.mem_union] at hx
      rw [Finset.mem_sdiff, Finset.mem_union] at hy
      have hOneSide : ((A ∩ C e).Nonempty ∧ (A \ C e).Nonempty) ∨
          ((B ∩ C e).Nonempty ∧ (B \ C e).Nonempty) := by
        by_cases hzC : z ∈ C e
        · rcases hy.1 with hyA | hyB
          · exact Or.inl ⟨⟨z, Finset.mem_inter.mpr ⟨hz.1, hzC⟩⟩,
                           ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hy.2⟩⟩⟩
          · exact Or.inr ⟨⟨z, Finset.mem_inter.mpr ⟨hz.2, hzC⟩⟩,
                           ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hy.2⟩⟩⟩
        · rcases hx.1 with hxA | hxB
          · exact Or.inl ⟨⟨x, Finset.mem_inter.mpr ⟨hxA, hx.2⟩⟩,
                           ⟨z, Finset.mem_sdiff.mpr ⟨hz.1, hzC⟩⟩⟩
          · exact Or.inr ⟨⟨x, Finset.mem_inter.mpr ⟨hxB, hx.2⟩⟩,
                           ⟨z, Finset.mem_sdiff.mpr ⟨hz.2, hzC⟩⟩⟩
      rcases hOneSide with hA | hB
      · rw [if_pos hUnion, if_pos hA]
        split_ifs <;> norm_num
      · rw [if_pos hUnion, if_pos hB]
        split_ifs <;> norm_num
    · rw [if_neg hUnion]
      split_ifs <;> norm_num

/-- Every `cutLabelSystem` satisfies `HasCopyingBound` unconditionally, realizing
Proposition 5.2 submodularity without extra hypotheses. -/
noncomputable def cutLabelSystem_copyingBound {U ι : Type*} [DecidableEq U]
    (E : Finset ι) (C : ι → Finset U) (w : ι → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e) :
    HasCopyingBound (cutLabelSystem E C w hw) where
  condDraw := fun X K =>
    (cutLabelSystem E C w hw).sharedDraw X - (cutLabelSystem E C w hw).sharedDraw K
  chain_rule := fun _ => by ring
  copy_mono := fun {A B} hInter => by
    change (∑ e ∈ E, w e * cutIndicator (A ∪ B) (C e)) -
        (∑ e ∈ E, w e * cutIndicator B (C e)) ≤
      (∑ e ∈ E, w e * cutIndicator A (C e)) -
        (∑ e ∈ E, w e * cutIndicator (A ∩ B) (C e))
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_le_sum fun e he => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hw e he)
    classical
    unfold cutIndicator cutCrosses
    obtain ⟨z, hz⟩ := hInter
    rw [Finset.mem_inter] at hz
    by_cases hU : ((A ∪ B) ∩ C e).Nonempty ∧ ((A ∪ B) \ C e).Nonempty
    · by_cases hB : (B ∩ C e).Nonempty ∧ (B \ C e).Nonempty
      · have hAImp : ((A ∩ B) ∩ C e).Nonempty ∧ ((A ∩ B) \ C e).Nonempty →
            (A ∩ C e).Nonempty ∧ (A \ C e).Nonempty := fun hAB =>
          ⟨hAB.1.mono (Finset.inter_subset_inter Finset.inter_subset_left Finset.Subset.rfl),
           hAB.2.mono (Finset.sdiff_subset_sdiff Finset.inter_subset_left Finset.Subset.rfl)⟩
        rw [if_pos hU, if_pos hB]
        split_ifs with hA hAB <;> [norm_num; norm_num; exact False.elim (hA (hAImp ‹_›)); norm_num]
      · have hNoAB : ¬ (((A ∩ B) ∩ C e).Nonempty ∧ ((A ∩ B) \ C e).Nonempty) := by
          intro hAB
          apply hB
          exact ⟨hAB.1.mono (Finset.inter_subset_inter Finset.inter_subset_right Finset.Subset.rfl),
                 hAB.2.mono (Finset.sdiff_subset_sdiff Finset.inter_subset_right Finset.Subset.rfl)⟩
        have hA : (A ∩ C e).Nonempty ∧ (A \ C e).Nonempty := by
          obtain ⟨x, hx⟩ := hU.1
          obtain ⟨y, hy⟩ := hU.2
          rw [Finset.mem_inter, Finset.mem_union] at hx
          rw [Finset.mem_sdiff, Finset.mem_union] at hy
          by_cases hzC : z ∈ C e
          · have hyA : y ∈ A := by
              rcases hy.1 with hyA | hyB
              · exact hyA
              · exfalso; exact hB ⟨⟨z, Finset.mem_inter.mpr ⟨hz.2, hzC⟩⟩,
                                  ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hy.2⟩⟩⟩
            exact ⟨⟨z, Finset.mem_inter.mpr ⟨hz.1, hzC⟩⟩,
                   ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hy.2⟩⟩⟩
          · have hxA : x ∈ A := by
              rcases hx.1 with hxA | hxB
              · exact hxA
              · exfalso; exact hB ⟨⟨x, Finset.mem_inter.mpr ⟨hxB, hx.2⟩⟩,
                                  ⟨z, Finset.mem_sdiff.mpr ⟨hz.2, hzC⟩⟩⟩
            exact ⟨⟨x, Finset.mem_inter.mpr ⟨hxA, hx.2⟩⟩,
                   ⟨z, Finset.mem_sdiff.mpr ⟨hz.1, hzC⟩⟩⟩
        rw [if_pos hU, if_neg hB, if_pos hA, if_neg hNoAB]
    · have hNoB : ¬ ((B ∩ C e).Nonempty ∧ (B \ C e).Nonempty) := fun hB =>
        hU ⟨hB.1.mono (Finset.inter_subset_inter Finset.subset_union_right Finset.Subset.rfl),
            hB.2.mono (Finset.sdiff_subset_sdiff Finset.subset_union_right Finset.Subset.rfl)⟩
      have hNoAB : ¬ (((A ∩ B) ∩ C e).Nonempty ∧ ((A ∩ B) \ C e).Nonempty) := fun hAB =>
        hNoB ⟨hAB.1.mono (Finset.inter_subset_inter Finset.inter_subset_right Finset.Subset.rfl),
              hAB.2.mono (Finset.sdiff_subset_sdiff Finset.inter_subset_right Finset.Subset.rfl)⟩
      rw [if_neg hU, if_neg hNoB, if_neg hNoAB]
      split_ifs <;> norm_num

theorem cutLabelSystem_submodular {U ι : Type*} [DecidableEq U]
    (E : Finset ι) (C : ι → Finset U) (w : ι → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e)
    {A B : Finset U} (hInter : (A ∩ B).Nonempty) :
    (cutLabelSystem E C w hw).sharedDraw (A ∪ B) +
        (cutLabelSystem E C w hw).sharedDraw (A ∩ B) ≤
      (cutLabelSystem E C w hw).sharedDraw A +
        (cutLabelSystem E C w hw).sharedDraw B :=
  sharedDraw_submodular_of_copying (cutLabelSystem_copyingBound E C w hw) hInter

/-! ## 4. Euclidean `projWidth`, Interior Observer Theorem & Half-Perimeter Identity -/

/-- Euclidean distance on `Fin 2 → ℝ`. -/
noncomputable def euclidDist (x y : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)

theorem euclidDist_nonneg (x y : Fin 2 → ℝ) : 0 ≤ euclidDist x y :=
  Real.sqrt_nonneg _

theorem euclidDist_self (x : Fin 2 → ℝ) : euclidDist x x = 0 := by
  simp [euclidDist]

theorem euclidDist_symm (x y : Fin 2 → ℝ) : euclidDist x y = euclidDist y x := by
  unfold euclidDist
  congr 1
  ring

theorem euclidDist_triangle (x y z : Fin 2 → ℝ) :
    euclidDist x y ≤ euclidDist x z + euclidDist z y := by
  unfold euclidDist
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hNonneg1 : 0 ≤ (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 := by positivity
  have hNonneg2 : 0 ≤ (z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2 := by positivity
  have hDot : (x 0 - z 0) * (z 0 - y 0) + (x 1 - z 1) * (z 1 - y 1) ≤
      Real.sqrt ((x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2) *
        Real.sqrt ((z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2) := by
    rw [← Real.sqrt_mul hNonneg1]
    by_cases hPos : 0 ≤ (x 0 - z 0) * (z 0 - y 0) + (x 1 - z 1) * (z 1 - y 1)
    · apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg ((x 0 - z 0) * (z 1 - y 1) - (x 1 - z 1) * (z 0 - y 0))]
    · exact le_trans (not_le.mp hPos).le (Real.sqrt_nonneg _)
  have hSq1 : Real.sqrt ((x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2) ^ 2 =
      (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 := Real.sq_sqrt hNonneg1
  have hSq2 : Real.sqrt ((z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2) ^ 2 =
      (z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2 := Real.sq_sqrt hNonneg2
  have hId : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 =
      ((x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2) + ((z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2) +
        2 * ((x 0 - z 0) * (z 0 - y 0) + (x 1 - z 1) * (z 1 - y 1)) := by ring
  rw [hId, add_sq, hSq1, hSq2]
  linarith

/-- 1D projection of `p : Fin 2 → ℝ` along angle `θ`. -/
noncomputable def projEval (θ : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  p 0 * Real.cos θ + p 1 * Real.sin θ

theorem continuous_projEval (p : Fin 2 → ℝ) : Continuous (fun θ : ℝ => projEval θ p) :=
  (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)

/-- Directional projection span of a finite set `A ⊆ ℝ²` at angle `θ`. -/
noncomputable def projSpan (A : Finset (Fin 2 → ℝ)) (θ : ℝ) : ℝ :=
  if hNe : A.Nonempty then
    A.sup' hNe (projEval θ) - A.inf' hNe (projEval θ)
  else 0

theorem continuous_projSpan (A : Finset (Fin 2 → ℝ)) : Continuous (projSpan A) := by
  by_cases hNe : A.Nonempty
  · have hSupAux : ∀ (s : Finset (Fin 2 → ℝ)) (hs : s.Nonempty),
        Continuous (fun θ => s.sup' hs (projEval θ)) := by
      intro s hs
      classical
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
          simpa using continuous_projEval a
      | cons a t ha ht ih =>
          have hStep : (fun θ => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (projEval θ)) =
              fun θ => max (projEval θ a) (t.sup' ht (projEval θ)) := by
            ext θ
            rw [Finset.sup'_cons (H := ht)]
          rw [hStep]
          exact (continuous_projEval a).max ih
    have hInfAux : ∀ (s : Finset (Fin 2 → ℝ)) (hs : s.Nonempty),
        Continuous (fun θ => s.inf' hs (projEval θ)) := by
      intro s hs
      classical
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
          simpa using continuous_projEval a
      | cons a t ha ht ih =>
          have hStep : (fun θ => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (projEval θ)) =
              fun θ => min (projEval θ a) (t.inf' ht (projEval θ)) := by
            ext θ
            rw [Finset.inf'_cons (H := ht)]
          rw [hStep]
          exact (continuous_projEval a).min ih
    have hEq : projSpan A = fun θ => A.sup' hNe (projEval θ) - A.inf' hNe (projEval θ) := by
      ext θ; exact dif_pos hNe
    rw [hEq]
    exact (hSupAux A hNe).sub (hInfAux A hNe)
  · have hEq : projSpan A = fun _ => 0 := by
      ext θ; exact dif_neg hNe
    rw [hEq]
    exact continuous_const

/-- Mean Euclidean projection width (Cauchy surface-area / zonotope width)
`(1 / 4) * ∫ θ in 0..(2 * π), (sup'_A projEval θ - inf'_A projEval θ)`. -/
noncomputable def projWidth (A : Finset (Fin 2 → ℝ)) : ℝ :=
  (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), projSpan A θ

theorem projWidth_submodular {A B : Finset (Fin 2 → ℝ)} (hInter : (A ∩ B).Nonempty) :
    projWidth (A ∪ B) + projWidth (A ∩ B) ≤ projWidth A + projWidth B := by
  have hA : A.Nonempty := hInter.mono Finset.inter_subset_left
  have hB : B.Nonempty := hInter.mono Finset.inter_subset_right
  have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hPointwise : ∀ θ : ℝ,
      projSpan (A ∪ B) θ + projSpan (A ∩ B) θ ≤ projSpan A θ + projSpan B θ := by
    intro θ
    simp only [projSpan, dif_pos hAB, dif_pos hInter, dif_pos hA, dif_pos hB]
    have hSupUnion : (A ∪ B).sup' hAB (projEval θ) =
        max (A.sup' hA (projEval θ)) (B.sup' hB (projEval θ)) :=
      Finset.sup'_union hA hB (projEval θ)
    have hInfUnion : (A ∪ B).inf' hAB (projEval θ) =
        min (A.inf' hA (projEval θ)) (B.inf' hB (projEval θ)) :=
      Finset.inf'_union hA hB (projEval θ)
    have hSupInterA : (A ∩ B).sup' hInter (projEval θ) ≤ A.sup' hA (projEval θ) :=
      Finset.sup'_le hInter _ fun x hx => Finset.le_sup' (f := projEval θ) (Finset.inter_subset_left hx)
    have hSupInterB : (A ∩ B).sup' hInter (projEval θ) ≤ B.sup' hB (projEval θ) :=
      Finset.sup'_le hInter _ fun x hx => Finset.le_sup' (f := projEval θ) (Finset.inter_subset_right hx)
    have hInfInterA : A.inf' hA (projEval θ) ≤ (A ∩ B).inf' hInter (projEval θ) :=
      Finset.le_inf' hInter _ fun x hx => Finset.inf'_le (f := projEval θ) (Finset.inter_subset_left hx)
    have hInfInterB : B.inf' hB (projEval θ) ≤ (A ∩ B).inf' hInter (projEval θ) :=
      Finset.le_inf' hInter _ fun x hx => Finset.inf'_le (f := projEval θ) (Finset.inter_subset_right hx)
    have hSupSum : (A ∪ B).sup' hAB (projEval θ) + (A ∩ B).sup' hInter (projEval θ) ≤
        A.sup' hA (projEval θ) + B.sup' hB (projEval θ) := by
      rw [hSupUnion]
      rcases le_total (A.sup' hA (projEval θ)) (B.sup' hB (projEval θ)) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hInfSum : A.inf' hA (projEval θ) + B.inf' hB (projEval θ) ≤
        (A ∪ B).inf' hAB (projEval θ) + (A ∩ B).inf' hInter (projEval θ) := by
      rw [hInfUnion]
      rcases le_total (A.inf' hA (projEval θ)) (B.inf' hB (projEval θ)) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    linarith
  have hIntLHS : IntervalIntegrable (fun θ => projSpan (A ∪ B) θ + projSpan (A ∩ B) θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_projSpan (A ∪ B)).add (continuous_projSpan (A ∩ B))).intervalIntegrable _ _
  have hIntRHS : IntervalIntegrable (fun θ => projSpan A θ + projSpan B θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_projSpan A).add (continuous_projSpan B)).intervalIntegrable _ _
  have hIntLe := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hIntLHS hIntRHS (fun θ _ => hPointwise θ)
  rw [intervalIntegral.integral_add ((continuous_projSpan (A ∪ B)).intervalIntegrable _ _)
        ((continuous_projSpan (A ∩ B)).intervalIntegrable _ _),
      intervalIntegral.integral_add ((continuous_projSpan A).intervalIntegrable _ _)
        ((continuous_projSpan B).intervalIntegrable _ _)] at hIntLe
  unfold projWidth
  linarith

/-- **Zero-Marginal-Cost Interior Observer Theorem (`projWidth_insert_convexComb_eq`):**
adjoining any point `p` in the convex hull of `A` (`p = ∑ a ∈ A, w a • a` with `w ≥ 0`,
`∑ a ∈ A, w a = 1`) leaves `projWidth` strictly unchanged: `projWidth (insert p A) = projWidth A`. -/
theorem projWidth_insert_convexComb_eq {A : Finset (Fin 2 → ℝ)} (hNe : A.Nonempty)
    (w : (Fin 2 → ℝ) → ℝ) (hwNonneg : ∀ a ∈ A, 0 ≤ w a) (hwSum : ∑ a ∈ A, w a = 1)
    (p : Fin 2 → ℝ) (hp : ∀ i : Fin 2, p i = ∑ a ∈ A, w a * a i) :
    projWidth (insert p A) = projWidth A := by
  have hInsNe : (insert p A).Nonempty := Finset.insert_nonempty p A
  have hSpanEq : ∀ θ : ℝ, projSpan (insert p A) θ = projSpan A θ := by
    intro θ
    simp only [projSpan, dif_pos hInsNe, dif_pos hNe]
    have hEvalComb : projEval θ p = ∑ a ∈ A, w a * projEval θ a := by
      unfold projEval
      rw [hp 0, hp 1, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hLeSup : projEval θ p ≤ A.sup' hNe (projEval θ) := by
      rw [hEvalComb]
      calc ∑ a ∈ A, w a * projEval θ a
          ≤ ∑ a ∈ A, w a * A.sup' hNe (projEval θ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := projEval θ) ha) (hwNonneg a ha)
        _ = (∑ a ∈ A, w a) * A.sup' hNe (projEval θ) := (Finset.sum_mul _ _ _).symm
        _ = A.sup' hNe (projEval θ) := by rw [hwSum, one_mul]
    have hGeInf : A.inf' hNe (projEval θ) ≤ projEval θ p := by
      rw [hEvalComb]
      calc A.inf' hNe (projEval θ)
          = (∑ a ∈ A, w a) * A.inf' hNe (projEval θ) := by rw [hwSum, one_mul]
        _ = ∑ a ∈ A, w a * A.inf' hNe (projEval θ) := Finset.sum_mul _ _ _
        _ ≤ ∑ a ∈ A, w a * projEval θ a := by
            refine Finset.sum_le_sum fun a ha => ?_
            exact mul_le_mul_of_nonneg_left (Finset.inf'_le (f := projEval θ) ha) (hwNonneg a ha)
    have hSupEq : (insert p A).sup' hInsNe (projEval θ) = A.sup' hNe (projEval θ) := by
      rw [Finset.sup'_insert]
      exact max_eq_right hLeSup
    have hInfEq : (insert p A).inf' hInsNe (projEval θ) = A.inf' hNe (projEval θ) := by
      rw [Finset.inf'_insert]
      exact min_eq_right hGeInf
    rw [hSupEq, hInfEq]
  unfold projWidth
  congr 1
  exact intervalIntegral.integral_congr fun θ _ => hSpanEq θ

theorem integral_abs_cos_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|) = 4 := by
  have hCont : Continuous (fun θ : ℝ => |Real.cos θ|) := Real.continuous_cos.abs
  have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) = 1 := by
    have hEq : Set.EqOn (fun θ => |Real.cos θ|) Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [intervalIntegral.integral_congr hEq, _root_.integral_cos,
        Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) = 2 := by
    have hEq : Set.EqOn (fun θ => |Real.cos θ|) (fun θ => -Real.cos θ)
        (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ 3 * Real.pi / 2)] at hθ
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_neg,
        _root_.integral_cos]
    have hSin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
          Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    rw [hSin3, Real.sin_pi_div_two]
    norm_num
  have h3 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) = 1 := by
    have hEq : Set.EqOn (fun θ => |Real.cos θ|) Real.cos
        (Set.uIcc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : 3 * Real.pi / 2 ≤ 2 * Real.pi)] at hθ
      have hSub : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      dsimp only
      rw [hSub]
      have hMem : θ - 2 * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hMem)
    rw [intervalIntegral.integral_congr hEq, _root_.integral_cos]
    have hSin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
          Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    rw [Real.sin_two_pi, hSin3]
    norm_num
  have hSplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hCont.intervalIntegrable 0 (Real.pi / 2))
    (hCont.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))
  have hSplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hCont.intervalIntegrable 0 (3 * Real.pi / 2))
    (hCont.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi))
  linarith

theorem quarter_integral_abs_projDiff (p q : Fin 2 → ℝ) :
    (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), |projEval θ p - projEval θ q| =
      euclidDist p q := by
  let v₀ : ℝ := p 0 - q 0
  let v₁ : ℝ := p 1 - q 1
  have hDiff : ∀ θ : ℝ, projEval θ p - projEval θ q = v₀ * Real.cos θ + v₁ * Real.sin θ := by
    intro θ; unfold projEval; dsimp only [v₀, v₁]; ring
  simp_rw [hDiff]
  let r : ℝ := Real.sqrt (v₀ ^ 2 + v₁ ^ 2)
  change (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), |v₀ * Real.cos θ + v₁ * Real.sin θ| = r
  by_cases hr0 : r = 0
  · have hr2 : r ^ 2 = 0 := by rw [hr0]; norm_num
    rw [Real.sq_sqrt (by positivity)] at hr2
    have hvSq : v₀ ^ 2 + v₁ ^ 2 ≤ 0 := hr2.le
    have hv0 : v₀ = 0 := by nlinarith [sq_nonneg v₀, sq_nonneg v₁]
    have hv1 : v₁ = 0 := by nlinarith [sq_nonneg v₀, sq_nonneg v₁]
    simp [hv0, hv1, hr0]
  · have hrPos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let u₀ : ℝ := v₀ / r
    let u₁ : ℝ := v₁ / r
    have huUnit : u₀ ^ 2 + u₁ ^ 2 = 1 := by
      dsimp only [u₀, u₁]
      have hSq : r ^ 2 = v₀ ^ 2 + v₁ ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hrPos.ne']
      linarith
    have hu₀Abs : |u₀| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg u₀, sq_nonneg u₁]
    have hu₀Bd : -1 ≤ u₀ ∧ u₀ ≤ 1 := abs_le.mp hu₀Abs
    let α : ℝ := if 0 ≤ u₁ then Real.arccos u₀ else -Real.arccos u₀
    have hCosα : Real.cos α = u₀ := by
      dsimp only [α]
      split_ifs
      · exact Real.cos_arccos hu₀Bd.1 hu₀Bd.2
      · rw [Real.cos_neg]; exact Real.cos_arccos hu₀Bd.1 hu₀Bd.2
    have hSinα : Real.sin α = u₁ := by
      dsimp only [α]
      have hSqrt : Real.sqrt (1 - u₀ ^ 2) = |u₁| := by
        rw [show (1 - u₀ ^ 2 : ℝ) = u₁ ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      split_ifs with hu1
      · rw [Real.sin_arccos, hSqrt, abs_of_nonneg hu1]
      · rw [Real.sin_neg, Real.sin_arccos, hSqrt, abs_of_neg (not_le.mp hu1), neg_neg]
    have hRewrite : ∀ θ : ℝ, |v₀ * Real.cos θ + v₁ * Real.sin θ| = r * |Real.cos (θ - α)| := by
      intro θ
      have hv0 : v₀ = r * Real.cos α := by rw [hCosα]; dsimp only [u₀]; field_simp [hrPos.ne']
      have hv1 : v₁ = r * Real.sin α := by rw [hSinα]; dsimp only [u₁]; field_simp [hrPos.ne']
      rw [hv0, hv1]
      have hTrig : r * Real.cos α * Real.cos θ + r * Real.sin α * Real.sin θ =
          r * Real.cos (θ - α) := by
        rw [Real.cos_sub]; ring
      rw [hTrig, abs_mul, abs_of_pos hrPos]
    simp_rw [hRewrite, intervalIntegral.integral_const_mul]
    have hComp : (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - α)|) =
        ∫ θ in (0 - α)..(2 * Real.pi - α), |Real.cos θ| :=
      intervalIntegral.integral_comp_sub_right (fun θ => |Real.cos θ|) α
    have hPeriodic : Function.Periodic (fun θ : ℝ => |Real.cos θ|) (2 * Real.pi) := by
      intro θ
      dsimp only
      rw [Real.cos_add_two_pi]
    have hPerEq := hPeriodic.intervalIntegral_add_eq (0 - α) 0
    rw [show (0 - α + 2 * Real.pi : ℝ) = 2 * Real.pi - α by ring, zero_add] at hPerEq
    rw [hComp, hPerEq, integral_abs_cos_two_pi]
    ring

theorem three_real_span_eq_half_perimeter (u v w : ℝ) :
    max u (max v w) - min u (min v w) = (|u - v| + |v - w| + |u - w|) / 2 := by
  rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- **3-Point Half-Perimeter Identity (`projWidth_triple_eq_half_perimeter`):**
for any three points `a, b, c ∈ ℝ²`, Euclidean projection width gives the **exact** half-perimeter
identity `projWidth {a, b, c} = (d(a,b) + d(b,c) + d(a,c)) / 2` (in contrast to the Behrend
coding theorem `sharedDraw_triple_le_half_perimeter`, which gives an upper bound `≤ P / 2`). -/
theorem projWidth_triple_eq_half_perimeter (a b c : Fin 2 → ℝ) :
    projWidth {a, b, c} = (euclidDist a b + euclidDist b c + euclidDist a c) / 2 := by
  have hNe : ({a, b, c} : Finset (Fin 2 → ℝ)).Nonempty := Finset.insert_nonempty a _
  have hNeBC : ({b, c} : Finset (Fin 2 → ℝ)).Nonempty := Finset.insert_nonempty b _
  have hSpan : ∀ θ : ℝ, projSpan {a, b, c} θ =
      (|projEval θ a - projEval θ b| + |projEval θ b - projEval θ c| +
        |projEval θ a - projEval θ c|) / 2 := by
    intro θ
    simp only [projSpan, dif_pos hNe]
    have hSup : ({a, b, c} : Finset (Fin 2 → ℝ)).sup' hNe (projEval θ) =
        max (projEval θ a) (max (projEval θ b) (projEval θ c)) := by
      rw [Finset.sup'_insert (H := hNeBC), Finset.sup'_insert (H := Finset.singleton_nonempty c),
          Finset.sup'_singleton]
    have hInf : ({a, b, c} : Finset (Fin 2 → ℝ)).inf' hNe (projEval θ) =
        min (projEval θ a) (min (projEval θ b) (projEval θ c)) := by
      rw [Finset.inf'_insert (H := hNeBC), Finset.inf'_insert (H := Finset.singleton_nonempty c),
          Finset.inf'_singleton]
    rw [hSup, hInf]
    exact three_real_span_eq_half_perimeter (projEval θ a) (projEval θ b) (projEval θ c)
  have hInt1 : IntervalIntegrable (fun θ => |projEval θ a - projEval θ b|)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_projEval a).sub (continuous_projEval b)).abs.intervalIntegrable _ _
  have hInt2 : IntervalIntegrable (fun θ => |projEval θ b - projEval θ c|)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_projEval b).sub (continuous_projEval c)).abs.intervalIntegrable _ _
  have hInt3 : IntervalIntegrable (fun θ => |projEval θ a - projEval θ c|)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_projEval a).sub (continuous_projEval c)).abs.intervalIntegrable _ _
  unfold projWidth
  rw [intervalIntegral.integral_congr fun θ _ => hSpan θ]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add (hInt1.add hInt2) hInt3,
      intervalIntegral.integral_add hInt1 hInt2]
  have d1 := quarter_integral_abs_projDiff a b
  have d2 := quarter_integral_abs_projDiff b c
  have d3 := quarter_integral_abs_projDiff a c
  linarith

/-! ## 5. Behrend 3-AP Triangle Bound (`Behrend.roth_lower_bound`) -/

/-- Ruzsa–Szemerédi 3-AP triangle triple `(x, x + s, x + 2 * s)`. -/
def threeAPTriple (p : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p.1, p.1 + p.2, p.1 + 2 * p.2)

/-- **Behrend / Ruzsa–Szemerédi Local Triangle Bijection (`threeAP_triangle_local_bijection`,
OpenAI §5.1 pp. 24–25):**
for any `M : ℕ` and any `ThreeAPFree` subset `S ⊆ Finset.range M`:
1. `threeAPTriple` is injective on `ℕ × ℕ`, so the image has cardinality `M * S.card`.
2. Any two coordinates of `threeAPTriple p` uniquely determine `p`.
3. Every triangle of three triples sharing pairwise vertices `(x, y, z)` collapses to a single
   identical triple (`p₁ = p₂ ∧ p₂ = p₃`). -/
theorem threeAP_triangle_local_bijection (M : ℕ) (S : Finset ℕ)
    (hFree : ThreeAPFree (S : Set ℕ)) :
    Function.Injective threeAPTriple ∧
      (Finset.image threeAPTriple (Finset.range M ×ˢ S)).card = M * S.card ∧
      (∀ p q : ℕ × ℕ,
        (((threeAPTriple p).1 = (threeAPTriple q).1 ∧
          (threeAPTriple p).2.1 = (threeAPTriple q).2.1) ∨
         ((threeAPTriple p).2.1 = (threeAPTriple q).2.1 ∧
          (threeAPTriple p).2.2 = (threeAPTriple q).2.2) ∨
         ((threeAPTriple p).1 = (threeAPTriple q).1 ∧
          (threeAPTriple p).2.2 = (threeAPTriple q).2.2)) → p = q) ∧
      (∀ p₁ p₂ p₃ : ℕ × ℕ,
        p₁ ∈ Finset.range M ×ˢ S → p₂ ∈ Finset.range M ×ˢ S → p₃ ∈ Finset.range M ×ˢ S →
        (threeAPTriple p₁).1 = (threeAPTriple p₂).1 →
        (threeAPTriple p₂).2.1 = (threeAPTriple p₃).2.1 →
        (threeAPTriple p₁).2.2 = (threeAPTriple p₃).2.2 →
        p₁ = p₂ ∧ p₂ = p₃) := by
  have hDet : ∀ p q : ℕ × ℕ,
      (((threeAPTriple p).1 = (threeAPTriple q).1 ∧
        (threeAPTriple p).2.1 = (threeAPTriple q).2.1) ∨
       ((threeAPTriple p).2.1 = (threeAPTriple q).2.1 ∧
        (threeAPTriple p).2.2 = (threeAPTriple q).2.2) ∨
       ((threeAPTriple p).1 = (threeAPTriple q).1 ∧
        (threeAPTriple p).2.2 = (threeAPTriple q).2.2)) → p = q := by
    rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ hCases
    simp only [threeAPTriple] at hCases
    rcases hCases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> ext <;> omega
  have hInj : Function.Injective threeAPTriple := fun p q hpq =>
    hDet p q (Or.inl ⟨congrArg Prod.fst hpq, congrArg (fun t => t.2.1) hpq⟩)
  have hCard : (Finset.image threeAPTriple (Finset.range M ×ˢ S)).card = M * S.card := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_product, Finset.card_range]
  refine ⟨hInj, hCard, hDet, ?_⟩
  rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ ⟨x₃, s₃⟩ hp1 hp2 hp3 h12 h23 h13
  simp only [threeAPTriple] at h12 h23 h13
  rw [Finset.mem_product] at hp1 hp2 hp3
  have hsEq : s₂ + s₃ = s₁ + s₁ := by omega
  have hs21 : s₂ = s₁ := hFree hp2.2 hp1.2 hp3.2 hsEq
  have hs31 : s₃ = s₁ := by omega
  have hxEq12 : x₁ = x₂ := h12
  have hxEq23 : x₂ = x₃ := by omega
  exact ⟨Prod.ext hxEq12 hs21.symm, Prod.ext hxEq23 (hs21.trans hs31.symm)⟩

/-- Behrend 3-AP triangle amortization bound for a `SharedLabelSystem`:
each Behrend coding block of `M * T.card` edge-disjoint triangles on `3 * M` residues per
observer satisfies `δ({a,b,c}) * log (M * |T|) ≤ (wire a b + wire b c + wire a c) * log (3 * M)`. -/
def HasThreeAPTriangleBound {U : Type*} [DecidableEq U] (S : SharedLabelSystem U) (a b c : U) : Prop :=
  ∀ (M : ℕ), 2 ≤ M →
    ∀ T : Finset ℕ, T ⊆ Finset.range M → ThreeAPFree (T : Set ℕ) → 2 ≤ T.card →
      S.sharedDraw {a, b, c} * Real.log ((M * T.card : ℕ) : ℝ) ≤
        (S.wire a b + S.wire b c + S.wire a c) * Real.log ((3 * M : ℕ) : ℝ)

/-- **Behrend 3-AP Half-Perimeter Upper Bound (`sharedDraw_triple_le_half_perimeter`):**
using Mathlib's `addRothNumber_spec` and `Behrend.roth_lower_bound`, any 3-observer system
satisfying `HasThreeAPTriangleBound` obeys the upper bound
`δ({a,b,c}) ≤ (wire a b + wire b c + wire a c) / 2`.
(This is an upper bound rather than an equality: see `euclidDiamLabelSystem` below, where
`sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃} = 1 < 3 / 2` while `HasThreeAPTriangleBound` holds.) -/
theorem sharedDraw_triple_le_half_perimeter {U : Type*} [DecidableEq U] (S : SharedLabelSystem U)
    (a b c : U) (hBehrend : HasThreeAPTriangleBound S a b c) :
    S.sharedDraw {a, b, c} ≤ (S.wire a b + S.wire b c + S.wire a c) / 2 := by
  let P : ℝ := S.wire a b + S.wire b c + S.wire a c
  have hPNonneg : 0 ≤ P :=
    add_nonneg (add_nonneg (S.wire_nonneg a b) (S.wire_nonneg b c)) (S.wire_nonneg a c)
  let rhs : ℕ → ℝ := fun M =>
    P * (Real.log (3 * (M : ℝ)) / (2 * Real.log (M : ℝ) - 4 * Real.sqrt (Real.log (M : ℝ))))
  have hLogInf : Filter.Tendsto (fun M : ℕ => Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSqrtInf : Filter.Tendsto (fun M : ℕ => Real.sqrt (Real.log (M : ℝ)))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B =>
      Filter.eventually_atTop.mp
        ((hLogInf.eventually_ge_atTop (max 0 B ^ 2)).mono fun M hM => by
          have hB : max 0 B ≤ Real.sqrt (Real.log (M : ℝ)) :=
            Real.le_sqrt_of_sq_le hM
          exact le_trans (le_max_right 0 B) hB)
  have hEvBound : ∀ᶠ M : ℕ in Filter.atTop, S.sharedDraw {a, b, c} ≤ rhs M := by
    have hEvLog : ∀ᶠ M : ℕ in Filter.atTop, 25 ≤ Real.log (M : ℝ) :=
      hLogInf.eventually_ge_atTop 25
    have hEvM : ∀ᶠ M : ℕ in Filter.atTop, 2 ≤ M := Filter.eventually_ge_atTop 2
    filter_upwards [hEvLog, hEvM] with M hLog25 hM2
    obtain ⟨T, hTsub, hTcard, hTfree⟩ := addRothNumber_spec (Finset.range M)
    have hRoth : (M : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) ≤
        (rothNumberNat M : ℝ) := Behrend.roth_lower_bound
    have hTcardEq : (T.card : ℝ) = (rothNumberNat M : ℝ) := by
      rw [hTcard]; rfl
    have hMPos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRothPos : 0 < (M : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) :=
      mul_pos hMPos (Real.exp_pos _)
    have hSqrt5 : 5 ≤ Real.sqrt (Real.log (M : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hDenomPos : 0 < 2 * Real.log (M : ℝ) - 4 * Real.sqrt (Real.log (M : ℝ)) := by
      have hSq : Real.sqrt (Real.log (M : ℝ)) * 5 ≤
          Real.sqrt (Real.log (M : ℝ)) * Real.sqrt (Real.log (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hSqrt5 (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (by linarith)] at hSq
      linarith
    have hTge2 : 2 ≤ T.card := by
      have hExpBound : (2 : ℝ) ≤ (M : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) := by
        have hLogPos : 0 < Real.log (M : ℝ) := by linarith
        have hExpLog : Real.log (M : ℝ) - 4 * Real.sqrt (Real.log (M : ℝ)) ≥ 5 := by
          have hSq : Real.sqrt (Real.log (M : ℝ)) * 5 ≤
              Real.sqrt (Real.log (M : ℝ)) * Real.sqrt (Real.log (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hSqrt5 (Real.sqrt_nonneg _)
          rw [Real.mul_self_sqrt (by linarith)] at hSq
          linarith
        have hMul : Real.log ((M : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ)))) =
            Real.log (M : ℝ) - 4 * Real.sqrt (Real.log (M : ℝ)) := by
          rw [Real.log_mul hMPos.ne' (Real.exp_pos _).ne', Real.log_exp]
          ring
        have hGeExp5 : Real.exp 5 ≤
            Real.exp (Real.log ((M : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))))) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_log hRothPos] at hGeExp5
        have hExp1 : (2 : ℝ) ≤ Real.exp 5 := by
          have h1 : (2 : ℝ) ≤ 5 + 1 := by norm_num
          exact le_trans h1 (Real.add_one_le_exp 5)
        exact le_trans hExp1 hGeExp5
      have hTreal : (2 : ℝ) ≤ (T.card : ℝ) := le_trans hExpBound (hTcardEq ▸ hRoth)
      exact_mod_cast hTreal
    have hBeh := hBehrend M hM2 T hTsub hTfree hTge2
    have hLogLB : 2 * Real.log (M : ℝ) - 4 * Real.sqrt (Real.log (M : ℝ)) ≤
        Real.log ((M * T.card : ℕ) : ℝ) := by
      have hTPos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hLogT : Real.log (M : ℝ) - 4 * Real.sqrt (Real.log (M : ℝ)) ≤ Real.log (T.card : ℝ) := by
        have h1 := Real.log_le_log hRothPos (hTcardEq ▸ hRoth)
        rw [Real.log_mul hMPos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        linarith
      push_cast
      rw [Real.log_mul hMPos.ne' hTPos.ne']
      linarith
    have hDrawNonneg : 0 ≤ S.sharedDraw {a, b, c} := S.sharedDraw_nonneg _
    have hMulLe : S.sharedDraw {a, b, c} *
        (2 * Real.log (M : ℝ) - 4 * Real.sqrt (Real.log (M : ℝ))) ≤
        P * Real.log (3 * (M : ℝ)) := by
      have h1 : S.sharedDraw {a, b, c} *
          (2 * Real.log (M : ℝ) - 4 * Real.sqrt (Real.log (M : ℝ))) ≤
          S.sharedDraw {a, b, c} * Real.log ((M * T.card : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hLogLB hDrawNonneg
      have h3M : ((3 * M : ℕ) : ℝ) = 3 * (M : ℝ) := by push_cast; ring
      rw [h3M] at hBeh
      exact h1.trans hBeh
    dsimp only [rhs]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hDenomPos).mpr hMulLe
  have hRatioTendsto :
      Filter.Tendsto
        (fun M : ℕ =>
          Real.log (3 * (M : ℝ)) / (2 * Real.log (M : ℝ) - 4 * Real.sqrt (Real.log (M : ℝ))))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hInvLog : Filter.Tendsto (fun M : ℕ => Real.log 3 / Real.log (M : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hLogInf
    have hInvSqrt : Filter.Tendsto (fun M : ℕ => 4 / Real.sqrt (Real.log (M : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hSqrtInf
    have hNum : Filter.Tendsto (fun M : ℕ => 1 + Real.log 3 / Real.log (M : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hInvLog
    have hDen : Filter.Tendsto (fun M : ℕ => 2 - 4 / Real.sqrt (Real.log (M : ℝ)))
        Filter.atTop (nhds 2) := by
      simpa using tendsto_const_nhds.sub hInvSqrt
    have hDiv := hNum.div hDen (by norm_num : (2 : ℝ) ≠ 0)
    refine hDiv.congr' ?_
    filter_upwards [hLogInf.eventually_ge_atTop 5] with M hLog1
    have hLogPos : 0 < Real.log (M : ℝ) := by linarith
    have hMPos : (0 : ℝ) < (M : ℝ) := by
      by_contra hLe
      have hM0 : (M : ℝ) = 0 := le_antisymm (not_lt.mp hLe) (Nat.cast_nonneg M)
      rw [hM0, Real.log_zero] at hLogPos
      linarith
    have hSqrtPos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hLogPos
    have hLog3M : Real.log (3 * (M : ℝ)) = Real.log 3 + Real.log (M : ℝ) :=
      Real.log_mul (by norm_num) hMPos.ne'
    have hSq : Real.sqrt (Real.log (M : ℝ)) * Real.sqrt (Real.log (M : ℝ)) = Real.log (M : ℝ) :=
      Real.mul_self_sqrt hLogPos.le
    have hSqPow : Real.sqrt (Real.log (M : ℝ)) ^ 2 = Real.log (M : ℝ) :=
      Real.sq_sqrt hLogPos.le
    dsimp only [Pi.div_apply]
    rw [hLog3M]
    have hDen1 : 2 - 4 / Real.sqrt (Real.log (M : ℝ)) ≠ 0 := by
      have h2 : 2 * Real.sqrt (Real.log (M : ℝ)) - 4 ≠ 0 := by
        have hLt : 4 < 2 * Real.sqrt (Real.log (M : ℝ)) := by
          have h4 : 2 < Real.sqrt (Real.log (M : ℝ)) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
          linarith
        linarith
      intro hZ
      apply h2
      have hEq : (2 - 4 / Real.sqrt (Real.log (M : ℝ))) * Real.sqrt (Real.log (M : ℝ)) = 0 := by
        rw [hZ, zero_mul]
      field_simp [hSqrtPos.ne'] at hEq
      exact hEq
    have hDen2 : 2 * Real.log (M : ℝ) - 4 * Real.sqrt (Real.log (M : ℝ)) ≠ 0 := by
      have hLt : 4 * Real.sqrt (Real.log (M : ℝ)) < 2 * Real.log (M : ℝ) := by
        have h1 : 2 < Real.sqrt (Real.log (M : ℝ)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        have hSq1 : 2 * Real.sqrt (Real.log (M : ℝ)) <
            Real.sqrt (Real.log (M : ℝ)) * Real.sqrt (Real.log (M : ℝ)) := by nlinarith
        rw [hSq] at hSq1
        linarith
      linarith
    rw [div_eq_div_iff hDen1 hDen2]
    field_simp [hLogPos.ne', hSqrtPos.ne']
    ring_nf
    simp only [hSqPow]
    ring
  have hRhsTendsto : Filter.Tendsto rhs Filter.atTop (nhds (P * (1 / 2))) :=
    tendsto_const_nhds.mul hRatioTendsto
  have hLim := le_of_tendsto_of_tendsto tendsto_const_nhds hRhsTendsto hEvBound
  linarith

/-- Semiring-level Behrend 3-AP triangle restriction for a `SpectralLabelSystem`:
each coding block of `M * T.card` edge-disjoint triangles on `3 * M` residues per observer
satisfies `diag {a,b,c} (M * |T|) ≤ diag {a,b} (3*M) * diag {b,c} (3*M) * diag {a,c} (3*M)`
in `R`. -/
def HasSemiringThreeAPRestriction {α : Type u} {R : ResourceOrder α}
    {U : Type v} [DecidableEq U] (sys : SpectralLabelSystem R U) (a b c : U) : Prop :=
  ∀ (M : ℕ), 2 ≤ M →
    ∀ T : Finset ℕ, T ⊆ Finset.range M → ThreeAPFree (T : Set ℕ) → 2 ≤ T.card →
      R.le (sys.diag {a, b, c} (M * T.card))
        (R.mul (R.mul (sys.diag {a, b} (3 * M)) (sys.diag {b, c} (3 * M)))
               (sys.diag {a, c} (3 * M)))

/-- **Semiring-to-Behrend Join (`SpectralLabelSystem.hasThreeAPTriangleBound_of_semiring`):**
takes `HasSemiringThreeAPRestriction` as a supplied premise (`threeAP_triangle_local_bijection`
separately proves the finite combinatorial bijection, not a concrete tensor restriction, and
`treeExpLabelSystem_not_threeAPRestriction` shows `HasSemiringThreeAPRestriction` is independent
of `SpectralLabelSystem`) and lowers it via `spectral_diag_log_scaling` at every spectral point
`Φ : SpectralPoint R` to `HasThreeAPTriangleBound (sys.toSharedLabelSystem Φ) a b c`. -/
theorem SpectralLabelSystem.hasThreeAPTriangleBound_of_semiring
    {α : Type u} {R : ResourceOrder α} {U : Type v} [DecidableEq U]
    (sys : SpectralLabelSystem R U) (Φ : SpectralPoint R) (a b c : U)
    (hRestr : HasSemiringThreeAPRestriction sys a b c) :
    HasThreeAPTriangleBound (sys.toSharedLabelSystem Φ) a b c := by
  intro M hM T hTsub hTfree hTcard
  have hMT1 : 1 ≤ M * T.card := by nlinarith
  have h3M1 : 1 ≤ 3 * M := by omega
  have hNeABC : ({a, b, c} : Finset U).Nonempty := Finset.insert_nonempty a _
  have hNeAB : ({a, b} : Finset U).Nonempty := Finset.insert_nonempty a _
  have hNeBC : ({b, c} : Finset U).Nonempty := Finset.insert_nonempty b _
  have hNeAC : ({a, c} : Finset U).Nonempty := Finset.insert_nonempty a _
  have hMono := Φ.mono (hRestr M hM T hTsub hTfree hTcard)
  rw [Φ.map_mul, Φ.map_mul] at hMono
  have hPosABC : 0 < Φ.eval (sys.diag {a, b, c} (M * T.card)) := by
    have h1 : 1 ≤ Φ.eval (sys.diag {a, b, c} (M * T.card)) := by
      simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hNeABC hMT1)
    linarith
  have hPosAB : 0 < Φ.eval (sys.diag {a, b} (3 * M)) := by
    have h1 : 1 ≤ Φ.eval (sys.diag {a, b} (3 * M)) := by
      simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hNeAB h3M1)
    linarith
  have hPosBC : 0 < Φ.eval (sys.diag {b, c} (3 * M)) := by
    have h1 : 1 ≤ Φ.eval (sys.diag {b, c} (3 * M)) := by
      simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hNeBC h3M1)
    linarith
  have hPosAC : 0 < Φ.eval (sys.diag {a, c} (3 * M)) := by
    have h1 : 1 ≤ Φ.eval (sys.diag {a, c} (3 * M)) := by
      simpa [Φ.map_one] using Φ.mono (sys.diag_one_le hNeAC h3M1)
    linarith
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog := Real.log_le_log hPosABC hMono
  rw [Real.log_mul (mul_pos hPosAB hPosBC).ne' hPosAC.ne',
      Real.log_mul hPosAB.ne' hPosBC.ne'] at hLog
  have hLogb : Real.logb 2 (Φ.eval (sys.diag {a, b, c} (M * T.card))) ≤
      Real.logb 2 (Φ.eval (sys.diag {a, b} (3 * M))) +
        Real.logb 2 (Φ.eval (sys.diag {b, c} (3 * M))) +
        Real.logb 2 (Φ.eval (sys.diag {a, c} (3 * M))) := by
    simpa [Real.logb, add_div] using div_le_div_of_nonneg_right hLog hLog2Pos.le
  rw [spectral_diag_log_scaling sys Φ hNeABC hMT1,
      spectral_diag_log_scaling sys Φ hNeAB h3M1,
      spectral_diag_log_scaling sys Φ hNeBC h3M1,
      spectral_diag_log_scaling sys Φ hNeAC h3M1] at hLogb
  have hDrawABC : (sys.toSharedLabelSystem Φ).sharedDraw {a, b, c} =
      Real.logb 2 (Φ.eval (sys.diag {a, b, c} 2)) := if_pos hNeABC
  have hWireAB : (sys.toSharedLabelSystem Φ).wire a b =
      Real.logb 2 (Φ.eval (sys.diag {a, b} 2)) := if_pos hNeAB
  have hWireBC : (sys.toSharedLabelSystem Φ).wire b c =
      Real.logb 2 (Φ.eval (sys.diag {b, c} 2)) := if_pos hNeBC
  have hWireAC : (sys.toSharedLabelSystem Φ).wire a c =
      Real.logb 2 (Φ.eval (sys.diag {a, c} 2)) := if_pos hNeAC
  rw [← hDrawABC, ← hWireAB, ← hWireBC, ← hWireAC] at hLogb
  have hScaled := mul_le_mul_of_nonneg_right hLogb hLog2Pos.le
  have hLogbMul : ∀ x : ℝ, Real.logb 2 x * Real.log 2 = Real.log x := fun x => by
    unfold Real.logb
    field_simp [hLog2Pos.ne']
  calc (sys.toSharedLabelSystem Φ).sharedDraw {a, b, c} * Real.log ((M * T.card : ℕ) : ℝ)
      = ((sys.toSharedLabelSystem Φ).sharedDraw {a, b, c} * Real.logb 2 ((M * T.card : ℕ) : ℝ)) *
          Real.log 2 := by rw [mul_assoc, hLogbMul]
    _ ≤ (Real.logb 2 (Φ.eval (sys.diag {a, b} 2)) * Real.logb 2 ((3 * M : ℕ) : ℝ) +
          Real.logb 2 (Φ.eval (sys.diag {b, c} 2)) * Real.logb 2 ((3 * M : ℕ) : ℝ) +
          Real.logb 2 (Φ.eval (sys.diag {a, c} 2)) * Real.logb 2 ((3 * M : ℕ) : ℝ)) *
          Real.log 2 := by
        simpa [hWireAB, hWireBC, hWireAC] using hScaled
    _ = ((sys.toSharedLabelSystem Φ).wire a b + (sys.toSharedLabelSystem Φ).wire b c +
          (sys.toSharedLabelSystem Φ).wire a c) * Real.log ((3 * M : ℕ) : ℝ) := by
        rw [← hWireAB, ← hWireBC, ← hWireAC]
        have h1 := hLogbMul ((3 * M : ℕ) : ℝ)
        calc ((sys.toSharedLabelSystem Φ).wire a b * Real.logb 2 ((3 * M : ℕ) : ℝ) +
              (sys.toSharedLabelSystem Φ).wire b c * Real.logb 2 ((3 * M : ℕ) : ℝ) +
              (sys.toSharedLabelSystem Φ).wire a c * Real.logb 2 ((3 * M : ℕ) : ℝ)) *
              Real.log 2
            = ((sys.toSharedLabelSystem Φ).wire a b + (sys.toSharedLabelSystem Φ).wire b c +
                (sys.toSharedLabelSystem Φ).wire a c) *
                (Real.logb 2 ((3 * M : ℕ) : ℝ) * Real.log 2) := by ring
          _ = ((sys.toSharedLabelSystem Φ).wire a b + (sys.toSharedLabelSystem Φ).wire b c +
                (sys.toSharedLabelSystem Φ).wire a c) * Real.log ((3 * M : ℕ) : ℝ) := by rw [h1]

/-- **End-to-End Semiring-to-Half-Perimeter Bound:**
under `HasSemiringThreeAPRestriction`, the induced `SharedLabelSystem` at every spectral point
`Φ` satisfies `δ({a,b,c}) ≤ (wire a b + wire b c + wire a c) / 2`. -/
theorem SpectralLabelSystem.sharedDraw_triple_le_half_perimeter_of_semiring
    {α : Type u} {R : ResourceOrder α} {U : Type v} [DecidableEq U]
    (sys : SpectralLabelSystem R U) (Φ : SpectralPoint R) (a b c : U)
    (hRestr : HasSemiringThreeAPRestriction sys a b c) :
    (sys.toSharedLabelSystem Φ).sharedDraw {a, b, c} ≤
      ((sys.toSharedLabelSystem Φ).wire a b + (sys.toSharedLabelSystem Φ).wire b c +
        (sys.toSharedLabelSystem Φ).wire a c) / 2 :=
  sharedDraw_triple_le_half_perimeter (sys.toSharedLabelSystem Φ) a b c
    (sys.hasThreeAPTriangleBound_of_semiring Φ a b c hRestr)

/-- Independent countermodel showing `HasSemiringThreeAPRestriction` is a non-trivial premise
not implied by `SpectralLabelSystem`: `diag A q = fun _ => if A.Nonempty then q ^ (A.card - 1) else 0`
over `finNatResourceOrder 1` on `Fin 3`. -/
def treeExpLabelSystem : SpectralLabelSystem (finNatResourceOrder 1) (Fin 3) where
  diag A q := fun _ => if A.Nonempty then q ^ (A.card - 1) else 0
  diag_singleton_le u {q} _ := fun _ => by simp [finNatResourceOrder]
  diag_one_le {A q} hA hq := fun _ => by
    rw [if_pos hA]
    exact Nat.one_le_pow _ _ hq
  diag_one_le_one {A} hA := fun _ => by
    rw [if_pos hA]
    simp [finNatResourceOrder]
  diag_mul_alphabet {A q₁ q₂} hA _ _ := by
    simp only [if_pos hA, mul_pow]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  diag_mono_alphabet {A q₁ q₂} hA _ hq := fun _ => by
    rw [if_pos hA, if_pos hA]
    exact Nat.pow_le_pow_left hq _
  diag_mono_sites {A B q} hA hAB hq := fun _ => by
    have hB : B.Nonempty := hA.mono hAB
    rw [if_pos hA, if_pos hB]
    exact Nat.pow_le_pow_right hq (Nat.sub_le_sub_right (Finset.card_le_card hAB) 1)
  diag_glue {A B q} hInter hq := fun _ => by
    have hA : A.Nonempty := hInter.mono Finset.inter_subset_left
    have hB : B.Nonempty := hInter.mono Finset.inter_subset_right
    have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
    rw [if_pos hAB, if_pos hA, if_pos hB]
    change q ^ ((A ∪ B).card - 1) ≤ q ^ (A.card - 1) * q ^ (B.card - 1)
    rw [← pow_add]
    apply Nat.pow_le_pow_right hq
    have hUnion := Finset.card_union_add_card_inter A B
    have hInterPos : 1 ≤ (A ∩ B).card := hInter.card_pos
    have hAPos : 1 ≤ A.card := hA.card_pos
    have hBPos : 1 ≤ B.card := hB.card_pos
    omega

theorem treeExpLabelSystem_wire_eq_one {u v : Fin 3} (huv : u ≠ v) :
    (treeExpLabelSystem.toSharedLabelSystem (finNatCoordSpectralPoint 0)).wire u v = 1 := by
  have hNe : ({u, v} : Finset (Fin 3)).Nonempty := Finset.insert_nonempty u _
  change (if ({u, v} : Finset (Fin 3)).Nonempty then
    Real.logb 2 ((finNatCoordSpectralPoint 0).eval (treeExpLabelSystem.diag {u, v} 2)) else 0) = 1
  rw [if_pos hNe]
  have hCard : ({u, v} : Finset (Fin 3)).card = 2 := Finset.card_pair huv
  simp [treeExpLabelSystem, finNatCoordSpectralPoint, hNe, hCard]

theorem treeExpLabelSystem_triple_eq_two :
    (treeExpLabelSystem.toSharedLabelSystem (finNatCoordSpectralPoint 0)).sharedDraw
      ({0, 1, 2} : Finset (Fin 3)) = 2 := by
  have hNe : ({0, 1, 2} : Finset (Fin 3)).Nonempty := Finset.insert_nonempty 0 _
  change (if ({0, 1, 2} : Finset (Fin 3)).Nonempty then
    Real.logb 2 ((finNatCoordSpectralPoint 0).eval
      (treeExpLabelSystem.diag ({0, 1, 2} : Finset (Fin 3)) 2)) else 0) = 2
  rw [if_pos hNe]
  have hCard : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  simp only [treeExpLabelSystem, finNatCoordSpectralPoint, if_pos hNe, hCard]
  norm_num
  unfold Real.logb
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  have hLog2Ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp [hLog2Ne]
  norm_num

/-- `treeExpLabelSystem` fails `HasSemiringThreeAPRestriction` on `{0, 1, 2}`, proving that
`HasSemiringThreeAPRestriction` is a non-trivial hypothesis not implied by `SpectralLabelSystem`. -/
theorem treeExpLabelSystem_not_threeAPRestriction :
    ¬ HasSemiringThreeAPRestriction treeExpLabelSystem (0 : Fin 3) 1 2 := by
  intro hRestr
  have hBound := treeExpLabelSystem.sharedDraw_triple_le_half_perimeter_of_semiring
    (finNatCoordSpectralPoint 0) 0 1 2 hRestr
  have h01 : (treeExpLabelSystem.toSharedLabelSystem
      (finNatCoordSpectralPoint 0)).wire 0 1 = 1 :=
    treeExpLabelSystem_wire_eq_one (by decide)
  have h12 : (treeExpLabelSystem.toSharedLabelSystem
      (finNatCoordSpectralPoint 0)).wire 1 2 = 1 :=
    treeExpLabelSystem_wire_eq_one (by decide)
  have h02 : (treeExpLabelSystem.toSharedLabelSystem
      (finNatCoordSpectralPoint 0)).wire 0 2 = 1 :=
    treeExpLabelSystem_wire_eq_one (by decide)
  rw [treeExpLabelSystem_triple_eq_two, h01, h12, h02] at hBound
  linarith

/-! ## 6. Exact Classical Steiner (`√3`) vs. Conditional Coded Upper Bound (`≤ 3/2`) Separation & Viability Window -/

/-- First vertex `(0, 0)` of the unit equilateral triangle. -/
noncomputable def eqTriV₁ : Fin 2 → ℝ := ![0, 0]

/-- Second vertex `(1, 0)` of the unit equilateral triangle. -/
noncomputable def eqTriV₂ : Fin 2 → ℝ := ![1, 0]

/-- Third vertex `(1/2, √3/2)` of the unit equilateral triangle. -/
noncomputable def eqTriV₃ : Fin 2 → ℝ := ![1 / 2, Real.sqrt 3 / 2]

/-- Fermat–Torricelli Steiner hub `(1/2, √3/6)` of the unit equilateral triangle. -/
noncomputable def eqTriFermat : Fin 2 → ℝ := ![1 / 2, Real.sqrt 3 / 6]

theorem eqTri_side_12 : euclidDist eqTriV₁ eqTriV₂ = 1 := by
  simp [euclidDist, eqTriV₁, eqTriV₂]

theorem eqTri_side_23 : euclidDist eqTriV₂ eqTriV₃ = 1 := by
  unfold euclidDist eqTriV₂ eqTriV₃
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ((1 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2 = 1 by
        ring_nf; rw [h3]; norm_num, Real.sqrt_one]

theorem eqTri_side_13 : euclidDist eqTriV₁ eqTriV₃ = 1 := by
  unfold euclidDist eqTriV₁ eqTriV₃
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ((0 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2 = 1 by
        ring_nf; rw [h3]; norm_num, Real.sqrt_one]

/-- **Classical Steiner Lower Bound (`equilateral_steiner_ge_sqrt_three`):**
for ANY Steiner point `x ∈ ℝ²`, the classical Steiner tree wire to `{eqTriV₁, eqTriV₂, eqTriV₃}`
is at least `√3` (proved via Cauchy–Schwarz with three unit vectors summing to `0`). -/
theorem equilateral_steiner_ge_sqrt_three (x : Fin 2 → ℝ) :
    Real.sqrt 3 ≤ euclidDist eqTriV₁ x + euclidDist eqTriV₂ x + euclidDist eqTriV₃ x := by
  have hDotBound : ∀ (a b e₀ e₁ : ℝ), e₀ ^ 2 + e₁ ^ 2 = 1 →
      a * e₀ + b * e₁ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    intro a b e₀ e₁ hUnit
    by_cases hPos : 0 ≤ a * e₀ + b * e₁
    · apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (a * e₁ - b * e₀)]
    · exact le_trans (not_le.mp hPos).le (Real.sqrt_nonneg _)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu1 : (-Real.sqrt 3 / 2) ^ 2 + (-1 / 2 : ℝ) ^ 2 = 1 := by
    ring_nf; rw [h3]; norm_num
  have hu2 : (Real.sqrt 3 / 2) ^ 2 + (-1 / 2 : ℝ) ^ 2 = 1 := by
    ring_nf; rw [h3]; norm_num
  have hu3 : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
  have h1 := hDotBound (eqTriV₁ 0 - x 0) (eqTriV₁ 1 - x 1) (-Real.sqrt 3 / 2) (-1 / 2) hu1
  have h2 := hDotBound (eqTriV₂ 0 - x 0) (eqTriV₂ 1 - x 1) (Real.sqrt 3 / 2) (-1 / 2) hu2
  have h3d := hDotBound (eqTriV₃ 0 - x 0) (eqTriV₃ 1 - x 1) 0 1 hu3
  change _ ≤ euclidDist eqTriV₁ x at h1
  change _ ≤ euclidDist eqTriV₂ x at h2
  change _ ≤ euclidDist eqTriV₃ x at h3d
  have hSum :
      (eqTriV₁ 0 - x 0) * (-Real.sqrt 3 / 2) + (eqTriV₁ 1 - x 1) * (-1 / 2) +
      ((eqTriV₂ 0 - x 0) * (Real.sqrt 3 / 2) + (eqTriV₂ 1 - x 1) * (-1 / 2)) +
      ((eqTriV₃ 0 - x 0) * 0 + (eqTriV₃ 1 - x 1) * 1) = Real.sqrt 3 := by
    simp only [eqTriV₁, eqTriV₂, eqTriV₃, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  linarith

/-- **Attainment at Fermat–Torricelli Hub (`equilateral_steiner_attained`):**
`eqTriFermat` attains the exact classical Steiner minimum `√3`. -/
theorem equilateral_steiner_attained :
    euclidDist eqTriV₁ eqTriFermat + euclidDist eqTriV₂ eqTriFermat +
      euclidDist eqTriV₃ eqTriFermat = Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hSqrt3Nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hd1 : euclidDist eqTriV₁ eqTriFermat = Real.sqrt 3 / 3 := by
    unfold euclidDist eqTriV₁ eqTriFermat
    have hEq : ((0 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 6) ^ 2 =
        (Real.sqrt 3 / 3) ^ 2 := by
      ring_nf; rw [h3]; norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hEq, Real.sqrt_sq (by positivity)]
  have hd2 : euclidDist eqTriV₂ eqTriFermat = Real.sqrt 3 / 3 := by
    unfold euclidDist eqTriV₂ eqTriFermat
    have hEq : ((1 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 6) ^ 2 =
        (Real.sqrt 3 / 3) ^ 2 := by
      ring_nf; rw [h3]; norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hEq, Real.sqrt_sq (by positivity)]
  have hd3 : euclidDist eqTriV₃ eqTriFermat = Real.sqrt 3 / 3 := by
    unfold euclidDist eqTriV₃ eqTriFermat
    have hEq : ((1 / 2 : ℝ) - 1 / 2) ^ 2 + (Real.sqrt 3 / 2 - Real.sqrt 3 / 6) ^ 2 =
        (Real.sqrt 3 / 3) ^ 2 := by
      ring_nf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hEq, Real.sqrt_sq (by positivity)]
  rw [hd1, hd2, hd3]
  ring

/-- **Strict Separation (`coded_vs_steiner_strict_separation`):**
on the unit equilateral triangle `{eqTriV₁, eqTriV₂, eqTriV₃}`, any Behrend-coded system
matching Euclidean wires satisfies the upper bound `δ({v₁, v₂, v₃}) ≤ 3/2 < √3 ≤ Steiner(x)`
for every classical Steiner hub `x` (while Euclidean projection width gives the exact value
`projWidth {v₁, v₂, v₃} = 3/2` and Euclidean diameter `euclidDiamLabelSystem` gives `1 < 3/2`),
and the minimum Steiner wire `√3` is strictly below the 2-edge spanning tree `2`. -/
theorem coded_vs_steiner_strict_separation [DecidableEq (Fin 2 → ℝ)]
    (S : SharedLabelSystem (Fin 2 → ℝ))
    (hBehrend : HasThreeAPTriangleBound S eqTriV₁ eqTriV₂ eqTriV₃)
    (hW12 : S.wire eqTriV₁ eqTriV₂ = euclidDist eqTriV₁ eqTriV₂)
    (hW23 : S.wire eqTriV₂ eqTriV₃ = euclidDist eqTriV₂ eqTriV₃)
    (hW13 : S.wire eqTriV₁ eqTriV₃ = euclidDist eqTriV₁ eqTriV₃)
    (x : Fin 2 → ℝ) :
    S.sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃} ≤ (3 / 2 : ℝ) ∧
      (3 / 2 : ℝ) < Real.sqrt 3 ∧
      Real.sqrt 3 ≤ euclidDist eqTriV₁ x + euclidDist eqTriV₂ x + euclidDist eqTriV₃ x ∧
      Real.sqrt 3 < 2 := by
  have hCoded : S.sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃} ≤ (3 / 2 : ℝ) := by
    have hP := sharedDraw_triple_le_half_perimeter S eqTriV₁ eqTriV₂ eqTriV₃ hBehrend
    rw [hW12, hW23, hW13, eqTri_side_12, eqTri_side_23, eqTri_side_13] at hP
    linarith
  have hSep1 : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hSep2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hCoded, hSep1, equilateral_steiner_ge_sqrt_three x, hSep2⟩

/-- **Viability Separation Window (`coded_viable_where_steiner_breaches_floor`):**
for any viability reserve floor `floor` and initial reserve `res` in the window
`[floor + 3/2, floor + √3)`:
1. The first two conjuncts compare **one withdrawal** from `res`: the Behrend-coded protocol
   preserves `floor ≤ res - δ({v₁,v₂,v₃})`, whereas every classical Steiner hub `x` strictly
   breaches `floor` (`res - Steiner(x) < floor`).
2. The third conjunct models the **repeated process with `3/2` replenishment per step**
   (`r' = r + (3/2 - δ({v₁,v₂,v₃}))`), certifying eternal `Becoming.Viability.Kernel` from
   every `r₀ ≥ floor` via `OperationalSpace.Willems.RelDissipative.sublevel_certifies_kernel`. -/
theorem coded_viable_where_steiner_breaches_floor [DecidableEq (Fin 2 → ℝ)]
    (S : SharedLabelSystem (Fin 2 → ℝ))
    (hBehrend : HasThreeAPTriangleBound S eqTriV₁ eqTriV₂ eqTriV₃)
    (hW12 : S.wire eqTriV₁ eqTriV₂ = euclidDist eqTriV₁ eqTriV₂)
    (hW23 : S.wire eqTriV₂ eqTriV₃ = euclidDist eqTriV₂ eqTriV₃)
    (hW13 : S.wire eqTriV₁ eqTriV₃ = euclidDist eqTriV₁ eqTriV₃)
    (floor res : ℝ) (hWindowLow : floor + 3 / 2 ≤ res) (hWindowHigh : res < floor + Real.sqrt 3) :
    (floor ≤ res - S.sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃}) ∧
      (∀ x : Fin 2 → ℝ,
        res - (euclidDist eqTriV₁ x + euclidDist eqTriV₂ x + euclidDist eqTriV₃ x) < floor) ∧
      (let R : OperationalSpace.Willems.RelDissipative ℝ ℝ ℝ :=
        { step := fun r _ r' => r' = r + (3 / 2 - S.sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃})
          out := fun _ u => u
          storage := fun r => floor - r
          supplyRate := fun _ _ => S.sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃} - 3 / 2
          dissipative := fun _ _ _ hr' => by linarith }
       ∀ r₀ : ℝ, floor ≤ r₀ →
         Becoming.Viability.Kernel (R.toProcess (fun _ _ => True)) (fun r => floor ≤ r) r₀) := by
  have hSep := coded_vs_steiner_strict_separation S hBehrend hW12 hW23 hW13 eqTriFermat
  refine ⟨by linarith [hSep.1], fun x => ?_, ?_⟩
  · have hSteiner := equilateral_steiner_ge_sqrt_three x
    linarith
  · intro R r₀ hr₀
    have hSupply : ∀ r u, True → R.supplyRate u (R.out r u) ≤ 0 := by
      intro _ _ _
      change S.sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃} - 3 / 2 ≤ 0
      linarith [hSep.1]
    have hGuard : ∀ r, R.storage r ≤ 0 → floor ≤ r := fun r hr => by
      change floor - r ≤ 0 at hr
      linarith
    exact R.sublevel_certifies_kernel 0 hSupply hGuard (by change floor - r₀ ≤ 0; linarith)

/-! ## 7. Euclidean-Diameter Counterexample (`SharedLabelSystem` + `HasThreeAPTriangleBound` ≠ Equality) -/

/-- Euclidean diameter of a finite subset `A ⊆ ℝ²` (`0` when `A = ∅`). -/
noncomputable def euclidDiam [DecidableEq (Fin 2 → ℝ)] (A : Finset (Fin 2 → ℝ)) : ℝ :=
  if hNe : A.Nonempty then
    (A ×ˢ A).sup' (hNe.product hNe) (fun p => euclidDist p.1 p.2)
  else 0

/-- Euclidean diameter as a `SharedLabelSystem` on `Fin 2 → ℝ`. -/
noncomputable def euclidDiamLabelSystem [DecidableEq (Fin 2 → ℝ)] :
    SharedLabelSystem (Fin 2 → ℝ) where
  sharedDraw := euclidDiam
  empty_zero := by simp [euclidDiam]
  singleton_zero u := by
    have hNe : ({u} : Finset (Fin 2 → ℝ)).Nonempty := Finset.singleton_nonempty u
    unfold euclidDiam
    rw [dif_pos hNe]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun p hp => ?_
      rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_singleton] at hp
      rcases p with ⟨x, y⟩
      dsimp only at hp
      rw [hp.1, hp.2, euclidDist_self]
    · have hMem : (u, u) ∈ ({u} ×ˢ {u} : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :=
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, Finset.mem_singleton_self u⟩
      have h0 := Finset.le_sup' (f := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist p.1 p.2) hMem
      rw [euclidDist_self] at h0
      exact h0
  mono {A B} hAB := by
    by_cases hA : A.Nonempty
    · have hB : B.Nonempty := hA.mono hAB
      unfold euclidDiam
      rw [dif_pos hA, dif_pos hB]
      refine Finset.sup'_le _ _ fun p hp => ?_
      rw [Finset.mem_product] at hp
      exact Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2)
        (b := p) (Finset.mem_product.mpr ⟨hAB hp.1, hAB hp.2⟩)
    · unfold euclidDiam
      rw [dif_neg hA]
      by_cases hB : B.Nonempty
      · rw [dif_pos hB]
        obtain ⟨b, hb⟩ := hB
        have hMem : (b, b) ∈ B ×ˢ B := Finset.mem_product.mpr ⟨hb, hb⟩
        have h0 := Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2) hMem
        rw [euclidDist_self] at h0
        exact h0
      · rw [dif_neg hB]
  gluing {A B} hInter := by
    obtain ⟨z, hz⟩ := hInter
    rw [Finset.mem_inter] at hz
    have hA : A.Nonempty := ⟨z, hz.1⟩
    have hB : B.Nonempty := ⟨z, hz.2⟩
    have hAB : (A ∪ B).Nonempty := ⟨z, Finset.mem_union_left B hz.1⟩
    have hANonneg : 0 ≤ euclidDiam A := by
      unfold euclidDiam
      rw [dif_pos hA]
      have hMem : (z, z) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨hz.1, hz.1⟩
      have h0 := Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2) hMem
      rw [euclidDist_self] at h0
      exact h0
    have hBNonneg : 0 ≤ euclidDiam B := by
      unfold euclidDiam
      rw [dif_pos hB]
      have hMem : (z, z) ∈ B ×ˢ B := Finset.mem_product.mpr ⟨hz.2, hz.2⟩
      have h0 := Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2) hMem
      rw [euclidDist_self] at h0
      exact h0
    unfold euclidDiam
    rw [dif_pos hAB, dif_pos hA, dif_pos hB]
    refine Finset.sup'_le _ _ fun p hp => ?_
    rw [Finset.mem_product, Finset.mem_union, Finset.mem_union] at hp
    rcases p with ⟨x, y⟩
    dsimp only at hp ⊢
    rcases hp.1 with hxA | hxB <;> rcases hp.2 with hyA | hyB
    · have hLe := Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2)
        (b := (x, y)) (Finset.mem_product.mpr ⟨hxA, hyA⟩)
      unfold euclidDiam at hBNonneg
      rw [dif_pos hB] at hBNonneg
      linarith
    · have hxz := Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2)
        (b := (x, z)) (Finset.mem_product.mpr ⟨hxA, hz.1⟩)
      have hzy := Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2)
        (b := (z, y)) (Finset.mem_product.mpr ⟨hz.2, hyB⟩)
      exact (euclidDist_triangle x y z).trans (add_le_add hxz hzy)
    · have hxz := Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2)
        (b := (x, z)) (Finset.mem_product.mpr ⟨hxB, hz.2⟩)
      have hzy := Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2)
        (b := (z, y)) (Finset.mem_product.mpr ⟨hz.1, hyA⟩)
      have hTri := (euclidDist_triangle x y z).trans (add_le_add hxz hzy)
      linarith
    · have hLe := Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2)
        (b := (x, y)) (Finset.mem_product.mpr ⟨hxB, hyB⟩)
      unfold euclidDiam at hANonneg
      rw [dif_pos hA] at hANonneg
      linarith

/-- On every pair `{x, y}`, `euclidDiamLabelSystem.wire x y = euclidDist x y`. -/
theorem euclidDiamLabelSystem_wire [DecidableEq (Fin 2 → ℝ)] (x y : Fin 2 → ℝ) :
    euclidDiamLabelSystem.wire x y = euclidDist x y := by
  change euclidDiam {x, y} = euclidDist x y
  have hNe : ({x, y} : Finset (Fin 2 → ℝ)).Nonempty := Finset.insert_nonempty x _
  unfold euclidDiam
  rw [dif_pos hNe]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun p hp => ?_
    rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_insert, Finset.mem_singleton] at hp
    rcases p with ⟨a, b⟩
    dsimp only at hp ⊢
    rcases hp.1 with rfl | rfl <;> rcases hp.2 with rfl | rfl
    · rw [euclidDist_self]; exact euclidDist_nonneg _ _
    · exact le_rfl
    · rw [euclidDist_symm]
    · rw [euclidDist_self]; exact euclidDist_nonneg _ _
  · have hMem : (x, y) ∈ ({x, y} ×ˢ {x, y} : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :=
      Finset.mem_product.mpr ⟨Finset.mem_insert_self x _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
    exact Finset.le_sup' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2) hMem

/-- **Strict Gap Counterexample (`euclidDiam_eqTri_eq_one`):**
on the unit equilateral triangle `{eqTriV₁, eqTriV₂, eqTriV₃}`, `euclidDiamLabelSystem` has
`sharedDraw = 1` (strictly below the half-perimeter `3 / 2`). -/
theorem euclidDiam_eqTri_eq_one [DecidableEq (Fin 2 → ℝ)] :
    euclidDiamLabelSystem.sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃} = 1 := by
  change euclidDiam {eqTriV₁, eqTriV₂, eqTriV₃} = 1
  have hNe : ({eqTriV₁, eqTriV₂, eqTriV₃} : Finset (Fin 2 → ℝ)).Nonempty :=
    Finset.insert_nonempty eqTriV₁ _
  unfold euclidDiam
  rw [dif_pos hNe]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun p hp => ?_
    rw [Finset.mem_product] at hp
    rcases p with ⟨a, b⟩
    dsimp only at hp ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp.1 with rfl | rfl | rfl <;> rcases hp.2 with rfl | rfl | rfl
    · simp [euclidDist_self]
    · rw [eqTri_side_12]
    · rw [eqTri_side_13]
    · rw [euclidDist_symm, eqTri_side_12]
    · simp [euclidDist_self]
    · rw [eqTri_side_23]
    · rw [euclidDist_symm, eqTri_side_13]
    · rw [euclidDist_symm, eqTri_side_23]
    · simp [euclidDist_self]
  · have hMem : (eqTriV₁, eqTriV₂) ∈
        ({eqTriV₁, eqTriV₂, eqTriV₃} ×ˢ {eqTriV₁, eqTriV₂, eqTriV₃} :
          Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :=
      Finset.mem_product.mpr ⟨by simp, by simp⟩
    have hLe := Finset.le_sup'
      (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => euclidDist q.1 q.2) hMem
    simpa [eqTri_side_12] using hLe

theorem euclidDiam_eqTri_lt_three_halves [DecidableEq (Fin 2 → ℝ)] :
    euclidDiamLabelSystem.sharedDraw {eqTriV₁, eqTriV₂, eqTriV₃} < 3 / 2 := by
  rw [euclidDiam_eqTri_eq_one]
  norm_num

/-- `euclidDiamLabelSystem` satisfies `HasThreeAPTriangleBound` on `{eqTriV₁, eqTriV₂, eqTriV₃}`,
demonstrating that `SharedLabelSystem + HasThreeAPTriangleBound` yields the Behrend upper bound
`sharedDraw ≤ P / 2` without forcing `sharedDraw = P / 2`. -/
theorem euclidDiamLabelSystem_threeAPTriangleBound [DecidableEq (Fin 2 → ℝ)] :
    HasThreeAPTriangleBound euclidDiamLabelSystem eqTriV₁ eqTriV₂ eqTriV₃ := by
  intro M hM T hTsub _ hTcard
  rw [euclidDiam_eqTri_eq_one, euclidDiamLabelSystem_wire, euclidDiamLabelSystem_wire,
      euclidDiamLabelSystem_wire, eqTri_side_12, eqTri_side_23, eqTri_side_13]
  have hCardLe : T.card ≤ M := (Finset.card_le_card hTsub).trans (Finset.card_range M).le
  have hPowNat : M * T.card ≤ (3 * M) ^ 3 := by
    calc M * T.card ≤ M * M := Nat.mul_le_mul_left M hCardLe
      _ ≤ 27 * M * M * M := by nlinarith
      _ = (3 * M) ^ 3 := by ring
  have hPosL : (0 : ℝ) < ((M * T.card : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 0 < M * T.card)
  have hLeR : ((M * T.card : ℕ) : ℝ) ≤ ((3 * M : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hPowNat
  have hLog := Real.log_le_log hPosL hLeR
  rw [Real.log_pow] at hLog
  norm_num at hLog
  push_cast
  linarith

end ResourceSpectrum.SharedObservationGeometry
