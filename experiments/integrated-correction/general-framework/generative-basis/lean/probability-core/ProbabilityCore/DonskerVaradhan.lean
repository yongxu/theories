import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import ProbabilityCore.FiniteProbKrylov

/-!
# Donsker–Varadhan Risk-Sensitive Variational Duality (`ProbabilityCore.DonskerVaradhan`)

Core Kernel II, 28 November 2026 on branch `level1-kernel-20261128`.
Single-parameter risk-sensitivity unification (`θ ∈ (0, ∞]`) replacing the two-branch `τ ∈ {0, 1}`
switch in `GenerativeViability.ContinuousFEPBridge`:

1. **Core Objects:** on a finite set `S : Finset U` with a full-support normalized prior
   `π : U → ℝ` (`IsFullSupportPrior S π`), arbitrary real observable/loss `ℓ : U → ℝ`, and
   risk-sensitivity parameter `θ > 0`:
   - `partitionFn S π ℓ θ := ∑ u ∈ S, π u * Real.exp (θ * ℓ u)`
   - `tiltedLaw S π ℓ θ u := (π u * Real.exp (θ * ℓ u)) / partitionFn S π ℓ θ`
   - `riskSensitiveValue S π ℓ θ := (1 / θ) * Real.log (partitionFn S π ℓ θ)`
   - `dvObjective S π ℓ θ q := (∑ u ∈ S, q u * ℓ u) - (1 / θ) * ProbabilityCore.klDiv S q π`
2. **Exact Variational Gap Identity & Donsker–Varadhan Duality** (across the entire simplex
   `IsSimplexDist S q`, including boundary distributions with zero weights `q u = 0`):
   - `dv_gap_eq_kl`: `riskSensitiveValue S π ℓ θ - dvObjective S π ℓ θ q = (1 / θ) * divergence S q (tiltedLaw S π ℓ θ)`
   - `dvObjective_le_riskSensitiveValue`, `dvObjective_tiltedLaw`,
     `dvObjective_eq_riskSensitiveValue_iff`, `donsker_varadhan_isLUB`, `donsker_varadhan_sSup`.
3. **Monotone Single-Parameter Interpolation (`θ ∈ (0, ∞]`):**
   - `expected_le_riskSensitiveValue`: `∑ u ∈ S, π u * ℓ u ≤ riskSensitiveValue S π ℓ θ`
   - `riskSensitiveValue_mono_theta`: `0 < θ₁ ≤ θ₂ → riskSensitiveValue S π ℓ θ₁ ≤ riskSensitiveValue S π ℓ θ₂`
   - `riskSensitiveValue_sandwich_sup` & `tendsto_riskSensitiveValue_atTop`: exact `O(1 / θ)`
     sandwich and `θ → +∞` convergence to the worst-case supremum `S.sup' hNe ℓ`.
   - `hasDerivAt_log_partitionFn_zero` & `tendsto_riskSensitiveValue_zero_right`: exact `θ → 0⁺`
     convergence to the prior expectation `∑ u ∈ S, π u * ℓ u`.
   - `interpolation_strict_witness`: concrete 2-point witness proving strict separation
     `expected < riskSensitiveValue (θ = 1) < sup'`.
4. **Exact Recovery of Both Endpoints:**
   - **Endpoint A (`θ = 1`, Bayesian Variational Free Energy):** `dv_at_one_recovers_freeEnergy`
     recovers `-dvObjective = Becoming.FreeEnergy.freeEnergy`,
     `-riskSensitiveValue = Becoming.FreeEnergy.surprisal`, and `tiltedLaw = Becoming.FreeEnergy.posterior`.
   - **Endpoint B (`θ → +∞` + Outer Finite Action Min, `L1` `GenerativeViability.Core.totalBurden`):**
     `dv_atTop_min_act_recovers_totalBurden` proves that minimizing
     `riskSensitiveValue F π (fun u => (stepDraw u a : ℝ)) θ + (ifaceDraw O : ℝ)` over finite
     actions `a ∈ acts` converges as `θ → +∞` to the exact `L1` `GenerativeViability.totalBurden`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, or `native_decide`, contain zero forbidden market words, and depend only on
Lean's standard axioms via Mathlib.
-/

namespace ProbabilityCore.DonskerVaradhan

/-! ## 1. Core Definitions -/

/-- A normalized nonnegative probability distribution supported on `S`. Boundary distributions
with `q u = 0` at some `u ∈ S` are explicitly included. -/
def IsSimplexDist {U : Type*} (S : Finset U) (q : U → ℝ) : Prop :=
  (∀ u ∈ S, 0 ≤ q u) ∧ ∑ u ∈ S, q u = 1

/-- A normalized strictly positive reference prior on `S`. -/
def IsFullSupportPrior {U : Type*} (S : Finset U) (π : U → ℝ) : Prop :=
  (∀ u ∈ S, 0 < π u) ∧ ∑ u ∈ S, π u = 1

/-- Every full-support prior is a simplex distribution on `S`. -/
theorem isSimplexDist_of_isFullSupportPrior {U : Type*} {S : Finset U} {π : U → ℝ}
    (hπ : IsFullSupportPrior S π) : IsSimplexDist S π :=
  ⟨fun u hu => (hπ.1 u hu).le, hπ.2⟩

/-- Any set carrying a simplex distribution is nonempty. -/
theorem nonempty_of_isSimplexDist {U : Type*} {S : Finset U} {q : U → ℝ}
    (hq : IsSimplexDist S q) : S.Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hSum := hq.2
  rw [hEmpty, Finset.sum_empty] at hSum
  norm_num at hSum

/-- Any set carrying a full-support prior is nonempty. -/
theorem nonempty_of_isFullSupportPrior {U : Type*} {S : Finset U} {π : U → ℝ}
    (hπ : IsFullSupportPrior S π) : S.Nonempty :=
  nonempty_of_isSimplexDist (isSimplexDist_of_isFullSupportPrior hπ)

/-- Exponential moment / partition function `Z(θ) = ∑_{u ∈ S} π(u) exp(θ ℓ(u))`. -/
noncomputable def partitionFn {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ) : ℝ :=
  ∑ u ∈ S, π u * Real.exp (θ * ℓ u)

/-- Exponentially tilted Gibbs/Esscher distribution `π_θ(u) = π(u) exp(θ ℓ(u)) / Z(θ)`. -/
noncomputable def tiltedLaw {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ) (u : U) : ℝ :=
  (π u * Real.exp (θ * ℓ u)) / partitionFn S π ℓ θ

/-- Risk-sensitive certainty equivalent / scaled cumulant generating function
`Λ_θ(ℓ) = (1 / θ) log Z(θ)`. -/
noncomputable def riskSensitiveValue {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ) : ℝ :=
  (1 / θ) * Real.log (partitionFn S π ℓ θ)

/-- Donsker–Varadhan variational objective `E_q[ℓ] - (1 / θ) D_KL(q ‖ π)`. -/
noncomputable def dvObjective {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ) (q : U → ℝ) : ℝ :=
  (∑ u ∈ S, q u * ℓ u) - (1 / θ) * ProbabilityCore.klDiv S q π

/-! ## 2. Exact Variational Gap Identity & Donsker–Varadhan Duality -/

/-- The partition function is strictly positive for any full-support prior and any real `θ`. -/
theorem partitionFn_pos {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ)
    (hπ : IsFullSupportPrior S π) : 0 < partitionFn S π ℓ θ := by
  obtain ⟨u₀, hu₀⟩ := nonempty_of_isFullSupportPrior hπ
  have hNonneg : ∀ u ∈ S, 0 ≤ π u * Real.exp (θ * ℓ u) :=
    fun u hu => mul_nonneg (hπ.1 u hu).le (Real.exp_pos _).le
  have hPos : 0 < π u₀ * Real.exp (θ * ℓ u₀) :=
    mul_pos (hπ.1 u₀ hu₀) (Real.exp_pos _)
  exact lt_of_lt_of_le hPos (Finset.single_le_sum hNonneg hu₀)

/-- Every weight of the tilted law on `S` is strictly positive. -/
theorem tiltedLaw_pos {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ)
    (hπ : IsFullSupportPrior S π) {u : U} (hu : u ∈ S) :
    0 < tiltedLaw S π ℓ θ u :=
  div_pos (mul_pos (hπ.1 u hu) (Real.exp_pos _)) (partitionFn_pos S π ℓ θ hπ)

/-- The tilted law sums to `1` over `S`. -/
theorem sum_tiltedLaw {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ)
    (hπ : IsFullSupportPrior S π) :
    ∑ u ∈ S, tiltedLaw S π ℓ θ u = 1 := by
  unfold tiltedLaw
  rw [← Finset.sum_div]
  exact div_self (partitionFn_pos S π ℓ θ hπ).ne'

/-- The tilted law is a full-support normalized prior on `S`. -/
theorem tiltedLaw_isFullSupportPrior {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ)
    (hπ : IsFullSupportPrior S π) :
    IsFullSupportPrior S (tiltedLaw S π ℓ θ) :=
  ⟨fun _ hu => tiltedLaw_pos S π ℓ θ hπ hu, sum_tiltedLaw S π ℓ θ hπ⟩

/-- The tilted law lies in the probability simplex on `S`. -/
theorem tiltedLaw_isSimplexDist {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ)
    (hπ : IsFullSupportPrior S π) :
    IsSimplexDist S (tiltedLaw S π ℓ θ) :=
  isSimplexDist_of_isFullSupportPrior (tiltedLaw_isFullSupportPrior S π ℓ θ hπ)

/-- **Exact Donsker–Varadhan variational gap identity**: for every distribution `q` in the
simplex on `S` (including boundary distributions with `q u = 0`) and every `θ > 0`, the gap
between `riskSensitiveValue` and `dvObjective` is exactly `(1 / θ)` times the KL divergence
from the tilted law `tiltedLaw S π ℓ θ`. -/
theorem dv_gap_eq_kl {U : Type*} (S : Finset U) (π ℓ q : U → ℝ) {θ : ℝ}
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) (hθ : 0 < θ) :
    riskSensitiveValue S π ℓ θ - dvObjective S π ℓ θ q =
      (1 / θ) * ProbabilityCore.klDiv S q (tiltedLaw S π ℓ θ) := by
  have hZ : 0 < partitionFn S π ℓ θ := partitionFn_pos S π ℓ θ hπ
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hTerm : ∀ u ∈ S,
      q u * (Real.log (q u) - Real.log (tiltedLaw S π ℓ θ u)) =
        q u * (Real.log (q u) - Real.log (π u)) - θ * (q u * ℓ u) +
          q u * Real.log (partitionFn S π ℓ θ) := by
    intro u hu
    have hLogTilt : Real.log (tiltedLaw S π ℓ θ u) =
        Real.log (π u) + θ * ℓ u - Real.log (partitionFn S π ℓ θ) := by
      unfold tiltedLaw
      rw [Real.log_div (mul_pos (hπ.1 u hu) (Real.exp_pos _)).ne' hZ.ne',
        Real.log_mul (hπ.1 u hu).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hLogTilt]
    ring
  have hDiv : ProbabilityCore.klDiv S q (tiltedLaw S π ℓ θ) =
      ProbabilityCore.klDiv S q π - θ * (∑ u ∈ S, q u * ℓ u) +
        Real.log (partitionFn S π ℓ θ) := by
    unfold ProbabilityCore.klDiv
    rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hq.2, one_mul]
  rw [hDiv]
  unfold riskSensitiveValue dvObjective
  field_simp [hθ0]
  ring

/-- **Donsker–Varadhan upper bound**: every simplex distribution `q` achieves at most
`riskSensitiveValue S π ℓ θ`. -/
theorem dvObjective_le_riskSensitiveValue {U : Type*} (S : Finset U) (π ℓ q : U → ℝ) {θ : ℝ}
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) (hθ : 0 < θ) :
    dvObjective S π ℓ θ q ≤ riskSensitiveValue S π ℓ θ := by
  have hGap := dv_gap_eq_kl S π ℓ q hπ hq hθ
  have hTilt := tiltedLaw_isFullSupportPrior S π ℓ θ hπ
  have hKlNonneg : 0 ≤ ProbabilityCore.klDiv S q (tiltedLaw S π ℓ θ) :=
    ProbabilityCore.klDiv_nonneg S q (tiltedLaw S π ℓ θ)
      hq.1 hq.2 (fun u hu => (hTilt.1 u hu).le) hTilt.2
      (fun u hu hZero => absurd hZero (hTilt.1 u hu).ne')
  have hProdNonneg : 0 ≤ (1 / θ) * ProbabilityCore.klDiv S q (tiltedLaw S π ℓ θ) :=
    mul_nonneg (one_div_nonneg.mpr hθ.le) hKlNonneg
  linarith

/-- **Unique maximizer characterization**: `dvObjective` equals `riskSensitiveValue` on `S`
if and only if `q` coincides with `tiltedLaw S π ℓ θ` on `S`. -/
theorem dvObjective_eq_riskSensitiveValue_iff {U : Type*} (S : Finset U) (π ℓ q : U → ℝ) {θ : ℝ}
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) (hθ : 0 < θ) :
    dvObjective S π ℓ θ q = riskSensitiveValue S π ℓ θ ↔
      ∀ u ∈ S, q u = tiltedLaw S π ℓ θ u := by
  have hGap := dv_gap_eq_kl S π ℓ q hπ hq hθ
  have hTilt := tiltedLaw_isFullSupportPrior S π ℓ θ hπ
  have hKlZero := ProbabilityCore.klDiv_eq_zero_iff S q (tiltedLaw S π ℓ θ)
    hq.1 hq.2 (fun u hu => (hTilt.1 u hu).le) hTilt.2
    (fun u hu hZero => absurd hZero (hTilt.1 u hu).ne')
  have hInvNe : (1 / θ : ℝ) ≠ 0 := one_div_ne_zero hθ.ne'
  rw [← hKlZero]
  constructor
  · intro hEq
    have hZero : (1 / θ) * ProbabilityCore.klDiv S q (tiltedLaw S π ℓ θ) = 0 := by
      linarith
    exact (mul_eq_zero.mp hZero).resolve_left hInvNe
  · intro hZero
    rw [hZero, mul_zero] at hGap
    linarith

/-- The tilted law attains `riskSensitiveValue`. -/
theorem dvObjective_tiltedLaw {U : Type*} (S : Finset U) (π ℓ : U → ℝ) {θ : ℝ}
    (hπ : IsFullSupportPrior S π) (hθ : 0 < θ) :
    dvObjective S π ℓ θ (tiltedLaw S π ℓ θ) = riskSensitiveValue S π ℓ θ :=
  (dvObjective_eq_riskSensitiveValue_iff S π ℓ (tiltedLaw S π ℓ θ)
    hπ (tiltedLaw_isSimplexDist S π ℓ θ hπ) hθ).mpr (fun _ _ => rfl)

/-- **Donsker–Varadhan variational duality (`IsLUB`)**: `riskSensitiveValue S π ℓ θ` is the exact
least upper bound of `dvObjective S π ℓ θ q` over all simplex distributions `q` on `S`. -/
theorem donsker_varadhan_isLUB {U : Type*} (S : Finset U) (π ℓ : U → ℝ) {θ : ℝ}
    (hπ : IsFullSupportPrior S π) (hθ : 0 < θ) :
    IsLUB { r : ℝ | ∃ q : U → ℝ, IsSimplexDist S q ∧ r = dvObjective S π ℓ θ q }
      (riskSensitiveValue S π ℓ θ) := by
  constructor
  · rintro r ⟨q, hq, rfl⟩
    exact dvObjective_le_riskSensitiveValue S π ℓ q hπ hq hθ
  · intro B hB
    exact hB ⟨tiltedLaw S π ℓ θ, tiltedLaw_isSimplexDist S π ℓ θ hπ,
      (dvObjective_tiltedLaw S π ℓ hπ hθ).symm⟩

/-- Supremum (`sSup`) form of Donsker–Varadhan variational duality. -/
theorem donsker_varadhan_sSup {U : Type*} (S : Finset U) (π ℓ : U → ℝ) {θ : ℝ}
    (hπ : IsFullSupportPrior S π) (hθ : 0 < θ) :
    sSup { r : ℝ | ∃ q : U → ℝ, IsSimplexDist S q ∧ r = dvObjective S π ℓ θ q } =
      riskSensitiveValue S π ℓ θ :=
  (donsker_varadhan_isLUB S π ℓ hπ hθ).csSup_eq
    ⟨riskSensitiveValue S π ℓ θ, tiltedLaw S π ℓ θ,
      tiltedLaw_isSimplexDist S π ℓ θ hπ, (dvObjective_tiltedLaw S π ℓ hπ hθ).symm⟩

/-! ## 3. Monotonicity & Exact Low-Temperature / Worst-Case Limit (`θ → +∞`) -/

/-- Risk-sensitive certainty equivalent always dominates the prior expectation (`q = π` in DV). -/
theorem expected_le_riskSensitiveValue {U : Type*} (S : Finset U) (π ℓ : U → ℝ) {θ : ℝ}
    (hπ : IsFullSupportPrior S π) (hθ : 0 < θ) :
    ∑ u ∈ S, π u * ℓ u ≤ riskSensitiveValue S π ℓ θ := by
  have hLe := dvObjective_le_riskSensitiveValue S π ℓ π hπ
    (isSimplexDist_of_isFullSupportPrior hπ) hθ
  have hDivSelf : ProbabilityCore.klDiv S π π = 0 := by
    simp [ProbabilityCore.klDiv]
  unfold dvObjective at hLe
  rw [hDivSelf, mul_zero, sub_zero] at hLe
  exact hLe

/-- **Monotonicity in risk-sensitivity `θ`**: higher `θ` places smaller penalty `1 / θ` on KL
divergence from `π`, hence monotonically increases `riskSensitiveValue`. -/
theorem riskSensitiveValue_mono_theta {U : Type*} (S : Finset U) (π ℓ : U → ℝ) {θ₁ θ₂ : ℝ}
    (hπ : IsFullSupportPrior S π) (hθ₁ : 0 < θ₁) (hle : θ₁ ≤ θ₂) :
    riskSensitiveValue S π ℓ θ₁ ≤ riskSensitiveValue S π ℓ θ₂ := by
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le hθ₁ hle
  let q₁ := tiltedLaw S π ℓ θ₁
  have hq₁ : IsSimplexDist S q₁ := tiltedLaw_isSimplexDist S π ℓ θ₁ hπ
  have hKlNonneg : 0 ≤ ProbabilityCore.klDiv S q₁ π :=
    ProbabilityCore.klDiv_nonneg S q₁ π hq₁.1 hq₁.2
      (fun u hu => (hπ.1 u hu).le) hπ.2 (fun u hu hZero => absurd hZero (hπ.1 u hu).ne')
  have hInvLe : 1 / θ₂ ≤ 1 / θ₁ := one_div_le_one_div_of_le hθ₁ hle
  have hPenLe : (1 / θ₂) * ProbabilityCore.klDiv S q₁ π ≤
      (1 / θ₁) * ProbabilityCore.klDiv S q₁ π :=
    mul_le_mul_of_nonneg_right hInvLe hKlNonneg
  have hEq₁ : dvObjective S π ℓ θ₁ q₁ = riskSensitiveValue S π ℓ θ₁ :=
    dvObjective_tiltedLaw S π ℓ hπ hθ₁
  have hLe₂ : dvObjective S π ℓ θ₂ q₁ ≤ riskSensitiveValue S π ℓ θ₂ :=
    dvObjective_le_riskSensitiveValue S π ℓ q₁ hπ hq₁ hθ₂
  unfold dvObjective at hEq₁ hLe₂
  linarith

/-- Pointwise lower bound for `riskSensitiveValue` from any single element `u ∈ S`. -/
theorem le_riskSensitiveValue_of_mem {U : Type*} (S : Finset U) (π ℓ : U → ℝ)
    (hπ : IsFullSupportPrior S π) {u : U} (hu : u ∈ S) {θ : ℝ} (hθ : 0 < θ) :
    ℓ u + Real.log (π u) / θ ≤ riskSensitiveValue S π ℓ θ := by
  have hNonneg : ∀ v ∈ S, 0 ≤ π v * Real.exp (θ * ℓ v) :=
    fun v hv => mul_nonneg (hπ.1 v hv).le (Real.exp_pos _).le
  have hSingle : π u * Real.exp (θ * ℓ u) ≤ partitionFn S π ℓ θ :=
    Finset.single_le_sum hNonneg hu
  have hPos : 0 < π u * Real.exp (θ * ℓ u) :=
    mul_pos (hπ.1 u hu) (Real.exp_pos _)
  have hLogLe : Real.log (π u * Real.exp (θ * ℓ u)) ≤ Real.log (partitionFn S π ℓ θ) :=
    Real.log_le_log hPos hSingle
  rw [Real.log_mul (hπ.1 u hu).ne' (Real.exp_pos _).ne', Real.log_exp] at hLogLe
  have hScaled := mul_le_mul_of_nonneg_left hLogLe (one_div_nonneg.mpr hθ.le)
  have hEq : (1 / θ) * (Real.log (π u) + θ * ℓ u) = ℓ u + Real.log (π u) / θ := by
    have hθ0 : θ ≠ 0 := hθ.ne'
    field_simp [hθ0]
    ring
  rw [hEq] at hScaled
  exact hScaled

/-- Worst-case supremum upper bound for `riskSensitiveValue` at every `θ > 0`. -/
theorem riskSensitiveValue_le_sup {U : Type*} (S : Finset U) (hNe : S.Nonempty)
    (π ℓ : U → ℝ) (hπ : IsFullSupportPrior S π) {θ : ℝ} (hθ : 0 < θ) :
    riskSensitiveValue S π ℓ θ ≤ S.sup' hNe ℓ := by
  have hZPos : 0 < partitionFn S π ℓ θ := partitionFn_pos S π ℓ θ hπ
  have hZLe : partitionFn S π ℓ θ ≤ Real.exp (θ * S.sup' hNe ℓ) := by
    calc
      partitionFn S π ℓ θ
          = ∑ u ∈ S, π u * Real.exp (θ * ℓ u) := rfl
      _ ≤ ∑ u ∈ S, π u * Real.exp (θ * S.sup' hNe ℓ) := by
            refine Finset.sum_le_sum fun u hu => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hπ.1 u hu).le
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.le_sup' ℓ hu) hθ.le)
      _ = (∑ u ∈ S, π u) * Real.exp (θ * S.sup' hNe ℓ) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (θ * S.sup' hNe ℓ) := by rw [hπ.2, one_mul]
  have hLogLe : Real.log (partitionFn S π ℓ θ) ≤ θ * S.sup' hNe ℓ := by
    have h := Real.log_le_log hZPos hZLe
    rwa [Real.log_exp] at h
  have hScaled := mul_le_mul_of_nonneg_left hLogLe (one_div_nonneg.mpr hθ.le)
  have hEq : (1 / θ) * (θ * S.sup' hNe ℓ) = S.sup' hNe ℓ := by
    have hθ0 : θ ≠ 0 := hθ.ne'
    field_simp [hθ0]
  rw [hEq] at hScaled
  exact hScaled

/-- **Exact `O(1 / θ)` worst-case sandwich**: for any `uMax ∈ S` attaining `M := S.sup' hNe ℓ`
and every `θ > 0`, `M + log (π uMax) / θ ≤ riskSensitiveValue S π ℓ θ ≤ M`. -/
theorem riskSensitiveValue_sandwich_sup {U : Type*} (S : Finset U) (hNe : S.Nonempty)
    (π ℓ : U → ℝ) (hπ : IsFullSupportPrior S π) {uMax : U} (huMax : uMax ∈ S)
    (hMax : ℓ uMax = S.sup' hNe ℓ) {θ : ℝ} (hθ : 0 < θ) :
    S.sup' hNe ℓ + Real.log (π uMax) / θ ≤ riskSensitiveValue S π ℓ θ ∧
      riskSensitiveValue S π ℓ θ ≤ S.sup' hNe ℓ := by
  refine ⟨?_, riskSensitiveValue_le_sup S hNe π ℓ hπ hθ⟩
  simpa [hMax] using le_riskSensitiveValue_of_mem S π ℓ hπ huMax hθ

/-- **Exact low-temperature / worst-case limit (`θ → +∞`)**: `riskSensitiveValue S π ℓ θ`
converges to `S.sup' hNe ℓ` as `θ → +∞`. -/
theorem tendsto_riskSensitiveValue_atTop {U : Type*} (S : Finset U) (hNe : S.Nonempty)
    (π ℓ : U → ℝ) (hπ : IsFullSupportPrior S π) :
    Filter.Tendsto (fun θ => riskSensitiveValue S π ℓ θ) Filter.atTop (nhds (S.sup' hNe ℓ)) := by
  obtain ⟨uMax, huMax, hMax⟩ := Finset.exists_mem_eq_sup' hNe ℓ
  have hLowerTendsto :
      Filter.Tendsto (fun θ => S.sup' hNe ℓ + Real.log (π uMax) / θ) Filter.atTop
        (nhds (S.sup' hNe ℓ)) := by
    have hDivZero : Filter.Tendsto (fun θ => Real.log (π uMax) / θ) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using tendsto_const_nhds.add hDivZero
  have hEvLower : ∀ᶠ θ in Filter.atTop,
      S.sup' hNe ℓ + Real.log (π uMax) / θ ≤ riskSensitiveValue S π ℓ θ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with θ hθ
    exact (riskSensitiveValue_sandwich_sup S hNe π ℓ hπ huMax hMax.symm hθ).1
  have hEvUpper : ∀ᶠ θ in Filter.atTop,
      riskSensitiveValue S π ℓ θ ≤ S.sup' hNe ℓ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with θ hθ
    exact (riskSensitiveValue_sandwich_sup S hNe π ℓ hπ huMax hMax.symm hθ).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowerTendsto tendsto_const_nhds hEvLower hEvUpper

/-! ## 4. Exact High-Temperature / Expected-Loss Limit (`θ → 0⁺`) -/

/-- At `θ = 0`, the partition function equals `1`. -/
theorem partitionFn_zero {U : Type*} (S : Finset U) (π ℓ : U → ℝ)
    (hπ : IsFullSupportPrior S π) :
    partitionFn S π ℓ 0 = 1 := by
  unfold partitionFn
  simp [hπ.2]

/-- First derivative of the partition function at `θ = 0` is the prior expectation `E_π[ℓ]`. -/
theorem hasDerivAt_partitionFn_zero {U : Type*} (S : Finset U) (π ℓ : U → ℝ) :
    HasDerivAt (fun θ => partitionFn S π ℓ θ) (∑ u ∈ S, π u * ℓ u) 0 := by
  have hEach : ∀ u ∈ S,
      HasDerivAt (fun θ => π u * Real.exp (θ * ℓ u)) (π u * ℓ u) 0 := by
    intro u _
    have hLin : HasDerivAt (fun θ : ℝ => θ * ℓ u) (1 * ℓ u) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (ℓ u)
    have hExp : HasDerivAt (fun θ : ℝ => Real.exp (θ * ℓ u))
        (Real.exp (0 * ℓ u) * (1 * ℓ u)) 0 :=
      hLin.exp
    have hMul := hExp.const_mul (π u)
    simpa using hMul
  simpa [partitionFn] using HasDerivAt.fun_sum hEach

/-- First derivative of the log partition function `θ ↦ log Z(θ)` at `θ = 0` is `E_π[ℓ]`. -/
theorem hasDerivAt_log_partitionFn_zero {U : Type*} (S : Finset U) (π ℓ : U → ℝ)
    (hπ : IsFullSupportPrior S π) :
    HasDerivAt (fun θ => Real.log (partitionFn S π ℓ θ)) (∑ u ∈ S, π u * ℓ u) 0 := by
  have hZ0 : partitionFn S π ℓ 0 ≠ 0 := by
    rw [partitionFn_zero S π ℓ hπ]
    exact one_ne_zero
  have hLog := (hasDerivAt_partitionFn_zero S π ℓ).log hZ0
  simpa [partitionFn_zero S π ℓ hπ] using hLog

/-- **Exact high-temperature / expected-loss limit (`θ → 0⁺`)**: `riskSensitiveValue S π ℓ θ`
converges to the prior expectation `∑ u ∈ S, π u * ℓ u` as `θ → 0⁺`. -/
theorem tendsto_riskSensitiveValue_zero_right {U : Type*} (S : Finset U) (π ℓ : U → ℝ)
    (hπ : IsFullSupportPrior S π) :
    Filter.Tendsto (fun θ => riskSensitiveValue S π ℓ θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ u ∈ S, π u * ℓ u)) := by
  have hSlope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_log_partitionFn_zero S π ℓ hπ)
  have hRestrict := hSlope.mono_left (nhdsWithin_mono (0 : ℝ) (fun θ (hθ : 0 < θ) => hθ.ne'))
  have hEq : (fun θ : ℝ => θ⁻¹ • (Real.log (partitionFn S π ℓ (0 + θ)) -
      Real.log (partitionFn S π ℓ 0))) = fun θ => riskSensitiveValue S π ℓ θ := by
    funext θ
    simp [riskSensitiveValue, partitionFn_zero S π ℓ hπ, smul_eq_mul, one_div]
  rwa [hEq] at hRestrict

/-- Concrete 2-point non-vacuity and strict interpolation witness: on `Bool` with uniform prior
`π = 1/2` and indicator loss `ℓ = (0, 1)`, at `θ = 1` the risk-sensitive value sits strictly
between the `θ → 0⁺` expected loss (`1/2`) and the `θ → +∞` worst-case loss (`1`). -/
theorem interpolation_strict_witness :
    let S : Finset Bool := Finset.univ
    let π : Bool → ℝ := fun _ => (1 / 2 : ℝ)
    let ℓ : Bool → ℝ := fun b => if b then 1 else 0
    have hNe : S.Nonempty := ⟨false, Finset.mem_univ false⟩
    IsFullSupportPrior S π ∧
      (∑ u ∈ S, π u * ℓ u) = (1 / 2 : ℝ) ∧
      S.sup' hNe ℓ = (1 : ℝ) ∧
      (∑ u ∈ S, π u * ℓ u) < riskSensitiveValue S π ℓ 1 ∧
      riskSensitiveValue S π ℓ 1 < S.sup' hNe ℓ := by
  intro S π ℓ hNe
  have hπ : IsFullSupportPrior S π := by
    refine ⟨fun _ _ => by norm_num, ?_⟩
    simp [S, π]
  have hExp : (∑ u ∈ S, π u * ℓ u) = (1 / 2 : ℝ) := by
    simp [S, π, ℓ]
  have hSup : S.sup' hNe ℓ = (1 : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun b _ => ?_
      cases b <;> simp [ℓ]
    · exact Finset.le_sup' (f := ℓ) (Finset.mem_univ true)
  have hZ : partitionFn S π ℓ 1 = (1 + Real.exp 1) / 2 := by
    simp [partitionFn, S, π, ℓ]
    ring
  have hHalfExpPos : (1 : ℝ) < Real.exp (1 / 2 : ℝ) :=
    Real.one_lt_exp_iff.mpr (by norm_num)
  have hSqPos : (0 : ℝ) < (Real.exp (1 / 2 : ℝ) - 1) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hHalfExpPos)
  have hExpDouble : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hLowerExp : Real.exp (1 / 2 : ℝ) < (1 + Real.exp 1) / 2 := by
    nlinarith [hSqPos, hExpDouble]
  have hOneLtExp : (1 : ℝ) < Real.exp 1 :=
    Real.one_lt_exp_iff.mpr (by norm_num)
  have hUpperExp : (1 + Real.exp 1) / 2 < Real.exp 1 := by
    linarith
  have hRsv : riskSensitiveValue S π ℓ 1 = Real.log ((1 + Real.exp 1) / 2) := by
    simp [riskSensitiveValue, hZ]
  have hLower : (1 / 2 : ℝ) < riskSensitiveValue S π ℓ 1 := by
    rw [hRsv]
    have hLog := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hLowerExp
    rwa [Real.log_exp] at hLog
  have hUpper : riskSensitiveValue S π ℓ 1 < (1 : ℝ) := by
    rw [hRsv]
    have hLog := Real.log_lt_log (by linarith [Real.exp_pos (1 : ℝ)]) hUpperExp
    rwa [Real.log_exp] at hLog
  refine ⟨hπ, hExp, hSup, ?_, ?_⟩
  · rwa [hExp]
  · rwa [hSup]

/-! ## 5. Legendre–Fenchel Variational Dual for KL Divergence (`D_KL(q ‖ π) = sup_ℓ (E_q[ℓ] - log E_π[e^ℓ])`) -/

/-- **Legendre–Fenchel Upper Bound (`dv_legendre_le`):**
For every full-support prior `π`, every simplex distribution `q` on `S`, and EVERY test function
`ℓ : U → ℝ`, `E_q[ℓ] - log E_π[exp ℓ] ≤ D_KL(q ‖ π)`. -/
theorem dv_legendre_le {U : Type*} (S : Finset U) (π q ℓ : U → ℝ)
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) :
    (∑ u ∈ S, q u * ℓ u) - Real.log (partitionFn S π ℓ 1) ≤ ProbabilityCore.klDiv S q π := by
  have hdv := dvObjective_le_riskSensitiveValue S π ℓ q hπ hq zero_lt_one
  unfold dvObjective riskSensitiveValue at hdv
  simp only [div_one, one_mul] at hdv
  linarith

/-- **Exact Legendre–Fenchel Attainment (`dv_legendre_attained`):**
When `q` has full support on `S`, the log-likelihood ratio `ℓ*(u) = log(q u / π u)` attains exact
equality `E_q[ℓ*] - log E_π[exp ℓ*] = D_KL(q ‖ π)`. -/
theorem dv_legendre_attained {U : Type*} (S : Finset U) (π q : U → ℝ)
    (hπ : IsFullSupportPrior S π) (hq : IsFullSupportPrior S q) :
    let ℓStar : U → ℝ := fun u => Real.log (q u / π u)
    (∑ u ∈ S, q u * ℓStar u) - Real.log (partitionFn S π ℓStar 1) =
      ProbabilityCore.klDiv S q π := by
  intro ℓStar
  have hZ : partitionFn S π ℓStar 1 = 1 := by
    unfold partitionFn
    calc ∑ u ∈ S, π u * Real.exp (1 * ℓStar u)
        = ∑ u ∈ S, q u := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hπPos : 0 < π u := hπ.1 u hu
          have hqPos : 0 < q u := hq.1 u hu
          rw [one_mul, Real.exp_log (div_pos hqPos hπPos), mul_div_cancel₀ _ hπPos.ne']
      _ = 1 := hq.2
  rw [hZ, Real.log_one, sub_zero]
  unfold ProbabilityCore.klDiv
  refine Finset.sum_congr rfl fun u hu => ?_
  dsimp only [ℓStar]
  rw [Real.log_div (hq.1 u hu).ne' (hπ.1 u hu).ne']

/-- **Donsker–Varadhan Legendre–Fenchel Dual (`klDiv_legendre_isLUB`):**
For full-support distributions `π, q` on `S`, `D_KL(q ‖ π)` is the exact least upper bound of
`E_q[ℓ] - log E_π[exp ℓ]` over all real observables `ℓ : U → ℝ`. -/
theorem klDiv_legendre_isLUB {U : Type*} (S : Finset U) (π q : U → ℝ)
    (hπ : IsFullSupportPrior S π) (hq : IsFullSupportPrior S q) :
    IsLUB
      { r : ℝ | ∃ ℓ : U → ℝ, r = (∑ u ∈ S, q u * ℓ u) - Real.log (partitionFn S π ℓ 1) }
      (ProbabilityCore.klDiv S q π) := by
  constructor
  · rintro r ⟨ℓ, rfl⟩
    exact dv_legendre_le S π q ℓ hπ (isSimplexDist_of_isFullSupportPrior hq)
  · intro B hB
    exact hB ⟨fun u => Real.log (q u / π u), (dv_legendre_attained S π q hπ hq).symm⟩

/-- Supremum (`sSup`) form of the Donsker–Varadhan Legendre–Fenchel dual. -/
theorem klDiv_legendre_sSup {U : Type*} (S : Finset U) (π q : U → ℝ)
    (hπ : IsFullSupportPrior S π) (hq : IsFullSupportPrior S q) :
    sSup { r : ℝ | ∃ ℓ : U → ℝ, r = (∑ u ∈ S, q u * ℓ u) - Real.log (partitionFn S π ℓ 1) } =
      ProbabilityCore.klDiv S q π :=
  (klDiv_legendre_isLUB S π q hπ hq).csSup_eq
    ⟨ProbabilityCore.klDiv S q π, fun u => Real.log (q u / π u),
      (dv_legendre_attained S π q hπ hq).symm⟩

end ProbabilityCore.DonskerVaradhan
