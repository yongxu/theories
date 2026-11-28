import UniversalKernel.PeriodicTable
import Becoming.SeamLoop
import OperationalSpace.Models.ClassicalL2
import OperationalSpace.Models.QuantumL3

/-!
# Cross-Layer Instances & Board Rule 9 Downward Derivations (`UniversalKernel.Instances`)

AI-written (Phase C2 + Wave 1 Core Kernel II Downward Inversion, 27–28 November 2026). Instantiates
`UniversalKernel`'s Tier 0b structures across `L1`, `L2`, and `L3`, and derives concrete cross-layer
laws directly downward from `OperationalSpace` (Core Kernel II) and `Becoming.Frame` (Board Rule 9):

* **`L1` Discrete Relational Embedding:**
  - `discreteDistinguishability` (`{0, 1}` discrete metric via classical decidability — explicit
    trivial metric embedding, where every map is automatically non-expansive because `x = y → f x = f y`).
  - `l1_invariant_contractive_tube`: exact `α = 0, ε = 0, R = 0` invariant orbit embedding.
  - `l1_seamloop_factorizing_via_frame`: downward check calling Tier 0a `Becoming.agree_refutes_factorizing_cert`
    and `Becoming.SeamLoop.fiberSplit_via_agree_bus`.
* **`L2` Classical Stochastic Kernels & Real Metrics:**
  - `l2FinDistMetric`: `ObservationalFidelity.tvDist` as a `Distinguishability (FinDist U)`.
  - `l2FinKernelMap`: `ObservationalFidelity.pushKernel K` as an `AdmissibleMap (FinDist U) (FinDist V)`.
  - **`l2_kernel_tv_dpi_via_operational_space` (Core Kernel II Direct Downward Derivation):** proves
    finite-kernel classical TV data processing (`tvDist (pushKernel K p) (pushKernel K q) ≤ tvDist p q`)
    directly downward from `OperationalSpace.Models.ClassicalL2.l2_kernel_tv_dpi_via_baseNorm`
    (zero quantum/Cholesky detour).
  - `l2_kernel_tv_dpi_from_quantum`: compatibility wrapper delegating directly in one line to
    `l2_kernel_tv_dpi_via_operational_space`.
  - `l2MetricLaxContractiveTube`: constructs a `ContractiveTube` on any real pseudo-metric step
    system meeting `α * R + ε ≤ R`, proving eternal kernel safety via `ContractiveTube.certifies_kernel`.
* **`L3` Quantum Operator Algebra & Strictly Contractive CPTP Channels:**
  - `l3DensityMetric`: `QuantumOperatorLayer.traceDist` as a `Distinguishability (DensityState n)`.
  - `l3KrausMap`: index-erased `AdmissibleMap (DensityState m) (DensityState n)` from any `KrausChannel`.
  - `l3_kraus_obeys_dpi`: every `KrausChannel` satisfies `IsNonExpansiveDPI`, derived directly
    downward from `OperationalSpace.Models.QuantumL3.l3_kraus_traceDist_dpi_via_baseNorm`.
  - `l3_mixDensity_contractive_tube`: strictly contractive convex depolarizing/replacer map
    `mixDensity λ ρ σ₀ = (1 - λ) • ρ + λ • σ₀` (`0 < λ ≤ 1`) obeys `IsContractiveMap` at rate
    `1 - λ < 1` and yields an explicit `ContractiveTube` & eternal `Viability.Kernel` around `σ₀`.
-/

namespace UniversalKernel

open scoped BigOperators
open ObservationalFidelity
open QuantumOperatorLayer

/-! ## Section 1: Layer 1 (`L1`) Trivial Metric Embedding & Tier 0a Corollaries -/

/-- Trivial discrete `{0, 1}` metric on any type via classical equality.
Note: every deterministic map `g : S → T` is automatically non-expansive under this metric;
real quantitative DPI starts at `L2` (`tvDist`) and `L3` (`traceDist`). -/
noncomputable def discreteDistinguishability (S : Type*) : Distinguishability S where
  dist x y := by classical exact if x = y then 0 else 1
  dist_nonneg x y := by classical split_ifs <;> norm_num
  dist_self x := by classical simp
  dist_symm x y := by classical split_ifs with h1 h2 <;> simp_all
  dist_triangle x y z := by
    classical
    by_cases hxz : x = z <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;>
      simp_all

/-- Every deterministic function `g : S → T` is trivially non-expansive on `discreteDistinguishability`. -/
theorem l1_discrete_map_trivial_dpi {S T : Type*} (g : S → T) :
    IsNonExpansiveDPI (discreteDistinguishability S) (discreteDistinguishability T) ⟨g⟩ := by
  intro x y
  classical
  dsimp only [OperationalSpace.IsNonExpansiveDPI, discreteDistinguishability]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [if_neg hxy]
    split_ifs <;> norm_num

/-- Every `L1` exact reset/projection transition (`∀ s, step s = ref (step s)`) embeds as a
trivial `α = 0, ε = 0, R = 0` `ContractiveTube` certifying `Viability.Kernel`. -/
noncomputable def l1InvariantTube {S : Type*} (step ref : S → S) (viable : S → Prop)
    (hReset : ∀ s, step s = ref (step s))
    (hSound : ∀ s, s = ref s → viable s) :
    ContractiveTube S where
  metric := discreteDistinguishability S
  step := step
  ref := ref
  viable := viable
  α := 0
  ε := 0
  radius := 0
  hAlphaNonneg := le_rfl
  hAlphaLtOne := by norm_num
  hEpsNonneg := le_rfl
  hRadiusClosed := by norm_num
  hStepContract s := by
    classical
    dsimp only [discreteDistinguishability]
    rw [if_pos (hReset s)]
    split_ifs <;> norm_num
  hTubeSound s hs := by
    classical
    apply hSound s
    by_contra hne
    dsimp only [discreteDistinguishability] at hs
    simp only [if_neg hne] at hs
    linarith

/-- Downward `L1` corollary invoking Tier 0a `Becoming.agree_refutes_factorizing_cert` cleanly. -/
theorem l1_seamloop_factorizing_via_frame {U : Type} {Agree : U → U → Prop} {PropU : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : PropU u₁) (hNo : ¬ PropU u₂)
    (cert : U → Prop) (hResp : ∀ x y, Agree x y → cert x → cert y) :
    ¬ ((∀ u, PropU u → cert u) ∧ (∀ u, cert u → PropU u)) :=
  (Becoming.agree_refutes_factorizing_cert hAgree hYes hNo cert hResp).2.2

/-! ## Section 2: Layer 2 (`L2`) Stochastic `FinDist` Metric & Downward Quantum TV-DPI -/

/-- `ObservationalFidelity.tvDist` packaged as a `Distinguishability (FinDist U)`. -/
noncomputable def l2FinDistMetric (U : Type*) [Fintype U] :
    Distinguishability (FinDist U) where
  dist := ObservationalFidelity.tvDist
  dist_nonneg p q := by
    change 0 ≤ (1 / 2 : ℝ) * ∑ u : U, |p.w u - q.w u|
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  dist_self := ObservationalFidelity.tvDist_self
  dist_symm p q := by
    change (1 / 2 : ℝ) * ∑ u : U, |p.w u - q.w u| = (1 / 2 : ℝ) * ∑ u : U, |q.w u - p.w u|
    congr 1
    refine Finset.sum_congr rfl fun u _ => abs_sub_comm (p.w u) (q.w u)
  dist_triangle p q r := by
    change (1 / 2 : ℝ) * ∑ u : U, |p.w u - r.w u| ≤
      (1 / 2 : ℝ) * ∑ u : U, |p.w u - q.w u| + (1 / 2 : ℝ) * ∑ u : U, |q.w u - r.w u|
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => abs_sub_le _ _ _) (by norm_num)

/-- Finite Markov kernel `pushKernel K` wrapped as an `AdmissibleMap`. -/
noncomputable def l2FinKernelMap {U V : Type*} [Fintype U] [Fintype V]
    (K : FinKernel U V) : AdmissibleMap (FinDist U) (FinDist V) :=
  ⟨ObservationalFidelity.pushKernel K⟩

/-- **Core Kernel II Direct Downward Derivation (`l2_kernel_tv_dpi_via_operational_space`):**
Derives finite-kernel classical total-variation data processing `IsNonExpansiveDPI` (`tvDist`)
directly downward from `OperationalSpace.Models.ClassicalL2.l2_kernel_tv_dpi_via_baseNorm`
(`OperationalChannel.baseDist_dpi`), with zero quantum/Cholesky detour. -/
theorem l2_kernel_tv_dpi_via_operational_space {U V : Type*} [Fintype U] [Fintype V]
    (K : FinKernel U V) :
    IsNonExpansiveDPI (l2FinDistMetric U) (l2FinDistMetric V) (l2FinKernelMap K) :=
  fun p q => OperationalSpace.Models.ClassicalL2.l2_kernel_tv_dpi_via_baseNorm K p q

/-- **Compatibility Wrapper (`l2_kernel_tv_dpi_from_quantum`):**
Historically proved via quantum Cholesky embedding (`QuantumOperatorLayer.kernelToKraus`);
now derived directly downward from `l2_kernel_tv_dpi_via_operational_space`
(`OperationalSpace.Models.ClassicalL2.l2_kernel_tv_dpi_via_baseNorm`) with zero quantum detour,
preserving exact declaration name and type signature compatibility. -/
theorem l2_kernel_tv_dpi_from_quantum {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (K : FinKernel U V) :
    IsNonExpansiveDPI (l2FinDistMetric U) (l2FinDistMetric V) (l2FinKernelMap K) :=
  l2_kernel_tv_dpi_via_operational_space K

/-- Construct a `ContractiveTube` from any `Distinguishability` satisfying one-step `(α, ε)` contraction
into a closed guard radius `R`, immediately yielding a `Becoming.Viability.Kernel`. -/
def metricLaxContractiveTube {S : Type*} (metric : Distinguishability S)
    (step ref : S → S) (viable : S → Prop) (α ε R : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : 0 ≤ ε) (hClosed : α * R + ε ≤ R)
    (hStep : ∀ s, metric.dist (step s) (ref (step s)) ≤ α * metric.dist s (ref s) + ε)
    (hSound : ∀ s, metric.dist s (ref s) ≤ R → viable s) :
    ContractiveTube S where
  metric := metric
  step := step
  ref := ref
  viable := viable
  α := α
  ε := ε
  radius := R
  hAlphaNonneg := hα0
  hAlphaLtOne := hα1
  hEpsNonneg := hε0
  hRadiusClosed := hClosed
  hStepContract := hStep
  hTubeSound := hSound

/-! ## Section 3: Layer 3 (`L3`) Quantum Operator Instances & Strictly Contractive CPTP Channel -/

/-- `QuantumOperatorBase.traceDist` packaged as a `Distinguishability (DensityState n)`. -/
noncomputable def l3DensityMetric (n : Type*) [Fintype n] [DecidableEq n] :
    Distinguishability (DensityState n) where
  dist := traceDist
  dist_nonneg := traceDist_nonneg
  dist_self := traceDist_self
  dist_symm := traceDist_symm
  dist_triangle := traceDist_triangle

/-- Index-erased CPTP `KrausChannel` wrapped as a typed `AdmissibleMap`. -/
noncomputable def l3KrausMap {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) :
    AdmissibleMap (DensityState m) (DensityState n) :=
  ⟨Φ.applyDensity⟩

/-- Every finite-dimensional CPTP `KrausChannel` satisfies non-expansive `traceDist` DPI (`coeff ≤ 1`),
derived directly downward from `OperationalSpace.Models.QuantumL3.l3_kraus_traceDist_dpi_via_baseNorm`. -/
theorem l3_kraus_obeys_dpi {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) :
    IsNonExpansiveDPI (l3DensityMetric m) (l3DensityMetric n) (l3KrausMap Φ) :=
  fun ρ σ => OperationalSpace.Models.QuantumL3.l3_kraus_traceDist_dpi_via_baseNorm Φ ρ σ

/-- Convex depolarizing / replacer CPTP mixing map `(1 - λ) • ρ + λ • σ₀` with `0 ≤ λ ≤ 1`. -/
noncomputable def mixDensity {n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ρ σ₀ : DensityState n) : DensityState n where
  mat := ((1 - lam : ℝ) : ℂ) • ρ.mat + (lam : ℂ) • σ₀.mat
  psd := by
    have hOneMinus : 0 ≤ 1 - lam := sub_nonneg.mpr h1
    refine ⟨IsHermitian.add (ρ.psd.1.smul_real (1 - lam)) (σ₀.psd.1.smul_real lam), fun v => ?_⟩
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    exact add_nonneg (mul_nonneg hOneMinus (ρ.psd.2 v)) (mul_nonneg h0 (σ₀.psd.2 v))
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      ρ.trace_one, σ₀.trace_one, mul_one, mul_one, ← Complex.ofReal_add]
    simp

theorem traceNormSplit_real_smul_le {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : 0 ≤ c) {X : Matrix n n ℂ} (hX : IsHermitian X) :
    traceNormSplit ((c : ℂ) • X) ≤ c * traceNormSplit X := by
  by_cases hc0 : c = 0
  · subst hc0; simp [traceNormSplit_zero]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hBound : ∀ r ∈ { r : ℝ | ∃ P Q : Matrix n n ℂ,
        IsPosSemidef P ∧ IsPosSemidef Q ∧ X = P - Q ∧ r = P.trace.re + Q.trace.re },
        traceNormSplit ((c : ℂ) • X) / c ≤ r := by
      rintro r ⟨P, Q, hP, hQ, hEq, rfl⟩
      have hP' : IsPosSemidef ((c : ℂ) • P) := by
        refine ⟨hP.1.smul_real c, fun v => ?_⟩
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        exact mul_nonneg hc (hP.2 v)
      have hQ' : IsPosSemidef ((c : ℂ) • Q) := by
        refine ⟨hQ.1.smul_real c, fun v => ?_⟩
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        exact mul_nonneg hc (hQ.2 v)
      have hSub : (c : ℂ) • X = (c : ℂ) • P - (c : ℂ) • Q := by
        rw [hEq, smul_sub]
      have hSplit := traceNormSplit_le_of_split hP' hQ' hSub
      simp only [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hSplit
      rw [div_le_iff₀ hc_pos]
      linarith
    have hInf := (div_le_iff₀ hc_pos).mp (le_csInf (traceNormSplit_nonempty hX) hBound)
    rwa [mul_comm] at hInf

/-- Strictly contractive quantum replacer/depolarizing step shrinks `traceDist` at factor `(1 - lam)`. -/
theorem l3_mixDensity_contractive {n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (σ₀ : DensityState n) :
    IsContractiveMap (l3DensityMetric n) (l3DensityMetric n) (1 - lam)
      ⟨fun ρ => mixDensity lam h0 h1 ρ σ₀⟩ := by
  intro ρ σ
  change traceDist (mixDensity lam h0 h1 ρ σ₀) (mixDensity lam h0 h1 σ σ₀) ≤
    (1 - lam) * traceDist ρ σ
  unfold traceDist
  have hDiff :
      (mixDensity lam h0 h1 ρ σ₀).mat - (mixDensity lam h0 h1 σ σ₀).mat =
        ((1 - lam : ℝ) : ℂ) • (ρ.mat - σ.mat) := by
    simp only [mixDensity]
    rw [add_sub_add_right_eq_sub, smul_sub]
  rw [hDiff]
  have hHerm : IsHermitian (ρ.mat - σ.mat) := ρ.psd.1.sub σ.psd.1
  have hLe := traceNormSplit_real_smul_le (sub_nonneg.mpr h1) hHerm
  linarith

/-- Concrete `L3` `ContractiveTube` around target state `σ₀` driven by strictly contractive
channel `mixDensity lam · σ₀` (`0 < lam ≤ 1`), certifying `Becoming.Viability.Kernel` for
every density state within trace distance `R` of `σ₀`. -/
noncomputable def l3MixDensityContractiveTube {n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (σ₀ : DensityState n) (viable : DensityState n → Prop) (R : ℝ)
    (hR0 : 0 ≤ R) (hSound : ∀ ρ, traceDist ρ σ₀ ≤ R → viable ρ) :
    ContractiveTube (DensityState n) :=
  let h0le : 0 ≤ lam := le_of_lt h0
  { metric := l3DensityMetric n
    step := fun ρ => mixDensity lam h0le h1 ρ σ₀
    ref := fun _ => σ₀
    viable := viable
    α := 1 - lam
    ε := 0
    radius := R
    hAlphaNonneg := sub_nonneg.mpr h1
    hAlphaLtOne := sub_lt_self 1 h0
    hEpsNonneg := le_rfl
    hRadiusClosed := by nlinarith
    hStepContract := fun ρ => by
      have hfix : mixDensity lam h0le h1 σ₀ σ₀ = σ₀ := by
        apply DensityState.ext
        simp only [mixDensity, ← add_smul, ← Complex.ofReal_add]
        norm_num
      have hc := l3_mixDensity_contractive lam h0le h1 σ₀ ρ σ₀
      change traceDist (mixDensity lam h0le h1 ρ σ₀) σ₀ ≤ (1 - lam) * traceDist ρ σ₀ + 0
      simpa [hfix] using hc
    hTubeSound := hSound }

/-! ## Section 4: Genuine `L3` Commutant-Drain Viability Split & Widening Calling Tier 0a (`Becoming.Frame`) -/

/-- Local expectation agreement relative to a Type I subalgebra `localSubalgebra I J`. -/
def LocalSubalgebraAgree {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (ρ₁ ρ₂ : DensityState (SectorIdx I J)) : Prop :=
  ∀ A ∈ QuantumOperatorLayer.localSubalgebra I J, (A * ρ₁.mat).trace = (A * ρ₂.mat).trace

/-- Quantum viability guard thresholding a commutant observable `B` at expectation `1`. -/
def quantumExpectGuard {n : Type} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (ρ : DensityState n) : Prop :=
  (B * ρ.mat).trace.re = 1

/-- Widened agreement relation exposing `B` expectation alongside all `localSubalgebra` expectations. -/
def WidenedSubalgebraAgree {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
    (ρ₁ ρ₂ : DensityState (SectorIdx I J)) : Prop :=
  LocalSubalgebraAgree I J ρ₁ ρ₂ ∧ (B * ρ₁.mat).trace = (B * ρ₂.mat).trace

/-- **L3 Commutant-Drain Viability Split (`l3_commutant_drain_viability_split`):**
Whenever a Type I sector has multiplicity `j₀ ≠ j₁`, there exist density states `ρSafe` and
`ρDrained` sharing all `localSubalgebra` expectations while splitting `quantumExpectGuard B`,
and **Tier 0a `Becoming.agree_refutes_factorizing_cert`** directly proves no certificate respecting
`LocalSubalgebraAgree` can be both sound and complete on `quantumExpectGuard B`. -/
theorem l3_commutant_drain_viability_split {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (κA : Type) [Fintype κA] [DecidableEq κA]
    (scale : ℕ) {HA : Matrix (SectorIdx I J) (SectorIdx I J) ℂ}
    (hHA : HA ∈ QuantumOperatorLayer.localSubalgebra I J)
    (warnA : ℕ) (threshA : ℝ) (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    ∃ (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
      (ρSafe ρDrained : DensityState (SectorIdx I J)),
      LocalSubalgebraAgree I J ρSafe ρDrained ∧
      quantumExpectGuard B ρSafe ∧
      ¬ quantumExpectGuard B ρDrained ∧
      ∀ (cert : DensityState (SectorIdx I J) → Prop),
        Becoming.Respects (LocalSubalgebraAgree I J) cert →
        ((∀ ρ, cert ρ → quantumExpectGuard B ρ) → ¬ cert ρSafe) ∧
        ((∀ ρ, quantumExpectGuard B ρ → cert ρ) → cert ρDrained) ∧
        ¬ ((∀ ρ, quantumExpectGuard B ρ → cert ρ) ∧
           (∀ ρ, cert ρ → quantumExpectGuard B ρ)) := by
  obtain ⟨B, ρ, Ψ, _, _, _, hLoc, _, _, _, hOne, hZero⟩ :=
    QuantumOperatorLayer.commutant_drain_blind_to_local I J κA scale hHA warnA threshA α₀ hne
  have hAgreePair : LocalSubalgebraAgree I J ρ (Ψ.val.applyDensity ρ) := fun A hA =>
    (hLoc A hA).symm
  have hBadGuard : ¬ quantumExpectGuard B (Ψ.val.applyDensity ρ) := fun hBad => by
    have hBadRe : (B * Ψ.val.apply ρ.mat).trace.re = 1 := hBad
    linarith [hBadRe, hZero]
  refine ⟨B, ρ, Ψ.val.applyDensity ρ, hAgreePair, hOne, hBadGuard, fun cert hResp =>
    Becoming.agree_refutes_factorizing_cert hAgreePair hOne hBadGuard cert hResp⟩

/-- **L3 Boundary Widening Healing (`l3_commutant_widening_heals`):**
Adding `B` into `WidenedSubalgebraAgree` refines `LocalSubalgebraAgree`, respects `quantumExpectGuard B`,
exposes the commutant drain via `Becoming.widening_heals_pair_breaks_agree`, and admits a
pointwise-exact widened certificate via `Becoming.widening_heals_iff`. -/
theorem l3_commutant_widening_heals {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (∀ ρ₁ ρ₂, WidenedSubalgebraAgree I J B ρ₁ ρ₂ → LocalSubalgebraAgree I J ρ₁ ρ₂) ∧
    ((∃ cert : DensityState (SectorIdx I J) → Prop,
        Becoming.Respects (WidenedSubalgebraAgree I J B) cert ∧
        ∀ ρ, cert ρ ↔ quantumExpectGuard B ρ) ↔
      Becoming.Respects (WidenedSubalgebraAgree I J B) (quantumExpectGuard B)) ∧
    Becoming.Respects (WidenedSubalgebraAgree I J B) (quantumExpectGuard B) ∧
    (∀ ρSafe ρDrained,
      quantumExpectGuard B ρSafe →
      ¬ quantumExpectGuard B ρDrained →
      ¬ WidenedSubalgebraAgree I J B ρSafe ρDrained) := by
  have hRef : ∀ ρ₁ ρ₂, WidenedSubalgebraAgree I J B ρ₁ ρ₂ → LocalSubalgebraAgree I J ρ₁ ρ₂ :=
    fun _ _ h => h.1
  have hResp : Becoming.Respects (WidenedSubalgebraAgree I J B) (quantumExpectGuard B) := by
    intro ρ₁ ρ₂ hAgree hOne
    unfold quantumExpectGuard at hOne ⊢
    rw [← hAgree.2]
    exact hOne
  exact ⟨hRef, Becoming.widening_heals_iff hRef, hResp, fun _ _ hYes hNo =>
    Becoming.widening_heals_pair_breaks_agree hYes hNo hResp⟩

end UniversalKernel
