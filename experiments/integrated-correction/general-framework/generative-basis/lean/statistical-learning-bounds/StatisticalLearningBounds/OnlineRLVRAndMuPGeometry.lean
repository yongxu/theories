import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import OperationalSpace.Base
import ProbabilityCore.FiniteProbKrylov
import ProbabilityCore.DonskerVaradhan
import StatisticalLearningBounds.EdgeOfStabilitySelfStabilization
import StatisticalLearningBounds.FlatnessStability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic

/-!
# Online RLVR/GRPO Entropy Collapse, μP Critical Scaling & Heterogeneous-Hessian / 2-Mode EoS Geometry (`StatisticalLearningBounds.OnlineRLVRAndMuPGeometry`)

Frontier Gap 4 (`DLF1`), Layer `L2` (`bridges-domain`; Mathlib standard axioms
`{Classical.choice, Quot.sound, propext}` ONLY; zero custom axioms, zero `sorry`, zero `private` /
`lemma` / `class` / unnamed `instance`, zero `MARKET_WORDS`).

Formalizes three coupled frontiers of modern deep-learning & RLVR training dynamics:

1. **Gap 4a — Online RLVR / GRPO Entropy Collapse & `pass@1` vs. `pass@k` Split
   (`rlvr_multIter_eq_tiltedLaw`, `rlvr_pass1_monotone`, `rlvr_entropy_collapse_under_zero_kl`,
   `rlvr_entropy_floor_preserves_coverage`, `rlvr_verifier_only_fiber_split`,
   `rlvr_verifier_only_coverage_fiber_split_witness`):**
   - Exact equivalence between `t`-step finite-support multiplicative/softmax policy gradient
     (`rlvrMultIter`) and `ProbabilityCore.DonskerVaradhan.tiltedLaw S π₀ r (t * η)`.
   - Under zero KL regularization (`β_KL = 0`), any verifiable reward (`r v ≤ r u` for valid `u ∈ V`
     vs. invalid `v ∈ S \ V`) monotonically raises `pass@1` on `V`, while a strict reward gap
     `δ > 0` on a single selected mode `u₀ ∈ V` drives Shannon entropy `H(π_t) → 0` and collapses
     `pass@k` coverage on every alternative valid mode subset `B ⊆ S \ {u₀}` exponentially (`→ 0`).
   - Under KL/entropy regularization (`1 / β > 0`) against full-support reference prior `π_ref`,
     Donsker–Varadhan duality uniquely selects `qStar = tiltedLaw S π_ref r β`, preserving an exact
     exponential support floor `π_ref u * exp(-β Δr) > 0`, positive `pass@k` coverage floor, and
     strictly positive Shannon entropy (`H(qStar) > 0`).
   - Verifier-only `Becoming.Kernel.Modal.FiberSplit`: two policies matching on verifier `pass@1`
     split multi-mode coverage / entropy, refuting every verifier-closed certificate.

2. **Gap 4b — μP Critical Scaling Window (`mup_scaling_window_trichotomy`,
   `mup_critical_exponents_unique`):**
   - Exact width-`w` (`1 ≤ w`) two-layer `abc`-parametrized predictor
     `f_w(u, v) = w^{-a} ∑_{i=1}^w v_i u_i` with `v_i(0) = w^{-b}`, `η₁(w) = η₀ w^{-c₁}`,
     `η₂(w) = η₀ w^{-c₂}`.
   - Proves the exact scaling trichotomy:
     - **Lazy/NTK collapse** (`a + b + c₁ > 0`, including NTK `(1/2, 0, 0, 0)`): `|Δh(w)| → 0`;
     - **Exploding instability** (`a + b + c₁ < 0 ∨ 1 - 2(a+b) - c₁ > 0 ∨ 1 - 2a - c₂ > 0`,
       including unscaled SP `(0, 1/2, 0, 0)`): at least one update diverges to `+∞`;
     - **Unique μP critical scaling window** (`a + b = 1 ∧ c₁ = -1 ∧ c₂ = 1 - 2a`): maintains
       `|Δh(w)| = |Δf_hidden(w)| = |Δf_readout(w)| = |η₀ e| = Θ(1)` strictly independent of `w`,
       and proves analytic uniqueness of `(a + b, c₁, c₂)` from `Θ(1)` boundedness.

3. **Gap 4c — Block-Heterogeneous Hessian (`SGD` vs. `AdamW`/`Muon`) & 2-Mode Multi-Eigenvalue EoS
   (`sgd_heterogeneous_block_stagnation_wall`, `het_preconditioned_kappa_independent_contraction`,
   `het_misestimated_noise_amplification_wall`, `eos2_multi_eigenvalue_central_flow_breakdown`):**
   - On block-diagonal heterogeneous curvature `L : Fin m → ℝ` with `κ = L_max / L_min ≥ 2`,
     stable isotropic GD (`0 < η < 2 / L_max`) suffers `Ω(κ)` slow-block stagnation, whereas
     curvature/spectral-normalized updates equalize per-block contraction rates independently of `κ`
     (with explicit under-estimation blowup and `1 / L_hat²` stochastic noise amplification wall).
   - Explicit 2-eigenvalue simultaneous `> 2 / η` crossing countermodel over `Matrix.diagonal` and
     `EdgeOfStabilitySelfStabilization.eos_centralFlowDrift`, explaining `slb4` P5's breakdown of
     single-mode Central Flow when two orthogonal sharpness directions simultaneously cross `2 / η`.

4. **Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`):**
   - `rlvrMup_finite_prefix_never_certifies` (`Becoming.FinitePrefixFirewall`) and
     `rlvrMup_dynamics_not_entails_normative` (`Becoming.Kernel.Modal.ParamIndep`,
     `OperationalSpace.metaethical_firewall_universal`).

Rule 2 honesty note: real LLM RLVR rollouts, deep transformer μP across residual blocks, and
coupled multi-layer Hessian spectra introduce finite-sample variance, non-quadratic couplings, and
data-dependent curvature evolution; matching a concrete checkpoint to these premises is empirical
recognition tested prospectively outside these theorems.
-/

namespace StatisticalLearningBounds.OnlineRLVRAndMuPGeometry

open Becoming.Kernel.Modal Becoming.FinitePrefixFirewall
open ProbabilityCore.DonskerVaradhan
open StatisticalLearningBounds.EdgeOfStabilitySelfStabilization
open StatisticalLearningBounds.MaxMarginOptimizerGeometry
open PassThrough Matrix
open scoped BigOperators Topology

/-! ## Section 1: Gap 4a — Online RLVR / GRPO Entropy Collapse & `pass@1` vs. `pass@k` Split -/

/-- Shannon entropy `H(π) = - ∑_{u ∈ S} π(u) log π(u)` on finite support `S`.
In Lean's `Real.log`, `Real.log 0 = 0`, so zero-mass points contribute `0`. -/
noncomputable def rlvrShannonEntropy {U : Type*} (S : Finset U) (π : U → ℝ) : ℝ :=
  -∑ u ∈ S, π u * Real.log (π u)

/-- Single-sample `pass@1` probability mass on valid subset `V`. -/
noncomputable def rlvrPass1 {U : Type*} (V : Finset U) (π : U → ℝ) : ℝ :=
  ∑ u ∈ V, π u

/-- `k`-sample `pass@k` coverage probability `1 - (1 - ∑_{u ∈ B} π(u))^k` on subset `B`. -/
noncomputable def rlvrPassK {U : Type*} (B : Finset U) (π : U → ℝ) (k : ℕ) : ℝ :=
  1 - (1 - ∑ u ∈ B, π u) ^ k

/-- Single multiplicative/softmax policy gradient step on `S` with reward `r` and step size `η`. -/
noncomputable def rlvrMultStep {U : Type*} (S : Finset U) (π r : U → ℝ) (η : ℝ) (u : U) : ℝ :=
  (π u * Real.exp (η * r u)) / ∑ v ∈ S, π v * Real.exp (η * r v)

/-- Iterative `t`-step zero-KL online RLVR/GRPO multiplicative policy update starting from `π₀`. -/
noncomputable def rlvrMultIter {U : Type*} (S : Finset U) (π₀ r : U → ℝ) (η : ℝ) : ℕ → U → ℝ
  | 0 => π₀
  | t + 1 => rlvrMultStep S (rlvrMultIter S π₀ r η t) r η

/-- Bernoulli inequality on `(-∞, 1]`: `1 - k * x ≤ (1 - x)^k` for `x ≤ 1`. -/
theorem rlvr_bernoulli_ineq {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hStep : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hKx2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    rw [pow_succ, Nat.cast_succ]
    nlinarith

/-- Union-bound upper estimate for `pass@k`: `rlvrPassK B π k ≤ k * ∑_{u ∈ B} π(u)`. -/
theorem rlvr_passK_le_mul {U : Type*} (B : Finset U) (π : U → ℝ)
    (h1 : ∑ u ∈ B, π u ≤ 1) (k : ℕ) :
    rlvrPassK B π k ≤ (k : ℝ) * ∑ u ∈ B, π u := by
  unfold rlvrPassK
  have hBern := rlvr_bernoulli_ineq h1 k
  linarith

/-- Self-contained Finset sum split along `V ⊆ S`: `∑_{u ∈ V} f u + ∑_{v ∈ S \ V} f v = ∑_{u ∈ S} f u`. -/
theorem rlvr_sum_sdiff_split {U : Type*} [DecidableEq U] {S V : Finset U}
    (hVS : V ⊆ S) (f : U → ℝ) :
    (∑ u ∈ V, f u) + (∑ v ∈ S \ V, f v) = ∑ u ∈ S, f u := by
  have hFiltIn : S.filter (fun u => u ∈ V) = V := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun hu => ⟨hVS hu, hu⟩⟩
  have hFiltOut : S.filter (fun u => ¬ (u ∈ V)) = S \ V := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff]
  have hSplit := Finset.sum_filter_add_sum_filter_not S (fun u => u ∈ V) f
  rwa [hFiltIn, hFiltOut] at hSplit

/-- Self-contained convergence of a finite sum of `ℕ → ℝ` sequences each tending to `0`. -/
theorem rlvr_tendsto_finset_sum_zero {β : Type*} [DecidableEq β]
    (s : Finset β) (f : β → ℕ → ℝ)
    (hf : ∀ b ∈ s, Filter.Tendsto (f b) Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto (fun t : ℕ => ∑ b ∈ s, f b t) Filter.atTop (nhds (0 : ℝ)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hEq : (fun t => ∑ b ∈ insert a s, f b t) = fun t => f a t + ∑ b ∈ s, f b t := by
      funext t
      exact Finset.sum_insert ha
    rw [hEq]
    have haT := hf a (Finset.mem_insert_self a s)
    have hsT := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [zero_add] using haT.add hsT

/-- **Exact Multiplicative-RLVR to Tilted-Law Identity (`rlvr_multIter_eq_tiltedLaw`):**
On every `u ∈ S`, `t` steps of multiplicative RLVR policy updates equal the Donsker–Varadhan
exponentially tilted Gibbs law `tiltedLaw S π₀ r (t * η)`. -/
theorem rlvr_multIter_eq_tiltedLaw {U : Type*} (S : Finset U) (π₀ r : U → ℝ) (η : ℝ)
    (hπ : IsFullSupportPrior S π₀) :
    ∀ t : ℕ, ∀ u ∈ S,
      rlvrMultIter S π₀ r η t u = tiltedLaw S π₀ r ((t : ℝ) * η) u := by
  intro t
  induction t with
  | zero =>
    intro u _
    unfold rlvrMultIter tiltedLaw partitionFn
    simp [hπ.2]
  | succ t ih =>
    intro u hu
    unfold rlvrMultIter rlvrMultStep
    set Zt : ℝ := partitionFn S π₀ r ((t : ℝ) * η)
    have hZtPos : 0 < Zt := partitionFn_pos S π₀ r ((t : ℝ) * η) hπ
    have hTerm : ∀ v ∈ S,
        rlvrMultIter S π₀ r η t v * Real.exp (η * r v) =
          (π₀ v * Real.exp (((t + 1 : ℕ) : ℝ) * η * r v)) / Zt := by
      intro v hv
      rw [ih v hv]
      unfold tiltedLaw
      have hMulExp :
          Real.exp (((t : ℝ) * η) * r v) * Real.exp (η * r v) =
            Real.exp (((t + 1 : ℕ) : ℝ) * η * r v) := by
        rw [← Real.exp_add]
        congr 1
        rw [Nat.cast_succ]
        ring
      calc
        ((π₀ v * Real.exp (((t : ℝ) * η) * r v)) / Zt) * Real.exp (η * r v)
            = (π₀ v * (Real.exp (((t : ℝ) * η) * r v) * Real.exp (η * r v))) / Zt := by ring
        _ = (π₀ v * Real.exp (((t + 1 : ℕ) : ℝ) * η * r v)) / Zt := by rw [hMulExp]
    have hDenEq :
        ∑ v ∈ S, rlvrMultIter S π₀ r η t v * Real.exp (η * r v) =
          partitionFn S π₀ r (((t + 1 : ℕ) : ℝ) * η) / Zt := by
      rw [Finset.sum_congr rfl hTerm, ← Finset.sum_div]
      rfl
    rw [hTerm u hu, hDenEq, div_div_div_cancel_right₀ hZtPos.ne']
    rfl

/-- **Monotone `pass@1` Improvement (`rlvr_pass1_monotone`):**
Whenever every valid output `u ∈ V` has verifiable reward `≥` every invalid output `v ∈ S \ V` and
`0 ≤ η`, online zero-KL multiplicative RLVR monotonically raises `pass@1` on `V`. -/
theorem rlvr_pass1_monotone {U : Type*} [DecidableEq U] (S V : Finset U)
    (π₀ r : U → ℝ) {η : ℝ} (hπ : IsFullSupportPrior S π₀) (hVS : V ⊆ S) (hη : 0 ≤ η)
    (hVer : ∀ u ∈ V, ∀ v ∈ S \ V, r v ≤ r u) :
    ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ →
      rlvrPass1 V (rlvrMultIter S π₀ r η t₁) ≤ rlvrPass1 V (rlvrMultIter S π₀ r η t₂) := by
  intro t₁ t₂ ht
  let A : ℕ → ℝ := fun t => ∑ u ∈ V, π₀ u * Real.exp ((t : ℝ) * η * r u)
  let B : ℕ → ℝ := fun t => ∑ v ∈ S \ V, π₀ v * Real.exp ((t : ℝ) * η * r v)
  have hSplitZ : ∀ t : ℕ, A t + B t = partitionFn S π₀ r ((t : ℝ) * η) := by
    intro t
    unfold partitionFn
    exact rlvr_sum_sdiff_split hVS (fun u => π₀ u * Real.exp ((t : ℝ) * η * r u))
  have hPassEq : ∀ t : ℕ,
      rlvrPass1 V (rlvrMultIter S π₀ r η t) = A t / (A t + B t) := by
    intro t
    unfold rlvrPass1
    have hCon :
        ∑ u ∈ V, rlvrMultIter S π₀ r η t u =
          ∑ u ∈ V, tiltedLaw S π₀ r ((t : ℝ) * η) u :=
      Finset.sum_congr rfl fun u hu =>
        rlvr_multIter_eq_tiltedLaw S π₀ r η hπ t u (hVS hu)
    rw [hCon]
    unfold tiltedLaw
    rw [← Finset.sum_div, hSplitZ t]
  rw [hPassEq t₁, hPassEq t₂]
  have hZ1Pos : 0 < A t₁ + B t₁ := by
    rw [hSplitZ t₁]
    exact partitionFn_pos S π₀ r ((t₁ : ℝ) * η) hπ
  have hZ2Pos : 0 < A t₂ + B t₂ := by
    rw [hSplitZ t₂]
    exact partitionFn_pos S π₀ r ((t₂ : ℝ) * η) hπ
  rw [div_le_div_iff₀ hZ1Pos hZ2Pos]
  have hCross : A t₁ * B t₂ ≤ A t₂ * B t₁ := by
    have hExpand12 :
        A t₁ * B t₂ =
          ∑ u ∈ V, ∑ v ∈ S \ V,
            (π₀ u * π₀ v) * Real.exp ((t₁ : ℝ) * η * r u + (t₂ : ℝ) * η * r v) := by
      dsimp only [A, B]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Real.exp_add]
      ring
    have hExpand21 :
        A t₂ * B t₁ =
          ∑ u ∈ V, ∑ v ∈ S \ V,
            (π₀ u * π₀ v) * Real.exp ((t₂ : ℝ) * η * r u + (t₁ : ℝ) * η * r v) := by
      dsimp only [A, B]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Real.exp_add]
      ring
    rw [hExpand12, hExpand21]
    refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
    have hπPos : 0 ≤ π₀ u * π₀ v :=
      mul_nonneg (hπ.1 u (hVS hu)).le (hπ.1 v (Finset.mem_sdiff.mp hv).1).le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hπPos
    have hDt : (0 : ℝ) ≤ (t₂ : ℝ) - (t₁ : ℝ) := sub_nonneg.mpr (by exact_mod_cast ht)
    have hDr : 0 ≤ r u - r v := sub_nonneg.mpr (hVer u hu v hv)
    have hProd : 0 ≤ ((t₂ : ℝ) - (t₁ : ℝ)) * η * (r u - r v) :=
      mul_nonneg (mul_nonneg hDt hη) hDr
    linarith
  linarith

/-- **Online RLVR / GRPO Entropy & Coverage Collapse (`rlvr_entropy_collapse_under_zero_kl`):**
When zero-KL online multiplicative RLVR (`rlvrMultIter`) reinforces a valid mode `u₀ ∈ V ⊆ S` with
strict reward gap `δ > 0` over all other `u ∈ S \ {u₀}` while valid modes dominate invalid ones:
1. `pass@1` on `V` rises monotonically (`rlvr_pass1_monotone`) and converges to `1` (`→ 1`);
2. Shannon entropy `rlvrShannonEntropy S (π_t)` collapses to `0` (`→ 0`);
3. Total mass on any alternative mode subset `B ⊆ S \ {u₀}` decays exponentially
   `≤ (∑_{u ∈ B} π₀(u) / π₀(u₀)) * exp(-t * η * δ)`, and `rlvrPassK B (π_t) k → 0` for EVERY `k`. -/
theorem rlvr_entropy_collapse_under_zero_kl {U : Type*} [DecidableEq U] (S V B : Finset U)
    (π₀ r : U → ℝ) {u₀ : U} {η δ : ℝ}
    (hπ : IsFullSupportPrior S π₀) (hVS : V ⊆ S) (hu₀V : u₀ ∈ V)
    (hBS : B ⊆ S) (hu₀B : u₀ ∉ B)
    (hη : 0 < η) (hδ : 0 < δ)
    (hVer : ∀ u ∈ V, ∀ v ∈ S \ V, r v ≤ r u)
    (hGap : ∀ u ∈ S, u ≠ u₀ → r u ≤ r u₀ - δ) :
    let π := rlvrMultIter S π₀ r η
    ((∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → rlvrPass1 V (π t₁) ≤ rlvrPass1 V (π t₂)) ∧
      Filter.Tendsto (fun t : ℕ => rlvrPass1 V (π t)) Filter.atTop (nhds 1)) ∧
    Filter.Tendsto (fun t : ℕ => rlvrShannonEntropy S (π t)) Filter.atTop (nhds 0) ∧
    ((∀ t : ℕ, ∑ u ∈ B, π t u ≤
        (∑ u ∈ B, π₀ u / π₀ u₀) * Real.exp (-(t : ℝ) * η * δ)) ∧
      (∀ k : ℕ, Filter.Tendsto (fun t : ℕ => rlvrPassK B (π t) k) Filter.atTop (nhds 0))) := by
  intro π
  have hu₀S : u₀ ∈ S := hVS hu₀V
  have hπu₀ : 0 < π₀ u₀ := hπ.1 u₀ hu₀S
  have hNonTop : ∀ t : ℕ, ∀ u ∈ S, u ≠ u₀ →
      π t u ≤ (π₀ u / π₀ u₀) * Real.exp (-(t : ℝ) * η * δ) := by
    intro t u hu hne
    dsimp only [π]
    rw [rlvr_multIter_eq_tiltedLaw S π₀ r η hπ t u hu]
    unfold tiltedLaw
    have hTermNN : ∀ v ∈ S, 0 ≤ π₀ v * Real.exp ((t : ℝ) * η * r v) :=
      fun v hv => mul_nonneg (hπ.1 v hv).le (Real.exp_pos _).le
    have hZGe : π₀ u₀ * Real.exp ((t : ℝ) * η * r u₀) ≤
        partitionFn S π₀ r ((t : ℝ) * η) :=
      Finset.single_le_sum hTermNN hu₀S
    have hDiv : (π₀ u * Real.exp ((t : ℝ) * η * r u)) / partitionFn S π₀ r ((t : ℝ) * η) ≤
        (π₀ u * Real.exp ((t : ℝ) * η * r u)) / (π₀ u₀ * Real.exp ((t : ℝ) * η * r u₀)) :=
      div_le_div_of_nonneg_left (mul_nonneg (hπ.1 u hu).le (Real.exp_pos _).le)
        (mul_pos hπu₀ (Real.exp_pos _)) hZGe
    have hExpSub :
        Real.exp ((t : ℝ) * η * r u) / Real.exp ((t : ℝ) * η * r u₀) =
          Real.exp ((t : ℝ) * η * (r u - r u₀)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hExpLe :
        Real.exp ((t : ℝ) * η * (r u - r u₀)) ≤ Real.exp (-(t : ℝ) * η * δ) := by
      apply Real.exp_le_exp.mpr
      have htη : 0 ≤ (t : ℝ) * η := mul_nonneg (Nat.cast_nonneg t) hη.le
      have hru : r u - r u₀ ≤ -δ := by linarith [hGap u hu hne]
      nlinarith
    calc
      (π₀ u * Real.exp ((t : ℝ) * η * r u)) / partitionFn S π₀ r ((t : ℝ) * η)
          ≤ (π₀ u * Real.exp ((t : ℝ) * η * r u)) /
              (π₀ u₀ * Real.exp ((t : ℝ) * η * r u₀)) := hDiv
      _ = (π₀ u / π₀ u₀) *
            (Real.exp ((t : ℝ) * η * r u) / Real.exp ((t : ℝ) * η * r u₀)) := by ring
      _ = (π₀ u / π₀ u₀) * Real.exp ((t : ℝ) * η * (r u - r u₀)) := by rw [hExpSub]
      _ ≤ (π₀ u / π₀ u₀) * Real.exp (-(t : ℝ) * η * δ) :=
            mul_le_mul_of_nonneg_left hExpLe (div_nonneg (hπ.1 u hu).le hπu₀.le)
  have hPiNonneg : ∀ t : ℕ, ∀ u ∈ S, 0 ≤ π t u := by
    intro t u hu
    dsimp only [π]
    rw [rlvr_multIter_eq_tiltedLaw S π₀ r η hπ t u hu]
    exact (tiltedLaw_pos S π₀ r ((t : ℝ) * η) hπ hu).le
  have hSumOne : ∀ t : ℕ, ∑ u ∈ S, π t u = 1 := by
    intro t
    have hCon : ∑ u ∈ S, π t u = ∑ u ∈ S, tiltedLaw S π₀ r ((t : ℝ) * η) u :=
      Finset.sum_congr rfl fun u hu => rlvr_multIter_eq_tiltedLaw S π₀ r η hπ t u hu
    rw [hCon]
    exact sum_tiltedLaw S π₀ r ((t : ℝ) * η) hπ
  have hExpDecay :
      Filter.Tendsto (fun t : ℕ => Real.exp (-(t : ℝ) * η * δ)) Filter.atTop (nhds 0) := by
    have hRate : 0 < η * δ := mul_pos hη hδ
    have hComp : Filter.Tendsto (fun t : ℕ => Real.exp (-((η * δ) * (t : ℝ))))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hRate)
    refine hComp.congr (fun t => ?_)
    ring_nf
  have hNonTopZero : ∀ u ∈ S, u ≠ u₀ →
      Filter.Tendsto (fun t : ℕ => π t u) Filter.atTop (nhds 0) := by
    intro u hu hne
    have hUpLim :
        Filter.Tendsto (fun t : ℕ => (π₀ u / π₀ u₀) * Real.exp (-(t : ℝ) * η * δ))
          Filter.atTop (nhds 0) := by
      simpa [mul_zero] using hExpDecay.const_mul (π₀ u / π₀ u₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpLim
      (Filter.Eventually.of_forall fun t => hPiNonneg t u hu)
      (Filter.Eventually.of_forall fun t => hNonTop t u hu hne)
  have hTopOne : Filter.Tendsto (fun t : ℕ => π t u₀) Filter.atTop (nhds 1) := by
    have hEraseEq : ∀ t : ℕ, π t u₀ = 1 - ∑ u ∈ S.erase u₀, π t u := by
      intro t
      have hSplit := Finset.add_sum_erase S (π t) hu₀S
      linarith [hSumOne t]
    have hEraseLim :
        Filter.Tendsto (fun t : ℕ => ∑ u ∈ S.erase u₀, π t u) Filter.atTop (nhds 0) :=
      rlvr_tendsto_finset_sum_zero (S.erase u₀) (fun u t => π t u) fun u hu =>
        hNonTopZero u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1
    have hSubLim : Filter.Tendsto (fun t : ℕ => 1 - ∑ u ∈ S.erase u₀, π t u)
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hEraseLim
    simpa [sub_zero] using hSubLim.congr (fun t => (hEraseEq t).symm)
  have hPass1Mono := rlvr_pass1_monotone S V π₀ r hπ hVS hη.le hVer
  have hPass1Lim : Filter.Tendsto (fun t : ℕ => rlvrPass1 V (π t)) Filter.atTop (nhds 1) := by
    have hLo : ∀ t : ℕ, π t u₀ ≤ rlvrPass1 V (π t) := fun t =>
      Finset.single_le_sum (fun u hu => hPiNonneg t u (hVS hu)) hu₀V
    have hHi : ∀ t : ℕ, rlvrPass1 V (π t) ≤ 1 := by
      intro t
      unfold rlvrPass1
      calc ∑ u ∈ V, π t u ≤ ∑ u ∈ S, π t u :=
            Finset.sum_le_sum_of_subset_of_nonneg hVS fun u hu _ => hPiNonneg t u hu
        _ = 1 := hSumOne t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hTopOne tendsto_const_nhds
      (Filter.Eventually.of_forall hLo) (Filter.Eventually.of_forall hHi)
  have hEntLim :
      Filter.Tendsto (fun t : ℕ => rlvrShannonEntropy S (π t)) Filter.atTop (nhds 0) := by
    have hEachTerm : ∀ u ∈ S,
        Filter.Tendsto (fun t : ℕ => π t u * Real.log (π t u)) Filter.atTop (nhds 0) := by
      intro u hu
      by_cases heq : u = u₀
      · subst heq
        have hCont := Real.continuous_mul_log.continuousAt.tendsto.comp hTopOne
        simpa [Real.log_one, mul_zero] using hCont
      · have hCont := Real.continuous_mul_log.continuousAt.tendsto.comp (hNonTopZero u hu heq)
        simpa [Real.log_zero, zero_mul] using hCont
    have hSumLim :
        Filter.Tendsto (fun t : ℕ => ∑ u ∈ S, π t u * Real.log (π t u)) Filter.atTop (nhds 0) :=
      rlvr_tendsto_finset_sum_zero S (fun u t => π t u * Real.log (π t u)) hEachTerm
    have hNegLim := hSumLim.neg
    simpa [rlvrShannonEntropy] using hNegLim
  have hBLe : ∀ t : ℕ,
      ∑ u ∈ B, π t u ≤ (∑ u ∈ B, π₀ u / π₀ u₀) * Real.exp (-(t : ℝ) * η * δ) := by
    intro t
    calc ∑ u ∈ B, π t u
        ≤ ∑ u ∈ B, (π₀ u / π₀ u₀) * Real.exp (-(t : ℝ) * η * δ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hne : u ≠ u₀ := fun heq => hu₀B (heq ▸ hu)
          exact hNonTop t u (hBS hu) hne
      _ = (∑ u ∈ B, π₀ u / π₀ u₀) * Real.exp (-(t : ℝ) * η * δ) :=
            (Finset.sum_mul B _ _).symm
  have hBNonneg : ∀ t : ℕ, 0 ≤ ∑ u ∈ B, π t u :=
    fun t => Finset.sum_nonneg fun u hu => hPiNonneg t u (hBS hu)
  have hBLeOne : ∀ t : ℕ, ∑ u ∈ B, π t u ≤ 1 := by
    intro t
    calc ∑ u ∈ B, π t u ≤ ∑ u ∈ S, π t u :=
          Finset.sum_le_sum_of_subset_of_nonneg hBS fun u hu _ => hPiNonneg t u hu
      _ = 1 := hSumOne t
  have hPassKLim : ∀ k : ℕ,
      Filter.Tendsto (fun t : ℕ => rlvrPassK B (π t) k) Filter.atTop (nhds 0) := by
    intro k
    have hZeroEv : ∀ᶠ t : ℕ in Filter.atTop, 0 ≤ rlvrPassK B (π t) k := by
      filter_upwards with t
      unfold rlvrPassK
      have h1m : 1 - ∑ u ∈ B, π t u ≤ 1 := by linarith [hBNonneg t]
      have h1mNN : 0 ≤ 1 - ∑ u ∈ B, π t u := by linarith [hBLeOne t]
      have hPowLe : (1 - ∑ u ∈ B, π t u) ^ k ≤ 1 := pow_le_one₀ h1mNN h1m
      linarith
    have hUpEv : ∀ᶠ t : ℕ in Filter.atTop,
        rlvrPassK B (π t) k ≤
          ((k : ℝ) * ∑ u ∈ B, π₀ u / π₀ u₀) * Real.exp (-(t : ℝ) * η * δ) := by
      filter_upwards with t
      have hk := rlvr_passK_le_mul B (π t) (hBLeOne t) k
      have hMul := mul_le_mul_of_nonneg_left (hBLe t) (Nat.cast_nonneg k)
      linarith
    have hUpLim :
        Filter.Tendsto
          (fun t : ℕ => ((k : ℝ) * ∑ u ∈ B, π₀ u / π₀ u₀) * Real.exp (-(t : ℝ) * η * δ))
          Filter.atTop (nhds 0) := by
      simpa [mul_zero] using hExpDecay.const_mul ((k : ℝ) * ∑ u ∈ B, π₀ u / π₀ u₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpLim hZeroEv hUpEv
  exact ⟨⟨hPass1Mono, hPass1Lim⟩, hEntLim, ⟨hBLe, hPassKLim⟩⟩

/-- **KL / Entropy Regularization Preserves Multi-Mode Coverage (`rlvr_entropy_floor_preserves_coverage`):**
Under finite KL regularization `τ = 1 / β > 0` (`β > 0`) against full-support reference prior `π_ref`
and bounded reward `r u ∈ [r_min, r_max]`:
1. `qStar := tiltedLaw S π_ref r β` uniquely maximizes `E_q[r] - (1/β) KL(q ‖ π_ref)` (`dvObjective`);
2. Every mode `u ∈ S` retains the strict exponential support floor
   `π_ref u * exp(-β * (r_max - r_min)) ≤ qStar u` (`0 < qStar u`);
3. Any nonempty alternative valid mode set `B ⊆ S` preserves a positive `pass@k` coverage floor
   for all `k ≥ 1`;
4. Whenever `S` has at least two distinct modes, Shannon entropy stays strictly positive
   `0 < rlvrShannonEntropy S qStar`. -/
theorem rlvr_entropy_floor_preserves_coverage {U : Type*} [DecidableEq U] (S B : Finset U)
    (π_ref r : U → ℝ) {β r_min r_max : ℝ}
    (hπ : IsFullSupportPrior S π_ref) (hβ : 0 < β)
    (hR : ∀ u ∈ S, r_min ≤ r u ∧ r u ≤ r_max)
    (hBS : B ⊆ S) (hBNe : B.Nonempty)
    {u₁ u₂ : U} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hne : u₁ ≠ u₂) :
    let qStar := tiltedLaw S π_ref r β
    (dvObjective S π_ref r β qStar = riskSensitiveValue S π_ref r β ∧
      ∀ q : U → ℝ, IsSimplexDist S q →
        dvObjective S π_ref r β q ≤ dvObjective S π_ref r β qStar ∧
        (dvObjective S π_ref r β q = dvObjective S π_ref r β qStar ↔
          ∀ u ∈ S, q u = qStar u)) ∧
    (∀ u ∈ S, π_ref u * Real.exp (-β * (r_max - r_min)) ≤ qStar u ∧ 0 < qStar u) ∧
    (let pB := ∑ u ∈ B, π_ref u * Real.exp (-β * (r_max - r_min))
     0 < pB ∧ pB ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → 0 < 1 - (1 - pB) ^ k ∧
       1 - (1 - pB) ^ k ≤ rlvrPassK B qStar k) ∧
    0 < rlvrShannonEntropy S qStar := by
  intro qStar
  have hDvOpt := dvObjective_tiltedLaw S π_ref r hπ hβ
  have hDvIff : ∀ q : U → ℝ, IsSimplexDist S q →
      dvObjective S π_ref r β q ≤ dvObjective S π_ref r β qStar ∧
      (dvObjective S π_ref r β q = dvObjective S π_ref r β qStar ↔
        ∀ u ∈ S, q u = qStar u) := by
    intro q hq
    have hLe := dvObjective_le_riskSensitiveValue S π_ref r q hπ hq hβ
    have hEq := dvObjective_eq_riskSensitiveValue_iff S π_ref r q hπ hq hβ
    rw [hDvOpt]
    exact ⟨hLe, hEq⟩
  have hZPos : 0 < partitionFn S π_ref r β := partitionFn_pos S π_ref r β hπ
  have hZLe : partitionFn S π_ref r β ≤ Real.exp (β * r_max) := by
    calc partitionFn S π_ref r β
        = ∑ u ∈ S, π_ref u * Real.exp (β * r u) := rfl
      _ ≤ ∑ u ∈ S, π_ref u * Real.exp (β * r_max) := by
          refine Finset.sum_le_sum fun u hu => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hπ.1 u hu).le
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hR u hu).2 hβ.le)
      _ = (∑ u ∈ S, π_ref u) * Real.exp (β * r_max) := (Finset.sum_mul S _ _).symm
      _ = Real.exp (β * r_max) := by rw [hπ.2, one_mul]
  have hFloor : ∀ u ∈ S,
      π_ref u * Real.exp (-β * (r_max - r_min)) ≤ qStar u ∧ 0 < qStar u := by
    intro u hu
    have hPos : 0 < qStar u := tiltedLaw_pos S π_ref r β hπ hu
    have hNumGe : π_ref u * Real.exp (β * r_min) ≤ π_ref u * Real.exp (β * r u) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hR u hu).1 hβ.le))
        (hπ.1 u hu).le
    have hDiv :
        (π_ref u * Real.exp (β * r_min)) / Real.exp (β * r_max) ≤
          (π_ref u * Real.exp (β * r u)) / partitionFn S π_ref r β := by
      calc (π_ref u * Real.exp (β * r_min)) / Real.exp (β * r_max)
          ≤ (π_ref u * Real.exp (β * r u)) / Real.exp (β * r_max) :=
            div_le_div_of_nonneg_right hNumGe (Real.exp_pos _).le
        _ ≤ (π_ref u * Real.exp (β * r u)) / partitionFn S π_ref r β :=
            div_le_div_of_nonneg_left (mul_nonneg (hπ.1 u hu).le (Real.exp_pos _).le)
              hZPos hZLe
    have hExpSub :
        (π_ref u * Real.exp (β * r_min)) / Real.exp (β * r_max) =
          π_ref u * Real.exp (-β * (r_max - r_min)) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    rw [hExpSub] at hDiv
    exact ⟨hDiv, hPos⟩
  let pB : ℝ := ∑ u ∈ B, π_ref u * Real.exp (-β * (r_max - r_min))
  have hpBPos : 0 < pB := by
    obtain ⟨uB, huB⟩ := hBNe
    have hTermNN : ∀ u ∈ B, 0 ≤ π_ref u * Real.exp (-β * (r_max - r_min)) :=
      fun u hu => mul_nonneg (hπ.1 u (hBS hu)).le (Real.exp_pos _).le
    have hTermPos : 0 < π_ref uB * Real.exp (-β * (r_max - r_min)) :=
      mul_pos (hπ.1 uB (hBS huB)) (Real.exp_pos _)
    exact lt_of_lt_of_le hTermPos (Finset.single_le_sum hTermNN huB)
  have hpBLeQ : pB ≤ ∑ u ∈ B, qStar u :=
    Finset.sum_le_sum fun u hu => (hFloor u (hBS hu)).1
  have hQSumLeOne : ∑ u ∈ B, qStar u ≤ 1 := by
    calc ∑ u ∈ B, qStar u
        ≤ ∑ u ∈ S, qStar u :=
          Finset.sum_le_sum_of_subset_of_nonneg hBS fun u hu _ => (hFloor u hu).2.le
      _ = 1 := sum_tiltedLaw S π_ref r β hπ
  have hpBLeOne : pB ≤ 1 := hpBLeQ.trans hQSumLeOne
  have hPassKFloor : ∀ k : ℕ, 1 ≤ k →
      0 < 1 - (1 - pB) ^ k ∧ 1 - (1 - pB) ^ k ≤ rlvrPassK B qStar k := by
    intro k hk
    have h1mPos : 0 ≤ 1 - pB := sub_nonneg.mpr hpBLeOne
    have h1mLt : 1 - pB < 1 := by linarith
    have hkNe : k ≠ 0 := by omega
    have hPowLt : (1 - pB) ^ k < 1 := pow_lt_one₀ h1mPos h1mLt hkNe
    have hQNN : 0 ≤ 1 - ∑ u ∈ B, qStar u := sub_nonneg.mpr hQSumLeOne
    have hQLe : 1 - ∑ u ∈ B, qStar u ≤ 1 - pB := by linarith
    have hPowMono : (1 - ∑ u ∈ B, qStar u) ^ k ≤ (1 - pB) ^ k :=
      pow_le_pow_left₀ hQNN hQLe k
    unfold rlvrPassK
    exact ⟨by linarith, by linarith⟩
  have hEntPos : 0 < rlvrShannonEntropy S qStar := by
    have hSumQ : ∑ u ∈ S, qStar u = 1 := sum_tiltedLaw S π_ref r β hπ
    have hLtOne : ∀ u ∈ S, qStar u < 1 := by
      intro u hu
      by_cases h1 : u = u₁
      · have hNe2 : u₂ ≠ u := fun heq => hne (h1 ▸ heq.symm)
        have hPair : qStar u + qStar u₂ ≤ ∑ v ∈ S, qStar v := by
          have hSplit := Finset.add_sum_erase S qStar hu
          have hMem : u₂ ∈ S.erase u := Finset.mem_erase.mpr ⟨hNe2, hu₂⟩
          have hSingle := Finset.single_le_sum
            (fun v hv => (hFloor v (Finset.mem_erase.mp hv).2).2.le) hMem
          linarith
        linarith [(hFloor u₂ hu₂).2]
      · have hPair : qStar u + qStar u₁ ≤ ∑ v ∈ S, qStar v := by
          have hSplit := Finset.add_sum_erase S qStar hu
          have hMem : u₁ ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm h1, hu₁⟩
          have hSingle := Finset.single_le_sum
            (fun v hv => (hFloor v (Finset.mem_erase.mp hv).2).2.le) hMem
          linarith
        linarith [(hFloor u₁ hu₁).2]
    have hTermPos : ∀ u ∈ S, 0 < -(qStar u * Real.log (qStar u)) := by
      intro u hu
      have hqPos := (hFloor u hu).2
      have hLogNeg : Real.log (qStar u) < 0 := Real.log_neg hqPos (hLtOne u hu)
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hqPos hLogNeg)
    have hSumPos : 0 < ∑ u ∈ S, -(qStar u * Real.log (qStar u)) := by
      have hTermNN : ∀ u ∈ S, 0 ≤ -(qStar u * Real.log (qStar u)) :=
        fun u hu => (hTermPos u hu).le
      exact lt_of_lt_of_le (hTermPos u₁ hu₁) (Finset.single_le_sum hTermNN hu₁)
    have hNegEq : rlvrShannonEntropy S qStar = ∑ u ∈ S, -(qStar u * Real.log (qStar u)) := by
      unfold rlvrShannonEntropy
      rw [Finset.sum_neg_distrib]
    rw [hNegEq]
    exact hSumPos
  exact ⟨⟨hDvOpt, hDvIff⟩, hFloor, ⟨hpBPos, hpBLeOne, hPassKFloor⟩, hEntPos⟩

/-- **General Verifier-Only `FiberSplit` (`rlvr_verifier_only_fiber_split`):**
Whenever two policies/states `a, b` produce identical finite verifier readout `ver a = ver b` while
splitting `Cov a ∧ ¬ Cov b` (multi-mode coverage / uncollapsed entropy / non-shortcut validity),
`FiberSplit ver Cov` refutes every decoder reading only `ver` and every `ver`-closed certificate. -/
theorem rlvr_verifier_only_fiber_split {Resp VerOut : Type*}
    (ver : Resp → VerOut) (Cov : Resp → Prop) {a b : Resp}
    (hAgree : ver a = ver b) (hYes : Cov a) (hNo : ¬ Cov b) :
    FiberSplit ver Cov ∧
    (¬ ∃ d : VerOut → Prop, ∀ s, Cov s ↔ d (ver s)) ∧
    (∀ cert : Resp → Prop, Closed (fun x y => ver x = ver y) cert →
      ¬ ((∀ s, Cov s → cert s) ∧ (∀ s, cert s → Cov s))) :=
  have hSplit : FiberSplit ver Cov := ⟨a, b, hAgree, hYes, hNo⟩
  ⟨hSplit, fiberSplit_refutes_reads_off hSplit,
   fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩

/-- **Concrete Verifier-Only `pass@1` vs. `pass@2` / Entropy `FiberSplit` Witness
(`rlvr_verifier_only_coverage_fiber_split_witness`):**
On valid set `Fin 2` (`V = Finset.univ`), uniform policy `π_cov = (1/2, 1/2)` and collapsed
policy `π_col = (1, 0)` share identical `rlvrPass1 Finset.univ = 1`, yet `π_cov` preserves
`rlvrPassK {1} = 1/2 > 0` and positive Shannon entropy `log 2 > 0` while `π_col` has `0` coverage
on `{1}` and `0` entropy (`FiberSplit`). -/
theorem rlvr_verifier_only_coverage_fiber_split_witness :
    let V : Finset (Fin 2) := Finset.univ
    let B : Finset (Fin 2) := {1}
    let π_cov : Fin 2 → ℝ := fun _ => 1 / 2
    let π_col : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let pass1Proj : (Fin 2 → ℝ) → ℝ := rlvrPass1 V
    let hasAltCoverage : (Fin 2 → ℝ) → Prop := fun π => 0 < rlvrPassK B π 2 ∧ 0 < rlvrShannonEntropy V π
    pass1Proj π_cov = 1 ∧
    pass1Proj π_col = 1 ∧
    rlvrPassK B π_cov 2 = 3 / 4 ∧
    rlvrPassK B π_col 2 = 0 ∧
    rlvrShannonEntropy V π_cov = Real.log 2 ∧
    rlvrShannonEntropy V π_col = 0 ∧
    FiberSplit pass1Proj hasAltCoverage ∧
    (¬ ∃ d : ℝ → Prop, ∀ π, hasAltCoverage π ↔ d (pass1Proj π)) := by
  intro V B π_cov π_col pass1Proj hasAltCoverage
  have hP1Cov : pass1Proj π_cov = 1 := by
    simp [pass1Proj, rlvrPass1, V, π_cov]
  have hP1Col : pass1Proj π_col = 1 := by
    simp [pass1Proj, rlvrPass1, V, π_col]
  have hPKCov : rlvrPassK B π_cov 2 = 3 / 4 := by
    simp [rlvrPassK, B, π_cov]
    norm_num
  have hPKCol : rlvrPassK B π_col 2 = 0 := by
    simp [rlvrPassK, B, π_col]
  have hEntCov : rlvrShannonEntropy V π_cov = Real.log 2 := by
    unfold rlvrShannonEntropy
    simp only [V, π_cov, Fin.sum_univ_two]
    have hHalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hHalf]
    ring
  have hEntCol : rlvrShannonEntropy V π_col = 0 := by
    unfold rlvrShannonEntropy
    simp only [V, π_col, Fin.sum_univ_two]
    norm_num
  have hYes : hasAltCoverage π_cov := by
    refine ⟨?_, ?_⟩
    · rw [hPKCov]; norm_num
    · rw [hEntCov]; exact Real.log_pos (by norm_num)
  have hNo : ¬ hasAltCoverage π_col := by
    intro hC
    linarith [hC.1, hPKCol]
  have hFib := rlvr_verifier_only_fiber_split pass1Proj hasAltCoverage (hP1Cov.trans hP1Col.symm) hYes hNo
  exact ⟨hP1Cov, hP1Col, hPKCov, hPKCol, hEntCov, hEntCol, hFib.1, hFib.2.1⟩

/-! ## Section 2: Gap 4b — μP Critical Scaling Window -/

/-- Exact width-`w` two-layer `abc`-parametrized predictor
`f_w(u, v) = w^{-a} ∑_{i : Fin w} v_i u_i`. -/
noncomputable def mupTwoLayerPred (w : ℕ) (a : ℝ) (u v : Fin w → ℝ) : ℝ :=
  (w : ℝ) ^ (-a) * ∑ i : Fin w, v i * u i

/-- Exact 1-step hidden feature update `Δh(w) = -η₁(w) * e * ∂f_w/∂u_i` at `v_i(0) = w^{-b}`,
`η₁(w) = η₀ w^{-c₁}`: `Δh(w) = -(η₀ * e) * w^{-(a + b + c₁)}`. -/
noncomputable def mupHiddenUpdate (w : ℕ) (a b c₁ η₀ e : ℝ) : ℝ :=
  -((η₀ * (w : ℝ) ^ (-c₁)) * e * ((w : ℝ) ^ (-a) * (w : ℝ) ^ (-b)))

/-- Exact 1-step hidden-layer contribution to output update
`Δf_hidden(w) = w^{-a} ∑_{i : Fin w} v_i(0) Δh(w)`. -/
noncomputable def mupOutputHiddenContrib (w : ℕ) (a b c₁ η₀ e : ℝ) : ℝ :=
  (w : ℝ) ^ (-a) * ∑ _i : Fin w, (w : ℝ) ^ (-b) * mupHiddenUpdate w a b c₁ η₀ e

/-- Exact 1-step readout-layer contribution to output update
`Δf_readout(w) = w^{-a} ∑_{i : Fin w} Δv_i(w) u_i(0)` with `u_i(0) = 1` and `η₂(w) = η₀ w^{-c₂}`. -/
noncomputable def mupOutputReadoutContrib (w : ℕ) (a c₂ η₀ e : ℝ) : ℝ :=
  (w : ℝ) ^ (-a) * ∑ _i : Fin w, (-((η₀ * (w : ℝ) ^ (-c₂)) * e * (w : ℝ) ^ (-a))) * (1 : ℝ)

/-- Closed-form magnitude `|Δh(w)| = |η₀ * e| * w^{-(a + b + c₁)}` for `1 ≤ w`. -/
theorem mup_hidden_update_abs {w : ℕ} (hw : 1 ≤ w) (a b c₁ η₀ e : ℝ) :
    |mupHiddenUpdate w a b c₁ η₀ e| = |η₀ * e| * (w : ℝ) ^ (-(a + b + c₁)) := by
  have hwPos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hPow :
      (w : ℝ) ^ (-c₁) * ((w : ℝ) ^ (-a) * (w : ℝ) ^ (-b)) =
        (w : ℝ) ^ (-(a + b + c₁)) := by
    rw [← Real.rpow_add hwPos, ← Real.rpow_add hwPos]
    congr 1
    ring
  have hEq : mupHiddenUpdate w a b c₁ η₀ e = -(η₀ * e) * (w : ℝ) ^ (-(a + b + c₁)) := by
    unfold mupHiddenUpdate
    calc
      -((η₀ * (w : ℝ) ^ (-c₁)) * e * ((w : ℝ) ^ (-a) * (w : ℝ) ^ (-b)))
          = -(η₀ * e) * ((w : ℝ) ^ (-c₁) * ((w : ℝ) ^ (-a) * (w : ℝ) ^ (-b))) := by ring
      _ = -(η₀ * e) * (w : ℝ) ^ (-(a + b + c₁)) := by rw [hPow]
  rw [hEq, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg hwPos.le _)]

/-- Closed-form magnitude `|Δf_hidden(w)| = |η₀ * e| * w^{1 - 2(a + b) - c₁}` for `1 ≤ w`. -/
theorem mup_output_hidden_abs {w : ℕ} (hw : 1 ≤ w) (a b c₁ η₀ e : ℝ) :
    |mupOutputHiddenContrib w a b c₁ η₀ e| =
      |η₀ * e| * (w : ℝ) ^ (1 - 2 * (a + b) - c₁) := by
  have hwPos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hPow :
      (w : ℝ) ^ (-a) * ((w : ℝ) * ((w : ℝ) ^ (-b) * ((w : ℝ) ^ (-c₁) *
          ((w : ℝ) ^ (-a) * (w : ℝ) ^ (-b))))) =
        (w : ℝ) ^ (1 - 2 * (a + b) - c₁) := by
    calc (w : ℝ) ^ (-a) * ((w : ℝ) * ((w : ℝ) ^ (-b) * ((w : ℝ) ^ (-c₁) *
            ((w : ℝ) ^ (-a) * (w : ℝ) ^ (-b)))))
        = (w : ℝ) ^ (1 : ℝ) * ((w : ℝ) ^ (-a) * (w : ℝ) ^ (-b) * (w : ℝ) ^ (-c₁) *
            (w : ℝ) ^ (-a) * (w : ℝ) ^ (-b)) := by rw [Real.rpow_one]; ring
      _ = (w : ℝ) ^ (1 - 2 * (a + b) - c₁) := by
            simp only [← Real.rpow_add hwPos]
            congr 1
            ring
  have hEq :
      mupOutputHiddenContrib w a b c₁ η₀ e =
        -(η₀ * e) * (w : ℝ) ^ (1 - 2 * (a + b) - c₁) := by
    unfold mupOutputHiddenContrib mupHiddenUpdate
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (w : ℝ) ^ (-a) *
          ((w : ℝ) * ((w : ℝ) ^ (-b) *
            (-((η₀ * (w : ℝ) ^ (-c₁)) * e * ((w : ℝ) ^ (-a) * (w : ℝ) ^ (-b))))))
          = -(η₀ * e) *
              ((w : ℝ) ^ (-a) * ((w : ℝ) * ((w : ℝ) ^ (-b) * ((w : ℝ) ^ (-c₁) *
                ((w : ℝ) ^ (-a) * (w : ℝ) ^ (-b)))))) := by ring
      _ = -(η₀ * e) * (w : ℝ) ^ (1 - 2 * (a + b) - c₁) := by rw [hPow]
  rw [hEq, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg hwPos.le _)]

/-- Closed-form magnitude `|Δf_readout(w)| = |η₀ * e| * w^{1 - 2a - c₂}` for `1 ≤ w`. -/
theorem mup_output_readout_abs {w : ℕ} (hw : 1 ≤ w) (a c₂ η₀ e : ℝ) :
    |mupOutputReadoutContrib w a c₂ η₀ e| =
      |η₀ * e| * (w : ℝ) ^ (1 - 2 * a - c₂) := by
  have hwPos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hPow :
      (w : ℝ) ^ (-a) * ((w : ℝ) * ((w : ℝ) ^ (-c₂) * (w : ℝ) ^ (-a))) =
        (w : ℝ) ^ (1 - 2 * a - c₂) := by
    calc (w : ℝ) ^ (-a) * ((w : ℝ) * ((w : ℝ) ^ (-c₂) * (w : ℝ) ^ (-a)))
        = (w : ℝ) ^ (1 : ℝ) * ((w : ℝ) ^ (-a) * (w : ℝ) ^ (-c₂) * (w : ℝ) ^ (-a)) := by
            rw [Real.rpow_one]; ring
      _ = (w : ℝ) ^ (1 - 2 * a - c₂) := by
            simp only [← Real.rpow_add hwPos]
            congr 1
            ring
  have hEq :
      mupOutputReadoutContrib w a c₂ η₀ e =
        -(η₀ * e) * (w : ℝ) ^ (1 - 2 * a - c₂) := by
    unfold mupOutputReadoutContrib
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (w : ℝ) ^ (-a) * ((w : ℝ) * (-((η₀ * (w : ℝ) ^ (-c₂)) * e * (w : ℝ) ^ (-a)) * 1))
          = -(η₀ * e) * ((w : ℝ) ^ (-a) * ((w : ℝ) * ((w : ℝ) ^ (-c₂) * (w : ℝ) ^ (-a)))) := by
            ring
      _ = -(η₀ * e) * (w : ℝ) ^ (1 - 2 * a - c₂) := by rw [hPow]
  rw [hEq, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg hwPos.le _)]

/-- Negative real power `w ↦ w ^ p` (`p < 0`) vanishes as `w → ∞`. -/
theorem mup_rpow_neg_tendsto_zero {p : ℝ} (hp : p < 0) :
    Filter.Tendsto (fun w : ℕ => (w : ℝ) ^ p) Filter.atTop (nhds 0) := by
  have hPos : 0 < -p := neg_pos.mpr hp
  have hTop : Filter.Tendsto (fun w : ℕ => (w : ℝ) ^ (-p)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hPos).comp tendsto_natCast_atTop_atTop
  have hInv : Filter.Tendsto (fun w : ℕ => ((w : ℝ) ^ (-p))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hTop
  refine hInv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with w hw
  have hwNN : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hNeg := Real.rpow_neg hwNN (-p)
  simpa using hNeg.symm

/-- **μP Critical Scaling Window Trichotomy (`mup_scaling_window_trichotomy`):**
For any base learning rate `η₀ > 0` and nonzero residual `e ≠ 0` on the width-`w` two-layer
`abc`-parametrized network:
1. **Lazy / NTK collapse** (`0 < a + b + c₁`): `|Δh(w)| → 0` as `w → ∞` (instantiated by NTK
   `(1/2, 0, 0, 0)` where `|Δf_hidden| = |Δf_readout| = |η₀ e|` yet `|Δh(w)| = |η₀ e| w^{-1/2} → 0`);
2. **Exploding instability** (`a + b + c₁ < 0 ∨ 0 < 1 - 2*(a+b) - c₁ ∨ 0 < 1 - 2*a - c₂`,
   instantiated by unscaled SP `(0, 1/2, 0, 0)`): at least one update magnitude diverges to `+∞`;
3. **μP critical scaling window** (`a + b = 1 ∧ c₁ = -1 ∧ c₂ = 1 - 2*a`, e.g. `(1, 0, -1, -1)`):
   for EVERY width `w ≥ 1`, ALL three magnitudes equal `|η₀ * e|` independently of `w`. -/
theorem mup_scaling_window_trichotomy {η₀ e : ℝ} (hη₀ : 0 < η₀) (he : e ≠ 0) :
    (∀ a b c₁ : ℝ, 0 < a + b + c₁ →
      Filter.Tendsto (fun w : ℕ => |mupHiddenUpdate w a b c₁ η₀ e|) Filter.atTop (nhds 0)) ∧
    (∀ w : ℕ, 1 ≤ w →
      |mupOutputHiddenContrib w (1 / 2) 0 0 η₀ e| = |η₀ * e| ∧
      |mupOutputReadoutContrib w (1 / 2) 0 η₀ e| = |η₀ * e|) ∧
    Filter.Tendsto (fun w : ℕ => |mupHiddenUpdate w (1 / 2) 0 0 η₀ e|) Filter.atTop (nhds 0) ∧
    (∀ a b c₁ c₂ : ℝ,
      (a + b + c₁ < 0 ∨ 0 < 1 - 2 * (a + b) - c₁ ∨ 0 < 1 - 2 * a - c₂) →
        Filter.Tendsto (fun w : ℕ => |mupHiddenUpdate w a b c₁ η₀ e|) Filter.atTop Filter.atTop ∨
        Filter.Tendsto (fun w : ℕ => |mupOutputHiddenContrib w a b c₁ η₀ e|)
          Filter.atTop Filter.atTop ∨
        Filter.Tendsto (fun w : ℕ => |mupOutputReadoutContrib w a c₂ η₀ e|)
          Filter.atTop Filter.atTop) ∧
    Filter.Tendsto (fun w : ℕ => |mupOutputReadoutContrib w 0 0 η₀ e|)
      Filter.atTop Filter.atTop ∧
    (∀ a b c₁ c₂ : ℝ, a + b = 1 → c₁ = -1 → c₂ = 1 - 2 * a →
      ∀ w : ℕ, 1 ≤ w →
        |mupHiddenUpdate w a b c₁ η₀ e| = |η₀ * e| ∧
        |mupOutputHiddenContrib w a b c₁ η₀ e| = |η₀ * e| ∧
        |mupOutputReadoutContrib w a c₂ η₀ e| = |η₀ * e|) := by
  have hCoefPos : 0 < |η₀ * e| := abs_pos.mpr (mul_ne_zero hη₀.ne' he)
  have hLazy : ∀ a b c₁ : ℝ, 0 < a + b + c₁ →
      Filter.Tendsto (fun w : ℕ => |mupHiddenUpdate w a b c₁ η₀ e|) Filter.atTop (nhds 0) := by
    intro a b c₁ hPos
    have hNeg : -(a + b + c₁) < 0 := neg_lt_zero.mpr hPos
    have hLim : Filter.Tendsto (fun w : ℕ => |η₀ * e| * (w : ℝ) ^ (-(a + b + c₁)))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (mup_rpow_neg_tendsto_zero hNeg).const_mul |η₀ * e|
    refine hLim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with w hw
    exact (mup_hidden_update_abs hw a b c₁ η₀ e).symm
  have hNtkOut : ∀ w : ℕ, 1 ≤ w →
      |mupOutputHiddenContrib w (1 / 2) 0 0 η₀ e| = |η₀ * e| ∧
      |mupOutputReadoutContrib w (1 / 2) 0 η₀ e| = |η₀ * e| := by
    intro w hw
    rw [mup_output_hidden_abs hw, mup_output_readout_abs hw]
    have he1 : 1 - 2 * ((1 / 2 : ℝ) + 0) - 0 = 0 := by norm_num
    have he2 : 1 - 2 * (1 / 2 : ℝ) - 0 = 0 := by norm_num
    rw [he1, he2, Real.rpow_zero, mul_one]
    exact ⟨rfl, rfl⟩
  have hNtkLazy :
      Filter.Tendsto (fun w : ℕ => |mupHiddenUpdate w (1 / 2) 0 0 η₀ e|) Filter.atTop (nhds 0) :=
    hLazy (1 / 2) 0 0 (by norm_num)
  have hExplode : ∀ a b c₁ c₂ : ℝ,
      (a + b + c₁ < 0 ∨ 0 < 1 - 2 * (a + b) - c₁ ∨ 0 < 1 - 2 * a - c₂) →
        Filter.Tendsto (fun w : ℕ => |mupHiddenUpdate w a b c₁ η₀ e|) Filter.atTop Filter.atTop ∨
        Filter.Tendsto (fun w : ℕ => |mupOutputHiddenContrib w a b c₁ η₀ e|)
          Filter.atTop Filter.atTop ∨
        Filter.Tendsto (fun w : ℕ => |mupOutputReadoutContrib w a c₂ η₀ e|)
          Filter.atTop Filter.atTop := by
    intro a b c₁ c₂ hExp
    rcases hExp with h1 | h2 | h3
    · left
      have hPos : 0 < -(a + b + c₁) := neg_pos.mpr h1
      have hLim := ((tendsto_rpow_atTop hPos).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hCoefPos
      refine hLim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with w hw
      exact (mup_hidden_update_abs hw a b c₁ η₀ e).symm
    · right; left
      have hLim := ((tendsto_rpow_atTop h2).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hCoefPos
      refine hLim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with w hw
      exact (mup_output_hidden_abs hw a b c₁ η₀ e).symm
    · right; right
      have hLim := ((tendsto_rpow_atTop h3).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hCoefPos
      refine hLim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with w hw
      exact (mup_output_readout_abs hw a c₂ η₀ e).symm
  have hSpExplode :
      Filter.Tendsto (fun w : ℕ => |mupOutputReadoutContrib w 0 0 η₀ e|)
        Filter.atTop Filter.atTop := by
    have hLim := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 2 * 0 - 0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hCoefPos
    refine hLim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with w hw
    exact (mup_output_readout_abs hw 0 0 η₀ e).symm
  have hMupConst : ∀ a b c₁ c₂ : ℝ, a + b = 1 → c₁ = -1 → c₂ = 1 - 2 * a →
      ∀ w : ℕ, 1 ≤ w →
        |mupHiddenUpdate w a b c₁ η₀ e| = |η₀ * e| ∧
        |mupOutputHiddenContrib w a b c₁ η₀ e| = |η₀ * e| ∧
        |mupOutputReadoutContrib w a c₂ η₀ e| = |η₀ * e| := by
    intro a b c₁ c₂ hab hc1 hc2 w hw
    rw [mup_hidden_update_abs hw, mup_output_hidden_abs hw, mup_output_readout_abs hw]
    have he1 : -(a + b + c₁) = 0 := by linarith
    have he2 : 1 - 2 * (a + b) - c₁ = 0 := by linarith
    have he3 : 1 - 2 * a - c₂ = 0 := by linarith
    rw [he1, he2, he3, Real.rpow_zero, mul_one]
    exact ⟨rfl, rfl, rfl⟩
  exact ⟨hLazy, hNtkOut, hNtkLazy, hExplode, hSpExplode, hMupConst⟩

/-- **Analytic Uniqueness of μP Critical Scaling Exponents (`mup_critical_exponents_unique`):**
If `|Δh(w)|`, `|Δf_hidden(w)|`, and `|Δf_readout(w)|` all remain inside a non-degenerate `Θ(1)`
window `[c_lo, c_hi]` (`0 < c_lo ≤ c_hi`) for all sufficiently large widths `w`, then the scaling
exponents MUST satisfy `a + b = 1`, `c₁ = -1`, and `c₂ = 1 - 2 * a`. -/
theorem mup_critical_exponents_unique {η₀ e c_lo c_hi a b c₁ c₂ : ℝ}
    (hη₀ : 0 < η₀) (he : e ≠ 0) (hcLo : 0 < c_lo)
    (hHBound : ∀ᶠ w : ℕ in Filter.atTop,
      c_lo ≤ |mupHiddenUpdate w a b c₁ η₀ e| ∧ |mupHiddenUpdate w a b c₁ η₀ e| ≤ c_hi)
    (hFHBound : ∀ᶠ w : ℕ in Filter.atTop,
      c_lo ≤ |mupOutputHiddenContrib w a b c₁ η₀ e| ∧
        |mupOutputHiddenContrib w a b c₁ η₀ e| ≤ c_hi)
    (hFRBound : ∀ᶠ w : ℕ in Filter.atTop,
      c_lo ≤ |mupOutputReadoutContrib w a c₂ η₀ e| ∧
        |mupOutputReadoutContrib w a c₂ η₀ e| ≤ c_hi) :
    a + b = 1 ∧ c₁ = -1 ∧ c₂ = 1 - 2 * a := by
  have hCoefPos : 0 < |η₀ * e| := abs_pos.mpr (mul_ne_zero hη₀.ne' he)
  have hZeroOfBounds :
      ∀ {p : ℝ} {g : ℕ → ℝ},
        (∀ w : ℕ, 1 ≤ w → g w = |η₀ * e| * (w : ℝ) ^ p) →
        (∀ᶠ w : ℕ in Filter.atTop, c_lo ≤ g w ∧ g w ≤ c_hi) →
        p = 0 := by
    intro p g hEq hBnd
    rcases lt_trichotomy p 0 with hpLt | hpEq | hpGt
    · have hLim0 : Filter.Tendsto g Filter.atTop (nhds 0) := by
        have hLimR : Filter.Tendsto (fun w : ℕ => |η₀ * e| * (w : ℝ) ^ p)
            Filter.atTop (nhds 0) := by
          simpa [mul_zero] using (mup_rpow_neg_tendsto_zero hpLt).const_mul |η₀ * e|
        refine hLimR.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with w hw
        exact (hEq w hw).symm
      have hEvLt := hLim0.eventually (gt_mem_nhds hcLo)
      obtain ⟨w₀, hw₀⟩ := Filter.eventually_atTop.mp (hEvLt.and hBnd)
      have hw := hw₀ w₀ le_rfl
      linarith [hw.1, hw.2.1]
    · exact hpEq
    · have hLimTop : Filter.Tendsto g Filter.atTop Filter.atTop := by
        have hLimR := ((tendsto_rpow_atTop hpGt).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          hCoefPos
        refine hLimR.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with w hw
        exact (hEq w hw).symm
      have hEvGt := hLimTop.eventually (Filter.eventually_gt_atTop c_hi)
      obtain ⟨w₀, hw₀⟩ := Filter.eventually_atTop.mp (hEvGt.and hBnd)
      have hw := hw₀ w₀ le_rfl
      linarith [hw.1, hw.2.2]
  have hp1 : -(a + b + c₁) = 0 :=
    hZeroOfBounds (fun _ hw => mup_hidden_update_abs hw a b c₁ η₀ e) hHBound
  have hp2 : 1 - 2 * (a + b) - c₁ = 0 :=
    hZeroOfBounds (fun _ hw => mup_output_hidden_abs hw a b c₁ η₀ e) hFHBound
  have hp3 : 1 - 2 * a - c₂ = 0 :=
    hZeroOfBounds (fun _ hw => mup_output_readout_abs hw a c₂ η₀ e) hFRBound
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## Section 3: Gap 4c — Block-Heterogeneous Hessian (`SGD` vs. `AdamW`/`Muon`) & 2-Mode EoS -/

/-- Separable block-diagonal quadratic loss `(1/2) ∑_b L_b x_b²`. -/
noncomputable def hetBlockQuadLoss {m : ℕ} (L x : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ b : Fin m, L b * (x b) ^ 2

/-- Isotropic GD step on block `b`: `x_b' = (1 - η L_b) x_b`. -/
def hetGdStep {m : ℕ} (η : ℝ) (L x : Fin m → ℝ) (b : Fin m) : ℝ :=
  (1 - η * L b) * x b

/-- `t`-step isotropic GD trajectory on block-diagonal curvature `L`. -/
def hetGdIter {m : ℕ} (η : ℝ) (L x₀ : Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => x₀
  | t + 1 => hetGdStep η L (hetGdIter η L x₀ t)

/-- Preconditioned / spectral-normalized block step `x_b' = (1 - α L_b / L_hat_b) x_b`. -/
noncomputable def hetPrecondStep {m : ℕ} (α : ℝ) (L L_hat x : Fin m → ℝ) (b : Fin m) : ℝ :=
  (1 - α * (L b / L_hat b)) * x b

/-- `t`-step preconditioned trajectory on block-diagonal curvature `L`. -/
noncomputable def hetPrecondIter {m : ℕ} (α : ℝ) (L L_hat x₀ : Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => x₀
  | t + 1 => hetPrecondStep α L L_hat (hetPrecondIter α L L_hat x₀ t)

/-- **Isotropic SGD Heterogeneous-Block `O(κ)` Stagnation Wall (`sgd_heterogeneous_block_stagnation_wall`):**
On block-diagonal heterogeneous curvature `L : Fin m → ℝ` with `0 < L_min ≤ L b ≤ L_max`, fast
block `b_fast` (`L b_fast = L_max`), slow block `b_slow` (`L b_slow = L_min`), and condition
number `κ = L_max / L_min ≥ 2`:
ANY isotropic GD step size `0 < η < 2 / L_max` (required for fast-block stability `|1 - η L_max| < 1`)
forces slow-block contraction rate `1 - η L_min > 1 - 2 / κ`, exponential floor
`(1 - 2 / κ)^t * |x₀ b_slow| ≤ |x_t b_slow|`, and `Ω(κ)` iteration stagnation: for ANY accuracy
`ε ∈ (0, 1)` and EVERY `t ≤ ((1 - ε) / 2) * κ`, `ε * |x₀ b_slow| ≤ |x_t b_slow|`. -/
theorem sgd_heterogeneous_block_stagnation_wall {m : ℕ} (L x₀ : Fin m → ℝ)
    {b_fast b_slow : Fin m} {L_min L_max η : ℝ}
    (hLminPos : 0 < L_min) (hFast : L b_fast = L_max) (hSlow : L b_slow = L_min)
    (hKappa : 2 ≤ L_max / L_min)
    (hηPos : 0 < η) (hηStable : η < 2 / L_max) :
    let κ := L_max / L_min
    |1 - η * L b_fast| < 1 ∧
    1 - 2 / κ < 1 - η * L b_slow ∧
    (∀ t : ℕ, |hetGdIter η L x₀ t b_slow| = (1 - η * L_min) ^ t * |x₀ b_slow| ∧
      (1 - 2 / κ) ^ t * |x₀ b_slow| ≤ |hetGdIter η L x₀ t b_slow|) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℕ, (t : ℝ) ≤ ((1 - ε) / 2) * κ →
      ε * |x₀ b_slow| ≤ |hetGdIter η L x₀ t b_slow|) := by
  intro κ
  have hLmaxPos : 0 < L_max := by
    have hKPos : 0 < κ := by linarith
    have hEq : L_max = κ * L_min := by
      dsimp only [κ]
      field_simp [hLminPos.ne']
    rw [hEq]
    exact mul_pos hKPos hLminPos
  have hFastProd : 0 < η * L b_fast ∧ η * L b_fast < 2 := by
    rw [hFast]
    exact ⟨mul_pos hηPos hLmaxPos, (lt_div_iff₀ hLmaxPos).mp hηStable⟩
  have hFastStab : |1 - η * L b_fast| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hSlowProd : η * L_min < 2 / κ := by
    have hMul : η * L_min < (2 / L_max) * L_min := mul_lt_mul_of_pos_right hηStable hLminPos
    have hEq : (2 / L_max) * L_min = 2 / κ := by
      dsimp only [κ]
      field_simp [hLminPos.ne', hLmaxPos.ne']
    linarith
  have hSlowRateGt : 1 - 2 / κ < 1 - η * L b_slow := by
    rw [hSlow]
    linarith
  have hKappaPos : 0 < κ := by linarith
  have hRateNonneg : 0 ≤ 1 - 2 / κ := by
    have h2K : 2 / κ ≤ 1 := (div_le_one hKappaPos).mpr hKappa
    linarith
  have hSlowNonneg : 0 ≤ 1 - η * L_min := by linarith
  have hIterExact : ∀ t : ℕ,
      |hetGdIter η L x₀ t b_slow| = (1 - η * L_min) ^ t * |x₀ b_slow| := by
    intro t
    induction t with
    | zero =>
      simp [hetGdIter]
    | succ t ih =>
      simp only [hetGdIter, hetGdStep, hSlow, abs_mul, abs_of_nonneg hSlowNonneg, ih]
      rw [pow_succ']
      ring
  have hPowFloor : ∀ t : ℕ,
      (1 - 2 / κ) ^ t * |x₀ b_slow| ≤ |hetGdIter η L x₀ t b_slow| := by
    intro t
    rw [hIterExact t]
    have hSlowLe : 1 - 2 / κ ≤ 1 - η * L_min := by linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRateNonneg hSlowLe t) (abs_nonneg _)
  have hStag : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℕ, (t : ℝ) ≤ ((1 - ε) / 2) * κ →
      ε * |x₀ b_slow| ≤ |hetGdIter η L x₀ t b_slow| := by
    intro ε _ _ t ht
    have h2KLe1 : 2 / κ ≤ 1 := (div_le_one hKappaPos).mpr hKappa
    have hBern := rlvr_bernoulli_ineq h2KLe1 t
    have hMulLe : (t : ℝ) * (2 / κ) ≤ 1 - ε := by
      have h1 : (t : ℝ) * (2 / κ) ≤ (((1 - ε) / 2) * κ) * (2 / κ) :=
        mul_le_mul_of_nonneg_right ht (div_nonneg (by norm_num) hKappaPos.le)
      have hEq : (((1 - ε) / 2) * κ) * (2 / κ) = 1 - ε := by
        field_simp [hKappaPos.ne']
      linarith
    have hEpsLe : ε ≤ (1 - 2 / κ) ^ t := by linarith
    exact (mul_le_mul_of_nonneg_right hEpsLe (abs_nonneg _)).trans (hPowFloor t)
  exact ⟨hFastStab, hSlowRateGt, fun t => ⟨hIterExact t, hPowFloor t⟩, hStag⟩

/-- **Kappa-Independent Contraction of Curvature/Spectral-Normalized Updates
(`het_preconditioned_kappa_independent_contraction`):**
When diagonal/block preconditioning `L_hat b` approximates `L b` within `c_lo ≤ L b / L_hat b ≤ c_hi`
(`0 < c_lo ≤ c_hi`) and `0 < α < 2 / c_hi`, EVERY block contracts uniformly at rate
`ρ := max |1 - α * c_lo| |1 - α * c_hi| < 1` **completely independent of `κ`**. At exact
preconditioning `L_hat = L` and `α = 1`, every block converges in a single step. -/
theorem het_preconditioned_kappa_independent_contraction {m : ℕ} (hm : 1 ≤ m)
    (L L_hat x₀ : Fin m → ℝ) {c_lo c_hi α : ℝ}
    (hcLo : 0 < c_lo) (hRatio : ∀ b : Fin m, c_lo ≤ L b / L_hat b ∧ L b / L_hat b ≤ c_hi)
    (hαPos : 0 < α) (hαLt : α < 2 / c_hi) :
    let ρ := max |1 - α * c_lo| |1 - α * c_hi|
    ρ < 1 ∧
    (∀ b : Fin m, |1 - α * (L b / L_hat b)| ≤ ρ) ∧
    (∀ t : ℕ, ∀ b : Fin m, |hetPrecondIter α L L_hat x₀ t b| ≤ ρ ^ t * |x₀ b|) ∧
    (∀ b : Fin m, hetPrecondIter 1 L L x₀ 1 b = 0) := by
  intro ρ
  let b₀ : Fin m := ⟨0, hm⟩
  have hLoLeHi : c_lo ≤ c_hi := (hRatio b₀).1.trans (hRatio b₀).2
  have hcHi : 0 < c_hi := lt_of_lt_of_le hcLo hLoLeHi
  have hHi2 : α * c_hi < 2 := (lt_div_iff₀ hcHi).mp hαLt
  have hLo2 : α * c_lo < 2 := by
    have hMul : α * c_lo ≤ α * c_hi := mul_le_mul_of_nonneg_left hLoLeHi hαPos.le
    linarith
  have h1Lt : |1 - α * c_lo| < 1 :=
    abs_lt.mpr ⟨by linarith [mul_pos hαPos hcLo], by linarith [mul_pos hαPos hcLo]⟩
  have h2Lt : |1 - α * c_hi| < 1 :=
    abs_lt.mpr ⟨by linarith [mul_pos hαPos hcHi], by linarith [mul_pos hαPos hcHi]⟩
  have hRhoLt : ρ < 1 := max_lt h1Lt h2Lt
  have hBlockLe : ∀ b : Fin m, |1 - α * (L b / L_hat b)| ≤ ρ := by
    intro b
    have hb := hRatio b
    have hLo : 1 - α * c_hi ≤ 1 - α * (L b / L_hat b) := by nlinarith
    have hHi : 1 - α * (L b / L_hat b) ≤ 1 - α * c_lo := by nlinarith
    rw [abs_le]
    constructor
    · have hNeg := (abs_le.mp (le_max_right |1 - α * c_lo| |1 - α * c_hi|)).1
      linarith
    · have hPos := (abs_le.mp (le_max_left |1 - α * c_lo| |1 - α * c_hi|)).2
      linarith
  have hRhoNN : 0 ≤ ρ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hIterBound : ∀ t : ℕ, ∀ b : Fin m,
      |hetPrecondIter α L L_hat x₀ t b| ≤ ρ ^ t * |x₀ b| := by
    intro t b
    induction t with
    | zero =>
      simp [hetPrecondIter]
    | succ t ih =>
      simp only [hetPrecondIter, hetPrecondStep, abs_mul]
      calc |1 - α * (L b / L_hat b)| * |hetPrecondIter α L L_hat x₀ t b|
          ≤ ρ * (ρ ^ t * |x₀ b|) :=
            mul_le_mul (hBlockLe b) ih (abs_nonneg _) hRhoNN
        _ = ρ ^ (t + 1) * |x₀ b| := by rw [pow_succ']; ring
  have hExactOne : ∀ b : Fin m, hetPrecondIter 1 L L x₀ 1 b = 0 := by
    intro b
    change (1 - 1 * (L b / L b)) * x₀ b = 0
    by_cases hLb : L b = 0
    · exfalso
      have hPos : 0 < L b / L_hat b := lt_of_lt_of_le hcLo (hRatio b).1
      rw [hLb, zero_div] at hPos
      linarith
    · rw [one_mul, div_self hLb, sub_self, zero_mul]
  exact ⟨hRhoLt, hBlockLe, hIterBound, hExactOne⟩

/-- **Mis-Estimated Curvature Amplification & Noise Blowup Wall (`het_misestimated_noise_amplification_wall`):**
Preconditioning is not unconditionally safe:
1. If curvature is under-estimated (`0 < L_hat b < (α / 2) * L b`), the contraction multiplier
   exceeds `1` (`|1 - α * L b / L_hat b| > 1`), causing unbounded exponential divergence from `x₀ b ≠ 0`;
2. Stochastic gradient variance `(α / L_hat b)^2 * σ^2` strictly exceeds isotropic GD noise
   `(η * σ)^2` whenever `0 < L_hat b < α / η` and diverges to `+∞` as `L_hat b → 0⁺`. -/
theorem het_misestimated_noise_amplification_wall {m : ℕ} (L L_hat x₀ : Fin m → ℝ)
    {b : Fin m} {α η σ : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hσ : 0 < σ)
    (hLb : 0 < L b) (hLhatPos : 0 < L_hat b)
    (hUnder : L_hat b < (α / 2) * L b) (hx₀ : x₀ b ≠ 0) :
    1 < |1 - α * (L b / L_hat b)| ∧
    (∀ M : ℝ, ∃ t : ℕ, M < |hetPrecondIter α L L_hat x₀ t b|) ∧
    (L_hat b < α / η → (η * σ) ^ 2 < (α / L_hat b) ^ 2 * σ ^ 2) ∧
    Filter.Tendsto (fun eps : ℝ => (α / eps) ^ 2 * σ ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop := by
  have hStepGt : 2 < α * (L b / L_hat b) := by
    have h1 : 2 * L_hat b < α * L b := by linarith
    have h2 : 2 < (α * L b) / L_hat b := (lt_div_iff₀ hLhatPos).mpr h1
    linarith [show α * (L b / L_hat b) = (α * L b) / L_hat b by ring]
  have hMultGt : 1 < |1 - α * (L b / L_hat b)| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hDiv : ∀ M : ℝ, ∃ t : ℕ, M < |hetPrecondIter α L L_hat x₀ t b| := by
    intro M
    have hRate : 1 < Becoming.Representation.rate (1 - α * (L b / L_hat b)) := by
      rw [StatisticalLearningBounds.FlatnessStability.gd_error_step_rate_eq_abs]
      exact hMultGt
    have hxPos : 0 < |x₀ b| := abs_pos.mpr hx₀
    obtain ⟨t, ht⟩ := Becoming.Representation.unbounded_of_one_lt hRate (M / |x₀ b|)
    have hNorm :
        ‖(1 - α * (L b / L_hat b)) ^ t‖ = |1 - α * (L b / L_hat b)| ^ t := by
      rw [Real.norm_eq_abs, abs_pow]
    rw [hNorm] at ht
    have hScaled : M < |1 - α * (L b / L_hat b)| ^ t * |x₀ b| := (div_lt_iff₀ hxPos).mp ht
    have hIterAbs : ∀ k : ℕ,
        |hetPrecondIter α L L_hat x₀ k b| = |1 - α * (L b / L_hat b)| ^ k * |x₀ b| := by
      intro k
      induction k with
      | zero => simp [hetPrecondIter]
      | succ k ih =>
        simp only [hetPrecondIter, hetPrecondStep, abs_mul, ih]
        rw [pow_succ']
        ring
    exact ⟨t, by rw [hIterAbs t]; exact hScaled⟩
  have hNoiseAmp : L_hat b < α / η → (η * σ) ^ 2 < (α / L_hat b) ^ 2 * σ ^ 2 := by
    intro hSmall
    have hRatio : η < α / L_hat b := (lt_div_iff₀ hLhatPos).mpr
      (by linarith [(lt_div_iff₀ hη).mp hSmall])
    have hSq : η ^ 2 < (α / L_hat b) ^ 2 := by nlinarith
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    nlinarith
  have hNoiseBlowup :
      Filter.Tendsto (fun eps : ℝ => (α / eps) ^ 2 * σ ^ 2) (nhdsWithin 0 (Set.Ioi 0))
        Filter.atTop := by
    have hInv : Filter.Tendsto (fun x : ℝ => x⁻¹) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    have hSqInv : Filter.Tendsto (fun eps : ℝ => (eps⁻¹) ^ 2) (nhdsWithin 0 (Set.Ioi 0))
        Filter.atTop := (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hInv
    have hConstPos : 0 < α ^ 2 * σ ^ 2 := mul_pos (sq_pos_of_pos hα) (sq_pos_of_pos hσ)
    have hScaled := hSqInv.const_mul_atTop hConstPos
    refine hScaled.congr (fun eps => ?_)
    ring
  exact ⟨hMultGt, hDiv, hNoiseAmp, hNoiseBlowup⟩

/-- Explicit 2-mode symmetric diagonal Hessian `diag(S₁₀ + ⟨gS₁, z⟩, S₂₀ + ⟨gS₂, z⟩)`. -/
def eos2Hessian (S₁₀ S₂₀ : ℝ) (gS₁ gS₂ z : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![S₁₀ + eucDot gS₁ z, S₂₀ + eucDot gS₂ z]

/-- Coupled 2-mode Central Flow drift with two independent mode variances `(σ₁², σ₂²)`. -/
noncomputable def eos2_coupledCentralFlowDrift {d : ℕ} (η : ℝ) (g gS₁ gS₂ : Fin d → ℝ)
    (σ₁Sq σ₂Sq : ℝ) : Fin d → ℝ :=
  -(η • (g + ((1 / 2 : ℝ) * σ₁Sq) • gS₁ + ((1 / 2 : ℝ) * σ₂Sq) • gS₂))

/-- **2-Eigenvalue Simultaneous `> 2/η` Crossing & Single-Mode Central Flow Breakdown
(`eos2_multi_eigenvalue_central_flow_breakdown`, resolving `slb4` P5):**
With orthogonal sharpness gradients `gS₁ = ![1, 0]`, `gS₂ = ![0, 1]`, progressive-sharpening
gradient `g = ![-1, -1]`, and initial curvatures `2 / η < S₁₀`, `2 / η < S₂₀` at `z₀ = ![0, 0]`:
1. The symmetric Hessian `H = eos2Hessian S₁₀ S₂₀ gS₁ gS₂ z₀` has TWO orthogonal unit eigenvectors
   `e₀ = ![1, 0]` and `e₁ = ![0, 1]` whose eigenvalues `S₁₀, S₂₀` BOTH exceed `2 / η` simultaneously;
2. Under discrete GD, BOTH oscillatory modes strictly amplify simultaneously (`|1 - η S₁₀| > 1`
   and `|1 - η S₂₀| > 1`);
3. **Single-mode Central Flow breakdown (`EdgeOfStabilitySelfStabilization.eos_centralFlowDrift`):**
   for EVERY variance `σ² : ℝ` (including the single-mode equilibrium variance), stabilizing mode 1
   leaves mode 2 strictly sharpening (`⟨gS₂, v_CF₁⟩ = η > 0`), and stabilizing mode 2 leaves mode 1
   strictly sharpening (`⟨gS₁, v_CF₂⟩ = η > 0`), so NO single-mode Central Flow can stabilize both;
4. **Coupled 2-mode Central Flow:** `eos2_coupledCentralFlowDrift` achieves simultaneous tangency
   `⟨gS₁, v⟩ = 0 ∧ ⟨gS₂, v⟩ = 0` uniquely at `(σ₁², σ₂²) = (2, 2)`, where descent freezes (`v = 0`). -/
theorem eos2_multi_eigenvalue_central_flow_breakdown {η S₁₀ S₂₀ : ℝ}
    (hη : 0 < η) (hS₁ : 2 / η < S₁₀) (hS₂ : 2 / η < S₂₀) :
    let gS₁ : Fin 2 → ℝ := ![1, 0]
    let gS₂ : Fin 2 → ℝ := ![0, 1]
    let g : Fin 2 → ℝ := ![-1, -1]
    let z₀ : Fin 2 → ℝ := ![0, 0]
    let H := eos2Hessian S₁₀ S₂₀ gS₁ gS₂ z₀
    let e₀ : Fin 2 → ℝ := ![1, 0]
    let e₁ : Fin 2 → ℝ := ![0, 1]
    H.IsHermitian ∧
    eucNorm e₀ = 1 ∧ eucNorm e₁ = 1 ∧ eucDot e₀ e₁ = 0 ∧
    (H *ᵥ e₀ = S₁₀ • e₀ ∧ H *ᵥ e₁ = S₂₀ • e₁) ∧
    (2 / η < S₁₀ ∧ 2 / η < S₂₀) ∧
    (1 < |1 - η * S₁₀| ∧ 1 < |1 - η * S₂₀|) ∧
    (∀ σSq : ℝ,
      eucDot gS₂ (eos_centralFlowDrift η g gS₁ σSq) = η ∧
      0 < eucDot gS₂ (eos_centralFlowDrift η g gS₁ σSq)) ∧
    (∀ σSq : ℝ,
      eucDot gS₁ (eos_centralFlowDrift η g gS₂ σSq) = η ∧
      0 < eucDot gS₁ (eos_centralFlowDrift η g gS₂ σSq)) ∧
    (∀ σ₁Sq σ₂Sq : ℝ,
      (eucDot gS₁ (eos2_coupledCentralFlowDrift η g gS₁ gS₂ σ₁Sq σ₂Sq) = 0 ∧
       eucDot gS₂ (eos2_coupledCentralFlowDrift η g gS₁ gS₂ σ₁Sq σ₂Sq) = 0) ↔
      (σ₁Sq = 2 ∧ σ₂Sq = 2)) ∧
    eos2_coupledCentralFlowDrift η g gS₁ gS₂ 2 2 = 0 := by
  intro gS₁ gS₂ g z₀ H e₀ e₁
  have hHerm : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, H, eos2Hessian]
  have hNorm0 : eucNorm e₀ = 1 := by
    unfold eucNorm eucSqNorm eucDot
    simp [e₀, Fin.sum_univ_two]
  have hNorm1 : eucNorm e₁ = 1 := by
    unfold eucNorm eucSqNorm eucDot
    simp [e₁, Fin.sum_univ_two]
  have hOrth : eucDot e₀ e₁ = 0 := by
    simp [eucDot, e₀, e₁, Fin.sum_univ_two]
  have hEig0 : H *ᵥ e₀ = S₁₀ • e₀ := by
    ext i
    dsimp only [H, eos2Hessian]
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp [e₀, z₀, eucDot, Fin.sum_univ_two]
  have hEig1 : H *ᵥ e₁ = S₂₀ • e₁ := by
    ext i
    dsimp only [H, eos2Hessian]
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp [e₁, z₀, eucDot, Fin.sum_univ_two]
  have hMul1 : 2 < η * S₁₀ := by
    have hD := (div_lt_iff₀ hη).mp hS₁
    linarith [mul_comm S₁₀ η]
  have hMul2 : 2 < η * S₂₀ := by
    have hD := (div_lt_iff₀ hη).mp hS₂
    linarith [mul_comm S₂₀ η]
  have hAmp1 : 1 < |1 - η * S₁₀| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hAmp2 : 1 < |1 - η * S₂₀| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hSingle1 : ∀ σSq : ℝ,
      eucDot gS₂ (eos_centralFlowDrift η g gS₁ σSq) = η ∧
      0 < eucDot gS₂ (eos_centralFlowDrift η g gS₁ σSq) := by
    intro σSq
    have hDot : eucDot gS₂ (eos_centralFlowDrift η g gS₁ σSq) = η := by
      unfold eos_centralFlowDrift eucDot
      simp [gS₂, g, gS₁, Fin.sum_univ_two]
    exact ⟨hDot, hDot.symm ▸ hη⟩
  have hSingle2 : ∀ σSq : ℝ,
      eucDot gS₁ (eos_centralFlowDrift η g gS₂ σSq) = η ∧
      0 < eucDot gS₁ (eos_centralFlowDrift η g gS₂ σSq) := by
    intro σSq
    have hDot : eucDot gS₁ (eos_centralFlowDrift η g gS₂ σSq) = η := by
      unfold eos_centralFlowDrift eucDot
      simp [gS₁, g, gS₂, Fin.sum_univ_two]
    exact ⟨hDot, hDot.symm ▸ hη⟩
  have hCoupledIff : ∀ σ₁Sq σ₂Sq : ℝ,
      (eucDot gS₁ (eos2_coupledCentralFlowDrift η g gS₁ gS₂ σ₁Sq σ₂Sq) = 0 ∧
       eucDot gS₂ (eos2_coupledCentralFlowDrift η g gS₁ gS₂ σ₁Sq σ₂Sq) = 0) ↔
      (σ₁Sq = 2 ∧ σ₂Sq = 2) := by
    intro σ₁Sq σ₂Sq
    have hD1 :
        eucDot gS₁ (eos2_coupledCentralFlowDrift η g gS₁ gS₂ σ₁Sq σ₂Sq) =
          -(η * (-1 + (1 / 2 : ℝ) * σ₁Sq)) := by
      unfold eos2_coupledCentralFlowDrift eucDot
      simp [gS₁, g, gS₂, Fin.sum_univ_two]
    have hD2 :
        eucDot gS₂ (eos2_coupledCentralFlowDrift η g gS₁ gS₂ σ₁Sq σ₂Sq) =
          -(η * (-1 + (1 / 2 : ℝ) * σ₂Sq)) := by
      unfold eos2_coupledCentralFlowDrift eucDot
      simp [gS₁, g, gS₂, Fin.sum_univ_two]
    rw [hD1, hD2]
    constructor
    · rintro ⟨h1, h2⟩
      have hZ1 : -1 + (1 / 2 : ℝ) * σ₁Sq = 0 := by
        have hM : η * (-1 + (1 / 2 : ℝ) * σ₁Sq) = 0 := by linarith
        exact (mul_eq_zero.mp hM).resolve_left hη.ne'
      have hZ2 : -1 + (1 / 2 : ℝ) * σ₂Sq = 0 := by
        have hM : η * (-1 + (1 / 2 : ℝ) * σ₂Sq) = 0 := by linarith
        exact (mul_eq_zero.mp hM).resolve_left hη.ne'
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      constructor <;> ring
  have hZeroDrift : eos2_coupledCentralFlowDrift η g gS₁ gS₂ 2 2 = 0 := by
    ext i
    unfold eos2_coupledCentralFlowDrift
    fin_cases i <;> simp [g, gS₁, gS₂] <;> ring
  exact ⟨hHerm, hNorm0, hNorm1, hOrth, ⟨hEig0, hEig1⟩, ⟨hS₁, hS₂⟩, ⟨hAmp1, hAmp2⟩,
    hSingle1, hSingle2, hCoupledIff, hZeroDrift⟩

/-! ## Section 4: Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Prefix extractor for finite-horizon RLVR entropy / μP update / multi-mode EoS audit traces. -/
def rlvrMupAuditPrefix (T : ℕ) (tr : ℕ → ℝ) : Fin (T + 1) → ℝ :=
  fun i => tr i.1

/-- **Model-World Boundary (`验 ⊭`, `rlvrMup_finite_prefix_never_certifies`):**
No finite prefix (`T + 1` steps) of observed RLVR entropy, μP feature-update magnitudes, or
multi-mode sharpness trajectories ever certifies unseen future steps (`Becoming.FinitePrefixFirewall`). -/
theorem rlvrMup_finite_prefix_never_certifies (T : ℕ)
    {bound safeVal badVal : ℝ} (hSafe : safeVal ≤ bound) (hBad : bound < badVal) :
    let trSafe : ℕ → ℝ := fun _ => safeVal
    let trJump : ℕ → ℝ := fun t => if t ≤ T then safeVal else badVal
    rlvrMupAuditPrefix T trSafe = rlvrMupAuditPrefix T trJump ∧
    ((∀ t, trSafe t ≤ bound) ∧ ¬ (∀ t, trJump t ≤ bound)) ∧
    (∀ cert : (ℕ → ℝ) → Prop,
      Closed (fun a b => rlvrMupAuditPrefix T a = rlvrMupAuditPrefix T b) cert →
      ¬ ((∀ tr, (∀ t, tr t ≤ bound) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t ≤ bound))) ∧
    (∀ refutes : (Fin (T + 1) → ℝ) → Bool,
      (∀ tr, (∀ t, tr t ≤ bound) → refutes (rlvrMupAuditPrefix T tr) = false) →
      refutes (rlvrMupAuditPrefix T trJump) = false) := by
  intro trSafe trJump
  have hAgree : rlvrMupAuditPrefix T trSafe = rlvrMupAuditPrefix T trJump := by
    funext i
    simp only [rlvrMupAuditPrefix, trSafe, trJump, Nat.le_of_lt_succ i.isLt, ↓reduceIte]
  have hYes : ∀ t, trSafe t ≤ bound := fun _ => hSafe
  have hNo : ¬ (∀ t, trJump t ≤ bound) := by
    intro hAll
    have h1 := hAll (T + 1)
    have hNotLe : ¬ (T + 1 ≤ T) := Nat.not_succ_le_self T
    simp only [trJump, hNotLe, ↓reduceIte] at h1
    linarith
  refine ⟨hAgree, ⟨hYes, hNo⟩, fun cert hClosed => ?_, fun refutes hSound => ?_⟩
  · exact (agree_refutes_exact_classifier
      (Agree := fun a b => rlvrMupAuditPrefix T a = rlvrMupAuditPrefix T b)
      (TailProp := fun tr => ∀ t, tr t ≤ bound)
      hAgree hYes hNo cert hClosed).2.2
  · let prefFixed : ℕ → (ℕ → ℝ) → Fin (T + 1) → ℝ := fun _ tr => rlvrMupAuditPrefix T tr
    exact sound_prefix_monitor_passes_bad prefFixed T
      (TailProp := fun tr => ∀ t, tr t ≤ bound) hAgree hYes refutes hSound

/-- Satisfiable joint RLVR + μP + preconditioned curvature dynamical law
`(β_KL, a, b, c₁, c₂, α_pre, κ)`, independent of normative orientation `v : Bool`. -/
def RlvrMupCurvatureLaw (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (_v : Bool) : Prop :=
  let (β, a, b, c₁, c₂, α, κ) := p
  0 < β ∧ a + b = 1 ∧ c₁ = -1 ∧ c₂ = 1 - 2 * a ∧ 0 < α ∧ α < 2 ∧ 2 ≤ κ

/-- **Law-Norm Boundary (`独 ⊭`, `rlvrMup_dynamics_not_entails_normative`):**
Satisfying KL-regularized RLVR, critical μP scaling, and preconditioned curvature dynamics
(`RlvrMupCurvatureLaw`) is `ParamIndep` and never entails a non-universal normative choice
(`v = true`) nor `Becoming.Unrestricted`. -/
theorem rlvrMup_dynamics_not_entails_normative :
    ParamIndep RlvrMupCurvatureLaw ∧
    Becoming.EvaluativeIndependence.Independent RlvrMupCurvatureLaw ∧
    ¬ (∀ p v, RlvrMupCurvatureLaw p v → v = true) ∧
    ¬ (∀ (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (sig : Unit → ℕ → Unit → Prop),
      RlvrMupCurvatureLaw p true → Becoming.Unrestricted sig) := by
  have hInd : ParamIndep RlvrMupCurvatureLaw := fun _ _ _ h => h
  have hEvInd : Becoming.EvaluativeIndependence.Independent RlvrMupCurvatureLaw := hInd
  let p0 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := (1, 1, 0, -1, -1, 1, 10)
  have hHolds : RlvrMupCurvatureLaw p0 false :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hNotTrue : ¬ (∀ p v, RlvrMupCurvatureLaw p v → v = true) :=
    hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let fw : OperationalSpace.MetaethicalFirewallWitness Unit Unit
      (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
    { Law := fun p => RlvrMupCurvatureLaw p true
      d := p0
      holds := hHolds
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (OperationalSpace.metaethical_firewall_universal fw).1
  exact ⟨hInd, hEvInd, hNotTrue, fun h => hFW fun p sig hp => h p sig hp⟩

end StatisticalLearningBounds.OnlineRLVRAndMuPGeometry
