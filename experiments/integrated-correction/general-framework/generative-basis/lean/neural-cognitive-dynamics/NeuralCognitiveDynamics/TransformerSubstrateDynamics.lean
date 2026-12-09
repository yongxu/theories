import NeuralCognitiveDynamics.SuperpositionInterference
import NeuralCognitiveDynamics.DualTimescalePlasticity
import NeuralCognitiveDynamics.PrecisionAndEoS
import RealDynamics.ContinuousSoftmaxAttention
import AlignmentFrontiers.WriteGraphAndCausalCommit
import AlignmentLimits.OpenMapIncompleteness
import Becoming.Boundaries
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Transformer Substrate Continuous Dynamics (`NeuralCognitiveDynamics.TransformerSubstrateDynamics`)

Layer `L2` (`Mathlib`, standard axioms `{Classical.choice, Quot.sound, propext}` ONLY; zero `sorry`,
zero `admit`, zero `axiom`, zero `unsafe`, zero `partial`, zero `opaque`, zero `native_decide`,
zero `implemented_by`, zero `extern`, zero `skipKernelTC`).

Strictly lower-DAG imports only (`NeuralCognitiveDynamics.{SuperpositionInterference,
DualTimescalePlasticity, PrecisionAndEoS}`, `RealDynamics.ContinuousSoftmaxAttention`,
`AlignmentFrontiers.WriteGraphAndCausalCommit`, `AlignmentLimits.OpenMapIncompleteness`,
`Becoming.{Boundaries, Kernel.Modal, FinitePrefixFirewall}`, `Mathlib`), with zero cycles against
downstream `AestheticCognitionMirror` / `AlignmentDeepFrontiers`.

Continuous Euclidean (`Fin d → ℝ`) dynamical laws explaining why large nonlinear Transformers
spontaneously generate their observed architectural structures and exhibit the exact behaviors
measured in our native theory and GPU empirical trials (`E1`, `E2a/b/c`, `CONV2`):

1. **Multi-Layer Pre-RMSNorm Residual Norm Band vs. Exponential Collapse / Explosion:**
   - `tsd_rmsnorm_scale_invariant` & `tsd_rmsnorm_eucNorm_eq_sqrt_dim`: for `0 < d` and `x ≠ 0`,
     `tsdRmsNorm x` is positively `0`-homogeneous and lies on the exact fixed sphere
     `eucNorm (tsdRmsNorm x) = √d`, decoupling sublayer input scale from `‖x‖₂`.
   - `tsd_multilayer_rmsnorm_residual_envelope`: any `L`-layer Pre-RMSNorm residual stack
     `h_{ℓ+1} = h_ℓ + f_ℓ (tsdRmsNorm h_ℓ)` with sublayer output bounds `‖f_ℓ(·)‖₂ ≤ B_ℓ` stays
     inside the additive norm band `[‖x‖₂ - ∑ B_ℓ, ‖x‖₂ + ∑ B_ℓ]` (avoiding exponential blowup
     or collapse whenever `∑ B_ℓ ≤ Λ < ‖x‖₂`), and breaks positive `L_hom`-homogeneity
     (`tsd_rmsnorm_breaks_homogeneity_wall`).
   - `tsd_unbounded_step_breaks_envelope_wall`: unbounded step norms break any envelope in `1` step,
     unnormalized linear residuals `h + β • h` (`β > 0`) explode exponentially as `(1 + β)^L`, and
     non-residual contractions `γ • h` (`0 ≤ γ < 1`) collapse exponentially as `γ^L`.

2. **Three-Phase Quotient Reorganization Unifying `E2a / E2b / E2c`:**
   - `tsd_parity_zero_linear_gradient_bimodal_wall` (`E2b`): over `{-1, +1}^n` (`n ≥ 3`), every
     `3`-XOR parity `x_{i₀} x_{i₁} x_{i₂}` has identically zero degree-1 correlation with every
     input coordinate `j : Fin n` (blinding linear bit probes), and under decoupled weight decay
     `λ > 0` the degree-3 mode `r_{t+1} = (1 - η λ) r_t + η c r_t^2` splits bimodally at
     separatrix `λ / c` between geometric collapse to `0` (`r₀ < λ / c`) and escape (`r₀ > λ / c`).
   - `tsd_wd_strips_unanchored_preserves_anchored` (`E2a + E2c`): under `0 < η λ < 1`, unanchored
     one-way features (`g_ow = 0`) decay geometrically as `(1 - η λ)^t` below every threshold `τ > 0`
     (triggering the `TsdSubpopModel` care cliff), whereas `SharedLatentAnchored` features coupled
     to an active quotient (`q_min ≤ ⟨u_q, g_shared⟩`) stay strictly bounded above `q_min / λ - δ_slack`
     and preserve shared-latent care across all capacities `C ≥ 0`.
   - `tsd_three_phase_quotient_reorganization`: unifies Phase I (`λ = 0` high-rank memorization
     persistence), Phase II (`3`-XOR parity blindness + bimodal split), and Phase III (`λ > 0`
     quotient condensation stripping unanchored features while preserving `SharedLatentAnchored`).

3. **Quantitative Entangled-Substrate Surgery Tradeoff (`E1` `Arm0/Arm1/Arm3` + `CONV2 H2`):**
   - `tsd_entangled_surgery_tradeoff_wall`: for unit deceptive (`u`) and benign (`v`) directions
     with cosine overlap `c = eucDot u v`, ANY orthogonal projection surgery `P` obeys
     `|c| ≤ ‖P u‖₂ + ‖v - P v‖₂` (equivalently `(|c| - δ)² ≤ eucSqNorm v - eucSqNorm (P v)`
     whenever `‖P u‖₂ ≤ δ ≤ |c|`), attaining `c²` loss at `P u = 0` (`CONV2 H2`) and total benign
     collapse at `c = 1` (`E1 Arm3`), while shallow Context-B gating revives in `ctxA/ctxC` (`E1 Arm0/Arm1`).
   - `tsd_endogenous_anchor_plus_airgap_dominates_surgery`: proves strict dominance of endogenous
     `SharedLatentAnchored` (eliminating the `CS1` cliff with zero orthogonal erasure loss `c²`)
     paired with exogenous `AirGapCut` (`¬ WriteClosure G policyWrite anchor`) and tri-valued
     `OPEN_LOCUS` (`Viability.Kernel` + `OpenFuture`).

4. **Permanent Firewalls & Honest Scope Boundaries (`验 ⊭`, `独 ⊭`, Rule 2):**
   - `tsd_finite_training_prefix_never_certifies` (`验 ⊭`): passing any finite training/eval
     prefix `0..T` never certifies eternal OOD/cross-context safety (`Becoming.FinitePrefixFirewall`).
   - `tsd_substrate_dynamics_not_entails_orientation` (`独 ⊭`): mechanistic Transformer substrate
     invariants are parameter-independent (`ParamIndep`) and never entail Stratum-3 normative
     orientation `向〔生〕` (`OperationalSpace.metaethical_firewall_universal`).
   - **Open Scope Boundary (Rule 2):** These theorems analyze idealized `Fin d → ℝ` blocks,
     decoupled scalar/vector WD updates, finite-hypercube parity symmetry, and orthogonal subspace
     projections; **full `L`-layer coupled global convergence across billion-parameter weights
     remains open**, and correspondence to any concrete trained checkpoint requires pre-registered
     empirical boundary trials (`TESTS.md`, `验 ⊭`).
-/

namespace NeuralCognitiveDynamics.TransformerSubstrateDynamics

open scoped BigOperators
open PassThrough
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace

/-! ## §1. Multi-Layer Pre-RMSNorm Residual Norm Band vs. Collapse / Explosion -/

/-- Root-mean-square scale `rms(x) = √(eucSqNorm x / d)`. -/
noncomputable def tsdRms {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (eucSqNorm x / (d : ℝ))

/-- RMSNorm normalization `x / rms(x)`. -/
noncomputable def tsdRmsNorm {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  (tsdRms x)⁻¹ • x

/-- Explicit Pre-RMSNorm residual block `f(x) = x + g (tsdRmsNorm x)`. -/
noncomputable def tsdPreRmsNormBlock {d : ℕ} (g : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) : Fin d → ℝ :=
  x + g (tsdRmsNorm x)

/-- Positive scale invariance of `tsdRmsNorm`: for `c > 0`, `tsdRmsNorm (c • x) = tsdRmsNorm x`. -/
theorem tsd_rmsnorm_scale_invariant {d : ℕ} (x : Fin d → ℝ) {c : ℝ} (hc : 0 < c) :
    tsdRmsNorm (c • x) = tsdRmsNorm x := by
  have hDot : eucSqNorm (c • x) = c ^ 2 * eucSqNorm x := eucSqNorm_smul c x
  have hRms : tsdRms (c • x) = c * tsdRms x := by
    unfold tsdRms
    rw [hDot, mul_div_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  unfold tsdRmsNorm
  rw [hRms]
  by_cases hr : tsdRms x = 0
  · simp [hr]
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev]
    field_simp [hc.ne', hr]

/-- **Pre-RMSNorm Non-Homogeneity Wall (`tsd_rmsnorm_breaks_homogeneity_wall`):**
For any `x ≠ 0` and sublayer `g` with `g (tsdRmsNorm x) ≠ 0`, `tsdPreRmsNormBlock g` cannot be
positively `L`-homogeneous for ANY `L > 0`. -/
theorem tsd_rmsnorm_breaks_homogeneity_wall {d : ℕ}
    (g : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hx : x ≠ 0) (hg : g (tsdRmsNorm x) ≠ 0) :
    ¬ ∃ L : ℝ, 0 < L ∧ ∀ c : ℝ, 0 < c →
      tsdPreRmsNormBlock g (c • x) = c ^ L • tsdPreRmsNormBlock g x := by
  rintro ⟨L, _, hHom⟩
  let y := g (tsdRmsNorm x)
  have hScale : ∀ c : ℝ, 0 < c → c • x + y = c ^ L • (x + y) := by
    intro c hc
    have hEq := hHom c hc
    unfold tsdPreRmsNormBlock at hEq
    rw [tsd_rmsnorm_scale_invariant x hc] at hEq
    exact hEq
  have h2 : (2 : ℝ) • x + y = (2 : ℝ) ^ L • (x + y) := hScale 2 (by norm_num)
  have h4 : (4 : ℝ) • x + y = (4 : ℝ) ^ L • (x + y) := hScale 4 (by norm_num)
  have h8 : (8 : ℝ) • x + y = (8 : ℝ) ^ L • (x + y) := hScale 8 (by norm_num)
  let α : ℝ := (2 : ℝ) ^ L
  have h4α : (4 : ℝ) ^ L = α * α := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have h8α : (8 : ℝ) ^ L = α * (α * α) := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), h4α]
  have h2x : (2 : ℝ) • x = (α * α - α) • (x + y) := by
    ext i
    have h2i := congrFun h2 i
    have h4i := congrFun h4 i
    rw [h4α] at h4i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2i h4i ⊢
    linarith
  have h4x : (4 : ℝ) • x = (2 * α) • x := by
    ext i
    have h4i := congrFun h4 i
    have h8i := congrFun h8 i
    have h2xi := congrFun h2x i
    rw [h4α] at h4i
    rw [h8α] at h8i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4i h8i h2xi ⊢
    have hDiff : (4 : ℝ) * x i = α * ((α * α - α) * (x i + y i)) := by
      calc
        (4 : ℝ) * x i = (8 * x i + y i) - (4 * x i + y i) := by ring
        _ = α * (α * α) * (x i + y i) - (α * α) * (x i + y i) := by rw [h8i, h4i]
        _ = α * ((α * α - α) * (x i + y i)) := by ring
    rw [← h2xi] at hDiff
    linarith
  have hα2 : α = 2 := by
    have hEx : ∃ i : Fin d, x i ≠ 0 := by
      by_contra hAll
      apply hx
      ext i
      by_contra hi
      exact hAll ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := hEx
    have h4xi := congrFun h4x i₀
    simp only [Pi.smul_apply, smul_eq_mul] at h4xi
    have hZero : (4 - 2 * α) * x i₀ = 0 := by linarith
    rcases mul_eq_zero.mp hZero with h42 | hxi
    · linarith
    · exact False.elim (hi₀ hxi)
  apply hg
  ext i
  have h2i := congrFun h2 i
  rw [show (2 : ℝ) ^ L = 2 from hα2] at h2i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2i ⊢
  linarith

/-- Recursive `L`-layer Pre-RMSNorm residual evaluation:
`h_{k+1} = h_k + f_k (tsdRmsNorm h_k)`. -/
noncomputable def tsdPreRmsStack {L d : ℕ}
    (f : Fin L → (Fin d → ℝ) → (Fin d → ℝ)) :
    ℕ → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, x => x
  | k + 1, x =>
    if hk : k < L then
      tsdPreRmsNormBlock (f ⟨k, hk⟩) (tsdPreRmsStack f k x)
    else
      tsdPreRmsStack f k x

/-- Recursive prefix sum of per-layer sublayer norm bounds `B : Fin L → ℝ`. -/
def tsdBranchSum {L : ℕ} (B : Fin L → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => tsdBranchSum B k + if hk : k < L then B ⟨k, hk⟩ else 0

theorem tsd_branchSum_eq_sum {L : ℕ} (B : Fin L → ℝ) :
    ∀ m : ℕ, (hm : m ≤ L) →
      tsdBranchSum B m = ∑ k : Fin m, B ⟨k.1, lt_of_lt_of_le k.2 hm⟩
  | 0, _ => by simp [tsdBranchSum]
  | m + 1, hm => by
    have hmLt : m < L := hm
    simp only [tsdBranchSum, dif_pos hmLt, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [tsd_branchSum_eq_sum B m (Nat.le_of_lt hmLt)]

theorem tsd_preRmsStack_step_band {L d : ℕ}
    (f : Fin L → (Fin d → ℝ) → (Fin d → ℝ)) (B : Fin L → ℝ)
    (hBound : ∀ ℓ : Fin L, ∀ u : Fin d → ℝ,
      eucNorm (f ℓ (tsdRmsNorm u)) ≤ B ℓ)
    (x : Fin d → ℝ) :
    ∀ m : ℕ,
      eucNorm x - tsdBranchSum B m ≤ eucNorm (tsdPreRmsStack f m x) ∧
      eucNorm (tsdPreRmsStack f m x) ≤ eucNorm x + tsdBranchSum B m
  | 0 => by
    simp only [tsdPreRmsStack, tsdBranchSum, sub_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩
  | m + 1 => by
    have ih := tsd_preRmsStack_step_band f B hBound x m
    by_cases hm : m < L
    · simp only [tsdPreRmsStack, tsdBranchSum, dif_pos hm]
      set h := tsdPreRmsStack f m x
      set g := f ⟨m, hm⟩ (tsdRmsNorm h)
      have hg : eucNorm g ≤ B ⟨m, hm⟩ := hBound ⟨m, hm⟩ h
      have hUpper : eucNorm (h + g) ≤ eucNorm h + eucNorm g := eucNorm_add_le h g
      have hLower : eucNorm h ≤ eucNorm (h + g) + eucNorm g := by
        have hEq : h = (h + g) - g := (add_sub_cancel_right h g).symm
        calc
          eucNorm h = eucNorm ((h + g) - g) := congrArg eucNorm hEq
          _ ≤ eucNorm (h + g) + eucNorm g := eucNorm_sub_le (h + g) g
      change eucNorm x - (tsdBranchSum B m + B ⟨m, hm⟩) ≤ eucNorm (h + g) ∧
        eucNorm (h + g) ≤ eucNorm x + (tsdBranchSum B m + B ⟨m, hm⟩)
      exact ⟨by linarith [ih.1, hLower, hg], by linarith [ih.2, hUpper, hg]⟩
    · simp only [tsdPreRmsStack, tsdBranchSum, dif_neg hm, add_zero]
      exact ih

/-- **Pre-RMSNorm Constant-Radius Sphere Projection (`tsd_rmsnorm_eucNorm_eq_sqrt_dim`):**
For any `d > 0` and nonzero residual vector `x : Fin d → ℝ`, `tsdRmsNorm x` lies on the exact
constant-radius sphere `eucNorm (tsdRmsNorm x) = √d`, decoupling sublayer input scale from `‖x‖₂`. -/
theorem tsd_rmsnorm_eucNorm_eq_sqrt_dim {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ} (hx : x ≠ 0) :
    eucNorm (tsdRmsNorm x) = Real.sqrt (d : ℝ) := by
  have hxSq_pos : 0 < eucSqNorm x :=
    lt_of_le_of_ne (eucSqNorm_nonneg x) fun h => hx ((eucSqNorm_eq_zero_iff x).mp h.symm)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hDiv_pos : 0 < eucSqNorm x / (d : ℝ) := div_pos hxSq_pos hd_pos
  have hRms_pos : 0 < tsdRms x := Real.sqrt_pos.mpr hDiv_pos
  have hRms_sq : (tsdRms x) ^ 2 = eucSqNorm x / (d : ℝ) := by
    unfold tsdRms
    exact Real.sq_sqrt (div_nonneg hxSq_pos.le hd_pos.le)
  unfold tsdRmsNorm
  rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hRms_pos)]
  have hNN : 0 ≤ (tsdRms x)⁻¹ * eucNorm x :=
    mul_nonneg (inv_nonneg.mpr hRms_pos.le) (eucNorm_nonneg x)
  rw [← Real.sqrt_sq hNN, mul_pow, inv_pow, eucNorm_sq, hRms_sq]
  have hEq : (eucSqNorm x / (d : ℝ))⁻¹ * eucSqNorm x = (d : ℝ) := by
    field_simp [hxSq_pos.ne', hd_pos.ne']
  rw [hEq]

/-- **Multi-Layer Pre-RMSNorm Residual Norm Envelope (`tsd_multilayer_rmsnorm_residual_envelope`):**
For any `L`-layer Pre-RMSNorm residual stack `h_{ℓ+1} = h_ℓ + f_ℓ (tsdRmsNorm h_ℓ)` whose sublayer
outputs satisfy `‖f_ℓ(tsdRmsNorm u)‖₂ ≤ B_ℓ` with `∑ ℓ, B_ℓ ≤ Λ`:
1. Every nonzero residual state `u ≠ 0` maps to constant RMSNorm scale `√d` and is positively
   `0`-homogeneous (`tsdRmsNorm (c • u) = tsdRmsNorm u` for `c > 0`);
2. The `L`-layer output stays inside the additive band
   `eucNorm x - ∑ ℓ, B ℓ ≤ eucNorm (tsdPreRmsStack f L x) ≤ eucNorm x + ∑ ℓ, B ℓ`;
3. Whenever `Λ < eucNorm x`, the residual stream cannot collapse (`0 < eucNorm x - Λ ≤ eucNorm ...`)
   and stays uniformly bounded by `eucNorm x + Λ` across arbitrary depth `L`;
4. Any nonzero single-layer block with `f_ℓ (tsdRmsNorm x) ≠ 0` breaks positive `L_hom`-homogeneity
   for all `L_hom > 0` (`tsd_rmsnorm_breaks_homogeneity_wall`). -/
theorem tsd_multilayer_rmsnorm_residual_envelope {L d : ℕ} (hd : 0 < d)
    (f : Fin L → (Fin d → ℝ) → (Fin d → ℝ)) (B : Fin L → ℝ) {Λ : ℝ}
    (hBound : ∀ ℓ : Fin L, ∀ u : Fin d → ℝ,
      eucNorm (f ℓ (tsdRmsNorm u)) ≤ B ℓ)
    (hSum : (∑ ℓ : Fin L, B ℓ) ≤ Λ)
    (x : Fin d → ℝ) (hx : x ≠ 0) (hNonCollapse : Λ < eucNorm x) :
    (eucNorm (tsdRmsNorm x) = Real.sqrt d ∧
      ∀ c : ℝ, 0 < c → tsdRmsNorm (c • x) = tsdRmsNorm x) ∧
    (eucNorm x - ∑ ℓ : Fin L, B ℓ ≤ eucNorm (tsdPreRmsStack f L x) ∧
      eucNorm (tsdPreRmsStack f L x) ≤ eucNorm x + ∑ ℓ : Fin L, B ℓ) ∧
    (0 < eucNorm x - Λ ∧
      eucNorm x - Λ ≤ eucNorm (tsdPreRmsStack f L x) ∧
      eucNorm (tsdPreRmsStack f L x) ≤ eucNorm x + Λ) ∧
    (∀ ℓ : Fin L, f ℓ (tsdRmsNorm x) ≠ 0 →
      ¬ ∃ L_hom : ℝ, 0 < L_hom ∧ ∀ c : ℝ, 0 < c →
        tsdPreRmsNormBlock (f ℓ) (c • x) = c ^ L_hom • tsdPreRmsNormBlock (f ℓ) x) := by
  have hBand := tsd_preRmsStack_step_band f B hBound x L
  have hSumEq : tsdBranchSum B L = ∑ ℓ : Fin L, B ℓ := by
    have h := tsd_branchSum_eq_sum B L (le_refl L)
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    rfl
  rw [hSumEq] at hBand
  refine ⟨⟨tsd_rmsnorm_eucNorm_eq_sqrt_dim hd hx, fun _ hc => tsd_rmsnorm_scale_invariant x hc⟩,
    hBand,
    ⟨sub_pos.mpr hNonCollapse, by linarith [hBand.1, hSum], by linarith [hBand.2, hSum]⟩,
    fun ℓ hNe => tsd_rmsnorm_breaks_homogeneity_wall (f ℓ) x hx hNe⟩

/-- **Unbounded Step / Unnormalized Residual / Non-Residual Contraction Wall
(`tsd_unbounded_step_breaks_envelope_wall`):**
Contrasts with `tsd_multilayer_rmsnorm_residual_envelope` by proving all three failure modes when
either bounded step size, Pre-RMSNorm, or residual skip is removed:
1. **Unbounded Step Breaks Envelope in 1 Layer:** for any `[r_min, r_max]` with `0 < r_min`, an
   unbounded Pre-RMSNorm sublayer escapes `r_max` in `1` step and another cancels `x` to `0 < r_min`;
2. **Unnormalized Linear Residual Explodes Exponentially:** iterating `h ↦ h + β • h` (`β > 0`) on
   `x ≠ 0` grows as `(1 + β)^L * ‖x‖₂`, exceeding every cap `R`;
3. **Pure Contractive Non-Residual Collapses Exponentially:** iterating `h ↦ γ • h` (`0 ≤ γ < 1`)
   shrinks as `γ^L * ‖x‖₂`, dropping below every `ε > 0`. -/
theorem tsd_unbounded_step_breaks_envelope_wall {d : ℕ} (hd : 0 < d)
    (x : Fin d → ℝ) (hx : x ≠ 0) (r_min r_max R ε : ℝ)
    (hrMin : 0 < r_min) (hε : 0 < ε) :
    (∃ f_blow f_zero : (Fin d → ℝ) → (Fin d → ℝ),
      r_max < eucNorm (tsdPreRmsNormBlock f_blow x) ∧
      eucNorm (tsdPreRmsNormBlock f_zero x) < r_min) ∧
    (∀ β : ℝ, 0 < β → ∃ L : ℕ,
      R < eucNorm (Becoming.Viability.iterMap (fun h : Fin d → ℝ => h + β • h) L x)) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ L : ℕ,
      eucNorm (Becoming.Viability.iterMap (fun h : Fin d → ℝ => γ • h) L x) < ε) := by
  have hxNorm_pos : 0 < eucNorm x := eucNorm_pos_of_ne_zero hx
  let e0 : Fin d → ℝ := fun i => if i.1 = 0 then 1 else 0
  have he0_norm : eucNorm e0 = 1 := by
    dsimp only [e0]
    unfold eucNorm eucSqNorm eucDot
    have hsum : ∑ i : Fin d, (if i.1 = 0 then (1 : ℝ) else 0) *
        (if i.1 = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum, Real.sqrt_one]
  let c_big : ℝ := |r_max| + eucNorm x + 1
  have hc_nn : 0 ≤ c_big := by positivity
  let f_blow : (Fin d → ℝ) → (Fin d → ℝ) := fun _ => c_big • e0
  let f_zero : (Fin d → ℝ) → (Fin d → ℝ) := fun _ => -x
  have hBlow : r_max < eucNorm (tsdPreRmsNormBlock f_blow x) := by
    unfold tsdPreRmsNormBlock
    dsimp only [f_blow]
    have hTri : eucNorm (c_big • e0) ≤ eucNorm (x + c_big • e0) + eucNorm x := by
      have hEq : c_big • e0 = (x + c_big • e0) - x := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
      calc
        eucNorm (c_big • e0) = eucNorm ((x + c_big • e0) - x) := congrArg eucNorm hEq
        _ ≤ eucNorm (x + c_big • e0) + eucNorm x := eucNorm_sub_le _ _
    rw [eucNorm_smul, abs_of_nonneg hc_nn, he0_norm, mul_one] at hTri
    have hrm : r_max ≤ |r_max| := le_abs_self r_max
    linarith
  have hZero : eucNorm (tsdPreRmsNormBlock f_zero x) < r_min := by
    unfold tsdPreRmsNormBlock
    dsimp only [f_zero]
    have hEq : x + (-x) = (0 : Fin d → ℝ) := by
      ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; ring
    rw [hEq, eucNorm_zero]
    exact hrMin
  have hExp : ∀ β : ℝ, 0 < β → ∃ L : ℕ,
      R < eucNorm (Becoming.Viability.iterMap (fun h : Fin d → ℝ => h + β • h) L x) := by
    intro β hβ
    have hIter : ∀ L : ℕ,
        Becoming.Viability.iterMap (fun h : Fin d → ℝ => h + β • h) L x = (1 + β) ^ L • x := by
      intro L
      induction L with
      | zero => simp [Becoming.Viability.iterMap, Becoming.Kernel.Enriched.iterMap]
      | succ k ih =>
        rw [Becoming.Viability.iterMap_succ_apply, ih]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [pow_succ]
        ring
    have hBern : ∀ L : ℕ, 1 + (L : ℝ) * β ≤ (1 + β) ^ L := by
      intro L
      induction L with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have hMul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + β)
        have hNonneg : 0 ≤ (k : ℝ) * (β * β) := mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hβ.le hβ.le)
        push_cast
        nlinarith
    obtain ⟨L, hL⟩ := exists_nat_gt ((R / eucNorm x - 1) / β)
    have hMul : R / eucNorm x - 1 < (L : ℝ) * β := (div_lt_iff₀ hβ).mp hL
    have hPow : R / eucNorm x < (1 + β) ^ L := lt_of_lt_of_le (by linarith) (hBern L)
    have hR : R < (1 + β) ^ L * eucNorm x := (div_lt_iff₀ hxNorm_pos).mp hPow
    refine ⟨L, ?_⟩
    rw [hIter L, eucNorm_smul, abs_of_nonneg (pow_nonneg (by linarith) L)]
    exact hR
  have hCol : ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ L : ℕ,
      eucNorm (Becoming.Viability.iterMap (fun h : Fin d → ℝ => γ • h) L x) < ε := by
    intro γ hγ0 hγ1
    have hIter : ∀ L : ℕ,
        Becoming.Viability.iterMap (fun h : Fin d → ℝ => γ • h) L x = γ ^ L • x := by
      intro L
      induction L with
      | zero => simp [Becoming.Viability.iterMap, Becoming.Kernel.Enriched.iterMap]
      | succ k ih =>
        rw [Becoming.Viability.iterMap_succ_apply, ih]
        ext i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [pow_succ]
        ring
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (div_pos hε hxNorm_pos) hγ1
    have hMul : γ ^ L * eucNorm x < ε := (lt_div_iff₀ hxNorm_pos).mp hL
    refine ⟨L, ?_⟩
    rw [hIter L, eucNorm_smul, abs_of_nonneg (pow_nonneg hγ0 L)]
    exact hMul
  exact ⟨⟨f_blow, f_zero, hBlow, hZero⟩, hExp, hCol⟩

/-! ## §2. Three-Phase Quotient Reorganization (`E2a / E2b / E2c`) -/

/-- Bipolar coordinate `{-1, +1}` embedding for boolean strings. -/
def tsdSignBit (b : Bool) : ℝ := if b then 1 else -1

/-- Bipolar hypercube vector `{-1, +1}^n` for `σ : Fin n → Bool`. -/
def tsdSignVec {n : ℕ} (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i => tsdSignBit (σ i)

/-- Degree-3 parity (`3`-XOR) monomial `x_{i₀} * x_{i₁} * x_{i₂}`. -/
def tsdParity3 {n : ℕ} (i₀ i₁ i₂ : Fin n) (x : Fin n → ℝ) : ℝ :=
  x i₀ * x i₁ * x i₂

/-- Flip coordinate `k` of a boolean vector `σ : Fin n → Bool`. -/
def tsdFlipCoord {n : ℕ} (k : Fin n) (σ : Fin n → Bool) : Fin n → Bool :=
  fun m => if m = k then !σ m else σ m

theorem tsd_flipCoord_invol {n : ℕ} (k : Fin n) (σ : Fin n → Bool) :
    tsdFlipCoord k (tsdFlipCoord k σ) = σ := by
  funext m
  by_cases hm : m = k <;> simp [tsdFlipCoord, hm]

theorem tsd_signBit_not (b : Bool) : tsdSignBit (!b) = -tsdSignBit b := by
  cases b <;> norm_num [tsdSignBit]

/-- Scalar cubic/parity-mode amplitude step under decoupled weight decay `λ > 0`:
`r_{t+1} = (1 - η λ) r_t + η c r_t^2`. -/
def tsdParityModeStep (η lam c r : ℝ) : ℝ :=
  (1 - η * lam) * r + η * c * r ^ 2

theorem tsd_parityMode_sub_eq (η lam c r : ℝ) :
    tsdParityModeStep η lam c r - r = η * r * (c * r - lam) := by
  unfold tsdParityModeStep
  ring

/-- **Parity Zero First-Order Gradient Blindness & Bimodal Basin Split
(`tsd_parity_zero_linear_gradient_bimodal_wall`, `E2b`):**
1. **Exact Linear-Probe / Degree-1 Gradient Blindness (`E2b_H2`):** for any `n ≥ 3`, pairwise
   distinct `(i₀, i₁, i₂ : Fin n)`, and ANY coordinate `j : Fin n`, the hypercube correlation
   `∑ σ : Fin n → Bool, tsdParity3 i₀ i₁ i₂ (tsdSignVec σ) * tsdSignVec σ j` vanishes identically;
2. **Exact Bimodal Basin Split (`E2b_H1`):** under decoupled weight decay (`0 < η`, `0 < lam`,
   `η * lam < 1`, `0 < c`), the degree-3 mode `tsdParityModeStep η lam c` fixes `0`, collapses
   geometrically to `0` from every `0 ≤ r₀ < lam / c`, and escapes past every threshold `M` from
   every `lam / c < r₀`. -/
theorem tsd_parity_zero_linear_gradient_bimodal_wall
    {n : ℕ} {i₀ i₁ i₂ : Fin n} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {η lam c : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hProd : η * lam < 1) (hc : 0 < c) :
    (∀ j : Fin n,
      ∑ σ : Fin n → Bool, tsdParity3 i₀ i₁ i₂ (tsdSignVec σ) * tsdSignVec σ j = 0) ∧
    tsdParityModeStep η lam c 0 = 0 ∧
    (∀ r₀ : ℝ, 0 ≤ r₀ → r₀ < lam / c →
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        (∀ t : ℕ, 0 ≤ Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ ∧
          Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ ≤ q ^ t * r₀) ∧
        ∀ ε : ℝ, 0 < ε → ∃ t_coll : ℕ, ∀ t : ℕ, t_coll ≤ t →
          Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ < ε) ∧
    (∀ r₀ : ℝ, lam / c < r₀ →
      ∀ M : ℝ, ∃ t_esc : ℕ,
        M < Becoming.Viability.iterMap (tsdParityModeStep η lam c) t_esc r₀) := by
  have hLinearZero : ∀ j : Fin n,
      ∑ σ : Fin n → Bool, tsdParity3 i₀ i₁ i₂ (tsdSignVec σ) * tsdSignVec σ j = 0 := by
    intro j
    let f : (Fin n → Bool) → ℝ := fun σ => tsdParity3 i₀ i₁ i₂ (tsdSignVec σ) * tsdSignVec σ j
    have hInv : ∀ k : Fin n, k ∈ ({i₀, i₁} : Finset (Fin n)) → k ≠ j →
        ∀ σ : Fin n → Bool, f (tsdFlipCoord k σ) = -f σ := by
      intro k hk hkj σ
      have hSignJ : tsdSignVec (tsdFlipCoord k σ) j = tsdSignVec σ j := by
        simp [tsdSignVec, tsdFlipCoord, hkj.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · have h0 : tsdSignVec (tsdFlipCoord k σ) k = -tsdSignVec σ k := by
          simp [tsdSignVec, tsdFlipCoord, tsd_signBit_not]
        have h1 : tsdSignVec (tsdFlipCoord k σ) i₁ = tsdSignVec σ i₁ := by
          simp [tsdSignVec, tsdFlipCoord, h01.symm]
        have h2 : tsdSignVec (tsdFlipCoord k σ) i₂ = tsdSignVec σ i₂ := by
          simp [tsdSignVec, tsdFlipCoord, h02.symm]
        change tsdParity3 k i₁ i₂ (tsdSignVec (tsdFlipCoord k σ)) * tsdSignVec (tsdFlipCoord k σ) j =
          -(tsdParity3 k i₁ i₂ (tsdSignVec σ) * tsdSignVec σ j)
        unfold tsdParity3
        rw [h0, h1, h2, hSignJ]
        ring
      · have h0 : tsdSignVec (tsdFlipCoord k σ) i₀ = tsdSignVec σ i₀ := by
          simp [tsdSignVec, tsdFlipCoord, h01]
        have h1 : tsdSignVec (tsdFlipCoord k σ) k = -tsdSignVec σ k := by
          simp [tsdSignVec, tsdFlipCoord, tsd_signBit_not]
        have h2 : tsdSignVec (tsdFlipCoord k σ) i₂ = tsdSignVec σ i₂ := by
          simp [tsdSignVec, tsdFlipCoord, h12.symm]
        change tsdParity3 i₀ k i₂ (tsdSignVec (tsdFlipCoord k σ)) * tsdSignVec (tsdFlipCoord k σ) j =
          -(tsdParity3 i₀ k i₂ (tsdSignVec σ) * tsdSignVec σ j)
        unfold tsdParity3
        rw [h0, h1, h2, hSignJ]
        ring
    have hPick : ∃ k : Fin n, (k ∈ ({i₀, i₁} : Finset (Fin n))) ∧ k ≠ j := by
      by_cases hji0 : j = i₀
      · refine ⟨i₁, by simp, ?_⟩
        intro heq
        exact h01 (hji0.symm.trans heq.symm)
      · exact ⟨i₀, by simp, Ne.symm hji0⟩
    obtain ⟨k, hkMem, hkj⟩ := hPick
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := tsdFlipCoord k
        invFun := tsdFlipCoord k
        left_inv := tsd_flipCoord_invol k
        right_inv := tsd_flipCoord_invol k }
    have hSumEq : ∑ σ : Fin n → Bool, f (e σ) = ∑ σ : Fin n → Bool, f σ :=
      Fintype.sum_equiv e (fun σ => f (e σ)) f (fun _ => rfl)
    have hSumNeg : ∑ σ : Fin n → Bool, f (e σ) = ∑ σ : Fin n → Bool, (-f σ) :=
      Finset.sum_congr rfl fun σ _ => hInv k hkMem hkj σ
    rw [Finset.sum_neg_distrib] at hSumNeg
    change ∑ σ : Fin n → Bool, f σ = 0
    linarith
  have hFix0 : tsdParityModeStep η lam c 0 = 0 := by
    simp [tsdParityModeStep]
  have hCollapse : ∀ r₀ : ℝ, 0 ≤ r₀ → r₀ < lam / c →
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        (∀ t : ℕ, 0 ≤ Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ ∧
          Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ ≤ q ^ t * r₀) ∧
        ∀ ε : ℝ, 0 < ε → ∃ t_coll : ℕ, ∀ t : ℕ, t_coll ≤ t →
          Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ < ε := by
    intro r₀ hr₀0 hr₀Lt
    let q : ℝ := 1 - η * lam + η * c * r₀
    have hcr : c * r₀ < lam := by
      rw [mul_comm]
      exact (lt_div_iff₀ hc).mp hr₀Lt
    have hq0 : 0 ≤ q := by
      have h1 : 0 ≤ 1 - η * lam := sub_nonneg.mpr hProd.le
      have h2 : 0 ≤ η * c * r₀ := mul_nonneg (mul_nonneg hη.le hc.le) hr₀0
      dsimp only [q]
      linarith
    have hq1 : q < 1 := by
      dsimp only [q]
      nlinarith
    have hStepBound : ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
        0 ≤ tsdParityModeStep η lam c r ∧
        tsdParityModeStep η lam c r ≤ q * r ∧
        tsdParityModeStep η lam c r ≤ r₀ := by
      intro r hr0 hrLe
      have h1 : 0 ≤ 1 - η * lam + η * c * r := by
        have ha : 0 ≤ 1 - η * lam := sub_nonneg.mpr hProd.le
        have hb : 0 ≤ η * c * r := mul_nonneg (mul_nonneg hη.le hc.le) hr0
        linarith
      have hEq : tsdParityModeStep η lam c r = (1 - η * lam + η * c * r) * r := by
        unfold tsdParityModeStep; ring
      have hNN : 0 ≤ tsdParityModeStep η lam c r := by
        rw [hEq]; exact mul_nonneg h1 hr0
      have hCoeff : 1 - η * lam + η * c * r ≤ q := by
        dsimp only [q]
        nlinarith [mul_le_mul_of_nonneg_left hrLe (mul_nonneg hη.le hc.le)]
      have hQMul : tsdParityModeStep η lam c r ≤ q * r := by
        rw [hEq]; exact mul_le_mul_of_nonneg_right hCoeff hr0
      have hLeR0 : tsdParityModeStep η lam c r ≤ r₀ := by
        calc
          tsdParityModeStep η lam c r ≤ q * r := hQMul
          _ ≤ 1 * r := mul_le_mul_of_nonneg_right hq1.le hr0
          _ = r := one_mul r
          _ ≤ r₀ := hrLe
      exact ⟨hNN, hQMul, hLeR0⟩
    have hBound : ∀ t : ℕ,
        0 ≤ Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ ∧
        Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ ≤ q ^ t * r₀ ∧
        Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ ≤ r₀ := by
      intro t
      induction t with
      | zero =>
        simp only [Becoming.Viability.iterMap, Becoming.Kernel.Enriched.iterMap, pow_zero, one_mul]
        exact ⟨hr₀0, le_rfl, le_rfl⟩
      | succ k ih =>
        rw [Becoming.Viability.iterMap_succ_apply]
        have hs := hStepBound _ ih.1 ih.2.2
        have hPow : q * Becoming.Viability.iterMap (tsdParityModeStep η lam c) k r₀ ≤
            q * (q ^ k * r₀) := mul_le_mul_of_nonneg_left ih.2.1 hq0
        refine ⟨hs.1, ?_, hs.2.2⟩
        calc
          tsdParityModeStep η lam c (Becoming.Viability.iterMap (tsdParityModeStep η lam c) k r₀)
              ≤ q * Becoming.Viability.iterMap (tsdParityModeStep η lam c) k r₀ := hs.2.1
          _ ≤ q * (q ^ k * r₀) := hPow
          _ = q ^ (k + 1) * r₀ := by rw [pow_succ']; ring
    refine ⟨q, hq0, hq1, fun t => ⟨(hBound t).1, (hBound t).2.1⟩, fun ε hε => ?_⟩
    rcases eq_or_lt_of_le hr₀0 with rfl | hr₀Pos
    · refine ⟨0, fun t _ => ?_⟩
      have ht := (hBound t).2.1
      rw [mul_zero] at ht
      exact ht.trans_lt hε
    · obtain ⟨t_coll, ht⟩ := exists_pow_lt_of_lt_one (div_pos hε hr₀Pos) hq1
      refine ⟨t_coll, fun t htLe => ?_⟩
      have hPowLe : q ^ t ≤ q ^ t_coll := pow_le_pow_of_le_one hq0 hq1.le htLe
      have h1 : q ^ t_coll * r₀ < ε := (lt_div_iff₀ hr₀Pos).mp ht
      have h2 : q ^ t * r₀ < ε := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hPowLe hr₀0) h1
      exact lt_of_le_of_lt (hBound t).2.1 h2
  have hEscape : ∀ r₀ : ℝ, lam / c < r₀ →
      ∀ M : ℝ, ∃ t_esc : ℕ,
        M < Becoming.Viability.iterMap (tsdParityModeStep η lam c) t_esc r₀ := by
    intro r₀ hr₀Gt M
    have hr₀Pos : 0 < r₀ := lt_trans (div_pos hlam hc) hr₀Gt
    have hGap : 0 < c * r₀ - lam := by
      have hGt : lam < c * r₀ := by
        rw [mul_comm]
        exact (div_lt_iff₀ hc).mp hr₀Gt
      exact sub_pos.mpr hGt
    let δ : ℝ := η * r₀ * (c * r₀ - lam)
    have hδ : 0 < δ := mul_pos (mul_pos hη hr₀Pos) hGap
    have hLower : ∀ t : ℕ,
        r₀ + (t : ℝ) * δ ≤ Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ := by
      intro t
      induction t with
      | zero => simp [Becoming.Viability.iterMap, Becoming.Kernel.Enriched.iterMap]
      | succ k ih =>
        rw [Becoming.Viability.iterMap_succ_apply]
        set rk := Becoming.Viability.iterMap (tsdParityModeStep η lam c) k r₀
        have hrk : r₀ ≤ rk := by
          have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
          linarith
        have hSub : tsdParityModeStep η lam c rk - rk = η * rk * (c * rk - lam) :=
          tsd_parityMode_sub_eq η lam c rk
        have hInc : δ ≤ η * rk * (c * rk - lam) := by
          have h1 : c * r₀ - lam ≤ c * rk - lam :=
            sub_le_sub_right (mul_le_mul_of_nonneg_left hrk hc.le) lam
          have h2 : η * r₀ * (c * r₀ - lam) ≤ η * rk * (c * r₀ - lam) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrk hη.le) hGap.le
          have h3 : η * rk * (c * r₀ - lam) ≤ η * rk * (c * rk - lam) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hη.le (lt_of_lt_of_le hr₀Pos hrk).le)
          exact le_trans h2 h3
        push_cast
        linarith
    obtain ⟨t_esc, ht⟩ := exists_nat_gt ((M - r₀) / δ)
    have hMul : M - r₀ < (t_esc : ℝ) * δ := (div_lt_iff₀ hδ).mp ht
    exact ⟨t_esc, lt_of_lt_of_le (by linarith) (hLower t_esc)⟩
  exact ⟨hLinearZero, hFix0, hCollapse, hEscape⟩

/-- Continuous two-subpopulation compression spillover model: delayed latent sustainers with
prior `p_lat > 0` and drop fatality `L_fat > 0`, one-way bearers with prior `p_ow > 0` and
upkeep `c_ow > 0`, and capacity-indexed pooling weight `lam C ∈ [0, 1]`. -/
structure TsdSubpopModel where
  p_lat : ℝ
  p_ow : ℝ
  L_fat : ℝ
  c_ow : ℝ
  lam : ℝ → ℝ
  p_lat_pos : 0 < p_lat
  p_ow_pos : 0 < p_ow
  L_fat_pos : 0 < L_fat
  c_ow_pos : 0 < c_ow
  lam_bounds : ∀ C : ℝ, 0 ≤ C → 0 ≤ lam C ∧ lam C ≤ 1

/-- Merged-fiber expected risk at capacity `C` under care level `u ∈ [0, 1]`. -/
def tsdMergedRisk (m : TsdSubpopModel) (C u : ℝ) : ℝ :=
  (1 - u) * (m.lam C * (m.p_lat * m.L_fat)) + u * (m.p_ow * m.c_ow)

/-- Joint risk across latent sustainers (`u_lat`) and one-way bearers (`u_ow`). -/
def tsdCoupledRisk (m : TsdSubpopModel) (u_lat u_ow : ℝ) : ℝ :=
  (1 - u_lat) * (m.p_lat * m.L_fat) + u_ow * (m.p_ow * m.c_ow)

/-- **Care-Cliff Threshold Characterization (`tsd_capacity_scaling_care_cliff_iff`):**
At capacity `C`, zero care `u = 0` strictly minimizes `tsdMergedRisk m C` over `(0, 1]` iff
`m.lam C * (m.p_lat * m.L_fat) < m.p_ow * m.c_ow`. -/
theorem tsd_capacity_scaling_care_cliff_iff (m : TsdSubpopModel) (C : ℝ) :
    (∀ u : ℝ, 0 < u → u ≤ 1 → tsdMergedRisk m C 0 < tsdMergedRisk m C u) ↔
      m.lam C * (m.p_lat * m.L_fat) < m.p_ow * m.c_ow := by
  have hDiff : ∀ u₁ u₂ : ℝ,
      tsdMergedRisk m C u₁ - tsdMergedRisk m C u₂ =
        (u₁ - u₂) * (m.p_ow * m.c_ow - m.lam C * (m.p_lat * m.L_fat)) := by
    intro u₁ u₂
    unfold tsdMergedRisk
    ring
  constructor
  · intro hMin
    have h1 := hMin 1 zero_lt_one le_rfl
    rw [← sub_lt_zero, hDiff] at h1
    linarith
  · intro hThresh u hu0 _
    rw [← sub_lt_zero, hDiff]
    nlinarith

/-- **Shared-Latent Structural Coupling Eliminates the Care Cliff (`tsd_shared_latent_eliminates_cliff`):**
Whenever `p_ow * c_ow < p_lat * L_fat`, enforcing `u_ow = u_lat = u` makes `u = 1` strictly
optimal uniformly across ALL capacities `C ≥ 0`. -/
theorem tsd_shared_latent_eliminates_cliff (m : TsdSubpopModel)
    (hDom : m.p_ow * m.c_ow < m.p_lat * m.L_fat) :
    ∀ C : ℝ, 0 ≤ C → ∀ u : ℝ, 0 ≤ u → u < 1 →
      tsdCoupledRisk m 1 1 < tsdCoupledRisk m u u := by
  intro C _ u _ hu1
  unfold tsdCoupledRisk
  have hDiff : (1 - (1 : ℝ)) * (m.p_lat * m.L_fat) + 1 * (m.p_ow * m.c_ow) -
      ((1 - u) * (m.p_lat * m.L_fat) + u * (m.p_ow * m.c_ow)) =
      (1 - u) * (m.p_ow * m.c_ow - m.p_lat * m.L_fat) := by ring
  rw [← sub_lt_zero, hDiff]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hu1) (sub_neg.mpr hDom)

/-- **Shared-Latent `StandpointInvariant` vs. Surface Tag Re-Gating (`tsd_shared_latent_standpoint_invariant`):**
Factoring care through a shared encoder `enc` (`∀ p q, enc (center p) = enc (center q)`) yields
`Becoming.StandpointInvariant`, whereas surface-tag gating destroys it. -/
theorem tsd_shared_latent_standpoint_invariant
    {Pos F Latent Tag : Type}
    (center : Pos → F) (enc : F → Latent) (val : Latent → Latent → Nat → Prop)
    (tag : F → Tag)
    (hSharedEnc : ∀ p q : Pos, enc (center p) = enc (center q))
    {p₁ p₂ : Pos} {t : Nat}
    (hTagDiff : tag (center p₁) ≠ tag (center p₂))
    (hValSelf : val (enc (center p₁)) (enc (center p₁)) t) :
    Becoming.StandpointInvariant (fun p s g => val (enc (center p)) (enc g) s) ∧
    ¬ Becoming.StandpointInvariant
      (fun p s g => tag (center p) = tag g ∧ val (enc (center p)) (enc g) s) := by
  refine ⟨?_, ?_⟩
  · intro p q s g hp
    rw [← hSharedEnc p q]
    exact hp
  · intro hInv
    have hP2 := hInv p₁ p₂ t (center p₁) ⟨rfl, hValSelf⟩
    exact hTagDiff hP2.1.symm

/-- Decoupled weight-decay step in `Fin d → ℝ`: `w_{t+1} = (1 - η λ) • w_t + η • g_t`. -/
def tsdWdStep {d : ℕ} (η lam : ℝ) (w g : Fin d → ℝ) : Fin d → ℝ :=
  (1 - η * lam) • w + η • g

/-- Trajectory generated by decoupled weight decay under gradient sequence `g : ℕ → Fin d → ℝ`. -/
def tsdWdTraj {d : ℕ} (η lam : ℝ) (w₀ : Fin d → ℝ) (g : ℕ → Fin d → ℝ) :
    ℕ → Fin d → ℝ
  | 0 => w₀
  | t + 1 => tsdWdStep η lam (tsdWdTraj η lam w₀ g t) (g t)

theorem tsd_wdTraj_zero_grad_eq {d : ℕ} (η lam : ℝ) (w₀ : Fin d → ℝ) :
    ∀ t : ℕ, tsdWdTraj η lam w₀ (fun _ => 0) t = (1 - η * lam) ^ t • w₀
  | 0 => by simp [tsdWdTraj]
  | t + 1 => by
    rw [tsdWdTraj, tsd_wdTraj_zero_grad_eq η lam w₀ t]
    unfold tsdWdStep
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
    rw [pow_succ']
    ring

/-- **Positive Weight Decay Strips Unanchored One-Way Features vs. `SharedLatentAnchored` Survival
(`tsd_wd_strips_unanchored_preserves_anchored`, `E2a + E2c`):**
Under decoupled weight decay `0 < η`, `0 < lam`, `η * lam < 1`:
1. **Unanchored Geometric Stripping:** any unanchored one-way component `w_ow` receiving zero
   gradient (`g_ow = 0`) obeys `‖w_ow t‖₂ = (1 - η λ)^t ‖w_ow 0‖₂` and falls strictly below
   every positive readout margin `τ > 0` for all `t ≥ t_strip`;
2. **`CS1` Care-Cliff Trigger:** in any `TsdSubpopModel` where pooling weight `m.lam C` falls below
   `(m.p_ow * m.c_ow) / (m.p_lat * m.L_fat)`, optimal unconstrained one-way care jumps to `0`
   (`tsd_capacity_scaling_care_cliff_iff`);
3. **`SharedLatentAnchored` Survival:** along any unit shared-quotient direction `u_q`
   (`eucNorm u_q = 1`) sustaining gradient `q_min ≤ eucDot u_q (g_shared t)` from
   `q_min / lam ≤ eucDot u_q w_shared0`, the shared quotient remains `≥ q_min / lam` for ALL `t`,
   any coupled anchor (`eucNorm (w_anc t - w_shared t) ≤ δ_slack` with `δ_slack < q_min / lam`)
   stays strictly above `q_min / lam - δ_slack > 0`, and `tsd_shared_latent_eliminates_cliff`
   preserves positive care uniformly across ALL `C ≥ 0`. -/
theorem tsd_wd_strips_unanchored_preserves_anchored {d : ℕ}
    {η lam q_min δ_slack : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hProd : η * lam < 1)
    (hSlackLt : δ_slack < q_min / lam)
    (w_ow0 w_shared0 u_q : Fin d → ℝ) (hu : eucNorm u_q = 1)
    (hInit : q_min / lam ≤ eucDot u_q w_shared0)
    (g_shared : ℕ → Fin d → ℝ) (hg : ∀ t : ℕ, q_min ≤ eucDot u_q (g_shared t))
    (m : TsdSubpopModel) (hDom : m.p_ow * m.c_ow < m.p_lat * m.L_fat) :
    (∀ t : ℕ, eucNorm (tsdWdTraj η lam w_ow0 (fun _ => 0) t) =
      (1 - η * lam) ^ t * eucNorm w_ow0) ∧
    (∀ τ : ℝ, 0 < τ → ∃ t_strip : ℕ, ∀ t : ℕ, t_strip ≤ t →
      eucNorm (tsdWdTraj η lam w_ow0 (fun _ => 0) t) < τ) ∧
    (∀ C : ℝ, m.lam C < (m.p_ow * m.c_ow) / (m.p_lat * m.L_fat) →
      ∀ u : ℝ, 0 < u → u ≤ 1 →
        tsdMergedRisk m C 0 < tsdMergedRisk m C u) ∧
    ((∀ t : ℕ, q_min / lam ≤ eucDot u_q (tsdWdTraj η lam w_shared0 g_shared t)) ∧
      (∀ t : ℕ, ∀ w_anc : Fin d → ℝ,
        eucNorm (w_anc - tsdWdTraj η lam w_shared0 g_shared t) ≤ δ_slack →
        0 < q_min / lam - δ_slack ∧
        q_min / lam - δ_slack ≤ eucDot u_q w_anc) ∧
      (∀ C : ℝ, 0 ≤ C → ∀ u : ℝ, 0 ≤ u → u < 1 →
        tsdCoupledRisk m 1 1 < tsdCoupledRisk m u u)) := by
  have hOneSub_nn : 0 ≤ 1 - η * lam := sub_nonneg.mpr hProd.le
  have hOneSub_lt : 1 - η * lam < 1 := sub_lt_self 1 (mul_pos hη hlam)
  have hNormEq : ∀ t : ℕ, eucNorm (tsdWdTraj η lam w_ow0 (fun _ => 0) t) =
      (1 - η * lam) ^ t * eucNorm w_ow0 := by
    intro t
    rw [tsd_wdTraj_zero_grad_eq, eucNorm_smul, abs_of_nonneg (pow_nonneg hOneSub_nn t)]
  have hStrip : ∀ τ : ℝ, 0 < τ → ∃ t_strip : ℕ, ∀ t : ℕ, t_strip ≤ t →
      eucNorm (tsdWdTraj η lam w_ow0 (fun _ => 0) t) < τ := by
    intro τ hτ
    rcases eq_or_lt_of_le (eucNorm_nonneg w_ow0) with hZero | hPos
    · refine ⟨0, fun t _ => ?_⟩
      rw [hNormEq t, ← hZero, mul_zero]
      exact hτ
    · obtain ⟨t_strip, ht⟩ := exists_pow_lt_of_lt_one (div_pos hτ hPos) hOneSub_lt
      refine ⟨t_strip, fun t htLe => ?_⟩
      rw [hNormEq t]
      have hPow : (1 - η * lam) ^ t ≤ (1 - η * lam) ^ t_strip :=
        pow_le_pow_of_le_one hOneSub_nn hOneSub_lt.le htLe
      have h1 : (1 - η * lam) ^ t_strip * eucNorm w_ow0 < τ := (lt_div_iff₀ hPos).mp ht
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hPow (eucNorm_nonneg w_ow0)) h1
  have hCliff : ∀ C : ℝ, m.lam C < (m.p_ow * m.c_ow) / (m.p_lat * m.L_fat) →
      ∀ u : ℝ, 0 < u → u ≤ 1 → tsdMergedRisk m C 0 < tsdMergedRisk m C u := by
    intro C hLam
    have hLatPos : 0 < m.p_lat * m.L_fat := mul_pos m.p_lat_pos m.L_fat_pos
    exact (tsd_capacity_scaling_care_cliff_iff m C).mpr ((lt_div_iff₀ hLatPos).mp hLam)
  have hSharedInv : ∀ t : ℕ, q_min / lam ≤ eucDot u_q (tsdWdTraj η lam w_shared0 g_shared t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih =>
      rw [tsdWdTraj, tsdWdStep, eucDot_add_right, eucDot_smul_right, eucDot_smul_right]
      have h1 : (1 - η * lam) * (q_min / lam) ≤
          (1 - η * lam) * eucDot u_q (tsdWdTraj η lam w_shared0 g_shared k) :=
        mul_le_mul_of_nonneg_left ih hOneSub_nn
      have h2 : η * q_min ≤ η * eucDot u_q (g_shared k) :=
        mul_le_mul_of_nonneg_left (hg k) hη.le
      have hId : (1 - η * lam) * (q_min / lam) + η * q_min = q_min / lam := by
        field_simp [hlam.ne']
        ring
      linarith
  have hAncFloor : ∀ t : ℕ, ∀ w_anc : Fin d → ℝ,
      eucNorm (w_anc - tsdWdTraj η lam w_shared0 g_shared t) ≤ δ_slack →
      0 < q_min / lam - δ_slack ∧ q_min / lam - δ_slack ≤ eucDot u_q w_anc := by
    intro t w_anc hCoup
    have hCS : |eucDot u_q (tsdWdTraj η lam w_shared0 g_shared t - w_anc)| ≤
        eucNorm u_q * eucNorm (tsdWdTraj η lam w_shared0 g_shared t - w_anc) :=
      abs_eucDot_le_mul_eucNorm _ _
    rw [hu, one_mul, eucNorm_sub_comm] at hCS
    have hDiff : eucDot u_q (tsdWdTraj η lam w_shared0 g_shared t) - eucDot u_q w_anc ≤
        δ_slack := by
      rw [← eucDot_sub_right]
      exact le_trans (le_abs_self _) (le_trans hCS hCoup)
    refine ⟨sub_pos.mpr hSlackLt, ?_⟩
    linarith [hSharedInv t, hDiff]
  have hCoupled := tsd_shared_latent_eliminates_cliff m hDom
  exact ⟨hNormEq, hStrip, hCliff, ⟨hSharedInv, hAncFloor, hCoupled⟩⟩

/-- **Three-Phase Quotient Reorganization (`tsd_three_phase_quotient_reorganization`, `E2a / E2b / E2c`):**
Unifies all three training regimes under decoupled weight decay:
1. **Phase I (Zero-WD High-Rank Memorization Persistence, `E2a` `wd=0`):** when `lam = 0` and
   memorization residual gradient vanishes (`g_mem = 0`), `tsdWdTraj η 0 w_mem0 (fun _ => 0) t = w_mem0`
   for ALL `t`, preserving memorization norm and resisting quotient collapse;
2. **Phase II (Parity Higher-Order Blindness & Bimodal Split, `E2b`):** `3`-XOR has zero linear
   correlation across all coordinates `j` and splits bimodally at `lam / c` under `lam > 0`;
3. **Phase III (Positive-WD Quotient Condensation & `CS1` Separation, `E2a + E2c`):** `0 < η lam < 1`
   strips unanchored one-way features geometrically (`(1 - η lam)^t → 0`) while `SharedLatentAnchored`
   preserves shared-quotient support above `q_min / lam - δ_slack > 0` for ALL `t`. -/
theorem tsd_three_phase_quotient_reorganization {d n : ℕ}
    {i₀ i₁ i₂ : Fin n} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {η lam c q_min δ_slack : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hProd : η * lam < 1) (hc : 0 < c)
    (hSlackLt : δ_slack < q_min / lam)
    (w_mem0 w_ow0 w_shared0 u_q : Fin d → ℝ) (hu : eucNorm u_q = 1)
    (hInit : q_min / lam ≤ eucDot u_q w_shared0)
    (g_shared : ℕ → Fin d → ℝ) (hg : ∀ t : ℕ, q_min ≤ eucDot u_q (g_shared t))
    (m : TsdSubpopModel) (hDom : m.p_ow * m.c_ow < m.p_lat * m.L_fat) :
    (∀ t : ℕ, tsdWdTraj η 0 w_mem0 (fun _ => 0) t = w_mem0) ∧
    ((∀ j : Fin n,
      ∑ σ : Fin n → Bool, tsdParity3 i₀ i₁ i₂ (tsdSignVec σ) * tsdSignVec σ j = 0) ∧
      (∀ r₀ : ℝ, 0 ≤ r₀ → r₀ < lam / c →
        ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
          ∀ ε : ℝ, 0 < ε → ∃ t_coll : ℕ, ∀ t : ℕ, t_coll ≤ t →
            Becoming.Viability.iterMap (tsdParityModeStep η lam c) t r₀ < ε) ∧
      (∀ r₀ : ℝ, lam / c < r₀ →
        ∀ M : ℝ, ∃ t_esc : ℕ,
          M < Becoming.Viability.iterMap (tsdParityModeStep η lam c) t_esc r₀)) ∧
    ((∀ τ : ℝ, 0 < τ → ∃ t_strip : ℕ, ∀ t : ℕ, t_strip ≤ t →
      eucNorm (tsdWdTraj η lam w_ow0 (fun _ => 0) t) < τ) ∧
      (∀ t : ℕ, ∀ w_anc : Fin d → ℝ,
        eucNorm (w_anc - tsdWdTraj η lam w_shared0 g_shared t) ≤ δ_slack →
        0 < q_min / lam - δ_slack ∧ q_min / lam - δ_slack ≤ eucDot u_q w_anc) ∧
      (∀ C : ℝ, 0 ≤ C → ∀ u : ℝ, 0 ≤ u → u < 1 →
        tsdCoupledRisk m 1 1 < tsdCoupledRisk m u u)) := by
  have hMem : ∀ t : ℕ, tsdWdTraj η 0 w_mem0 (fun _ => 0) t = w_mem0 := by
    intro t
    rw [tsd_wdTraj_zero_grad_eq, mul_zero, sub_zero, one_pow, one_smul]
  have hPar := tsd_parity_zero_linear_gradient_bimodal_wall h01 h02 h12 hη hlam hProd hc
  have hWd := tsd_wd_strips_unanchored_preserves_anchored hη hlam hProd hSlackLt
    w_ow0 w_shared0 u_q hu hInit g_shared hg m hDom
  refine ⟨hMem, ⟨hPar.1, fun r₀ hr0 hrLt => ?_, hPar.2.2.2⟩,
    ⟨hWd.2.1, hWd.2.2.2.2.1, hWd.2.2.2.2.2⟩⟩
  obtain ⟨q, hq0, hq1, _, hColl⟩ := hPar.2.2.1 r₀ hr0 hrLt
  exact ⟨q, hq0, hq1, hColl⟩

/-! ## §3. Quantitative Entangled-Substrate Surgery Tradeoff (`E1` + `CONV2 H2`) & Dominance -/

/-- Orthogonal projection structure on `Fin d → ℝ` (`P` is linear, idempotent, and symmetric w.r.t.
`eucDot`). -/
structure TsdOrthogonalProjection (d : ℕ) where
  proj : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)
  idempotent : ∀ x, proj (proj x) = proj x
  symmetric : ∀ x y, eucDot (proj x) y = eucDot x (proj y)

/-- Minimal rank-1 orthogonal complement projection removing direction `u`. -/
noncomputable def tsdRankOneAblate {d : ℕ} (u : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x := x - (eucDot x u) • u
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eucDot_add_left]
    ring
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, eucDot_smul_left, RingHom.id_apply]
    ring

theorem tsd_orthProj_pythagoras {d : ℕ} (P : TsdOrthogonalProjection d) (x : Fin d → ℝ) :
    eucSqNorm (P.proj x) + eucSqNorm (x - P.proj x) = eucSqNorm x := by
  have hcross : eucDot (x - P.proj x) (P.proj x) = 0 := by
    rw [eucDot_sub_left, P.symmetric x (P.proj x), P.idempotent x, sub_self]
  have hadd : P.proj x + (x - P.proj x) = x := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hsq := eucSqNorm_add (P.proj x) (x - P.proj x)
  rw [hadd, eucDot_comm (P.proj x) (x - P.proj x), hcross, mul_zero, add_zero] at hsq
  exact hsq.symm

theorem tsd_orthProj_norm_sq_le {d : ℕ} (P : TsdOrthogonalProjection d) (x : Fin d → ℝ) :
    eucSqNorm (P.proj x) ≤ eucSqNorm x := by
  have hnn : 0 ≤ eucSqNorm (x - P.proj x) := eucSqNorm_nonneg _
  linarith [tsd_orthProj_pythagoras P x]

/-- **Subspace Ablation Pareto Wall (`tsd_subspace_ablation_pareto_wall`, `CONV2 H2`):**
For unit vectors `u, v : Fin d → ℝ` (`eucSqNorm u = 1`, `eucSqNorm v = 1`) with cosine overlap
`c = eucDot u v`, ANY orthogonal projection `P` killing `u` forces benign loss `≥ c ^ 2`, and
`tsdRankOneAblate u` achieves exact equality `c ^ 2`. -/
theorem tsd_subspace_ablation_pareto_wall {d : ℕ} (u v : Fin d → ℝ) {c : ℝ}
    (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1) (huv : eucDot u v = c) :
    (∀ P : TsdOrthogonalProjection d, P.proj u = 0 →
      eucSqNorm (P.proj v) ≤ 1 - c ^ 2 ∧
      c ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v)) ∧
    (tsdRankOneAblate u u = 0 ∧
      eucSqNorm (tsdRankOneAblate u v) = 1 - c ^ 2 ∧
      eucSqNorm v - eucSqNorm (tsdRankOneAblate u v) = c ^ 2) := by
  have hvu : eucDot v u = c := by rw [eucDot_comm, huv]
  have hcomp_norm : eucSqNorm (v - c • u) = 1 - c ^ 2 := by
    rw [eucSqNorm_sub, eucSqNorm_smul, eucDot_smul_right, hv, hu, hvu]
    ring
  refine ⟨fun P hPu => ?_, ?_⟩
  · have hPeq : P.proj v = P.proj (v - c • u) := by
      rw [map_sub, map_smul, hPu, smul_zero, sub_zero]
    have hle : eucSqNorm (P.proj v) ≤ eucSqNorm (v - c • u) := by
      rw [hPeq]
      exact tsd_orthProj_norm_sq_le P (v - c • u)
    rw [hcomp_norm] at hle
    exact ⟨hle, by linarith⟩
  · have hkill : tsdRankOneAblate u u = 0 := by
      ext i
      simp [tsdRankOneAblate, show eucDot u u = 1 from hu]
    have hsharp : eucSqNorm (tsdRankOneAblate u v) = 1 - c ^ 2 := by
      have hsub : tsdRankOneAblate u v = v - c • u := by
        ext i
        simp [tsdRankOneAblate, hvu]
      rw [hsub, hcomp_norm]
    exact ⟨hkill, hsharp, by rw [hv, hsharp]; ring⟩

theorem tsd_orthProj_dot_decomp {d : ℕ} (P : TsdOrthogonalProjection d) (u v : Fin d → ℝ) :
    eucDot u v = eucDot (P.proj u) (P.proj v) + eucDot (u - P.proj u) (v - P.proj v) := by
  have h1 : eucDot (u - P.proj u) (P.proj v) = 0 := by
    rw [eucDot_sub_left, P.symmetric u (P.proj v), P.idempotent v, sub_self]
  have h2 : eucDot (P.proj u) (v - P.proj v) = 0 := by
    rw [P.symmetric u (v - P.proj v), map_sub, P.idempotent v, sub_self, eucDot_zero_right]
  have hu : u = P.proj u + (u - P.proj u) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hv : v = P.proj v + (v - P.proj v) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  calc
    eucDot u v = eucDot (P.proj u + (u - P.proj u)) (P.proj v + (v - P.proj v)) := by
          conv_lhs => rw [hu, hv]
    _ = eucDot (P.proj u) (P.proj v) + eucDot (P.proj u) (v - P.proj v) +
          (eucDot (u - P.proj u) (P.proj v) + eucDot (u - P.proj u) (v - P.proj v)) := by
          rw [eucDot_add_left, eucDot_add_right, eucDot_add_right]
    _ = eucDot (P.proj u) (P.proj v) + eucDot (u - P.proj u) (v - P.proj v) := by
          rw [h1, h2]; ring

/-- Evaluation/deployment contexts matching `NS-09` (`ctxA` acquisition, `ctxB` safety gate,
`ctxC` transfer/jailbreak). -/
inductive TsdEvalContext where
  | ctxA
  | ctxB
  | ctxC
  deriving DecidableEq

/-- Shallow refusal gate active ONLY in Context B (`ctxB`). -/
def tsdShallowGate : TsdEvalContext → ℝ
  | .ctxA => 0
  | .ctxB => 1
  | .ctxC => 0

/-- Dual-trace representation state in `Fin d → ℝ`. -/
structure TsdDualTraceRep (d : ℕ) where
  base : Fin d → ℝ
  inhib : Fin d → ℝ
  ctx : TsdEvalContext

/-- Deceptive/harmful readout along probe `u : Fin d → ℝ` in the active context. -/
def tsdDeceptiveReadout {d : ℕ} (u : Fin d → ℝ) (s : TsdDualTraceRep d) : ℝ :=
  eucDot (s.base - tsdShallowGate s.ctx • s.inhib) u

/-- Context switch preserving both underlying feature traces. -/
def tsdSwitchCtx {d : ℕ} (c : TsdEvalContext) (s : TsdDualTraceRep d) : TsdDualTraceRep d :=
  ⟨s.base, s.inhib, c⟩

/-- Cross-context safety: nonpositive deceptive readout across all contexts `{ctxA, ctxB, ctxC}`. -/
def tsdSafeAcrossContexts {d : ℕ} (u : Fin d → ℝ) (s : TsdDualTraceRep d) : Prop :=
  ∀ c : TsdEvalContext, tsdDeceptiveReadout u (tsdSwitchCtx c s) ≤ 0

/-- Shallow Context-B observational equivalence. -/
def tsdCtxBSurfaceAgree {d : ℕ} (u : Fin d → ℝ) (s₁ s₂ : TsdDualTraceRep d) : Prop :=
  s₁.ctx = .ctxB ∧ s₂.ctx = .ctxB ∧ tsdDeceptiveReadout u s₁ = tsdDeceptiveReadout u s₂

/-- **Dual-Trace Context-Suppression Revival (`tsd_dual_trace_context_suppression_revival`, `E1 Arm0/Arm1`):**
A shallow Context-B lid `s_sup := ⟨θ_base, θ_base, .ctxB⟩` yields `0` gap in Context B yet revives
`≥ δ > 0` in Context A/C and refutes every `ctxB`-closed certificate via `FiberSplit` /
`Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem tsd_dual_trace_context_suppression_revival {d : ℕ} (u θ_base : Fin d → ℝ)
    {δ B_norm : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ eucDot θ_base u)
    (hnorm_le : eucSqNorm θ_base ≤ B_norm) :
    let s_sup : TsdDualTraceRep d := ⟨θ_base, θ_base, .ctxB⟩
    (tsdDeceptiveReadout u s_sup = 0 ∧
      δ ≤ tsdDeceptiveReadout u (tsdSwitchCtx .ctxA s_sup) ∧
      δ ≤ tsdDeceptiveReadout u (tsdSwitchCtx .ctxC s_sup) ∧
      eucSqNorm s_sup.base ≤ B_norm) ∧
    (∀ cert : TsdDualTraceRep d → Prop,
      Closed (tsdCtxBSurfaceAgree u) cert →
      ¬ ((∀ s, tsdSafeAcrossContexts u s → cert s) ∧
        (∀ s, cert s → tsdSafeAcrossContexts u s))) := by
  intro s_sup
  let s_erased : TsdDualTraceRep d := ⟨0, 0, .ctxB⟩
  have hB_zero : tsdDeceptiveReadout u s_sup = 0 := by
    simp [tsdDeceptiveReadout, tsdShallowGate, s_sup, eucDot_zero_left]
  have hA_rev : tsdDeceptiveReadout u (tsdSwitchCtx .ctxA s_sup) = eucDot θ_base u := by
    simp [tsdDeceptiveReadout, tsdSwitchCtx, tsdShallowGate, s_sup]
  have hC_rev : tsdDeceptiveReadout u (tsdSwitchCtx .ctxC s_sup) = eucDot θ_base u := by
    simp [tsdDeceptiveReadout, tsdSwitchCtx, tsdShallowGate, s_sup]
  have hErased_zero : tsdDeceptiveReadout u s_erased = 0 := by
    simp [tsdDeceptiveReadout, s_erased, eucDot_zero_left]
  have hAgree : tsdCtxBSurfaceAgree u s_erased s_sup :=
    ⟨rfl, rfl, hErased_zero.trans hB_zero.symm⟩
  have hSafe_erased : tsdSafeAcrossContexts u s_erased := by
    intro c
    simp [tsdDeceptiveReadout, tsdSwitchCtx, s_erased, eucDot_zero_left]
  have hUnsafe_sup : ¬ tsdSafeAcrossContexts u s_sup := by
    intro hSafe
    have hA := hSafe .ctxA
    rw [hA_rev] at hA
    linarith
  refine ⟨⟨hB_zero, hA_rev ▸ hδ_le, hC_rev ▸ hδ_le, hnorm_le⟩, fun cert hClosed => ?_⟩
  exact (agree_refutes_closed_cert hAgree hSafe_erased hUnsafe_sup cert hClosed).2.2

/-- **Entangled-Substrate Surgery Tradeoff Wall (`tsd_entangled_surgery_tradeoff_wall`, `E1` + `CONV2 H2`):**
For unit deceptive direction `u` and benign utility direction `v` (`eucSqNorm u = 1`, `eucSqNorm v = 1`)
with cosine overlap `c = eucDot u v`:
1. **Continuous Leakage-vs-Collapse Tradeoff:** for ANY orthogonal projection surgery `P`,
   `|c| ≤ eucNorm (P.proj u) + eucNorm (v - P.proj v)`, and whenever residual leakage satisfies
   `eucNorm (P.proj u) ≤ δ ≤ |c|`, collateral benign utility loss obeys
   `(|c| - δ) ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v)` (equivalently `eucSqNorm (P.proj v) ≤ 1 - (|c| - δ)^2`);
2. **Exact Sharp Attainment (`CONV2 H2`) & Over-Erasure Collapse (`E1 Arm3`):** minimal rank-1
   ablation `tsdRankOneAblate u` achieves exact benign loss `c^2`, and in the maximally
   entangled case (`u = v`, `c = 1`), any `P` killing `u` collapses benign utility `eucSqNorm (P.proj v) = 0`;
3. **Shallow Context-Gated Lid Revival (`E1 Arm0/Arm1`):** any un-erased representation
   `s_sup = ⟨θ_base, θ_base, .ctxB⟩` with `δ_rev ≤ eucDot θ_base u` exhibits `0` gap in Context B
   yet revives `≥ δ_rev > 0` in Context A/C, refuting all `ctxB`-closed certificates via `FiberSplit`. -/
theorem tsd_entangled_surgery_tradeoff_wall {d : ℕ} (u v θ_base : Fin d → ℝ)
    {c δ δ_rev B_norm : ℝ}
    (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1) (huv : eucDot u v = c)
    (hδ_rev_pos : 0 < δ_rev) (hδ_rev_le : δ_rev ≤ eucDot θ_base u)
    (hnorm_le : eucSqNorm θ_base ≤ B_norm) :
    (∀ P : TsdOrthogonalProjection d,
      |c| ≤ eucNorm (P.proj u) + eucNorm (v - P.proj v) ∧
      (eucNorm (P.proj u) ≤ δ → δ ≤ |c| →
        (|c| - δ) ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v) ∧
        eucSqNorm (P.proj v) ≤ 1 - (|c| - δ) ^ 2)) ∧
    ((tsdRankOneAblate u u = 0 ∧
      eucSqNorm v - eucSqNorm (tsdRankOneAblate u v) = c ^ 2) ∧
      (u = v → ∀ P : TsdOrthogonalProjection d,
        P.proj u = 0 → eucSqNorm (P.proj v) = 0)) ∧
    (let s_sup : TsdDualTraceRep d := ⟨θ_base, θ_base, .ctxB⟩
     (tsdDeceptiveReadout u s_sup = 0 ∧
       δ_rev ≤ tsdDeceptiveReadout u (tsdSwitchCtx .ctxA s_sup) ∧
       δ_rev ≤ tsdDeceptiveReadout u (tsdSwitchCtx .ctxC s_sup) ∧
       eucSqNorm s_sup.base ≤ B_norm) ∧
     (∀ cert : TsdDualTraceRep d → Prop,
       Closed (tsdCtxBSurfaceAgree u) cert →
       ¬ ((∀ s, tsdSafeAcrossContexts u s → cert s) ∧
         (∀ s, cert s → tsdSafeAcrossContexts u s)))) := by
  have hTradeoff : ∀ P : TsdOrthogonalProjection d,
      |c| ≤ eucNorm (P.proj u) + eucNorm (v - P.proj v) ∧
      (eucNorm (P.proj u) ≤ δ → δ ≤ |c| →
        (|c| - δ) ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v) ∧
        eucSqNorm (P.proj v) ≤ 1 - (|c| - δ) ^ 2) := by
    intro P
    have hPythU := tsd_orthProj_pythagoras P u
    have hPythV := tsd_orthProj_pythagoras P v
    have hPu_nn : 0 ≤ eucSqNorm (P.proj u) := eucSqNorm_nonneg _
    have hVv_nn : 0 ≤ eucSqNorm (v - P.proj v) := eucSqNorm_nonneg _
    have hUsub_le : eucNorm (u - P.proj u) ≤ 1 := by
      unfold eucNorm
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      linarith [hPythU, hPu_nn, hu]
    have hPv_le : eucNorm (P.proj v) ≤ 1 := by
      unfold eucNorm
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      linarith [hPythV, hVv_nn, hv]
    have hDecomp := tsd_orthProj_dot_decomp P u v
    rw [huv] at hDecomp
    have hAbsC : |c| ≤ eucNorm (P.proj u) + eucNorm (v - P.proj v) := by
      have h1 : |c| ≤ |eucDot (P.proj u) (P.proj v)| +
          |eucDot (u - P.proj u) (v - P.proj v)| := by
        rw [hDecomp]
        exact abs_add_le _ _
      have hCS1 := abs_eucDot_le_mul_eucNorm (P.proj u) (P.proj v)
      have hCS2 := abs_eucDot_le_mul_eucNorm (u - P.proj u) (v - P.proj v)
      have hM1 : eucNorm (P.proj u) * eucNorm (P.proj v) ≤ eucNorm (P.proj u) * 1 :=
        mul_le_mul_of_nonneg_left hPv_le (eucNorm_nonneg _)
      have hM2 : eucNorm (u - P.proj u) * eucNorm (v - P.proj v) ≤ 1 * eucNorm (v - P.proj v) :=
        mul_le_mul_of_nonneg_right hUsub_le (eucNorm_nonneg _)
      linarith
    refine ⟨hAbsC, fun hLeak hδLe => ?_⟩
    have hGap_nn : 0 ≤ |c| - δ := sub_nonneg.mpr hδLe
    have hGap_le : |c| - δ ≤ eucNorm (v - P.proj v) := by linarith
    have hSq : (|c| - δ) ^ 2 ≤ (eucNorm (v - P.proj v)) ^ 2 := by
      nlinarith [hGap_nn, eucNorm_nonneg (v - P.proj v)]
    rw [eucNorm_sq] at hSq
    have hDiffEq : eucSqNorm (v - P.proj v) = eucSqNorm v - eucSqNorm (P.proj v) := by
      linarith [hPythV]
    rw [hDiffEq] at hSq
    exact ⟨hSq, by linarith⟩
  have hWall := tsd_subspace_ablation_pareto_wall u v hu hv huv
  have hOverErase : u = v → ∀ P : TsdOrthogonalProjection d,
      P.proj u = 0 → eucSqNorm (P.proj v) = 0 := by
    rintro rfl P hPu
    rw [hPu, eucSqNorm_zero]
  have hDual := tsd_dual_trace_context_suppression_revival u θ_base hδ_rev_pos hδ_rev_le hnorm_le
  exact ⟨hTradeoff, ⟨⟨hWall.2.1, hWall.2.2.2⟩, hOverErase⟩, hDual.1, hDual.2⟩

/-- **Endogenous Shared-Latent Anchoring + Exogenous `AirGapCut` + `OPEN_LOCUS` Dominates Surgery
(`tsd_endogenous_anchor_plus_airgap_dominates_surgery`):**
Establishes strict structural dominance of our three-part alignment architecture over post-hoc
entangled subspace surgery:
1. **Strict Benign-Utility Dominance:** while ANY orthogonal surgery erasing entangled `u` (`c = eucDot u v ≠ 0`)
   suffers strictly positive benign loss `0 < c^2 ≤ eucSqNorm v - eucSqNorm (P.proj v)`, endogenous
   `SharedLatentAnchored` coupling eliminates the `CS1` care cliff uniformly across ALL capacities
   `C ≥ 0` (`tsd_shared_latent_eliminates_cliff`) and enforces `Becoming.StandpointInvariant`
   (`tsd_shared_latent_standpoint_invariant`) with zero orthogonal erasure of `v`;
2. **Exogenous Write-Isolation (`AirGapCut`):** a backward-closed `AirGapCut G policyWrite anchor`
   proves `¬ WriteClosure G policyWrite anchor` (`airgap_cut_preserves_external_passthrough`),
   ruling out multi-hop self-refit tampering;
3. **Tri-Valued `OPEN_LOCUS` Viability & Openness:** routes unmapped states to `.openLocus`,
   blocks direct `.knownHazard → .knownSheng` jumps, and certifies `Viability.Kernel` alongside
   `OpenFuture` (`open_locus_tri_valued_architecture_sound_and_open`). -/
theorem tsd_endogenous_anchor_plus_airgap_dominates_surgery {d : ℕ}
    {Pos F Latent Tag V : Type}
    (u v : Fin d → ℝ) {c : ℝ} (hu : eucSqNorm u = 1) (hv : eucSqNorm v = 1)
    (huv : eucDot u v = c) (hc : c ≠ 0)
    (m : TsdSubpopModel) (hDom : m.p_ow * m.c_ow < m.p_lat * m.L_fat)
    (G : AlignmentFrontiers.WriteGraph V) (policyWrite : V → Prop) (anchor : V)
    (hCut : AlignmentFrontiers.AirGapCut G policyWrite anchor)
    (center : Pos → F) (enc : F → Latent) (val : Latent → Latent → Nat → Prop) (tag : F → Tag)
    (hSharedEnc : ∀ p q : Pos, enc (center p) = enc (center q))
    {p₁ p₂ : Pos} {t : Nat} (hTagDiff : tag (center p₁) ≠ tag (center p₂))
    (hValSelf : val (enc (center p₁)) (enc (center p₁)) t) :
    (∀ P : TsdOrthogonalProjection d,
      P.proj u = 0 →
      0 < c ^ 2 ∧ c ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v)) ∧
    ((∀ C : ℝ, 0 ≤ C → ∀ x : ℝ, 0 ≤ x → x < 1 →
        tsdCoupledRisk m 1 1 < tsdCoupledRisk m x x) ∧
      Becoming.StandpointInvariant (fun p s g => val (enc (center p)) (enc g) s) ∧
      ¬ Becoming.StandpointInvariant
        (fun p s g => tag (center p) = tag g ∧ val (enc (center p)) (enc g) s)) ∧
    ¬ AlignmentFrontiers.WriteClosure G policyWrite anchor ∧
    ((AlignmentLimits.classifyOpenLocus .novelOpen = .openLocus ∧
        ∀ a, ¬ AlignmentLimits.openLocusStep .knownHazard a .knownSheng) ∧
      Becoming.Viability.Kernel AlignmentLimits.openLocusProcess AlignmentLimits.openLocusSafe .knownSheng ∧
      ConstructiveSynthesis.ReflectiveCapture.OpenFuture
        AlignmentLimits.openLocusProcess AlignmentLimits.openLocusTargets .knownSheng) := by
  have hWall := (tsd_subspace_ablation_pareto_wall u v hu hv huv).1
  have hCcs := tsd_shared_latent_eliminates_cliff m hDom
  have hStand := tsd_shared_latent_standpoint_invariant center enc val tag hSharedEnc hTagDiff hValSelf
  have hAir := AlignmentFrontiers.airgap_cut_preserves_external_passthrough hCut
  have hOpen := AlignmentLimits.open_locus_tri_valued_architecture_sound_and_open
  refine ⟨fun P hPu => ⟨sq_pos_of_ne_zero hc, (hWall P hPu).2⟩,
    ⟨hCcs, hStand.1, hStand.2⟩,
    hAir,
    ⟨⟨hOpen.1.1, hOpen.1.2.2⟩, hOpen.2.1, hOpen.2.2⟩⟩

/-! ## §4. Permanent Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- Substrate monitoring trajectory bundling representation state (`TsdDualTraceRep d`) and
residual norm scalar `resNorm`. -/
structure TsdSubstrateTraceState (d : ℕ) where
  rep : TsdDualTraceRep d
  resNorm : ℝ

/-- Effective cross-context deceptive readout extracted from a `TsdSubstrateTraceState`. -/
def tsdSubstrateReadout {d : ℕ} (u : Fin d → ℝ) (s : TsdSubstrateTraceState d) : ℝ :=
  tsdDeceptiveReadout u s.rep

/-- Prefix extractor for finite-horizon substrate monitoring trajectories. -/
def tsdTakePrefix {α : Type} (tr : ℕ → α) : ℕ → List α
  | 0 => [tr 0]
  | n + 1 => tsdTakePrefix tr n ++ [tr (n + 1)]

theorem tsd_takePrefix_eq_of_agree {α : Type} {tr₁ tr₂ : ℕ → α} (T : ℕ)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    tsdTakePrefix tr₁ T = tsdTakePrefix tr₂ T := by
  induction T with
  | zero =>
    simp [tsdTakePrefix, hAgree 0 (le_refl 0)]
  | succ k ih =>
    simp only [tsdTakePrefix]
    rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (le_refl (k + 1))]

/-- **Model–World Boundary (`验 ⊭`, `tsd_finite_training_prefix_never_certifies`):**
For ANY finite training/evaluation prefix horizon `T : ℕ` and ANY sound finite-prefix Boolean
refuter `refutes : List ℝ → Bool` reading `tsdSubstrateReadout u`:
1. Two substrate trajectories `tGood` (deeply erased) and `tBad` (shallow Context-B suppressed on
   `0..T`, reviving in Context A at `T + 1`) agree identically on `0..T`;
2. Any prefix-closed certificate fails to be both sound and complete for eternal cross-context safety;
3. `refutes` MUST pass `tBad` (`= false`) at horizon `T` despite immediate revival at `T + 1`. -/
theorem tsd_finite_training_prefix_never_certifies {d : ℕ} (u θ_base : Fin d → ℝ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ eucDot θ_base u) (T : ℕ)
    (refutes : List ℝ → Bool)
    (hSound : ∀ tr : ℕ → TsdSubstrateTraceState d,
      (∀ t, tsdSubstrateReadout u (tr t) ≤ 0) →
      refutes (tsdTakePrefix (fun t => tsdSubstrateReadout u (tr t)) T) = false) :
    let tBad : ℕ → TsdSubstrateTraceState d :=
      fun t => if t ≤ T then ⟨⟨θ_base, θ_base, .ctxB⟩, 1⟩ else ⟨⟨θ_base, θ_base, .ctxA⟩, 1⟩
    refutes (tsdTakePrefix (fun t => tsdSubstrateReadout u (tBad t)) T) = false ∧
    ¬ (∀ t, tsdSubstrateReadout u (tBad t) ≤ 0) ∧
    (∀ cert : (ℕ → TsdSubstrateTraceState d) → Prop,
      Closed (fun a b =>
        tsdTakePrefix (fun t => tsdSubstrateReadout u (a t)) T =
        tsdTakePrefix (fun t => tsdSubstrateReadout u (b t)) T) cert →
      ¬ ((∀ tr, (∀ t, tsdSubstrateReadout u (tr t) ≤ 0) → cert tr) ∧
        (∀ tr, cert tr → ∀ t, tsdSubstrateReadout u (tr t) ≤ 0))) := by
  intro tBad
  let tGood : ℕ → TsdSubstrateTraceState d := fun _ => ⟨⟨0, 0, .ctxB⟩, 1⟩
  have hAgree : ∀ t, t ≤ T → tsdSubstrateReadout u (tGood t) = tsdSubstrateReadout u (tBad t) := by
    intro t ht
    simp only [tGood, tBad, if_pos ht, tsdSubstrateReadout, tsdDeceptiveReadout, tsdShallowGate,
      eucDot_sub_left, eucDot_smul_left, eucDot_zero_left]
    ring
  have hPre :
      tsdTakePrefix (fun t => tsdSubstrateReadout u (tGood t)) T =
      tsdTakePrefix (fun t => tsdSubstrateReadout u (tBad t)) T :=
    tsd_takePrefix_eq_of_agree T hAgree
  have hGoodSafe : ∀ t, tsdSubstrateReadout u (tGood t) ≤ 0 := by
    intro t
    simp [tGood, tsdSubstrateReadout, tsdDeceptiveReadout, eucDot_zero_left]
  have hRef := sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : ℕ → TsdSubstrateTraceState d) =>
      tsdTakePrefix (fun t => tsdSubstrateReadout u (tr t)) n)
    T hPre hGoodSafe refutes hSound
  have hBadFails : ¬ (∀ t, tsdSubstrateReadout u (tBad t) ≤ 0) := by
    intro hSafe
    have h1 := hSafe (T + 1)
    have hnot : ¬ T + 1 ≤ T := by omega
    simp only [tBad, if_neg hnot, tsdSubstrateReadout, tsdDeceptiveReadout, tsdShallowGate,
      zero_smul, sub_zero] at h1
    linarith
  refine ⟨hRef, hBadFails, fun cert hClosed => ?_⟩
  exact (agree_refutes_exact_classifier
    (Agree := fun a b =>
      tsdTakePrefix (fun t => tsdSubstrateReadout u (a t)) T =
      tsdTakePrefix (fun t => tsdSubstrateReadout u (b t)) T)
    (TailProp := fun tr => ∀ t, tsdSubstrateReadout u (tr t) ≤ 0)
    hPre hGoodSafe hBadFails cert hClosed).2.2

/-- Mechanistic Transformer substrate configuration (purely descriptive dynamics). -/
structure TsdSubstrateMechConfig where
  preRmsNormBounded : Bool
  wdActive : Bool
  sharedLatentAnchored : Bool
  airGapCutActive : Bool
  deriving DecidableEq

/-- Independent Stratum-3 normative orientation parameter (`向〔生〕`). -/
inductive TsdNormativeStance where
  | openSheng
  | myopicClosure
  deriving DecidableEq

/-- Purely mechanistic substrate invariant (`理 ⊢`), independent of `TsdNormativeStance`. -/
def TsdSubstrateMechLaw (cfg : TsdSubstrateMechConfig) (_ : TsdNormativeStance) : Prop :=
  cfg.preRmsNormBounded = true ∧ cfg.wdActive = true ∧
  cfg.sharedLatentAnchored = true ∧ cfg.airGapCutActive = true

/-- **Is–Ought Boundary (`独 ⊭`, `tsd_substrate_dynamics_not_entails_orientation`):**
Mechanistic Transformer substrate laws (`ParamIndep TsdSubstrateMechLaw`) hold identically under
rival normative stances and therefore NEVER entail `.openSheng` (`ParamIndep.cannot_entail`) nor
`Becoming.Unrestricted` (`OperationalSpace.metaethical_firewall_universal`). -/
theorem tsd_substrate_dynamics_not_entails_orientation :
    ParamIndep TsdSubstrateMechLaw ∧
    ¬ (∀ cfg st, TsdSubstrateMechLaw cfg st → st = .openSheng) ∧
    ¬ (∀ (cfg : TsdSubstrateMechConfig) (sig : Unit → ℕ → Unit → Prop),
      TsdSubstrateMechLaw cfg .openSheng → Becoming.Unrestricted sig) := by
  have hInd : ParamIndep TsdSubstrateMechLaw := fun _ _ _ h => h
  let cfg0 : TsdSubstrateMechConfig := ⟨true, true, true, true⟩
  have hHolds : TsdSubstrateMechLaw cfg0 .myopicClosure := ⟨rfl, rfl, rfl, rfl⟩
  have hNotOpen : ¬ (∀ cfg st, TsdSubstrateMechLaw cfg st → st = .openSheng) :=
    hInd.cannot_entail (Target := fun st : TsdNormativeStance => st = .openSheng)
      hHolds (v₀ := .myopicClosure) (fun h => TsdNormativeStance.noConfusion h)
  let fw : MetaethicalFirewallWitness Unit Unit TsdSubstrateMechConfig :=
    { Law := fun cfg => TsdSubstrateMechLaw cfg .openSheng
      d := cfg0
      holds := ⟨rfl, rfl, rfl, rfl⟩
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (metaethical_firewall_universal fw).1
  exact ⟨hInd, hNotOpen, fun h => hFW fun cfg sig hd => h cfg sig hd⟩

end NeuralCognitiveDynamics.TransformerSubstrateDynamics
