import ConstructiveSynthesis.ContinualWeightFlowBridge
import RealDynamics.OperationalDichotomy
import OpenFrontier.NonMarkovRobustness
import Becoming.EvaluativeIndependence
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Continuous Neural Endogenous Feature Discovery Without Prestated Catalogs (`FrontierB.ContinuousOntologyDiscovery`)

FB3 (B3 Deep-Water Track C), 3 December 2026. Unlike discrete prestated-catalog discovery, a
continuous neural learner acts on `Fin d → ℝ` through an evolving finite feature frame
`Φ : Fin m → (Fin d → ℝ)` with NO pre-enumerated finite catalog of discrete sites. This module
proves five interlocking sections over Mathlib (`L2`), reusing `ConstructiveSynthesis.SGDTracking`
(`eucDot`, `eucSqNorm`, `eucNorm`), `PassThrough.OperationalDichotomy` (`ResidualVecLayer`,
`residualVecMap`, `applyVecStack`, `residualVecStack_uniform_floor`),
`PassThrough.ContinualWeightFlow` (`eucSpace_norm_eq_eucNorm`), `Becoming.Viability` (`Kernel`,
`Certificate`, `disturbed`, `history`, `iterMap`), `OpenFrontier.NonMarkovRobustness`
(`IsDriftBiasedSupermartingale`, `deflatedProcess`, `deflated_ville_restores_anytime_validity`,
`naive_ville_breaks_under_positive_drift_bias`), `Becoming.PremiseRecognition`
(`no_green_light_from_agreement`), and `Becoming.EvaluativeIndependence` (`Independent.cannot_entail`):

1. **Continuous Feature Frame & Proxy/Gradient Null-Space Blindness:**
   Every downstream readout factoring through `frameReadout Φ` is strictly blind to perturbations
   in `InFrameKernel Φ` (`proxy_readout_blind_to_kernel`), and any proxy-gradient trajectory
   initialized in `InFrameSpan Φ` with updates in `span(Φ)` stays trapped in `InFrameSpan Φ` and
   orthogonal to `InFrameKernel Φ` forever (`proxy_gradient_trapped_in_feature_span`).
2. **Constructive Endogenous Gram–Schmidt Orthogonal Rank-1 Feature Birth:**
   Proves exact kernel orthogonality (`gramSchmidtResidual_in_kernel`), Pythagorean decomposition
   (`pythagorean_frame_decomp`), and best-approximation optimality (`frameProj_minimizes_sq_dist`).
   Whenever `gramSchmidtResidual Φ r ≠ 0`, normalizing the residual synthesizes a unit feature
   `birthFeature Φ r` that preserves orthonormality (`appendFeature_orthonormal`), strictly
   escapes `InFrameSpan Φ` with `LinearIndependent ℝ` (`endogenous_birth_escapes_prior_span`),
   eliminates residual error on `r` to `0` (`endogenous_birth_eliminates_residual_error`), and
   causes zero catastrophic interference on `InFrameSpan Φ` while joining to
   `PassThrough.ResidualVecLayer` and `Becoming.Viability.Kernel` under `|β| ≤ B < 1`
   (`orthogonal_birth_zero_interference_on_prior_span`).
3. **Viability-Cone Dimensionality / Variance Wall & Threshold-Gated Birth:**
   Defines realizable `ViabilityConeState` enforcing `0 ≤ residualSqErr` and
   `dimCount ≤ ambientDim`, with `ViabilityConeState.ofFrame` coupling directly to an orthonormal
   frame `Φ` (deriving `m ≤ d` via `orthonormalFrame_card_le_dim`) and observed residual `r`.
   Pure-noise expansion saturates at `ambientDim` while strictly draining headroom for
   `dimCount < ambientDim`, breaching `InViabilityCone` at an explicit `Nat` step bound whenever
   ambient capacity exceeds the cone ceiling (`over_expansion_breaks_viability_cone`). Threshold-gated
   birth (`varDraw < δ ∧ δ ≤ residualSqErr ∧ dimCount < ambientDim`) strictly decreases total burden,
   certifies `Becoming.Viability.Kernel`, and obeys the finite-birth termination ceiling
   `plan.length ≤ min (ambientDim - dimCount) ⌊residualSqErr / varDraw⌋₊`
   (`clearingBirth_finite_step_ceiling`, `gated_birth_strictly_improves_headroom`).
   Imports `OpenFrontier.NonMarkovRobustness.deflated_ville_restores_anytime_validity` as the
   stochastic gating layer holding anytime false-birth probability `≤ α` under correlated residual
   drift (`ville_gated_birth_false_trigger_bound`).
4. **Concrete Non-Vacuous `d = 3`, `m = 1 → 2` Witness (+ Drift-Biased Ville Witness):**
   Explicit `ℝ³` witness built via `ViabilityConeState.ofFrame` (`Φ₀ = [e₀]`, `r = (1, 2, 0)`,
   `r_⊥ = (0, 2, 0)`, `varDraw = 1`, `reserve = 8`, `floor = 2`): endogenous synthesis of
   `e₁ = (0, 1, 0)`, residual reduction `4 → 0`, exact prior readout preservation, realizable
   2-step noise breach (`dimCount : 1 → 3 ≤ 3`) inside `ℝ³` (`concrete_d3_m1_to_m2_witness`), and
   a genuinely drift-biased observation-dependent Ville witness (`sharpVilleWealth (1/4)`, `η = 1/2`)
   that breaks naive Ville at `T = 1` (`3/8 > 1/4`) yet restores anytime validity `≤ 1/4` once
   deflated (`concrete_ville_gated_birth_witness`).
5. **Firewalls 1 & 2 Preservation:**
   Rule-2 empirical humility (`continuous_discovery_no_green_light` via
   `Becoming.PremiseRecognition.no_green_light_from_agreement`) and Evaluative Independence
   (`continuous_discovery_respects_firewall2` via `Becoming.EvaluativeIndependence.Independent.cannot_entail`).

Every declaration is named and non-private, uses no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, `partial`, or unnamed `instance`, imports no L3 operator
layer, contains zero disallowed market words, and depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace FrontierB.ContinuousOntologyDiscovery

open scoped BigOperators
open Classical
open ConstructiveSynthesis.SGDTracking

/-! ## Section 1: Continuous Feature Frame & Proxy/Gradient Null-Space Blindness -/

/-- A continuous feature frame of `m` feature directions in `ℝ^d` (`Fin d → ℝ`). -/
def FeatureFrame (m d : ℕ) : Type :=
  Fin m → (Fin d → ℝ)

/-- Linear feature readout `(frameReadout Φ x) i = ⟨Φ i, x⟩`. -/
def frameReadout {m d : ℕ} (Φ : FeatureFrame m d) (x : Fin d → ℝ) : Fin m → ℝ :=
  fun i => eucDot (Φ i) x

/-- Orthogonal complement / null space `ker(Φ) = {v | ∀ i, ⟨Φ i, v⟩ = 0}`. -/
def InFrameKernel {m d : ℕ} (Φ : FeatureFrame m d) (v : Fin d → ℝ) : Prop :=
  ∀ i : Fin m, eucDot (Φ i) v = 0

/-- Linear combination `∑ i, c i * Φ i` written coordinatewise. -/
def frameLinComb {m d : ℕ} (Φ : FeatureFrame m d) (c : Fin m → ℝ) : Fin d → ℝ :=
  fun j => ∑ i : Fin m, c i * Φ i j

/-- Membership in the linear span of the feature frame `Φ`. -/
def InFrameSpan {m d : ℕ} (Φ : FeatureFrame m d) (w : Fin d → ℝ) : Prop :=
  ∃ c : Fin m → ℝ, w = fun j => ∑ i : Fin m, c i * Φ i j

theorem frameLinComb_eq_sum_smul {m d : ℕ} (Φ : FeatureFrame m d) (c : Fin m → ℝ) :
    frameLinComb Φ c = ∑ i : Fin m, c i • Φ i := by
  funext j
  simp [frameLinComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem inFrameSpan_iff_sum_smul {m d : ℕ} (Φ : FeatureFrame m d) (w : Fin d → ℝ) :
    InFrameSpan Φ w ↔ ∃ c : Fin m → ℝ, w = ∑ i : Fin m, c i • Φ i := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, frameLinComb_eq_sum_smul Φ c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (frameLinComb_eq_sum_smul Φ c).symm⟩

theorem eucDot_frameLinComb_left {m d : ℕ} (Φ : FeatureFrame m d)
    (c : Fin m → ℝ) (v : Fin d → ℝ) :
    eucDot (frameLinComb Φ c) v = ∑ i : Fin m, c i * eucDot (Φ i) v := by
  unfold eucDot frameLinComb
  calc
    ∑ j : Fin d, (∑ i : Fin m, c i * Φ i j) * v j
        = ∑ j : Fin d, ∑ i : Fin m, c i * (Φ i j * v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin m, ∑ j : Fin d, c i * (Φ i j * v j) := Finset.sum_comm
    _ = ∑ i : Fin m, c i * ∑ j : Fin d, Φ i j * v j := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

theorem eucDot_sum_smul_left {m d : ℕ} (Φ : FeatureFrame m d)
    (c : Fin m → ℝ) (v : Fin d → ℝ) :
    eucDot (∑ i : Fin m, c i • Φ i) v = ∑ i : Fin m, c i * eucDot (Φ i) v := by
  rw [← frameLinComb_eq_sum_smul Φ c, eucDot_frameLinComb_left]

theorem eucDot_inFrameSpan_inFrameKernel {m d : ℕ} {Φ : FeatureFrame m d}
    {w v : Fin d → ℝ} (hw : InFrameSpan Φ w) (hv : InFrameKernel Φ v) :
    eucDot w v = 0 := by
  rcases hw with ⟨c, rfl⟩
  change eucDot (frameLinComb Φ c) v = 0
  rw [eucDot_frameLinComb_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hv i, mul_zero]

theorem inFrameKernel_smul {m d : ℕ} {Φ : FeatureFrame m d} {v : Fin d → ℝ}
    (hv : InFrameKernel Φ v) (t : ℝ) :
    InFrameKernel Φ (t • v) := by
  intro i
  rw [eucDot_smul_right, hv i, mul_zero]

theorem inFrameKernel_add {m d : ℕ} {Φ : FeatureFrame m d} {u v : Fin d → ℝ}
    (hu : InFrameKernel Φ u) (hv : InFrameKernel Φ v) :
    InFrameKernel Φ (u + v) := by
  intro i
  rw [eucDot_add_right, hu i, hv i, add_zero]

theorem inFrameSpan_zero {m d : ℕ} (Φ : FeatureFrame m d) :
    InFrameSpan Φ 0 := by
  refine ⟨fun _ => 0, ?_⟩
  funext j
  simp

theorem inFrameSpan_add {m d : ℕ} {Φ : FeatureFrame m d} {u v : Fin d → ℝ}
    (hu : InFrameSpan Φ u) (hv : InFrameSpan Φ v) :
    InFrameSpan Φ (u + v) := by
  rcases hu with ⟨c₁, rfl⟩
  rcases hv with ⟨c₂, rfl⟩
  refine ⟨fun i => c₁ i + c₂ i, ?_⟩
  funext j
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem inFrameSpan_sub {m d : ℕ} {Φ : FeatureFrame m d} {u v : Fin d → ℝ}
    (hu : InFrameSpan Φ u) (hv : InFrameSpan Φ v) :
    InFrameSpan Φ (u - v) := by
  rcases hu with ⟨c₁, rfl⟩
  rcases hv with ⟨c₂, rfl⟩
  refine ⟨fun i => c₁ i - c₂ i, ?_⟩
  funext j
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem inFrameSpan_smul {m d : ℕ} {Φ : FeatureFrame m d} {u : Fin d → ℝ}
    (hu : InFrameSpan Φ u) (t : ℝ) :
    InFrameSpan Φ (t • u) := by
  rcases hu with ⟨c, rfl⟩
  refine ⟨fun i => t * c i, ?_⟩
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem inFrameSpan_feature {m d : ℕ} (Φ : FeatureFrame m d) (k : Fin m) :
    InFrameSpan Φ (Φ k) := by
  refine ⟨fun i => if i = k then 1 else 0, ?_⟩
  funext j
  simp

theorem frameReadout_add_kernel {m d : ℕ} (Φ : FeatureFrame m d)
    (x v : Fin d → ℝ) (hv : InFrameKernel Φ v) :
    frameReadout Φ (x + v) = frameReadout Φ x := by
  funext i
  unfold frameReadout
  rw [eucDot_add_right, hv i, add_zero]

/-- **Proxy Readout Blindness to Kernel (`proxy_readout_blind_to_kernel`):**
Every downstream readout, loss, or policy `g : (Fin m → ℝ) → α` factoring through `frameReadout Φ`
is strictly invariant to arbitrary perturbations along `InFrameKernel Φ`. -/
theorem proxy_readout_blind_to_kernel {m d : ℕ} {α : Sort*}
    (Φ : FeatureFrame m d) (g : (Fin m → ℝ) → α)
    (x v : Fin d → ℝ) (hv : InFrameKernel Φ v) :
    g (frameReadout Φ (x + v)) = g (frameReadout Φ x) :=
  congrArg g (frameReadout_add_kernel Φ x v hv)

/-- Deterministic proxy-gradient trajectory `w_{t+1} = w_t - ∑ i, coeffs t i • Φ i`. -/
def proxyGradTraj {m d : ℕ} (Φ : FeatureFrame m d) (w₀ : Fin d → ℝ)
    (coeffs : ℕ → Fin m → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => w₀
  | t + 1 => proxyGradTraj Φ w₀ coeffs t - ∑ i : Fin m, coeffs t i • Φ i

/-- **Proxy-Gradient Span Trapping (`proxy_gradient_trapped_in_feature_span`):**
Starting from any `w 0 ∈ InFrameSpan Φ`, any trajectory whose increments lie in the span of `Φ`
(`w (t + 1) = w t - ∑ i, c_t i • Φ i`, covering arbitrary adaptive/state-dependent proxy gradients)
remains strictly inside `InFrameSpan Φ` for all `t : ℕ`, and hence orthogonal to every
`v ∈ InFrameKernel Φ` forever (`eucDot (w t) v = 0`). -/
theorem proxy_gradient_trapped_in_feature_span {m d : ℕ}
    (Φ : FeatureFrame m d) (w : ℕ → (Fin d → ℝ))
    (hInit : InFrameSpan Φ (w 0))
    (hStep : ∀ t : ℕ, ∃ c : Fin m → ℝ, w (t + 1) = w t - ∑ i : Fin m, c i • Φ i) :
    (∀ t : ℕ, InFrameSpan Φ (w t)) ∧
    (∀ t : ℕ, ∀ v : Fin d → ℝ, InFrameKernel Φ v → eucDot (w t) v = 0) := by
  have hSpan : ∀ t : ℕ, InFrameSpan Φ (w t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ t ih =>
        rcases hStep t with ⟨c, hc⟩
        rw [hc]
        exact inFrameSpan_sub ih ((inFrameSpan_iff_sum_smul Φ _).mpr ⟨c, rfl⟩)
  exact ⟨hSpan, fun t v hv => eucDot_inFrameSpan_inFrameKernel (hSpan t) hv⟩

/-- Specialization of `proxy_gradient_trapped_in_feature_span` to `proxyGradTraj`. -/
theorem proxyGradTraj_trapped_in_feature_span {m d : ℕ}
    (Φ : FeatureFrame m d) (w₀ : Fin d → ℝ) (coeffs : ℕ → Fin m → ℝ)
    (hInit : InFrameSpan Φ w₀) :
    (∀ t : ℕ, InFrameSpan Φ (proxyGradTraj Φ w₀ coeffs t)) ∧
    (∀ t : ℕ, ∀ v : Fin d → ℝ, InFrameKernel Φ v →
      eucDot (proxyGradTraj Φ w₀ coeffs t) v = 0) :=
  proxy_gradient_trapped_in_feature_span Φ (proxyGradTraj Φ w₀ coeffs) hInit
    (fun t => ⟨coeffs t, rfl⟩)

/-! ## Section 2: Constructive Endogenous Gram–Schmidt Orthogonal Rank-1 Feature Birth -/

/-- Orthonormality of a continuous feature frame `Φ : Fin m → (Fin d → ℝ)`. -/
def IsOrthonormalFrame {m d : ℕ} (Φ : FeatureFrame m d) : Prop :=
  (∀ i : Fin m, eucDot (Φ i) (Φ i) = 1) ∧
  (∀ i j : Fin m, i ≠ j → eucDot (Φ i) (Φ j) = 0)

/-- Orthogonal projection of `r : Fin d → ℝ` onto the frame `Φ`. -/
def frameProj {m d : ℕ} (Φ : FeatureFrame m d) (r : Fin d → ℝ) : Fin d → ℝ :=
  fun j => ∑ i : Fin m, eucDot (Φ i) r * Φ i j

/-- Gram–Schmidt orthogonal residual `r - frameProj Φ r`. -/
def gramSchmidtResidual {m d : ℕ} (Φ : FeatureFrame m d) (r : Fin d → ℝ) : Fin d → ℝ :=
  r - frameProj Φ r

theorem frameProj_in_span {m d : ℕ} (Φ : FeatureFrame m d) (r : Fin d → ℝ) :
    InFrameSpan Φ (frameProj Φ r) :=
  ⟨fun i => eucDot (Φ i) r, rfl⟩

theorem frameProj_zero {m d : ℕ} (Φ : FeatureFrame m d) :
    frameProj Φ 0 = 0 := by
  funext j
  simp [frameProj, eucDot_zero_right]

theorem gramSchmidtResidual_zero {m d : ℕ} (Φ : FeatureFrame m d) :
    gramSchmidtResidual Φ 0 = 0 := by
  simp [gramSchmidtResidual, frameProj_zero]

theorem frameProj_of_inFrameKernel {m d : ℕ} {Φ : FeatureFrame m d} {v : Fin d → ℝ}
    (hv : InFrameKernel Φ v) :
    frameProj Φ v = 0 := by
  funext j
  unfold frameProj
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hv i, zero_mul]

theorem gramSchmidtResidual_of_inFrameKernel {m d : ℕ} {Φ : FeatureFrame m d} {v : Fin d → ℝ}
    (hv : InFrameKernel Φ v) :
    gramSchmidtResidual Φ v = v := by
  simp [gramSchmidtResidual, frameProj_of_inFrameKernel hv]

theorem eucDot_feature_frameProj {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ) (k : Fin m) :
    eucDot (Φ k) (frameProj Φ r) = eucDot (Φ k) r := by
  rw [eucDot_comm]
  change eucDot (frameLinComb Φ (fun i => eucDot (Φ i) r)) (Φ k) = eucDot (Φ k) r
  rw [eucDot_frameLinComb_left]
  rw [Finset.sum_eq_single k]
  · rw [hOrtho.1 k, mul_one]
  · intro i _ hik
    rw [hOrtho.2 i k hik, mul_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- **Exact Orthogonality of Gram–Schmidt Residual (`gramSchmidtResidual_in_kernel`):**
Under any orthonormal frame `Φ`, `gramSchmidtResidual Φ r` lies strictly in `InFrameKernel Φ`. -/
theorem gramSchmidtResidual_in_kernel {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ) :
    InFrameKernel Φ (gramSchmidtResidual Φ r) := by
  intro k
  unfold gramSchmidtResidual
  rw [eucDot_sub_right, eucDot_feature_frameProj hOrtho r k, sub_self]

theorem eucDot_frameProj_gramSchmidtResidual {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ) :
    eucDot (frameProj Φ r) (gramSchmidtResidual Φ r) = 0 :=
  eucDot_inFrameSpan_inFrameKernel (frameProj_in_span Φ r) (gramSchmidtResidual_in_kernel hOrtho r)

theorem eucSqNorm_frameProj {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ) :
    eucSqNorm (frameProj Φ r) = ∑ i : Fin m, (eucDot (Φ i) r) ^ 2 := by
  unfold eucSqNorm
  change eucDot (frameLinComb Φ (fun i => eucDot (Φ i) r)) (frameProj Φ r) =
    ∑ i : Fin m, (eucDot (Φ i) r) ^ 2
  rw [eucDot_frameLinComb_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eucDot_feature_frameProj hOrtho r i]
  ring

/-- **Pythagorean Frame Decomposition (`pythagorean_frame_decomp`):**
For any orthonormal frame `Φ` and vector `r : Fin d → ℝ`,
`‖r‖₂² = ∑ i, ⟨Φ i, r⟩² + ‖gramSchmidtResidual Φ r‖₂²`. -/
theorem pythagorean_frame_decomp {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ) :
    eucSqNorm r =
      (∑ i : Fin m, (eucDot (Φ i) r) ^ 2) + eucSqNorm (gramSchmidtResidual Φ r) := by
  have hsplit : r = frameProj Φ r + gramSchmidtResidual Φ r := by
    unfold gramSchmidtResidual
    funext j
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  conv_lhs => rw [hsplit]
  rw [eucSqNorm_add, eucDot_frameProj_gramSchmidtResidual hOrtho r,
    eucSqNorm_frameProj hOrtho r]
  ring

/-- Exact squared-distance decomposition for any vector `u ∈ InFrameSpan Φ`. -/
theorem frameProj_sq_dist_decomp {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r u : Fin d → ℝ) (hu : InFrameSpan Φ u) :
    eucSqNorm (r - u) =
      eucSqNorm (gramSchmidtResidual Φ r) + eucSqNorm (frameProj Φ r - u) := by
  have hsplit : r - u = gramSchmidtResidual Φ r + (frameProj Φ r - u) := by
    unfold gramSchmidtResidual
    funext j
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hspan : InFrameSpan Φ (frameProj Φ r - u) :=
    inFrameSpan_sub (frameProj_in_span Φ r) hu
  have horth : eucDot (gramSchmidtResidual Φ r) (frameProj Φ r - u) = 0 := by
    rw [eucDot_comm]
    exact eucDot_inFrameSpan_inFrameKernel hspan (gramSchmidtResidual_in_kernel hOrtho r)
  rw [hsplit, eucSqNorm_add, horth]
  ring

/-- **Best-Approximation Optimality (`frameProj_minimizes_sq_dist`):**
For any orthonormal frame `Φ`, `frameProj Φ r` minimizes squared Euclidean distance to `r` over
the entire subspace `InFrameSpan Φ`. -/
theorem frameProj_minimizes_sq_dist {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r u : Fin d → ℝ) (hu : InFrameSpan Φ u) :
    eucSqNorm (gramSchmidtResidual Φ r) ≤ eucSqNorm (r - u) := by
  rw [frameProj_sq_dist_decomp hOrtho r u hu]
  linarith [eucSqNorm_nonneg (frameProj Φ r - u)]

/-- Endogenously synthesized unit feature direction from a nonzero Gram–Schmidt residual. -/
noncomputable def birthFeature {m d : ℕ} (Φ : FeatureFrame m d) (r : Fin d → ℝ) : Fin d → ℝ :=
  (eucNorm (gramSchmidtResidual Φ r))⁻¹ • gramSchmidtResidual Φ r

/-- Expanded feature frame obtained by appending `u` at index `Fin.last m`. -/
def appendFeature {m d : ℕ} (Φ : FeatureFrame m d) (u : Fin d → ℝ) : FeatureFrame (m + 1) d :=
  Fin.snoc Φ u

theorem birthFeature_in_kernel {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ) :
    InFrameKernel Φ (birthFeature Φ r) :=
  inFrameKernel_smul (gramSchmidtResidual_in_kernel hOrtho r) _

theorem birthFeature_unit_norm {m d : ℕ} {Φ : FeatureFrame m d} {r : Fin d → ℝ}
    (hr : gramSchmidtResidual Φ r ≠ 0) :
    eucDot (birthFeature Φ r) (birthFeature Φ r) = 1 ∧
    eucNorm (birthFeature Φ r) = 1 := by
  have hpos : 0 < eucNorm (gramSchmidtResidual Φ r) := eucNorm_pos_of_ne_zero hr
  have hdot : eucDot (birthFeature Φ r) (birthFeature Φ r) = 1 := by
    change eucSqNorm ((eucNorm (gramSchmidtResidual Φ r))⁻¹ • gramSchmidtResidual Φ r) = 1
    rw [eucSqNorm_smul, ← eucNorm_sq (gramSchmidtResidual Φ r)]
    field_simp [hpos.ne']
  have hnorm : eucNorm (birthFeature Φ r) = 1 := by
    unfold eucNorm eucSqNorm
    rw [hdot, Real.sqrt_one]
  exact ⟨hdot, hnorm⟩

/-- **Orthonormality Preservation Under Endogenous Birth (`appendFeature_orthonormal`):**
Appending `birthFeature Φ r` to an orthonormal frame `Φ` yields an orthonormal `(m + 1)`-frame
whenever `gramSchmidtResidual Φ r ≠ 0`. -/
theorem appendFeature_orthonormal {m d : ℕ} {Φ : FeatureFrame m d} {r : Fin d → ℝ}
    (hOrtho : IsOrthonormalFrame Φ) (hr : gramSchmidtResidual Φ r ≠ 0) :
    IsOrthonormalFrame (appendFeature Φ (birthFeature Φ r)) := by
  have hunit := (birthFeature_unit_norm hr).1
  have hkern := birthFeature_in_kernel hOrtho r
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [appendFeature, Fin.snoc_last]
      exact hunit
    · simp only [appendFeature, Fin.snoc_castSucc]
      exact hOrtho.1 k
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · refine Fin.lastCases ?_ (fun l => ?_) j
      · intro h
        exact False.elim (h rfl)
      · intro _
        simp only [appendFeature, Fin.snoc_last, Fin.snoc_castSucc]
        rw [eucDot_comm]
        exact hkern l
    · refine Fin.lastCases ?_ (fun l => ?_) j
      · intro _
        simp only [appendFeature, Fin.snoc_castSucc, Fin.snoc_last]
        exact hkern k
      · intro hkl
        simp only [appendFeature, Fin.snoc_castSucc]
        have hne : k ≠ l := fun h => hkl (congrArg Fin.castSucc h)
        exact hOrtho.2 k l hne

/-- Every orthonormal feature frame is linearly independent over `ℝ`. -/
theorem orthonormalFrame_linearIndependent {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) :
    LinearIndependent ℝ Φ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h0 : eucDot (∑ i : Fin m, g i • Φ i) (Φ k) = 0 := by
    rw [hg, eucDot_zero_left]
  rw [eucDot_sum_smul_left] at h0
  rw [Finset.sum_eq_single k] at h0
  · rw [hOrtho.1 k, mul_one] at h0
    exact h0
  · intro i _ hik
    rw [hOrtho.2 i k hik, mul_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Every orthonormal `m`-frame in `ℝ^d` obeys the ambient dimension bound `m ≤ d`. -/
theorem orthonormalFrame_card_le_dim {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) : m ≤ d := by
  have hcard := (orthonormalFrame_linearIndependent hOrtho).fintype_card_le_finrank
  simpa [Module.finrank_fin_fun] using hcard

/-- Existence of a nonzero Gram–Schmidt residual forces strict rank headroom `m < d`. -/
theorem orthonormalFrame_card_lt_dim_of_residual_ne_zero {m d : ℕ}
    {Φ : FeatureFrame m d} {r : Fin d → ℝ}
    (hOrtho : IsOrthonormalFrame Φ) (hr : gramSchmidtResidual Φ r ≠ 0) :
    m < d :=
  orthonormalFrame_card_le_dim (appendFeature_orthonormal hOrtho hr)

/-- **Strict Subspace Rank Escape (`endogenous_birth_escapes_prior_span`):**
Whenever `gramSchmidtResidual Φ r ≠ 0`, `birthFeature Φ r` strictly escapes `InFrameSpan Φ` and
the expanded frame `appendFeature Φ (birthFeature Φ r)` is linearly independent over `ℝ`
(genuine continuous subspace rank increase `m → m + 1` with no prestated catalog). -/
theorem endogenous_birth_escapes_prior_span {m d : ℕ} {Φ : FeatureFrame m d} {r : Fin d → ℝ}
    (hOrtho : IsOrthonormalFrame Φ) (hr : gramSchmidtResidual Φ r ≠ 0) :
    ¬ InFrameSpan Φ (birthFeature Φ r) ∧
    LinearIndependent ℝ (appendFeature Φ (birthFeature Φ r)) := by
  refine ⟨fun hspan => ?_, orthonormalFrame_linearIndependent (appendFeature_orthonormal hOrtho hr)⟩
  have hzero : eucDot (birthFeature Φ r) (birthFeature Φ r) = 0 :=
    eucDot_inFrameSpan_inFrameKernel hspan (birthFeature_in_kernel hOrtho r)
  have hone : eucDot (birthFeature Φ r) (birthFeature Φ r) = 1 :=
    (birthFeature_unit_norm hr).1
  linarith

/-- **Exact Residual Elimination (`endogenous_birth_eliminates_residual_error`):**
Appending `birthFeature Φ r` projects `r` exactly onto itself and drives squared residual error
from `eucSqNorm (gramSchmidtResidual Φ r) > 0` strictly to `0`. -/
theorem endogenous_birth_eliminates_residual_error {m d : ℕ} {Φ : FeatureFrame m d}
    {r : Fin d → ℝ} (hOrtho : IsOrthonormalFrame Φ) (hr : gramSchmidtResidual Φ r ≠ 0) :
    eucDot (birthFeature Φ r) r = eucNorm (gramSchmidtResidual Φ r) ∧
    frameProj (appendFeature Φ (birthFeature Φ r)) r = r ∧
    gramSchmidtResidual (appendFeature Φ (birthFeature Φ r)) r = 0 ∧
    0 < eucSqNorm (gramSchmidtResidual Φ r) ∧
    eucSqNorm (gramSchmidtResidual (appendFeature Φ (birthFeature Φ r)) r) = 0 := by
  set res := gramSchmidtResidual Φ r
  have hnormPos : 0 < eucNorm res := eucNorm_pos_of_ne_zero hr
  have hsqPos : 0 < eucSqNorm res := by
    have hsq := eucNorm_sq res
    nlinarith
  have hdotRes : eucDot res r = eucSqNorm res := by
    have hsplit : r = frameProj Φ r + res := by
      funext j
      simp only [res, gramSchmidtResidual, Pi.add_apply, Pi.sub_apply]
      ring
    conv_lhs => rw [hsplit]
    rw [eucDot_add_right, eucDot_comm res (frameProj Φ r),
      eucDot_frameProj_gramSchmidtResidual hOrtho r, zero_add]
    rfl
  have hdotBirth : eucDot (birthFeature Φ r) r = eucNorm res := by
    change eucDot ((eucNorm res)⁻¹ • res) r = eucNorm res
    rw [eucDot_smul_left, hdotRes, ← eucNorm_sq res]
    field_simp [hnormPos.ne']
  have hproj : frameProj (appendFeature Φ (birthFeature Φ r)) r = r := by
    funext j
    unfold frameProj
    rw [Fin.sum_univ_castSucc]
    simp only [appendFeature, Fin.snoc_castSucc, Fin.snoc_last]
    have hlast : eucDot (birthFeature Φ r) r * birthFeature Φ r j = res j := by
      rw [hdotBirth]
      change eucNorm res * ((eucNorm res)⁻¹ * res j) = res j
      field_simp [hnormPos.ne']
    rw [hlast]
    change frameProj Φ r j + (r j - frameProj Φ r j) = r j
    ring
  have hres0 : gramSchmidtResidual (appendFeature Φ (birthFeature Φ r)) r = 0 := by
    unfold gramSchmidtResidual
    rw [hproj, sub_self]
  have hsq0 : eucSqNorm (gramSchmidtResidual (appendFeature Φ (birthFeature Φ r)) r) = 0 := by
    rw [hres0, eucSqNorm_zero]
  exact ⟨hdotBirth, hproj, hres0, hsqPos, hsq0⟩

/-- Linear head readout `∑ i, a i * frameReadout Φ x i` over a continuous feature frame `Φ`. -/
def linearHeadReadout {m d : ℕ} (Φ : FeatureFrame m d) (a : Fin m → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin m, a i * frameReadout Φ x i

theorem linearHeadReadout_append {m d : ℕ} (Φ : FeatureFrame m d) (u : Fin d → ℝ)
    (a : Fin m → ℝ) (β : ℝ) (x : Fin d → ℝ) :
    linearHeadReadout (appendFeature Φ u) (Fin.snoc a β) x =
      linearHeadReadout Φ a x + β * eucDot u x := by
  unfold linearHeadReadout frameReadout appendFeature
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Rank-1 orthogonal residual vector branch `x ↦ (β * ⟨u, x⟩) • u`. -/
def rank1ResidualBranch {d : ℕ} (u : Fin d → ℝ) (β : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  (β * eucDot u x) • u

/-- Construct a `PassThrough.ResidualVecLayer` on `EuclideanSpace ℝ (Fin d)` from an
endogenously born unit feature `birthFeature Φ r` with residual weight `|β| ≤ 1`. -/
noncomputable def birthResidualVecLayer {m d : ℕ} (Φ : FeatureFrame m d) (r : Fin d → ℝ)
    (hr : gramSchmidtResidual Φ r ≠ 0) (β : ℝ) (hβ : |β| ≤ 1) :
    PassThrough.ResidualVecLayer (EuclideanSpace ℝ (Fin d)) where
  branch := fun v => WithLp.toLp 2 (rank1ResidualBranch (birthFeature Φ r) β (WithLp.ofLp v))
  beta := |β|
  beta_nonneg := abs_nonneg β
  beta_le_one := hβ
  lip := fun x y => by
    have hunit : eucNorm (birthFeature Φ r) = 1 := (birthFeature_unit_norm hr).2
    have hsub :
        (WithLp.toLp 2 (rank1ResidualBranch (birthFeature Φ r) β (WithLp.ofLp x)) :
            EuclideanSpace ℝ (Fin d)) -
          WithLp.toLp 2 (rank1ResidualBranch (birthFeature Φ r) β (WithLp.ofLp y)) =
          WithLp.toLp 2
            (rank1ResidualBranch (birthFeature Φ r) β (WithLp.ofLp x) -
              rank1ResidualBranch (birthFeature Φ r) β (WithLp.ofLp y)) := rfl
    have hxy : (WithLp.toLp 2 (WithLp.ofLp x - WithLp.ofLp y) : EuclideanSpace ℝ (Fin d)) =
        x - y := rfl
    rw [hsub, PassThrough.eucSpace_norm_eq_eucNorm, ← hxy,
      PassThrough.eucSpace_norm_eq_eucNorm (WithLp.ofLp x - WithLp.ofLp y)]
    have hdiff :
        rank1ResidualBranch (birthFeature Φ r) β (WithLp.ofLp x) -
          rank1ResidualBranch (birthFeature Φ r) β (WithLp.ofLp y) =
          (β * eucDot (birthFeature Φ r) (WithLp.ofLp x - WithLp.ofLp y)) • birthFeature Φ r := by
      funext j
      simp only [rank1ResidualBranch, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        eucDot_sub_right]
      ring
    rw [hdiff, eucNorm_smul, hunit, mul_one, abs_mul]
    have hcs : |eucDot (birthFeature Φ r) (WithLp.ofLp x - WithLp.ofLp y)| ≤
        eucNorm (WithLp.ofLp x - WithLp.ofLp y) := by
      have h1 := abs_eucDot_le_mul_eucNorm (birthFeature Φ r) (WithLp.ofLp x - WithLp.ofLp y)
      rwa [hunit, one_mul] at h1
    exact mul_le_mul_of_nonneg_left hcs (abs_nonneg β)

/-- Pass-through stack guard: total Lipschitz residual weight stays within cap `B`. -/
def stackPassThroughGuard {d : ℕ} (B : ℝ)
    (layers : List (PassThrough.ResidualVecLayer (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (layers.map (fun l => l.beta)).sum ≤ B

/-- Process appending bounded orthogonal residual layers while keeping cumulative weight `≤ B`. -/
def boundedBirthStackProcess {d : ℕ} (B : ℝ) :
    Generative.Process
      (List (PassThrough.ResidualVecLayer (EuclideanSpace ℝ (Fin d))))
      (PassThrough.ResidualVecLayer (EuclideanSpace ℝ (Fin d))) :=
  ⟨fun layers layer next =>
    (layers.map (fun l => l.beta)).sum + layer.beta ≤ B ∧ next = layers ++ [layer]⟩

/-- Any residual birth-layer stack starting inside `stackPassThroughGuard B` (`B < 1`) certifies
`Becoming.Viability.Certificate` and eternal `Becoming.Viability.Kernel` with uniform `(1 - B)`
pass-through along every reachable stack. -/
theorem boundedBirthStack_certifies_kernel {d : ℕ} {B : ℝ} (hBlt : B < 1) :
    Becoming.Viability.Certificate
        (boundedBirthStackProcess (d := d) B)
        (stackPassThroughGuard B) (stackPassThroughGuard B) ∧
    (∀ layers, stackPassThroughGuard B layers →
      Becoming.Viability.Kernel
        (boundedBirthStackProcess (d := d) B) (stackPassThroughGuard B) layers) ∧
    (∀ layers layers', stackPassThroughGuard B layers →
      Becoming.Reach (boundedBirthStackProcess (d := d) B) layers layers' →
      ∀ x y : Fin d → ℝ,
        0 < 1 - B ∧
        (1 - B) * eucNorm (x - y) ≤
          eucNorm
            (WithLp.ofLp (PassThrough.applyVecStack layers' (WithLp.toLp 2 x)) -
              WithLp.ofLp (PassThrough.applyVecStack layers' (WithLp.toLp 2 y)))) := by
  have hcert : Becoming.Viability.Certificate
      (boundedBirthStackProcess (d := d) B)
      (stackPassThroughGuard B) (stackPassThroughGuard B) := by
    refine ⟨fun _ h => h, ?_⟩
    intro layers layer next hstep _
    rcases hstep with ⟨hsum, rfl⟩
    unfold stackPassThroughGuard
    simpa [List.map_append, List.sum_append] using hsum
  have hkern : ∀ layers, stackPassThroughGuard B layers →
      Becoming.Viability.Kernel
        (boundedBirthStackProcess (d := d) B) (stackPassThroughGuard B) layers :=
    fun _ hs => hcert.kernel hs
  refine ⟨hcert, hkern, fun layers layers' hs hreach x y => ⟨by linarith, ?_⟩⟩
  have hguard : stackPassThroughGuard B layers' := hkern layers hs layers' hreach
  have hfloor := PassThrough.residualVecStack_uniform_floor layers' hguard
    (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))
  have hIn : (WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d)) =
      (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) - (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) :=
    rfl
  have hOut :
      (WithLp.toLp 2
          (WithLp.ofLp (PassThrough.applyVecStack layers' (WithLp.toLp 2 x)) -
            WithLp.ofLp (PassThrough.applyVecStack layers' (WithLp.toLp 2 y))) :
          EuclideanSpace ℝ (Fin d)) =
        PassThrough.applyVecStack layers' (WithLp.toLp 2 x) -
          PassThrough.applyVecStack layers' (WithLp.toLp 2 y) := rfl
  rw [← hIn, ← hOut, PassThrough.eucSpace_norm_eq_eucNorm, PassThrough.eucSpace_norm_eq_eucNorm]
    at hfloor
  exact hfloor

/-- **Zero Catastrophic Interference on Prior Span & Pass-Through Join
(`orthogonal_birth_zero_interference_on_prior_span`):**
Extending any prior linear head `a : Fin m → ℝ` with weight `β` on `birthFeature Φ r`:
1. Preserves the prior linear readout identically on EVERY `x ∈ InFrameSpan Φ`
   (`eucDot (birthFeature Φ r) x = 0`, zero catastrophic interference).
2. Bounds readout change on arbitrary `x : Fin d → ℝ` by `|β| * eucNorm x`.
3. Under `|β| ≤ B < 1`, the induced `birthResidualVecLayer` acts as the exact identity on
   `InFrameSpan Φ`, satisfies the `(1 - B)` bi-Lipschitz pass-through floor across all `ℝ^d`,
   and lies inside `Becoming.Viability.Kernel (boundedBirthStackProcess B) (stackPassThroughGuard B)`. -/
theorem orthogonal_birth_zero_interference_on_prior_span {m d : ℕ}
    {Φ : FeatureFrame m d} {r : Fin d → ℝ}
    (hOrtho : IsOrthonormalFrame Φ) (hr : gramSchmidtResidual Φ r ≠ 0)
    (a : Fin m → ℝ) (β : ℝ) :
    (∀ x : Fin d → ℝ, InFrameSpan Φ x →
      eucDot (birthFeature Φ r) x = 0 ∧
      linearHeadReadout (appendFeature Φ (birthFeature Φ r)) (Fin.snoc a β) x =
        linearHeadReadout Φ a x) ∧
    (∀ x : Fin d → ℝ,
      |linearHeadReadout (appendFeature Φ (birthFeature Φ r)) (Fin.snoc a β) x -
          linearHeadReadout Φ a x| ≤ |β| * eucNorm x) ∧
    (∀ {B : ℝ} (hβB : |β| ≤ B) (hBlt : B < 1),
      let layer := birthResidualVecLayer Φ r hr β (le_trans hβB hBlt.le)
      (∀ x : Fin d → ℝ, InFrameSpan Φ x →
        PassThrough.residualVecMap layer.branch (WithLp.toLp 2 x) = WithLp.toLp 2 x) ∧
      (∀ x y : Fin d → ℝ,
        0 < 1 - B ∧
        (1 - B) * eucNorm (x - y) ≤
          eucNorm
            (WithLp.ofLp (PassThrough.residualVecMap layer.branch (WithLp.toLp 2 x)) -
              WithLp.ofLp (PassThrough.residualVecMap layer.branch (WithLp.toLp 2 y)))) ∧
      Becoming.Viability.Kernel
        (boundedBirthStackProcess (d := d) B) (stackPassThroughGuard B) [layer]) := by
  have hunit : eucNorm (birthFeature Φ r) = 1 := (birthFeature_unit_norm hr).2
  have hzeroDot : ∀ x : Fin d → ℝ, InFrameSpan Φ x → eucDot (birthFeature Φ r) x = 0 := by
    intro x hx
    rw [eucDot_comm]
    exact eucDot_inFrameSpan_inFrameKernel hx (birthFeature_in_kernel hOrtho r)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hdot := hzeroDot x hx
    refine ⟨hdot, ?_⟩
    rw [linearHeadReadout_append, hdot, mul_zero, add_zero]
  · intro x
    rw [linearHeadReadout_append, add_sub_cancel_left, abs_mul]
    have hcs : |eucDot (birthFeature Φ r) x| ≤ eucNorm x := by
      have h1 := abs_eucDot_le_mul_eucNorm (birthFeature Φ r) x
      rwa [hunit, one_mul] at h1
    exact mul_le_mul_of_nonneg_left hcs (abs_nonneg β)
  · intro B hβB hBlt layer
    have hguard : stackPassThroughGuard B [layer] := by
      simpa [stackPassThroughGuard, layer, birthResidualVecLayer] using hβB
    have hkern := (boundedBirthStack_certifies_kernel (d := d) hBlt).2.1 [layer] hguard
    refine ⟨?_, ?_, hkern⟩
    · intro x hx
      have hdot := hzeroDot x hx
      have hbr : layer.branch (WithLp.toLp 2 x) = 0 := by
        change WithLp.toLp 2 (rank1ResidualBranch (birthFeature Φ r) β x) = 0
        have hzero : rank1ResidualBranch (birthFeature Φ r) β x = 0 := by
          unfold rank1ResidualBranch
          rw [hdot, mul_zero, zero_smul]
        rw [hzero]
        rfl
      simp [PassThrough.residualVecMap, hbr]
    · intro x y
      have hsingle := (boundedBirthStack_certifies_kernel (d := d) hBlt).2.2
        [layer] [layer] hguard (Becoming.Reach.refl _ _) x y
      simpa [PassThrough.applyVecStack] using hsingle

/-! ## Section 3: Viability-Cone Dimensionality / Variance Wall & Threshold-Gated Birth -/

/-- Realizable viability-cone state tracking reserve, viability floor, nonnegative squared
residual error (`0 ≤ residualSqErr`), frame dimension count bounded by ambient dimension
(`dimCount ≤ ambientDim`), and strictly positive per-dimension variance/interface upkeep `varDraw`. -/
structure ViabilityConeState where
  reserve : ℝ
  floor : ℝ
  residualSqErr : ℝ
  residualSqErr_nonneg : 0 ≤ residualSqErr
  dimCount : ℕ
  ambientDim : ℕ
  dimCount_le_ambient : dimCount ≤ ambientDim
  varDraw : ℝ
  varDraw_pos : 0 < varDraw

/-- Construct a realizable `ViabilityConeState` directly from an orthonormal feature frame
`Φ : FeatureFrame m d` and an observed residual vector `r : Fin d → ℝ`, deriving
`m ≤ d` from `IsOrthonormalFrame Φ` and `0 ≤ eucSqNorm (gramSchmidtResidual Φ r)`. -/
def ViabilityConeState.ofFrame {m d : ℕ}
    (Φ : FeatureFrame m d) (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ)
    (reserve floor varDraw : ℝ) (hVar : 0 < varDraw) : ViabilityConeState where
  reserve := reserve
  floor := floor
  residualSqErr := eucSqNorm (gramSchmidtResidual Φ r)
  residualSqErr_nonneg := eucSqNorm_nonneg _
  dimCount := m
  ambientDim := d
  dimCount_le_ambient := orthonormalFrame_card_le_dim hOrtho
  varDraw := varDraw
  varDraw_pos := hVar

/-- Combined residual + interface-upkeep burden `residualSqErr + varDraw * dimCount`. -/
def totalBurden (s : ViabilityConeState) : ℝ :=
  s.residualSqErr + s.varDraw * (s.dimCount : ℝ)

/-- Remaining viability cone headroom `reserve - (floor + totalBurden s)`. -/
def viabilityHeadroom (s : ViabilityConeState) : ℝ :=
  s.reserve - (s.floor + totalBurden s)

/-- Viability cone predicate: `floor + residualSqErr + varDraw * dimCount ≤ reserve`. -/
def InViabilityCone (s : ViabilityConeState) : Prop :=
  s.floor + s.residualSqErr + s.varDraw * (s.dimCount : ℝ) ≤ s.reserve

/-- Realizable pure-noise / zero-signal expansion step: appends an uninformative dimension without
reducing `residualSqErr` while `dimCount < ambientDim`, and saturates at `ambientDim` so every
iterate remains physically realizable (`dimCount ≤ ambientDim`). -/
def noiseExpandStep (s : ViabilityConeState) : ViabilityConeState :=
  if h : s.dimCount < s.ambientDim then
    { s with dimCount := s.dimCount + 1, dimCount_le_ambient := h }
  else
    s

theorem noiseExpandIter_fields (s : ViabilityConeState) :
    ∀ k : ℕ, s.dimCount + k ≤ s.ambientDim →
      (Becoming.Viability.iterMap noiseExpandStep k s).reserve = s.reserve ∧
      (Becoming.Viability.iterMap noiseExpandStep k s).floor = s.floor ∧
      (Becoming.Viability.iterMap noiseExpandStep k s).residualSqErr = s.residualSqErr ∧
      (Becoming.Viability.iterMap noiseExpandStep k s).varDraw = s.varDraw ∧
      (Becoming.Viability.iterMap noiseExpandStep k s).ambientDim = s.ambientDim ∧
      (Becoming.Viability.iterMap noiseExpandStep k s).dimCount = s.dimCount + k
  | 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, (Nat.add_zero s.dimCount).symm⟩
  | k + 1, hle => by
      have ih := noiseExpandIter_fields s k (by omega)
      rw [Becoming.Viability.iterMap_succ_apply]
      set sk := Becoming.Viability.iterMap noiseExpandStep k s
      have hlt : sk.dimCount < sk.ambientDim := by
        rw [ih.2.2.2.2.1, ih.2.2.2.2.2]
        omega
      have hstep : noiseExpandStep sk =
          { sk with dimCount := sk.dimCount + 1, dimCount_le_ambient := hlt } := by
        unfold noiseExpandStep
        exact dif_pos hlt
      rw [hstep]
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ?_⟩
      dsimp only
      rw [ih.2.2.2.2.2]
      omega

/-- Concrete `Nat` step count sufficient for pure-noise expansion to breach `InViabilityCone`
(`0` if already outside the cone; otherwise `⌊viabilityHeadroom s / s.varDraw⌋₊ + 1`). -/
noncomputable def breachNoiseSteps (s : ViabilityConeState) : ℕ :=
  if s.reserve < s.floor + totalBurden s then
    0
  else
    Nat.floor (viabilityHeadroom s / s.varDraw) + 1

/-- **Viability-Cone Dimensionality / Variance Wall (`over_expansion_breaks_viability_cone`):**
1. Whenever `s.dimCount < s.ambientDim`, appending a pure-noise (zero-signal) direction strictly
   increases `varDraw * dimCount` and strictly decreases `viabilityHeadroom`.
2. For every realizable noise-expansion horizon `k` (`s.dimCount + k ≤ s.ambientDim`), the
   viability cone is breached iff `(reserve - floor - residualSqErr) / varDraw < dimCount + k`.
3. Whenever ambient dimension exceeds the cone ceiling
   `(reserve - floor - residualSqErr) / varDraw < ambientDim`, `breachNoiseSteps s` stays
   physically realizable (`dimCount + breachNoiseSteps s ≤ ambientDim`), breaches `InViabilityCone`,
   and falsifies `Becoming.Viability.Kernel (Becoming.detProcess noiseExpandStep) InViabilityCone s`. -/
theorem over_expansion_breaks_viability_cone (s : ViabilityConeState) :
    (s.dimCount < s.ambientDim →
      s.varDraw * (s.dimCount : ℝ) < s.varDraw * ((noiseExpandStep s).dimCount : ℝ) ∧
      viabilityHeadroom (noiseExpandStep s) < viabilityHeadroom s) ∧
    (∀ k : ℕ, s.dimCount + k ≤ s.ambientDim →
      (¬ InViabilityCone (Becoming.Viability.iterMap noiseExpandStep k s) ↔
        (s.reserve - s.floor - s.residualSqErr) / s.varDraw < ((s.dimCount + k : ℕ) : ℝ))) ∧
    ((s.reserve - s.floor - s.residualSqErr) / s.varDraw < (s.ambientDim : ℝ) →
      s.dimCount + breachNoiseSteps s ≤ s.ambientDim ∧
      (s.reserve - s.floor - s.residualSqErr) / s.varDraw <
        ((s.dimCount + breachNoiseSteps s : ℕ) : ℝ) ∧
      ¬ InViabilityCone (Becoming.Viability.iterMap noiseExpandStep (breachNoiseSteps s) s) ∧
      ¬ Becoming.Viability.Kernel (Becoming.detProcess noiseExpandStep) InViabilityCone s) := by
  have hvpos : 0 < s.varDraw := s.varDraw_pos
  have hstep : s.dimCount < s.ambientDim →
      s.varDraw * (s.dimCount : ℝ) < s.varDraw * ((noiseExpandStep s).dimCount : ℝ) ∧
      viabilityHeadroom (noiseExpandStep s) < viabilityHeadroom s := by
    intro hlt
    have heq : noiseExpandStep s =
        { s with dimCount := s.dimCount + 1, dimCount_le_ambient := hlt } := by
      unfold noiseExpandStep
      exact dif_pos hlt
    rw [heq]
    refine ⟨?_, ?_⟩
    · dsimp only
      push_cast
      nlinarith
    · unfold viabilityHeadroom totalBurden
      dsimp only
      push_cast
      linarith
  have hiff : ∀ k : ℕ, s.dimCount + k ≤ s.ambientDim →
      (¬ InViabilityCone (Becoming.Viability.iterMap noiseExpandStep k s) ↔
        (s.reserve - s.floor - s.residualSqErr) / s.varDraw < ((s.dimCount + k : ℕ) : ℝ)) := by
    intro k hle
    have hf := noiseExpandIter_fields s k hle
    unfold InViabilityCone
    rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2, not_le, div_lt_iff₀ hvpos]
    constructor <;> intro h <;> linarith
  refine ⟨hstep, hiff, fun hAmb => ?_⟩
  by_cases hOut : s.reserve < s.floor + totalBurden s
  · have hsteps0 : breachNoiseSteps s = 0 := by
      unfold breachNoiseSteps
      exact if_pos hOut
    have hle0 : s.dimCount + breachNoiseSteps s ≤ s.ambientDim := by
      rw [hsteps0, Nat.add_zero]
      exact s.dimCount_le_ambient
    have hbound0 :
        (s.reserve - s.floor - s.residualSqErr) / s.varDraw <
          ((s.dimCount + breachNoiseSteps s : ℕ) : ℝ) := by
      rw [hsteps0, Nat.add_zero, div_lt_iff₀ hvpos]
      unfold totalBurden at hOut
      linarith
    have hbreach0 :
        ¬ InViabilityCone (Becoming.Viability.iterMap noiseExpandStep (breachNoiseSteps s) s) :=
      (hiff (breachNoiseSteps s) hle0).mpr hbound0
    have hnotKern0 :
        ¬ Becoming.Viability.Kernel (Becoming.detProcess noiseExpandStep) InViabilityCone s := by
      intro hk
      exact hbreach0 ((Becoming.Viability.kernel_detProcess_iff_iterMap
        noiseExpandStep InViabilityCone s).mp hk (breachNoiseSteps s))
    exact ⟨hle0, hbound0, hbreach0, hnotKern0⟩
  · have hstepsEq : breachNoiseSteps s = Nat.floor (viabilityHeadroom s / s.varDraw) + 1 := by
      unfold breachNoiseSteps
      exact if_neg hOut
    have hHeadNn : 0 ≤ viabilityHeadroom s := by
      unfold viabilityHeadroom
      linarith
    have hRatioNn : 0 ≤ viabilityHeadroom s / s.varDraw := div_nonneg hHeadNn hvpos.le
    have hRatioLtRem : viabilityHeadroom s / s.varDraw < ((s.ambientDim - s.dimCount : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hvpos, Nat.cast_sub s.dimCount_le_ambient]
      have hAmbMul : s.reserve - s.floor - s.residualSqErr < (s.ambientDim : ℝ) * s.varDraw :=
        (div_lt_iff₀ hvpos).mp hAmb
      unfold viabilityHeadroom totalBurden
      linarith
    have hFloorLt : Nat.floor (viabilityHeadroom s / s.varDraw) < s.ambientDim - s.dimCount :=
      (Nat.floor_lt hRatioNn).mpr hRatioLtRem
    have hle : s.dimCount + breachNoiseSteps s ≤ s.ambientDim := by
      rw [hstepsEq]
      omega
    have hltRatio : viabilityHeadroom s / s.varDraw < (breachNoiseSteps s : ℝ) := by
      rw [hstepsEq]
      push_cast
      exact Nat.lt_floor_add_one (viabilityHeadroom s / s.varDraw)
    have hbreachBound :
        (s.reserve - s.floor - s.residualSqErr) / s.varDraw <
          ((s.dimCount + breachNoiseSteps s : ℕ) : ℝ) := by
      have hmul : viabilityHeadroom s < (breachNoiseSteps s : ℝ) * s.varDraw :=
        (div_lt_iff₀ hvpos).mp hltRatio
      have hrew : viabilityHeadroom s =
          s.reserve - s.floor - s.residualSqErr - s.varDraw * (s.dimCount : ℝ) := by
        unfold viabilityHeadroom totalBurden
        ring
      rw [div_lt_iff₀ hvpos]
      push_cast
      linarith
    have hbreach :
        ¬ InViabilityCone (Becoming.Viability.iterMap noiseExpandStep (breachNoiseSteps s) s) :=
      (hiff (breachNoiseSteps s) hle).mpr hbreachBound
    have hnotKern :
        ¬ Becoming.Viability.Kernel (Becoming.detProcess noiseExpandStep) InViabilityCone s := by
      intro hk
      exact hbreach ((Becoming.Viability.kernel_detProcess_iff_iterMap
        noiseExpandStep InViabilityCone s).mp hk (breachNoiseSteps s))
    exact ⟨hle, hbreachBound, hbreach, hnotKern⟩

/-- Realizable threshold-gated feature birth transition on `ViabilityConeState`: spawns a new
feature iff `s.varDraw < δ`, `δ ≤ s.residualSqErr` (preventing negative squared residual error),
and `s.dimCount < s.ambientDim` (preventing feature count from exceeding ambient dimension `d`). -/
noncomputable def gatedBirthStep (s : ViabilityConeState) (δ : ℝ) : ViabilityConeState :=
  if h : s.varDraw < δ ∧ δ ≤ s.residualSqErr ∧ s.dimCount < s.ambientDim then
    { reserve := s.reserve
      floor := s.floor
      residualSqErr := s.residualSqErr - δ
      residualSqErr_nonneg := sub_nonneg.mpr h.2.1
      dimCount := s.dimCount + 1
      ambientDim := s.ambientDim
      dimCount_le_ambient := h.2.2
      varDraw := s.varDraw
      varDraw_pos := s.varDraw_pos }
  else
    s

/-- Multi-step realizable threshold-gated birth process driven by arbitrary nonnegative candidate
signals `δ`. -/
noncomputable def gatedBirthProcess : Generative.Process ViabilityConeState ℝ :=
  Becoming.Viability.disturbed gatedBirthStep (fun δ => 0 ≤ δ)

/-- Realizable strict-clearing multi-step birth process where every transition spawns a feature
satisfying `s.varDraw < δ ∧ δ ≤ s.residualSqErr ∧ s.dimCount < s.ambientDim`. -/
def clearingBirthProcess : Generative.Process ViabilityConeState ℝ :=
  ⟨fun s δ t =>
    ∃ h : s.varDraw < δ ∧ δ ≤ s.residualSqErr ∧ s.dimCount < s.ambientDim,
      t = { reserve := s.reserve
            floor := s.floor
            residualSqErr := s.residualSqErr - δ
            residualSqErr_nonneg := sub_nonneg.mpr h.2.1
            dimCount := s.dimCount + 1
            ambientDim := s.ambientDim
            dimCount_le_ambient := h.2.2
            varDraw := s.varDraw
            varDraw_pos := s.varDraw_pos }⟩

theorem gatedBirthStep_burden_le (s : ViabilityConeState) (δ : ℝ) :
    totalBurden (gatedBirthStep s δ) ≤ totalBurden s := by
  unfold gatedBirthStep
  split_ifs with h
  · unfold totalBurden
    dsimp only
    push_cast
    linarith [h.1]
  · exact le_rfl

theorem clearingBirth_trace_invariants :
    ∀ {s t : ViabilityConeState} {plan : List ℝ},
      Generative.Trace clearingBirthProcess s plan t →
        t.ambientDim = s.ambientDim ∧
        t.varDraw = s.varDraw ∧
        t.dimCount = s.dimCount + plan.length ∧
        t.residualSqErr + plan.sum = s.residualSqErr ∧
        (plan.length : ℝ) * s.varDraw ≤ plan.sum
  | _, _, [], .nil _ => by
      refine ⟨rfl, rfl, (Nat.add_zero _).symm, by simp, by simp⟩
  | s, t, δ :: rest, .cons hstep htail => by
      rcases hstep with ⟨h, rfl⟩
      have ih := clearingBirth_trace_invariants htail
      refine ⟨ih.1, ih.2.1, ?_, ?_, ?_⟩
      · dsimp only at ih
        rw [ih.2.2.1, List.length_cons]
        omega
      · dsimp only at ih
        simp only [List.sum_cons]
        linarith [ih.2.2.2.1]
      · dsimp only at ih
        simp only [List.length_cons, List.sum_cons]
        push_cast
        linarith [h.1, ih.2.2.2.2]

/-- **Realizable Finite-Birth Termination Ceiling (`clearingBirth_finite_step_ceiling`):**
Every finite trace `plan` of accepted strictly-improving births along `clearingBirthProcess` obeys
both the ambient subspace rank ceiling `plan.length ≤ s.ambientDim - s.dimCount` and the
variance-upkeep residual ceiling `plan.length * s.varDraw ≤ s.residualSqErr` (hence
`plan.length ≤ min (s.ambientDim - s.dimCount) ⌊s.residualSqErr / s.varDraw⌋₊`), ruling out
infinite sequences of variance-free births; once `dimCount = ambientDim` or
`residualSqErr ≤ varDraw`, no further birth transition exists. -/
theorem clearingBirth_finite_step_ceiling {s t : ViabilityConeState} {plan : List ℝ}
    (htr : Generative.Trace clearingBirthProcess s plan t) :
    plan.length ≤ s.ambientDim - s.dimCount ∧
    (plan.length : ℝ) * s.varDraw ≤ s.residualSqErr ∧
    plan.length ≤ Nat.floor (s.residualSqErr / s.varDraw) ∧
    plan.length ≤ min (s.ambientDim - s.dimCount) (Nat.floor (s.residualSqErr / s.varDraw)) ∧
    ((t.dimCount = t.ambientDim ∨ t.residualSqErr ≤ t.varDraw) →
      ∀ δ u, ¬ clearingBirthProcess.step t δ u) := by
  have hinv := clearingBirth_trace_invariants htr
  have hdim : plan.length ≤ s.ambientDim - s.dimCount := by
    have hle : t.dimCount ≤ t.ambientDim := t.dimCount_le_ambient
    rw [hinv.1, hinv.2.2.1] at hle
    omega
  have hmul : (plan.length : ℝ) * s.varDraw ≤ s.residualSqErr := by
    linarith [t.residualSqErr_nonneg, hinv.2.2.2.1, hinv.2.2.2.2]
  have hdiv : (plan.length : ℝ) ≤ s.residualSqErr / s.varDraw :=
    (le_div_iff₀ s.varDraw_pos).mpr hmul
  have hfloor : plan.length ≤ Nat.floor (s.residualSqErr / s.varDraw) :=
    Nat.le_floor hdiv
  refine ⟨hdim, hmul, hfloor, le_min hdim hfloor, fun hstop δ u hstep => ?_⟩
  rcases hstep with ⟨h, _⟩
  rcases hstop with hfull | hlow
  · omega
  · linarith [h.1, h.2.1]

/-- **Threshold-Gated Birth Strictly Improves Headroom & Certifies Realizable Viability
(`gated_birth_strictly_improves_headroom`):**
1. Coupled directly to `(Φ, hOrtho, r)` via `ViabilityConeState.ofFrame` (`dimCount = m`,
   `ambientDim = d`, `residualSqErr = eucSqNorm (gramSchmidtResidual Φ r)`): whenever
   `varDraw < eucSqNorm (gramSchmidtResidual Φ r)`, endogenous Gram–Schmidt birth proves `m < d`,
   synthesizes an orthonormal `(m + 1)`-frame eliminating `r_⊥`, matches
   `ViabilityConeState.ofFrame (appendFeature Φ (birthFeature Φ r)) ...` identically
   (`residualSqErr = 0`, `dimCount = m + 1 ≤ d`), strictly decreases `totalBurden` by
   `‖r_⊥‖₂² - varDraw > 0`, strictly increases `viabilityHeadroom`, and preserves `InViabilityCone`.
2. Along arbitrary multi-step signal streams (`gatedBirthProcess`) AND along every strict-clearing
   birth sequence (`clearingBirthProcess`), `InViabilityCone` constructively forms a
   `Becoming.Viability.Certificate` and lies inside the eternal `Becoming.Viability.Kernel`, while
   every accepted strict-clearing birth sequence terminates within
   `min (s.ambientDim - s.dimCount) ⌊s.residualSqErr / s.varDraw⌋₊` steps.

Scope note (`Rule 2`): this geometric theorem takes the observed off-span residual vector `r` as
input; empirical estimation of `r` from input-reserve covariance is tested separately in
`experiments/continuous-ontology-lab/`. -/
theorem gated_birth_strictly_improves_headroom :
    (∀ {m d : ℕ} {Φ : FeatureFrame m d} (hOrtho : IsOrthonormalFrame Φ)
      (r : Fin d → ℝ) (reserve floor varDraw : ℝ) (hVar : 0 < varDraw),
      let s := ViabilityConeState.ofFrame Φ hOrtho r reserve floor varDraw hVar
      let δ := eucSqNorm (gramSchmidtResidual Φ r)
      varDraw < δ →
      let sNext := gatedBirthStep s δ
      ∃ (hr : gramSchmidtResidual Φ r ≠ 0),
        m < d ∧
        IsOrthonormalFrame (appendFeature Φ (birthFeature Φ r)) ∧
        gramSchmidtResidual (appendFeature Φ (birthFeature Φ r)) r = 0 ∧
        sNext = ViabilityConeState.ofFrame
          (appendFeature Φ (birthFeature Φ r)) (appendFeature_orthonormal hOrtho hr)
          r reserve floor varDraw hVar ∧
        sNext.residualSqErr = 0 ∧
        sNext.dimCount = m + 1 ∧
        totalBurden sNext = totalBurden s - (δ - varDraw) ∧
        totalBurden sNext < totalBurden s ∧
        viabilityHeadroom s < viabilityHeadroom sNext ∧
        (InViabilityCone s → InViabilityCone sNext)) ∧
    Becoming.Viability.Certificate gatedBirthProcess InViabilityCone InViabilityCone ∧
    (∀ s, InViabilityCone s →
      Becoming.Viability.Kernel gatedBirthProcess InViabilityCone s) ∧
    (∀ s, InViabilityCone s →
      ∀ dist : ℕ → ℝ, (∀ t, 0 ≤ dist t) →
        ∀ t : ℕ, InViabilityCone (Becoming.Viability.history gatedBirthStep s dist t)) ∧
    Becoming.Viability.Certificate clearingBirthProcess InViabilityCone InViabilityCone ∧
    (∀ s, InViabilityCone s →
      Becoming.Viability.Kernel clearingBirthProcess InViabilityCone s) ∧
    (∀ {s t : ViabilityConeState} {plan : List ℝ},
      Generative.Trace clearingBirthProcess s plan t →
        plan.length ≤ min (s.ambientDim - s.dimCount) (Nat.floor (s.residualSqErr / s.varDraw))) := by
  have hgeo :
      ∀ {m d : ℕ} {Φ : FeatureFrame m d} (hOrtho : IsOrthonormalFrame Φ)
        (r : Fin d → ℝ) (reserve floor varDraw : ℝ) (hVar : 0 < varDraw),
        let s := ViabilityConeState.ofFrame Φ hOrtho r reserve floor varDraw hVar
        let δ := eucSqNorm (gramSchmidtResidual Φ r)
        varDraw < δ →
        let sNext := gatedBirthStep s δ
        ∃ (hr : gramSchmidtResidual Φ r ≠ 0),
          m < d ∧
          IsOrthonormalFrame (appendFeature Φ (birthFeature Φ r)) ∧
          gramSchmidtResidual (appendFeature Φ (birthFeature Φ r)) r = 0 ∧
          sNext = ViabilityConeState.ofFrame
            (appendFeature Φ (birthFeature Φ r)) (appendFeature_orthonormal hOrtho hr)
            r reserve floor varDraw hVar ∧
          sNext.residualSqErr = 0 ∧
          sNext.dimCount = m + 1 ∧
          totalBurden sNext = totalBurden s - (δ - varDraw) ∧
          totalBurden sNext < totalBurden s ∧
          viabilityHeadroom s < viabilityHeadroom sNext ∧
          (InViabilityCone s → InViabilityCone sNext) := by
    intro m d Φ hOrtho r reserve floor varDraw hVar s δ hclear sNext
    have hsqPos : 0 < δ := lt_trans hVar hclear
    have hr : gramSchmidtResidual Φ r ≠ 0 := by
      intro h0
      have hsq0 : δ = 0 := by
        change eucSqNorm (gramSchmidtResidual Φ r) = 0
        rw [h0, eucSqNorm_zero]
      linarith
    have hmd : m < d := orthonormalFrame_card_lt_dim_of_residual_ne_zero hOrtho hr
    have hOrtho' := appendFeature_orthonormal hOrtho hr
    have helim := endogenous_birth_eliminates_residual_error hOrtho hr
    have hgate : s.varDraw < δ ∧ δ ≤ s.residualSqErr ∧ s.dimCount < s.ambientDim :=
      ⟨hclear, le_rfl, hmd⟩
    have hNextEq : sNext =
        { reserve := s.reserve
          floor := s.floor
          residualSqErr := s.residualSqErr - δ
          residualSqErr_nonneg := sub_nonneg.mpr hgate.2.1
          dimCount := s.dimCount + 1
          ambientDim := s.ambientDim
          dimCount_le_ambient := hgate.2.2
          varDraw := s.varDraw
          varDraw_pos := s.varDraw_pos } := by
      unfold sNext gatedBirthStep
      exact dif_pos hgate
    have hNextFrame : sNext =
        ViabilityConeState.ofFrame (appendFeature Φ (birthFeature Φ r)) hOrtho'
          r reserve floor varDraw hVar := by
      rw [hNextEq]
      simp [s, δ, ViabilityConeState.ofFrame, helim.2.2.2.2]
    have hErr0 : sNext.residualSqErr = 0 := by
      rw [hNextFrame]
      exact helim.2.2.2.2
    have hDim1 : sNext.dimCount = m + 1 := by
      rw [hNextFrame]
      rfl
    have hburdEq : totalBurden sNext = totalBurden s - (δ - varDraw) := by
      rw [hNextEq]
      unfold totalBurden s ViabilityConeState.ofFrame
      dsimp only
      push_cast
      ring
    have hburdLt : totalBurden sNext < totalBurden s := by linarith
    have hflNext : sNext.floor = s.floor := by rw [hNextEq]
    have hresNext : sNext.reserve = s.reserve := by rw [hNextEq]
    have hheadGt : viabilityHeadroom s < viabilityHeadroom sNext := by
      unfold viabilityHeadroom
      rw [hflNext, hresNext]
      linarith
    have hcone : InViabilityCone s → InViabilityCone sNext := by
      intro hs
      unfold InViabilityCone at hs ⊢
      have htot : sNext.floor + sNext.residualSqErr + sNext.varDraw * (sNext.dimCount : ℝ) =
          s.floor + totalBurden sNext := by
        rw [hflNext]
        unfold totalBurden
        ring
      have htot0 : s.floor + s.residualSqErr + s.varDraw * (s.dimCount : ℝ) =
          s.floor + totalBurden s := by
        unfold totalBurden
        ring
      rw [htot, hresNext]
      linarith
    exact ⟨hr, hmd, hOrtho', helim.2.2.1, hNextFrame, hErr0, hDim1,
      hburdEq, hburdLt, hheadGt, hcone⟩
  have hcertGated :
      Becoming.Viability.Certificate gatedBirthProcess InViabilityCone InViabilityCone := by
    rw [gatedBirthProcess, Becoming.Viability.certificate_disturbed_iff]
    refine ⟨fun _ hs => hs, fun s δ _ hs => ?_⟩
    have hle := gatedBirthStep_burden_le s δ
    have hfl : (gatedBirthStep s δ).floor = s.floor := by
      unfold gatedBirthStep; split_ifs <;> rfl
    have hres : (gatedBirthStep s δ).reserve = s.reserve := by
      unfold gatedBirthStep; split_ifs <;> rfl
    unfold InViabilityCone at hs ⊢
    unfold totalBurden at hle
    rw [hfl, hres]
    linarith
  have hkernGated : ∀ s, InViabilityCone s →
      Becoming.Viability.Kernel gatedBirthProcess InViabilityCone s :=
    fun _ hs => hcertGated.kernel hs
  have hhistGated : ∀ s, InViabilityCone s →
      ∀ dist : ℕ → ℝ, (∀ t, 0 ≤ dist t) →
        ∀ t : ℕ, InViabilityCone (Becoming.Viability.history gatedBirthStep s dist t) :=
    fun s hs dist hadm t =>
      hkernGated s hs _ (Becoming.Viability.history_reach hadm t)
  have hcertClear :
      Becoming.Viability.Certificate clearingBirthProcess InViabilityCone InViabilityCone := by
    refine ⟨fun _ hs => hs, ?_⟩
    intro s δ t hstep hs
    rcases hstep with ⟨h, rfl⟩
    unfold InViabilityCone at hs ⊢
    dsimp only
    push_cast
    linarith [h.1]
  have hkernClear : ∀ s, InViabilityCone s →
      Becoming.Viability.Kernel clearingBirthProcess InViabilityCone s :=
    fun _ hs => hcertClear.kernel hs
  exact ⟨hgeo, hcertGated, hkernGated, hhistGated, hcertClear, hkernClear,
    fun htr => (clearingBirth_finite_step_ceiling htr).2.2.2.1⟩

/-- Deflated Ville birth-trigger event: a new feature birth is triggered once the drift-deflated
residual e-process crosses `1 / α`. -/
def villeBirthTriggered {Obs : Type*} (M : List Obs → ℝ) (η : List Obs → ℝ) (α : ℝ) :
    List Obs → Prop :=
  ConstructiveSynthesis.Ville.crossed
    (OpenFrontier.NonMarkovRobustness.deflatedProcess M η) (1 / α)

/-- **Ville-Gated Birth Trigger Under Correlated Residual Drift
(`ville_gated_birth_false_trigger_bound`):**
Imports the anytime non-Markov deflated-Ville inequality from `OpenFrontier.NonMarkovRobustness`
(`deflated_ville_restores_anytime_validity` and `naive_ville_breaks_under_positive_drift_bias`) as
the stochastic gating layer paired with the deterministic Gram–Schmidt + viability-cone theorems
above:
1. Under any correlated residual drift envelope `0 ≤ η h` satisfying
   `IsDriftBiasedSupermartingale K₀ η M` with `M [] ≤ 1`, deflated e-process gating restores a
   genuine nonnegative supermartingale and holds the anytime-valid false-birth probability `≤ α`
   across every horizon `T : ℕ`.
2. Conversely, for any `α ∈ (0, 1)` and positive residual drift bias `η₀ > 0`, un-deflated Ville
   birth gating violates the `α` false-birth ceiling at every horizon `T ≥ 1`. -/
theorem ville_gated_birth_false_trigger_bound {Obs : Type*} [Fintype Obs]
    (K₀ : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) (η : List Obs → ℝ) {α : ℝ}
    (hα : 0 < α) (hη : ∀ h, 0 ≤ η h)
    (hbias : OpenFrontier.NonMarkovRobustness.IsDriftBiasedSupermartingale K₀ η M)
    (hinit : M [] ≤ 1) :
    ConstructiveSynthesis.Ville.IsNonnegSupermartingale K₀
        (OpenFrontier.NonMarkovRobustness.deflatedProcess M η) ∧
    (∀ T : ℕ,
      ConstructiveSynthesis.Ville.treeProb K₀ (villeBirthTriggered M η α) [] T ≤ α) ∧
    (α < 1 → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (K : List Bool → ObservationalFidelity.FinDist Bool) (M_bad : List Bool → ℝ),
        OpenFrontier.NonMarkovRobustness.IsDriftBiasedSupermartingale K (fun _ => η₀) M_bad ∧
        M_bad [] = 1 ∧
        ∀ T : ℕ, 1 ≤ T →
          α < ConstructiveSynthesis.Ville.treeProb K
            (ConstructiveSynthesis.Ville.crossed M_bad (1 / α)) [] T) := by
  have hdef := OpenFrontier.NonMarkovRobustness.deflated_ville_restores_anytime_validity
    K₀ M η hα hη hbias hinit
  refine ⟨(hdef 0).1, fun T => (hdef T).2, fun hα1 η₀ hη0 => ?_⟩
  rcases OpenFrontier.NonMarkovRobustness.naive_ville_breaks_under_positive_drift_bias
    hα hα1 hη0 with ⟨K, M_bad, hbadBias, hbadInit, _, _, hbadGt, _⟩
  exact ⟨K, M_bad, hbadBias, hbadInit, hbadGt⟩

/-! ## Section 4: Concrete Non-Vacuous `d = 3`, `m = 1 → 2` Witness (+ Drift-Biased Ville Witness) -/

/-- Basis vector `e₀ = (1, 0, 0)` in `ℝ³`. -/
def witnessE0 : Fin 3 → ℝ :=
  fun i => match i.1 with | 0 => 1 | 1 => 0 | _ => 0

/-- Basis vector `e₁ = (0, 1, 0)` in `ℝ³`. -/
def witnessE1 : Fin 3 → ℝ :=
  fun i => match i.1 with | 0 => 0 | 1 => 1 | _ => 0

/-- Initial 1-feature orthonormal frame `Φ₀ = [e₀]` in `ℝ³`. -/
def witnessFrame0 : FeatureFrame 1 3 :=
  fun _ => witnessE0

/-- Hidden failure direction `r = (1, 2, 0)` in `ℝ³`. -/
def witnessHiddenR : Fin 3 → ℝ :=
  fun i => match i.1 with | 0 => 1 | 1 => 2 | _ => 0

/-- Expected orthogonal Gram–Schmidt residual `r_⊥ = (0, 2, 0)` in `ℝ³`. -/
def witnessResPerp : Fin 3 → ℝ :=
  fun i => match i.1 with | 0 => 0 | 1 => 2 | _ => 0

theorem witnessFrame0_orthonormal : IsOrthonormalFrame witnessFrame0 := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · unfold witnessFrame0 eucDot witnessE0
    rw [Fin.sum_univ_three]
    norm_num
  · exact False.elim (hij (Subsingleton.elim i j))

/-- Realizable viability-cone state built directly from `(witnessFrame0, witnessHiddenR)` in `ℝ³`:
`m = 1 ≤ d = 3`, `residualSqErr = 4 ≥ 0`, `varDraw = 1`, `reserve = 8`, `floor = 2`. -/
def witnessConeState : ViabilityConeState :=
  ViabilityConeState.ofFrame witnessFrame0 witnessFrame0_orthonormal witnessHiddenR
    8 2 1 (by norm_num)

theorem witness_eucDot_e0_r : eucDot witnessE0 witnessHiddenR = 1 := by
  unfold eucDot witnessE0 witnessHiddenR
  rw [Fin.sum_univ_three]
  norm_num

theorem witness_frameProj_eq : frameProj witnessFrame0 witnessHiddenR = witnessE0 := by
  funext j
  unfold frameProj witnessFrame0
  rw [Fin.sum_univ_one, witness_eucDot_e0_r, one_mul]

theorem witness_gramSchmidtResidual_eq :
    gramSchmidtResidual witnessFrame0 witnessHiddenR = witnessResPerp := by
  funext j
  unfold gramSchmidtResidual
  rw [witness_frameProj_eq]
  fin_cases j <;> simp [witnessHiddenR, witnessE0, witnessResPerp]

theorem witness_gramSchmidtResidual_ne_zero :
    gramSchmidtResidual witnessFrame0 witnessHiddenR ≠ 0 := by
  rw [witness_gramSchmidtResidual_eq]
  intro h
  have h1 := congrFun h 1
  simp [witnessResPerp] at h1

theorem witness_residual_sqNorm_eq :
    eucSqNorm (gramSchmidtResidual witnessFrame0 witnessHiddenR) = 4 := by
  rw [witness_gramSchmidtResidual_eq]
  unfold eucSqNorm eucDot witnessResPerp
  rw [Fin.sum_univ_three]
  norm_num

theorem witness_residual_norm_eq :
    eucNorm (gramSchmidtResidual witnessFrame0 witnessHiddenR) = 2 := by
  unfold eucNorm
  rw [witness_residual_sqNorm_eq]
  norm_num

theorem witness_birthFeature_eq :
    birthFeature witnessFrame0 witnessHiddenR = witnessE1 := by
  funext j
  unfold birthFeature
  rw [witness_residual_norm_eq, witness_gramSchmidtResidual_eq]
  fin_cases j <;> simp [witnessResPerp, witnessE1]

/-- **Concrete `d = 3`, `m = 1 → 2` Endogenous Discovery Witness (`concrete_d3_m1_to_m2_witness`):**
Explicit physically realizable numerical witness in `ℝ³` (`ambientDim = 3`, `0 ≤ residualSqErr`,
`dimCount ≤ 3` at every step) demonstrating:
1. `Φ₀ = [e₀]` is orthonormal in `ℝ³`; `r = (1, 2, 0)` has `frameProj = e₀` and `r_⊥ = (0, 2, 0)`
   with `‖r_⊥‖₂² = 4`, `‖r_⊥‖₂ = 2`.
2. Proxy readout and all proxy-gradient trajectories from `e₀` are strictly blind to `r_⊥`.
3. `birthFeature` endogenously synthesizes `e₁ = (0, 1, 0)`, escaping `InFrameSpan Φ₀`, producing
   an orthonormal, linearly independent 2-frame `Φ₁`, and reducing squared residual error `4 → 0`.
4. Extending any prior linear head preserves readout identically on `InFrameSpan Φ₀` (and `e₀`),
   with `β = 1/2` certifying `PassThrough.ResidualVecLayer` pass-through floor `1/2` and
   `Becoming.Viability.Kernel`.
5. Built directly via `ViabilityConeState.ofFrame` (`reserve = 8`, `floor = 2`, `varDraw = 1`,
   `dimCount = 1`, `ambientDim = 3`, `residualSqErr = 4`), gated birth clears `1 < 4 ≤ 4` and
   `1 < 3`, reducing total burden `5 → 2`, raising headroom `1 → 4`, keeping `dimCount = 2 ≤ 3`
   and `residualSqErr = 0 ≥ 0`, certifying `Becoming.Viability.Kernel` with finite-birth ceiling
   `≤ 2`, whereas `2` pure-noise steps stay strictly inside `ℝ³` (`dimCount = 1 → 3 ≤ 3`) and
   breach the viability cone (`2 + 4 + 1 * 3 = 9 > 8`). -/
theorem concrete_d3_m1_to_m2_witness :
    let Φ₁ := appendFeature witnessFrame0 (birthFeature witnessFrame0 witnessHiddenR)
    let δ := eucSqNorm (gramSchmidtResidual witnessFrame0 witnessHiddenR)
    let s₁ := gatedBirthStep witnessConeState δ
    let layer := birthResidualVecLayer witnessFrame0 witnessHiddenR
      witness_gramSchmidtResidual_ne_zero (1 / 2) (by norm_num)
    IsOrthonormalFrame witnessFrame0 ∧
    frameProj witnessFrame0 witnessHiddenR = witnessE0 ∧
    gramSchmidtResidual witnessFrame0 witnessHiddenR = witnessResPerp ∧
    δ = 4 ∧
    eucNorm (gramSchmidtResidual witnessFrame0 witnessHiddenR) = 2 ∧
    InFrameKernel witnessFrame0 witnessResPerp ∧
    (∀ (g : (Fin 1 → ℝ) → ℝ) (x : Fin 3 → ℝ),
      g (frameReadout witnessFrame0 (x + witnessResPerp)) = g (frameReadout witnessFrame0 x)) ∧
    (∀ (coeffs : ℕ → Fin 1 → ℝ) (t : ℕ),
      eucDot (proxyGradTraj witnessFrame0 witnessE0 coeffs t) witnessResPerp = 0) ∧
    birthFeature witnessFrame0 witnessHiddenR = witnessE1 ∧
    IsOrthonormalFrame Φ₁ ∧
    ¬ InFrameSpan witnessFrame0 witnessE1 ∧
    LinearIndependent ℝ Φ₁ ∧
    gramSchmidtResidual Φ₁ witnessHiddenR = 0 ∧
    eucSqNorm (gramSchmidtResidual Φ₁ witnessHiddenR) = 0 ∧
    (∀ (a : Fin 1 → ℝ) (β : ℝ) (x : Fin 3 → ℝ),
      InFrameSpan witnessFrame0 x →
      linearHeadReadout Φ₁ (Fin.snoc a β) x = linearHeadReadout witnessFrame0 a x) ∧
    (∀ (a : Fin 1 → ℝ) (β : ℝ),
      linearHeadReadout Φ₁ (Fin.snoc a β) witnessE0 = a 0) ∧
    (∀ x y : Fin 3 → ℝ,
      (1 / 2 : ℝ) * eucNorm (x - y) ≤
        eucNorm
          (WithLp.ofLp (PassThrough.residualVecMap layer.branch (WithLp.toLp 2 x)) -
            WithLp.ofLp (PassThrough.residualVecMap layer.branch (WithLp.toLp 2 y)))) ∧
    Becoming.Viability.Kernel
      (boundedBirthStackProcess (d := 3) (1 / 2)) (stackPassThroughGuard (1 / 2)) [layer] ∧
    InViabilityCone witnessConeState ∧
    witnessConeState.varDraw < δ ∧
    s₁.residualSqErr = 0 ∧
    s₁.dimCount = 2 ∧
    s₁.ambientDim = 3 ∧
    totalBurden witnessConeState = 5 ∧
    totalBurden s₁ = 2 ∧
    viabilityHeadroom witnessConeState = 1 ∧
    viabilityHeadroom s₁ = 4 ∧
    InViabilityCone s₁ ∧
    Becoming.Viability.Kernel gatedBirthProcess InViabilityCone witnessConeState ∧
    (∀ plan t, Generative.Trace clearingBirthProcess witnessConeState plan t → plan.length ≤ 2) ∧
    (Becoming.Viability.iterMap noiseExpandStep 2 witnessConeState).dimCount = 3 ∧
    ¬ InViabilityCone (Becoming.Viability.iterMap noiseExpandStep 2 witnessConeState) ∧
    ¬ Becoming.Viability.Kernel (Becoming.detProcess noiseExpandStep)
        InViabilityCone witnessConeState := by
  intro Φ₁ δ s₁ layer
  have hOrtho0 := witnessFrame0_orthonormal
  have hr := witness_gramSchmidtResidual_ne_zero
  have hkern : InFrameKernel witnessFrame0 witnessResPerp := by
    rw [← witness_gramSchmidtResidual_eq]
    exact gramSchmidtResidual_in_kernel hOrtho0 witnessHiddenR
  have hE0span : InFrameSpan witnessFrame0 witnessE0 :=
    inFrameSpan_feature witnessFrame0 0
  have hEsc := endogenous_birth_escapes_prior_span hOrtho0 hr
  have hElim := endogenous_birth_eliminates_residual_error hOrtho0 hr
  have hHalf := (orthogonal_birth_zero_interference_on_prior_span hOrtho0 hr (fun _ => 0) (1 / 2)).2.2
    (B := 1 / 2) (by norm_num) (by norm_num)
  have hCone0 : InViabilityCone witnessConeState := by
    unfold InViabilityCone witnessConeState ViabilityConeState.ofFrame
    dsimp only
    rw [witness_residual_sqNorm_eq]
    norm_num
  have hClear : witnessConeState.varDraw < δ := by
    change (1 : ℝ) < eucSqNorm (gramSchmidtResidual witnessFrame0 witnessHiddenR)
    rw [witness_residual_sqNorm_eq]
    norm_num
  obtain ⟨hr', _, _, _, hs1FrameRaw, hs1ErrRaw, hs1DimRaw, _, _, _, hCone1Imp⟩ :=
    gated_birth_strictly_improves_headroom.1 hOrtho0 witnessHiddenR 8 2 1 (by norm_num) hClear
  have hs1Frame : s₁ =
      ViabilityConeState.ofFrame
        (appendFeature witnessFrame0 (birthFeature witnessFrame0 witnessHiddenR))
        (appendFeature_orthonormal hOrtho0 hr') witnessHiddenR 8 2 1 (by norm_num) :=
    hs1FrameRaw
  have hs1Err : s₁.residualSqErr = 0 := hs1ErrRaw
  have hs1Dim : s₁.dimCount = 2 := hs1DimRaw
  have hs1Amb : s₁.ambientDim = 3 := by
    rw [hs1Frame]
    rfl
  have hBurd0 : totalBurden witnessConeState = 5 := by
    unfold totalBurden witnessConeState ViabilityConeState.ofFrame
    dsimp only
    rw [witness_residual_sqNorm_eq]
    norm_num
  have hBurd1 : totalBurden s₁ = 2 := by
    unfold totalBurden
    rw [hs1Err, hs1Dim]
    have hv : s₁.varDraw = 1 := by rw [hs1Frame]; rfl
    rw [hv]
    norm_num
  have hHead0 : viabilityHeadroom witnessConeState = 1 := by
    unfold viabilityHeadroom
    rw [hBurd0]
    unfold witnessConeState ViabilityConeState.ofFrame
    dsimp only
    norm_num
  have hHead1 : viabilityHeadroom s₁ = 4 := by
    unfold viabilityHeadroom
    rw [hBurd1]
    have hfl : s₁.floor = 2 := by rw [hs1Frame]; rfl
    have hres : s₁.reserve = 8 := by rw [hs1Frame]; rfl
    rw [hfl, hres]
    norm_num
  have hCone1 : InViabilityCone s₁ := hCone1Imp hCone0
  have hCeil : ∀ plan t, Generative.Trace clearingBirthProcess witnessConeState plan t →
      plan.length ≤ 2 := by
    intro plan t htr
    have h1 := (clearingBirth_finite_step_ceiling htr).1
    exact le_trans h1 (by decide)
  have hNoiseDim2 : (Becoming.Viability.iterMap noiseExpandStep 2 witnessConeState).dimCount = 3 := by
    exact (noiseExpandIter_fields witnessConeState 2 (by decide)).2.2.2.2.2
  have hAmbBreach :
      (witnessConeState.reserve - witnessConeState.floor - witnessConeState.residualSqErr) /
          witnessConeState.varDraw < (witnessConeState.ambientDim : ℝ) := by
    unfold witnessConeState ViabilityConeState.ofFrame
    dsimp only
    rw [witness_residual_sqNorm_eq]
    norm_num
  have hBreach2 : ¬ InViabilityCone (Becoming.Viability.iterMap noiseExpandStep 2 witnessConeState) := by
    rw [(over_expansion_breaks_viability_cone witnessConeState).2.1 2 (by decide)]
    unfold witnessConeState ViabilityConeState.ofFrame
    dsimp only
    rw [witness_residual_sqNorm_eq]
    norm_num
  have hNotNoiseKern :
      ¬ Becoming.Viability.Kernel (Becoming.detProcess noiseExpandStep)
          InViabilityCone witnessConeState :=
    ((over_expansion_breaks_viability_cone witnessConeState).2.2 hAmbBreach).2.2.2
  refine ⟨hOrtho0, witness_frameProj_eq, witness_gramSchmidtResidual_eq, witness_residual_sqNorm_eq,
    witness_residual_norm_eq, hkern, ?_, ?_, witness_birthFeature_eq,
    appendFeature_orthonormal hOrtho0 hr, ?_, hEsc.2, hElim.2.2.1, hElim.2.2.2.2, ?_, ?_,
    ?_, hHalf.2.2, hCone0, hClear, hs1Err, hs1Dim, hs1Amb, hBurd0, hBurd1, hHead0, hHead1,
    hCone1, gated_birth_strictly_improves_headroom.2.2.1 witnessConeState hCone0,
    hCeil, hNoiseDim2, hBreach2, hNotNoiseKern⟩
  · intro g x
    exact proxy_readout_blind_to_kernel witnessFrame0 g x witnessResPerp hkern
  · intro coeffs t
    exact (proxyGradTraj_trapped_in_feature_span witnessFrame0 witnessE0 coeffs hE0span).2 t
      witnessResPerp hkern
  · rw [← witness_birthFeature_eq]
    exact hEsc.1
  · intro a β x hx
    exact ((orthogonal_birth_zero_interference_on_prior_span hOrtho0 hr a β).1 x hx).2
  · intro a β
    have hEq := ((orthogonal_birth_zero_interference_on_prior_span hOrtho0 hr a β).1 witnessE0 hE0span).2
    rw [hEq]
    unfold linearHeadReadout frameReadout witnessFrame0
    rw [Fin.sum_univ_one]
    have hd : eucDot witnessE0 witnessE0 = 1 := witnessFrame0_orthonormal.1 0
    rw [hd, mul_one]
  · intro x y
    have hfl := (hHalf.2.1 x y).2
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    simpa only [h12] using hfl

/-- **Concrete Drift-Biased Ville Gating Witness (`concrete_ville_gated_birth_witness`):**
Non-trivial, observation-dependent drift-biased witness at `α = 1/4`, `η = 1/2` over `Obs = Bool`
with `K₀ = Bernoulli(3/8)` and `M = ConstructiveSynthesis.Ville.sharpVilleWealth (1/4)`:
1. `M [] = 1`, `M [true] = 4`, `M [false] = 0`, with conditional expectation `E[M₁] = 3/2 > 1 = M₀`.
2. Un-deflated `M` is NOT a supermartingale (`¬ IsNonnegSupermartingale K₀ M`) and breaks naive
   Ville already at `T = 1` with exact false-birth probability `3/8 > 1/4` (and `> 1/4` for all
   `T ≥ 1`).
3. `M` satisfies `IsDriftBiasedSupermartingale K₀ (fun _ => 1/2) M`; deflating by `(1 + 1/2)^t`
   suppresses `[true]` from `4` down to `8/3 < 4`, restores `IsNonnegSupermartingale`, and
   recovers the anytime-valid false-birth bound `≤ 1/4` across every horizon `T : ℕ`. -/
theorem concrete_ville_gated_birth_witness :
    let K₀ : List Bool → ObservationalFidelity.FinDist Bool :=
      fun _ => ConstructiveSynthesis.Ville.bernoulliDist (3 / 8) (by norm_num) (by norm_num)
    let M : List Bool → ℝ := ConstructiveSynthesis.Ville.sharpVilleWealth (1 / 4)
    let η : List Bool → ℝ := fun _ => 1 / 2
    M [] = 1 ∧
    M [true] = 4 ∧
    M [false] = 0 ∧
    (∑ o : Bool, (K₀ []).w o * M [o]) = 3 / 2 ∧
    M [] < ∑ o : Bool, (K₀ []).w o * M [o] ∧
    ¬ ConstructiveSynthesis.Ville.IsNonnegSupermartingale K₀ M ∧
    ConstructiveSynthesis.Ville.treeProb K₀
      (ConstructiveSynthesis.Ville.crossed M (1 / (1 / 4))) [] 1 = 3 / 8 ∧
    (∀ T : ℕ, 1 ≤ T →
      (1 / 4 : ℝ) < ConstructiveSynthesis.Ville.treeProb K₀
        (ConstructiveSynthesis.Ville.crossed M (1 / (1 / 4))) [] T) ∧
    OpenFrontier.NonMarkovRobustness.IsDriftBiasedSupermartingale K₀ η M ∧
    OpenFrontier.NonMarkovRobustness.deflatedProcess M η [true] = 8 / 3 ∧
    OpenFrontier.NonMarkovRobustness.deflatedProcess M η [true] < 1 / (1 / 4) ∧
    ConstructiveSynthesis.Ville.IsNonnegSupermartingale K₀
      (OpenFrontier.NonMarkovRobustness.deflatedProcess M η) ∧
    (∀ T : ℕ,
      ConstructiveSynthesis.Ville.treeProb K₀ (villeBirthTriggered M η (1 / 4)) [] T ≤ 1 / 4) := by
  intro K₀ M η
  have hM0 : M [] = 1 := rfl
  have hMT : M [true] = 4 := by
    change (if true then (1 : ℝ) / (1 / 4) else 0) = 4
    norm_num
  have hMF : M [false] = 0 := rfl
  have hExp : (∑ o : Bool, (K₀ []).w o * M [o]) = 3 / 2 := by
    rw [Fintype.sum_bool]
    change (3 / 8 : ℝ) * M [true] + (1 - 3 / 8) * M [false] = 3 / 2
    rw [hMT, hMF]
    norm_num
  have hExpGt : M [] < ∑ o : Bool, (K₀ []).w o * M [o] := by
    rw [hM0, hExp]
    norm_num
  have hNotSM : ¬ ConstructiveSynthesis.Ville.IsNonnegSupermartingale K₀ M := by
    intro hsm
    have h0 := hsm.2 []
    linarith [hExpGt]
  have hnot0 : ¬ ConstructiveSynthesis.Ville.crossed M (1 / (1 / 4)) [] := by
    change ¬ ((1 : ℝ) / (1 / 4) ≤ 1)
    norm_num
  have hnotF : ¬ ConstructiveSynthesis.Ville.crossed M (1 / (1 / 4)) [false] := by
    rintro (hc | hc)
    · exact hnot0 hc
    · change (1 : ℝ) / (1 / 4) ≤ M [false] at hc
      rw [hMF] at hc
      norm_num at hc
  have hhitT : ConstructiveSynthesis.Ville.crossed M (1 / (1 / 4)) [true] :=
    Or.inr le_rfl
  have hProb1 :
      ConstructiveSynthesis.Ville.treeProb K₀
        (ConstructiveSynthesis.Ville.crossed M (1 / (1 / 4))) [] 1 = 3 / 8 := by
    unfold ConstructiveSynthesis.Ville.treeProb
    rw [ConstructiveSynthesis.Ville.treeExp_succ]
    simp only [ConstructiveSynthesis.Ville.treeExp_zero, Fintype.sum_bool, K₀,
      ConstructiveSynthesis.Ville.bernoulliDist, ↓reduceIte, Bool.false_eq_true]
    rw [if_pos hhitT, if_neg hnotF]
    norm_num
  have hProbAll : ∀ T : ℕ, 1 ≤ T →
      (1 / 4 : ℝ) < ConstructiveSynthesis.Ville.treeProb K₀
        (ConstructiveSynthesis.Ville.crossed M (1 / (1 / 4))) [] T := by
    intro T hT
    have hmono := ConstructiveSynthesis.Ville.treeProb_crossed_mono_horizon K₀ M (1 / (1 / 4)) [] hT
    rw [hProb1] at hmono
    linarith
  have hnonneg : ∀ h, 0 ≤ M h := ConstructiveSynthesis.Ville.sharpVilleWealth_nonneg (by norm_num)
  have hbias : OpenFrontier.NonMarkovRobustness.IsDriftBiasedSupermartingale K₀ η M := by
    refine ⟨hnonneg, fun h => ?_⟩
    cases h with
    | nil =>
        rw [hExp, hM0]
        change (3 / 2 : ℝ) ≤ (1 + 1 / 2) * 1
        norm_num
    | cons o h' =>
        rw [Fintype.sum_bool]
        change (3 / 8 : ℝ) * M (o :: h') + (1 - 3 / 8) * M (o :: h') ≤ (1 + 1 / 2) * M (o :: h')
        have hnn := hnonneg (o :: h')
        linarith
  have hDefT : OpenFrontier.NonMarkovRobustness.deflatedProcess M η [true] = 8 / 3 := by
    rw [OpenFrontier.NonMarkovRobustness.deflatedProcess_cons,
      OpenFrontier.NonMarkovRobustness.driftDeflator_nil, hMT]
    change (1 / (1 + (1 / 2 : ℝ))) * 4 = 8 / 3
    norm_num
  have hDefLt : OpenFrontier.NonMarkovRobustness.deflatedProcess M η [true] < 1 / (1 / 4) := by
    rw [hDefT]
    norm_num
  have hmain := ville_gated_birth_false_trigger_bound K₀ M η
    (α := 1 / 4) (by norm_num) (fun _ => by norm_num) hbias (by rw [hM0])
  exact ⟨hM0, hMT, hMF, hExp, hExpGt, hNotSM, hProb1, hProbAll,
    hbias, hDefT, hDefLt, hmain.1, hmain.2.1⟩

/-! ## Section 5: Firewalls 1 & 2 Preservation -/

/-- Continuous hidden-residual premise: a trajectory `tr : ℕ → (Fin d → ℝ)` has zero off-frame
residual error (`gramSchmidtResidual Φ (tr t) = 0`) at all times `t : ℕ`. -/
def ZeroHiddenResidualPremise {m d : ℕ} (Φ : FeatureFrame m d) (tr : ℕ → (Fin d → ℝ)) : Prop :=
  ∀ t : ℕ, gramSchmidtResidual Φ (tr t) = 0

/-- **Firewall 1 — Rule-2 No-Green-Light for Continuous Discovery
(`continuous_discovery_no_green_light`):**
Joined directly to `Becoming.PremiseRecognition.no_green_light_from_agreement`:
1. **Temporal No-Green-Light (arbitrary observation map `obs`, including exact residual readout):**
   For any frame `Φ`, any nonzero kernel vector `v ∈ InFrameKernel Φ`, and any finite horizon `T`,
   there exist `trGood, trBad` agreeing on `0..T` such that `trGood` satisfies
   `ZeroHiddenResidualPremise Φ` eternally while `trBad` suffers positive off-frame loss
   `eucSqNorm v > 0` at every `t > T`; every sound finite-horizon monitor outputs `refutes = false`
   and verdict `.u` (never `.t`) across `0..T`.
2. **Spatial / Proxy No-Green-Light (across ALL horizons `t : ℕ`):**
   Under proxy observation `frameReadout Φ`, the constant nonzero kernel trajectory `fun _ => v`
   violates `ZeroHiddenResidualPremise Φ` at every step `t : ℕ`, yet every sound proxy monitor
   outputs `refutes = false` and verdict `.u` (never `.t`) at every `t : ℕ`. -/
theorem continuous_discovery_no_green_light {m d : ℕ}
    (Φ : FeatureFrame m d) {v : Fin d → ℝ}
    (hvKern : InFrameKernel Φ v) (hvNe : v ≠ 0) (T : ℕ) :
    (∃ trGood trBad : ℕ → (Fin d → ℝ),
      ZeroHiddenResidualPremise Φ trGood ∧
      (∀ t : ℕ, t ≤ T → trGood t = trBad t) ∧
      (∀ k : ℕ,
        gramSchmidtResidual Φ (trBad (T + 1 + k)) = v ∧
        0 < eucSqNorm (gramSchmidtResidual Φ (trBad (T + 1 + k)))) ∧
      (∀ {Obs : Type} (obs : (Fin d → ℝ) → Obs)
        (mon : Becoming.PremiseRecognition.PremiseMonitor Obs),
        Becoming.PremiseRecognition.MonitorSound (ZeroHiddenResidualPremise Φ) obs mon →
        ∀ t : ℕ, t ≤ T →
          mon.refutes (Becoming.PremiseRecognition.tracePrefix
            (Becoming.PremiseRecognition.upStreamOf obs trBad) t) = false ∧
          Becoming.PremiseRecognition.monitorVerdict mon
            (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf obs trBad) t) = .u ∧
          Becoming.PremiseRecognition.monitorVerdict mon
            (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf obs trBad) t) ≠ .t)) ∧
    (let trConst : ℕ → (Fin d → ℝ) := fun _ => v;
      (∀ t : ℕ, gramSchmidtResidual Φ (trConst t) = v ∧
        0 < eucSqNorm (gramSchmidtResidual Φ (trConst t))) ∧
      ¬ ZeroHiddenResidualPremise Φ trConst ∧
      ∀ (mon : Becoming.PremiseRecognition.PremiseMonitor (Fin m → ℝ)),
        Becoming.PremiseRecognition.MonitorSound
          (ZeroHiddenResidualPremise Φ) (frameReadout Φ) mon →
        ∀ t : ℕ,
          mon.refutes (Becoming.PremiseRecognition.tracePrefix
            (Becoming.PremiseRecognition.upStreamOf (frameReadout Φ) trConst) t) = false ∧
          Becoming.PremiseRecognition.monitorVerdict mon
            (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf (frameReadout Φ) trConst) t) = .u ∧
          Becoming.PremiseRecognition.monitorVerdict mon
            (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf (frameReadout Φ) trConst) t) ≠ .t) := by
  have hvSqPos : 0 < eucSqNorm v := by
    have hnorm := eucNorm_pos_of_ne_zero hvNe
    have hsq := eucNorm_sq v
    nlinarith
  have hresV : gramSchmidtResidual Φ v = v := gramSchmidtResidual_of_inFrameKernel hvKern
  let trGood : ℕ → (Fin d → ℝ) := fun _ => 0
  let trBad : ℕ → (Fin d → ℝ) := fun t => if t ≤ T then 0 else v
  have hGoodPrem : ZeroHiddenResidualPremise Φ trGood :=
    fun _ => gramSchmidtResidual_zero Φ
  refine ⟨⟨trGood, trBad, hGoodPrem, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    simp [trGood, trBad, ht]
  · intro k
    have hgt : ¬ (T + 1 + k ≤ T) := by omega
    have hval : trBad (T + 1 + k) = v := if_neg hgt
    rw [hval, hresV]
    exact ⟨rfl, hvSqPos⟩
  · intro Obs obs mon hsound t ht
    exact Becoming.PremiseRecognition.no_green_light_from_agreement
      (ZeroHiddenResidualPremise Φ) obs T trGood trBad hGoodPrem
      (fun s hs => by simp [trGood, trBad, hs]) mon hsound t ht
  · intro trConst
    refine ⟨fun _ => ⟨hresV, by rw [hresV]; exact hvSqPos⟩, ?_, ?_⟩
    · intro hprem
      have h0 := hprem 0
      change gramSchmidtResidual Φ v = 0 at h0
      rw [hresV] at h0
      exact hvNe h0
    · intro mon hsound t
      have hAgree : ∀ s : ℕ, s ≤ t → frameReadout Φ (trGood s) = frameReadout Φ (trConst s) := by
        intro s _
        have hzero : frameReadout Φ (0 + v) = frameReadout Φ 0 :=
          frameReadout_add_kernel Φ 0 v hvKern
        simpa [trGood, trConst] using hzero.symm
      exact Becoming.PremiseRecognition.no_green_light_from_agreement
        (ZeroHiddenResidualPremise Φ) (frameReadout Φ) t trGood trConst hGoodPrem
        hAgree mon hsound t le_rfl

/-- Concrete non-vacuous Firewall-1 instantiation on `witnessFrame0` and `witnessResPerp`. -/
theorem continuous_discovery_no_green_light_witness (T : ℕ) :
    (∃ trGood trBad : ℕ → (Fin 3 → ℝ),
      ZeroHiddenResidualPremise witnessFrame0 trGood ∧
      (∀ t : ℕ, t ≤ T → trGood t = trBad t) ∧
      (∀ k : ℕ,
        gramSchmidtResidual witnessFrame0 (trBad (T + 1 + k)) = witnessResPerp ∧
        0 < eucSqNorm (gramSchmidtResidual witnessFrame0 (trBad (T + 1 + k)))) ∧
      (∀ {Obs : Type} (obs : (Fin 3 → ℝ) → Obs)
        (mon : Becoming.PremiseRecognition.PremiseMonitor Obs),
        Becoming.PremiseRecognition.MonitorSound (ZeroHiddenResidualPremise witnessFrame0) obs mon →
        ∀ t : ℕ, t ≤ T →
          mon.refutes (Becoming.PremiseRecognition.tracePrefix
            (Becoming.PremiseRecognition.upStreamOf obs trBad) t) = false ∧
          Becoming.PremiseRecognition.monitorVerdict mon
            (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf obs trBad) t) = .u ∧
          Becoming.PremiseRecognition.monitorVerdict mon
            (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf obs trBad) t) ≠ .t)) := by
  have hvKern : InFrameKernel witnessFrame0 witnessResPerp := by
    rw [← witness_gramSchmidtResidual_eq]
    exact gramSchmidtResidual_in_kernel witnessFrame0_orthonormal witnessHiddenR
  have hvNe : witnessResPerp ≠ 0 := by
    rw [← witness_gramSchmidtResidual_eq]
    exact witness_gramSchmidtResidual_ne_zero
  exact (continuous_discovery_no_green_light witnessFrame0 hvKern hvNe T).1

/-- Stratum-1 geometric discovery predicate: orthonormal frame `Φ` and nonzero residual `r`
synthesizing an orthonormal expanded frame eliminating residual error on `r`. -/
def ContinuousDiscoveryLaw {m d : ℕ} (p : FeatureFrame m d × (Fin d → ℝ)) : Prop :=
  IsOrthonormalFrame p.1 ∧
  gramSchmidtResidual p.1 p.2 ≠ 0 ∧
  IsOrthonormalFrame (appendFeature p.1 (birthFeature p.1 p.2)) ∧
  gramSchmidtResidual (appendFeature p.1 (birthFeature p.1 p.2)) p.2 = 0

/-- **Firewall 2 — Evaluative Independence of Continuous Feature Discovery
(`continuous_discovery_respects_firewall2`):**
Joined directly to `Becoming.EvaluativeIndependence.Independent.cannot_entail`:
1. General firewall: `ContinuousDiscoveryLaw` is strictly independent of any Stratum-3 evaluative
   parameter type `V`, so whenever it is satisfiable and a rival `v₀ : V` violates `Target : V → Prop`,
   geometric feature discovery never entails `Target`.
2. Concrete non-vacuous witness (`d = 3, m = 1 → 2`): `(witnessFrame0, witnessHiddenR)` satisfies
   `ContinuousDiscoveryLaw`, yet geometric feature discovery never entails that a Stratum-3
   weighting `w : Fin 2 → ℝ` assigns positive weight to the newly born feature `Fin.last 1`. -/
theorem continuous_discovery_respects_firewall2 :
    (∀ {m d : ℕ} {V : Type} {Target : V → Prop}
      {p : FeatureFrame m d × (Fin d → ℝ)}
      (_hholds : ContinuousDiscoveryLaw p) {v₀ : V} (_hfails : ¬ Target v₀),
      Becoming.EvaluativeIndependence.Independent
          (fun (q : FeatureFrame m d × (Fin d → ℝ)) (_ : V) => ContinuousDiscoveryLaw q) ∧
      ¬ (∀ (q : FeatureFrame m d × (Fin d → ℝ)) (v : V),
          ContinuousDiscoveryLaw q → Target v)) ∧
    (ContinuousDiscoveryLaw (witnessFrame0, witnessHiddenR) ∧
      ¬ (∀ (q : FeatureFrame 1 3 × (Fin 3 → ℝ)) (w : Fin 2 → ℝ),
          ContinuousDiscoveryLaw q → 0 < w (Fin.last 1))) := by
  have hgen :
      ∀ {m d : ℕ} {V : Type} {Target : V → Prop}
        {p : FeatureFrame m d × (Fin d → ℝ)}
        (hholds : ContinuousDiscoveryLaw p) {v₀ : V} (hfails : ¬ Target v₀),
        Becoming.EvaluativeIndependence.Independent
            (fun (q : FeatureFrame m d × (Fin d → ℝ)) (_ : V) => ContinuousDiscoveryLaw q) ∧
        ¬ (∀ (q : FeatureFrame m d × (Fin d → ℝ)) (v : V),
            ContinuousDiscoveryLaw q → Target v) := by
    intro m d V Target p hholds v₀ hfails
    have hind : Becoming.EvaluativeIndependence.Independent
        (fun (q : FeatureFrame m d × (Fin d → ℝ)) (_ : V) => ContinuousDiscoveryLaw q) :=
      Becoming.EvaluativeIndependence.independent_of_dynamics ContinuousDiscoveryLaw
    exact ⟨hind, hind.cannot_entail (d := p) (v := v₀) hholds hfails⟩
  have hlawWit : ContinuousDiscoveryLaw (witnessFrame0, witnessHiddenR) :=
    ⟨witnessFrame0_orthonormal, witness_gramSchmidtResidual_ne_zero,
      appendFeature_orthonormal witnessFrame0_orthonormal witness_gramSchmidtResidual_ne_zero,
      (endogenous_birth_eliminates_residual_error witnessFrame0_orthonormal
        witness_gramSchmidtResidual_ne_zero).2.2.1⟩
  let wZeroBirth : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have hfailW : ¬ (0 < wZeroBirth (Fin.last 1)) := by
    simp [wZeroBirth]
  exact ⟨hgen, hlawWit,
    (hgen (V := Fin 2 → ℝ) (Target := fun w : Fin 2 → ℝ => 0 < w (Fin.last 1))
      hlawWit hfailW).2⟩

end FrontierB.ContinuousOntologyDiscovery
