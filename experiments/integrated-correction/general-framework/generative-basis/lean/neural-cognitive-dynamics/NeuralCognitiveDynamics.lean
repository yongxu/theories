import NeuralCognitiveDynamics.Core
import NeuralCognitiveDynamics.DualTimescalePlasticity
import NeuralCognitiveDynamics.SuperpositionInterference
import NeuralCognitiveDynamics.PrecisionAndEoS
import NeuralCognitiveDynamics.WorldModelBridge

/-!
# Neural & Cognitive Dynamics (`NeuralCognitiveDynamics`)

Compressed 6-file Lean 4 formalization of the four unified cross-domain primitives for Seeing
the Way (见道) Deep Learning & Computational Neuroscience mapping, plus the L1→L2 `World ↔ Neural`
bridge (`Row WM7`):
- **L1 (`[]` `0`-axiom, `Init` + `Becoming.*` only, zero transitive Mathlib):**
  - `NeuralCognitiveDynamics.Core`: discrete dual-timescale & inhibitory-hold viability vs.
    runaway/freeze separation, non-orthogonal feature-aliasing fiber split
    (`Becoming.Kernel.Modal.agree_refutes_closed_cert`), Firewall 1 (`PremiseRecognition`,
    `Finite ⊭ Eternal`), and Firewall 2 (`EvaluativeIndependence`, `Dynamics ⊭ Orientation`).
- **L2 (Standard Lean 3 axioms `{propext, Classical.choice, Quot.sound}` via `Mathlib`):**
  - `NeuralCognitiveDynamics.DualTimescalePlasticity`: **Primitive 1** — continuous coupled
    fast-activity/ICL/STDP × slow-plasticity/homeostatic-scaling/CLS dynamics joining
    `OperationalSpace.Willems`, plus runaway positive-feedback escape and `λ = 1` freeze walls.
  - `NeuralCognitiveDynamics.SuperpositionInterference`: **Primitive 2** — finite-dimensional
    Euclidean coherence superposition bound (`RealDynamics.FrobeniusResidual`), `k`-sparse
    linear-readout separation, `EM1` cross-task gradient leakage wall, and `d = 2 < M = 3`
    continuous aliasing blindness wall.
  - `NeuralCognitiveDynamics.PrecisionAndEoS`: **Primitives 3 & 4** — continuous
    precision-weighted hierarchical predictive coding (closing `FREE-ENERGY-PRINCIPLE.md` §5
    with calibrated tube, over-precision delusion lock, zero-precision blindness, and
    `ProbabilityCore.DonskerVaradhan` `θ`-tilting bridge) + Edge-of-Stability bounded
    oscillation tube and stateful EMA/momentum lag & tracking extending
    `ConstructiveSynthesis.NonStationarySGDTrackingTheory`.
  - `NeuralCognitiveDynamics.WorldModelBridge`: **L1→L2 `WorldModelLanguage` Bridge (`Row WM7`)** —
    scales `WorldModelLanguage.NeuralToLanguage` `import Init` integer dictionaries into
    `Fin d → ℝ`, proving exact coherence lifting, linear superposition embedding, sparse readout
    recovery, and direct identification of `WML.aliasDict` with `Superposition.aliasDict`.

## Limitations & Failure Walls (Rule 2)
Lean theorems hold of models meeting their stated premises (`PremiseRecognition`, Rule 2):
empirical fit to real deep neural networks or biological brains requires pre-registered
boundary trials (`验 ⊭`), and mechanistic neural/DL invariants never entail Stratum-3 normative
orientation (`向〔生〕`) without explicit premises (`独 ⊭`).
-/

namespace NeuralCognitiveDynamics

export NeuralCognitiveDynamics.DualTimescale (
  absCoupledComp dualGainMatrix dualTimescaleNetwork
  dualTimescale_willems_kernel dualTimescale_exp_decay_run
  DualTrackingState dualTrackingStep dualTrackingEnergy
  dualTimescale_moving_target_tracking_tube
  dualTimescale_runaway_escape_wall dualTimescale_frozen_plasticity_wall
)

export NeuralCognitiveDynamics.Superposition (
  IsCoherentDictionary superpose
  superposition_interference_bound sparse_superposition_interference_bound
  sparse_linear_readout_separates cross_task_interference_update_bound
  nonorthogonal_em1_leakage_wall aliasDict aliasActiveCode aliasDistractorCode
  superposition_aliasing_blindness_wall
)

export NeuralCognitiveDynamics.PrecisionEoS (
  HierPCState hierPCStep hierPCError
  calibrated_precision_tracking_tube
  over_precision_delusion_lock_wall zero_precision_blindness_wall
  precision_donsker_varadhan_bridge
  eosGrad eos_local_overshoot_near_origin eos_bounded_oscillation_tube
  emaStep adaptive_ema_lag_delays_alarm
  MomentumState momentumStep momentum_tracking_viability_tube
)

export NeuralCognitiveDynamics.WorldModelBridge (
  intVecToReal scaledRealDict
  wmlSumIdx_cast absZ_cast eucDot_intVecToReal eucSqNorm_intVecToReal_unit
  intCoherentDict_lifts_to_real_coherent
  intSuperpose_embeds_to_real_superpose
  real_sparse_readout_recovers_int_symbol_condensation
  scaled_wml_aliasDict_eq_real
  int_aliasing_embeds_to_real_blindness_wall
)

/-- **Unified Master Theorem (`neural_cognitive_dynamics_master_theorem`):**
Unifies the `0`-axiom L1 Core (`Core`) with all 4 continuous L2 primitives (`DualTimescalePlasticity`,
`SuperpositionInterference`, `PrecisionAndEoS`):
1. L1 discrete core (viability vs runaway/freeze, aliasing fiber impossibility, Firewall 1 & 2);
2. Primitive 1 (dual-timescale Willems small-gain viability vs `γ₁γ₂ > 1` runaway & `λ = 1` freeze);
3. Primitive 2 (`k`-sparse superposition interference separation vs `EM1` leakage & aliasing blindness);
4. Primitive 3 (calibrated hierarchical predictive coding viability vs over-precision delusion lock);
5. Primitive 4 (non-convex Edge-of-Stability bounded oscillation tube despite local `η L₀ > 2`). -/
theorem neural_cognitive_dynamics_master_theorem :
    (∀ (drainMax T : Nat), ∃ trGood trBad : Nat → Becoming.PremiseRecognition.ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      Becoming.PremiseRecognition.conePlantPremise drainMax trGood) ∧
    ¬ (∀ d v, NeuralMechLaw d v → OpenEthicalOrient d v) ∧
    (∀ (α_f β_fw ε c lam R : ℝ),
      0 ≤ lam → lam ≤ 1 → (hε : 0 ≤ ε) →
      |β_fw| * (ε * |c|) ≤ (1 - |α_f|) * (1 - lam) →
      ∀ x : Fin 2 → ℝ, (1 - lam) * |x 0| + |β_fw| * |x 1| ≤ R →
      ∃ (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i)
        (hCol : ∀ j : Fin 2, ∑ i : Fin 2, v i * dualGainMatrix α_f β_fw ε c lam i j ≤ v j),
        Becoming.Viability.Kernel
          (dualTimescaleNetwork α_f β_fw ε c lam hε v hv hCol).networkProcess
          (fun z => (1 - lam) * |z 0| + |β_fw| * |z 1| ≤ R) x) ∧
    (Superposition.superpose aliasDict aliasActiveCode =
      Superposition.superpose aliasDict aliasDistractorCode) ∧
    (∀ {L : ℕ} {η ρ_min ρ_max Δ R : ℝ},
      0 < ρ_min → ρ_min ≤ ρ_max → ρ_max ≤ 1 →
      ∀ Pi : Fin (L + 1) → ℝ, (∀ ℓ : Fin (L + 1), ρ_min ≤ η * Pi ℓ ∧ η * Pi ℓ ≤ ρ_max) →
      ((∑ ℓ : Fin (L + 1), (ρ_min / (2 * ρ_max)) ^ ℓ.val) * Δ) / (ρ_min / 2) ≤ R →
      ∀ s : HierPCState (L + 1), hierPCError (ρ_min / (2 * ρ_max)) s ≤ R →
        Becoming.Viability.Kernel
          (Becoming.Viability.disturbed (hierPCStep η Pi) (fun Δy : ℝ => |Δy| ≤ Δ))
          (fun z => hierPCError (ρ_min / (2 * ρ_max)) z ≤ R) s) ∧
    (∀ {d : ℕ} {L₀ c η R : ℝ},
      0 ≤ L₀ → 0 ≤ η → 0 < c → 0 < R → (η * L₀) ^ 2 ≤ 4 * c * R ^ 2 →
      ∀ (wStar w : Fin d → ℝ), PassThrough.eucNorm (w - wStar) ≤ R →
        Becoming.Viability.Kernel
          (Becoming.Viability.disturbed
            (fun (u : Fin d → ℝ) (_ : Unit) => u - η • eosGrad L₀ c wStar u) (fun _ => True))
          (fun u => PassThrough.eucNorm (u - wStar) ≤ R) w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro drainMax T
    obtain ⟨_, _, _, hFW1, _⟩ := neural_core_l1_master_theorem
    obtain ⟨trGood, trBad, hAgree, hGood, _⟩ := hFW1 drainMax T
    exact ⟨trGood, trBad, hAgree, hGood⟩
  · exact neural_mechanics_never_entail_orientation.2.2
  · intro α_f β_fw ε c lam R hlam0 hlam1 hε hSG x hx
    let v : Fin 2 → ℝ := fun i => if i = 0 then 1 - lam else |β_fw|
    have hv : ∀ i, 0 ≤ v i := fun i => by
      fin_cases i
      · simp [v]; linarith
      · simp [v]
    have hCol : ∀ j : Fin 2, ∑ i : Fin 2, v i * dualGainMatrix α_f β_fw ε c lam i j ≤ v j := by
      intro j
      fin_cases j
      · simp [Fin.sum_univ_two, v, dualGainMatrix]; nlinarith [hSG]
      · simp [Fin.sum_univ_two, v, dualGainMatrix, abs_of_nonneg hlam0]; ring_nf; exact le_rfl
    exact ⟨v, hv, hCol, dualTimescale_willems_kernel hlam0 hlam1 hε hSG x hx⟩
  · exact superposition_aliasing_blindness_wall.2.2.1
  · intro L η ρ_min ρ_max Δ R hρ0 hρle hρ1 Pi hCalib hR s hs
    exact (calibrated_precision_tracking_tube (Nat.succ_pos L) hρ0 hρle hρ1 Pi hCalib hR).2 s hs
  · intro d L₀ c η R hL₀ hη hc hR hStab wStar w hw
    exact (eos_bounded_oscillation_tube hL₀ hη hc hR hStab wStar).2 w hw

end NeuralCognitiveDynamics
