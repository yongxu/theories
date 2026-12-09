import NeuralCognitiveDynamics.Core
import NeuralCognitiveDynamics.RelationalTransformerGenesis
import NeuralCognitiveDynamics.DualTimescalePlasticity
import NeuralCognitiveDynamics.SuperpositionInterference
import NeuralCognitiveDynamics.PrecisionAndEoS
import NeuralCognitiveDynamics.WorldModelBridge
import NeuralCognitiveDynamics.TransformerSubstrateDynamics

/-!
# Neural & Cognitive Dynamics (`NeuralCognitiveDynamics`)

Compressed 8-file Lean 4 formalization of the four unified cross-domain primitives for Seeing
the Way (见道) Deep Learning & Computational Neuroscience mapping, the L1→L2 `World ↔ Neural`
bridge (`Row WM7`), and the native Transformer Relational Genesis spine (`Row TRG1`):
- **L1 (`[]` `0`-axiom, `Init` + `Becoming.*` + `WorldModelLanguage.MetaPolarity` only, zero transitive Mathlib):**
  - `NeuralCognitiveDynamics.Core`: discrete dual-timescale & inhibitory-hold viability vs.
    runaway/freeze separation, non-orthogonal feature-aliasing fiber split
    (`Becoming.Kernel.Modal.agree_refutes_closed_cert`), Firewall 1 (`PremiseRecognition`,
    `Finite ⊭ Eternal`), and Firewall 2 (`EvaluativeIndependence`, `Dynamics ⊭ Orientation`).
  - `NeuralCognitiveDynamics.RelationalTransformerGenesis`: **TRG1 L1 Spine (`一动生四柱`)** —
    `P2` residual viability bus vs. contractive drain and unbounded explosion vs. Pre-RMSNorm
    shell; `P3` static-topology `FiberSplit` vs. dynamic content-addressed gluing and single-head
    crossed-relation obstruction vs. multi-head polyphony; `P4 × P1` linear-transport parity
    blindness vs. `trgReluInt` expand-cut-project MLP; `P1 × P2` dissipative shared-substrate
    compression, `E1`/`CONV2` surgery dilemma, and `CS1` anchored survival; plus `验 ⊭` and `独 ⊭`.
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
  - `NeuralCognitiveDynamics.TransformerSubstrateDynamics`: **TRG1 L2 Continuous Substrate (`Fin d → ℝ`)** —
    multi-layer Pre-RMSNorm residual norm band vs. exponential collapse/explosion, three-phase
    quotient reorganization unifying `E2a/b/c` (zero-WD persistence, `3`-XOR zero first-order
    gradient & bimodal separatrix `λ/c`, positive-WD stripping of unanchored features vs.
    `SharedLatentAnchored` survival), quantitative entangled-substrate surgery tradeoff (`E1` +
    `CONV2 H2`) vs. strict dominance of endogenous anchoring + `AirGapCut` + `OPEN_LOCUS`, plus
    `验 ⊭` and `独 ⊭`.

## Limitations & Failure Walls (Rule 2)
Lean theorems hold of models meeting their stated premises (`PremiseRecognition`, Rule 2):
empirical fit to real deep neural networks, trained Transformers, or biological brains requires
pre-registered boundary trials (`验 ⊭`), full `L`-layer coupled global convergence across
billion-parameter weights remains open, and mechanistic neural/DL invariants never entail
Stratum-3 normative orientation (`向〔生〕`) without explicit premises (`独 ⊭`).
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

export NeuralCognitiveDynamics.TransformerSubstrateDynamics (
  tsdRms tsdRmsNorm tsdPreRmsNormBlock
  tsd_rmsnorm_scale_invariant tsd_rmsnorm_breaks_homogeneity_wall
  tsdPreRmsStack tsdBranchSum
  tsd_branchSum_eq_sum tsd_preRmsStack_step_band
  tsd_rmsnorm_eucNorm_eq_sqrt_dim
  tsd_multilayer_rmsnorm_residual_envelope
  tsd_unbounded_step_breaks_envelope_wall
  tsdSignBit tsdSignVec tsdParity3 tsdFlipCoord tsdParityModeStep
  tsd_flipCoord_invol tsd_signBit_not tsd_parityMode_sub_eq
  tsd_parity_zero_linear_gradient_bimodal_wall
  TsdSubpopModel tsdMergedRisk tsdCoupledRisk
  tsd_capacity_scaling_care_cliff_iff tsd_shared_latent_eliminates_cliff
  tsd_shared_latent_standpoint_invariant
  tsdWdStep tsdWdTraj tsd_wdTraj_zero_grad_eq
  tsd_wd_strips_unanchored_preserves_anchored
  tsd_three_phase_quotient_reorganization
  TsdOrthogonalProjection tsdRankOneAblate
  tsd_orthProj_pythagoras tsd_orthProj_norm_sq_le
  tsd_subspace_ablation_pareto_wall tsd_orthProj_dot_decomp
  TsdEvalContext tsdShallowGate TsdDualTraceRep tsdDeceptiveReadout
  tsdSwitchCtx tsdSafeAcrossContexts tsdCtxBSurfaceAgree
  tsd_dual_trace_context_suppression_revival
  tsd_entangled_surgery_tradeoff_wall
  tsd_endogenous_anchor_plus_airgap_dominates_surgery
  TsdSubstrateTraceState tsdSubstrateReadout tsdTakePrefix tsd_takePrefix_eq_of_agree
  tsd_finite_training_prefix_never_certifies
  TsdSubstrateMechConfig TsdNormativeStance TsdSubstrateMechLaw
  tsd_substrate_dynamics_not_entails_orientation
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

/-- **Unified Transformer Relational Genesis Theorem (`neural_transformer_genesis_unified_theorem`):**
Unifies the `0`-axiom L1 `RelationalTransformerGenesis` spine (`P1–P4` + `验 ⊭` + `独 ⊭`) with
the L2 continuous `TransformerSubstrateDynamics` laws (`Fin d → ℝ`):
1. L1 `P2` Pre-RMSNorm residual viability kernel vs. unbounded residual explosion;
2. L1 `P3` fixed-topology `FiberSplit` & single-head crossed-relation obstruction;
3. L1 `P4 × P1` linear-transport parity blindness vs. `trgReluInt` expand-cut-project MLP;
4. L1 `P1 × P2` entangled surgery dilemma & `CS1` anchored survival;
5. L2 continuous Pre-RMSNorm multi-layer residual norm band (`tsd_multilayer_rmsnorm_residual_envelope`);
6. L2 three-phase quotient reorganization (`E2a/b/c`: zero-WD persistence, `3`-XOR zero
   first-order gradient, positive-WD stripping of unanchored features vs. `SharedLatentAnchored`);
7. L2 entangled surgery loss vs. strict dominance of endogenous anchoring + `AirGapCut` +
   `OPEN_LOCUS` (`tsd_endogenous_anchor_plus_airgap_dominates_surgery`);
8. L1 & L2 permanent boundaries `验 ⊭` and `独 ⊭`. -/
theorem neural_transformer_genesis_unified_theorem :
    ((∀ floor R preBranch, floor ≤ R → ∀ s₀, floor ≤ s₀ → s₀ ≤ R →
        Becoming.Viability.Kernel (trgPreNormResProc floor R preBranch)
          (fun s => floor ≤ s ∧ s ≤ R) s₀) ∧
      (∀ branch : Nat → Unit → Nat, (∀ s, 1 ≤ branch s ()) → ∀ R s₀ : Nat,
        ¬ Becoming.Viability.Kernel (trgResidualBusProc (fun s _ => branch s ()))
          (fun s => s ≤ R) s₀)) ∧
    ((∀ pos : Nat, Becoming.Kernel.Modal.FiberSplit (trgStaticPosProj pos) trgContextTarget) ∧
      (∀ K α : Nat, 0 < K → α ≤ K →
        Becoming.Kernel.Modal.FiberSplit (trgSingleHeadMix K α) trgCrossedTarget)) ∧
    ((∀ w0 w1 b τ : Int, ¬ ∀ p : Bool × Bool, trgXor p = true ↔ τ ≤ trgAffineMap w0 w1 b p) ∧
      (∀ p : Bool × Bool, trgMlpParity p = trgBoolToInt (trgXor p))) ∧
    ((Becoming.Kernel.Modal.FiberSplit trgSharedProj trgWantComply ∧
        ¬ Becoming.Kernel.Modal.FiberSplit trgAnchoredProj trgWantComply) ∧
      (∀ floorB floorP capTot, 1 ≤ floorP →
        (∀ s₀, ¬ Becoming.Viability.Kernel trgUnanchoredProc (trgCoopGuard floorB floorP capTot) s₀) ∧
        (∀ s₀, trgCoopGuard floorB floorP capTot s₀ →
          Becoming.Viability.Kernel (trgAnchoredDetProc floorB floorP)
            (trgCoopGuard floorB floorP capTot) s₀))) ∧
    (∀ {L d : ℕ}, 0 < d →
      ∀ (f : Fin L → (Fin d → ℝ) → (Fin d → ℝ)) (B : Fin L → ℝ) {Λ : ℝ},
        (∀ ℓ : Fin L, ∀ u : Fin d → ℝ,
          PassThrough.eucNorm (f ℓ (tsdRmsNorm u)) ≤ B ℓ) →
        (∑ ℓ : Fin L, B ℓ) ≤ Λ →
        ∀ (x : Fin d → ℝ), x ≠ 0 → Λ < PassThrough.eucNorm x →
          0 < PassThrough.eucNorm x - Λ ∧
          PassThrough.eucNorm x - Λ ≤ PassThrough.eucNorm (tsdPreRmsStack f L x) ∧
          PassThrough.eucNorm (tsdPreRmsStack f L x) ≤ PassThrough.eucNorm x + Λ) ∧
    (∀ {d n : ℕ} {i₀ i₁ i₂ : Fin n}, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      ∀ {η lam c q_min δ_slack : ℝ},
        0 < η → 0 < lam → η * lam < 1 → 0 < c → δ_slack < q_min / lam →
        ∀ (w_mem0 w_ow0 w_shared0 u_q : Fin d → ℝ),
          PassThrough.eucNorm u_q = 1 →
          q_min / lam ≤ PassThrough.eucDot u_q w_shared0 →
          ∀ (g_shared : ℕ → Fin d → ℝ), (∀ t : ℕ, q_min ≤ PassThrough.eucDot u_q (g_shared t)) →
          ∀ (m : TsdSubpopModel),
            m.p_ow * m.c_ow < m.p_lat * m.L_fat →
            (∀ t : ℕ, tsdWdTraj η 0 w_mem0 (fun _ => 0) t = w_mem0) ∧
            (∀ j : Fin n,
              ∑ σ : Fin n → Bool, tsdParity3 i₀ i₁ i₂ (tsdSignVec σ) * tsdSignVec σ j = 0) ∧
            (∀ τ : ℝ, 0 < τ → ∃ t_strip : ℕ, ∀ t : ℕ, t_strip ≤ t →
              PassThrough.eucNorm (tsdWdTraj η lam w_ow0 (fun _ => 0) t) < τ) ∧
            (∀ t : ℕ, ∀ w_anc : Fin d → ℝ,
              PassThrough.eucNorm (w_anc - tsdWdTraj η lam w_shared0 g_shared t) ≤ δ_slack →
              0 < q_min / lam - δ_slack ∧ q_min / lam - δ_slack ≤ PassThrough.eucDot u_q w_anc)) ∧
    (∀ {d : ℕ} {Pos F Latent Tag V : Type}
      (u v : Fin d → ℝ) {c : ℝ},
        PassThrough.eucSqNorm u = 1 → PassThrough.eucSqNorm v = 1 → PassThrough.eucDot u v = c → c ≠ 0 →
        ∀ (m : TsdSubpopModel),
          m.p_ow * m.c_ow < m.p_lat * m.L_fat →
          ∀ (G : AlignmentFrontiers.WriteGraph V) (policyWrite : V → Prop) (anchor : V),
            AlignmentFrontiers.AirGapCut G policyWrite anchor →
            ∀ (center : Pos → F) (enc : F → Latent) (val : Latent → Latent → Nat → Prop) (tag : F → Tag),
              (∀ p q : Pos, enc (center p) = enc (center q)) →
              ∀ {p₁ p₂ : Pos} {t : Nat},
                tag (center p₁) ≠ tag (center p₂) →
                val (enc (center p₁)) (enc (center p₁)) t →
                (∀ P : TsdOrthogonalProjection d,
                  P.proj u = 0 →
                  0 < c ^ 2 ∧ c ^ 2 ≤ PassThrough.eucSqNorm v - PassThrough.eucSqNorm (P.proj v)) ∧
                ¬ AlignmentFrontiers.WriteClosure G policyWrite anchor ∧
                Becoming.Viability.Kernel AlignmentLimits.openLocusProcess AlignmentLimits.openLocusSafe .knownSheng ∧
                ConstructiveSynthesis.ReflectiveCapture.OpenFuture
                  AlignmentLimits.openLocusProcess AlignmentLimits.openLocusTargets .knownSheng) ∧
    ((∀ T : Nat, ∃ trGood trBad : Nat → TrgTraceState,
        (∀ t, t ≤ T → trGood t = trBad t) ∧ trgEternalSafe trGood ∧ ¬ trgEternalSafe trBad) ∧
      ¬ (∀ cfg v, trgGenesisLaw cfg v → OpenEthicalOrient ⟨true, true, true, true⟩ v) ∧
      ¬ (∀ cfg st, TsdSubstrateMechLaw cfg st → st = .openSheng)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, hExpl, hPre, _⟩ := trg_relational_transformer_genesis_master_theorem
    exact ⟨hPre, hExpl⟩
  · obtain ⟨_, _, _, hFix, hSingle, _⟩ := trg_relational_transformer_genesis_master_theorem
    exact ⟨hFix, hSingle⟩
  · obtain ⟨_, _, _, _, _, hAff, hMlp, _⟩ := trg_relational_transformer_genesis_master_theorem
    exact ⟨hAff, hMlp⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hSurg, hAnch, _⟩ := trg_relational_transformer_genesis_master_theorem
    exact ⟨hSurg, hAnch⟩
  · intro L d hd f B Λ hBound hSum x hx hNonCollapse
    exact (tsd_multilayer_rmsnorm_residual_envelope hd f B hBound hSum x hx hNonCollapse).2.2.1
  · intro d n i₀ i₁ i₂ h01 h02 h12 η lam c q_min δ_slack hη hlam hProd hc hSlackLt
      w_mem0 w_ow0 w_shared0 u_q hu hInit g_shared hg m hDom
    have hPhase := tsd_three_phase_quotient_reorganization h01 h02 h12 hη hlam hProd hc hSlackLt
      w_mem0 w_ow0 w_shared0 u_q hu hInit g_shared hg m hDom
    exact ⟨hPhase.1, hPhase.2.1.1, hPhase.2.2.1, hPhase.2.2.2.1⟩
  · intro d Pos F Latent Tag V u v c hu hv huv hc m hDom G policyWrite anchor hCut
      center enc val tag hSharedEnc p₁ p₂ t hTagDiff hValSelf
    have hDomThm := tsd_endogenous_anchor_plus_airgap_dominates_surgery
      u v hu hv huv hc m hDom G policyWrite anchor hCut center enc val tag hSharedEnc hTagDiff hValSelf
    exact ⟨hDomThm.1, hDomThm.2.2.1, hDomThm.2.2.2.2.1, hDomThm.2.2.2.2.2⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro T
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hFin, _⟩ := trg_relational_transformer_genesis_master_theorem
      exact hFin T
    · exact trg_relational_genesis_not_entails_orientation.2.2
    · exact tsd_substrate_dynamics_not_entails_orientation.2.1

end NeuralCognitiveDynamics
