import OpenFrontier.ConcernMorphogenesis
import OpenFrontier.EvolvingCertificatesCore
import OpenFrontier.EvolvingCertificates
import OpenFrontier.NonMarkovRobustness
import OpenFrontier.BasinSelectionFirewall
import OpenFrontier.InfiniteDimAndRecovery
import OpenFrontier.AsymmetricZhige
import RealDynamics.OperationalDichotomy

/-!
# Open Frontier Cross-Track Synthesis (`OpenFrontier.Synthesis`)

Unifies all six tracks exploring `_process/DIRECTION.md` §"What we do not know":
- `OF1` (`OpenFrontier.ConcernMorphogenesis`, `0` authored axioms, `0` Mathlib / `0` direct `Std`):
  reflux-forced pre-extinction partition splitting, emergent `Weighting.IncreasingInOwn` on
  causal-reflux closures, the `Clearing` / `EvaluativeIndependence` Firewall-2 ceiling, and an
  unbounded morphogenetic stage family.
- `OF2` (`OpenFrontier.EvolvingCertificatesCore` `0` authored axioms + `OpenFrontier.EvolvingCertificates` L2):
  cyclic async upgrade breach vs. DAG safety vs. 2-phase local bridge (`EvolvingCertificatesCore`)
  and parallel L2 synchronous hysteretic small-gain Lyapunov upgrade (`EvolvingCertificates`).
- `OF3` (`OpenFrontier.NonMarkovRobustness` L2): naive Ville false-alarm breakdown under
  non-Markovian positive drift bias `η > 0`, multiplicative deflation restoration, breakdown radius
  where drift erases signal, mixing-lag Wald–Chernoff clock inflation, and correlated-shock SGD
  tracking radius.
- `OF4` (`OpenFrontier.BasinSelectionFirewall` L2): purely structural interface knobs (`q`, `r`, `ρ`)
  shifting the bistable tipping threshold `x*(q, r, ρ)` and flipping KMR / Freidlin–Wentzell
  stochastic stability at fixed stage payoffs while preserving `EvaluativeIndependence`.
- `OF5` (`OpenFrontier.InfiniteDimAndRecovery` L2 + `PassThrough.OperationalDichotomy`):
  dimension-free base-norm / dual order-unit DPI, concrete infinite-dimensional `ℓ¹(ℕ)` Markov
  kernel & residual-stack pass-through (`l1_infinite_dim_residual_stack_passthrough`), and
  quantitative Bayesian transpose / classical Petz `ε`-recovery (`O(sqrt ε)`).
- `OF6` (`OpenFrontier.AsymmetricZhige` L2): anti-spoofing conversion-delay vs. Wald–Chernoff
  detection separation, endogenous non-rival `c₁` widening lowering 止戈 reopening thresholds,
  and the radical-asymmetry / interdependence Firewall-2 horizon.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, or `native_decide`, and depend only on Lean's standard axioms via Mathlib.
-/

namespace OpenFrontier.Synthesis

open OperationalSpace
open PassThrough

/-- **Cross-Layer `PT1` × `OF5` Same-Operator Join (`l1_infinite_dim_residual_stack_passthrough`):**
Given a list of infinite-dimensional `ℓ¹(ℕ, ℝ)` Markov kernel residual layers `(K, lam)` whose
contraction parameters sum to `≤ Λ`, constructs the concrete composed residual map
`Φ = composeResidualStack l1BaseNormSpace (layers.map toResidualLayer)` over `ℓ¹(ℕ, ℝ)` and proves:
1. `l1BaseNormSpace` admits no linear injection into any `Fin N → ℝ` (genuine infinite dimension);
2. **Lower pass-through sensitivity** (`PassThrough.OperationalDichotomy.residualStack_baseDist_uniform_floor`):
   `(1 - 2 * Λ) * baseDist ρ.val σ.val ≤ baseDist (Φ.map ρ.val) (Φ.map σ.val)`; and
3. **Upper operational DPI** on the **same composed map `Φ`** (`Φ.baseDist_vec_dpi`):
   `baseDist (Φ.map ρ.val) (Φ.map σ.val) ≤ baseDist ρ.val σ.val`. -/
structure L1MarkovResidualSpec where
  kernel : InfiniteDimAndRecovery.NatMarkovKernel
  lam : ℝ
  lam_nonneg : 0 ≤ lam
  lam_le_half : lam ≤ 1 / 2

/-- Convert an `L1MarkovResidualSpec` into a `PassThrough.ResidualLayer` on `l1BaseNormSpace`. -/
noncomputable def L1MarkovResidualSpec.toResidualLayer (s : L1MarkovResidualSpec) :
    ResidualLayer InfiniteDimAndRecovery.l1BaseNormSpace where
  channel := s.kernel.toChannel
  lam := s.lam
  lam_nonneg := s.lam_nonneg
  lam_le_half := s.lam_le_half

theorem l1_infinite_dim_residual_stack_passthrough
    (layers : List L1MarkovResidualSpec) {Λ : ℝ}
    (hSum : ((layers.map L1MarkovResidualSpec.toResidualLayer).map (fun l => l.lam)).sum ≤ Λ)
    (ρ σ : State InfiniteDimAndRecovery.l1BaseNormSpace) :
    let stack := composeResidualStack InfiniteDimAndRecovery.l1BaseNormSpace
      (layers.map L1MarkovResidualSpec.toResidualLayer)
    (¬ ∃ (N : ℕ) (T : InfiniteDimAndRecovery.L1Seq →ₗ[ℝ] (Fin N → ℝ)),
        Function.Injective T) ∧
      ((1 - 2 * Λ) * InfiniteDimAndRecovery.l1BaseNormSpace.baseDist ρ.val σ.val ≤
        InfiniteDimAndRecovery.l1BaseNormSpace.baseDist (stack.map ρ.val) (stack.map σ.val)) ∧
      (InfiniteDimAndRecovery.l1BaseNormSpace.baseDist (stack.map ρ.val) (stack.map σ.val) ≤
        InfiniteDimAndRecovery.l1BaseNormSpace.baseDist ρ.val σ.val) :=
  ⟨InfiniteDimAndRecovery.l1BaseNormSpace_infinite_dim,
   residualStack_baseDist_uniform_floor InfiniteDimAndRecovery.l1BaseNormSpace
     (layers.map L1MarkovResidualSpec.toResidualLayer) hSum ρ.val σ.val,
   (composeResidualStack InfiniteDimAndRecovery.l1BaseNormSpace
     (layers.map L1MarkovResidualSpec.toResidualLayer)).baseDist_vec_dpi ρ.val σ.val⟩

/-- **Cross-Layer `OF2` Parallel L1 + L2 Pair (`evolving_certificates_l1_l2_bridge`):**
Pairs the L1 discrete cyclic witness breach and 2-phase local bridge restoration
(`EvolvingCertificatesCore`) alongside the parallel L2 continuous cyclic Willems small-gain
breach and synchronous 2-phase hysteretic Lyapunov preservation (`EvolvingCertificates`).
Notice the two models share the clamp-then-expand architecture at different abstraction levels
rather than defining an explicit state-space simulation between them. -/
theorem evolving_certificates_l1_l2_bridge
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) (R : ℝ)
    {k1 k2 k1' k2' : ℝ}
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk1' : 0 ≤ k1') (hk2' : 0 ≤ k2')
    (hPre : k1 * k2 < 1) (hPost : k1' * k2' < 1) :
    (Becoming.Viability.Kernel (OpenFrontier.EvolvingCertificatesCore.CyclicWitness.fixedPhaseProcess .pre)
        (OpenFrontier.EvolvingCertificatesCore.jointGuard
          OpenFrontier.EvolvingCertificatesCore.CyclicWitness.cyclicModel
          OpenFrontier.EvolvingCertificatesCore.CyclicWitness.xCrit)
        (OpenFrontier.EvolvingCertificatesCore.CyclicWitness.fixedInitState .pre) ∧
      Becoming.Viability.Kernel
        (OpenFrontier.EvolvingCertificatesCore.asyncProcess
          OpenFrontier.EvolvingCertificatesCore.CyclicWitness.cyclicModel
          (OpenFrontier.EvolvingCertificatesCore.twoPhaseAllow
            OpenFrontier.EvolvingCertificatesCore.CyclicWitness.cyclicModel (fun _ _ => true)))
        (OpenFrontier.EvolvingCertificatesCore.jointGuard
          OpenFrontier.EvolvingCertificatesCore.CyclicWitness.cyclicModel
          OpenFrontier.EvolvingCertificatesCore.CyclicWitness.xCrit)
        (OpenFrontier.EvolvingCertificatesCore.CyclicWitness.fixedInitState .pre)) ∧
    ((∃ z : ℝ × ℝ,
        Becoming.Reach (Willems.crossFeedbackProcess (Willems.gainComp (3 / 2)) (Willems.gainComp (3 / 2))) x₀ z ∧
        R < Willems.smallGainStorage (Willems.gainComp (3 / 2)) (Willems.gainComp (3 / 2)) (3 / 2) (3 / 2) z) ∧
      (∀ x_init : ℝ × ℝ,
        Willems.smallGainStorage (Willems.gainComp k1) (Willems.gainComp k2) k1 k2 x_init ≤ R →
        Becoming.Viability.Kernel
          (OpenFrontier.EvolvingCertificates.twoPhaseSmallGainProcess k1 k2 k1' k2')
          (fun st => OpenFrontier.EvolvingCertificates.bridgeLyapunov k1 k2 k1' k2' st ≤ R)
          (false, (false, false), x_init))) :=
  ⟨⟨OpenFrontier.EvolvingCertificatesCore.async_cycle_breaks_naive_upgrade.1,
    OpenFrontier.EvolvingCertificatesCore.cyclic_witness_restored_by_two_phase_bridge⟩,
   ⟨(OpenFrontier.EvolvingCertificates.naive_async_cyclic_small_gain_breach_witness hx₀ R).2.1,
    fun x_init hInit =>
      (OpenFrontier.EvolvingCertificates.hysteretic_small_gain_upgrade_theorem
        hk1 hk2 hk1' hk2' hPre hPost R).2.2.2 x_init hInit |>.2⟩⟩

/-- **Unified Six-Question Open Frontier Witness (`open_frontier_six_questions_witness`):**
Simultaneously instantiates the core non-vacuous witnesses and structural firewalls across all
six open questions `OF1`–`OF6` of `_process/DIRECTION.md` §"What we do not know". -/
theorem open_frontier_six_questions_witness :
    (¬ Becoming.Kernel.Modal.ExactSummary
        OpenFrontier.ConcernMorphogenesis.refluxLive
        OpenFrontier.ConcernMorphogenesis.coarseObs ∧
      (∀ n : ℕ,
        Becoming.Kernel.Modal.ExactSummary
          (OpenFrontier.ConcernMorphogenesis.towerLive n) (fun k : ℕ => k))) ∧
    (Becoming.Viability.Kernel
        (OpenFrontier.EvolvingCertificatesCore.asyncProcess
          OpenFrontier.EvolvingCertificatesCore.CyclicWitness.cyclicModel
          (OpenFrontier.EvolvingCertificatesCore.twoPhaseAllow
            OpenFrontier.EvolvingCertificatesCore.CyclicWitness.cyclicModel (fun _ _ => true)))
        (OpenFrontier.EvolvingCertificatesCore.jointGuard
          OpenFrontier.EvolvingCertificatesCore.CyclicWitness.cyclicModel
          OpenFrontier.EvolvingCertificatesCore.CyclicWitness.xCrit)
        (OpenFrontier.EvolvingCertificatesCore.CyclicWitness.fixedInitState .pre)) ∧
    ((∀ {α η : ℝ}, 0 < α → α < 1 → 0 < η →
        ∃ (K : List Bool → ObservationalFidelity.FinDist Bool) (M : List Bool → ℝ),
          OpenFrontier.NonMarkovRobustness.IsDriftBiasedSupermartingale K (fun _ => η) M ∧
          ¬ ConstructiveSynthesis.Ville.IsNonnegSupermartingale K M) ∧
      (∀ {Obs : Type} [Fintype Obs]
        (K : List Obs → ObservationalFidelity.FinDist Obs)
        (M : List Obs → ℝ) (η : List Obs → ℝ) {α : ℝ},
        0 < α → (∀ h, 0 ≤ η h) →
        OpenFrontier.NonMarkovRobustness.IsDriftBiasedSupermartingale K η M →
        M [] ≤ 1 → ∀ T : ℕ,
        ConstructiveSynthesis.Ville.treeProb K
          (ConstructiveSynthesis.Ville.crossed
            (OpenFrontier.NonMarkovRobustness.deflatedProcess M η) (1 / α)) [] T ≤ α)) ∧
    (OpenFrontier.BasinSelectionFirewall.tippingThreshold
        OpenFrontier.BasinSelectionFirewall.fixedStageCore
        OpenFrontier.BasinSelectionFirewall.subcriticalKnobs = 16 / 21 ∧
      OpenFrontier.BasinSelectionFirewall.tippingThreshold
        OpenFrontier.BasinSelectionFirewall.fixedStageCore
        OpenFrontier.BasinSelectionFirewall.supercriticalKnobs = 1 / 7) ∧
    (¬ ∃ (N : ℕ) (T : InfiniteDimAndRecovery.L1Seq →ₗ[ℝ] (Fin N → ℝ)),
        Function.Injective T) ∧
    (OpenFrontier.AsymmetricZhige.asymmetryHorizon 2 4 1 (3 / 4) = 5 ∧
      OpenFrontier.AsymmetricZhige.asymmetryHorizon 2 4 1 (1 / 4) = 3 ∧
      ∀ x : ℝ, 0 < OpenFrontier.AsymmetricZhige.netPredationGain 2 1 1 1 4 4 (1 / 4) x) := by
  refine ⟨⟨OpenFrontier.ConcernMorphogenesis.reflux_forces_partition_split.1.1,
      fun n => (OpenFrontier.ConcernMorphogenesis.unbounded_morphogenetic_tower.1 n).1⟩,
    OpenFrontier.EvolvingCertificatesCore.cyclic_witness_restored_by_two_phase_bridge,
    ⟨fun hα0 hα1 hη => by
        obtain ⟨K, M, hbias, _, _, _, _, hnot⟩ :=
          OpenFrontier.NonMarkovRobustness.naive_ville_breaks_under_positive_drift_bias hα0 hα1 hη
        exact ⟨K, M, hbias, hnot⟩,
      fun {Obs : Type} [Fintype Obs] K M η {α} hα hη hbias hinit T =>
        (OpenFrontier.NonMarkovRobustness.deflated_ville_restores_anytime_validity
          K M η hα hη hbias hinit T).2⟩,
    ⟨OpenFrontier.BasinSelectionFirewall.concrete_fixed_payoff_interface_steering_witness.2.1,
      OpenFrontier.BasinSelectionFirewall.concrete_fixed_payoff_interface_steering_witness.2.2.1⟩,
    InfiniteDimAndRecovery.l1BaseNormSpace_infinite_dim,
    ⟨OpenFrontier.AsymmetricZhige.asymmetric_zhige_concrete_witness.2.2.1,
      OpenFrontier.AsymmetricZhige.asymmetric_zhige_concrete_witness.2.2.2.2.1,
      OpenFrontier.AsymmetricZhige.asymmetric_zhige_concrete_witness.2.2.2.2.2⟩⟩

end OpenFrontier.Synthesis
