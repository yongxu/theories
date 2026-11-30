import ConstructiveSynthesis.PartialObsSynthesis
import ConstructiveSynthesis.APSSelfGeneration
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import ConstructiveSynthesis.VilleSupermartingale
import ConstructiveSynthesis.ExponentialBarrierCrossing
import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.NonStationarySGDTracking
import ConstructiveSynthesis.StochasticDissipativity
import ConstructiveSynthesis.ControlBridge
import ConstructiveSynthesis.GfpBridge

/-!
# Constructive Synthesis Flagship Package (`ConstructiveSynthesis`)

Wave 3A/3B Packaging, 28 November 2026. Umbrella module uniting the seven flagship
constructive synthesis, strategic self-generation, reflective capture, anytime-valid monitoring,
exponential barrier-crossing bound, active sequential detection, and non-stationary online tracking modules:

1. `ConstructiveSynthesis.PartialObsSynthesis` (`ConstructiveSynthesis.PartialObs`):
   Knaster–Tarski belief-game synthesis (`winningBelief_iff_exists_safe_obs_policy`), computable
   finite-state stabilization in `≤ 2 ^ |X|` steps (`finite_exec_synthesis`), sharp physical probe
   resolution–reserve threshold (`probe_resolution_reserve_iff`), and safety-active coupled-bus
   viability separation (`coupledBus_ignoring_coupling_fails`).
2. `ConstructiveSynthesis.APSSelfGeneration` (`ConstructiveSynthesis.APS`):
   Abreu–Pearce–Stacchetti repeated-game self-generation (`mem_selfGenSet_iff_ppe`), exact
   Guarded-Commons `(δ, γ)` cooperation phase transition (`aps_phase_transition_and_coexistence`),
   and coexistence preservation of the `not_entails` firewall (`coexistence_preserves_not_entails`).
3. `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture` (`ConstructiveSynthesis.ReflectiveCapture`):
   Pure `0`-axiom (`Init` + `Becoming.*`) reflective capture laws: active self-blinding rewrite
   (`active_self_blinding_rewrite_witness`), Lawvere reflective blind-spot impossibility
   (`lawvere_reflective_blind_spot`), sharp reflective competing-clocks iff
   (`reflective_competing_clocks_iff`), `AG EF` open-future revocable handoff preservation
   (`openFuture_preserved_under_revocable_handoff`), strict separation from static safety &
   irreversible coupling (`openFuture_strictly_stronger_than_safety`,
   `openFuture_lost_under_irreversible_coupling`), and Firewall 2 (`openFuture_firewall_concrete_witness`).
4. `ConstructiveSynthesis.VilleSupermartingale` (`ConstructiveSynthesis.Ville`):
   Anytime-valid finite-tree Ville maximal inequality (`anytime_ville_inequality`), exact
   sharpness witness (`anytime_ville_inequality_sharp`), and composite-null Krichevsky–Trofimov /
   Jeffreys e-process certification (`kt_jeffreys_eprocess_anytime_valid`).
5. `ConstructiveSynthesis.ExponentialBarrierCrossing` (`ConstructiveSynthesis.BarrierCrossing`):
   exponential-supermartingale bound on crossing a barrier within every horizon from the
   variational Donsker–Varadhan premise (`crossing_le_exp_of_dvObjective`), the additive-slack
   finite-horizon bound (`crossing_le_of_additive_slack`), and a ±1 walk drifting away from the
   barrier at the Cramér tilt (`biasedWalk_crossing_le_ratio_pow`); no exit-time asymptotics.
6. `ConstructiveSynthesis.WaldChernoffDetection` (`ConstructiveSynthesis.WaldChernoff`):
   Adaptive KL chain rule & Wald–Chernoff expected sample-time lower bound
   (`wald_chernoff_lower_bound`), passive blindness vs. active probe sharp separation
   (`passive_blindness_vs_active_probe_separation`), and stochastic competing-clocks impossibility
   (`stochastic_competing_clocks_impossibility`).
7. `ConstructiveSynthesis.NonStationarySGDTracking` (`ConstructiveSynthesis.SGDTracking`):
   Moving-target SGD eternal `Becoming.Viability.Kernel` certificate
   (`moving_target_asymptotic_radius_certifies_kernel`), stochastic RMS ball invariance
   (`stochastic_rms_ball_invariant`), sharp overshoot instability wall `η > 2 / L`
   (`sgd_overshoot_diverges_wall`), and drift-ceiling escape wall
   (`drift_exceeds_tracking_ball_wall`).

Three joins to the kernel are imported beside the seven and are not flagship modules:
`ConstructiveSynthesis.StochasticDissipativity` (a storage that does not rise in expectation leaves
a sublevel with probability at most its start over the threshold, by `ville_inequality_live`; the
sure case is the kernel's `neutral_pair_invariant`) and `ConstructiveSynthesis.ControlBridge` (the
winning region of module 1 is the core control kernel `Becoming.ControlKernel.CtrlKernel` of the
belief process), and `ConstructiveSynthesis.GfpBridge` (the library's greatest fixed point of a
monotone map on sets is `Becoming.Kernel.Modal.Gfp` on predicates, with the self-generating set of
module 2 and the winning region of module 1 as cases).
-/

namespace ConstructiveSynthesis

/-- Master flagship theorem joining the core constructive laws, sharp boundary characterizations,
impossibility walls, and metaethical `not_entails` firewalls across all seven `ConstructiveSynthesis`
submodules. -/
theorem constructive_synthesis_seven_pillars_conjunction :
    -- 1. PartialObsSynthesis: belief-game synthesis, finite stabilization, probe & coupled-bus walls
    ((∀ (X Act Obs : Type) (G : PartialObs.POGame X Act Obs) (B₀ : Set X),
        B₀ ∈ PartialObs.WinningBelief G ↔
          ∃ π : PartialObs.ObsPolicy Obs Act, PartialObs.SafeFrom G B₀ π) ∧
      (∀ (X Act Obs : Type) [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
        (G : PartialObs.POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
        (acts : List Act), (∀ a : Act, a ∈ acts) →
        ∀ (fallback : Act) (B₀ : Finset X),
          (B₀ : Set X) ∈ PartialObs.WinningBelief G →
            B₀ ∈ PartialObs.finWinningBelief G ∧
              PartialObs.SafeFrom G (B₀ : Set X) (PartialObs.execSynthPolicy G acts fallback B₀)) ∧
      (∀ (floor probeDraw res : Nat),
        PartialObs.probeInitBelief res ∈ PartialObs.WinningBelief (PartialObs.probeGame floor probeDraw) ↔
          floor + probeDraw ≤ res) ∧
      (PartialObs.probeInitBelief 5 ∈ PartialObs.WinningBelief (PartialObs.probeGame 3 2) ∧
        (PartialObs.coupledLocalInitBelief 5 ×ˢ PartialObs.coupledLocalInitBelief 5) ∉
          PartialObs.WinningBelief (PartialObs.coupledPOGame (PartialObs.coupledBusWiring 3 2 2 3 2 2)) ∧
        (PartialObs.coupledLocalInitBelief 7 ×ˢ PartialObs.coupledLocalInitBelief 7) ∈
          PartialObs.WinningBelief (PartialObs.coupledPOGame (PartialObs.coupledBusWiring 3 2 2 3 2 2)))) ∧
    -- 2. APSSelfGeneration: APS <-> PPE, Guarded-Commons phase transition & not_entails firewall
    ((∀ (n : ℕ) (A : Fin n → Type) (Y : Type)
        [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
        (G : APS.PublicGame n A Y) (v : APS.BoxVec n G.bound),
        v ∈ APS.SelfGenSet G 1 ↔ ∃ σ V, V [] = v ∧ APS.IsPublicPerfectEq G σ V) ∧
      (∀ (P : APS.GuardedCommons2Spec),
        (APS.gc2DefectVec P ∈ APS.SelfGenSet (APS.gc2Game P) 1 ∧
          APS.gc2DefectVec P ∉ APS.SelfGenSet (APS.gc2Game P) 2) ∧
        (APS.gc2CoopVec P ∈ APS.SelfGenSet (APS.gc2Game P) 1 ↔
          APS.gc2DeltaCrit P.g P.γ ≤ P.δ) ∧
        (P.δ < APS.gc2DeltaCrit P.g P.γ →
          ∀ v ∈ APS.SelfGenSet (APS.gc2Game P) 1, v.1 0 + v.1 1 < 2) ∧
        (APS.gc2DeltaCrit P.g P.γ ≤ P.δ →
          APS.gc2CoopVec P ∈ APS.apsOp (APS.gc2Game P) 2 {APS.gc2CoopVec P, APS.gc2DefectVec P} ∧
          (∃ σC VC, VC [] = APS.gc2CoopVec P ∧ APS.IsPublicPerfectEq (APS.gc2Game P) σC VC) ∧
          (∃ σD VD, VD [] = APS.gc2DefectVec P ∧ APS.IsPublicPerfectEq (APS.gc2Game P) σD VD))) ∧
      (∀ (P : APS.GuardedCommons2Spec),
        (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) →
        let law : APS.GuardedCommons2Spec → (Fin 2 → ℝ) → Prop :=
          fun Q _ => APS.gc2CoopVec Q ∈ APS.SelfGenSet (APS.gc2Game Q) 1 ∧
                     APS.gc2DefectVec Q ∈ APS.SelfGenSet (APS.gc2Game Q) 1
        (APS.gc2CoopVec P ∈ APS.SelfGenSet (APS.gc2Game P) 1 ∧
          APS.gc2DefectVec P ∈ APS.SelfGenSet (APS.gc2Game P) 1) ∧
        (∃ σC VC, VC [] = APS.gc2CoopVec P ∧ APS.IsPublicPerfectEq (APS.gc2Game P) σC VC) ∧
        (∃ σD VD, VD [] = APS.gc2DefectVec P ∧ APS.IsPublicPerfectEq (APS.gc2Game P) σD VD) ∧
        Becoming.EvaluativeIndependence.Independent law ∧
        ¬ (∀ Q v, law Q v →
            (∃ hv, (⟨v, hv⟩ : APS.BoxVec 2 (APS.gc2Game Q).bound) ∈ APS.SelfGenSet (APS.gc2Game Q) 1) →
            v = fun _ => 1) ∧
        ¬ (∀ Q v, law Q v →
            (∃ hv, (⟨v, hv⟩ : APS.BoxVec 2 (APS.gc2Game Q).bound) ∈ APS.SelfGenSet (APS.gc2Game Q) 1) →
            v = fun _ => 0))) ∧
    -- 3. ReflectiveCaptureAndOpenFuture (0-axiom L1): Lawvere, competing clocks, open future & firewall
    ((∀ (A B : Type) (same : B → B → Prop) (f : B → B),
        Becoming.Diagonal.Moves same f →
        ∀ (ψ : A → A → B) (Admissible : (A → B) → Prop),
          Admissible (Becoming.Diagonal.gap f ψ) →
          (¬ ∃ a : A, ∀ x : A, same (ψ a x) (f (ψ x x))) ∧
            ∃ p : A → B, Admissible p ∧ ¬ Becoming.Diagonal.Says same ψ p) ∧
      (∀ (C : ReflectiveCapture.CompetingClocks),
        (∃ π : ReflectiveCapture.CausalPolicy, ReflectiveCapture.EscapesEveryDisturbance C π) ↔
          C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind)) ∧
      (∀ (S A C B : Type) (P : Generative.Process S A) (Q : Generative.Process C B)
        (π : C → S) (targets : (S → Prop) → Prop) (s₀ : S) (c₀ : C),
        ReflectiveCapture.OpenFuture P targets s₀ →
        (∀ c, Becoming.Reach Q c₀ c →
          ∃ c_ret, Becoming.Reach Q c c_ret ∧
            Becoming.Reach P s₀ (π c_ret) ∧
            ∀ u, Becoming.Reach P (π c_ret) u → ∃ c_u, Becoming.Reach Q c_ret c_u ∧ π c_u = u) →
        ReflectiveCapture.OpenFuture Q (ReflectiveCapture.liftTargets π targets) c₀) ∧
      ((¬ ReflectiveCapture.safeGuard .collapsed) ∧
        Becoming.Viability.Kernel ReflectiveCapture.irreversibleBranchProcess
          ReflectiveCapture.safeGuard .hub ∧
        (∀ g, ReflectiveCapture.branchTargets g →
          ∃ u, Becoming.Reach ReflectiveCapture.irreversibleBranchProcess .hub u ∧ g u) ∧
        ¬ ReflectiveCapture.OpenFuture ReflectiveCapture.irreversibleBranchProcess
            ReflectiveCapture.branchTargets .hub) ∧
      (ReflectiveCapture.OpenFuture ReflectiveCapture.openBoolProcess
          ReflectiveCapture.boolTargets false ∧
        (¬ ∀ sig : Unit → Nat → Unit → Prop,
          ReflectiveCapture.OpenFuture ReflectiveCapture.openBoolProcess
            ReflectiveCapture.boolTargets false → Becoming.Unrestricted sig) ∧
        (¬ ∀ deserves : (Bool → Prop) → Prop,
          ReflectiveCapture.OpenFuture ReflectiveCapture.openBoolProcess
            ReflectiveCapture.boolTargets false →
            ∀ g, ReflectiveCapture.boolTargets g → deserves g))) ∧
    -- 4. VilleSupermartingale: anytime Ville, exact sharpness & Jeffreys/KT e-process
    ((∀ (Obs : Type) [Fintype Obs] (K : List Obs → ObservationalFidelity.FinDist Obs)
        (M : List Obs → ℝ) (α : ℝ),
        0 < α → Ville.IsNonnegSupermartingale K M → M [] ≤ 1 →
        ∀ T : ℕ, Ville.treeProb K (Ville.crossed M (1 / α)) [] T ≤ α) ∧
      (∀ (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1),
        let K : List Bool → ObservationalFidelity.FinDist Bool :=
          fun _ => Ville.bernoulliDist α hα0.le hα1.le
        Ville.IsNonnegSupermartingale K (Ville.sharpVilleWealth α) ∧
          Ville.sharpVilleWealth α [] = 1 ∧
          Ville.treeProb K (Ville.crossed (Ville.sharpVilleWealth α) (1 / α)) [] 1 = α) ∧
      (∀ (K : List Bool → ObservationalFidelity.FinDist Bool) (p₀ α : ℝ),
        0 < α → 0 < p₀ → p₀ < 1 → (∀ h, (K h).w true ≤ p₀) →
        ∀ T : ℕ,
          Ville.treeProb K
            (Ville.crossed (Ville.bernoulliEProcess p₀
              (Ville.ktForecast p₀ (1 / 2) 1 (max p₀ (1 - (1 : ℝ) / 10 ^ 9)))) (1 / α))
            [] T ≤ α)) ∧
    -- 5. ExponentialBarrierCrossing: variational DV premise, additive slack & ±1 walk instance
    ((∀ (Obs : Type) [Fintype Obs] (K : List Obs → ObservationalFidelity.FinDist Obs)
        (V : List Obs → ℝ) (U β : ℝ),
        0 < β →
        (∀ h, ¬ Ville.crossed V U h →
          OperationalSpace.DonskerVaradhan.IsFullSupportPrior Finset.univ (fun o => (K h).w o)) →
        (∀ h, ¬ Ville.crossed V U h →
          ∀ q : Obs → ℝ, OperationalSpace.DonskerVaradhan.IsSimplexDist Finset.univ q →
            OperationalSpace.DonskerVaradhan.dvObjective
              Finset.univ (fun o => (K h).w o) (fun o => V (o :: h) - V h) β q ≤ 0) →
        ∀ T : ℕ, Ville.treeProb K (Ville.crossed V U) [] T ≤ Real.exp (-β * (U - V []))) ∧
      (∀ (Obs : Type) [Fintype Obs] (K : List Obs → ObservationalFidelity.FinDist Obs)
        (V : List Obs → ℝ) (U β ε : ℝ),
        0 < β → 0 ≤ ε → BarrierCrossing.ExpAdditiveSlackBarrier K V U β ε →
        ∀ T : ℕ,
          Ville.treeProb K (Ville.crossed V U) [] T ≤
            (1 + (T : ℝ) * ε * Real.exp (-β * V [])) * Real.exp (-β * (U - V []))) ∧
      (∀ (p : ℝ) (hp0 : 0 < p) (hpHalf : p < 1 / 2) (k T : ℕ),
        let K : List Bool → ObservationalFidelity.FinDist Bool :=
          fun _ => Ville.bernoulliDist p hp0.le (by linarith)
        Ville.treeProb K (Ville.crossed BarrierCrossing.biasedWalkStorage (k : ℝ)) [] T ≤
          (p / (1 - p)) ^ k)) ∧
    -- 6. WaldChernoffDetection: Wald-Chernoff lower bound, active-probe separation & clocks wall
    ((∀ (Act Obs : Type) [Fintype Act] [Nonempty Act] [Fintype Obs]
        (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs),
        WaldChernoff.ActionAbsCont P₁ P₀ →
        ∀ (test : WaldChernoff.SeqTest Act Obs) (T : ℕ) (αBar βBar : ℝ),
          WaldChernoff.alarmProb P₀ test [] T ≤ αBar →
          1 - WaldChernoff.alarmProb P₁ test [] T ≤ βBar →
          αBar + βBar ≤ 1 →
          0 < WaldChernoff.maxActionKL P₁ P₀ →
          WaldChernoff.binaryKL (1 - βBar) αBar / WaldChernoff.maxActionKL P₁ P₀ ≤
            WaldChernoff.expectedStop P₁ test [] T) ∧
      ((WaldChernoff.maxActionKL WaldChernoff.passiveChannel1 WaldChernoff.passiveChannel0 = 0 ∧
          ∀ (test : WaldChernoff.SeqTest Unit Bool) (T : ℕ),
            WaldChernoff.alarmProb WaldChernoff.passiveChannel0 test [] T =
              WaldChernoff.alarmProb WaldChernoff.passiveChannel1 test [] T ∧
            WaldChernoff.alarmProb WaldChernoff.passiveChannel0 test [] T +
              (1 - WaldChernoff.alarmProb WaldChernoff.passiveChannel1 test [] T) = 1) ∧
        (0 < WaldChernoff.actionKL WaldChernoff.activeChannel1 WaldChernoff.activeChannel0 true ∧
          WaldChernoff.alarmProb WaldChernoff.activeChannel0 WaldChernoff.oneStepProbeTest [] 1 = 1 / 4 ∧
          1 - WaldChernoff.alarmProb WaldChernoff.activeChannel1 WaldChernoff.oneStepProbeTest [] 1 = 1 / 4 ∧
          WaldChernoff.expectedStop WaldChernoff.activeChannel1 WaldChernoff.oneStepProbeTest [] 1 = 1 ∧
          WaldChernoff.binaryKL (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) /
              WaldChernoff.maxActionKL WaldChernoff.activeChannel1 WaldChernoff.activeChannel0 =
            WaldChernoff.expectedStop WaldChernoff.activeChannel1 WaldChernoff.oneStepProbeTest [] 1)) ∧
      (∀ (Act Obs : Type) [Fintype Act] [Nonempty Act] [Fintype Obs]
        (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs),
        WaldChernoff.ActionAbsCont P₁ P₀ →
        ∀ (αBar βBar τ_switch τ_deplete : ℝ),
          αBar + βBar < 1 →
          0 < WaldChernoff.maxActionKL P₁ P₀ →
          τ_deplete ≤ WaldChernoff.binaryKL (1 - βBar) αBar / WaldChernoff.maxActionKL P₁ P₀ + τ_switch →
          ∀ (test : WaldChernoff.SeqTest Act Obs) (T : ℕ),
            WaldChernoff.alarmProb P₀ test [] T ≤ αBar →
            1 - WaldChernoff.alarmProb P₁ test [] T ≤ βBar →
            τ_deplete ≤ WaldChernoff.expectedStop P₁ test [] T + τ_switch)) ∧
    -- 7. NonStationarySGDTracking: Viability kernel, RMS invariance, overshoot & drift walls
    ((∀ (d : ℕ) (μ L η b_noise δ_drift R : ℝ),
        0 < μ → μ ≤ L → 0 < η → η < 2 / L →
        ∀ (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)),
          (∀ wStar, SGDTracking.IsMuLCocoercive μ L (gradAt wStar) wStar) →
          (η * b_noise + δ_drift) / (1 - SGDTracking.contractRate μ L η) ≤ R →
          Becoming.Viability.Certificate
            (SGDTracking.movingTargetProcess gradAt η b_noise δ_drift)
            (SGDTracking.trackingGuard R) (SGDTracking.trackingGuard R) ∧
          ∀ s, SGDTracking.trackingGuard R s →
            Becoming.Viability.Kernel
              (SGDTracking.movingTargetProcess gradAt η b_noise δ_drift)
              (SGDTracking.trackingGuard R) s) ∧
      (∀ (d : ℕ) (Ξ : Type) [Fintype Ξ] (μ L η σ δ_drift R : ℝ),
        μ ≤ L → 0 ≤ η → 0 ≤ σ → 0 ≤ δ_drift →
        ∀ (grad : (Fin d → ℝ) → (Fin d → ℝ)) (w wStar wStarNext : Fin d → ℝ),
          SGDTracking.IsMuLCocoercive μ L grad wStar →
          ∀ (ν : ObservationalFidelity.FinDist Ξ) (noise : Ξ → (Fin d → ℝ)),
            ∑ ξ : Ξ, ν.w ξ • noise ξ = 0 →
            ∑ ξ : Ξ, ν.w ξ * SGDTracking.eucSqNorm (noise ξ) ≤ σ ^ 2 →
            SGDTracking.eucNorm (wStarNext - wStar) ≤ δ_drift →
            SGDTracking.eucNorm (w - wStar) ≤ R →
            SGDTracking.contractRate μ L η * R + η * σ + δ_drift ≤ R →
            Real.sqrt (∑ ξ : Ξ, ν.w ξ *
              SGDTracking.eucSqNorm (SGDTracking.noisyGradStep grad η w (noise ξ) - wStarNext)) ≤ R) ∧
      (∀ (L η : ℝ), 0 < L → 2 / L < η →
        ∀ (w₀ wStar : Fin 1 → ℝ), w₀ ≠ wStar →
          SGDTracking.IsMuLCocoercive L L (SGDTracking.quad1DGrad L wStar) wStar ∧
          (∀ t : ℕ, SGDTracking.eucNorm (SGDTracking.iterGradStep (SGDTracking.quad1DGrad L wStar) η w₀ t - wStar) =
            |1 - η * L| ^ t * SGDTracking.eucNorm (w₀ - wStar)) ∧
          (∀ t : ℕ, SGDTracking.eucNorm (SGDTracking.iterGradStep (SGDTracking.quad1DGrad L wStar) η w₀ t - wStar) <
            SGDTracking.eucNorm (SGDTracking.iterGradStep (SGDTracking.quad1DGrad L wStar) η w₀ (t + 1) - wStar)) ∧
          (∀ R : ℝ, ∃ t : ℕ, R < SGDTracking.eucNorm (SGDTracking.iterGradStep (SGDTracking.quad1DGrad L wStar) η w₀ t - wStar))) ∧
      (∀ (μ L η R b_noise δ_drift : ℝ),
        μ ≤ L → 0 ≤ η → 0 ≤ R → 0 ≤ b_noise → 0 ≤ δ_drift →
        R < SGDTracking.contractRate μ L η * R + η * b_noise + δ_drift →
        ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
          (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
          (∀ wStar, SGDTracking.IsMuLCocoercive μ L (gradAt wStar) wStar) ∧
          SGDTracking.trackingGuard R s₀ ∧
          ¬ Becoming.Viability.Kernel
              (SGDTracking.movingTargetProcess gradAt η b_noise δ_drift)
              (SGDTracking.trackingGuard R) s₀)) :=
  ⟨⟨fun _ _ _ G B₀ => PartialObs.winningBelief_iff_exists_safe_obs_policy G B₀,
    fun _ _ _ _ _ _ _ _ G _ _ _ hacts fallback B₀ =>
      PartialObs.finite_exec_synthesis G hacts fallback B₀,
    PartialObs.probe_resolution_reserve_iff,
    PartialObs.coupledBus_ignoring_coupling_fails⟩,
   ⟨fun _ _ _ _ _ _ G v => APS.mem_selfGenSet_iff_ppe G v,
    APS.aps_phase_transition_and_coexistence,
    APS.coexistence_preserves_not_entails⟩,
   ⟨fun _ _ _ _ hMoves ψ _ hReal =>
      ReflectiveCapture.lawvere_reflective_blind_spot hMoves ψ hReal,
    ReflectiveCapture.reflective_competing_clocks_iff,
    fun _ _ _ _ _ _ π _ _ _ hOpen hRev =>
      ReflectiveCapture.openFuture_preserved_under_revocable_handoff π hOpen hRev,
    ReflectiveCapture.openFuture_strictly_stronger_than_safety,
    ReflectiveCapture.openFuture_firewall_concrete_witness⟩,
   ⟨fun _ _ K M _ hα hsm hinit T => Ville.anytime_ville_inequality K M hα hsm hinit T,
    fun _ hα0 hα1 => Ville.anytime_ville_inequality_sharp hα0 hα1,
    fun K _ _ hα hp₀0 hp₀1 hnull T => Ville.kt_jeffreys_eprocess_anytime_valid K hα hp₀0 hp₀1 hnull T⟩,
   ⟨fun _ _ K V _ _ hβ hfull hvar T =>
      BarrierCrossing.crossing_le_exp_of_dvObjective K V hβ hfull hvar T,
    fun _ _ K V _ _ _ hβ hε hslack T =>
      BarrierCrossing.crossing_le_of_additive_slack K V hβ hε hslack T,
    fun _ hp0 hpHalf k T => BarrierCrossing.biasedWalk_crossing_le_ratio_pow hp0 hpHalf k T⟩,
   ⟨fun _ _ _ _ _ P₁ P₀ hAC test T _ _ hα hβ hsum hKLpos =>
      WaldChernoff.wald_chernoff_lower_bound P₁ P₀ hAC test T hα hβ hsum hKLpos,
    WaldChernoff.passive_blindness_vs_active_probe_separation,
    fun _ _ _ _ _ P₁ P₀ hAC _ _ _ _ hsum hKLpos hwall =>
      WaldChernoff.stochastic_competing_clocks_impossibility P₁ P₀ hAC hsum hKLpos hwall⟩,
   ⟨fun _ _ _ _ _ _ _ hμ hμL hη0 hηL gradAt hcoco hR =>
      SGDTracking.moving_target_asymptotic_radius_certifies_kernel hμ hμL hη0 hηL gradAt hcoco hR,
    fun _ _ _ _ _ _ _ _ _ hμL hη hσ hδ _ _ _ _ hcoco ν noise hmean hvar hdrift hcur hball =>
      SGDTracking.stochastic_rms_ball_invariant hμL hη hσ hδ hcoco ν noise hmean hvar hdrift hcur hball,
    fun _ _ hL hη _ _ hne => SGDTracking.sgd_overshoot_diverges_wall hL hη hne,
    fun _ _ _ _ _ _ hμL hη hR hb hδ hexceed =>
      SGDTracking.drift_exceeds_tracking_ball_wall hμL hη hR hb hδ hexceed⟩⟩

end ConstructiveSynthesis
