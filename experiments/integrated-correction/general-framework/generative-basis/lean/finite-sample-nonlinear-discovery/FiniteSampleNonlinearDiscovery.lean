import FiniteSampleNonlinearDiscovery.SampleRankDriftCone
import FiniteSampleNonlinearDiscovery.FiniteSampleSpectralGap
import FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall
import Becoming.FinitePrefixFirewall

/-!
# Finite-Sample Nonlinear Discovery (`FiniteSampleNonlinearDiscovery`, Row `FSD1`)

Phase 2 Verified (`leanprover/lean4:v4.30.0-rc2` `-DwarningAsError=true`: L1 `SampleRankDriftCone` `[]` `0`-axiom `Init`-only + L2 `Std 3` `FiniteSampleSpectralGap`, `ExponentialDegreeAndDriftWall`, & root barrel). Zero `UniversalKernel` / `QuantumOperatorLayer` imports; zero
`sorry` / `admit` / `axiom` / `unsafe` / `lemma` / `private` / `class` / `instance`; zero
`MARKET_WORDS`; zero Gate 3c `firewall` identifiers; zero Gate 2 unused `_h...` premises.

Unified root barrel closing the `CCE1` (population-only continuous emergence) × `ECU1`
(fixed-subspace epistemic concern) × `08-METHOD` Item 7 (finite-sample nonlinear discovery under
moving targets) gap by integrating three modules:
1. `FiniteSampleNonlinearDiscovery.SampleRankDriftCone` (L1 pure `Init`-only, `0` axioms `[]`,
   zero `Mathlib`): discrete four-way phase cone coupling sample count `N`, target/probe rank
   `(r, rReq, d, deg)`, drift cadence `k`, and probe draw against reserve inflow and `safeFloor`,
   proving `probe_cadence_outrun_by_drift_wall`, `adaptive_rank_undershoot_backfire`,
   `rank_overshoot_drain_wall`, `subthreshold_sample_noise_wall`, and constructive
   `Becoming.Viability.Kernel` / `Modal.Gfp` survival (`feasible_discovery_cone_preserves_viability`).
2. `FiniteSampleNonlinearDiscovery.FiniteSampleSpectralGap` (L2 Mathlib `Std 3`): quantitative
   symmetric Rayleigh spectral-gap survival (`rayleigh_gap_survives_of_two_mul_perturb_lt`,
   `subspace_alignment_preserved`, `top_eigenvector_alignment_preserved`), finite-support Markov /
   Chebyshev sample concentration floor `N_crit(gap, δ)` (`avg_uncorrelated_frobSqNorm_decay`,
   `finite_sample_chebyshev_nCrit`, `cone_and_nCrit_joint_certificate`), and inhabited countermodel
   `subthreshold_sample_noise_inverts_top_eigendirection`.
3. `FiniteSampleNonlinearDiscovery.ExponentialDegreeAndDriftWall` (L2 Mathlib `Std 3`): degree-`d`
   hypercube Walsh orthogonality, `2 ^ d` `L²` approximation floor, `< 2 ^ (d - 1)` undersampling
   parity ambiguity, quantitative Pinsker (`2 * TV ≤ √(2 * KL)`) & Le Cam `Ω(2 ^ (d - 1))` sample
   lower bound (`degree_d_hypercube_lecam_sample_floor`), moving-target SGD tracking corridor vs.
   `v * k > gapMargin` drift outrun (`drift_velocity_cadence_outruns_gap_margin`,
   `feasible_tracking_corridor_half_margin`), reserve cadence squeeze
   (`probe_draw_vs_drift_squeeze_boundary`), and inhabited five-regime configuration witnesses
   (`four_way_sample_degree_drift_reserve_wall`).

## Limitations & Failure Walls (Rule 2)
What is not proved:
1. Empirical correspondence between finite-dimensional discrete/Euclidean/Walsh-hypercube/star-cocoercive
   moving-target models and real-world trained neural networks, continuous unbounded data streams, or
   high-dimensional nonconvex optimization trajectories remains outside the formal proofs (Rule 2
   empirical correspondence boundary).
2. Finite passing trajectory prefixes never certify eternal viability or safety
   (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`, `DiscoveryModelWorldWall`).
3. Purely dynamical, spectral, information-theoretic, or reserve-viability invariants never entail
   normative or ethical selections (`独 ⊭`, `DiscoveryEvaluativeBoundary`, `ParamIndep.cannot_entail`).
4. Sufficient cone and tracking-corridor conditions (`FeasibleCone`, `FourWayFeasibleCone`,
   `nCrit`, `v * k ≤ gapMargin / 2`) do not assert necessity outside their stated hypotheses, and
   explicit failure walls exhibit breakdowns under sample starvation, degree explosion, sub-rank
   backfire, drift-speed overflow, and reserve squeeze.
-/

namespace FiniteSampleNonlinearDiscovery

open Becoming
open Becoming.Kernel.Modal

/-! ## §1. Model–World (`验 ⊭`) & Evaluative (`独 ⊭`) Boundary Structures -/

/-- Infinite trace of discrete four-way discovery states. -/
def DiscoveryTrace : Type := Nat → DiscoveryState

/-- Finite `T`-step observation prefix extracted from a `DiscoveryTrace`. -/
def discoveryPrefix (T : Nat) (tr : DiscoveryTrace) : Fin T → DiscoveryState :=
  fun i => tr i.1

/-- Eternal viability along a discovery trace under four-way configuration `p` and threshold `maxResidual`. -/
def EternallyViableTrace (p : FourWayPhaseParams) (maxResidual : Nat) (tr : DiscoveryTrace) : Prop :=
  ∀ t : Nat, ViableGuard p maxResidual (tr t)

/-- Constant viable baseline trace starting and remaining at `viableStartState`. -/
def constantViableTrace : DiscoveryTrace :=
  fun _ => viableStartState

/-- Trace matching `viableStartState` across `[0, T)` and switching to the `driftOutrunParams`
breach orbit thereafter (`t = T` reaches cycle `6`, breaching `maxResidual = 5`). -/
def delayedDriftBreachTrace (T : Nat) : DiscoveryTrace :=
  fun t =>
    if t < T then viableStartState
    else discoveryOrbit driftOutrunParams viableStartState (t - T + 6)

/-- Named Prop-witness certifying the `验 ⊭` (`Finite ⊭ Eternal`) Model–World boundary via
`Becoming.FinitePrefixFirewall`: no `T`-prefix-closed classifier can be both sound and complete for
`EternallyViableTrace driftOutrunParams 5`, and every sound finite-prefix Boolean monitor must pass
the delayed drift-outrun breach trace. -/
structure DiscoveryModelWorldWall (T : Nat) : Prop where
  prefix_agrees :
    discoveryPrefix T constantViableTrace = discoveryPrefix T (delayedDriftBreachTrace T)
  constant_trace_eternally_viable :
    EternallyViableTrace driftOutrunParams 5 constantViableTrace
  delayed_trace_not_eternally_viable :
    ¬ EternallyViableTrace driftOutrunParams 5 (delayedDriftBreachTrace T)
  no_exact_prefix_classifier :
    ∀ cert : DiscoveryTrace → Prop,
      Closed (fun a b => discoveryPrefix T a = discoveryPrefix T b) cert →
      ¬ ((∀ tr, EternallyViableTrace driftOutrunParams 5 tr → cert tr) ∧
         (∀ tr, cert tr → EternallyViableTrace driftOutrunParams 5 tr))
  sound_prefix_monitor_passes_breach :
    ∀ refutes : (Fin T → DiscoveryState) → Bool,
      (∀ tr, EternallyViableTrace driftOutrunParams 5 tr → refutes (discoveryPrefix T tr) = false) →
      refutes (discoveryPrefix T (delayedDriftBreachTrace T)) = false

/-- **Model–World Prefix Wall (`finite_sample_discovery_model_world_wall`):**
Establishes `DiscoveryModelWorldWall T` for every observation horizon `T : Nat` using
`Becoming.FinitePrefixFirewall` (`NEVER_CERTIFIED_BY_FINITE_LOGS`). -/
theorem finite_sample_discovery_model_world_wall (T : Nat) : DiscoveryModelWorldWall T := by
  have hAgree : discoveryPrefix T constantViableTrace = discoveryPrefix T (delayedDriftBreachTrace T) := by
    funext i
    simp [discoveryPrefix, constantViableTrace, delayedDriftBreachTrace, i.isLt]
  have hGood : EternallyViableTrace driftOutrunParams 5 constantViableTrace := by
    intro _
    exact feasibleDiscoveryConeWitness.initial_viable
  have hBad : ¬ EternallyViableTrace driftOutrunParams 5 (delayedDriftBreachTrace T) := by
    intro hAll
    have hAtT := hAll T
    have hEq : delayedDriftBreachTrace T T =
        discoveryOrbit driftOutrunParams viableStartState (5 + 1) := by
      simp [delayedDriftBreachTrace]
    rw [hEq] at hAtT
    exact driftOutrunCountermodel.breaches_guard hAtT
  have hNoCert :
      ∀ cert : DiscoveryTrace → Prop,
        Closed (fun a b => discoveryPrefix T a = discoveryPrefix T b) cert →
        ¬ ((∀ tr, EternallyViableTrace driftOutrunParams 5 tr → cert tr) ∧
           (∀ tr, cert tr → EternallyViableTrace driftOutrunParams 5 tr)) := by
    intro cert hClosed
    exact (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
      (U := DiscoveryTrace) (Agree := fun a b => discoveryPrefix T a = discoveryPrefix T b)
      (TailProp := EternallyViableTrace driftOutrunParams 5)
      hAgree hGood hBad cert hClosed).2.2
  have hMon :
      ∀ refutes : (Fin T → DiscoveryState) → Bool,
        (∀ tr, EternallyViableTrace driftOutrunParams 5 tr → refutes (discoveryPrefix T tr) = false) →
        refutes (discoveryPrefix T (delayedDriftBreachTrace T)) = false := by
    intro refutes hSound
    exact Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      (Tr := DiscoveryTrace) (Q := Fin T → DiscoveryState)
      (fun _ tr => discoveryPrefix T tr) T (TailProp := EternallyViableTrace driftOutrunParams 5)
      hAgree hGood refutes hSound
  exact ⟨hAgree, hGood, hBad, hNoCert, hMon⟩

/-- Inhabited descriptive system pairing discrete `FourWayPhaseParams` / `DiscoveryState`
viability parameters with real-valued `ExponentialDegreeAndDriftWall.FourWayConfig`. -/
structure FiniteSampleDiscoverySystem : Type where
  coneParams : FourWayPhaseParams
  maxResidual : Nat
  startState : DiscoveryState
  fourWayCfg : ExponentialDegreeAndDriftWall.FourWayConfig

/-- Descriptive dynamical admissibility law on `FiniteSampleDiscoverySystem`. -/
def FiniteSampleDiscoveryLaw (s : FiniteSampleDiscoverySystem) : Prop :=
  FeasibleConeViabilityWitness s.coneParams s.maxResidual s.startState ∧
  ExponentialDegreeAndDriftWall.FeasibleConeWitness s.fourWayCfg

/-- Canonical inhabited `FiniteSampleDiscoverySystem` witness. -/
noncomputable def finiteSampleDiscoveryWitnessSystem : FiniteSampleDiscoverySystem where
  coneParams := feasibleConeParams
  maxResidual := 5
  startState := viableStartState
  fourWayCfg := ExponentialDegreeAndDriftWall.feasible_cfg

/-- Inhabited proof that `finiteSampleDiscoveryWitnessSystem` satisfies `FiniteSampleDiscoveryLaw`. -/
theorem finiteSampleDiscoveryLaw_inhabited :
    FiniteSampleDiscoveryLaw finiteSampleDiscoveryWitnessSystem :=
  ⟨feasibleDiscoveryConeWitness, ExponentialDegreeAndDriftWall.feasible_four_way_cone_witness⟩

/-- Named Prop-witness capturing the `独 ⊭` (`Dynamics ⊭ Orientation`) evaluative boundary via
`Becoming.Kernel.Modal.ParamIndep`. -/
structure DiscoveryEvaluativeBoundary {V : Type} (Target : V → Prop) (v₀ : V) : Prop where
  system_inhabited : FiniteSampleDiscoveryLaw finiteSampleDiscoveryWitnessSystem
  param_indep : ParamIndep (fun (s : FiniteSampleDiscoverySystem) (_ : V) => FiniteSampleDiscoveryLaw s)
  cannot_entail_target : ¬ (∀ s v, FiniteSampleDiscoveryLaw s → Target v)
  admits_rival_witness : ∃ s, FiniteSampleDiscoveryLaw s ∧ ¬ Target v₀

/-- **Evaluative Boundary Theorem (`finite_sample_discovery_evaluative_boundary`):**
Via `Becoming.Kernel.Modal.ParamIndep`, the inhabited discovery law `FiniteSampleDiscoveryLaw` is
parametrically independent of any external orientation `V` and never entails `Target : V → Prop`
when refuted at `v₀` (`独 ⊭`). -/
theorem finite_sample_discovery_evaluative_boundary {V : Type}
    (Target : V → Prop) (v₀ : V) (hFail : ¬ Target v₀) :
    DiscoveryEvaluativeBoundary Target v₀ := by
  have hInd : ParamIndep (fun (s : FiniteSampleDiscoverySystem) (_ : V) => FiniteSampleDiscoveryLaw s) :=
    paramIndep_of_dynamics FiniteSampleDiscoveryLaw
  have hNot : ¬ (∀ s v, FiniteSampleDiscoveryLaw s → Target v) :=
    hInd.cannot_entail (Target := Target) (d := finiteSampleDiscoveryWitnessSystem)
      (v := v₀) finiteSampleDiscoveryLaw_inhabited (v₀ := v₀) hFail
  have hRival : ∃ s, FiniteSampleDiscoveryLaw s ∧ ¬ Target v₀ :=
    ⟨finiteSampleDiscoveryWitnessSystem,
      hInd.admits_rival (Target := Target) (v := v₀) finiteSampleDiscoveryLaw_inhabited hFail⟩
  exact ⟨finiteSampleDiscoveryLaw_inhabited, hInd, hNot, hRival⟩

/-! ## §2. Unified Master Witness & Synthesis (`FiniteSampleDiscoveryMasterWitness`) -/

/-- Named Prop-witness unifying all three `FiniteSampleNonlinearDiscovery` submodules
(`SampleRankDriftCone`, `FiniteSampleSpectralGap`, `ExponentialDegreeAndDriftWall`) together with
explicit `验 ⊭` (`DiscoveryModelWorldWall`) and `独 ⊭` (`DiscoveryEvaluativeBoundary`) walls
(zero raw tuple conjunctions). -/
structure FiniteSampleDiscoveryMasterWitness : Prop where
  l1_feasible_cone :
    FeasibleConeViabilityWitness feasibleConeParams 5 viableStartState
  l1_drift_outrun_countermodel :
    DriftOutrunResidualWitness driftOutrunParams 5 viableStartState
  l1_subrank_backfire_countermodel :
    SubRankBackfireWitness subRankBackfireParams 5 viableStartState
  l1_rank_overshoot_countermodel :
    OutflowExceedsInflowWitness rankOvershootParams 5 viableStartState
  l1_subthreshold_sample_wall :
    ∀ (p : FourWayPhaseParams) (maxResidual : Nat) (s₀ : DiscoveryState),
      p.sampleCount < sampleThreshold p → 0 < p.noisePenalty →
      SubthresholdSampleWitness p maxResidual s₀
  l2_rayleigh_gap_survival :
    ∀ {d : ℕ} (M E : Fin d → Fin d → ℝ) {u v : Fin d → ℝ},
      PassThrough.eucSqNorm u = 1 → PassThrough.eucSqNorm v = 1 → ∀ {gap : ℝ},
      rayleighForm M v + gap ≤ rayleighForm M u →
      2 * PassThrough.frobNorm E < gap →
      rayleighForm (matAdd M E) v < rayleighForm (matAdd M E) u ∧
      gap - 2 * PassThrough.frobNorm E ≤ rayleighForm (matAdd M E) u - rayleighForm (matAdd M E) v
  l2_subspace_alignment :
    ∀ {d : ℕ} {M E : Fin d → Fin d → ℝ},
      IsSymmetricMat M → ∀ {uTop w wSig wPerp : Fin d → ℝ} {lamTop gap : ℝ},
      0 < gap → 2 * PassThrough.frobNorm E < gap →
      PassThrough.eucSqNorm uTop = 1 → lamTop ≤ rayleighForm M uTop →
      SpectralSubspaceSplit M lamTop gap w wSig wPerp →
      rayleighForm (matAdd M E) uTop ≤ rayleighForm (matAdd M E) w →
      SubspaceAlignmentWitness M E uTop w wSig wPerp lamTop gap
  l2_chebyshev_nCrit :
    ∀ {Ω : Type} [Fintype Ω] {d : ℕ}
      (μ : ObservationalFidelity.FinDist Ω) (E_N : Ω → Fin d → Fin d → ℝ)
      {sigmaSq gap delta : ℝ} {N : ℕ},
      0 < gap → 0 < delta → 0 < N →
      expectVal μ (fun ω => PassThrough.frobSqNorm (E_N ω)) ≤ sigmaSq / (N : ℝ) →
      nCrit sigmaSq gap delta ≤ (N : ℝ) →
      ChebyshevNCritWitness μ E_N sigmaSq gap delta N
  l2_subthreshold_inversion_countermodel :
    SubthresholdInversionWitness
  l2_four_way_master :
    ExponentialDegreeAndDriftWall.FourWayBoundaryMasterWitness
  l2_feasible_tracking_corridor :
    ∀ {d : ℕ} {μ L η σ_est gapMargin v : ℝ} {N k : ℕ},
      μ ≤ L → 0 ≤ η → 0 ≤ σ_est → 0 < gapMargin →
      ConstructiveSynthesis.SGDTracking.contractRate μ L η ≤ 1 / 4 →
      1 ≤ N → ExponentialDegreeAndDriftWall.nCrit η σ_est gapMargin ≤ (N : ℝ) →
      v * (k : ℝ) ≤ gapMargin / 2 →
      ∀ (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)),
        (∀ wStar, ConstructiveSynthesis.SGDTracking.IsMuLCocoercive μ L (gradAt wStar) wStar) →
        ExponentialDegreeAndDriftWall.TrackingCorridorWitness gradAt η σ_est gapMargin v N k
  model_world_prefix_wall :
    ∀ T : Nat, DiscoveryModelWorldWall T
  evaluative_boundary :
    ∀ {V : Type} (Target : V → Prop) (v₀ : V),
      ¬ Target v₀ → DiscoveryEvaluativeBoundary Target v₀

/-- **Master Synthesis Theorem (`finite_sample_discovery_master_synthesis`):**
Constructively unifies the discrete L1 four-way cone, continuous Rayleigh spectral-gap survival and
Chebyshev `N_crit`, degree-`d` Walsh/Le Cam sample lower bounds, moving-target SGD tracking vs.
drift outrun and reserve squeeze, `验 ⊭` (`DiscoveryModelWorldWall`), and `独 ⊭`
(`DiscoveryEvaluativeBoundary`). -/
theorem finite_sample_discovery_master_synthesis :
    FiniteSampleDiscoveryMasterWitness where
  l1_feasible_cone := feasibleDiscoveryConeWitness
  l1_drift_outrun_countermodel := driftOutrunCountermodel
  l1_subrank_backfire_countermodel := subRankBackfireCountermodel
  l1_rank_overshoot_countermodel := rankOvershootCountermodel
  l1_subthreshold_sample_wall := fun p maxResidual s₀ hUnder hPen =>
    subthreshold_sample_noise_wall p maxResidual s₀ hUnder hPen
  l2_rayleigh_gap_survival := fun {_} M E {_ _} hu hv {_} hSep hPerturb =>
    rayleigh_gap_survives_of_two_mul_perturb_lt M E hu hv hSep hPerturb
  l2_subspace_alignment := fun {_ _ _} hSym {_ _ _ _ _ _} hGap hPerturb huUnit huTop hSplit hEmp =>
    subspace_alignment_preserved hSym hGap hPerturb huUnit huTop hSplit hEmp
  l2_chebyshev_nCrit := fun {_ _ _} μ E_N {_ _ _ _} hGap hDelta hN hVar hGe =>
    finite_sample_chebyshev_nCrit μ E_N hGap hDelta hN hVar hGe
  l2_subthreshold_inversion_countermodel := subthreshold_sample_noise_inverts_top_eigendirection
  l2_four_way_master := ExponentialDegreeAndDriftWall.four_way_sample_degree_drift_reserve_wall
  l2_feasible_tracking_corridor := fun {_ _ _ _ _ _ _ _ _} hμL hη hσ hMargin hRate hNpos hNcrit hDrift gradAt hcoco =>
    ExponentialDegreeAndDriftWall.feasible_tracking_corridor_half_margin
      hμL hη hσ hMargin hRate hNpos hNcrit hDrift gradAt hcoco
  model_world_prefix_wall := finite_sample_discovery_model_world_wall
  evaluative_boundary := fun {_} Target v₀ hFail =>
    finite_sample_discovery_evaluative_boundary Target v₀ hFail

end FiniteSampleNonlinearDiscovery
