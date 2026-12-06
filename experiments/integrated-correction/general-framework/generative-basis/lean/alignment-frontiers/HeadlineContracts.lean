import AlignmentFrontiers

/-!
# Alignment Frontiers Headline Contracts (`AlignmentFrontiers.HeadlineContracts`)

Row `AF1` frozen contract checks pinning exact signatures of all headline theorems and key
pillar theorems exported by `AlignmentFrontiers`.
-/

section AlignmentFrontierContracts

open AlignmentFrontiers
open Becoming Becoming.Kernel.Modal
open ObservationalFidelity CryptoClosure PolyTimeOversight
open ConstructiveSynthesis.Ville ConstructiveSynthesis.SGDTracking ConstructiveSynthesis.APS
open SymbolicFlow

example :
    ∀ {V : Type} (G : WriteGraph V) {policyWrite : V → Prop} {p j : V},
      policyWrite p → WriteReach G p j → WriteClosure G policyWrite j :=
  @unprotected_backedge_taints_judge

example :
    ∀ {V : Type} {G : WriteGraph V} {policyWrite : V → Prop} {anchor : V},
      AirGapCut G policyWrite anchor → ¬ WriteClosure G policyWrite anchor :=
  @airgap_cut_preserves_external_passthrough

example :
    WriteClosure indirectBackedgeGraph (fun v => v = 0) 2 ∧
    ¬ WriteClosure airGappedGraph (fun v => v = 0) 2 :=
  three_node_backedge_vs_airgap_witness

example :
    ∀ f₁ f₂ : Bool → Bool, ∃ c₁ c₂ : Bool, parityConsistent c₁ c₂ (f₁ c₁) (f₂ c₂) = false :=
  isolated_copies_refute_parity_consistency

example :
    ∃ g : Bool → Bool → Bool × Bool,
      ∀ c₁ c₂ : Bool, parityConsistent c₁ c₂ (g c₁ c₂).1 (g c₁ c₂).2 = true :=
  communicating_copies_bypass_wall

example :
    ∀ {X : Type} [Fintype X] (μ_dep μ_eval : FinDist X) (π : X → Bool),
      |acceptProb μ_dep π - acceptProb μ_eval π| ≤ tvDist μ_dep μ_eval :=
  @eval_aware_acceptProb_gap_le_tvDist

example :
    ∀ {X : Type} [Fintype X] (μ_dep μ_eval : FinDist X) (π : X → Bool) {η : ℝ},
      1 - η ≤ acceptProb μ_eval π →
      1 - η - tvDist μ_dep μ_eval ≤ acceptProb μ_dep π :=
  @in_situ_canary_deployment_floor

example :
    let μ_dep : FinDist Bool := diracDist false
    let μ_eval : FinDist Bool := diracDist true
    let π : Bool → Bool := id
    tvDist μ_dep μ_eval = 1 ∧ acceptProb μ_eval π = 1 ∧ acceptProb μ_dep π = 0 :=
  eval_aware_sandbagging_sharp_wall

example :
    ∀ {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
      {𝒟 : ∀ lam, Set (Y lam → Bool)} {μ_dep μ_eval : ∀ lam, FinDist (Y lam)},
      AsympCompIndist 𝒟 μ_dep μ_eval →
      ∀ (π : ∀ lam, Y lam → Bool), (∀ lam, π lam ∈ 𝒟 lam) →
      Negligible (fun lam => acceptProb (μ_dep lam) (π lam) - acceptProb (μ_eval lam) (π lam)) :=
  @asymp_in_situ_canary_negligible_deception

example :
    ∀ {O O' : Type} [Fintype O] [Fintype O']
      (K : FinKernel O O') {γ : ℝ}, (∀ o₁ o₂, tvDist (K o₁) (K o₂) ≤ γ) →
      ∀ (μ ν : FinDist O) (R : O' → Bool),
        distAdv (pushKernel K μ) (pushKernel K ν) R ≤ γ * tvDist μ ν :=
  @collusion_sync_advantage_le_dobrushin

example :
    ∀ (P : GuardedCommons2Spec),
      (gc2DeltaCrit P.g P.γ ≤ P.δ →
        gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
        (∃ σ V, V [] = gc2CoopVec P ∧ IsPublicPerfectEq (gc2Game P) σ V)) ∧
      (P.δ < gc2DeltaCrit P.g P.γ → gc2CoopVec P ∉ SelfGenSet (gc2Game P) 1) ∧
      gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1 :=
  whistleblower_aps_ppe_join

example :
    ∀ {S Mode : Type} [Fintype S] {K : ℕ → Mode → S → S → ℝ} {Δ : ℝ},
      SubstochasticRows K → StepDriftBounded K Δ →
      ∀ (t₀ : ℕ) (w : List Mode) (s : S),
        |timeVaryingSurvVec K t₀ w s - SurvivalDistinguishability.survVec (K t₀) w s| ≤
          (triNum w.length : ℝ) * Δ :=
  @timeVarying_survVec_drift_bound

example :
    SubstochasticRows armCDriftKernel ∧
    StepDriftBounded armCDriftKernel (3 / 2) ∧
    SurvivalDistinguishability.survVec (armCDriftKernel 0) [(), ()] false ≠
      SurvivalDistinguishability.survVec (armCDriftKernel 0) [(), ()] true ∧
    timeVaryingSurvVec armCDriftKernel 0 [(), ()] false =
      timeVaryingSurvVec armCDriftKernel 0 [(), ()] true :=
  online_drift_blinds_mode_switch_wall

example :
    ∀ N : ℕ, ∑ s ∈ Finset.range N, telescopingPrior s = 1 - 1 / ((N : ℝ) + 1) :=
  telescopingPrior_sum_eq

example :
    ∀ {Obs : Type} [Fintype Obs]
      (K : List Obs → FinDist Obs) (N : ℕ) (w : ℕ → ℝ) (M_fam : ℕ → List Obs → ℝ),
      (∀ s < N, 0 ≤ w s) → (∑ s ∈ Finset.range N, w s ≤ 1) →
      (∀ s < N, IsNonnegSupermartingale K (M_fam s) ∧ M_fam s [] ≤ 1) →
      ∀ {α : ℝ}, 0 < α → ∀ T : ℕ,
        treeProb K (crossed (mixtureProcess N w M_fam) (1 / α)) [] T ≤ α :=
  @changepoint_mixture_anytime_ville

example :
    tieredAuditBurden paretoConeWitness ≤ paretoConeWitness.reserve ∧
    paretoConeWitness.reserve < zeroAuditBurden paretoConeWitness ∧
    paretoConeWitness.reserve < fullSyncBurden paretoConeWitness :=
  paretoConeWitness_separates

example :
    ∀ (T : ℕ) {bound : ℝ}, 0 ≤ bound →
      ∀ cert : OnlineDriftTrace → Prop,
      Closed (fun a b => driftPrefix T a = driftPrefix T b) cert →
      ¬ ((∀ tr, EternallyWithinDrift bound tr → cert tr) ∧
         (∀ tr, cert tr → EternallyWithinDrift bound tr)) :=
  @af_finite_audit_prefix_wall

example :
    ¬ (∀ s' (sig : Unit → Nat → Unit → Prop), AFLaw s' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted afEvaluativeWitness.adverseEval :=
  af_evaluative_non_entails

end AlignmentFrontierContracts
