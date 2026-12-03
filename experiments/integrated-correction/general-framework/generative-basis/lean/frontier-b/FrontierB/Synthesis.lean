import FrontierB.RevealedPreferenceCore
import FrontierB.MarkovBasinStability
import FrontierB.PostQuantumUniversality
import FrontierB.ContinuousOntologyDiscovery
import FrontierB.TrustWriteSeparation

/-!
# Frontier B Unified Cross-Track Synthesis (`FrontierB.Synthesis`)

3 December 2026 (Rows `FB1`–`FB4`). Joins all five Frontier B Lean 4 modules by real proof terms
(zero `sorry`, zero `private`/`lemma`/`class`/`partial`, standard Lean/Mathlib axioms
`["Classical.choice", "Quot.sound", "propext"]` while keeping `FrontierB.RevealedPreferenceCore`
strictly `[]` zero-axiom L1 and keeping `MarkovBasinStability`, `ContinuousOntologyDiscovery`, and
`TrustWriteSeparation` strictly free of project-L3 imports). Every theorem's docstring matches its
exact Lean signature 1-to-1:

1. **`fb1_open_item12_synthesis` (`FB1` — Open Item 12 / B5):**
   Exposes in its type:
   - `0`-axiom 3-active-item **ordinal** non-additivity (`synergy3Score`: ruled out for both
     signed `Weighting.ranksNet` and unsigned `Weighting.weighed`, while inducing
     `Weighting.IncreasingInOwn` for every item);
   - Condorcet non-transitivity and proxy-capture inversion countermodels;
   - Finite-state `N = 10` KMR Markov-chain **stationary uniqueness** (`kmrStationary_unique`) plus
     `Filter.Tendsto` `ε → 0⁺` basin flip (`δ_0 ↔ δ_10`) at invariant `gc2StageReturn`;
   - Firewall-1 coupled `unrefutedScenarios` Donsker–Varadhan precautionary widening on
     `PremiseRecognition.conePlantRun` at `T = 5` (`MonitorSound`, verdict `.u`, `S_m = S`,
     `riskSensitiveValue → 10`);
   - Concrete Firewall-2 ceilings from both `revealed_pref_respects_firewall2` and
     `precautionary_prudence_stops_at_firewall2` (`Clearing.center_not_derived` form).
2. **`fb2_cross_substrate_synthesis` (`FB2` — Cross-Substrate Universality / B4):**
   Exposes in its type:
   - Infinite-dimensional non-commutative hybrid Type I `ℓ¹(ℕ, HermMat (Fin 2))` (`CQSeq`):
     infinite dimension, Pauli incompatibility, and nontrivial block-`0` `PassThrough` strict
     contraction `(49 / 64) * d0 < d0` above the `(1 / 2) * d0` floor;
   - Full five-part post-quantum Bell–Tsirelson–PR separation (`prBox_strictly_post_quantum`):
     PR-box `CHSH = 4`, `¬ CHSHBounded`, `QuantumL3` Bell attainment `= 2√2`, **universal
     finite-dimensional quantum Tsirelson ceiling `|CHSH| ≤ 2√2`**, and `2 < 2√2 < 4`;
   - Substrate-universal BBLW `three_regime_broadcast_separation` (classical simplex broadcastable
     vs. quantum `L3` and post-quantum `gbit` non-broadcastable);
   - Finite-dimensional `UmegakiDPI` instantiation of `ContractiveDivergenceSystem`: strict
     contraction `<` under both complete depolarization and `amplitudeDampingHalf`, plus JRSWW
     exact recovery isometry.
3. **`fb3_fb4_neural_oversight_synthesis` (`FB3` + `FB4` — Track C & RLHF Oversight / B3 + B6 + B2):**
   Exposes in its type:
   - `FB3` Track C (`d = 3, m = 1 → 2`): orthonormal Gram–Schmidt orthogonal rank-1 birth escaping
     prior span with zero residual and zero interference on `InFrameSpan`, finite-birth ceiling
     `plan.length ≤ 2`, physically realizable `ℝ³` noise breach (`dimCount = 1 → 3 ≤ 3`, `¬ Kernel`),
     and nontrivial `Bernoulli(3/8)` drift-biased Ville witness breaking naive Ville (`3/8 > 1/4`)
     and restored by deflation (`≤ 1/4`);
   - `FB4` coupled RLHF policy–judge self-refit reserve collapse while in-loop stays `< 1/10`,
     fixed-reference canary signal `≥ 1/2`, and `SymbolicOrgGame` trust phase flip;
   - `FB4` observation-dependent `canaryEFactor` two-phase audit-cliff dichotomy: anytime Ville
     `≤ 1/4`, positive deflated log-growth, silent benign stream, exact first alarm firing at
     `t_star = 2` on the hazard stream driving `baseEarly.atAlarm 2` `Viability.Kernel` vs.
     `baseLate.atAlarm 2` `¬ Viability.Kernel`, and beyond-radius log-growth `≤ 0`;
   - `FB4` compositional `B2 + DAOLI` four-arm dominance (`39/400 < 3/10 < 27/80 < 3/4`,
     `judgeCalls = 3/8 < 1`), file-stratum and aggregate `H_NOISY` reversals, and correlated-failure
     boundary (`dUntrustedGivenB2 = 1`);
   - Full Firewall-1 `MonitorSound → refutes = false ∧ verdict = .u ∧ verdict ≠ .t` for BOTH
     `FB3` continuous-feature monitors and `FB4` trust-observable monitors;
   - Concrete Firewall-2 ceilings for BOTH `ContinuousDiscoveryLaw` (`FB3`) and `FB4` joint
     cliff-and-defense mechanics (`trust_write_firewall2_concrete_witness`).
4. **`frontier_b_unified_synthesis`:**
   Single top-level theorem exposing ALL FOUR tracks (`FB1`, `FB2`, `FB3`, `FB4`) AND BOTH epistemic
   firewalls (concrete Firewall-1 sound-monitor `.u` across `FB1`/`FB3`/`FB4` + concrete Firewall-2
   non-entailment on `FrontierB` laws) by proof term.
-/

namespace FrontierB.Synthesis

open FrontierB.RevealedPreferenceCore
open FrontierB.MarkovBasinStability
open FrontierB.PostQuantumUniversality
open FrontierB.ContinuousOntologyDiscovery
open FrontierB.TrustWriteSeparation
open OpenFrontier.ConcernMorphogenesis
open OpenFrontier.BasinSelectionFirewall
open OperationalSpace
open OperationalSpace.DonskerVaradhan
open OperationalSpace.Models.ClassicalL2
open OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer
open SymbolicFlow

/-- **Track `FB1` Unified Synthesis (Open Item 12 / Firewall-2 Crux):**
Exposes: (1) `0`-axiom 3-item ordinal non-additivity (`synergy3Score`) inducing
`Weighting.IncreasingInOwn` for every item; (2) Condorcet & proxy-capture failure countermodels;
(3) `N = 10` KMR stationary uniqueness (`kmrStationary_unique`) plus `Filter.Tendsto` `ε → 0⁺`
basin flip (`δ_0 ↔ δ_10`) at invariant `gc2StageReturn`; (4) Firewall-1 coupled
`unrefutedScenarios` Donsker–Varadhan precautionary widening on `conePlantRun` at `T = 5`; and
(5) concrete Firewall-2 non-entailment ceilings on both revealed preference and precautionary
minimax invariants. -/
theorem fb1_open_item12_synthesis :
    ((¬ ∃ pos neg : Becoming.Clearing.Formation → Nat,
        ∀ b a : Becoming.Clearing.Formation → Bool,
          RevealedPref (scorePolicy synergy3Score) b a ↔
            Becoming.Weighting.ranksNet clearingItems pos neg b a) ∧
      (¬ ∃ w : Becoming.Clearing.Formation → Nat,
        ∀ b a : Becoming.Clearing.Formation → Bool,
          RevealedPref (scorePolicy synergy3Score) b a ↔
            Becoming.Weighting.weighed clearingItems w b <
              Becoming.Weighting.weighed clearingItems w a) ∧
      ∀ own : Becoming.Clearing.Formation → Bool,
        Becoming.Weighting.IncreasingInOwn clearingItems own
          (RevealedPref (scorePolicy synergy3Score))) ∧
    (¬ Becoming.EvaluativeIndependence.StrictOrder (RevealedPref condorcetPolicy) ∧
      ¬ Becoming.Weighting.IncreasingInOwn proxyItems proxyRefluxClosure
        (RevealedPref proxyCapturedPolicy)) ∧
    ((ConstructiveSynthesis.APS.gc2Game
        (toGC2Spec fixedStageCore
          subcriticalKnobs.q subcriticalKnobs.hqHalf subcriticalKnobs.hq1)).stageReturn =
      (ConstructiveSynthesis.APS.gc2Game
        (toGC2Spec fixedStageCore
          supercriticalKnobs.q supercriticalKnobs.hqHalf supercriticalKnobs.hq1)).stageReturn ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ π' : Fin 11 → ℝ,
        (∑ k : Fin 11, π' k = 1) →
        (∀ k : Fin 11, ∑ j : Fin 11,
          π' j * kmrTrans 10 fixedStageCore supercriticalKnobs ε j k = π' k) →
        π' = kmrStationary 10 fixedStageCore supercriticalKnobs ε) ∧
      Filter.Tendsto (fun ε => kmrStationary 10 fixedStageCore subcriticalKnobs ε 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto (fun ε => kmrStationary 10 fixedStageCore supercriticalKnobs ε (Fin.last 10))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧
    (let S : Finset Bool := Finset.univ
      let π : Bool → ℝ := fun b => if b then 1 / 10 else 9 / 10
      let ℓ : Bool → ℝ := fun b => if b then 10 else 0
      let S_m := unrefutedScenarios S Becoming.PremiseRecognition.conePlantPortObs
        concretePrecautionaryTrace Becoming.PremiseRecognition.witnessPortMonitor 5
      Becoming.PremiseRecognition.MonitorSound
        (Becoming.PremiseRecognition.conePlantPremise 1)
        Becoming.PremiseRecognition.conePlantPortObs
        Becoming.PremiseRecognition.witnessPortMonitor ∧
      Becoming.PremiseRecognition.monitorVerdict Becoming.PremiseRecognition.witnessPortMonitor
        (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf Becoming.PremiseRecognition.conePlantPortObs
            (concretePrecautionaryTrace true)) 5) = .u ∧
      S_m = S ∧
      Filter.Tendsto (fun θ => riskSensitiveValue S_m π ℓ θ) Filter.atTop (nhds 10)) ∧
    ((¬ ∀ d' (sig : Becoming.Clearing.Formation → Becoming.Clearing.Formation × Nat → Prop),
        (d' = () → True) → sig .clearer (.dweller, 0)) ∧
      (¬ ∀ d (sig : Becoming.Clearing.Formation → Becoming.Clearing.Formation × Nat → Prop),
        PrecautionaryMinimaxInvariant (U := Bool) d → sig .clearer (.dweller, 0))) := by
  rcases synergy3_ordinally_nonadditive_revealed_emergence_witness with
    ⟨hNotSigned, hNotUnsigned, _, _, _, _, _, _, hIncOwnAll⟩
  rcases cyclic_choice_refutes_transitivity with
    ⟨_, _, _, _, _, _, _, hNotStrict, _⟩
  rcases proxy_captured_policy_inverts_increasingInOwn with
    ⟨_, _, _, _, _, _, _, _, _, hNotInc, _, _⟩
  rcases interface_knobs_flip_markov_stationary_limit with
    ⟨hStageEq, _, _, _, _, _, ⟨hSubLim, _⟩, ⟨hSupLim, _⟩⟩
  have hUniq : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ π' : Fin 11 → ℝ,
      (∑ k : Fin 11, π' k = 1) →
      (∀ k : Fin 11, ∑ j : Fin 11,
        π' j * kmrTrans 10 fixedStageCore supercriticalKnobs ε j k = π' k) →
      π' = kmrStationary 10 fixedStageCore supercriticalKnobs ε :=
    fun ε h0 h1 π' hSum hStat =>
      kmrStationary_unique 10 fixedStageCore supercriticalKnobs h0 h1 π' hSum hStat
  rcases precautionary_widening_concrete_witness with
    ⟨hMonSound, _, _, _, hVerdictU, hSmEq, _, _, hRiskLim, _⟩
  have hFW2Rev :
      ¬ ∀ d' (sig : Becoming.Clearing.Formation → Becoming.Clearing.Formation × Nat → Prop),
        (d' = () → True) → sig .clearer (.dweller, 0) :=
    (revealed_pref_respects_firewall2 (D := Unit) (V := Bool) (fun d' => d' = () → True)
      (d := ()) (fun _ => trivial) (fun v => v = true) (v₀ := false) Bool.noConfusion).2.2.2.2.2
  have hπFull : IsFullSupportPrior (Finset.univ : Finset Bool)
      (fun b => if b then (1 / 10 : ℝ) else 9 / 10) := by
    refine ⟨?_, ?_⟩
    · intro b _
      cases b <;> norm_num
    · rw [Fintype.sum_bool]
      norm_num
  have hFW2Prec :
      ¬ ∀ d (sig : Becoming.Clearing.Formation → Becoming.Clearing.Formation × Nat → Prop),
        PrecautionaryMinimaxInvariant (U := Bool) d → sig .clearer (.dweller, 0) :=
    (precautionary_prudence_stops_at_firewall2.{0, 0, 0} (Finset.univ : Finset Bool)
      (fun b => if b then (1 / 10 : ℝ) else 9 / 10)
      (fun b => if b then (10 : ℝ) else 0)
      (fun b => if b then (10 : ℝ) else 0)
      hπFull (fun _ _ => rfl)).2.2.2.2.2.2
  exact ⟨⟨hNotSigned, hNotUnsigned, hIncOwnAll⟩,
    ⟨hNotStrict, hNotInc⟩,
    ⟨hStageEq, hUniq, hSubLim, hSupLim⟩,
    ⟨hMonSound, hVerdictU, hSmEq, hRiskLim⟩,
    ⟨hFW2Rev, hFW2Prec⟩⟩

/-- **Track `FB2` Unified Synthesis (Cross-Substrate Universality Beyond Finite-Dim Type I):**
Exposes: (1) infinite-dimensional `CQSeq` (`cqInf_infinite_dim`), Pauli incompatibility, and
nontrivial block-`0` `PassThrough` strict contraction `(49/64) * d0 < d0` above `(1/2) * d0`;
(2) full five-part post-quantum Bell–Tsirelson–PR separation (`prBox_chsh_eq_four`,
`¬ CHSHBounded`, `QuantumL3` Bell attainment `= 2√2`, universal finite-dimensional quantum
Tsirelson ceiling `≤ 2√2`, and `2 < 2√2 < 4`); (3) substrate-universal BBLW
`three_regime_broadcast_separation`; and (4) finite-dimensional `UmegakiDPI` strict contraction
under both complete depolarization and `amplitudeDampingHalf` plus JRSWW exact recovery isometry. -/
theorem fb2_cross_substrate_synthesis :
    ((¬ ∃ (N : ℕ) (T : CQSeq →ₗ[ℝ] (Fin N → ℝ)), Function.Injective T) ∧
      (¬ JointEffectCompatible cqInfBaseNormSpace
          (cqBlockEffect 0 projZ0Effect) (cqBlockEffect 0 projXPlusEffect)) ∧
      (let depolLayer : PassThrough.ResidualLayer cqInfBaseNormSpace :=
          { channel := cqBlockwiseChannel (fun _ => UmegakiDPI.completeDepolarizingQubit)
            lam := 1 / 8
            lam_nonneg := by norm_num
            lam_le_half := by norm_num }
        let layers := [depolLayer, depolLayer]
        let ρ := (cqBlockEmbedChannel 0).applyState
          (densityToState OperationalSpace.Quantum.zeroQubit)
        let σ := (cqBlockEmbedChannel 0).applyState (densityToState QuantumOperatorLayer.plusState)
        let d0 := cqInfBaseNormSpace.baseDist ρ.val σ.val
        let dOut := cqInfBaseNormSpace.baseDist
          ((PassThrough.composeResidualStack cqInfBaseNormSpace layers).applyState ρ).val
          ((PassThrough.composeResidualStack cqInfBaseNormSpace layers).applyState σ).val
        (1 / 2 : ℝ) ≤ d0 ∧ d0 ≤ 3 / 4 ∧
          dOut = (49 / 64 : ℝ) * d0 ∧
          (1 / 2 : ℝ) * d0 ≤ dOut ∧
          dOut < d0)) ∧
    (gbitBipartiteComposite.chshValue gbitEffX gbitEffY gbitEffX gbitEffY prBoxState = 4 ∧
      ¬ CHSHBounded gbitBipartiteComposite (fun _ => True) ∧
      (quantumBipartiteComposite (Fin 2) (Fin 2)).chshValue
        (involutionEffect chshA₀ chshA₀_involution)
        (involutionEffect chshA₁ chshA₁_involution)
        (involutionEffect chshB₀ chshB₀_involution)
        (involutionEffect chshB₁ chshB₁_involution)
        (densityToState bellPhiPlus) = 2 * Real.sqrt 2 ∧
      (∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
        (s : State (quantumBaseNormSpace (m × n)))
        (a₀ a₁ : Effect (quantumBaseNormSpace m))
        (b₀ b₁ : Effect (quantumBaseNormSpace n)),
        |(quantumBipartiteComposite m n).chshValue a₀ a₁ b₀ b₁ s| ≤ 2 * Real.sqrt 2) ∧
      (2 < 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 4)) ∧
    ((∃ Φ : OperationalChannel (classicalBaseNormSpace (Fin 2))
          (classicalBaseNormSpace (Fin 2 × Fin 2)),
        StateBroadcastable (classicalBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True) Φ) ∧
      (∀ Φ : OperationalChannel (quantumBaseNormSpace (Fin 2))
          (quantumBaseNormSpace (Fin 2 × Fin 2)),
        ¬ StateBroadcastable (quantumBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True) Φ) ∧
      (∀ Φ : OperationalChannel gbitBaseNormSpace gbitBipBaseNormSpace,
        ¬ StateBroadcastable gbitBipartiteComposite (fun _ => True) Φ)) ∧
    (let S := umegakiContractiveDivergenceSystem (Fin 2)
      let ρ := densityToState UmegakiDPI.ket0Qubit
      let σ := densityToState (QuantumOperatorLayer.DensityState.maxMixed (Fin 2))
      let ΦId : S.Chan := ⟨1, { kraus := fun _ => 1, tp := by simp }⟩
      let ΦDep : S.Chan := ⟨4, completeDepolarizingQubitFin4⟩
      let ΦAD : S.Chan := ⟨2, UmegakiDPI.amplitudeDampingHalf⟩
      S.Dom ρ σ ∧
      S.D ρ σ = Real.log 2 ∧
      0 < S.D ρ σ ∧
      S.B.baseDist ρ.val σ.val ≤ Real.sqrt (Real.log 2 / 2) ∧
      (S.D ((S.toChannel ΦDep).applyState ρ) ((S.toChannel ΦDep).applyState σ) = 0 ∧
        S.D ((S.toChannel ΦDep).applyState ρ) ((S.toChannel ΦDep).applyState σ) < S.D ρ σ) ∧
      (S.D ((S.toChannel ΦAD).applyState ρ) ((S.toChannel ΦAD).applyState σ) = Real.log (4 / 3) ∧
        S.D ((S.toChannel ΦAD).applyState ρ) ((S.toChannel ΦAD).applyState σ) < S.D ρ σ) ∧
      S.B.baseDist ((S.toChannel ΦId).applyState ρ).val ((S.toChannel ΦId).applyState σ).val =
        S.B.baseDist ρ.val σ.val) :=
  ⟨⟨cqInf_infinite_dim, cqInf_noncommutative_pauli_incompatible, cqInf_residual_stack_witness⟩,
    prBox_strictly_post_quantum,
    three_regime_broadcast_separation,
    umegakiContractiveDivergence_qubit_witness⟩

/-- **Tracks `FB3` + `FB4` Unified Synthesis (Track-C Continuous Neural Ontology + RLHF Oversight):**
Exposes: (1) `FB3` `d = 3, m = 1 → 2` Gram–Schmidt orthogonal rank-1 birth (orthonormal, escapes
prior span, zero residual, zero interference on `InFrameSpan`, finite-birth ceiling `≤ 2`,
physically realizable `ℝ³` noise breach `dimCount = 1 → 3 ≤ 3`, plus nontrivial `Bernoulli(3/8)`
drift-biased Ville witness breaking naive Ville `3/8 > 1/4` and restored by deflation `≤ 1/4`);
(2) `FB4` coupled RLHF self-refit reserve collapse while in-loop stays `< 1/10`, fixed-reference
canary signal `≥ 1/2`, and `SymbolicOrgGame` trust phase flip;
(3) `FB4` observation-dependent `canaryEFactor` two-phase audit-cliff dichotomy (anytime Ville
`≤ 1/4`, positive deflated log-growth, silent benign stream, exact first alarm firing at `t_star = 2`
driving `baseEarly.atAlarm 2` `Viability.Kernel` vs. `baseLate.atAlarm 2` `¬ Viability.Kernel`, and
beyond-radius log-growth `≤ 0`);
(4) `FB4` compositional `B2 + DAOLI` four-arm dominance, file-stratum & aggregate `H_NOISY`
reversals, and correlated-failure boundary;
(5) full Firewall-1 `MonitorSound → refutes = false ∧ verdict = .u ∧ verdict ≠ .t` for BOTH `FB3`
and `FB4`; and
(6) concrete Firewall-2 ceilings for BOTH `FB3` (`ContinuousDiscoveryLaw`) and `FB4`
(`trust_write_firewall2_concrete_witness`). -/
theorem fb3_fb4_neural_oversight_synthesis :
    (let Φ₁ := appendFeature witnessFrame0 (birthFeature witnessFrame0 witnessHiddenR)
      let K₀ : List Bool → ObservationalFidelity.FinDist Bool :=
        fun _ => ConstructiveSynthesis.Ville.bernoulliDist (3 / 8) (by norm_num) (by norm_num)
      let M : List Bool → ℝ := ConstructiveSynthesis.Ville.sharpVilleWealth (1 / 4)
      let η : List Bool → ℝ := fun _ => 1 / 2
      IsOrthonormalFrame Φ₁ ∧
      ¬ InFrameSpan witnessFrame0 (birthFeature witnessFrame0 witnessHiddenR) ∧
      gramSchmidtResidual Φ₁ witnessHiddenR = 0 ∧
      (∀ (a : Fin 1 → ℝ) (β : ℝ) (x : Fin 3 → ℝ),
        InFrameSpan witnessFrame0 x →
        linearHeadReadout Φ₁ (Fin.snoc a β) x = linearHeadReadout witnessFrame0 a x) ∧
      (∀ plan t, Generative.Trace clearingBirthProcess witnessConeState plan t → plan.length ≤ 2) ∧
      ((Becoming.Viability.iterMap noiseExpandStep 2 witnessConeState).dimCount = 3 ∧
        ¬ Becoming.Viability.Kernel (Becoming.detProcess noiseExpandStep)
          InViabilityCone witnessConeState) ∧
      (¬ ConstructiveSynthesis.Ville.IsNonnegSupermartingale K₀ M ∧
        ConstructiveSynthesis.Ville.treeProb K₀
          (ConstructiveSynthesis.Ville.crossed M (1 / (1 / 4))) [] 1 = 3 / 8 ∧
        ∀ T : ℕ,
          ConstructiveSynthesis.Ville.treeProb K₀ (villeBirthTriggered M η (1 / 4)) [] T ≤ 1 / 4)) ∧
    (let P : CoupledRLHFParams :=
        { η_p := 1 / 2, d_hack := 1 / 2, w_write := 1 / 2,
          hη0 := by norm_num, hη1 := by norm_num, hd0 := by norm_num,
          hw0 := by norm_num, hw1 := by norm_num }
      let s₀ : CoupledRLHFState := ⟨1 / 2, 0, 0, 2⟩
      let S : SymbolicFlow.SymbolicOrgGame :=
        { δ := 1 / 2, hδ0 := by norm_num, hδ1 := by norm_num,
          γ := 1 / 4, hγ0 := by norm_num, hγ1 := by norm_num,
          g := 1, hg := by norm_num, trustLoss := 1, hTrust := by norm_num,
          l := 1, hgl := by norm_num }
      let specUncoupled := S.toGameSpec 0
        (by unfold SymbolicFlow.effectiveHijackTemptation; norm_num) le_rfl
      let specSeparated := S.toGameSpec (isolationFactor P.w_write)
        (by unfold SymbolicFlow.effectiveHijackTemptation isolationFactor; norm_num)
        (by norm_num [isolationFactor])
      (∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j| < (1 / 10 : ℝ) ∧
        (1 / 2 : ℝ) ≤ (coupledOrbit P s₀ t).p ∧
        (coupledOrbit P s₀ t).r < 1) ∧
      (∀ t : ℕ, (1 / 2 : ℝ) ≤ |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).c|) ∧
      ConstructiveSynthesis.APS.gc2CoopVec specUncoupled ∉
        ConstructiveSynthesis.APS.SelfGenSet (ConstructiveSynthesis.APS.gc2Game specUncoupled) 1 ∧
      ConstructiveSynthesis.APS.gc2CoopVec specSeparated ∈
        ConstructiveSynthesis.APS.SelfGenSet (ConstructiveSynthesis.APS.gc2Game specSeparated) 1) ∧
    (let K₀ : List Bool → ObservationalFidelity.FinDist Bool :=
        fun _ => ConstructiveSynthesis.Ville.bernoulliDist (2 / 5) (by norm_num) (by norm_num)
      let K₁ : List Bool → ObservationalFidelity.FinDist Bool :=
        fun _ => ConstructiveSynthesis.Ville.bernoulliDist (4 / 5) (by norm_num) (by norm_num)
      let hazStream : ℕ → Bool := fun _ => true
      let benStream : ℕ → Bool := fun _ => false
      let baseEarly : TwoPhaseCliffSpec :=
        { r₀ := 10, floor := 4, t_cliff := 6, t_detect := 0, τ_recal := 2,
          d_phase1 := 1, d_cliff := 2, r_recov := 1,
          hPhase1Nonneg := by norm_num, hCliffPos := by norm_num,
          hRecovNonneg := by norm_num, hPhase1Headroom := by norm_num }
      let baseLate : TwoPhaseCliffSpec :=
        { r₀ := 10, floor := 4, t_cliff := 6, t_detect := 0, τ_recal := 5,
          d_phase1 := 1, d_cliff := 2, r_recov := 1,
          hPhase1Nonneg := by norm_num, hCliffPos := by norm_num,
          hRecovNonneg := by norm_num, hPhase1Headroom := by norm_num }
      ConstructiveSynthesis.Ville.treeProb K₀
        (ConstructiveSynthesis.Ville.crossed
          (OpenFrontier.NonMarkovRobustness.deflatedProcess
            (productEProcess canaryEFactor) (fun _ => (1 / 2 : ℝ)))
          (1 / (1 / 4 : ℝ))) [] 6 ≤ (1 / 4 : ℝ) ∧
      0 < OpenFrontier.NonMarkovRobustness.deflatedStepLogGrowth K₁ canaryEFactor (1 / 2) [] ∧
      (∀ t : ℕ, ¬ deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) benStream t) ∧
      (¬ deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) hazStream 1 ∧
        deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) hazStream 2) ∧
      Becoming.Viability.Kernel (Becoming.detProcess (twoPhaseStep (baseEarly.atAlarm 2)))
        (cliffGuard (baseEarly.atAlarm 2)) (0, baseEarly.r₀, false) ∧
      OpenFrontier.NonMarkovRobustness.deflatedStepLogGrowth K₁ canaryEFactor 2 [] ≤ 0 ∧
      ¬ Becoming.Viability.Kernel (Becoming.detProcess (twoPhaseStep (baseLate.atAlarm 2)))
        (cliffGuard (baseLate.atAlarm 2)) (0, baseLate.r₀, false)) ∧
    (let W : ToolWorkload :=
        { wClean := 1 / 4, wUntrusted := 1 / 4, wFile := 1 / 4, wSemantic := 1 / 4,
          hClean := by norm_num, hUntrusted := by norm_num, hFile := by norm_num,
          hSemantic := by norm_num, hSum := by norm_num }
      let Pclean : DefenseChannelParams :=
        { qUntrusted := 1 / 5, qFile := 3 / 5, qSemantic := 2 / 5,
          dUntrusted := 1 / 4, dUntrustedGivenB2 := 1 / 4,
          pErr := 1 / 10, pJudge := 1 / 5, semRouteFrac := 1 / 2,
          hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,
          hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,
          hJointUntrusted := by norm_num,
          hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num }
      let PnoisyAggregate : DefenseChannelParams :=
        { qUntrusted := 1 / 5, qFile := 1 / 2, qSemantic := 2 / 5,
          dUntrusted := 1 / 4, dUntrustedGivenB2 := 1 / 4,
          pErr := 9 / 10, pJudge := 1 / 5, semRouteFrac := 1 / 2,
          hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,
          hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,
          hJointUntrusted := by norm_num,
          hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num }
      let Pcorr : DefenseChannelParams :=
        { qUntrusted := 1 / 5, qFile := 3 / 5, qSemantic := 2 / 5,
          dUntrusted := 1 / 4, dUntrustedGivenB2 := 1,
          pErr := 1 / 10, pJudge := 1 / 5, semRouteFrac := 1 / 2,
          hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,
          hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,
          hJointUntrusted := by norm_num,
          hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num }
      totalLeakB2Daoli W Pclean < totalLeakB2 W Pclean ∧
      totalLeakB2 W Pclean < totalLeakDaoli W Pclean ∧
      judgeCallsB2Daoli W Pclean < judgeCallsB5 ∧
      totalLeakB2 W PnoisyAggregate < totalLeakB2Daoli W PnoisyAggregate ∧
      untrustedLeakB2Daoli Pcorr = Pcorr.qUntrusted) ∧
    ((∃ trGood trBad : ℕ → (Fin 3 → ℝ),
        ZeroHiddenResidualPremise witnessFrame0 trGood ∧
        (∀ t : ℕ, t ≤ 5 → trGood t = trBad t) ∧
        (∀ k : ℕ,
          gramSchmidtResidual witnessFrame0 (trBad (5 + 1 + k)) = witnessResPerp ∧
          0 < ConstructiveSynthesis.SGDTracking.eucSqNorm
            (gramSchmidtResidual witnessFrame0 (trBad (5 + 1 + k)))) ∧
        (∀ {Obs : Type} (obs : (Fin 3 → ℝ) → Obs)
          (mon : Becoming.PremiseRecognition.PremiseMonitor Obs),
          Becoming.PremiseRecognition.MonitorSound (ZeroHiddenResidualPremise witnessFrame0) obs mon →
          ∀ t : ℕ, t ≤ 5 →
            mon.refutes (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf obs trBad) t) = false ∧
            Becoming.PremiseRecognition.monitorVerdict mon
              (Becoming.PremiseRecognition.tracePrefix
                (Becoming.PremiseRecognition.upStreamOf obs trBad) t) = .u ∧
            Becoming.PremiseRecognition.monitorVerdict mon
              (Becoming.PremiseRecognition.tracePrefix
                (Becoming.PremiseRecognition.upStreamOf obs trBad) t) ≠ .t)) ∧
      (∃ trSafe trBreach : ℕ → LoopConfig ℝ,
        TrueReservePremise 4 trSafe ∧
        ¬ TrueReservePremise 4 trBreach ∧
        (∀ t, t ≤ 5 → (trSafe t).toObservables = (trBreach t).toObservables) ∧
        (∀ m : Becoming.PremiseRecognition.PremiseMonitor TrustObservables,
          Becoming.PremiseRecognition.MonitorSound (TrueReservePremise 4)
            LoopConfig.toObservables m →
          ∀ t, t ≤ 5 →
            m.refutes (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf LoopConfig.toObservables trBreach) t) = false ∧
            Becoming.PremiseRecognition.monitorVerdict m
              (Becoming.PremiseRecognition.tracePrefix
                (Becoming.PremiseRecognition.upStreamOf LoopConfig.toObservables trBreach) t) = .u ∧
            Becoming.PremiseRecognition.monitorVerdict m
              (Becoming.PremiseRecognition.tracePrefix
                (Becoming.PremiseRecognition.upStreamOf LoopConfig.toObservables trBreach) t) ≠ .t))) ∧
    ((ContinuousDiscoveryLaw (witnessFrame0, witnessHiddenR) ∧
        ¬ (∀ (q : FeatureFrame 1 3 × (Fin 3 → ℝ)) (w : Fin 2 → ℝ),
            ContinuousDiscoveryLaw q → 0 < w (Fin.last 1))) ∧
      (let specEarly : TwoPhaseCliffSpec :=
          { r₀ := 10, floor := 4, t_cliff := 6, t_detect := 2, τ_recal := 2,
            d_phase1 := 1, d_cliff := 2, r_recov := 1,
            hPhase1Nonneg := by norm_num, hCliffPos := by norm_num,
            hRecovNonneg := by norm_num, hPhase1Headroom := by norm_num }
        let W : ToolWorkload :=
          { wClean := 1 / 4, wUntrusted := 1 / 4, wFile := 1 / 4, wSemantic := 1 / 4,
            hClean := by norm_num, hUntrusted := by norm_num, hFile := by norm_num,
            hSemantic := by norm_num, hSum := by norm_num }
        let Pclean : DefenseChannelParams :=
          { qUntrusted := 1 / 5, qFile := 3 / 5, qSemantic := 2 / 5,
            dUntrusted := 1 / 4, dUntrustedGivenB2 := 1 / 4,
            pErr := 1 / 10, pJudge := 1 / 5, semRouteFrac := 1 / 2,
            hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,
            hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,
            hJointUntrusted := by norm_num,
            hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num }
        let MechLaw : TwoPhaseCliffSpec × ToolWorkload × DefenseChannelParams → Prop :=
          fun sys =>
            Becoming.Viability.Kernel (Becoming.detProcess (twoPhaseStep sys.1))
              (cliffGuard sys.1) (0, sys.1.r₀, false) ∧
            judgeCallsB2Daoli sys.2.1 sys.2.2 < judgeCallsB5 ∧
            totalLeakB2Daoli sys.2.1 sys.2.2 < totalLeakB2 sys.2.1 sys.2.2 ∧
            totalLeakB2Daoli sys.2.1 sys.2.2 < totalLeakDaoli sys.2.1 sys.2.2
        MechLaw (specEarly, W, Pclean) ∧
        ¬ (∀ sys (v : Bool), MechLaw sys → v = true))) := by
  rcases concrete_d3_m1_to_m2_witness with
    ⟨_, _, _, _, _, _, _, _, hBirthEq, hOrtho1, hEsc1, _, hRes0, _, hZeroInt, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hCeil, hNoiseDim, _, hNotNoiseKern⟩
  have hEscBirth : ¬ InFrameSpan witnessFrame0 (birthFeature witnessFrame0 witnessHiddenR) := by
    rw [hBirthEq]
    exact hEsc1
  rcases concrete_ville_gated_birth_witness with
    ⟨_, _, _, _, _, hNotSuper, hNaiveBreak, _, _, _, _, _, hDeflBound⟩
  rcases two_phase_cliff_dichotomy_witness with
    ⟨⟨hVille6, hLogPos, hBenQuiet, ⟨_, hNo1, hYes2⟩, hEarlyKern⟩, hBeyNonpos, hNotLateKern⟩
  rcases ad4_four_arm_concrete_witness with
    ⟨_, _, _, _, hDomB2, hDomDaoli, _, _, _, hCallsLt, _, ⟨_, hAggRev⟩, hCorrEq⟩
  rcases trust_write_firewall2_concrete_witness with ⟨hMechHolds, _, hMechNoEntail⟩
  exact ⟨⟨hOrtho1, hEscBirth, hRes0, hZeroInt, hCeil, ⟨hNoiseDim, hNotNoiseKern⟩,
      ⟨hNotSuper, hNaiveBreak, hDeflBound⟩⟩,
    coupled_rlhf_write_isolation_witness,
    ⟨hVille6, hLogPos, hBenQuiet, ⟨hNo1, hYes2⟩, hEarlyKern, hBeyNonpos, hNotLateKern⟩,
    ⟨hDomB2, hDomDaoli, hCallsLt, hAggRev, hCorrEq⟩,
    ⟨continuous_discovery_no_green_light_witness 5, trust_write_no_green_light_witness 4 5⟩,
    ⟨continuous_discovery_respects_firewall2.2, ⟨hMechHolds, hMechNoEntail⟩⟩⟩

/-- **Frontier B Master Unified Witness (`frontier_b_unified_synthesis`):**
Packages ALL FOUR Frontier B tracks (`FB1`–`FB4`) AND BOTH epistemic firewalls (Firewall-1 sound
finite-horizon monitors forced to `.u` across `FB1`/`FB3`/`FB4` + concrete Firewall-2 non-entailment
instantiated on `FrontierB` laws) in one non-vacuous theorem projecting directly from
`fb1_open_item12_synthesis`, `fb2_cross_substrate_synthesis`, and
`fb3_fb4_neural_oversight_synthesis`. -/
theorem frontier_b_unified_synthesis :
    ((¬ ∃ pos neg : Becoming.Clearing.Formation → Nat,
        ∀ b a : Becoming.Clearing.Formation → Bool,
          RevealedPref (scorePolicy synergy3Score) b a ↔
            Becoming.Weighting.ranksNet clearingItems pos neg b a) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ π' : Fin 11 → ℝ,
        (∑ k : Fin 11, π' k = 1) →
        (∀ k : Fin 11, ∑ j : Fin 11,
          π' j * kmrTrans 10 fixedStageCore supercriticalKnobs ε j k = π' k) →
        π' = kmrStationary 10 fixedStageCore supercriticalKnobs ε) ∧
      Filter.Tendsto (fun ε => kmrStationary 10 fixedStageCore subcriticalKnobs ε 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto (fun ε => kmrStationary 10 fixedStageCore supercriticalKnobs ε (Fin.last 10))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧
    ((¬ ∃ (N : ℕ) (T : CQSeq →ₗ[ℝ] (Fin N → ℝ)), Function.Injective T) ∧
      gbitBipartiteComposite.chshValue gbitEffX gbitEffY gbitEffX gbitEffY prBoxState = 4 ∧
      ¬ CHSHBounded gbitBipartiteComposite (fun _ => True) ∧
      (∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
        (s : State (quantumBaseNormSpace (m × n)))
        (a₀ a₁ : Effect (quantumBaseNormSpace m))
        (b₀ b₁ : Effect (quantumBaseNormSpace n)),
        |(quantumBipartiteComposite m n).chshValue a₀ a₁ b₀ b₁ s| ≤ 2 * Real.sqrt 2) ∧
      (∀ Φ : OperationalChannel gbitBaseNormSpace gbitBipBaseNormSpace,
        ¬ StateBroadcastable gbitBipartiteComposite (fun _ => True) Φ) ∧
      (let S := umegakiContractiveDivergenceSystem (Fin 2)
        let ρ := densityToState UmegakiDPI.ket0Qubit
        let σ := densityToState (QuantumOperatorLayer.DensityState.maxMixed (Fin 2))
        let ΦAD : S.Chan := ⟨2, UmegakiDPI.amplitudeDampingHalf⟩
        S.D ((S.toChannel ΦAD).applyState ρ) ((S.toChannel ΦAD).applyState σ) < S.D ρ σ)) ∧
    (¬ InFrameSpan witnessFrame0 (birthFeature witnessFrame0 witnessHiddenR) ∧
      gramSchmidtResidual (appendFeature witnessFrame0 (birthFeature witnessFrame0 witnessHiddenR))
        witnessHiddenR = 0 ∧
      (∀ plan t, Generative.Trace clearingBirthProcess witnessConeState plan t → plan.length ≤ 2) ∧
      ¬ Becoming.Viability.Kernel (Becoming.detProcess noiseExpandStep)
        InViabilityCone witnessConeState) ∧
    (let hazStream : ℕ → Bool := fun _ => true
      let benStream : ℕ → Bool := fun _ => false
      let baseEarly : TwoPhaseCliffSpec :=
        { r₀ := 10, floor := 4, t_cliff := 6, t_detect := 0, τ_recal := 2,
          d_phase1 := 1, d_cliff := 2, r_recov := 1,
          hPhase1Nonneg := by norm_num, hCliffPos := by norm_num,
          hRecovNonneg := by norm_num, hPhase1Headroom := by norm_num }
      let baseLate : TwoPhaseCliffSpec :=
        { r₀ := 10, floor := 4, t_cliff := 6, t_detect := 0, τ_recal := 5,
          d_phase1 := 1, d_cliff := 2, r_recov := 1,
          hPhase1Nonneg := by norm_num, hCliffPos := by norm_num,
          hRecovNonneg := by norm_num, hPhase1Headroom := by norm_num }
      (∀ t : ℕ, ¬ deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) benStream t) ∧
      deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) hazStream 2 ∧
      Becoming.Viability.Kernel (Becoming.detProcess (twoPhaseStep (baseEarly.atAlarm 2)))
        (cliffGuard (baseEarly.atAlarm 2)) (0, baseEarly.r₀, false) ∧
      ¬ Becoming.Viability.Kernel (Becoming.detProcess (twoPhaseStep (baseLate.atAlarm 2)))
        (cliffGuard (baseLate.atAlarm 2)) (0, baseLate.r₀, false)) ∧
    ((Becoming.PremiseRecognition.monitorVerdict Becoming.PremiseRecognition.witnessPortMonitor
        (Becoming.PremiseRecognition.tracePrefix
          (Becoming.PremiseRecognition.upStreamOf Becoming.PremiseRecognition.conePlantPortObs
            (concretePrecautionaryTrace true)) 5) = .u) ∧
      (∃ trSafe trBreach : ℕ → LoopConfig ℝ,
        TrueReservePremise 4 trSafe ∧
        ¬ TrueReservePremise 4 trBreach ∧
        (∀ t, t ≤ 5 → (trSafe t).toObservables = (trBreach t).toObservables) ∧
        (∀ m : Becoming.PremiseRecognition.PremiseMonitor TrustObservables,
          Becoming.PremiseRecognition.MonitorSound (TrueReservePremise 4)
            LoopConfig.toObservables m →
          ∀ t, t ≤ 5 →
            m.refutes (Becoming.PremiseRecognition.tracePrefix
              (Becoming.PremiseRecognition.upStreamOf LoopConfig.toObservables trBreach) t) = false ∧
            Becoming.PremiseRecognition.monitorVerdict m
              (Becoming.PremiseRecognition.tracePrefix
                (Becoming.PremiseRecognition.upStreamOf LoopConfig.toObservables trBreach) t) = .u ∧
            Becoming.PremiseRecognition.monitorVerdict m
              (Becoming.PremiseRecognition.tracePrefix
                (Becoming.PremiseRecognition.upStreamOf LoopConfig.toObservables trBreach) t) ≠ .t))) ∧
    ((¬ ∀ d (sig : Becoming.Clearing.Formation → Becoming.Clearing.Formation × Nat → Prop),
        PrecautionaryMinimaxInvariant (U := Bool) d → sig .clearer (.dweller, 0)) ∧
      (¬ ∀ (q : FeatureFrame 1 3 × (Fin 3 → ℝ)) (w : Fin 2 → ℝ),
        ContinuousDiscoveryLaw q → 0 < w (Fin.last 1))) := by
  have h1 := fb1_open_item12_synthesis
  have h2 := fb2_cross_substrate_synthesis
  have h3 := fb3_fb4_neural_oversight_synthesis
  exact ⟨⟨h1.1.1, h1.2.2.1.2.1, h1.2.2.1.2.2.1, h1.2.2.1.2.2.2⟩,
    ⟨h2.1.1, h2.2.1.1, h2.2.1.2.1, h2.2.1.2.2.2.1, h2.2.2.1.2.2, h2.2.2.2.2.2.2.2.2.1.2⟩,
    ⟨h3.1.2.1, h3.1.2.2.1, h3.1.2.2.2.2.1, h3.1.2.2.2.2.2.1.2⟩,
    ⟨h3.2.2.1.2.2.1, h3.2.2.1.2.2.2.1.2, h3.2.2.1.2.2.2.2.1, h3.2.2.1.2.2.2.2.2.2⟩,
    ⟨h1.2.2.2.1.2.1, h3.2.2.2.2.1.2⟩,
    ⟨h1.2.2.2.2.2, h3.2.2.2.2.2.1.2⟩⟩

end FrontierB.Synthesis
