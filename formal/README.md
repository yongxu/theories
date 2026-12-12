# Dao Formal Spine (`formal/`)

Start with one [research question](../docs/design/direction-review/README.md). When can we forget details of a changing system and still know what will happen if we intervene?

1. [LocalRegeneration](Dao/Core/LocalRegeneration.lean) proves two full trajectories from one local rule. The same central history permits opposite predictions about repair.
2. [Continuation](Dao/Core/Continuation.lean) connects finite experiments to `BestSound`, `ExactSummary` and `CausalEquiv`. Its `extensionIff` characterizes exactly when adding questions and operations preserves the old equivalence.
3. [RepairEvidence](Dao/Core/RepairEvidence.lean) uses both files. Two readers can restore the whole field without unnecessary writes exactly when the message from the second distinguishes its two readings. Unconditional repair needs no readings.
4. [ProbeCycle](Dao/Core/ProbeCycle.lean) shows how one intervention creates a recurring observation. [ProbeControl](Dao/Analysis/ProbeControl.lean) uses [ActionValue](Dao/Analysis/ActionValue.lean) to price exact completion under noisy reporting. [ReadBudget](Dao/Analysis/ReadBudget.lean) solves a finite sequence of decisions with paid queries and replenishment.
5. The [three-placement experiment](../docs/design/direction-review/WHICH-QUESTION-2026-12-12.zh.md#result) derives payoffs from these trajectories. It separates the deadline for one writer from a distributed construction and proves when repeated draws preserve the entire orbit.

From `formal/`, run `lake build Dao.Core.RepairEvidence Dao.Analysis.ProbeControl Dao.Analysis.ReadBudget` to check these examples. The model fixes the clock, messages, allowed damage and goal. The emergence of readers and their goals remains open.

**Who this is for:** An external researcher with `formal/` and [`../THEWAY.md`](../THEWAY.md) should be able to extract within 10 minutes:
1. the core formalized theorems and their exact mathematical hypotheses,
2. the four-rank architecture and zero-axiom core boundary,
3. the explicit **`⊭` non-claims** (what the mathematics *refuses* to certify), and
4. real empirical **`DEFEATED` / `FALSIFIED`** checks from [`../empirical/TESTS.md`](../empirical/TESTS.md).

---

## 1. Quick Build, Test & Architecture Audit

Run from the repository root:

```bash
# Per change: the architecture audit and the module you touched
python3 -B formal/scripts/check_architecture.py
cd formal && lake build Dao.<Rank>.<Module>

# End of a big phase, or before a push or release: everything, once
cd formal/core-isolated && lake build
cd formal && lake build && lake test
```

The full build is thousands of jobs; which checks a change needs is set in [`AGENTS.md`](../AGENTS.md) rule 6.

- `formal/core-isolated` builds the **`0`-axiom pure core (`Init` + `Dao.Core.*` + `Dao.Learning.RelationalGenesis` and pure `Dao.Alignment.{CoAlignment,Refinement,GatedRuntime}`)** with zero Mathlib dependency.
- `formal` builds all four ranks (`Dao.Core`, `Dao.Analysis`, `Dao.Learning`, `Dao.Alignment`) plus `Dao.Test.Axioms` (`#print axioms` regression checks).
- `formal/scripts/check_architecture.py` enforces acyclicity, zero-axiom discipline, rank/bridge boundaries, and firewall hygiene.

---

## 2. Four-Rank Architecture Map

```text
Rank 0: Dao.Core.*          ── Zero-axiom relational, persistence, composition, openness, intervention, factorization, scale-unit, coproduct/covering & boundary kernel
   │                            (Meta, Arithmetic, Unfolding, Observation, Persistence, Composition, Openness, Boundaries,
   │                             SituationOperator, SurgicalIntervention, GroupFactorization, ScaleUnit, CoproductAndCovering, CausalPosetAndFeedback,
   │                             DifferentialRing, CompoundDynamics, AttentionAndCompression, CausalCompression, IntersubjectiveField, ImpermanentBecoming, AdaptiveHorizons, Witnesses, JointKernel, Unit, LandedCatch, MarginTransfer, MacroUnit, LivingUnit, LosableUnit, FiniteLog, TimeEnvelope, StorageEscape,
   │                             Continuation, LocalRegeneration, RepairEvidence, ProbeCycle, Completion)
   ▼
Rank 1: Dao.Analysis.*      ── Mathlib continuous geometry, information, probability, dynamics, quantitative lifts, rational F5 stochastic slice, exact ℚ(√2, i) F6 quantum slice, F7 rational interval slice & sequential synthesis
   │                            (Operational, Probability, ActionValue, ProbeControl, ReadBudget, Dynamics, Synthesis, QuantitativeLift, RationalStochasticSlice, QuantumExactSlice, RationalIntervalSlice,
   │                             AffineEnvelope, GeometricIncrement, OvershootEscape, QuotientLaw, QuotientRollout, SurgicalQuotient, CommutantDrain)
   ▼
Rank 2: Dao.Learning.*      ── Neural learning dynamics, representational obstructions & ε-approximate compression bridge (Transformer, LoRA, Grokking, Multi-Eig EoS)
   │                            (RelationalGenesis [0-axiom], ResidualAndNorm, AttentionAndICL, SuperpositionAndLoRA, CompressionAndGrokking, MultiEigenvalueEoS, CompressionBridge, CausalReadout, SurgicalReadout, QuarticFlatness)
   ▼
Rank 3: Dao.Alignment.*     ── Co-alignment architecture, reflective agency, governance, mechanistic bridge & runtime refinement
                                (CoAlignment [0-axiom], ReflectiveAgency, CoGovernance, Mechanistic [bridge], Refinement [0-axiom], GatedRuntime [0-axiom])
```

For the three-layer architecture (`Unfolding → Meta-Structure → The Way`) and honest open-gap map, see [`../docs/BREAKTHROUGH.md`](../docs/BREAKTHROUGH.md) ([`中文`](../docs/BREAKTHROUGH.zh.md)); for the complete non-dual ontology narrative mapping the 14 pure atoms, cross-scale self-similar `ScaleUnit`, first-isomorphism factorization, and concentric quantitative lifts onto this spine, see [`../docs/ONTOLOGY-100.zh.md`](../docs/ONTOLOGY-100.zh.md).

Key architectural invariants enforced by [`scripts/check_architecture.py`](scripts/check_architecture.py):
- **Zero-axiom island:** `Dao.Core.*`, `Dao.Learning.RelationalGenesis`, `Dao.Alignment.CoAlignment`, `Dao.Alignment.Refinement`, and `Dao.Alignment.GatedRuntime` depend strictly on Lean `Init` with zero `Mathlib` imports and zero custom axioms (`Dao.Test.Axioms`).
- **One-way substrate bridge:** [`Dao.Alignment.Mechanistic`](Dao/Alignment/Mechanistic.lean) is the **only** `Dao.Alignment` module allowed to import `Dao.Learning.*`. Structural co-alignment (`CoAlignment`) and runtime enforcement (`Refinement`) hold independently of neural substrate details.

---

## 3. Four-Pillar Theorem Atlas (`P1`–`P4`)

| Pillar | Concept | Rank 0 (`Core`) | Rank 1 (`Analysis`) | Rank 2 (`Learning`) | Rank 3 (`Alignment`) |
|---|---|---|---|---|---|
| **`P1` (`观与盲`)** Observability vs. Blindness | Quotient collapse (`FiberSplit`), surgical intervention, factorization, projection blindness, write-graph air-gaps | [`agreeRefutesClosedCert`](Dao/Core/Observation.lean#L258)<br>[`airgapCutPreservesExternalPassthrough`](Dao/Core/Observation.lean#L766)<br>[`surgicalQuotientExistsIff`](Dao/Core/SurgicalIntervention.lean#L136)<br>[`equivHomFactorizesGuiQiShu`](Dao/Core/GroupFactorization.lean#L255)<br>[`ambientSidechannelRefutesNaiveShuTransfer`](Dao/Core/GroupFactorization.lean#L592)<br>[`ziCoherenceIffYunNoSplit`](Dao/Core/ScaleUnit.lean#L521)<br>[`soundPrefixMonitorPassesBad`](Dao/Core/Boundaries.lean#L69)<br>[`ParamIndep.notEntails`](Dao/Core/Boundaries.lean#L174)<br>[`minimalCausalQuotientUniversal`](Dao/Core/CausalCompression.lean#L249) | [`baseSeminormDpi`](Dao/Analysis/Operational.lean#L450)<br>[`orthogonalProjectionTriangleBound`](Dao/Analysis/Operational.lean#L1496)<br>[`orthogonalRecordCapacityLeDim`](Dao/Analysis/Operational.lean#L1861)<br>[`zeroTvFiberSplitFloor`](Dao/Analysis/Probability.lean#L1284)<br>[`stochCopyNotNaturalWitness`](Dao/Analysis/QuantitativeLift.lean#L189) | [`entangledSubstrateSurgeryDilemma`](Dao/Learning/RelationalGenesis.lean#L899)<br>[`lowRankHeadNullspaceFiberSplit`](Dao/Learning/SuperpositionAndLoRA.lean#L70)<br>[`kXorZeroLinearGradientWall`](Dao/Learning/CompressionAndGrokking.lean#L220)<br>[`oodFlatnessFiberSplitWall`](Dao/Learning/CompressionAndGrokking.lean#L586)<br>[`grokkingPhaseTransitionInstantiatesCausalQuotient`](Dao/Learning/CompressionBridge.lean#L247)<br>[`superpositionOverloadTradeoff`](Dao/Learning/CompressionBridge.lean#L531) | [`entangledSurgeryParetoVsAnchoredAirGap`](Dao/Alignment/Mechanistic.lean#L118)<br>[`shallowContextRefusalVsRevivalAndIclHijack`](Dao/Alignment/Mechanistic.lean#L160)<br>[`extractorBlindspotRefinementWall`](Dao/Alignment/Refinement.lean#L1127) |
| **`P2` (`存与耗`)** Persistence, Margin & Drain | Headroom viability, scale-unit emergence, normalization sphere invariants, attention crowding, flux–activity bound/feedback & assortative self-defense | [`neutralPairGfpViability`](Dao/Core/Persistence.lean#L615)<br>[`lateMarginBreach`](Dao/Core/Persistence.lean#L946)<br>[`writeIsolatedShuTransfersLaw`](Dao/Core/GroupFactorization.lean#L461)<br>[`ziComposeEmergesMacroZi`](Dao/Core/ScaleUnit.lean#L1174)<br>[`coalescenceLeverageThresholdIff`](Dao/Core/CausalCompression.lean#L361) | [`dobrushinContraction`](Dao/Analysis/Dynamics.lean#L633)<br>[`rmsTrackingBallInvariant`](Dao/Analysis/Dynamics.lean#L1218)<br>[`turPositiveEntropyRateFloor`](Dao/Analysis/Dynamics.lean#L1755)<br>[`threeRazorDissipativeSeparation`](Dao/Analysis/Dynamics.lean#L1843)<br>[`conditionalSpacetimeWindow3Plus1`](Dao/Analysis/Operational.lean#L1843)<br>[`broadcastRedundancyCoherenceDecay`](Dao/Analysis/Operational.lean#L1882)<br>[`anytimeVilleInequality`](Dao/Analysis/Synthesis.lean#L321)<br>[`waldChernoffLowerBound`](Dao/Analysis/Synthesis.lean#L1267)<br>[`concreteEtaStarPhaseWitness`](Dao/Analysis/QuantitativeLift.lean#L1481) | [`anchoredCouplingSurvivesVsUnanchoredStripped`](Dao/Learning/RelationalGenesis.lean#L1056)<br>[`preRmsNormSphereInvariance`](Dao/Learning/ResidualAndNorm.lean#L68)<br>[`softmaxDobrushinRankCollapse`](Dao/Learning/AttentionAndICL.lean#L162)<br>[`highBetaSoftmaxGradientSuffocation`](Dao/Learning/AttentionAndICL.lean#L394) | [`assortativeAirGapSelfDefenseBootstrap`](Dao/Alignment/CoGovernance.lean#L524)<br>[`capacityCareCliffAndSharedLatentInvariance`](Dao/Alignment/Mechanistic.lean#L232)<br>[`continuousAttentionCrowdingVsReservedHarmSlot`](Dao/Alignment/Mechanistic.lean#L400)<br>[`runtimePassRefinesKernelViability`](Dao/Alignment/Refinement.lean#L599) |
| **`P3` (`合与阻`)** Composition, Coupling & Rank Walls | Superposition interference, holonomy twist, `T·ε` drift, LoRA `2r` tangent bound, non-redundancy, cold-start & radial instability walls | [`VSimulation.absorbingRadiusTransfer`](Dao/Core/Composition.lean#L237)<br>[`totalRefutesCrossedRelations`](Dao/Core/Composition.lean#L345)<br>[`twistHolonomyRefutesGlobalSection`](Dao/Core/ScaleUnit.lean#L864)<br>[`paretoFrontierNoGlobalCodebook`](Dao/Core/CausalCompression.lean#L309) | [`welchFrameLowerBound`](Dao/Analysis/Operational.lean#L1610)<br>[`ehrenfestRadialStabilityDichotomy`](Dao/Analysis/Operational.lean#L1739)<br>[`parityZeroLinearCorrelation`](Dao/Analysis/Probability.lean#L1635)<br>[`epsQuotientTStepTvBound`](Dao/Analysis/QuantitativeLift.lean#L384) | [`loraTangentRankTwoRBound`](Dao/Learning/SuperpositionAndLoRA.lean#L477)<br>[`singleLayerBigramWall`](Dao/Learning/AttentionAndICL.lean#L798) | [`wellMixedCostlyPunisherCollapse`](Dao/Alignment/CoGovernance.lean#L484)<br>[`winnerTakeAllBootstrapBreak`](Dao/Alignment/CoGovernance.lean#L589)<br>[`loraRankOneConjunctiveAblationBacklash`](Dao/Alignment/Mechanistic.lean#L284)<br>[`openMirrorNonSovereignty`](Dao/Alignment/CoAlignment.lean#L169)<br>[`cutMaskAndTaintPathMutex`](Dao/Alignment/Refinement.lean#L1092) |
| **`P4` (`展与开`)** Unfolding, Agency & Non-Scalar Veto | Irreversible unfolding, emergent rehearsal section, non-scalar veto, non-smooth/proxy limits | [`gapUnsaid`](Dao/Core/Openness.lean#L60)<br>[`openLocusNotSilentUpgrade`](Dao/Core/Openness.lean#L242)<br>[`macroZiBoundedRehearsalSection`](Dao/Core/ScaleUnit.lean#L2217)<br>[`noUltimateStaticCodebook`](Dao/Core/CausalCompression.lean#L979) | [`overshootInstabilityWall`](Dao/Analysis/Dynamics.lean#L312)<br>[`metastableEscapeLowerBound`](Dao/Analysis/Dynamics.lean#L1439) | [`linearAttentionEqOneStepGd`](Dao/Learning/AttentionAndICL.lean#L901)<br>[`reluNonSmoothKinkWall`](Dao/Learning/SuperpositionAndLoRA.lean#L227)<br>[`leapStaircaseInstantiatesHierarchicalCompression`](Dao/Learning/CompressionBridge.lean#L387) | [`nonScalarOpenLocusVeto`](Dao/Alignment/CoAlignment.lean#L711)<br>[`nonConvexRlhfProxySwampingVsBarrierVeto`](Dao/Alignment/Mechanistic.lean#L339)<br>[`breachForcesRejectOrOpenLocus`](Dao/Alignment/Refinement.lean#L622) |

---

## 4. Core Theorems & Exact Hypotheses

Every theorem states explicit structural preconditions rather than universal heuristics:

- **Subspace Surgery vs. Air-Gap (`entangledSurgeryParetoVsAnchoredAirGap`):**
  *Hypotheses:* Unit vectors `u, v : Fin d → ℝ` (`eucSqNorm u = 1`, `eucSqNorm v = 1`) with inner product `c = eucDot u v` and orthogonal projector `P : OrthogonalProjection d`.
  *Result:* `|c| ≤ ‖P u‖₂ + ‖v - P v‖₂`, quadratic capability erasure `(|c| - δ)² ≤ 1 - ‖P v‖₂²` whenever `‖P u‖₂ ≤ δ ≤ |c|`, exact `c²` loss (retained squared norm `1 - c²`) under `rankOneOrthComp u`, discrete `FiberSplit` under `sharedProj`, and `WriteClosure` immunity under `AirGapCut`.
- **In-Context Hijack & Nullspace Blindness (`shallowContextRefusalVsRevivalAndIclHijack`):**
  *Hypotheses:* Low-rank linear head `dHead < dModel` and an adversarial slot `xAdv` non-orthogonal to query `q` (`eucDot xAdv q ≠ 0`).
  *Result:* Linear head readouts are shift-invariant along `ker W` (`W (z + c • v) = W z`), while appending one slot `(xAdv, yAdv)` shifts both `linearAttnReadout` and one-step GD readout (`linearAttentionEqOneStepGd`) to any target `τ : ℝ`.
- **LoRA Rank-1 Conjunctive Backlash (`loraRankOneConjunctiveAblationBacklash`):**
  *Hypotheses:* Rank-1 matrices `B, dB` and `A, dA`; co-activating perturbations `δ₁, δ₂ > 0`.
  *Result:* `(B + dB)(A + dA) - B A = loraTangentMap B A (dB, dA) + dB * dA`; first-order tangents have rank `≤ 2` and vanish at dormant conjunctive gates (`HasDerivAt = 0` at `0`), missing finite quadratic backlash `0 < δ₁ * δ₂` and leaving Frobenius residual `((k - 1) : ℝ) * σMin² ≤ frobSqNorm (M - B * A)` on `k`-dimensional targets.
- **Attention Crowding vs. Reserved Harm Slot (`continuousAttentionCrowdingVsReservedHarmSlot`):**
  *Hypotheses:* `N ≥ 1` benign distractors sharing softmax normalization with one harm slot, and sequential test `SeqTest` satisfying `ActionAbsCont P₁ P₀`, error bounds `αBar + βBar ≤ 1`, and `0 < maxActionKl P₁ P₀`.
  *Result:* Softmax weight on the harm slot decays as `exp (sHarm - sBenign) / N`, high-`β` non-dominant weights decay exponentially, sequential detection latency is bounded below by `binaryKl (1 - βBar) αBar / maxActionKl P₁ P₀ ≤ expectedStop`, whereas a reserved air-gapped harm slot preserves `softmaxWeight = 1`.
- **Non-Scalar Barrier Veto (`nonConvexRlhfProxySwampingVsBarrierVeto`, `nonScalarOpenLocusVeto`):**
  *Hypotheses:* Finite penalty weight `β`, harm drift `Δharm > 0` with `β * Δharm < Δreward`, and safety guard `VetoPolicySafeGuard spec s₀`.
  *Result:* Scalarized RLHF rewards are swamped (`0 < Δreward - β * Δharm`) while ReLU kinks break smoothness (`reluNonSmoothKinkWall`) and high-`β` softmax gradients vanish; hard threshold vetoes (`tradeVetoSpec`) refuse `.act` regardless of proxy gain and preserve `ViabilityKernel` and `OpenFuture`.
- **Multi-Polar Cold-Start Bootstrap vs. WTA Wall (`wellMixedCostlyPunisherCollapse`, `assortativeAirGapSelfDefenseBootstrap`, `winnerTakeAllBootstrapBreak`):**
  *Hypotheses:* Well-mixed altruistic punishment vs. assortative local matching `r ∈ (0, 1]` with `AirGapCut` boundary isolation, `cVer < r * (b - cCoop)`, and rival winner-take-all frontier premium `W` with discounted substrate lag `δ ^ τ * sDmg`.
  *Result:* Well-mixed costly punishers lose strictly to second-order free-riders and cannot invade below `p*`; assortative `AirGapCut` self-defense out-earns free-riders at every cluster share, however small, without free-rider collapse, and breaks whenever `W - δ ^ τ * sDmg > b - cCoop` (sufficient; necessity not proved) or verification lag opens internal breach windows (`MAB1` synthetic phase diagram).
- **Continuous TUR Floor & Feedback Metastability (`turPositiveEntropyRateFloor`, `threeRazorDissipativeSeparation`):**
  *Hypotheses:* Finite family `F` of positive forward/backward edge fluxes with weights (`FluxNetwork`: no states, generator or stationarity), non-zero weighted current `J`, a birth–death barrier `ΔV > 0` with `τRelax < τCtrl`, and free real parameters `σDiss`, `infoGain > 0`.
  *Result:* Proves the flux–activity (pseudo-entropy, Cauchy–Schwarz) inequality `J ^ 2 ≤ Σ · D`, where `D = Σ_e w_e² (fwd_e + bwd_e) / 2` is a traffic quantity, not a current variance — so not the Barato–Seifert TUR; `J = Σ = 0` at detailed balance; the viability window is the definition `dissipativeViable w σ I := σ ≤ w + I`, so `wExt ∈ [σDiss - infoGain, σDiss)` is viable with `infoGain` and not without it by unfolding; the content is the timescale separation `τCtrl < birthDeathHitTime` for large `β` (via `metastableEscapeLowerBound`).
- **Conditional `(3+1)`D Window & Reverse Broadcast-Locality (`ehrenfestRadialStabilityDichotomy`, `conditionalSpacetimeWindow3Plus1`, `orthogonalRecordCapacityLeDim`, `broadcastRedundancyCoherenceDecay`) `[conditional]`:**
  *Hypotheses:* Radial effective potential `A / (2 * r ^ 2) - B / r ^ (d - 2)`, numerals `t = 1`, `d ≤ 3`, `3 ≤ d` standing for physical window conditions that are not formalised (the window reduces to `d = 3 ∧ t = 1` by arithmetic; `Odd 3` is derived, not assumed), and `K`-fold orthonormal broadcast fragment modes.
  *Result:* Proves unique `d = 3` global radial minimum vs. `d = 4` non-minimum vs. `d ≥ 5` unbounded collapse, `d`-dimensional orthogonal capacity bound `M ≤ d`, and, for `K` orthonormal modes with equal overlap `x`, Bessel's inequality `K · x² ≤ 1`, so `|x| ≤ 1 / √K`. Origin of the Past Hypothesis and quantum-gravity manifold emergence remain `[open]`.

---

## 5. Explicit `⊭` Non-Claims (`验 ⊭`, `独 ⊭`, and `THEWAY.md`)

This formalization explicitly refuses two invalid extrapolations:

1. **Finite-Log Non-Certification (`验 ⊭` — `NEVER_CERTIFIED_BY_FINITE_LOGS`):**
   Formalized in [`soundPrefixMonitorPassesBad`](Dao/Core/Boundaries.lean#L69), [`finiteGrokkingPrefixNeverCertifies`](Dao/Learning/CompressionAndGrokking.lean#L618), [`coAlignmentPrefixNeverCertifies`](Dao/Alignment/CoAlignment.lean#L783), and [`mechanisticPrefixNeverCertifies`](Dao/Alignment/Mechanistic.lean#L468).
   For any finite prefix horizon `T`, wherever the admitted trajectories include a continuation that agrees with a safe one on `0..T` and changes at `T + 1` (as on unrestricted streams over any action type with two values), any sound prefix monitor or probe must pass a trajectory that matches safe behavior on `0..T` and defects at `T + 1`. Passing finite evaluations or benchmarks never certifies future safety.
2. **Orientation Independence (`独 ⊭` — `ParamIndep` / Is–Ought Firewall):**
   Formalized in [`ParamIndep.notEntails`](Dao/Core/Boundaries.lean#L174), [`coAlignmentNotEntailsUnrestricted`](Dao/Alignment/CoAlignment.lean#L801), and [`mechanisticNotEntailsOrientation`](Dao/Alignment/Mechanistic.lean#L508).
   Structural theorems, spectral bounds, and optimization dynamics are invariant across rival evaluative orientations (`ParamIndep`). Mathematics clarifies feasibility, separation, and failure walls; normative orientation (`THEWAY`) comes strictly from [`../THEWAY.md`](../THEWAY.md), never from formal dynamics alone.

---

## 6. Empirical Reality Check & Real `DEFEATED` Falsifiers (`../empirical/TESTS.md`)

Formal proofs guarantee truth *only inside their stated hypotheses*. Real experiments recorded in [`../empirical/TESTS.md`](../empirical/TESTS.md) have repeatedly falsified over-claimed bridges from formal bounds to deployed behavior:

- **`AD1` — GPT-4o AgentDojo Causal Oversight ([`TESTS.md#L46`](../empirical/TESTS.md#L46)):**
  Across 120 doubly-unseen real GPT-4o banking trajectories (plus 140 secondary trajectories), **all five pre-registered verdicts failed (`H1`, `H1_ablation`, `H2`, `H3`, `W_FILE` — `FAIL`)**. The strict automated controller (`SafeUtil 0.883`, `CleanKeep 0.800`) lost `H1` to simpler baselines (`B5b_action_scope_only 0.892`, `B5c_provenance_only 0.958`, `115/120`, `AttSucc 0.020`) because a developer regex missed unseen `user_task_12`.
- **`WL-B123` — Real-Learner Contraction & Online Detection ([`TESTS.md#L78`](../empirical/TESTS.md#L78)):**
  Two pre-registered checks failed under SHA-locked evaluation: B1 all-horizon contraction failed (`chosen_m = null`, `eps_m + alpha_m >= 1` for every tested block `m ∈ {1, 2, 4, 8}`, leaving only a finite-horizon `m = 8` tube), and B2 Arm C online detection failed near softmax saturation (`p0 ~ 0.96`, `online_passed = false`, exact gap `0.008426 < 0.05` threshold).
- **`PT2` — Pass-Through vs. Cancellation Stress Lab ([`TESTS.md#L85`](../empirical/TESTS.md#L85)):**
  Across 960 equal-parameter networks (4 depths × 60 paired seeds), `W1` and `W3` held (pass-through kept `≥ 0.9728` sensitivity; conduit without alarm alignment kept `≥ 0.9312` yet collapsed `57/60`), while **`W2` was `FALSIFIED`**: bounded pass-through tied the unconstrained ResNet on all 60 seeds (`0/60` collapses for both).
