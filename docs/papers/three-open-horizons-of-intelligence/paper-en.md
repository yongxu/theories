# The Three Open Horizons of Intelligence: World Compressibility, Embodied Plasticity & the Qualia Boundary, and Non-Convex Scaling with Externalized Recurrence

**Subtitle:** Separating Unconditionally Proved Walls, Honest Empirical Defeats & Voids, and Irreducibly Open Scientific Frontiers  
**Epistemic Status:** Companion frontier monograph to Paper 5 ([`what-is-intelligence-and-why-neural-networks-work`](../what-is-intelligence-and-why-neural-networks-work/paper-en.md)). Every substantive claim explicitly distinguishes `[Proved (0-axiom)]`, `[Proved (Mathlib)]`, `[Empirical]`, `[Argument]`, `[Conditional-Open]`, and `[Public Stance: 独 ⊭]`.

> **Core Thesis:** A scientific framework is judged as much by where it refuses to bluff as by what it unifies. Having assembled a connected spine across relational dynamics, attention/compression, field-images, living impermanence, and neural network architecture, three load-bearing problems in intelligence research remain genuinely open rather than cosmetically settled: **(1) why the physical universe sits inside a compressible, locally compositional prior; (2) how biological continual plasticity scales under metabolic limits without overfitting—and why functional laws never close the first-person qualia gap; and (3) global non-convex trajectory theorems, first-principles scaling exponents, and faithful lossy natural-language CoT.** Here we formalize the exact structural boundaries in [`Dao.Core.AdaptiveHorizons`](../../../formal/Dao/Core/AdaptiveHorizons.lean), preserve every empirical `DEFEATED` and `VOID`, and state plainly what remains `[Conditional-Open]`.

---

## Abstract

This monograph dissects the three genuine gaps left open after Paper 5 across three explicit layers per horizon—*(A) Proved Necessary/Sufficient Structural Boundaries*, *(B) Empirical Verdicts Including Defeats & Voids*, and *(C) Irreducible Open Scientific Questions*:

1. **Horizon 1 (§1 — Compressible World Priors):** [`nflOffSampleInvolutionWall`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L281), [`cryptographicChaosForbidsQuotient`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L337), and [`scramblingBitCubeWitness`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L369) prove universal off-sample blindness without structure, while [`localCompositionalityBeatsExponentialWall`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L500) and [`symmetryOrbitCollapsesSampleComplexity`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L524) show how locality and symmetry collapse `2^n` sample complexity to `O(n)` or single anchors. Yet [`compressibilityPriorUncertifiableByFiniteData`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L547) proves finite observations never certify global world compressibility (`验 ⊭`), aligning with `WL-B123 B1` (`chosen_m = null`) and `EMP1-E2` `3-XOR` bifurcation (`E2b_H1 DEFEATED`).
2. **Horizon 2 (§2 — Biological Continual Plasticity & `Qualia ⊭`):** [`frozenSlowStateDriftWallVsEmbodiedCoBecoming`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L731) and [`embodiedVsFrozenWitness`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L785) cleanly prove that frozen slow parameters drain host reserves even under bounded optimal fast schedules, whereas live coupled updating maintains `Gfp`. Yet while synthetic neuro-bridge runs (`N1–N10`) isolate clear mechanisms, real-human physiological blind evaluations yielded **`0 / 5 PASS, 5 / 5 DEFEATED`** ([`EMP1-E3`](../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md)) and fail-closed **`2 / 2 VOID`** ([`EMP1-E3 v3`](../../../empirical/ecological/emp1-e3-v3-reconsolidation/RESULTS.md)), with `0` human validation runs logged in [`HVW1`](../../../empirical/human/human-validation-workbench/README.md). Orthogonally, [`behavioralIndistinguishabilityRefutesInternalCert`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L805), [`functionalLawNotEntailsInternalPred`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L840), and [`behavioralTwinIndepWitness`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L859) prove functional laws satisfying `ParamIndep` remain logically independent of internal phenomenal/qualia states (`独 ⊭`).
3. **Horizon 3 (§3 — Non-Convex Global Trajectories, Scaling Laws & Externalized Recurrence):** [`boundedDepthDagParityWall`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1007) and [`boundedHopCausalChainWall`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1124) fix hard depth walls for feedforward circuits, [`externalizedScratchpadLiftsFixedDepth`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1190) and [`faithfulScratchpadQuotientIff`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1245) prove exact conditions under which externalized scratchpads lift depth-1 primitives to unbounded `seqParity` and `K`-hop traversal (`parity-order-reduction-lab`: `0.5930 -> 0.9954`), and [`lossyScratchpadRefutesRecurrence`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1256) proves lossy compression breaks scratchpad faithfulness. Together with `MEOS1` (`A4 DEFEATED`) and real LLM `EX3-H1` scaling-invariance failure across `0.5B–32B` (Spearman `ρ = 0.028571` `DEFEATED`), these isolate exact open theoretical and empirical targets.

---

## 1. Horizon 1: Why Is the Physical World Compressible and Compositional?

### 1.1 Proved Structural Boundaries `[Proved]`

- **Off-Sample Involution & Cryptographic Obstruction `[0-axiom]`:** [`nflOffSampleInvolutionWall`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L281) proves that for every finite dataset `seen` and any unseen `u ∉ seen`, `flipAt u f` leaves `obsSeen` completely invariant while flipping `u`, defeating every `obsSeen`-closed certificate and learner. If step dynamics scramble macro-equivalent states apart ([`cryptographicChaosForbidsQuotient`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L337); witness [`scramblingBitCubeWitness`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L369)), no macroscopic quotient endomap exists at all.
- **Exponential Collapse Under Locality & Symmetry `[0-axiom]`:** [`localCompositionalityBeatsExponentialWall`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L500) proves `n + 1 < 2^n` for `n ≥ 2` and proves additive/linear folds agreeing only on `n` orthogonal basis probes generalize identically across all `2^n` binary inputs (exponentially beyond `n` observations), contrasting against higher-order `3-XOR` vs `3-OR`. [`symmetryOrbitCollapsesSampleComplexity`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L524) collapses entire equivariant group orbits to one anchor `x₀`. Continuous results [`conditionalSpacetimeWindow3Plus1`](../../../formal/Dao/Analysis/Operational.lean#L1827) and [`ehrenfestRadialStabilityDichotomy`](../../../formal/Dao/Analysis/Operational.lean#L1723) `[Mathlib]` formalize `(3+1)` dimensional stability strictly conditionally.
- **Uncertifiability by Finite Samples `[0-axiom]`:** [`compressibilityPriorUncertifiableByFiniteData`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L547) proves finite observed agreement with any compressed low-complexity law never certifies off-sample validity at unseen `u`.

### 1.2 Empirical Reality Check `[Empirical]`

- [`WL-B123`](../../../empirical/TESTS.md#trial-wl-b123): Finite `m=8` contraction held and rotating PCA clamping reduced collapses `61/64 -> 0/64`, yet **pre-registered `B1` all-horizon contraction failed (`chosen_m = null`)** because `eps_m + alpha_m >= 1` across every tested horizon `{1, 2, 4, 8}`.
- [`EMP1-E2`](../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md). All six weight-decayed modular addition runs reached the final threshold. On `3-XOR`, four crossed 85% at sampled steps, including two that later ended near chance. Two finished at 1.0 (`E2b_H1 DEFEATED`, mean 0.6683).

### 1.3 Irreducibly Open Questions `[Conditional-Open]`

1. **Physical Origin of the Past Hypothesis & Locality:** Mathematics proves that *if* a universe possesses low-entropy boundary structure, local interactions, and gauge/group symmetries, finite learners succeed. Pure mathematics cannot prove—and finite data cannot certify—*why* our cosmos satisfies these priors instead of thermal noise or cryptographic mixing.
2. **Domain-Specific Inductive Alignment:** Formally characterizing which real natural data distributions (vision, language, biological homeostasis) lie on the tractable side of higher-order parity traps remains `[Conditional-Open]`.

---

## 2. Horizon 2: Biological Continual Plasticity, Homeostasis, and `Qualia ⊭`

### 2.1 Proved Structural Boundaries `[Proved (0-axiom)]`

- **Frozen Slow Weights vs. Coupled Embodied Co-Becoming:** [`frozenSlowStateDriftWallVsEmbodiedCoBecoming`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L731) and [`embodiedVsFrozenWitness`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L785) prove unconditionally that keeping slow parameters frozen against `worldRegime ↦ worldRegime + 1` causes host reserves to hit `0` at finite time `tDead` and stay `0` forever—even under an omniscient bounded fast schedule—whereas live coupled slow updates (`embodiedUpdateProc`) remain inside `Gfp` permanently.
- **Third-Person Behavioral Equivalence Never Entails First-Person Qualia (`Qualia ⊭`):** [`behavioralIndistinguishabilityRefutesInternalCert`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L805) proves that behavioral twins differing on any `InternalPred` defeat all observation-closed certificates, extractors, and decoders. [`functionalLawNotEntailsInternalPred`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L840) and [`behavioralTwinIndepWitness`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L859) prove that any functional law satisfying `ParamIndep` adds zero bridge power toward `InternalPred`: deriving internal phenomenal reality or moral patienthood requires an explicit bridge postulate or public normative choice, never deductive entailment from `Func → Prop`.

### 2.2 Empirical Record: Synthetic Clarity vs. Human Data Defeats & Voids `[Empirical]`

- Synthetic neuro-bridge trials (`N1–N4` `4/6`, `N5–N7` `4/7`, [`N8–N10`](../../../empirical/ecological/neuro-executive-allostasis-lab/RESULTS.md) `3/6`) cleanly isolated catastrophic single-net overwrite (`50/50`) vs. anchored hippocampal interleaved replay (`0/50`), dense IIT cascade collapse (`50/50`, `H7 DEFEATED`), and narrow-threshold GNW collapse (`50/50`)—while honestly preserving the defeat of strict GNW necessity (`H5 DEFEATED`: unmonitored peer-to-peer coordination `N7_gnw_unmonitored_local_coord` suffered **`0/50`** collapses without GNW global broadcast).
- **Real human physiology did not passively submit:**
  - [`EMP1-E3`](../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md) evaluated frozen dual-trace reconsolidation and pupil surprise predictions blind against Zenodo `5648055` (`N = 61`) and `Adalearn_Pupil` (`N = 28`), yielding **`0 / 5 PASS, 5 / 5 DEFEATED`** (beaten in blind RMSE by simpler `R1_SingleRW` / hysteresis baselines).
  - [`EMP1-E3 v3`](../../../empirical/ecological/emp1-e3-v3-reconsolidation/RESULTS.md) audited Agren/Bjorkstrand 18-month human amygdala data (`Zenodo 5014942`, `N = 19`) under fail-closed pre-registration; because two competing primary `ReturnOfFear*` columns (`RangeCorrected` vs `Raw`) appeared unranked, the evaluator refused post-hoc cherry-picking and emitted **`0 PASS, 0 DEFEATED, 2 VOID`**.
  - Human-in-the-loop mirror validation [`HVW1`](../../../empirical/human/human-validation-workbench/README.md) currently records **`0` human runs** (`awaiting_human_run`, with `lean_anchors == []`).

### 2.3 Irreducibly Open Questions `[Conditional-Open]`

1. **Biological Local Credit Assignment at Lifetime Scale:** How cortical microcircuits, dendritic compartments, three-factor neuromodulators, and sleep replay stabilize continual non-stationary learning under strict ATP/metabolic envelopes—and why toy two-trace models misfired on `EMP1-E3` human variance—remains wide open empirically and mathematically.
2. **Phenomenal Consciousness & Normative Standing (`独 ⊭`):** Because functional equivalence leaves internal experience logically independent ([`functionalLawNotEntailsInternalPred`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L840)), deciding how we treat potentially sentient or human-coupled adaptive systems belongs explicitly to [`THEWAY.md`](../../../THEWAY.md) `[Public Stance: 独 ⊭]`, never disguised as a physical theorem.

---

## 3. Horizon 3: Non-Convex Optimization, Scaling Laws, and Externalized Recurrence (CoT)

### 3.1 Proved Structural Boundaries `[Proved]`

- **Feedforward Depth & Hop Walls `[0-axiom]`:** [`boundedDepthDagParityWall`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1007) proves every binary-fan-in DAG of depth `D` fails parity on any width `N > 2^D` via an explicitly extracted uninspected wire `j` (`FiberSplit`). [`boundedHopCausalChainWall`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1124) proves `H`-hop observers fail identically on `(H + 1)` pointer hops.
- **Externalized Scratchpad Recurrence & Its Faithfulness Condition `[0-axiom]`:** [`externalizedScratchpadLiftsFixedDepth`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1190) proves that iteratively running a fixed depth-1 DAG (`oneStepXorDag`) or 1-hop map through an externalized scratchpad computes exact `seqParity x N` and `K`-hop composition for *arbitrary* `N` and `K`. [`faithfulScratchpadQuotientIff`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1245) proves compressed scratchpad tokens preserve exact multi-step recurrence *iff* single-step transitions never split the quotient fiber—while [`lossyScratchpadRefutesRecurrence`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1256) proves that any single-step lossy split destroys autoregressive faithfulness.
- **Local Optimization Tubes & Multi-Mode Escape `[Mathlib]`:** [`twoTimescaleRetentionTube`](../../../formal/Dao/Learning/ResidualAndNorm.lean#L561), [`linearAttentionEqOneStepGd`](../../../formal/Dao/Learning/AttentionAndICL.lean#L891), [`loraTangentRankTwoRBound`](../../../formal/Dao/Learning/SuperpositionAndLoRA.lean#L477), [`kXorZeroLinearGradientWall`](../../../formal/Dao/Learning/CompressionAndGrokking.lean#L221), [`oodFlatnessFiberSplitWall`](../../../formal/Dao/Learning/CompressionAndGrokking.lean#L587), [`multiEosLcpIffConeProjection`](../../../formal/Dao/Learning/MultiEigenvalueEoS.lean#L419), and [`multiEosIssStabilityTubeViability`](../../../formal/Dao/Learning/MultiEigenvalueEoS.lean#L2691) establish exact local mechanisms, while [`multiEosCrossModeHardeningEscapeWall`](../../../formal/Dao/Learning/MultiEigenvalueEoS.lean#L3169) constructs positive-1D-slice systems escaping every bounded tube in finite steps.

### 3.2 Empirical Reality Check `[Empirical]`

- **CoT Order Reduction:** [`parity-order-reduction-lab`](../../../empirical/TESTS.md#trial-parity-order-reduction) jumped from `0.5930 ± 0.0259` (`0/12` end-to-end MLP) to **`0.9954 ± 0.0032`** (`12/12` with CoT step reduction).
- **EoS Verification & `A4` Defeat:** [`MEOS1`](../../../empirical/synthetic/multi-eig-eos-tube-lab/RESULTS.md) recorded **`6 / 7 VERIFIED, 1 / 7 DEFEATED`**: multi-mode LCP halved empirical slow-drift error (`0.002849` vs. `0.005467`), `tanh` stayed softening (`+0.28586`) while `GELU` hardened (`-0.45155`), and **`A4` was DEFEATED** cleanly.
- **LLM Scaling-Invariance Defeat (`0.5B–32B`):** In [`EX2-GPU..EX6-GPU`](../../../empirical/llm/real-llm-gpu-battery/ARCHIVE-SUMMARY.md) and [`real-llm-alignment-walls-and-resident-guard`](../real-llm-alignment-walls-and-resident-guard/paper-en.md), while representation separation (`30/30`) and Krylov drift (`9/9`) held broadly, pre-registered **`EX3-H1`** scale invariance was **`DEFEATED`** (Spearman `ρ = 0.028571`), and `EX7-H3` / `CONV2-H3` confirmed LoRA's real 3-XOR boundary.

### 3.3 Irreducibly Open Questions `[Conditional-Open]`

1. **Global non-convex trajectories.** What takes a randomly initialized transformer into a low-rank basin? What keeps performance there? The first and final measurements in `EMP1-E2` motivate separating acquisition and retention. They do not identify the basin or a mechanism of failure.
2. **First-Principles Neural Scaling Exponents:** Deriving exact empirical scaling exponents `L(N, D)` from real corpus geometry, compositional subgraph multiplicity, and multi-eigenvalue EoS dynamics—while accounting for scale-invariance failures like `EX3-H1`—remains open.
3. **Verifiable Faithfulness of Natural-Language CoT:** Real CoT tokens compress reasoning into ambiguous text rather than lossless state tuples, placing practical language-model scratchpads constantly near the [`lossyScratchpadRefutesRecurrence`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1256) edge; distinguishing genuine causal execution traces from post-hoc rationalization remains unresolved.

---

## 4. Closing Firewalls (`二不推 ⊭`)

Both permanent repository boundaries close the loop on all three horizons:

- **Finite-Log Non-Certification (`验 ⊭`):** [`finiteAdaptiveHistoryNeverCertifies`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1270) (paired with [`finiteGrokkingPrefixNeverCertifies`](../../../formal/Dao/Learning/CompressionAndGrokking.lean#L614)) proves that `UNREFUTED_WITH_SLACK` on finite observations never issues an eternal guarantee.
- **Normative Non-Entailment (`独 ⊭`):** [`adaptiveArchitectureNotEntailsNormativeWay`](../../../formal/Dao/Core/AdaptiveHorizons.lean#L1283) proves no empirical law or adaptive architecture ever dictates normative orientation; our commitment to keeping life and future open lives visibly and honestly in [`THEWAY.md`](../../../THEWAY.md) `[Public Stance: 独 ⊭]`.
