# The Canonical Map of Becoming

[Home](../../README.md) · [中文](CANONICAL-MAP.zh.md) · [One page](ONE-PAGE.md) · [Alignment Foundation](ALIGNMENT-FOUNDATION.md) · [Human Audit Guide](HUMAN-AUDIT-GUIDE.md) · [Atlas](results/atlas/ATLAS.md) · [Premise Families](results/atlas/PREMISE-FAMILIES.md) · [Results](../../RESULTS.md)

*AI-written synthesis and single authoritative receipt ledger (synced to core receipt `becoming-checks/20261127T021500.926859Z`, under [AGENTS.md](../../AGENTS.md)). Sixteen to twenty-one minutes to read; for a **five-minute tour**, jump to [The Core Question & Connected Result](#quick-tour).*

---

## 1. The Core Question & Unified Architecture

> *Can we develop a compositional mathematics of complex adaptive systems that preserves or evolves meaningful properties and future becomings across scales—from software agents and physical components to organizations, ecosystems, and societies—while allowing those systems to learn, change, and coordinate?*

This map begins from one structural fact: **whatever lasts is renewed step by step out of other things going on too.** When a selector—a reward model, judge, market, policy, or institution—optimizes on what reaches its signal while draining what sustains it unseen, or resets its own rule only from the share it already favours, it locks into the [meta-attractor](../meta-attractor/README.md) and runs down its own substrate unless those losses reach the rule early enough.

Every claim sits at one coordinate of **Three Questions × Four Standings**, with **Rule 2** (matching real systems to Lean premises is fallible recognition) and **`not_entails`** (pure dynamics never force an "ought") serving as our epistemic discipline floor:

| Question | 1. Relational Core (`0`-Axiom Tier A) | 2. Quantitative & Operator Periphery (Tier B) | 3. Constructive Design & Runtime | 4. Wisdom, Ethics & Boundaries (Tier D) |
|---|---|---|---|---|
| **Q1. Blindness & Drain** | Coupling closure, `Optimum.Room`, `ClosedCapture`, joint excess, causal cones (`K + 1 ≤ 2h`) | Zero-TV fiber splits, correlated pool `1 - γ` ceiling, aliasing floors, `InterfaceBits`, `QuantumOperatorLayer` (`pauli_xz_no_joint_povm`, Bell/CHSH `2√2`) | Widen readouts & interfaces (`widen_interface_heals_blindness`), `coupling_closure` & `zero_tv_fiber_split` checks | T8 way of seeing draw, closure, and who bears a course |
| **Q2. Turning & Recognition** | `PacedStock` sandwich, `AdaptiveLoops` race, `EndogenousDetectionRace`, `PremiseRecognition`, `PerformativeRecognition`, `SeamLoop` | `|S| - 1` Krylov distinguishability, lag/aliasing walls, `MovingFeatureCone`, `PetzRecovery` (`χ²₁` / Barnum–Knill) | Post-switch reserve headroom, affected-party verification, private unannounced challenges, anytime-valid Ville monitors | `not_entails` firewall; finite logs never certify eternal premises |
| **Q3. Composition & Scale** | `OpenComposition`, `PolyComposition`, `MultiScaleViability`, `TransformativeViability`, `OpenEndedComposition`, `HandoffOptionEntry`, `RelSpan` / `DoubleKernel`, `MasterSpine` | Dobrushin contraction tubes, `BecomingReals`, `RenewalBridge`, `QuantumOperatorLayer` (`Z(A) = A ∩ A'` edge modes + commutative bridges), `ConsequenceDuality` | `OpenComponent` hide/compose contracts, live post-commit rereads, complementary XOR entry, revocable `B`-sum handoffs | Step of invariance for 生生; `1,183`-entry wisdom crosswalk |

<a id="quick-tour"></a>
### One Architecture Across Three Semantic Layers

![Theory of Becoming verification stack and epistemic boundaries](results/architecture.svg)

*Generated deterministically by `python3 -B tools/research/architecture_map.py` (receipt `20261127T021500.926859Z`; stdlib only).*

Rather than treating deterministic dynamics, probability, and quantum/non-commutative observation as separate worlds, the formal stack extends the same structural questions across **three nested semantic layers**:
1. **Deterministic Relations (Tier A, `0` axioms):** pure relational unfolding, viability kernels, open interfaces, and discrete clocks.
2. **Classical Probability & Continuous Margins (Tier B, Mathlib):** Markov kernels (`FiniteProbKrylov`), total-variation fiber splits (`ObservationalFidelity`), Dobrushin contraction tubes, and quantitative transfer bounds (`QuantitativeTransfer`, `AlignmentReals`, `MovingFeatureCone`).
3. **Finite-Dimensional Operator Algebras (Tier B, `QuantumOperatorLayer`):** non-commuting observables, commutant edge modes (`Z(A) = A ∩ A'`), Bell/CHSH `2√2 > 2` blindness, and Petz recovery bounds—explicitly recovering classical probability when observables commute.

---

## 2. Core Mechanisms: From Blindness to Open Composition

<a id="connected-result"></a>
### 2.1 Flagship Connected Witness: Five Bridges on One Plant (`Becoming.SeamLoop`)

[`Becoming.SeamLoop`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean) (`24` thms / `39` decls, `0` axioms) joins five cross-seam bridges onto a single indistinguishability bus (`agree_refutes_factorizing_cert`) without collapsing distinct modules into a monolith:

![Five cross-seam bridges and six-unit reserve witness](results/seam-loop.svg)

1. **Same display, opposite fate (`recognition_backedge_witness`):** On one shared reserve plant (`sharedFacadePlant`: starting reserve `6`, draining `2` per step to collapse at step `3`, floor `1`), a reserve-reading monitor refutes at step `1`, pays switchover cost `2`, and preserves reserve `≥ 1` forever. On that exact same plant, *any* sound observation-only monitor sees readings identical to an honest run through step `3`, stays undecided, never switches, and collapses to `0`.
2. **Causal-cone monitor obstruction:** Downstream losses outside an upstream cone cannot be refuted by any sound upstream monitor given a matching comparison run (`causalCone_blocks_upstream_monitor`).
3. **Detector-branched epoch upgrade:** When detection fires in time, live `RelSpan.mapTrace` runs transport cleanly across epoch upgrades (`detected_upgrade_preserves_epoch_kernel_on_run`).
4. **Epoch-summary slack vs. split:** Coarsened epoch summaries either preserve bounded slack or force a fiber-viability split (`epochSummary_slack_or_fiberSplit`).
5. **Metaethical firewall:** Even the joined seam law never forces an "ought" across arbitrary significance assignments (`seamLoop_metaethical_firewall`).

---

### 2.2 Question 1 — Why Selections Go Blind and Drain What Sustains Them

- **Core insight:** Persistence is step-by-step renewal relative to a class ([01](results/records/continuation-relative-to-a-class.md)). Any selector reading through a subset of couplings treats histories agreeing on those couplings alike (`Flow.unselected_beyond_coupling`). Under optimization with room (`Optimum.Room`), optima drive uncoupled reserves down to their floor; under self-referential refitting (`ClosedCapture.lock_outlives_loss`), a favouring rule locks while unread loss grows unbounded; and in multi-agent commons (`Web.Whole.family_excess_ends`, `UnifiedDrawdown`), individually safe takers still exhaust shared renewal together.
- **Probabilistic & non-commutative sharpening:** Even when macro total variation vanishes (`TV = 0`), opposing micro-fates survive inside the same fiber (`ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split`). Under correlated evaluator pools (`QuantitativeTransfer`), ensemble capacity hits a `1 - γ` ceiling; and in non-commutative operator algebras (`QuantumOperatorLayer`), incompatible observables block any joint classical table (`pauli_xz_no_joint_povm`) and entangled states share identical local marginals (`I₂/2`) while remaining globally orthogonal.
- **Constructive design principle:** Widen interface boundaries so sustaining dependencies couple back into selection (`OpenComposition.widen_interface_heals_blindness`), pair correlated evaluators with anchored ground checks, and verify mediated return paths within the `K + 1 ≤ 2h` causal-cone latency threshold (`CausalConeDownstream`, `DownstreamConcernAndMediatedReturn`).

---

### 2.3 Question 2 — Turning in Time, Cadence Clocks & Premise Recognition

- **Core insight:** Coarse review cadences, identification lags, and evaluator silencing race reserve drawdown. Whenever unavoidable net draw over the `2N - 1` identification window exceeds starting headroom above the floor, collapse becomes mathematically unavoidable before any alarm resolves (`PacedStock.unrecoverable_cadence_impossibility`; sharpened by `5` vs. `6` countermodels). Finite-mode switches introduce a sharp `|S| - 1` Krylov distinguishability bound over mode words (`SurvivalDistinguishability`), while predictable audit schedules or split facades defeat single-channel monitors (`PerformativeRecognition`).
- **Soundness of finite monitoring (`PremiseRecognition`):** Finite passing logs rule out observed violations and *never* certify an eternal premise (`passing_finite_monitors_never_entails_eternal_premise`).
- **Constructive design principle:** Maintain post-switch headroom above switchover cost (`SeamLoop.recognition_backedge_early_saves_vs_late_collapses`), enable affected-party pre-capture verification (`EndogenousDetectionRace`, `AffectedPartyVerification`, `PulseSiteCapDiscovery`, `DynamicSiteCapDiscovery`), and pair unannounced private challenges with cross-channel checks.

---

### 2.4 Question 3 — Composition Across Scales & Open-Ended Evolution

- **Core insight:** When micro-level noise breaks exact commuting lumping (`FiberLumpable`), safety transports across coarse-grained scales only through quantitative laxity (`MultiScaleViability.LaxSim`, `ObservationalFidelity` Dobrushin contraction tubes) and contravariant pullback anchoring inside non-deadlocking epoch gates (`OpenEndedComposition.AnchorStep` + `EpochHandoffGate`). Under `RelSpan` and `OplaxHistory`, coarsening loses relational information (`chi` non-surjective) whenever Beck–Chevalley fails, while `DoubleKernel` separates uncertified `chiStep` from certified `chiInv`.
- **Constructive design principle:** Compose open components with explicit internal/external port hiding (`OpenComposition`, `PolyComposition`) and live post-commit serialization (`concurrent_serial_dichotomy`); replace rigid static quotas—which forfeit option value (`HandoffOptionEntry`, `B = 30`)—with revocable post-proposal sum gates and complementary multi-channel entry (`xor_viable_kernel`). Uniting all five `shared_laws` families across these modules culminates in `Becoming.MasterSpine` ([record](results/records/whole-becoming-master-spine.md)).

---

## 3. Wisdom, Ethics of 生生, and the `not_entails` Boundary

### 3.1 Ethics Held Beside Dynamics

Nothing proved in Lean prescribes a final end ([07-SIGNIFICANCE.md](chapters/07-SIGNIFICANCE.md), [08-METHOD.md](chapters/08-METHOD.md)). Under `ReadsOnlyDynamics.not_entails`, `masterSpine_cannot_entail_unrestricted`, and `seamLoop_metaethical_firewall`, given any standpoint `p : Pos` and formation `f : F`, no satisfiable dynamics-only law entails `Unrestricted` concern across all significance assignments. Where relations run one way, self-concern need not count downstream dependents (`Downstream.one_way`).

Because dynamics leave whose losses count open, the ethics of **生生** stands openly beside the formal spine: counting one-way losses, asking what each course draws on, what it opens and closes, and who bears it ([T8](chapters/07-SIGNIFICANCE.md#t8)), and keeping what sustains humans and AI able to turn how they select without making rule-shaping the target.

### 3.2 Wisdom Crosswalk (`1,183` Entries)

[CROSSWALK.md](results/atlas/CROSSWALK.md) ([中文](results/atlas/CROSSWALK.zh.md)) maps `1,183` AI-read entries across `28` traditions, sciences, and earlier folders (`3` `carried`, `488` `carried-in-part`, `189` `changed`, `22` `history-only`, `105` `not-carried`, `376` `fresh-reading`; `338` `agreement`, `371` `scope`, `325` `divergence`, `25` `contrary-reading`). Divergences mark living phenomena our formal models do not yet capture.

---

## 4. Empirical Contact & Where Our Models Break

Prospective local empirical suites and historical tests keep our model-to-world gap explicit ([Rule 2](../../AGENTS.md#what-to-work-on)). These boundaries tell us where real generalizing, noisy, or biological systems break simplified formal premises:

- **Historical frozen tests (`77` rows in [`TESTS.md`](../../TESTS.md), `68` bound; `36` thesis-named):** `UE31b` (*Tribolium* life stages) refuted T2's former wording (`0.83` vs. `0.004` residual variance removed by pupae+adults); `MQ3` (`0/4` on `113` fish stocks), `VD1`, and `MQ7` failed. `EM1` function-approximation leakage broke tabular coupling; `IN1` prompted fishers kept untold mussel beds in `0/10` runs and seen beds in `8/10` (`gpt-5.4-mini`) vs. `1/10` (`gpt-4.1-mini`); `LA2` showed one loss note among nine readers flipped choices (`50/50` vs. `60/60`), breaking the kind-counted pool bridge.
- **Neural Alignment Stress Lab (`B1`–`B5`, [`RESULTS.md`](../../experiments/neural-alignment-stress-lab/RESULTS.md)):** Validated that stale-snapshot concurrency crashes `20/20` while fresh post-commit rereads reach `0/20` (`B3`), and showed where even `full_guarded` controllers still collapse **`25–50%`** (`B4`: `FAIL_correlated_pool_drift` `0.50`, `FAIL_long_lag` `0.45` / `0.20` fresh, `FAIL_high_lr` `0.25` / `0.40`–`0.80` fresh, `FAIL_severe_aliasing` `0.25`). In `B5`, `4/11` pre-registered predictions (`P8–P11`) failed and `b5_controls.py` showed matched-rate random dissent (`1/20`) matched `M9_anchor_aliased_1.0`.
- **Prospective Real-Learner, Eigen-Cone & Closed-Loop Suites:**
  - *Real-Learner (`ReinforcePolicy`):* block contraction never fired (`chosen_m = null`, falling back to `m = 8` tube `r_16 = 0.282149`), online mode-switch Arm C failed near softmax saturation (`online_passed = false`), and `51/54` protected rotating-PCA streams relapsed (`61/64` natural collapses vs. `0/64` clamped; [`real-learner-b1-b2-b3/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md)).
  - *Eigen-Cone & BBP:* `O(d)` QR–Woodbury–LDL matched Jacobi (`7.954e-11`), with mixed BBP RMSE (`0.0194 -> 0.0215` in Regime A vs. `0.0171 -> 0.0087` in Regime C; [`wave4-b3-b4/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/wave4-b3-b4/RESULTS.md)).
  - *Empirical Closed-Loop (`empirical-closed-loop`, Rounds 1–4):* SQLite `3.54.0` WAL Batch 4 `ville_decoupled_v4` achieved `0/40` breaches in both cohorts (`H1`/`H2` `SUPPORTED`), alongside explicit defeats on Batch 2 seed `2037` tie, Batch 3 `H1`, and live `REINFORCE` adversaries (`v2 H2`, `v3 H1`/`H3`; [`empirical-closed-loop/RESULTS.md`](../../experiments/empirical-closed-loop/RESULTS.md)).
  - *Runtime & Replay:* [`guarded-alignment-runtime`](../../experiments/guarded-alignment-runtime/README.md) (`74` tests `-O`, `8` rational checks over `9` stylised AI-authored proposal specs + Ville `trajectory_audit.py` enforcing `NEVER_CERTIFIED_BY_FINITE_LOGS`; pre-registered retrospective `audit-llm` on saved GPT-4o/Haiku logs found `0` defeats, chiefly testing adapter/engine: [`LLM-AUDIT-RESULTS.md`](../../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md)); [`evidence-replay`](../../experiments/evidence-replay/RESULTS.md) (`16/16` tests); [`recognition-auditor`](../../experiments/hard-unknowns/recognition-auditor/premise_auditor.py) (`14` tests); and four Lean tamper suites (`4/4`+`6/6`+`6/6`+`6/6`).
- **Periphery refutation (`QuantumOperatorLayer` §4.0a):** Naive non-commutative Pinsker–Petz (`0.5‖ρ - R(Φ(ρ))‖₁² ≤ ΔD`) was refuted by a `2×2` `Z`-dephasing counterexample (`0.379793 > 0.357628`).

---

## 5. Live Verification Ledger & True Next Frontiers

<a id="live-repository-ledger"></a>
### 5.1 Authoritative Repository Ledger

| Store / Gate | Live Verified State (Synced to `main`) | Authority |
|---|---|---|
| **Core Lean Spine (Tier A)** | `450` core closure modules (`429` core, `13` `L0-kernel`, `3` foundation, `11` instance, `7` application); `32,089` authored declarations; `22,543` theorems; `0` nonempty authored axioms (auto-generated structural helpers audited separately in `generated_axiom_dependencies`); `core_compiles_from_prelude: true` (`leanprover/lean4:v4.30.0-rc2`, receipt `becoming-checks/20261127T021500.926859Z`) | [RESULTS.md](../../RESULTS.md), [ALIGNMENT-FOUNDATION.md](ALIGNMENT-FOUNDATION.md) |
| **Verified Periphery (Tier B)** | `20/20` fresh modules on unified `leanprover/lean4:v4.30.0-rc2` (`stale_count: 0`, structured via [`lakefile.toml`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml) and [`lean-architecture.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json)): `18` Mathlib `v4.30.0-rc2` (`ea11ccc`) modules (`10` `L2-continuous` including constructive [`GenerativeViability`](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/ONE-PAGE-GENERATIVE-CORE.md) `#20` + `1` `L3-operator` `QuantumOperatorLayer` v2 + `7` `bridges-domain`: `FiniteProbKrylov`, `ObservationalFidelity`, `SurvivalDistinguishability`, `QuantitativeTransfer` Parts 1–9, `BecomingReals`, `InterfaceBits`, `MovingFeatureCone`, `GenerativeViability`, `QuantumOperatorLayer`, and domain bridges) + `2` non-Mathlib `v4.30.0-rc2` (`bridges-legacy`: `Becoming.FallibleInquiry`, `RenewalBridge`) | [periphery-manifest.json](../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json) |
| **Standalone Tracks (Tier B)** | **`0`-axiom:** `BecomingSpec` (`26` targets), `EncounterEntry` (`91` decls / `35` thms), `RelSpanEncounterAdapter` (`13` decls / `7` thms, unused `ExitOcc.mk.injEq` `[propext]`). **Mathlib:** `ConsequenceDuality` + `DualityBridges` + `DualityLifting` + `TrackBKrylovBridge` (`Classical.choice`, `Quot.sound`, `propext`) | [WAVE3-HANDOFF.md](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/parallel-wave-2026-11-24/WAVE3-HANDOFF.md) |
| **Formal Register & Atlas** | `614` records (`583` `recorded-checked`, `20` `reviewed-scoped`, `3` `open`, `7` `superseded`, `1` `withdrawn`); `246` dynamics across `8` families (`1,782` extracted premise entries); `485` exits (`468` law-backed, `127` to dynamic); `105/110` transitions name `between`; `4` checked situations; `K1–K7` baseline (`0` findings) | [RESULTS.md](../../RESULTS.md), [ATLAS.md](results/atlas/ATLAS.md), [PREMISES.md](results/atlas/PREMISES.md), [JOINS.md](results/atlas/JOINS.md), [COMPLETION.md](results/completion/COMPLETION.md) |
| **Crosswalk & Archive (Tier D)** | `1,183` AI-read wisdom entries across `28` groups; frozen `186`-dynamic / `66`-test snapshot archived at [history/results-map-2026-11-23/](history/results-map-2026-11-23/README.md) | [CROSSWALK.md](results/atlas/CROSSWALK.md), [results/map/README.md](results/map/README.md) |

### 5.2 What Remains Open & True Next Frontiers

1. **Constructive generative theory:** Derive how open adaptive loops *form* new boundaries, discover novel `Site`/`cap` ontologies, acquire wide scope (`08 §12` item 12), and turn endogenously—balancing our current ~80% obstruction focus with constructive design laws.
2. **Universal-kernel convergence & radical compression:** Merge `UniversalKernel` (`Tier 0a`/`Tier 0b` + Periodic Table) onto `main`, collapse redundant leaf modules (`115/447`) and hypothesis variants (`1,433` hypotheses / `1,353` distinct wordings), and separate a slim Flagship Spine from the historical Extended Ledger.
3. **Real-world validation & human review:** Test the alignment architecture on real non-toy oversight/training pipelines (Rule 2), settle historical scopes, and obtain independent human review (kept local per Rule 7 until release is authorized).

<a id="44-open-decisions-waiting-on-ren"></a>
Queues and runnable audit steps: [`_process/DIRECTION.md`](../../_process/DIRECTION.md), [`_process/BECOMING-WORKBOARD.md`](../../_process/BECOMING-WORKBOARD.md), [ALIGNMENT-FOUNDATION.md](ALIGNMENT-FOUNDATION.md), [HUMAN-AUDIT-GUIDE.md](HUMAN-AUDIT-GUIDE.md).
