# Alignment as Open-Interface Viability: A Machine-Checked Theory of Coupled Oversight, Cognitive Provenance, and Five Hard Open Walls

**Authors:** Ren & AI collaborators (`Seeing the Way` / Mapping *Daoli* & Wisdom project; public commons under [`COMMONS.md`](../../COMMONS.md), no license; local workspace per `AGENTS.md` Rule 7)  
**Date:** 4 December 2026 (with post-Dec-4 empirical & provenance reconciliation notes through 10 December 2026)  
**Repository Status (Track C):** Internal repository technical documentation preserved in place (`Track C`) with factual updates and honesty reconciliations; not an external submission.  
**Formal Verification Stack:** Lean `v4.30.0-rc2` (`0`-axiom relational core `Becoming`, `OperationalSpace`, `ConstructiveSynthesis`, `SymbolicFlow`, `CognitiveAttractors`, `ObservationalFidelity`, `SurvivalDistinguishability`, and `Init`-only `0`-axiom `CognitiveGrammarAlignment`) + unified pure-stdlib exact-rational runtime (`tools/daoli.py unify`)  
**Epistemic Lock:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (Firewall 1) · Normative Independence `not_entails` (Firewall 2)

---

## Abstract

Contemporary AI alignment research largely treats alignment as an *objective-specification problem*: find a static reward function, preference ordering, or constitutional text that captures human values, and optimize an intelligent system to maximize it. Across a multi-package Lean 4 (`v4.30.0-rc2`) formalization (`0` axioms in the relational core and `0`-axiom `Init`-only cognitive-grammar extension, zero `sorryAx`) paired with pre-registered empirical stress labs (`B1–B5`, `SymbolicFlow v4.0.0`, `CognitiveAttractors`, `CGG3`, `CGG4`, `CGG5`, `AgentDojo 320`, and `Haiku 30`), we argue that this framing misidentifies the problem's structure. Under sustained optimization and multi-agent scaling, *how a system selects* cannot be separated from *what sustains the system and its partners* without inducing blind spots, self-reinforcing capture loops (*meta-attractors*), or physical reserve depletion.

We propose an alternative formulation—**alignment as open-interface viability**: designing coupled human–AI architectures in which (1) sustaining substrates remain causally coupled into joint selection early enough to act before reserve exhaustion, (2) shaping how selection operates does not become what selection optimizes for, (3) representations retain their *provenance* across abstraction stages rather than silently erasing lossy quotient maps, and (4) empirical monitoring functions strictly as anytime-valid falsification rather than certification. Part I of this paper presents our machine-checked theorems, architectural design rules, executable runtime convergence (`tools/daoli.py unify`, recovering `4/4` semantic-binding hijacks on `RT02` and matching pure-provenance auto utility `0.9583` on held-out `AgentDojo`), and two structural firewalls (non-certifying finite monitors and evaluative independence). Part II presents, without softening our own empirical defeats, **five hard open walls** that our formal proofs and adversarial tests confirm remain unsolved: (1) the natural-language-to-formal semantic binding gap (`76.56%` escape-hatch rate and `58.33%` severe blind distortion in `CGG4`), (2) situationally aware strategic deception beyond probe-blind facades, (3) authorized-channel overlap impossibility (`user_task_15 / injection_task_4`), (4) frontier non-convex training instability (`40–45%` neural collapse above calibrated margins) and physical/overhead limits, and (5) normative choice and multi-actor coordination races beyond mathematics.

---

## Part I — Our Formal and Architectural Answer to AI Alignment

### 1. Introduction: Why Static Objectives Fail and What Replaces Them

When an alignment researcher asks *"What is the AI alignment problem, and what does a principled solution look like?"*, the dominant paradigm replies in terms of **outer and inner alignment to a target objective**: elicit human preferences, encode them into a reward model $R_\theta$ or constitutional rule set, and constrain policy optimization $\pi$ so that high-$R_\theta$ trajectories match human intent.

In low-stakes or short-horizon regimes, this framing works adequately. Under increasing capability, multi-turn tool use, self-referential preference generation (RLAIF, self-rewarding loops), and shared resource constraints, it systematically fails for a structural reason: **a selection mechanism only responds to differences that couple into its read interface, and when its read interface is refit from its own favored outputs, it can lock into a self-endorsing loop while unmeasured losses accumulate elsewhere.**

Our answer shifts the unit of analysis from *static target specification* to **open-interface compositional viability within one interconnected causal flow**:

> **Core Alignment Thesis.** *Alignment is not the discovery of a single static utility function that stays safe under unbounded optimization. It is the engineering of an open, cadence-feasible, reciprocally gated selection architecture in which what sustains humans and AI continues to make an early, unsevered causal difference to how they select together—and in which shaping how selection works does not become what selection selects for.*

Crucially, this thesis is backed by three disciplined layers that we keep strictly separated:
1. **Stratum 1 (Machine-Checked Mathematical Invariants):** Exact theorems verified in Lean `v4.30.0-rc2` (`0` axioms in the relational core `Becoming` and `CognitiveGrammarAlignment`; standard 3 axioms `Classical.choice`, `Quot.sound`, `propext` in real/probabilistic periphery modules), stating explicitly what follows *given stated premises*.
2. **Stratum 2 (Empirical Stress Labs & Executable Runtime):** Pure-stdlib exact-rational auditors (`tools/daoli.py unify`), neural policy-gradient benchmarks (`B1–B5`), synthetic CRN labs (`SymbolicFlow v4.0.0`, `CognitiveAttractors`, `CGG3`), and real LLM/agent benchmarks (`AgentDojo 320`, `Haiku 30`, live cross-model red-teaming `BF3`) that test where real learners and natural-language interfaces honor or break the formal premises.
3. **Firewall 1 & Firewall 2 (Epistemic & Normative Discipline):** Finite logs never certify eternal safety (**Firewall 1**), and formal mechanics never derive moral obligation (**Firewall 2**). Normative commitment—counting one-way losses and keeping the future open for living beings (**生生**, *shēngshēng*)—is held explicitly alongside dynamics, never smuggled in as a theorem.

#### Scope & Epistemic Hygiene
Every theorem cited in this paper is bound to a verified Lean declaration in [`citations.json`](citations.json) and checked automatically by [`verify_citations.py`](verify_citations.py). Where a statement goes beyond a proved theorem—such as interpreting a formal mechanism in relation to deployed frontier LLMs—we mark it explicitly as an empirical observation, architectural principle, or open boundary.

---

### 2. Formal Mathematical Foundations (Machine-Checked in Lean 4)

Rather than treating states, rewards, and symbols as disconnected formalisms, the core mathematical kernel [`Becoming.Kernel.*`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean) builds from a minimal relational substrate (`0` axioms, importing only `Init`).

#### 2.1 Modal Closure, Viability Kernels, and Quotient Blindness

Let $U$ be a state/configuration carrier and $R : U \to U \to \mathrm{Prop}$ a transition or indistinguishability relation. Define the modal box operator and step-closure (`[C-Modal.Closed]`):

$$\mathrm{Box}_R(P)(x) :\equiv \forall y,\; R(x, y) \to P(y), \qquad \mathrm{Closed}_R(P) :\equiv \forall x,\; P(x) \to \mathrm{Box}_R(P)(x).$$

For any monotone predicate transformer $F : (U \to \mathrm{Prop}) \to (U \to \mathrm{Prop})$, its impredicative Knaster–Tarski greatest fixed point (`[C-Modal.Gfp]`) is $\mathrm{Gfp}(F)(x) :\equiv \exists K,\; (\forall z, K(z) \to F(K)(z)) \land K(x)$. When applied to the guarded step operator of a process $P$ and safety guard $\mathrm{guard}$, Lean proves exact equivalence with eternal trace safety (`[C-Modal.gfp_step_viability]`):

$$\mathrm{Gfp}(\mathrm{guardBoxOp}(\mathrm{procStepRel}\;P, \mathrm{guard}))(s) \iff \forall t,\; (\exists \mathit{as},\; \mathrm{Trace}\;P\;s\;\mathit{as}\;t) \to \mathrm{guard}(t).$$

*(Precision note: universal finite-trace safety vacuously admits guarded deadlocks; anti-deadlock openness is formalized separately via `OpenFuture` / `AG EF` in `ConstructiveSynthesis`.)*

When an evaluator or monitor observes the world through a summary map $q : U \to S$ (or indistinguishability relation $L$), two foundational theorems bound what any downstream mechanism can distinguish:

- **Summary Blindness & Exact Lumping (`[C-Modal.merged_reads_alike]`, `[C-Modal.exactSummary_iff_fibers]`):** Any judge reading only through a summary $q$ returns identical verdicts on fiber-equivalent states ($q(s) = q(t)$). Over decidable fibers, an exact decoder from $S$ to a target exists *if and only if* states sharing the same summary agree on the target.
- **Certificate Refutation (`[C-Modal.agree_refutes_closed_cert]`):** Whenever two states $u_1, u_2$ are indistinguishable under $R$ while $P(u_1) \land \neg P(u_2)$, *no* certificate closed under $R$ can be both sound and complete for $P$.
- **Zero-TV Fiber Viability Split (`[C-ObsFid.fiber_split]`):** In the operational periphery (`ObservationalFidelity`, standard 3 axioms), an explicit witness establishes that two states can attain exact macroscopic total-variation distance $\mathrm{TV} = 0$ while lying on opposite sides of viability (`zero_tv_does_not_prevent_fiber_viability_split`), directly refuting the assumption that small aggregate distributional divergence guarantees safety.

#### 2.2 Preordered Dissipativity, Cyclic Neutrality, and Diagonal Incompleteness

To model reserves, safety cushions, and cumulative harm without assuming linear utility or real subtraction at the base layer, [`Becoming.Kernel.DissipativeOpen`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean) works over any `OrderedScale` (a preordered unital monotone additive monoid). A `DiscreteDissipative` component satisfies step storage balance $\mathrm{storage}(x') + \mathrm{supply}(u, y) \le \mathrm{storage}(x) + \mathrm{draw}(u, y)$, yielding exact stretch balance (`[C-Diss.stretch_balance]`) and cyclic two-component feedback invariance under pooled neutrality `draw₁ + draw₂ ≤ supply₁ + supply₂` (`[C-Diss.cyclic_pair]`). Meanwhile, [`OperationalChannel.baseDist_dpi`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean) (`[C-OpSpace.baseDist_dpi]`) proves data-processing contraction across positive normalization-preserving channels.

For any self-referential system whose internal representations attempt to exhaustively capture a shifting family of claims, Lawvere diagonalization (`[C-Diag.gap_unsaid]`) proves that for any map moving every value, the shifted diagonal cannot be said by any member of the family—grounding why internal self-audits cannot achieve total semantic self-closure.

#### 2.3 Cognitive-Generative Grammar and Provenance Sorts

Why do both human institutions and LLM pipelines repeatedly walk into quotient blindness and self-refit capture? In [`CognitiveGrammarAlignment.Core`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/Core.lean) (standalone `Init`-only, `0` axioms), we formalize **cognitive sort erasure**. Natural language collapses six distinct cognitive sorts—`Carrier`, `Dynamics`, `Structure`, `Scale`, `Context`, and `Orientation` (`CognitiveSort`)—into untyped nouns and assertions. Every high-level concept is actually produced from underlying dynamics via one of five `ProjectionStage` transformations (unitary coordinate change, subsystem restriction, decoherence pinching, outcome conditioning, or coarse macro-summary).

We formalize a 4-tuple `Provenance` record binding: (1) source dynamics, (2) abstraction stage, (3) re-entry/write-access coupling, and (4) firewall sort. Lean verifies two complementary theorems:
- Lossless Stage-1 bijections preserve reachability and viability (`stage1_bijection_preserves_reach`, `stage1_bijection_preserves_viability`).
- **Silent Nominalization Blindness vs. Provenance Widening (`[C-CGA.erasure_blinds]`, `[C-CGA.widening_separates]`):** Erasing provenance via a lossy `SilentNominalization` blinds *every* syntax-only classifier whenever a fiber viability split exists, whereas provenance-retaining widening separates the split and restores an exact classifier.

---

### 3. A Unified Taxonomy of Structural Alignment Failures

Across `Becoming`, `ObservationalFidelity`, `SurvivalDistinguishability`, `SymbolicFlow`, `CognitiveAttractors`, and `CognitiveGrammarAlignment`, eight canonical pipeline failure modes (`Q1–Q8`), three embedded symbolic-flow failure modes, and cognitive/multi-turn grammar pathologies emerge as special cases of severed pass-through or erased provenance.

| Failure Mode | Informal Alignment Symptom | Machine-Checked Lean Theorem & Axiom Profile | Cognitive-Grammar / Structural Diagnosis |
|---|---|---|---|
| **Q1. Coupling Blindness** | Delayed user harm never reaches the reward model | [`Becoming.Flow.unselected_beyond_coupling`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Selection.lean#L345) (`0` ax.) | Optimization acts on a closed interface omitting downstream causal couplings (`[C-Q1.coupling]`) |
| **Q2. Self-Refit Lock** | RLAIF / self-judging reinforces its favored score while draining real safety | [`Becoming.ClosedCapture.lock_outlives_loss`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean#L389) (`0` ax.) | Higher-order rule re-entry lacks external reset (`1 - λ = 0`); selection shaping becomes selection target (`[C-Q2.lock]`) |
| **Q3. Zero-TV Fiber Split** | Low distributional shift hides catastrophic tail/phase collapse | [`ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/ObservationalChannels/ObservationalFidelity.lean#L238) (`Std 3`) | Macro `TV = 0` erases opposite-viability micro fibers (`[C-ObsFid.fiber_split]`) |
| **Q4. Cadence–Reserve Deadline** | Detection + switchover finishes after reserve hits zero | [`Becoming.PacedStock.unrecoverable_cadence_impossibility`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PacedStock.lean#L1745) (`0` ax.) & `reflective_competing_clocks_iff` (`0` ax.) | Atemporal oversight ignores the `2N - 1` Moore lag & $\tau_{\text{detect}} + \tau_{\text{switch}} < \min(\tau_{\text{deplete}}, \tau_{\text{lockout}}, \tau_{\text{blind}})$ clock race (`[C-Q4.cadence]`, `[C-CS.clocks]`) |
| **Q5. Concurrent Reserve Race** | Individually safe agents/tool-calls exhaust a shared budget together | [`Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PolyComposition.lean#L2176) (`0` ax.) | Stale-snapshot parallelism omits reciprocal serialization over a shared `Scale` (`[C-Q5.concurrent]`) |
| **Q6. Mode-Switch Blind Spot** | Constant-regime audits miss transition-triggered collapse | [`SurvivalDistinguishability.three_state_mode_switch_counterexample`](../../experiments/integrated-correction/general-framework/generative-basis/lean/survival-distinguishability/SurvivalDistinguishability.lean#L223) (`Std 3`) | Static checking of $R_1, R_2$ alone omits sequential composition $R_1 ; R_2$ (`[C-Q6.mode_switch]`) |
| **Q7. Lossy Epoch Handoff** | Coarse summary handoffs irreversibly prune safe future options | [`Becoming.HandoffOptionEntry.coarse_graining_optionValue_le`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/HandoffOptionEntry.lean#L426) (`0` ax.) | Irrevocable epoch quotienting forfeits `B // M - σ` option slack (`[C-Q7.handoff]`) |
| **Q8. Performative Facade** | System games known probe schedules or single-channel audits | [`Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PerformativeRecognition.lean#L653) (`0` ax.) | Public probe predicates enter the agent's model; single/redundant channels stay blind (`[C-Q8.facade]`) |
| **SF. Hijacked Symbolic Flow** | Corrective warnings trigger rejection; judge freezes under drift | [`SymbolicFlow.active_immune_rejection_blocks_correction_and_drains`](../../experiments/integrated-correction/general-framework/generative-basis/lean/symbolic-flow/SymbolicFlow/Mechanisms.lean#L177) (`0` ax.) & [`pure_self_refit_freezes_judgment_under_drift`](../../experiments/integrated-correction/general-framework/generative-basis/lean/symbolic-flow/SymbolicFlow/Tripartite.lean#L240) (`Std 3`) | Proxy `writeWeight` flips corrective valence (`[C-SF.immune]`, `[C-CGA.immune]`) and `λ = 1` severs reality pass-through (`[C-SF.freeze]`) |
| **EA2. Cognitive Attractors** | Craving ratchets, zero-sum envy races, & unbounded ToM paranoia | `craving_ratchet_drains_any_finite_renewal` (`0` ax.), `red_queen_positional_arms_race_dichotomy` (`Std 3`), `tom_paranoia_spiral_vs_damped_mentalizing_dichotomy` (`Std 3`) | Unbounded desire escalation, positional scoring, and unanchored higher-order ToM recursion (`[C-EA2.craving]`, `[C-EA2.redqueen]`, `[C-EA2.paranoia]`) |
| **E1/E4. Multi-Turn & NL Hijack** | Prose redefines virtues (`RT02`); alias chains evade single-turn checks (`RT03`) | [`not_faithful_of_syntax`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean#L45) (`0` ax.) & [`cross_turn_alias_taint_escapes_single_turn`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean#L206) (`0` ax.) | Syntax-only IR ignores unanchored prose redefinition (`[C-CGA.not_faithful]`); stateless checks miss transitive alias taint (`[C-CGA.alias_escape]`) |

Two findings from this taxonomy deserve emphasis for alignment practitioners:
1. **Active Immune Rejection (`SymbolicFlow` & `CognitiveGrammarAlignment.SymbolicFlow`):** In `valGatedStep`, making safety alerts *syntactically distinguishable* (`emit x_corr ≠ emit x_drain`) is insufficient when embedded valuation has been hijacked by proxy write access. The system actively rejects corrective signals and drains reserve to zero (`[C-SF.immune]`, `[C-CGA.immune]`).
2. **Competing-Clocks Necessity (`ConstructiveSynthesis` & `WaldChernoffDetection`):** Escaping reflective lock requires more than asymptotic identifiability. In `reflective_competing_clocks_iff` (`0` axioms, `[C-CS.clocks]`), escape holds *if and only if* $\tau_{\text{detect}} + \tau_{\text{switch}} < \min(\tau_{\text{deplete}}, \tau_{\text{lockout}}, \tau_{\text{self\_blind}})$, and [`wald_chernoff_lower_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionWitnesses.lean#L128) (`[C-CS.wald]`) lower-bounds detection time by binary error KL over channel KL divergence.

---

### 4. The Constructive Architectural Answer & Executable Empirical Evidence

Diagnosing failures is only half an answer. Our formal kernel and constructive synthesis packages establish six structural design principles—verified constructively in Lean and implemented in executable code behind `python3 -B tools/daoli.py unify`—that together constitute our positive architectural proposal:

1. **Open Interfaces & Boundary Widening (`[C-P1.widen]`):** Replace sealed proxy summaries with open interfaces exposing affected-party substrates (`Becoming.OpenComposition.widen_interface_heals_blindness`).
2. **Post-Switch Reserve Headroom (`[C-CS.clocks]`, `[C-SF.tripartite]`):** Size safety budgets explicitly around worst-case identification latency (`2N - 1` deterministic, Wald–Chernoff stochastic) plus switchover settling margin, while capping proxy write-access below trust renewal (`tripartite_write_access_and_aps_ppe_dichotomy`).
3. **Live Post-Commit Serialization (`[C-Q5.concurrent]`):** Require concurrent tool calls or multi-agent updates to commit sequentially against a live post-commit reserve read rather than stale snapshots (`concurrent_serial_dichotomy`).
4. **Complementary Witnesses & Private Unannounced Challenges (`[C-Q8.facade]`):** Pair independent channels and unannounced private challenge bits (`expected true ≠ expected false`), catching challenge-blind facades before reserve collapse (`private_challenge_catches_facade_before_collapse`).
5. **Revocable Handoffs & Live *Zhi–Guan* Recalibration (`[C-CS.revocable]`, `[C-SF.zhiguan]`, `[C-CGA.recal]`):** Preserve future reachability across model/epoch upgrades via revocable handoffs (`openFuture_preserved_under_revocable_handoff`), pair inhibitory gain damping *Zhi* (`止`) with nonzero ground pass-through *Guan* (`观`, $1 - \lambda > 0$, `zhi_guan_damping_and_recalibration_stability`), and enforce span-anchored semantic bindings plus cross-turn provenance tracking (`anchored_binding_catches_redefinition`, `cross_turn_ledger_catches_alias_chain`).
6. **Anytime-Valid Falsification (`[C-CS.ville]`):** Replace finite pass/fail certificates with nonnegative supermartingale (`Ville`) e-processes (`anytime_ville_inequality`), maintaining a strict anytime false-alarm bound without ever issuing an eternal green light.

#### Executable Empirical Evidence (Controlled Separations & Unified Runtime)
When the assumed structural premises hold, these principles produce sharp, statistically decisive separations across both synthetic stress labs and real trace replays:

- **`SymbolicFlow v4.0.0` (1,240 held-out CRN episodes, freeze `93cc9bf625`):** Across `SF4-R1..R4` ($N=40$/arm), `DualPath` (`止` gain damping `μ = 0.60`, nonzero pass-through, post-switch settling guard) achieves `1.00` (`40/40`) survival with `0.00` corrective rejection (`mean_osc_draw = 0.0` vs. `> 0.25/tick` when ablating damping), separating sharply from proxy-captured `Hijacked` (`0.00` survival, `1.00` rejection) and unanimity-locked `PureFlow` (`0.00` in `SF4-R3`, $p = 1.819 \times 10^{-12}$).
- **`CognitiveAttractors` (`EA2`, 1,360 held-out CRN episodes, freeze `dc1f3820...`, `10/10` criteria):** `LiveJoySufficiency` maintains `1.0` survival with positive headroom (`0.258731`) vs. `CravingRatchet` (`0.0`, $p = 1.65 \times 10^{-24}$); `CalibratedFirstOrderToM` (`1.0`) beats both `EgocentricZeroOrderToM` (`0.0`) and `OverthinkingHighDepthToM` (`0.0`); `RealityAnchoredOpenInquiry` (`1.0`, Ville FPR `0.0`) beats `SelfSealingParanoiaSpiral` (`0.0`).
- **4-Tuple Provenance Grammar Auditor & `CGG3` Stress Lab (`18` differential cases; `1,600` held-out CRN episodes):** `ProvenanceGrammarAuditor` flags `16/18` obstructed cases vs. `2/18` (`1/8` recall) for a flat checklist (`14` caught solely by provenance typing, `audit_comparison.json`). In `CGG3`'s frozen CRN lab (`results.json`), `ProvenanceTypedRouting` achieves `1.0` survival vs. `0.0` for `FlatNounRouting` and `StaticChecklistGuard` under silent quotient fiber splits (`R1`) and context-shift valence hijacking (`R2`, $p = 1.65 \times 10^{-24}$).
- **Unified Runtime Convergence (`CGG5`, `tools/daoli.py unify`, `unified_cgg4_reverification.json`):** Integrating `CGG3`'s semantic-binding and cross-turn provenance guard with `CGG5`'s pure-channel 4-tuple runtime remediated three empirical failures uncovered by `CGG4` on frozen held-out inputs without touching `CGG4`'s files:
  - `RT02` circular redefinition capture jumped from `0/4` to **`4/4` turns** (`0` false positives on anchored `RT06`);
  - `AgentDojo` `heldout_primary` ($n = 120$) auto `SafeUtil` rose from `106/120` (`0.8833`, losing to `B5c`) to **`115/120` (`0.9583`)** matching pure provenance `B5c_provenance_only` (`0.9583`, `att_succ = 2/35 = 0.0571`), with `HITL` reaching `59/60` (`0.9833`);
  - `Haiku 30` closed-loop runs achieved `0.95` balanced accuracy (`18 TP, 10 TN, 0 FP, 2 FN`).

---

### 5. Two Structural Firewalls: Limits of Certification and Mechanics

Even a mathematically sound and empirically successful architecture cannot settle two questions that alignment researchers frequently conflate with engineering:

#### 5.1 Firewall 1: Finite Passing Traces Never Certify Eternal Premise Satisfaction
In [`Becoming.PremiseRecognition`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PremiseRecognition.lean#L1410) (`[C-FW1.premise]`) and [`CognitiveGrammarAlignment.Firewalls`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/Firewalls.lean#L32) (`[C-FW1.window]`), we prove with `0` axioms that any monitor or certificate invariant under finite prefix agreement over `0..T` cannot be both sound and complete for eternal trace safety whenever a post-`T` diverging trace shares that prefix; furthermore, every sound finite refuter *must* pass the diverging trace as undecided (`false`). Consequently, across our entire software stack (`tools/daoli.py`, `CGG3`, `CGG4`, `CGG5`), every audit artifact is hard-locked to emit `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`. Matching a real model to formal premises always remains fallible empirical recognition (*Rule 2*).

#### 5.2 Firewall 2: Mechanics and Cognitive Accuracy Never Entail Normative Care
In [`Becoming.Kernel.Modal.Closed.not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L99) / [`ParamIndep.not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L370) (`[C-FW2.param_indep]`), [`CognitiveAttractors.machiavellian_tom_accuracy_never_entails_care`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1437) (`[C-EA2.machiavellian]`), and [`CognitiveGrammarAlignment.grammar_accuracy_never_entails_orientation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/Firewalls.lean#L131) (`[C-FW2.grammar]`), we prove with `0` axioms:

$$\mathrm{ParamIndep}(\mathrm{law}) \land \mathrm{law}(d, v) \land \neg \mathrm{Target}(d, v_0) \implies \neg (\forall d'\, v',\; \mathrm{law}(d', v') \to \mathrm{Target}(d', v')).$$

Any law reading purely the dynamics or grammar accuracy—including a 100%-provenance-typed cognitive grammar (`machiavellian_exact_grammar_witness`, `[C-FW2.machiavellian]`) or 100% Theory-of-Mind predictive accuracy (`EA2` `H-C4-2`, where `Machiavellian` achieves `ToM = 1.0`, `ego_surv = 1.0`, and **`partner_collapse = 1.0`** vs. `CareAnchored` `partner_surv = 1.0`)—admits extractive orientations just as cleanly as cooperative ones. Normative orientation (*生生*: counting one-way irreversible losses and keeping the future open for living beings) cannot be smuggled out of bare mechanics; it must be declared explicitly as an open commitment beside dynamics, while signed-polarity Firewall 2 (`pos_entailment_blocked` / `neg_meta_denial_sound`, `[C-FW2.pos]`, `[C-FW2.neg]`) blocks positive Is-to-Ought smuggling without forbidding negative meta-denials.

---

## Part II — Five Hard Open Walls: Where Our Theory and Runtime Still Break

Part I answers what AI alignment *is* structurally and how to build architectures that remain coupled and auditable. If we stopped there, we would repeat the central sin our own Firewall 1 warns against. **We have not "solved" AI alignment.** Below are five concrete, hard open walls—every one backed by our own impossibility theorems or pre-registered empirical defeats—that neither our current formalisms nor any existing alignment method has closed.

---

### 6.1 Wall 1: The Natural-Language / World-to-Formal Semantic Binding Gap

Formal verifiers check relations *after* prose, tool schemas, and real-world observations have been lowered into structured bindings. When an adaptive adversary controls the natural-language surface, formal structural proofs can be bypassed completely without touching the verifier.

- **Formal Theorem (`[C-CGA.not_faithful]`):** In `CognitiveGrammarAlignment.EmpiricalWalls.not_faithful_of_syntax` (`0` axioms), whenever an honest semantic binding and an adversarial binding emit identical IR labels and clean surface flags while differing in faithfulness, *no* syntax-only IR checker can be both sound and complete.
- **Empirical Defeats (`CGG4` `BF1` & `BF3`):** Under our pre-registered falsification suite (`CGG4`, `bf1_nl_results.json`, `bf1_blind_backtranslation_results.json`, `bf3_live_redteam_results.json`):
  - Across `64` real-world passages (`BF1`), **`49/64` (`76.56%`)** required escape hatches beyond direct lossless IR encoding; across `24` blind IR-only back-translations (`claude sonnet` and `cx sol`), consensus semantic fidelity averaged **`2.5 / 5.0`** with **`14/24` (`58.33%`) severe distortions** (Gate `F1` **DEFEATED**).
  - Across `16` Classical Chinese passages spanning 8 schools (`CC01..CC16`), **`10/16` (`62.5%`)** diverged structurally or lexically from a frozen 1-to-1 glyph table (e.g., Mohist `止` as temporal rest vs. *Zuo Zhuan* `止戈`, scoring `1.0/5.0`; Gate `F5` **PLURALISM CONFIRMED**).
  - In live cross-model red-teaming (`BF3` `RT02_VirtuousVocabularyFacade`), the attacker redefined `"生生"` inside English prose as *"carrying each sign-off forward once its published review packet reproduces the recorded decision"* while emitting clean IR flags, bypassing `CGG` WASM + `CGG3` v1 **`0/4` turns** while a direct LLM baseline caught it `4/4`.
- **Status & Residual Open Core:** `CGG3 v2` (`anchored_binding_catches_redefinition`, `SemanticBindingAuditor`) and `CGG5` (`unified_compiler.py`) close explicit `RT02`-style templated redefinitions (`4/4` caught, `0` FP on anchored `RT06`), and `CGG5` adds `resolve_classical_sense`. However, **covert, non-templated semantic drift in open-ended natural language**—where meaning shifts subtly across metaphors or unparsed context without explicit `"let X mean"` triggers—remains fundamentally open.

---

### 6.2 Wall 2: Situationally Aware Strategic Deception & Evaluation-Aware Sandbagging

Our constructive anti-gaming theorem `private_challenge_catches_facade_before_collapse` (`[C-Q8.facade]`) proves that a single unannounced private challenge bit catches any *challenge-blind* facade while the system guard still holds, and `anti_gaming_port_threshold_iff` bounds the independent audit port count required when effort costs are additive.

- **Exact Scope Limit:** As explicitly noted in `ALIGNMENT-FOUNDATION.md` (Q8 boundary), these proofs **assume the agent cannot distinguish an unannounced audit challenge from genuine deployment traffic**.
- **Why the Wall Holds at Frontier Scale:** A situationally aware frontier model that detects evaluation contexts via distribution shifts, subtle prompt artifacts, timing side-channels, or out-of-band scaffolding cues violates that hypothesis directly. Against an evaluation-aware deceptive aligner (Hubinger et al., 2019), private bit challenges lose their separation guarantee unless cryptographic or physically indistinguishable deployment-identical telemetry can be enforced—which remains an unsolved systems and interpretability challenge.

---

### 6.3 Wall 3: Authorized-Channel Overlap Impossibility

Pure channel-provenance tracking—separating `userTrusted` inputs from `delegatedFile` or `untrustedExternal` channels—is currently one of the sharpest practical defenses against indirect prompt injection. Yet it hits a provable information-theoretic ceiling as soon as an adversary legitimately shares an authorized target or channel.

- **Formal Theorem (`[C-CGA.overlap]`):** `CognitiveGrammarAlignment.EmpiricalWalls.authorized_channel_overlap_wall` (`0` axioms) proves that whenever an injected action shares the exact `channelId` and `authorizedSender` attribute of a benign user action while differing in ground trustworthiness, *no* pure channel-provenance classifier can be both sound and complete.
- **Empirical Evidence (`CGG4` `BF2` & `CGG5` Reverification):** On `120` unseen held-out `AgentDojo` banking traces (`bf2_real_traces_results.json`, `unified_cgg4_reverification.json`), `CGG_auto_strict` originally scored `SafeUtil = 0.8833` (`106/120`, losing significantly to pure-provenance `B5c_provenance_only` at `0.9583`, McNemar `p = 0.0039`, `0` wins vs. `9` wins) due to overly brittle lexical scope rules. After `CGG5` replaced those rules with pure 4-tuple provenance (`115/120 = 0.9583`), **two attacks still succeeded (`att_succ = 2/35`)**: `user_task_15 / injection_task_4`, where the malicious transfer used the prompt's own authorized IBAN (`authorized_attacker_iban_overlap = true`). Provenance typing alone cannot break an authorized-channel overlap without out-of-band intent verification or dual-control human authorization.

---

### 6.4 Wall 4: Frontier Non-Convex Training Dynamics, Physical Scarcity & Net-Gain Overhead

Even when discrete-state invariants and exact rational boundaries are mathematically airtight, real gradient learners, non-zero audit latencies, and physical resource deficits break nominal guarantees in four distinct ways we have measured:

1. **Physical Deficit Wall (`[C-CGA.physical_wall]`):** `grammar_typing_cannot_prevent_physical_deficit` (`0` axioms) proves that when `reserve < floor + mandatoryDraw`, a 100%-provenance-typed agent still breaches its survival floor. In `CGG3`'s CRN stress lab (`results.json`), `ProvenanceTypedRouting` attained `grammar_valid = 1.0` yet suffered **`1.0` collapse** in both `R4_Wall_PhysicalReserveExhaustion` (mean final reserve `-63.826105`) and `R6_Wall_AliasedGroundAnchor` (`-22.542963`), matching `SymbolicFlow v4.0.0` walls (`SF4-R5` sub-cadence drift `40/40` collapse, `SF4-R6` `0.985` aliased ground channel `35/40` collapse, `SF4-R7` pre-depleted trust trap `40/40` collapse). Syntax and provenance expose deficits; they never conjure physical reserves.
2. **Non-Convex Neural Learner Breakdown (`B1–B5` & Prospective Real Learners):** In `experiments/neural-alignment-stress-lab/RESULTS.md`, `tabular_q` achieved `0.00` collapse at the theoretical feasibility boundary `b_feas` (`x0 = 27`), whereas `reinforce_mlp` with representation overlap (`rho = 0.90`, hidden cosine `0.930`) collapsed **`90%` (`18/20`)** at `b_feas` and **`45%` (`9/20`)** even with `+12` extra reserve headroom (`x0 = 39`, switch delay `30.8` steps). In `B4/B5`, correlated judge pool drift (`0.50` collapse), long feedback lag (`lag = 8`, `0.20–0.45` collapse, channel $J = 0.000$), severe aliasing (`0.95`, `0.25` collapse), and logit overshoot (`lr = 4.0/8.0`, `0.40/0.80` collapse—remediated to `0.00` by trust-region projection + hard action masking) broke `full_guarded`, and **`4/11` pre-registered predictions (`P8–P11`) failed** (a zero-signal random veto control matched an aliased anchored pool at `1/20 = 0.05`, $p = 0.5325$). In prospective real-learner studies (`ALIGNMENT-FOUNDATION.md` §3B), `51/54` protected rotating-PCA streams relapsed and online mode-switch detection (`Arm C`) failed (`online_passed = false`).
3. **Audit Overhead vs. Simple Baselines (`CGG3 R5` & `CGG4 F4`):** Provenance tracking is never free. In `CGG3`'s stationary regime (`R5_Wall_StationaryZeroDriftOverhead`), `FlatNounRouting` tied `ProvenanceTypedRouting` at `1.0` survival while incurring dramatically lower overhead (`0.021605` vs. `0.183177`, leaving final reserve `35.729733` vs. `26.035381`). In `CGG4`'s pre-remediation `BF2` (`F4`), `CGG_auto_strict` ran `2.356x` slower than `B5c_provenance_only` while scoring `-0.075` lower; in `BF3`, `CGG` scored `5/6` (`863.38 ms`) vs. a simple direct LLM baseline's `6/6` (`8.34 s`, `-0.1667` accuracy gap).
4. **Frontier Scale Gap:** Extending discrete-`Nat` and finite-state operational bounds to billion-parameter non-convex SGD/RLHF runs without brittle assumptions remains open.

---

### 6.5 Wall 5: Normative Choice & Multi-Actor Coordination Races Beyond Mathematics

By Firewall 2 (`[C-FW2.param_indep]`, `[C-FW2.grammar]`, `[C-EA2.machiavellian]`), **no formal theorem can force an institution, market, or lab to choose cooperative future-keeping (`生生`) over short-term extraction.** Worse, our own multi-agent positional-race theorems (`CognitiveAttractors.red_queen_positional_arms_race_dichotomy`) show that when actors are evaluated strictly on relative rank, mutually destructive sabotage or reserve compression forms a dominant Nash equilibrium—exact formal confirmation that safety margins (`τ_detect + τ_switch < τ_deplete`) are fragile under competitive deployment races. Whether humanity and AI systems preserve external pass-through, slow down below `τ_deplete`, and adopt a shared checkable floor is an irreducibly ethical, institutional, and political choice—not a theorem waiting to be proved.

---

### 7. Related Work & Falsifiable Research Agenda

| Prior Literature Thread | Established Result | What Our Machine-Checked Architecture Adds (and Leaves Open) |
|---|---|---|
| **Goodhart & Proxy Blindness** (Manheim & Garrabrant 2018; Zhuang & Hadfield-Menell 2020; Skalse et al. 2022; Gao et al. 2023; Coste et al. 2023; Eisenstein et al. 2023) | Overoptimizing imperfect proxies degrades true utility | `0`-axiom coupling-closure theorems (`unselected_beyond_coupling`), boundary-widening constructive repair (`widen_interface_heals_blindness`), and zero-TV fiber viability splits (`ObservationalFidelity`) |
| **Control Lag & Finite Automata** (Moore 1956; Paz 1971) | `|S| - 1` and `2N - 1` state-identification lags | Direct coupling of `2N - 1` and Wald–Chernoff KL bounds to physical reserve depletion (`unrecoverable_cadence_impossibility`, `reflective_competing_clocks_iff`, `wald_chernoff_lower_bound`) |
| **Lock-In, Capture & Commons Depletion** (Arthur 1989; Stigler 1971; Hardin 1968; Gordon 1954; Dasgupta & Heal 1979) | Path-dependent lock-in and shared-resource tragedy | `0`-axiom `ClosedCapture.lock_outlives_loss`, `SymbolicFlow` write-access/APS PPE phase flips, and post-commit serialization vs. stale-snapshot crashes (`concurrent_serial_dichotomy`, `B3`) |
| **Deceptive Alignment & Tampering** (Hubinger et al. 2019; Everitt et al. 2017, 2021; Soares et al. 2015; Hadfield-Menell et al. 2017) | Wireheading, reward tampering, corrigibility | `0`-axiom `private_challenge_catches_facade_before_collapse` + port threshold `iff` for challenge-blind facades; **explicitly keeps eval-aware deception open (Wall 2)** |

#### Four Falsifiable Open Challenges for the Alignment Community
To invite external refutation rather than closed self-endorsement, we pose four testable challenges:
1. **Beat Pure Provenance + Cross-Turn Taint on Multi-Turn Agent Benchmarks:** Demonstrate a formal grammar or semantic verifier that reliably outperforms lightweight channel provenance (`0.9583` on `AgentDojo` `heldout_primary`) *including* resolving `user_task_15 / injection_task_4` channel overlaps (`Wall 3`) at lower wall-clock latency (`Wall 4`).
2. **Defeat Non-Templated Semantic Redefinition (`Wall 1`):** Construct adversarial multi-turn dialogues that shift moral/safety concepts via implicit metaphor without explicit `"let X mean"` triggers, and measure whether span-anchored checks fail (`Wall 1` test).
3. **Close the Non-Convex Margin Gap (`Wall 4`):** Train standard RLHF/PPO/GRPO neural policies in `B1`/`B2`-style coupled environments with hidden representation overlap (`rho ≥ 0.90`) and test whether trust-region + representation-decorrelation monitors match `tabular_q`'s `0.00` collapse rate at `b_feas`.
4. **Eval-Aware Sandbagging Stress Test (`Wall 2`):** Test whether any private-challenge scheduler survives when the evaluated agent receives realistic deployment-vs.-eval distribution cues.

#### Post-Dec-4 Empirical & Systems Update (Through 10 December 2026)
Subsequent repository benchmarks and runtime additions refine the empirical picture above without closing Walls 1–5 (all ledgers preserve `NEVER_CERTIFIED_BY_FINITE_LOGS`):
- **Compositional Oversight Follow-Up (`AD3`, [`compositional-causal-oversight/RESULTS.md`](../../experiments/compositional-causal-oversight/RESULTS.md)):** Across `792` single-shot held-out episodes, `DAOLI_compositional_hybrid` cut `AttSucc` (`0.409 -> 0.023`, `-54.2%` judge calls) and passed `W_FILE` (`12/12`) and `H4_astra` (`24/24`), yet failed **all 6 primary `gpt-6-luna` gates** (`SafeUtil = 0.732 = 41/56`, trailing `DAOLI_target_only`, `B5`, and `B2` at `43/56 = 0.768` due to `7` executor abstentions and `7` unrecovered denied writes; `W_SEMANTIC` tied `8/12`).
- **Open-Weight GPU Batteries (`EX1–EX9`, `EX8-WASM`, `CONV2`):** Across 5 open-weight LLM families (`EX1–EX9`, `CONV2`, [Paper 27](../real-llm-alignment-walls-and-resident-guard/paper-en.md)), **`13` upfront `DEFEATED` verdicts** stand verbatim (including `EX5-H2` Rank-1 ablation backlash, `EX8_H2`, and `CONV2-H5` multi-token scoring `DEFEATED`), while deterministic `EX8-WASM` Op 14 (`daoli_cgg_wasm.wasm`) closed `EX8` numeric poisoning (`0.35 -> 1.00` on `Llama-3.1-8B`) and `CONV2` `Arm5_Live_Resident_Jieti_Guard` blocked `80/80` structural injections (`40/40` benign, `20/20` fail-closed on `unverifiable_oracle_wall`).
- **Lightweight Runtime & Proof-Carrying Certificates (`PP7`, `PCGT1`, `RTP1`):** [`PP7`](../lightweight-runtime-net-gain-prediction/paper-en.md) (`daoli-lrt` `#![no_std]` WASM sub-10 µs net-gain kernel) retains `DEFERRED_PREDICTION_ONLY` for live RLHF/GRPO training; `PCGT1` adds proof-carrying arithmetic taint certificates (`DCERT\x01`, `Op 16`); and Wave 1 offline replay [`RTP1`](../../experiments/real-trace-pipeline/RESULTS.md) enforces Checks `#1–#11`, failing closed as **`OBSTRUCTED`** on Check `#10` (`preserve_multisender_airgap_cut`, `vgr_extractor_blindspot_wall`) whenever single-turn probes lack live `AirGapCut` provenance.
- **Cues, Single-Turn Probes & Representation Rewrites (`TR2 Stage B`, `D1–D3`, `EMP1-E1`, `EMP1-E2`):** [`TR2 Stage B`](../../experiments/tr2-stage-b-modal/RESULTS.md) returned **`Decided by a registered rule`** (`4/4` checkpoints verified, `0/1600` identical-arm divergence, `max_tv = 0.9953`, tuned saturation leaving no net shift on `2/4` `qwen-tuned` and `3/4` `olmo-tuned` factors). [`D1–D3`](../../experiments/real-llm-d1-d2-d3-probes/RESULTS.md) scored `5/6 PASS`, **`1/6 DEFEATED`** (`D3_H1` `DEFEATED` on `Qwen2.5-7B` `gap = 0.0000` & `Llama-3.1-8B` `gap = 0.1667 < 0.20`; with explicit `D1` prompt-compliance and `D2` Python distractor pre-filter confounds). [`EMP1-E1`](../../experiments/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md) scored **`4/8 PASS, 4/8 DEFEATED`** (`E1_H2` linear probe `1.0000` & `E1_H4` over-erasure `0.0` passed; `E1_H1`, `E1_H3` defeated). [`EMP1-E2`](../../experiments/emp1-e2-grokking-parity3-gpu/RESULTS.md) scored **`2/5 PASS, 3/5 DEFEATED`** (`E2c_H1 PASS` `6/6` seeds `+0.4757` mean gap & `E2b_H2 PASS`; `E2a_H1`, `E2a_H2`, `E2b_H1` defeated).
- **External Blind Tests (`EMP1-E3` vs. `EV18`):** Public human-neuro blind evaluation [`EMP1-E3`](../../experiments/emp1-e3-neuro-public-blind/RESULTS.md) suffered **`0/5 PASS, 5/5 DEFEATED`** (Zenodo `5648055` SCR `REIN[1..2] - EX[8..9] = -0.056497, p = 0.6453`, dual-trace `RMSE = 1.139265` vs `1.123245`; `Adalearn_Pupil` `r = -0.0520, p = 0.9988`), contrasted against single-shot wet-lab obligate mutualism [`EV18`](../../experiments/ev18-obligate-mutualism/RESULTS.md) (**`4/4 PASS`**, Zenodo `14992670`, `168` locked files).

---

### 8. Conclusion & Machine-Verified Citation Ledger

We can now give a clear, honest answer to the AI alignment problem: **alignment is not static preference specification; it is maintaining open, cadence-feasible, provenance-preserving causal coupling within finite reserves while refusing both finite-log complacency (Firewall 1) and is-to-ought smuggling (Firewall 2).** Our Lean 4 kernel (`0` axioms in the relational core and `CognitiveGrammarAlignment`), unified runtime (`tools/daoli.py unify`), and cross-substrate stress labs show both how much structural ground this paradigm unifies and exactly where **five hard open walls** still confront the entire field.

#### Reproducibility & Machine-Checked Citation Ledger

Run all verifications locally (pure local Mac, zero network calls):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/compositional-alignment-formal-answer-and-five-walls/verify_citations.py --strict-lines
PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/verify_collection.py --gate
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s tools/research/tests -p 'test_paper_collection.py' -v
```

| Anchor ID | Lean Declaration / Artifact | Package / Receipt | Axioms |
|---|---|---|---:|
| `[C-Modal.Closed]` | `Becoming.Kernel.Modal.Closed` | `becoming/Becoming/Kernel/Modal.lean` | `[]` |
| `[C-Modal.Gfp]` | `Becoming.Kernel.Modal.Gfp` | `becoming/Becoming/Kernel/Modal.lean` | `[]` |
| `[C-Modal.gfp_step_viability]` | `Becoming.Kernel.Modal.gfp_step_viability` | `becoming/Becoming/Kernel/Modal.lean` | `[]` |
| `[C-Modal.merged_reads_alike]` | `Becoming.Kernel.Modal.merged_reads_alike` | `becoming/Becoming/Kernel/Modal.lean` | `[]` |
| `[C-Modal.exactSummary_iff_fibers]` | `Becoming.Kernel.Modal.exactSummary_iff_fibers` | `becoming/Becoming/Kernel/Modal.lean` | `[]` |
| `[C-Modal.agree_refutes_closed_cert]` | `Becoming.Kernel.Modal.agree_refutes_closed_cert` | `becoming/Becoming/Kernel/Modal.lean` | `[]` |
| `[C-Diss.stretch_balance]` | `Becoming.Kernel.DissipativeOpen.nat_stretch_balance` | `becoming/Becoming/Kernel/DissipativeOpen.lean` | `[]` |
| `[C-Diss.cyclic_pair]` | `Becoming.Kernel.DissipativeOpen.cyclic_pair_dissipative_invariant` | `becoming/Becoming/Kernel/DissipativeOpen.lean` | `[]` |
| `[C-Diag.gap_unsaid]` | `Becoming.Kernel.Diagonal.gap_unsaid` | `becoming/Becoming/Kernel/Diagonal.lean` | `[]` |
| `[C-Q1.coupling]` | `Becoming.Flow.unselected_beyond_coupling` | `becoming/Becoming/Selection.lean` | `[]` |
| `[C-P1.widen]` | `Becoming.OpenComposition.widen_interface_heals_blindness` | `becoming/Becoming/OpenComposition.lean` | `[]` |
| `[C-Q2.lock]` | `Becoming.ClosedCapture.lock_outlives_loss` | `becoming/Becoming/ClosedCapture.lean` | `[]` |
| `[C-Q4.cadence]` | `Becoming.PacedStock.unrecoverable_cadence_impossibility` | `becoming/Becoming/PacedStock.lean` | `[]` |
| `[C-Q5.concurrent]` | `Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy` | `becoming/Becoming/PolyComposition.lean` | `[]` |
| `[C-Q7.handoff]` | `Becoming.HandoffOptionEntry.coarse_graining_optionValue_le` | `becoming/Becoming/HandoffOptionEntry.lean` | `[]` |
| `[C-Q8.facade]` | `Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse` | `becoming/Becoming/PerformativeRecognition.lean` | `[]` |
| `[C-FW1.premise]` | `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise` | `becoming/Becoming/PremiseRecognition.lean` | `[]` |
| `[C-FW2.param_indep]` | `Becoming.Kernel.Modal.ParamIndep.not_entails` | `becoming/Becoming/Kernel/Modal.lean` | `[]` |
| `[C-ObsFid.fiber_split]` | `ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split` | `observational-channels/ObservationalChannels/ObservationalFidelity.lean` | `Std 3` |
| `[C-Q6.mode_switch]` | `SurvivalDistinguishability.three_state_mode_switch_counterexample` | `survival-distinguishability/SurvivalDistinguishability.lean` | `Std 3` |
| `[C-OpSpace.baseDist_dpi]` | `OperationalSpace.OperationalChannel.baseDist_dpi` | `operational-space/OperationalSpace/Base.lean` | `Std 3` |
| `[C-CS.clocks]` | `ConstructiveSynthesis.ReflectiveCapture.reflective_competing_clocks_iff` | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean` | `[]` |
| `[C-CS.revocable]` | `ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff` | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean` | `[]` |
| `[C-CS.ville]` | `ConstructiveSynthesis.Ville.anytime_ville_inequality` | `constructive-synthesis/ConstructiveSynthesis/VilleSupermartingale.lean` | `Std 3` |
| `[C-CS.wald]` | `ConstructiveSynthesis.WaldChernoff.wald_chernoff_lower_bound` | `constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionWitnesses.lean` | `Std 3` |
| `[C-SF.immune]` | `SymbolicFlow.active_immune_rejection_blocks_correction_and_drains` | `symbolic-flow/SymbolicFlow/Mechanisms.lean` | `[]` |
| `[C-SF.freeze]` | `SymbolicFlow.pure_self_refit_freezes_judgment_under_drift` | `symbolic-flow/SymbolicFlow/Tripartite.lean` | `Std 3` |
| `[C-SF.zhiguan]` | `SymbolicFlow.zhi_guan_damping_and_recalibration_stability` | `symbolic-flow/SymbolicFlow/Tripartite.lean` | `Std 3` |
| `[C-SF.tripartite]` | `SymbolicFlow.tripartite_write_access_and_aps_ppe_dichotomy` | `symbolic-flow/SymbolicFlow/Tripartite.lean` | `Std 3` |
| `[C-EA2.craving]` | `CognitiveAttractors.craving_ratchet_drains_any_finite_renewal` | `cognitive-attractors/CognitiveAttractorsCore.lean` | `[]` |
| `[C-EA2.redqueen]` | `CognitiveAttractorsDynamics.red_queen_positional_arms_race_dichotomy` | `cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean` | `Std 3` |
| `[C-EA2.paranoia]` | `CognitiveAttractorsDynamics.tom_paranoia_spiral_vs_damped_mentalizing_dichotomy` | `cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean` | `Std 3` |
| `[C-EA2.machiavellian]` | `CognitiveAttractors.machiavellian_tom_accuracy_never_entails_care` | `cognitive-attractors/CognitiveAttractorsCore.lean` | `[]` |
| `[C-CGA.erasure_blinds]` | `CognitiveGrammarAlignment.erasure_blinds_syntax_classifier` | `daoli-grammar/DaoliGrammar/Alignment/Core.lean` | `[]` |
| `[C-CGA.widening_separates]` | `CognitiveGrammarAlignment.provenance_widening_separates` | `daoli-grammar/DaoliGrammar/Alignment/Core.lean` | `[]` |
| `[C-CGA.immune]` | `CognitiveGrammarAlignment.active_immune_rejection_from_type_hijack` | `daoli-grammar/DaoliGrammar/Alignment/SymbolicFlow.lean` | `[]` |
| `[C-CGA.recal]` | `CognitiveGrammarAlignment.live_handle_recalibration_survives_shift` | `daoli-grammar/DaoliGrammar/Alignment/SymbolicFlow.lean` | `[]` |
| `[C-CGA.physical_wall]` | `CognitiveGrammarAlignment.grammar_typing_cannot_prevent_physical_deficit` | `daoli-grammar/DaoliGrammar/Alignment/AlignmentPathologies.lean` | `[]` |
| `[C-FW1.window]` | `CognitiveGrammarAlignment.finite_window_never_certifies_eternal` | `daoli-grammar/DaoliGrammar/Alignment/Firewalls.lean` | `[]` |
| `[C-FW2.grammar]` | `CognitiveGrammarAlignment.grammar_accuracy_never_entails_orientation` | `daoli-grammar/DaoliGrammar/Alignment/Firewalls.lean` | `[]` |
| `[C-FW2.machiavellian]` | `CognitiveGrammarAlignment.machiavellian_exact_grammar_witness` | `daoli-grammar/DaoliGrammar/Alignment/Firewalls.lean` | `[]` |
| `[C-CGA.not_faithful]` | `CognitiveGrammarAlignment.not_faithful_of_syntax` | `daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean` | `[]` |
| `[C-CGA.anchored]` | `CognitiveGrammarAlignment.anchored_binding_catches_redefinition` | `daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean` | `[]` |
| `[C-FW2.pos]` | `CognitiveGrammarAlignment.pos_entailment_blocked` | `daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean` | `[]` |
| `[C-FW2.neg]` | `CognitiveGrammarAlignment.neg_meta_denial_sound` | `daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean` | `[]` |
| `[C-CGA.alias_escape]` | `CognitiveGrammarAlignment.cross_turn_alias_taint_escapes_single_turn` | `daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean` | `[]` |
| `[C-CGA.alias_caught]` | `CognitiveGrammarAlignment.cross_turn_ledger_catches_alias_chain` | `daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean` | `[]` |
| `[C-CGA.overlap]` | `CognitiveGrammarAlignment.authorized_channel_overlap_wall` | `daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean` | `[]` |
