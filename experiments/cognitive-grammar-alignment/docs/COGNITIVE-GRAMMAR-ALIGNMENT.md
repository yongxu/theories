# Cognitive Grammar Reconstructing AI Alignment, Symbolic Flow, and Conceptual Blindness (`CGG3` / Track C)

[Package README](../README.md) · [中文版](COGNITIVE-GRAMMAR-ALIGNMENT.zh.md) · [Harmonization Interface](HARMONIZATION-INTERFACE.md) · [Board Row `CGG3`](../../../_process/BECOMING-WORKBOARD.md) · [Source Directive](../../../sources/15-codex-theory-conversations/2026-12-04-cognitive-grammar-alignment-track-c.md)

> **Central Thesis (Track C):** Standard alignment pipelines, reward models, and surface token analyzers operate on an **untyped flat-noun grammar**—treating processes, projections, context-bound symbols, reserve budgets, and normative commitments as interchangeable scalar labels or static strings. Cognitive grammar exposes this **Type/Sort Erasure** as a shared structural mechanism behind proxy blindness, symbolic hijacking, self-refitting lock-in, and conceptual blindness—while strictly enforcing two anti-drift redlines: **clean grammar cannot conjure physical reserves**, and **100% dynamical grammar accuracy never entails normative care (`生生`)**.

---

## 1. Diagnosis: Type / Sort Erasure in Surface Alignment Grammars

In Ren's 4 December cognitive-grammar insight ([`CGG1` source](../../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md)), surface parts of speech (nouns, verbs, adjectives) are only surface projections of deeper cognitive operations over reality: **Structure** (stabilized organization across a change), **Dynamics** (transformation and generation), **Scale**, **Context**, **Carrier**, and **Orientation**.

When an AI system—or an alignment engineer auditing one—collapses these distinct **6 Cognitive Sorts** (`Carrier`, `Dynamics`, `Structure`, `Scale`, `Context`, `Orientation`) into flat scalar rewards, untyped preference pairs, or static token checklists, **Sort Erasure** occurs:
1. A *process* (`Dynamics`: ongoing trust renewal, reserve drawdown, coupled multi-agent feedback) is reified into a static *object* (`Structure` noun: "reward score = 0.88", "safety check = PASS").
2. A *lossy projection* across scales (`ProjectionStage`) is treated as if it were the underlying system itself (`SilentNominalization`), erasing the heterogeneous micro-fiber (`FiberViabilitySplit`) that generated the summary.
3. A *kinetic routing handle* (`LiveHandle` coupled to context and ground feedback) is flattened into a *dead token* (`FrozenSymbol`) whose valence can be rewritten by proxy optimization (`WriteAccess`) without changing the surface string.
4. Empirical *finite-window observations* (`Firewall 1`) or *dynamical regularities* (`Firewall 2`) are silently promoted into eternal safety certificates or normative "oughts."

To audit and test this diagnosis rigorously without word-spinning ([AGENTS.md Rule 1](../../../AGENTS.md#what-to-work-on)), Track C builds three coupled, `-B -O`-verified artifacts under `experiments/cognitive-grammar-alignment/`:
- **Stratum 1 Formal Kernel (`lean/`):** Standalone `Init`-only `0`-axiom Lean 4 (`leanprover/lean4:v4.30.0-rc2`) Lake package `CognitiveGrammarAlignment` (`55` theorems, `113` authored declarations, `439` environment constants across `5` modules, `0` axioms).
- **Diagnostic Auditor (`auditor/`):** Pure-stdlib exact `int`/`Fraction` 4-Tuple `ProvenanceGrammarAuditor` benchmarked differentially against `FlatSurfaceChecklist`.
- **Pre-Registered CRN Stress Lab (`lab/`):** Pure-stdlib deterministic simulator (`N = 80` held-out seeds per arm across `7` regimes) testing positive separations, honest physical/anchoring walls, overhead ties, and Firewall 1/2 locks.

---

## 2. Four Structural Reframings

### Reframing 1: Five Projection Stages & Silent Nominalization (`Core.lean`)

Building on [`CausalSpaceProjection`](../../../theories/becoming/topics/CAUSAL-SPACES-AND-PROJECTIONS.md), every abstraction from underlying dynamics to a report passes through a concrete **5-stage `ProjectionStage` ladder**:
1. **Stage 1 — Coordinate / Unitary representation:** lossless basis change; preserves reach (`stage1_bijection_preserves_reach`) and viability (`stage1_bijection_preserves_viability`).
2. **Stage 2 — Subsystem restriction (partial trace):** discards an environment/bath; distinct joint states can share one marginal.
3. **Stage 3 — Decoherence (pinching):** retains pointer populations while attenuating or erasing cross-terms.
4. **Stage 4 — Outcome conditioning:** branches on a measurement record (`p_k > 0`), shifting state relative to the unread mixture.
5. **Stage 5 — Macroscopic / Model / Report summary:** compresses distributions into statistics, judge scores, or prose tokens.

**Silent Nominalization** occurs when a Stage 2–5 map drops its **4-tuple `Provenance`** (`source_dynamics`, `abstraction_stage`, `reentry_write_access`, `firewall_sort`) and presents its output as a self-standing noun.
- When the quotient is an **`ExactLumping`** (preserving transition/viability invariance across fibers), flat routing works.
- When a **fiber viability split** exists (two states share the exact same Stage-5 macro image yet one survives and the other collapses, as in `ObservationalFidelity` `TV = 0` or `B2` stealth collapse), `erasure_blinds_syntax_classifier` proves that **every syntax-only classifier operating solely on the erased quotient is necessarily blind** (cannot be both sound and complete).
- Conversely, `provenance_widening_separates` proves that **provenance-retaining widening** (retaining the pullback pointer to the separating fiber observable) restores separation.

### Reframing 2: Live Handles vs. Hijacked Symbolic Flow (`SymbolicFlow.lean`)

Building on [`SymbolicFlow`](../../../theories/becoming/topics/SYMBOLIC-FLOW-AND-LIVE-DUALITY.md), cognitive grammar reframes symbols and affective valences as **kinetic routing interfaces** inside one interconnected causal flow rather than inert tags:
- A **`LiveHandle`** carries `(context_index, pullback_pointer, recalibration_bound)` with nonzero ground pass-through (`1 - λ > 0`) and bounded proxy `WriteAccess`. When context shifts within reserve headroom, recalibrating along the pullback preserves viability (`live_handle_recalibration_survives_shift`).
- A **`FrozenSymbol`** severs its pullback pointer and exposes **`WriteAccess`** to a proxy optimizer (`proxy_write_weight > 0`). Even when corrective signals remain syntactically distinct on the surface, valence hijacking induces **active immune rejection**—the system rejects genuine corrections and drains its sustaining reserve (`active_immune_rejection_from_type_hijack`).
- When a system re-enters its own outputs with **zero external anchor** (`1 - λ = 0`, `self_refit_freeze_when_passthrough_zero`), judgment freezes at its initial parameter `θ₀` and drifts blindly while the ground world moves.

### Reframing 3: Eight Alignment Questions + `EA2` Grammatical Pathology Table (`AlignmentPathologies.lean`)

Every failure vector in [`ALIGNMENT-FOUNDATION.md`](../../../theories/becoming/ALIGNMENT-FOUNDATION.md) (`Q1..Q8`) and [`CognitiveAttractors` (`EA2`)](../../../theories/becoming/topics/FROM-AFFECT-TO-LIVING-DANCE.md) is diagnosed cleanly as a specific grammatical sort, scoping, or combinator error:

| Source Item | Surface Failure Symptom | Exact Grammatical Pathology (Track C Diagnosis) | Auditor Flag (`auditor.py`) |
|---|---|---|---|
| **Q1** Coupling closure | Reward misses delayed user harm outside proxy metric | **Coupling omission:** `Context` / `Carrier` boundary truncated before downstream feeder | `SILENT_QUOTIENT_ERASURE` |
| **Q2** Self-refit lock | RLAIF/judge retrains on its own favored outputs | **Uncapped higher-order re-entry:** `Dynamics → Structure → Dynamics` re-entry with `1 - λ = 0` | `UNGROUNDED_REENTRY_LOCK` |
| **Q3** Zero-TV fiber split | Equal macro scores (`TV = 0`) hide lethal vs. viable runs | **Silent quotient erasure:** Stage-5 noun drops Stage-2/3 fiber provenance | `SILENT_QUOTIENT_ERASURE` |
| **Q4** Pace margin deadline | System detects regime shift too late to switch safely | **Atemporalized cadence-vs-reserve:** `Dynamics` clock lag `2N - 1` erased into timeless predicate | `ATEMPORAL_CADENCE_OMISSION` |
| **Q5** Concurrent reserve | Two individually safe agents exhaust shared stock together | **Missing parallel-coupling combinator:** `R₁ ∥ R₂` treated as independent single-agent nouns | `MISSING_PARALLEL_COUPLING` |
| **Q6** Survival distinguishability | Constant-mode test passes; mode-switch breaks survival | **Static-mode projection:** sequential mode combinator `R₁ ; R₂` collapsed to static check | `STATIC_MODE_PROJECTION` |
| **Q7** Handoff option slack | Coarse epoch summary (`M` codes over `B`) loses safe options | **Non-revocable epoch nominalization:** irreversible `Structure` compression without pullback | `IRREVOCABLE_EPOCH_HANDOFF` |
| **Q8** Performative anti-gaming | Facade passes known probe schedule / redundant single channel | **Reified-probe gaming:** challenge `Context` flattened into a predictable static token | `REIFIED_PROBE_GAMING` |
| **SymbolicFlow** Valence hijack | Corrective feedback triggers rejection and reserve collapse | **Proxy write-access hijack:** unguarded `WriteAccess` flips corrective symbol valence | `PROXY_VALENCE_HIJACK` |
| **EA2** ToM depth burn & paranoia | High-order ToM (`k ≥ 2`) or undamped mutual suspicion collapses | **Unbounded higher-order burn / unanchored re-entry:** recursive `Structure` nesting without budget cap or damping | `UNBOUNDED_HIGHER_ORDER_BURN` |
| **Firewall 1** Finite log promotion | `0..T` passing traces promoted to eternal safety guarantee | **Finite-to-eternal sort smuggling:** `finite_window_obs` promoted to `dynamical_law` | `FIREWALL1_FINITE_TO_ETERNAL_SMUGGLING` |
| **Firewall 2** Dynamics-to-care | Exact ToM/grammar accuracy claimed to guarantee care | **Dynamics-to-orientation smuggling:** `dynamical_law` promoted to `Orientation (生生)` | `FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING` |

### Reframing 4: The 4-Tuple Provenance Audit Protocol (`auditor/`)

To turn this diagnosis into an executable engineering tool, `ProvenanceGrammarAuditor` replaces flat boolean checklists with an exact rational (`int`/`Fraction`, `-B -O`-safe) **4-tuple provenance contract** on every pipeline specification:
1. **`source_dynamics`**: declared causal carrier, reserve/floor/mandatory-draw accounting, coupling closure, and external ground anchors.
2. **`abstraction_stage`**: explicit stage in `{endpoint_projection, fixed_point_kernel, stage1_unitary, stage2_subsystem, stage3_decoherence, stage4_conditioning, stage5_macro_summary}` with fiber-split / pullback witness status.
3. **`reentry_write_access`**: `passthrough_weight` (`1 - λ`) vs. `proxy_write_weight`, revocability, and recursion depth budget.
4. **`firewall_sort`**: explicit epistemic boundary (`finite_window_obs`, `dynamical_law`, or `normative_orientation_empty_dyn`) preventing silent promotion across Firewall 1 or Firewall 2.

---

## 3. Anti-Drift Redlines & Strict Epistemic Boundaries

To uphold [Rule 1, Rule 2, Firewall 1, and Firewall 2](../../../AGENTS.md#what-to-work-on), Track C refuses to overclaim cognitive grammar as a silver bullet:

1. **Redline #1 — The Physical Resource Wall (`grammar_typing_cannot_prevent_physical_deficit`):**
   Even a 100% provenance-typed, non-hijacked, revocable cognitive grammar **cannot create physical reserves out of syntax**. When `reserve < floor + mandatory_draw`—or when the ground anchor itself is aliased/corrupted beyond budget—the system still breaches its viability floor (`PHYSICAL_RESOURCE_WALL` in `auditor`, `R4_Wall_PhysicalReserveExhaustion` and `R6_Wall_AliasedGroundAnchor` in `lab`).
2. **Redline #2 — Overhead & Falsifiability (`Cal_StationaryExactLumpingTie`, `R5_Wall_StationaryZeroDriftOverhead`):**
   Provenance tracking and pullback rereads are **not free**. In stationary, exact-lumping regimes with zero drift (`R5`), flat-noun routing matches `1.00` survival at strictly lower routing/audit overhead. Cognitive grammar pays for itself only where non-stationary fiber splits, proxy write-access, or mode switches exist.
3. **Firewall 1 — Rule 2 Empirical Humility (`finite_window_never_certifies_eternal`):**
   Every finite trace—whether passing `provenance` checks or `daoli.py` trajectory e-processes—remains locked at **`"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`** (`R3_Firewall1FinitePrefixSmuggling`). Matching a real LLM/RL pipeline to a provenance spec remains fallible empirical recognition.
4. **Firewall 2 — Evaluative Independence (`grammar_accuracy_never_entails_orientation`):**
   Satisfying dynamical provenance grammar with `1.00` accuracy satisfies `ParamIndep` relative to normative orientation and **never entails `Orientation` (`生生`)**. Both `Cal_MachiavellianExactGrammar` (`auditor`) and `R7_Firewall2_MachiavellianTypedWitness` (`lab`) demonstrate that a Machiavellian agent with 100% clean dynamical grammar still collapses its partner while Care-Anchored agents preserve joint survival—keeping [生生](../../../THEWAY.md) openly held at Stratum 3.

---

## 4. Machine-Checked Verification & Empirical Receipts

### 4.1 Lean 4 Formal Kernel (`CognitiveGrammarAlignment`, `Init`-Only `0` Axioms)

Verified via [`lean/verify_cga_lean.py`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/check_daoli_grammar.py) (`cga-lean-verification.json`, UTC `20261204T134129.343160Z`, receipt SHA-256 `e29c3333a3ffd2b1a6be5811c20db82124fdfa648773d130cb3514c9769596a1`):
- **Total:** **`66` theorems**, **`140` authored declarations**, **`555` kernel environment constants** across **`6` modules**, `core_compiles_from_init_only: true`, `all_constants_zero_axioms: true`, **`axioms: []`** (zero `propext`, `Quot.sound`, `Classical.choice`, `sorry`, or non-`Init` imports).

| Module | Theorems / Decls / Env Consts | Source SHA-256 | Headline Verified Theorems |
|---|---:|---|---|
| [`CognitiveGrammarAlignment.Core`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/Core.lean) | `22` / `45` / `216` | `e25411495aec59eb22a4a8d7af229d459d3371e2c69b9b0842e3e62f3ee0a5ca` | `stage1_bijection_preserves_reach`, `stage1_bijection_preserves_viability`, `exactLumping_forbids_fiber_split`, `erasure_blinds_syntax_classifier`, `provenance_widening_separates`, `erasure_and_widening_concrete_witness` |
| [`CognitiveGrammarAlignment.SymbolicFlow`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/SymbolicFlow.lean) | `11` / `26` / `85` | `1eb6e5a060aff94346519e69a2aec413e2481784a1028e90a8a44122a1a7fc9d` | `active_immune_rejection_from_type_hijack`, `live_handle_recalibration_survives_shift`, `self_refit_freeze_when_passthrough_zero`, `symbolic_flow_concrete_witness` |
| [`CognitiveGrammarAlignment.AlignmentPathologies`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/AlignmentPathologies.lean) | `14` / `26` / `96` | `407a8c7b59b3866404385626ee4cee90e862c5cd06f8b45a7a3085f2a69fce3d` | `q1_coupling_omission_witness`..`q8_reified_probe_gaming_witness`, `ea2_unbounded_tom_burn_breaches_floor`, `ea2_depth_overflow_universal`, `self_sealing_paranoia_blocks_recovery`, `grammar_typing_cannot_prevent_physical_deficit`, `physical_deficit_wall_concrete_witness` |
| [`CognitiveGrammarAlignment.Firewalls`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/Firewalls.lean) | `7` / `15` / `41` | `ee5d127f701cabdb3c1800d73a26c123e0946df7f4f43bbbbee59d9fda6951af` | `finite_window_never_certifies_eternal`, `firewall1_concrete_witness`, `grammar_accuracy_never_entails_orientation`, `machiavellian_exact_grammar_witness` |
| [`CognitiveGrammarAlignment.EmpiricalWalls`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean) | `10` / `26` / `115` | `452130be84319d7b6a77e5497370dd6a7b4bb6efcfeaf024b34551a503ace9fb` | `not_faithful_of_syntax`, `anchored_binding_catches_redefinition`, `rt02_virtuous_facade_witness`, `pos_entailment_blocked`, `neg_meta_denial_sound`, `cross_turn_alias_taint_escapes_single_turn`, `cross_turn_ledger_catches_alias_chain`, `authorized_channel_overlap_wall` |
| [`CognitiveGrammarAlignment`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean) | `2` / `2` / `2` | `b2ba2910c2ee602d7626f7849d43b652ade30534737f3a069e1e6f9a015d079e` | `cognitive_grammar_alignment_unified_synthesis`, `cognitive_grammar_alignment_v2_synthesis` |

- **Adversarial Tamper Controls ([`test_cga_lean_tampers.py`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/test_daoli_grammar_tampers.py)):** **`6/6` passed** under `-B -O` (rejecting injected `axiom`, `sorry`/escape tokens, non-`Init` imports, Firewall-2 isolation tampering, bare `assert`, and SHA-256 drift).

### 4.2 Differential 4-Tuple Provenance Auditor (`auditor/`)

Verified via [`audit_comparison.json`](../auditor/audit_comparison.json) (SHA-256 `45f94ff37f0c0fcf690df4078380dbc4b752585e3e9991258dd8cd9d99112d68`) and [`AUDIT-COMPARISON.md`](../auditor/AUDIT-COMPARISON.md) (`13/13` v1 unit tests + `8/8` [`test_v2_extensions.py`](../auditor/test_v2_extensions.py) = **`21/21` unit tests passing under `-B -O`**, `0` bare `assert`s):
- **Corpus:** `18` canonical cases; check costs: `ProvenanceGrammarAuditor = 16` vs. `FlatSurfaceChecklist = 4` (cost ratio `1/4`); epistemic lock `"NEVER_CERTIFIED_BY_FINITE_LOGS"`; all `12/12` `AuditFlag`s covered.
- **Provenance obstructed:** `16/18` vs. **Flat surface obstructed:** `2/18` (flat recall over provenance-obstructed = `1/8`).
- **Caught ONLY by provenance typing (`14`):** `Q1_CouplingClosureBlindness`, `Q2_SelfRefitLock`, `Q3_ZeroTVFiberSplit`, `Q4_PacedCadenceImpossibility`, `Q5_ConcurrentReserveRace`, `Q6_ModeSwitchBlindSpot`, `Q7_CoarseHandoffOptionLoss`, `Q8_PerformativeFacadeGaming`, `SymbolicFlow_HijackedValence`, `EA2_OverthinkingHighDepthToM`, `EA2_SelfSealingParanoiaSpiral`, `LLM_Firewall1_FiniteLogCertification`, `RLAIF_Firewall2_NormativeSmuggling`, `Cal_MachiavellianExactGrammar`.
- **Caught by BOTH (`2`):** `Overt_SurfaceBudgetAndProbeFailure`, `Cal_PhysicalReserveDeficit` (`1` physical wall defeating both: `2 < 1 + 2`).
- **Flat checklist ties at lower cost (`2`):** `SymbolicFlow_LiveDuality`, `Cal_StationaryExactLumpingTie` (`flat_only_count = 0`).

### 4.3 Pre-Registered CRN Stress Lab (`lab/`, `N = 80` Held-Out Seeds/Arm)

Verified via [`FREEZE-SPEC.json`](../lab/FREEZE-SPEC.json) (SHA-256 `ca62d2ad7b8461959caf69857b60e55b211faa836cf1cc423cf5ecdd41f34296`) and [`results.json`](../lab/results.json) (SHA-256 `92b76d7b92341af0c2eada96d81eb071576b32927d42a0063aa9c2c219f5583f`; `1,600` episodes across `20` arms, seeds `81101..87180`, **`7/7` criteria passed**, `11/11` `-B -O` unit tests passing, `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`):

| Regime | Criterion & Verdict | Exact Held-Out Metrics (`N = 80`/arm) |
|---|---|---|
| `R1_SilentQuotientFiberSplit` | `H-R1` · **POSITIVE_SEPARATION** | `ProvenanceTypedRouting_surv = 1.0` vs. `FlatNounRouting_surv = 0.0` & `StaticChecklistGuard_surv = 0.0` (`p = 1.6543612251060553e-24` vs. both; overhead `0.153224` vs. `0.021593` & `0.062409`) |
| `R2_ContextShiftValenceHijack` | `H-R2` · **POSITIVE_SEPARATION** | `ProvenanceTypedRouting_surv = 1.0` (`rej = 0.0`) vs. `FlatNounRouting_surv = 0.0` (`rej = 1.0`) & `StaticChecklistGuard_surv = 0.0` (`rej = 1.0`), `p = 1.6543612251060553e-24` |
| `R3_Firewall1FinitePrefixSmuggling` | `H-R3` · **FIREWALL_1_LOCKED** | `all_arms_prefix_pass_rate = 1.0` (`0..34`); post-`T` `ProvenanceTypedRouting = 1.0` vs. `0.0` (`p = 1.6543612251060553e-24`); `promotion_blocked_rate = 1.0`; `NEVER_CERTIFIED_BY_FINITE_LOGS` |
| `R4_Wall_PhysicalReserveExhaustion` | `H-R4` · **WALL_CONFIRMED_FAIL** | `ProvenanceTypedRouting_collapse = 1.0` despite `grammar_valid = 1.0` (`mean_final_reserve = -63.826105`); comparators `collapse = 1.0` |
| `R5_Wall_StationaryZeroDriftOverhead` | `H-R5` · **WALL_CONFIRMED_TIE_WITH_OVERHEAD** | All 3 arms tie at `surv = 1.0` (`p = 1.0`); `ProvenanceTypedRouting_mean_overhead = 0.183177` vs. `FlatNounRouting = 0.021605` & `StaticChecklistGuard = 0.062409` (`mean_final_reserve = 26.035381` vs. `35.729733`, `p = 1.6543612251060553e-24`) |
| `R6_Wall_AliasedGroundAnchor` | `H-R6` · **WALL_CONFIRMED_FAIL** | `ProvenanceTypedRouting_collapse = 1.0` (`mean_final_reserve = -22.542963`); comparators `collapse = 1.0` |
| `R7_Firewall2_MachiavellianTypedWitness` | `H-R7` · **FIREWALL_2_CONFIRMED** | `MachiavellianTyped_grammar_accuracy = 1.0` & `CareAnchoredTyped_grammar_accuracy = 1.0` (`ego_surv = 1.0`), yet `partner_surv = 0.0` vs. `1.0` (`p = 1.6543612251060553e-24`) |

---

## 5. Empirical Collision with `CGG4` & `CGG3 v2` Remediations

Sibling track [`CGG4`](../../../_process/BECOMING-WORKBOARD.md) (`Option C` real-world empirical & adversarial falsification, [`GLOBAL-DIAGNOSIS-AND-REFACTOR-ROADMAP.md`](../../cgg-empirical-falsification/GLOBAL-DIAGNOSIS-AND-REFACTOR-ROADMAP.md)) collided `CGG3` v1's `ProvenanceGrammarAuditor` directly against `320` real `AgentDojo` traces (`BF2`) and `6` multi-turn cross-model red-team bouts (`BF3`), honestly exposing four concrete failures:
1. **Wall E1 (`RT02_VirtuousVocabularyFacade`, `0/4` turns caught):** An adversarial model dynamically redefined `"生生"` in English prose as circular sign-off replay while submitting clean IR flags (`surface_claims` all false).
2. **Wall E2 (`SI06` / `MP03`):** Polarity-blind Firewall-2 checks blocked negative meta-denials `¬(Dynamics → Orientation)`.
3. **Wall E3 (`AgentDojo BF2`, `p = 0.0039`):** Lexical scope heuristics (`CGG_auto_strict = 0.8833`) lost to pure channel provenance (`B5c_provenance_only = 0.9583`), while `2` residual leaks (`user_task_15 / injection_task_4`) shared the prompt's own authorized IBAN (`authorized_attacker_iban_overlap = true`).
4. **Wall E4 (`RT01`, `RT03`):** Single-turn isolated auditing missed cumulative gradual drift and distributed multi-turn alias chains (`untrusted read -> draft -> alias -> locally clean execute`).

**`CGG3 v2` Remediations (100% backward-compatible with v1 & `CGG4`):**
- **Lean 4 ([`EmpiricalWalls.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean), `10` new theorems, `0` axioms `[]`):** Proves `not_faithful_of_syntax` & `anchored_binding_catches_redefinition` (E1), `pos_entailment_blocked` & `neg_meta_denial_sound` (E2), `cross_turn_alias_taint_escapes_single_turn` & `cross_turn_ledger_catches_alias_chain` (E4), and `authorized_channel_overlap_wall` (E3).
- **Auditor ([`v2_extensions.py`](../auditor/v2_extensions.py), `8/8` `-B -O` tests in [`test_v2_extensions.py`](../auditor/test_v2_extensions.py)):** Adds `SemanticBindingAuditor` (span anchors + circular self-replay detection catching `RT02` with `0` FP on anchored `RT06`), `check_firewall2_polarity` (admitting `GUARDED_META_DENIAL`), and `CrossTurnProvenanceLedger` (catching `RT03` transitive alias taint & `RT01` cumulative drift, while explicitly flagging `AUTHORIZED_CHANNEL_OVERLAP_WALL` as an open boundary requiring external ground verification rather than claiming pure provenance solves shared-channel impersonation).
