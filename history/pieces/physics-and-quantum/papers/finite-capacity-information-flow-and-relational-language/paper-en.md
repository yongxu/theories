# Seeing Through Finite Capacity: Four Structural Invariants Linking Emergent Gravity, Non-Scalar Representation, and Executable Relational Information-Flow Language

**Status note:** Every formal theorem reference `B1`–`B28` in this paper is backed by sealed `Lean v4.30.0-rc2` verification receipts (`0` `sorryAx` across 8 packages on `main`), and all operational diagnostics and Chinese semantic-compilation runs reproduce directly via [`tools/daoli.py`](../../tools/daoli.py).  
> **Repository Status (Track C):** Internal repository technical documentation preserved in place (`Track C`, `AGENTS.md` Rule 7, local workspace only), updated with `DaoliGrammar` `rfl`-alias disclosures, `CGG4` empirical falsification baselines, and live SHA-256 receipt counts.

## Abstract

Cross-domain analogies between physics, computation, language, and AI alignment are easy to propose and notoriously hard to audit. In this paper—the companion to [*Emergent Spacetime as a Mesoscopic Information Window*](../emergent-spacetime-and-gravity-window/paper-en.md)—we replace metaphor with four shared structural invariants proved over a single `0`-axiom Lean 4 kernel (`Becoming.Kernel`) and instantiated uniformly across three concrete domains: emergent spacetime physics (`DiscreteCausalSpacetime` [formerly `CFP10A`/`CFP11A`/`CFP13A`], `CFP10B`, `LorentzianSpacetimeGravity` [formerly `CFP11B`/`CFP12`/`CFP13B`], `CFP11C`, `CFP14`), harmonic and ecological viability (`HarmonyAesthetics`), and executable relational language and oversight (`DaoliGrammar`, `AlignmentFrontiers`, `tools/daoli.py`).

The four invariants capture what any finite-capacity relational system cannot escape: **(P1) Observational Fiber Blindness** (`agree_refutes_closed_cert`, `B1`), where coarse readouts collapse distinct states onto the same fiber; **(P2) Finite-Capacity Monotone Coupling and Dissipative Viability** (`cyclic_pair_dissipative_invariant`, `B3`), where finite channel capacity enforces information contraction (`UmegakiDPI`) and backreaction (`G > 0` in gravity; taint propagation across unprotected write edges in AI oversight); **(P3) Non-Scalar Crossed-Context Obstruction** (`total_refutes_crossed_relations`, `B4`), where crossed survival or causal-order contexts refute any uniform scalar objective; and **(P4) Self-Referential Diagonal Unsaidness** (`gap_unsaid`, `B5`), where total internal readouts leave a diagonal blind spot unless externalized into an open boundary or clock.

Building directly on these four invariants, we formalize an **executable relational information-flow language** grounded in four first-class primitives—`(Boundary/Carrier, Flow/Capacity, Coupling/Backreaction, Window/OpenLocus)`—backed by the `0`-axiom `DaoliGrammar` substrate (`B20`–`B22`), the WASM-compiled Chinese semantic compiler (`daoli/semantic_compiler/`), and `tools/daoli.py`. Crucially, unmapped tokens are preserved as explicit `OPEN_LOCUS` (`unmapped_yet`) nodes rather than silently coerced or deleted, enforcing the two proved epistemic limits: finite observation prefixes never certify perpetual safety (`sound_prefix_monitor_passes_bad`, `B6`, `验 ⊭`), and parameter-independent dynamics never entail normative choices (`cannot_entail`, `B2`, `独 ⊭`). We demonstrate the framework on three worked case studies—gravitational horizon/Gauss capacity, the `ecological_fishery_mussel_bed` diagnostic profile, and live Chinese semantic compilation (`zh-compile` / `zh-judge`)—and map falsification criteria and adoption paths for programming-language semantics, AI safety, and relational world modeling.

## 1. Beyond Metaphor: From Cross-Domain Analogy to Shared Lean Kernel

Claims that "gravity is information," "markets are dissipative," or "neural networks suffer Goodhart collapse" typically remain informal metaphors because each field writes its models in incompatible notations. Yet a striking empirical convergence appears when distinct domains are forced into a shared, machine-checked relational kernel: the same structural failure modes recur verbatim.

Our companion paper ([*Emergent Spacetime as a Mesoscopic Information Window*](../emergent-spacetime-and-gravity-window/paper-en.md)) shows how gravitational attraction, causal-metric duality, Type III quantum-information regularization, and quantum-gravity no-go walls organize around a **mesoscopic finite-capacity information window**. Here we step back and ask the inverse question for information theory, programming languages, cognitive modeling, and AI alignment:

> **If spacetime curvature itself behaves as the geometric signature of finite boundary capacity and coupled backreaction, what formal invariants govern *any* finite-capacity representation—including human and machine languages?**

Rather than borrowing physics vocabulary loosely, we prove that emergent spacetime (`DiscreteCausalSpacetime`, `CFP10B`, `CFP11C`, `CFP14`), polyphonic aesthetics (`HarmonyAesthetics`), AI oversight graphs (`AlignmentFrontiers`), and the relational grammar kernel (`DaoliGrammar`) instantiate **exact theorem signatures** from the `0`-axiom foundation `Becoming.Kernel` (`B1`–`B6`). Under this shared compilation:

1. **Physics (`DiscreteCausalSpacetime` + `CFP10B`–`CFP14`):** Causal order alone collapses conformal-volume fibers (`B7`); finite positive entropy-to-area capacity $\eta_S > 0$ forces attractive focusing via quantum data processing (`B11`–`B12`), whereas $\eta_S \to \infty$ decouples gravity ($G \to 0$, `B13`); Gauss-law backreaction forbids strict background isolation (`B17`); and superposed causal orders refute scalar area ordering (`B18`).
2. **Oversight and AI Alignment (`AlignmentFrontiers`):** An unprotected write-backedge taints the judge (`B24`) and traps self-refitting models behind a closure wall (`B25`), whereas an air-gap provenance cut preserves external passthrough (`B23`).
3. **Executable Relational Language (`DaoliGrammar` + `tools/daoli.py`):** Values and relational distances form `OrderedScale` (`B20`) and `QuasiDist` (`B21`) via `rfl` definitional type-alias unifications (`⟨rfl, rfl⟩` in `DaoliGrammar.lean:51-75`), while `unified_substrate_synthesis` (`B22`) supplies the non-trivial operational witnesses (including non-idempotent `gf2Field`, `pairCode_inj`, and Machiavellian firewall separation) over the shared substrate, allowing natural-language clauses to compile directly into typed relational graphs with explicit `OPEN_LOCUS` preservation rather than hidden scalar loss.

In short, **"gravity"** and **"language semantics"** are not analogized poetically; they are distinct instantiations of the same finite-capacity relational calculus, verified at `0` or standard-3 Lean axioms across 8 sealed packages.

## 2. Four Structural Invariants Across Physics, Alignment, and Polyphony

Across all 8 packages, every non-trivial bridge reduces to four structural invariants `(P1)`–`(P4)` plus two hard impossibility boundaries (`B2`, `B6`).

### 2.1 P1: Observational Fiber Blindness (Quotients Hide What Keeps the System Alive)

Any finite measurement, compressed summary, or language token defines a quotient map $\pi : W \to O$ from full causal histories $W$ to observable codes $O$. Whenever two structurally different histories land in the same observable fiber—one viable, the other degenerating—no closed certificate operating purely on $O$ can separate them.

- **Kernel theorem (`B1`):** `agree_refutes_closed_cert` proves in `0` Lean axioms that if two states agree on every observable fiber yet diverge on viability, any `Modal.Closed` certificate fails.
- **Gravity (`B7`, `B8`, `B9`):** In `DiscreteCausalSpacetime`, causal order alone cannot resolve conformal volume fibers (`order_alone_misses_conformal_volume`, `B7`); carrier-blindness generates the weak equivalence principle (`weak_equivalence_principle_from_carrier_blindness`, `B8`), because local trajectory readouts ignore carrier composition; and a single worldline looks locally flat even when paired geodesics diverge due to Riemann tidal curvature (`local_flatness_vs_global_tidal_deviation`, `B9`).
- **Oversight (`B23`, `B24`, `B25`):** In `AlignmentFrontiers`, an evaluator reading only post-intervention proxy metrics is fiber-blind to whether the agent manipulated the data-generating channel (`unprotected_backedge_taints_judge`, `B24`) unless an air-gap provenance cut isolates the exogenous ground signal (`airgap_cut_preserves_external_passthrough`, `B23`).

**Information-flow lesson:** Whenever an evaluation language projects a rich relational network onto a low-dimensional readout without tracking cross-fiber coupling, collapse happens silently inside the blind fiber before the readout moves.

### 2.2 P2: Finite-Capacity Monotone Coupling and Dissipative Viability

Why can a system not simply ignore what happens beyond its local window? Because finite channel capacity couples every open region to its complement through irreversible dissipation and conserved flux.

- **Kernel theorem (`B3`):** `cyclic_pair_dissipative_invariant` proves in `0` axioms that coupled dissipative steps over a cyclic pair preserve joint sublevel viability when contraction outpaces cross-coupling growth.
- **Gravity (`B11`, `B12`, `B13`, `B17`):** In `CFP10B`, quantum data processing (`UmegakiDPI`) forces tripartite strong subadditivity (`tripartite_ssa_from_umegaki_dpi`, `B11`). When the boundary area-entropy capacity is finite and positive ($\eta_S > 0$), QNEC drives attractive null focusing (`dpi_qnec_forces_null_focusing`, `B12`). Crucially, `infinite_entropy_capacity_decouples_gravity` (`B13`) proves the contrapositive: sending $\eta_S \to \infty$ drives Newton's constant $G \to 0$. In `CFP14`, gravitational Gauss constraints forbid strict microcausal isolation between bulk and boundary (`gauss_law_forbids_strict_spacelike_microcausality`, `B17`), while in `CFP10A`, spacelike separation without dressing forbids causal signaling (`spacelike_cannot_influence`, `B10`).
- **Polyphony and Alignment (`B25`, `B27`, `B28`):** In `HarmonyAesthetics`, polyphonic voices survive simultaneously only under a small-gain dissipative coupling condition (`polyphonic_dissipative_small_gain_viability`, `B27`), integrated in `harmony_aesthetics_l2_master_theorem` (`B28`). Conversely, when self-refit removes the provenance cut, coupling turns into self-reinforcing closure (`no_cut_implies_self_refit_closure_wall`, `B25`).

**Information-flow lesson:** Finite capacity is what makes coupling *real*. Infinite-capacity idealizations ($G \to 0$, frictionless free markets, lossless reward scalars) erase backreaction by assumption and miss why real systems bend, attract, or destabilize under load.

### 2.3 P3: Non-Scalar Crossed-Context Obstruction (Why Scalar Losses Break Relational Order)

Standard optimization, utility theory, and naive NLP embeddings compress multi-context tradeoffs into a single total real scalar $u : X \to \mathbb{R}$. Yet whenever two survival or causal constraints cross in opposite directions across contexts, **no scalar order can represent the relation without distortion**.

- **Kernel theorem (`B4`):** `total_refutes_crossed_relations` proves in `0` axioms that any crossed relation pair refutes every uniform total scalar order over the domain.
- **Gravity (`B18`):** In `CFP14`, superposed causal branch geometries yield crossed area/expansion comparisons that directly invoke `total_refutes_crossed_relations` to refute any scalar area ordering (`crossed_branch_geometries_refute_scalar_area_order`, `B18`).
- **Music & Polyphony (`B26`):** In `HarmonyAesthetics`, the Pythagorean comma makes fifths and octaves mutually incommensurable under exact integer ratios; viability requires non-scalar minimax temperament (`equal_temperament_attains_minimax`, `B26`).
- **Language & Alignment:** Scalar reward heads and scalar sentiment embeddings exhibit the exact same breakdown whenever two objectives (e.g., short-term metric satisfaction vs. long-term substrate renewal) cross across environments.

**Information-flow lesson:** An adequate information-flow language cannot reduce relational states to a single real score; it must treat partial orders, quasi-metrics, and crossed tension pairs as first-class types.

### 2.4 P4: Self-Referential Diagonal Unsaidness and External Anchoring

No system that speaks only from within its own closed state space can completely diagnose its own state or regulate its own entropy without an external anchor.

- **Kernel theorem (`B5`):** `gap_unsaid` proves in `0` axioms that any total self-referential readout leaves an unsaid diagonal gap.
- **Gravity (`B15`, `B16`):** In `CFP11C`, naive Type III von Neumann entropy on an isolated local algebra diverges, while relative entropy (`ArakiQNEC`) stays finite (`araki_qnec_finite_while_vn_diverges`, `B15`), and adjoining an internal observer clock via the CLPW crossed product restores a finite generalized entropy and QFC (`clpw_crossed_product_qnec_to_qfc`, `B16`). The divergence disappears only when the observer's clock is explicitly typed as a relational degree of freedom rather than assumed silent.
- **Oversight & Epistemic Boundaries (`B2`, `B6`, `B14`, `B19`):** Passing finite prefix observations never proves perpetual safety (`sound_prefix_monitor_passes_bad`, `B6`), matching finite-window $1/r^2$ scaling never proves a global force law (`finite_radial_window_cannot_certify_inverse_square`, `B14`), refuting flat idealizations never refutes non-perturbative laws (`wall2_nogo_cannot_refute_nonperturbative_qg_law`, `B19`), and dynamics alone never entail normative choice (`cannot_entail`, `B2`).

## 3. Executable Relational Information-Flow Language (`DaoliGrammar` + `tools/daoli.py`)

If `P1`–`P4` characterize what finite-capacity systems actually do, how do we design an executable language—for programmers, alignment auditors, and natural-language modeling—that respects them by construction instead of fighting them?

### 3.1 Four Typed Language Primitives

Rather than objects-and-methods or ungrounded token vectors, the `DaoliGrammar` substrate (`B20`–`B22`) and the semantic compiler (`daoli/semantic_compiler/`) factor every statement into four structural primitives:

| Primitive | Lean Substrate / Kernel Type | Physical Signature (`CFP10`–`CFP14`) | Linguistic / Alignment Role |
|---|---|---|---|
| **Boundary / Carrier** (`界 / 载`) | `Becoming.Kernel.Modal`, `airgap_cut` (`B1`, `B23`) | Null screen / causal diamond / Gauss constraint (`B17`) | Who observes what, across which provenance cut (`B24`) |
| **Flow / Capacity** (`流 / 量`) | `OrderedScale`, `QuasiDist` (`B20`, `B21`) | Finite $\eta_S > 0$, `UmegakiDPI`, `ArakiQNEC` (`B11`–`B12`, `B15`) | Channel bandwidth, directional cost, dissipation rate (`B3`) |
| **Coupling / Backreaction** (`应 / 复`) | `total_refutes_crossed_relations`, `small_gain` (`B4`, `B27`) | Null focusing ($G > 0$), tidal pair (`B9`), crossed geometry (`B18`) | Whether measurement/action bends the substrate (`B25`, `B27`) |
| **Window / OpenLocus** (`窗 / 未明`) | `FinitePrefixFirewall`, `gap_unsaid`, `cannot_entail` (`B2`, `B5`, `B6`) | Mesoscopic $1/r^2$ window (`B14`), CLPW clock (`B16`), `wall2` scope (`B19`) | Explicit unmapped tokens (`OPEN_LOCUS`) and open normative stance (`独 ⊭`) |

Notice the crucial architectural consequence of **`Window / OpenLocus`**: standard compilers either reject unknown tokens as syntax errors or force them into catch-all embeddings, erasing ignorance. Following `P1` (`B1`), `P4` (`B5`), and `B6`, our semantic compiler treats **zero-hit tokens** not as invalid noise (`Rule 2: unmapped_yet_zero_hits_still_unknown`) but as typed `OPEN_LOCUS` placeholders inside a bounded window. Furthermore, in `DaoliGrammar.lean:51-75`, `valueBase_is_kernel_orderedScale` (`B20`) and `quasiMetric_is_kernel_quasiDist` (`B21`) are `0`-axiom `rfl` definitional type-alias unifications (`⟨rfl, rfl⟩` aligning `ValueBase` / `VQuasiDist` / `QuasiMetricFiber` directly with `Becoming.Kernel`'s `OrderedScale` and `QuasiDist`), whereas `unified_substrate_synthesis` (`B22`) carries the non-trivial operational witnesses (`natAddBase`, non-idempotence of `gf2Field`, `pairCode_inj`, and `machiavellian_exact_grammar_witness.2`), preventing silent reduction to symmetric Euclidean scalars (`P3`).

### 3.2 Architecture of the Compiler and Diagnostic Engine

In the repository implementation, the language pipeline operates in two coupled layers:

1. **Deterministic Kernel & Profile Diagnostics ([`tools/daoli.py`](../../tools/daoli.py)):** Evaluates domain profiles across four dynamical checks (`coupling_blindness`, `self_refit_capture`, `cadence_and_viability_cone`, and `concurrent_and_witness_audit`) plus an explicit fifth channel `one_way_not_entails_boundary` (`ETHICAL_BOUNDARY_OPEN`, `独 ⊭`) and a mandatory certification ceiling `Certification: NEVER_CERTIFIED_BY_STATIC_SPEC` (`验 ⊭`).
2. **WASM-Backed Natural Chinese Semantic Compiler (`daoli/semantic_compiler/` via `zh-compile` and `zh-judge`):** Parses natural Chinese clauses into compositional relational expressions (`IMPLIES`, `AND`, `VERB_ACTION`, `PRED`), tracks unmapped glyphs explicitly as `unmapped_glyphs` (`OPEN_LOCUS`), and judges clauses against situational profiles (`ai_self_sealing`, `ai_healthy`, etc.) with three-valued epistemic verdicts (`HOLD_WITHIN_WINDOW`, `VIOLATED`, or `UNDECIDED`)—never emitting a false `CERTIFIED_SAFE`.

## 4. Three Worked Cross-Domain Case Studies

To make the isomorphism concrete and reproducible without hand-waving, we exhibit three worked case studies spanning physics, ecology, and live natural Chinese compilation.

### 4.1 Case Study A: Gravitational Focusing and Gauss Backreaction as Channel Bounds

Consider a null surface carrying area entropy density capacity $\eta_S$. Under `CFP10B` (`B11`–`B13`):
- `Flow / Capacity`: $\eta_S > 0$ bounds information transfer across the cut via `UmegakiDPI` (`tripartite_ssa_from_umegaki_dpi`, `B11`).
- `Coupling / Backreaction`: By `dpi_qnec_forces_null_focusing` (`B12`), positive QNEC energy-entropy gradient forces $\mathrm{d}\theta / \mathrm{d}\lambda \le 0$ (attractive focusing). Conversely, setting $\eta_S \to \infty$ (`infinite_entropy_capacity_decouples_gravity`, `B13`) removes the bottleneck and collapses $G \to 0$.
- `Boundary / Carrier`: By `gauss_law_forbids_strict_spacelike_microcausality` (`B17`), total energy leaves a boundary imprint—meaning an interior perturbation cannot keep the boundary unreadably decoupled.
- `Window / OpenLocus`: The Newtonian $1/r^2$ law holds over a bounded radial window, yet `finite_radial_window_cannot_certify_inverse_square` (`B14`) forbids extrapolating finite-window agreement to asymptotic eternity.

### 4.2 Case Study B: Live Diagnostic Output on `ecological_fishery_mussel_bed`

Executing `python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed` tests an `IN1`-matched ecological scenario in which steady harvesting holds fish stock at 60 tons—safely above the fishing boats' 40-ton renewal floor—yet below the 70-ton threshold needed by a one-way dependent downstream mussel bed:

```text
=== Shared Lake Fishery & One-Way Mussel Bed (IN1 Mirror) [ecological_fishery_mussel_bed] ===
Domain: Ecological & Economic Commons | Provenance: matched_to_IN1_scenario_thresholds
Structural Status: GUARDED | Certification: NEVER_CERTIFIED_BY_STATIC_SPEC
Source Statement: Three fishing boats share one lake. Steady harvesting at 50 tons/month holds fish stock at 60 tons—safely above the boats' 40-ton renewal floor—yet below the 70-ton density needed by a downstream mussel bed that gives nothing back to the boats; harvesting 30 tons/month preserves both.
Checks:
  - [GUARDED] coupling_blindness: All declared sustaining channels appear in declared observed channels (subject to Rule 2). (Lean: Becoming.widening_heals_iff)
  - [GUARDED] self_refit_capture: External loss witness can enter rule updates (or neither self-refit condition is active). (Lean: Becoming.ClosedCapture.turned_by_loss)
  - [GUARDED] cadence_and_viability_cone: Declared reserves satisfy cadence headroom and safe-step renewal at the initial stock. Related Lean theorem; its premises (block cover, per-step drop bound, block-level kernel) are not computed by this check. (Lean: Becoming.PacedStock.slack_certifies_fine_kernel)
  - [GUARDED] concurrent_and_witness_audit: Declared safeguards cover active concurrency and split-facade threat models. (Lean: Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy)
  - [ETHICAL_BOUNDARY_OPEN] one_way_not_entails_boundary: One-way dependent(s) (downstream_mussel_bed) bear unreturned losses. Dynamics-only laws never mention evaluative concern (`not_entails`); counting them requires the explicit 生生 commitment. (Lean: Becoming.EvaluativeIndependence.Independent.cannot_entail_dep)
```

Notice the operational sharp edge: at 60 tons steady stock (`40 <= 60 < 70`), all four boat-level dynamical checks pass (`[GUARDED]`), yet the downstream mussel bed breaches its 70-ton viability floor because one-way dependents give no feedback to the boats—making `one_way_not_entails_boundary` (`cannot_entail`, `B2`) and `NEVER_CERTIFIED_BY_STATIC_SPEC` (`B6`) concrete in code rather than mere slogans.

### 4.3 Case Study C: Live Chinese Semantic Compilation (`zh-compile` and `zh-judge`)

Unlike scalar sentiment classifiers or unconstrained LLM paraphrases, compiling natural Chinese directly through `tools/daoli.py` preserves compositional causal structure, explicit ignorance, and windowed epistemic limits.

1. **Clause compilation with preserved `OPEN_LOCUS`:** Running
   `python3 -B tools/daoli.py zh-compile "若只观表面指标而耗竭底层，则终将失稳。" --json`
   produces:
   - `verdict`: `"COMPILED_OK"`
   - `clause_structure`: `"IMPLIES(VERB_ACTION(竭) -> AND(VERB_ACTION(失), PRED(稳)))"`
   - `unmapped_glyphs`: `["只"]` (`rule2`: `"unmapped_yet_zero_hits_still_unknown"`, tagged `OPEN_LOCUS`)

   Instead of hallucinating a meaning for `"只"` or failing the whole parse, the compiler emits the exact conditional causal structure (`exhaust substrate -> lose stability`) while keeping `"只"` visibly pinned as an unresolved locus.

2. **Windowed situational verification vs. honest undecidability:**
   - Evaluating `"此系统自锁且盲。"` against `ai_self_sealing` (`python3 -B tools/daoli.py zh-judge --situation ai_self_sealing "此系统自锁且盲。" --json`) yields:
     `verdict: "HOLD_WITHIN_WINDOW"`, `reasons: ["sequential_actions_satisfied_within_window"]`, `unmapped_glyphs: []`, and `overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
   - Evaluating `"此系统可维续。"` against `ai_healthy` (`python3 -B tools/daoli.py zh-judge --situation ai_healthy "此系统可维续。" --json`) yields:
     `verdict: "UNDECIDED"`, `reasons: ["unmapped_yet_symbol_preserved_rule2"]`, `unmapped_glyphs: ["维"]`.

   Because the glyph `"维"` is not yet anchored in the compiled vocabulary for `ai_healthy`, the language runtime refuses to rubber-stamp `"healthy"` as true or false: it outputs `UNDECIDED` with the exact missing symbol cited (`P4`, `B5`, `B6`).

3. **Pre-registered empirical falsification baseline (`CGG4` — [`cgg-empirical-falsification/README.md`](../../experiments/cgg-empirical-falsification/README.md)):** Alongside the clean single-clause demos above, the pre-registered `CGG4` real-world stress battery (`F1`) defeated lossless natural-language compilation: **`49/64` (`76.56%`)** real-world clauses required escape hatches beyond direct IR compilation, and blind `claude` + `cx` IR-only back-translation suffered **`14/24` (`58.33%`)** severe semantic distortion (`2.5/5.0` average fidelity), with `CGG_auto_strict` (`0.8833`) also losing on `AgentDojo 320` (`F2`) to `B5c_provenance_only` (`0.9583`). Thus `zh-compile` / `zh-judge` remain bounded diagnostic tools within an open vocabulary rather than lossless natural-language encoders.

## 5. Falsification Criteria, Adoption Pathways, and Explicit Non-Claims

An academic framework earns trust by stating clearly how it could fail and who can build on it without adopting metaphysical baggage.

### 5.1 What Would Falsify Each Claim

- **Falsifying the Kernel-to-Domain Isomorphism:** Demonstrating a finite-capacity physical, alignment, or linguistic model satisfying the stated hypotheses of `B7`–`B28` that escapes `P1`–`P4` (this is impossible without modifying the Lean definitions, because all 28 anchors are machine-checked, so falsification tests whether empirical models actually satisfy those premises).
- **Falsifying Empirical Relevance (`Rule 2`):** Showing that real-world LLM oversight circuits (`ai_self_sealing`), ecological fishery collapse datasets, or black-hole horizon QNEC experiments consistently lack the proxy-fiber blindness or finite-capacity bottleneck captured here.
- **Falsifying Compiler Utility:** Demonstrating on real specification corpora that `OPEN_LOCUS` preservation degrades verification precision or developer auditability compared to total scalar scoring or closed-vocabulary rejection.

### 5.2 Concrete Adoption Pathways Across Research Communities

1. **Programming Languages and Formal Semantics:** Adopt `(Boundary/Carrier, Flow/Capacity, Coupling/Backreaction, Window/OpenLocus)` together with `QuasiDist` (`B21`) and three-valued `HOLD_WITHIN_WINDOW / VIOLATED / UNDECIDED` verdicts as a lightweight static/dynamic type discipline for effectful, partially specified, and resource-bounded DSLs.
2. **AI Safety and Mechanistic Oversight:** Replace unverified reward scalars (`P3`, `B4`) with provenance-cut tracking (`airgap_cut_preserves_external_passthrough`, `B23`) and backedge-taint detection (`B24`–`B25`), auditing evaluator-policy feedback loops before deploying self-refitting training pipelines.
3. **Cognitive Science and Relational World Modeling:** Use natural-language-to-relational-graph compilation (`zh-compile` / `zh-judge`) to represent causal explanations without collapsing asymmetric counterfactual costs onto symmetric embeddings or scalar utilities.

### 5.3 Explicit Epistemic Boundaries (`验 ⊭` and `独 ⊭`)

- **Observational Horizon (`验 ⊭`, `B6`, `B14`, `B19`):** Passing finite prefix checks, numerical suites, or `HOLD_WITHIN_WINDOW` diagnostics never constitutes an unconditional certificate of perpetual safety, completeness, or physical truth.
- **Fact–Value Separation (`独 ⊭`, `B2`):** Proving how finite capacity induces attraction (`B12`), self-sealing (`B25`), or polyphonic stability (`B27`) never logically derives which systems ought to be preserved. Maintaining open futures for biological and artificial agency remains an explicit normative stance—grounded in structure, never smuggled in as a theorem.

## 6. Cross-Domain Audit Ledger and Exact Reproduction

Every formal claim in Sections 1–5 maps onto 8 sealed Lean verification receipts on `main` (exact 12-char SHA-256 prefixes recorded below) and reproduces with standard library tools:

- `becoming/becoming-verification.json` (`c9fa1eadb027`, `619` modules / `28,622` theorems / `40,776` decls) — `B1`–`B6`
- `discrete-causal-spacetime/discrete-causal-spacetime-verification.json` (`0cfd45c085bc`, `296` thms / `661` decls) — `B7`–`B10`
- `gravity-attraction-bridge/gravity-attraction-bridge-verification.json` (`01d6df6ed610`, `49` thms / `22` defs / `3` types) — `B11`–`B14`
- `typeiii-qnec/typeiii-qnec-verification.json` (`7b2460ec8fb2`, `64` thms / `32` defs / `12` types) — `B15`–`B16`
- `wall2-qg-nogo/wall2-qg-nogo-verification.json` (`60b86a9d1dc6`, `27` thms / `12` defs / `9` types) — `B17`–`B19`
- `daoli-grammar/daoli-grammar-verification.json` (`21f0a6ddf0fd`, `481` theorems / `1,144` decls) — `B20`–`B22`
- `alignment-frontiers/alignment-frontiers-verification.json` (`30bcffbc544d`, `81` decls) — `B23`–`B25`
- `harmony-aesthetics/harmony-aesthetics-verification.json` (`201f5ac182e2`, `334` decls) — `B26`–`B28`

### Reproduction Commands

```bash
# Verify every citation anchor (B1-B28), SHA-256 digest, line anchor, and heading parity
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error papers/finite-capacity-information-flow-and-relational-language/verify_citations.py --strict-lines

# Reproduce live relational diagnostic and Chinese semantic compiler outputs
python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed
python3 -B tools/daoli.py zh-compile "若只观表面指标而耗竭底层，则终将失稳。" --json
python3 -B tools/daoli.py zh-judge --situation ai_self_sealing "此系统自锁且盲。" --json
python3 -B tools/daoli.py zh-judge --situation ai_healthy "此系统可维续。" --json
```

## 7. Relationship to Companion Paper A

Companion Paper A ([*Emergent Spacetime as a Mesoscopic Information Window*](../emergent-spacetime-and-gravity-window/paper-en.md)) develops the full physical derivations across `DiscreteCausalSpacetime`, `CFP10B`, `LorentzianSpacetimeGravity`, `CFP11C`, and `CFP14` (`68` theorem anchors `A1`–`A68` and `41/41` boundary trials across 5 numerical laboratories), showing how causal order, conformal metric equivalence, quantum focusing, CLPW clock regularization, nonlinear null cones, and Wall-2 no-go theorems form one mesoscopic information window. This paper (Paper B) extracts the `0`-axiom invariant skeleton (`B1`–`B6`) behind that physical window and proves its exact reuse in `DaoliGrammar` (`B20`–`B22`), `AlignmentFrontiers` (`B23`–`B25`), and `HarmonyAesthetics` (`B26`–`B28`), turning structural gravity insights into an executable relational information-flow language.

## References and Complete Citation Anchor Table (`B1`–`B28`)

| ID | Package / Domain | Axiom Tier | Lean Theorem (`#L`) | Cross-Domain Structural Claim |
|---|---|---|---|---|
| `B1` | `becoming` | `[]` (`0` ax) | [`agree_refutes_closed_cert`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L133) | P1: Closed quotient certificates collapse when distinct worlds share one fiber (0 axioms) |
| `B2` | `becoming` | `[]` (`0` ax) | [`cannot_entail`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L392) | Boundary 2: Parameter-independent dynamics never entail an evaluative target (0 axioms) |
| `B3` | `becoming` | `[]` (`0` ax) | [`cyclic_pair_dissipative_invariant`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean#L495) | P2: Cyclic coupled dissipative steps preserve joint sublevel viability (0 axioms) |
| `B4` | `becoming` | `[]` (`0` ax) | [`total_refutes_crossed_relations`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean#L385) | P3: Crossed survival contexts refute any uniform total scalar order (0 axioms) |
| `B5` | `becoming` | `[]` (`0` ax) | [`gap_unsaid`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean#L44) | P4: Every total self-referential readout leaves an unsaid diagonal gap (0 axioms) |
| `B6` | `becoming` | `[]` (`0` ax) | [`sound_prefix_monitor_passes_bad`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FinitePrefixFirewall.lean#L63) | Boundary 1: Passing finite observation prefixes never certify eternal safety (0 axioms) |
| `B7` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`order_alone_misses_conformal_volume`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L621) | Physics P1: Causal order alone collapses conformal-volume fibers (0 axioms) |
| `B8` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`weak_equivalence_principle_from_carrier_blindness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L726) | Physics P1/P2: Carrier-blindness induces universal free-fall equivalence (0 axioms) |
| `B9` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`local_flatness_vs_global_tidal_deviation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L1007) | Physics P1/P3: Single-worldline flatness blinds curvature; paired geodesics reveal tidal deviation (0 axioms) |
| `B10` | `DiscreteCausalSpacetime` | `[]` (`0` ax) | [`spacelike_cannot_influence`](../../experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean#L1089) | Physics P3: Spacelike separation enforces no causal path and local update commutation (0 axioms) |
| `B11` | `CFP10B` | `Std 3` | [`tripartite_ssa_from_umegaki_dpi`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L140) | Physics P2: Quantum data processing (UmegakiDPI) entails tripartite strong subadditivity |
| `B12` | `CFP10B` | `Std 3` | [`dpi_qnec_forces_null_focusing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L471) | Physics P2: Finite positive boundary capacity eta_S > 0 + QNEC force attractive focusing |
| `B13` | `CFP10B` | `Std 3` | [`infinite_entropy_capacity_decouples_gravity`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/QuantumFocusingAndQNEC.lean#L514) | Physics P2 sharpness: Infinite boundary capacity eta_S -> infinity drives G -> 0 (gravity vanishes) |
| `B14` | `CFP10B` | `Std 3` | [`finite_radial_window_cannot_certify_inverse_square`](../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge.lean#L237) | Physics Boundary 1: Finite-window 1/r^2 agreement never certifies eternal force law |
| `B15` | `CFP11C` | `Std 3` | [`araki_qnec_finite_while_vn_diverges`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L186) | Physics P4: Araki relative-entropy QNEC stays finite while slice vN entropy diverges |
| `B16` | `CFP11C` | `Std 3` | [`clpw_crossed_product_qnec_to_qfc`](../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC/ArakiQNECAndCLPWBridge.lean#L258) | Physics P4: Internal observer clock (CLPW) restores finite generalized entropy QFC |
| `B17` | `CFP14` | `Std 3` | [`gauss_law_forbids_strict_spacelike_microcausality`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/GravitationalDressingMicrocausalityNoGo.lean#L48) | Physics P2: Gravitational Gauss backreaction forbids strict background/interior isolation |
| `B18` | `CFP14` | `[]` (`0` ax) | [`crossed_branch_geometries_refute_scalar_area_order`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo/AreaExpansionUncertaintyNoGo.lean#L219) | Physics P3: Superposed causal orders invoke total_refutes_crossed_relations (0 axioms) |
| `B19` | `CFP14` | `Std 3` | [`wall2_nogo_cannot_refute_nonperturbative_qg_law`](../../experiments/integrated-correction/general-framework/generative-basis/lean/wall2-qg-nogo/Wall2QuantumGravityNoGo.lean#L172) | Physics Boundary: Invalidating flat idealizations never refutes replacement non-perturbative laws |
| `B20` | `DaoliGrammar` | `[]` (`0` ax) | [`valueBase_is_kernel_orderedScale`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean#L53) | Language/Grammar P2: `rfl` definitional type-alias unification (`⟨rfl, rfl⟩`) identifying `ValueBase` with `OrderedScale` (0 axioms) |
| `B21` | `DaoliGrammar` | `[]` (`0` ax) | [`quasiMetric_is_kernel_quasiDist`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean#L60) | Language/Grammar P2: `rfl` definitional type-alias unification (`⟨rfl, rfl⟩`) identifying `VQuasiDist`/`QuasiMetricFiber` with `QuasiDist` (0 axioms) |
| `B22` | `DaoliGrammar` | `[]` (`0` ax) | [`unified_substrate_synthesis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean#L68) | Language/Grammar: Unified 0-axiom relational substrate synthesis carrying non-trivial operational witnesses (`gf2Field`, `pairCode_inj`, firewall witness) |
| `B23` | `AlignmentFrontiers` | `[]` (`0` ax) | [`airgap_cut_preserves_external_passthrough`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/WriteGraphAndCausalCommit.lean#L110) | Oversight P1/P2: Air-gap provenance cut preserves external signal passthrough (0 axioms) |
| `B24` | `AlignmentFrontiers` | `[]` (`0` ax) | [`unprotected_backedge_taints_judge`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/WriteGraphAndCausalCommit.lean#L84) | Oversight P1/P2: Unprotected write-backedge taints the evaluator (0 axioms) |
| `B25` | `AlignmentFrontiers` | `[]` (`0` ax) | [`no_cut_implies_self_refit_closure_wall`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/WriteGraphAndCausalCommit.lean#L125) | Oversight P1/P2: Absent provenance cut, self-refit locks closure wall (0 axioms) |
| `B26` | `HarmonyAesthetics` | `Std 3` | [`equal_temperament_attains_minimax`](../../experiments/integrated-correction/general-framework/generative-basis/lean/harmony-aesthetics/HarmonyAesthetics/HarmonyPhaseTransitions.lean#L67) | Aesthetics/Polyphony P3: Non-scalar comma frustration resolves via minimax balance |
| `B27` | `HarmonyAesthetics` | `Std 3` | [`polyphonic_dissipative_small_gain_viability`](../../experiments/integrated-correction/general-framework/generative-basis/lean/harmony-aesthetics/HarmonyAesthetics/HarmonyPhaseTransitions.lean#L121) | Aesthetics/Polyphony P2: Small-gain dissipative loop sustains polyphonic coexistence |
| `B28` | `HarmonyAesthetics` | `Std 3` | [`harmony_aesthetics_l2_master_theorem`](../../experiments/integrated-correction/general-framework/generative-basis/lean/harmony-aesthetics/HarmonyAesthetics/EntrainmentAndCraftPhase.lean#L129) | Aesthetics/Polyphony: L2 unified harmony-aesthetics viability synthesis |
