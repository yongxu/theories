# Formal Mathematical Kernel

<a id="formal-mathematical-kernel-minimal-dual-core--constructive-synthesis"></a>

[中文](KERNEL.zh.md) · [Home](../README.md) · **Formal Kernel** · Living Lenses (`archive/v1-final:theories/becoming/LIVING-LENSES.md`) · Kernel Module Index (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`) · Alignment Foundation (`archive/v1-final:theories/becoming/ALIGNMENT-FOUNDATION.md`) · 1-Hour Audit (`archive/v1-final:theories/becoming/topics/HUMAN-AUDIT-GUIDE.md`) · [Tests](../empirical/TESTS.md)

*Four-Pillar Warp edition (7 December 2026; ~15–20 min; aligned with Living Lenses (`archive/v1-final:theories/becoming/LIVING-LENSES.md`)). Every full theorem table and per-file module ledger lives in generated KERNEL-INDEX.md (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`) and verbatim archived KERNEL-2026-12-07.md (`archive/v1-final:theories/becoming/history/KERNEL-2026-12-07.md`).*

> **What survives a step, what breaks when summaries erase differences, and how fast must a warning arrive to still change what happens?**

Assume two steps are composed in sequence, or viewed across a coarse-grained window. If neither step amplifies the distance between two inputs, their composition cannot amplify it either—requiring only transitivity of `≤`. On finite classical distributions and finite-dimensional quantum channels, normalization and positivity yield total-variation and trace-distance contraction (`Kernel.Enriched`, `OperationalSpace.Base` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean`)). Likewise, when every micro-path projects and every quotient path lifts from every representative, open-future reachability (`AG EF`) agrees identically across scales.

| Mathematical Layer | Entry / Package | Axiom Tier | Mathematical Role (Live counts in KERNEL-INDEX (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`)) |
|---|---|---|---|
| **Relational Core** (`素核`) | `Becoming.Kernel.*` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean`) | **`0` axioms** (`Init` only) | Modal closure & `Gfp`, dissipative balance, fiber split, `not_entails`, diagonalization, finite counting |
| **Operational Core** (`算核`) | `OperationalSpace` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean`) | Standard `3` axioms (`Mathlib`) | Matrix-free base-norm contraction, `SimplexBase`, Willems small gain, dual cones, quantum no-broadcasting |
| **Constructive Methods** (`构策`) | `ConstructiveSynthesis` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean`) | Pillar 3 **`0` ax**; rest std `3` ax | Orthogonal constructive dual across `P1`–`P4`: partial-obs synthesis, arbiter-free `APS`, `AG EF` clocks, `Ville` & `Wald–Chernoff` bounds |

---

<a id="the-kernel-as-laws-with-their-cases"></a>
<a id="1-minimal-dual-core-architecture"></a>
## 1. One Root Tension, Four Irreducible Pillars, and Orthogonal Constructive Dual

Everything in the core unfolds from **one root tension (`一动`)**: **finite boundary formation** (*things, classes, observers, summaries*) ↔ **unbounded relational web** (*flow, external sustainers, unmodeled bearers*). Every domain enters the core only where multiple regions invoke its interface without it collapsing into a special case of another law; domain toolboxes sit on the open situational weft (LIVING-LENSES.md (`archive/v1-final:theories/becoming/LIVING-LENSES.md`)), while the mathematical warp condenses into **Four Orthogonal Pillars (`P1`–`P4`)** crossed by an **Orthogonal Constructive Dual (`ConstructiveSynthesis`)** (all module fan-ins and backlog diagnostics are auto-computed in KERNEL-INDEX.md (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`)):

<a id="11-core-kernel-i--10-atom-0-axiom-relational--combinatorial-base-becomingkernel"></a>
<a id="quotient-blindness"></a>
1. **Pillar 1 (`P1`) · Observation & Closure (`观与盲` — `Becoming.Kernel.Modal`, `Becoming.Soundness`, `Becoming.ClosedCapture`, `Becoming.RuleCapture`):**
   A summary `q` cannot separate inputs whose quotient images coincide (`merged_reads_alike`, routed uniformly through `respecting_reads_alike`). Quotient transition functionality holds iff step pairs preserve `q`-equivalence (`quotRel_functional_iff`, `GrammarLaws.«像定后当且仅当同行»`), and a section-backed reduced law `Q → A → Q` exists **if and only if** `next` preserves `q`-fibers (`realized_quotient_exists_iff`, `Laws.ProjectedLaws.reduced_law_exists_iff`). Any pair `x ∼ y` with `P x ∧ ¬ P y` refutes both soundness and completeness for every `R`-closed certificate (`agree_refutes_closed_cert`), and with tradeoff `room`, every optimum of an order rising with what couples in leaves each uncoupled condition as low as any eligible outcome leaves it (`Optimum`). Evaluated on time-prefix fibers (`FinitePrefixFirewall`) and stance-parameter fibers (`ParamIndep.cannot_entail`), this same `Closed.cannot_entail` geometry yields Section 2's dual non-entailments (`验 ⊭` and `独 ⊭`). Under three explicit conditions—choice does not lower the favored share, non-lower shares do not weaken rule-resetting, and non-weaker rules keep favoring the same share—a self-resetting rule enters a closed invariant (`turn_locked`) and stays locked step after step regardless of how large uncoupled losses grow (`locked_stays`), broken only by noise or open external channels (`02-MAP.md#which-locks-noise-leaves`).

<a id="dissipative-open"></a>
<a id="12-core-kernel-ii--operational-base-norm-space--unified-periodic-table-operationalspace"></a>
2. **Pillar 2 (`P2`) · Persistence & Dissipation (`存与耗` — `Becoming.Kernel.Modal`, `Becoming.Viability`, `Becoming.Kernel.PredicateIteration`, `Becoming.Kernel.DissipativeOpen`, `Becoming.Continuation`, `Becoming.Amounts`, `Becoming.Kernel.FiniteCounting`, `OperationalSpace`, `ProbabilityCore`):**
   $$\mathrm{Box}_R(P)(x) \equiv \forall y,\, R(x,y) \to P(y), \qquad \mathrm{Gfp}(F)(x) \equiv \exists K,\, K \subseteq F(K) \wedge K(x).$$
   Every predicate closed under step relation `R` holds throughout reach (`closed_iff_postFixed`). Guarded Knaster–Tarski `Gfp` identifies the greatest safe region (`gfp_step_viability`, routed via `Kernel.Modal.gfp_step_viability_iff_cert`), unifying invariant viability kernels, controlled safety (`ObservedControl`), and finite iterative certificates (`PredicateIteration.iter_largest`, `Iteration.iter_iff_stages`) without assuming finite state spaces. Dual least fixed points `Lfp (Box R)` establish undecidable global non-recurrence (`lfp_box_nonrecurrent`, `lfp_box_closure_nonrecurrent`, backing `Amounts.rests`), and dual-carrier level inductions factor uniformly through `Frame.runs_related` + `Flow.levelRun`. Over any cancellative preordered monoid (`OrderedScale`, requiring no subtraction or negative numbers; `Amounts.toOrderedScale` folded directly onto `Kernel.DissipativeOpen`), component steps satisfying `storage x' + supply ≤ storage x + draw` preserve sublevel sets when `draw ≤ supply` (`neutral_pair_invariant`), telescope over arbitrary intervals (`nat_stretch_balance` via `stretch_paired_le`, `OrderedScale.sum_le`), certify finite budget exhaustion via `orderedScale_times_lfp` (`Amounts.falls_end`), and close across cyclic feedback networks (`cyclic_pair_dissipative_invariant`); when multiple takers draw while stock still meets threshold `m` at a net deficit, every taker gated on `m` exhausts within `T + n` steps (`Flow.family_deficit_while_met_ends`). Directed quasi-metrics (`QuasiDist`), non-expansive contraction (`IsScaleDPI`), and relaxed `VSimulation` carry viability bounds across chains, products, and nested trees via one tree induction (`SealTree.gain_le`), while in `OperationalSpace` (`DPIAsDissipation`, `OperationalSpace.Base`), positive normalized linear maps contract base-norm distance on classical simplexes (TV) and finite-dimensional quantum channels (trace distance), equivalent to zero-supply pair dissipativity and connecting to KL/Donsker–Varadhan (`ProbabilityCore`) and Willems small gain. Promoted turnaround deadlines in `Kernel.FiniteCounting` (`CutAt`, `NoReturnAt`, `reserve_margin_viable_iff`, `late_margin_breach`) pin down when late action can still prevent collapse. *(Deadlock-free progress is enforced orthogonally by `PartialObs.AdmissibleAct`.)*

<a id="13-composition-across-scales"></a>
3. **Pillar 3 (`P3`) · Gluing & Anti-Scalarity (`合与阻` — `Becoming.Kernel.Enriched`, `Becoming.Kernel.FiniteCounting`, `Becoming.LinearGluing`, `CrossScaleUnification`, `MultiObserverNoGo`):**
   In `Becoming.Kernel.Enriched`, four-line `total_refutes_crossed_relations` forbids reducing crossed survival contexts to any uniform total scalar order (grounding *`和而不流`*: distinct contexts cannot be flattened without loss), while `BoundedRankChain.stabilizes_within_slack` bounds monotone rank stabilization steps. Constructive pigeonhole, fuel-bounded Euclid/Bézout theorems (`no_two_three_collision`, `coprime_phase_hits_overlap_from`, `FiniteCycles.hasPredecessors_iff_reached_from_cycle` in `Kernel.FiniteCounting`), linear/parity gluing obstructions (`LinearGluing`), multi-observer no-go bounds (`MultiObserverNoGo`), and cross-scale window-order lifting (`CrossScaleUnification`) isolate exactly where locally healthy components collide or fail to glue globally.

4. **Pillar 4 (`P4`) · Diagonalization & Unbounded Unfolding (`展与开` — `Becoming.Kernel.Diagonal`, `Becoming.OpenOntology`):**
   Cartesian diagonalization (`gap_unsaid`, `claims_incomplete`) proves that every internal total readout across an unfolding family leaves a diagonal blind spot; its constructive iteration (`Unfolds`, bridged to `GrammarLaws.«延»`) generates ever-new distinctions without closing (`OPEN_LOCUS`), forcing finite vocabularies and static maps to remain open to external residuals and scale/dimension lift.

<a id="2-dual-core-module-reference"></a>
5. **Orthogonal Constructive Dual (`构策面` — `ConstructiveSynthesis`, Seven Constructive Pillars):**
   Rather than an 8th separate law, constructive methods cut orthogonally across `P1`–`P4`, turning invariants into executable strategy: (1) finite `PartialObsSynthesis` (including `PartialObs.AdmissibleAct`), (2) arbiter-free `APS` folk equilibria, (3) `0`-axiom `AG EF` reflective clocks & switching (`SeamLoop`), (4) continuous anytime `Ville` martingales, (5) `Hoeffding–Azuma` tail bounds, (6) `Wald–Chernoff` sequential sample limits, and (7) non-stationary `SGD` tracking with explicit forget-vs-window trade-offs.

---

## 2. Two Proved Non-Entailments (`⊭`)

<a id="param-indep-not-entails"></a>
Mathematically, both non-entailments are specializations of **`P1`'s `Closed.cannot_entail`** (on time-prefix vs. stance-parameter fibers); epistemically and normatively, they stand as the highest boundary gates beside the dynamics:

1. **Model–World Boundary (`验 ⊭`, `FinitePrefixFirewall`, Rule 2):** Passing finite prefixes never proves eternal satisfaction in reality; sound monitors only refute observed violations or remain `UNDECIDED`. Applying a theorem to real systems is an empirical hypothesis, never automatic.
2. **Is–Ought Boundary (`独 ⊭`, `ParamIndep.cannot_entail`):** Any satisfiable dynamics law invariant under an evaluative parameter—paired with a counter-parameter where a target fails on the same dynamics—never entails that norm (`ParamIndep.not_entails`). Normative orientation (`生生`, [`THEWAY.md`](../THEWAY.md)) stands openly beside dynamics with zero `lean_anchors`.

---

## 3. Four Sharp Counterexamples & Real Failure Walls

1. **Unmonitored Room Drain (`Optimum` / Two Lakes):** Equal 60-ton fish stocks and 50-ton quotas yield identical boat reports, yet Lake A's mussel bed survives while Lake B's dies at `< 70` tons (`tools/daoli.py diagnose ecological_fishery_mussel_bed`).
2. **Un-gated Flow Rebound (`WhatLasts.renewed_without_gating`):** A replenisher that does not itself require the threshold condition can return a flow to threshold every even step, proving the gating hypothesis in `DrawGate` is sharp and non-removable.
3. **Dual-Clock 6-Unit Witness (`SeamLoop.sharedFacadePlant`):** On a 6-unit stock draining 2/step with floor 1, the reserve-reading monitor switches safely at step 1 while every sound surface-only monitor collapses blindly to 0 at step 3 (SeamLoop.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean`)).
4. **Empirical Neural & Real-LLM Walls (`WE1-PNG` & `EX2–EX9`):** Guarded alignment prevents capture (`0/30` vs `30/30` in `WE1-PNG`; `AirGapCut` + Ville holds `1.0` vs self-rewarding LoRA collapse in `EX2`), yet `10`-step action lag and `96%` probe aliasing defeat the neural guard `30/30`, and `EX3`/`EX5` expose the **non-linear semantic sandbagging wall** (`EX5` linear gap `0.1292` fails to contain non-linear evasion) — kept openly in [`TESTS.md`](../empirical/TESTS.md).

---

## 4. From Formal Core to Runnable Guard & Full Indexes

- **Executable Runtime & Chinese Compiler:** Deterministic checkers compiled from zero-import `wasm32` (`daoli-kernel` v1.1 `0`-axiom checker, `daoli-smt`, `daoli-cgg` `Op 14`/`Op 15` 4-fate parser preserving `OPEN_LOCUS` unknowns) power tools/daoli.py (`archive/v1-final:tools/daoli.py`) and ALIGNMENT-FOUNDATION.md (`archive/v1-final:theories/becoming/ALIGNMENT-FOUNDATION.md`).
- **Quick CLI check:** `python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed`
- **Full Ledger & History:**
  - Four-Pillar Warp & Open Situational Weft (`139` extended domains classified by actual imports): **LIVING-LENSES.md (`archive/v1-final:theories/becoming/LIVING-LENSES.md`)**
  - All `Becoming.*` logical layers, hub fan-in counts, and refactoring backlog: **KERNEL-INDEX.md (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`)**
  - Tiered 825 results register (792 checked): **RESULTS.md (`archive/v1-final:RESULTS.md`)** · Theory Graph: **THEORY-GRAPH.md (`archive/v1-final:theories/becoming/results/THEORY-GRAPH.md`)**
  - Verbatim full Nov/Dec 2026 catalog preserved for provenance: **history/KERNEL-2026-12-07.md (`archive/v1-final:theories/becoming/history/KERNEL-2026-12-07.md`)**
