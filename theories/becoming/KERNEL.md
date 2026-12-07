# Formal Mathematical Kernel

<a id="formal-mathematical-kernel-minimal-dual-core--constructive-synthesis"></a>

[中文](KERNEL.zh.md) · [Home](../../README.md) · **Formal Kernel** · [Kernel Module Index](results/KERNEL-INDEX.md) · [Alignment Foundation](ALIGNMENT-FOUNDATION.md) · [1-Hour Audit](topics/HUMAN-AUDIT-GUIDE.md) · [Tests](../../TESTS.md)

*Slimmed Mother-Structure edition (7 December 2026; ~15–20 min). Every full theorem table and per-file module ledger lives in generated [KERNEL-INDEX.md](results/KERNEL-INDEX.md) and verbatim archived [KERNEL-2026-12-07.md](history/KERNEL-2026-12-07.md).*

> **What survives a step, what breaks when summaries erase differences, and how fast must a warning arrive to still change what happens?**

Assume two steps are composed in sequence, or viewed across a coarse-grained window. If neither step amplifies the distance between two inputs, their composition cannot amplify it either—requiring only transitivity of `≤`. On finite classical distributions and finite-dimensional quantum channels, normalization and positivity yield total-variation and trace-distance contraction (`Kernel.Enriched`, [`OperationalSpace.Base`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean)). Likewise, when every micro-path projects and every quotient path lifts from every representative, open-future reachability (`AG EF`) agrees identically across scales.

| Mathematical Layer | Entry / Package | Axiom Tier | Mathematical Role (Live counts in [KERNEL-INDEX](results/KERNEL-INDEX.md)) |
|---|---|---|---|
| **Relational Core** (`素核`) | [`Becoming.Kernel.*`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean) | **`0` axioms** (`Init` only) | Modal closure & `Gfp`, dissipative balance, fiber split, `not_entails`, diagonalization, finite counting |
| **Operational Core** (`算核`) | [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean) | Standard `3` axioms (`Mathlib`) | Matrix-free base-norm contraction, `SimplexBase`, Willems small gain, dual cones, quantum no-broadcasting |
| **Constructive Methods** (`构策`) | [`ConstructiveSynthesis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean) | Pillar 3 **`0` ax**; rest std `3` ax | Partial-observation synthesis, arbiter-free APS games, `AG EF` clocks, Ville & Wald–Chernoff bounds |

---

<a id="the-kernel-as-laws-with-their-cases"></a>
<a id="1-minimal-dual-core-architecture"></a>
## 1. Seven Core Mother Structures

A law enters the core only when multiple areas invoke its interface without it collapsing into a special case of another law. Rather than listing every downstream corollary here, these seven mother structures capture the reusable mechanisms (all module fan-ins and backlog diagnostics are auto-computed in [KERNEL-INDEX.md](results/KERNEL-INDEX.md)):

<a id="11-core-kernel-i--10-atom-0-axiom-relational--combinatorial-base-becomingkernel"></a>
<a id="quotient-blindness"></a>
1. **Closure, Viability & Largest Kept Region (`Becoming.Kernel.Modal`, `Becoming.Viability`, `Becoming.Kernel.PredicateIteration`):**
   $$\mathrm{Box}_R(P)(x) \equiv \forall y,\, R(x,y) \to P(y), \qquad \mathrm{Gfp}(F)(x) \equiv \exists K,\, K \subseteq F(K) \wedge K(x).$$
   Every predicate closed under step relation `R` holds throughout reach (`closed_iff_postFixed`). Guarded Knaster–Tarski `Gfp` identifies the greatest safe region (`gfp_step_viability`, routed via `Kernel.Modal.gfp_step_viability_iff_cert`), unifying invariant viability kernels, controlled safety (`ObservedControl`), and finite iterative certificates (`PredicateIteration.iter_largest`, `Iteration.iter_iff_stages`) without assuming finite state spaces. Dual least fixed points `Lfp (Box R)` establish undecidable global non-recurrence (`lfp_box_nonrecurrent`, `lfp_box_closure_nonrecurrent`, backing `Amounts.rests`), and dual-carrier level inductions factor uniformly through `Frame.runs_related` + `Flow.levelRun`. *(Deadlock-free progress is enforced separately by `PartialObs.AdmissibleAct`.)*

<a id="dissipative-open"></a>
2. **Dissipative Conservation & Family Drawdown (`Becoming.Kernel.DissipativeOpen`, `Becoming.Continuation`, `Becoming.Amounts`):**
   Over any cancellative preordered monoid (`OrderedScale`, requiring no subtraction or negative numbers; `Amounts.toOrderedScale` folded directly onto `Kernel.DissipativeOpen`), component steps satisfying `storage x' + supply ≤ storage x + draw` preserve sublevel sets when `draw ≤ supply` (`neutral_pair_invariant`), telescope over arbitrary intervals (`nat_stretch_balance` via `stretch_paired_le`, `OrderedScale.sum_le`), certify finite budget exhaustion via `orderedScale_times_lfp` (`Amounts.falls_end`), and close across cyclic feedback networks (`cyclic_pair_dissipative_invariant`). When multiple takers draw while stock still meets threshold `m` at a net deficit, every taker gated on `m` exhausts within `T + n` steps (`Flow.family_deficit_while_met_ends`).

3. **Quotient Blindness & Fiber Split (`Becoming.Kernel.Modal`, `Becoming.Soundness`):**
   A summary `q` cannot separate inputs whose quotient images coincide (`merged_reads_alike`, routed uniformly through `respecting_reads_alike`). Quotient transition functionality holds iff step pairs preserve `q`-equivalence (`quotRel_functional_iff`, `GrammarLaws.«像定后当且仅当同行»`), and a section-backed reduced law `Q → A → Q` exists **if and only if** `next` preserves `q`-fibers (`realized_quotient_exists_iff`, `Laws.ProjectedLaws.reduced_law_exists_iff`). Any pair `x ∼ y` with `P x ∧ ¬ P y` refutes both soundness and completeness for every `R`-closed certificate (`agree_refutes_closed_cert`), and with tradeoff `room`, an optimizer rising along visible signals drives every uncoupled condition down to its floor (`Optimum`).

4. **Self-Sealing Capture (`Becoming.ClosedCapture`, `Becoming.RuleCapture`):**
   Under three explicit conditions—choice does not lower the favored share, non-lower shares do not weaken rule-resetting, and non-weaker rules keep favoring the same share—a self-resetting rule enters a closed invariant (`turn_locked`) and stays locked step after step regardless of how large uncoupled losses grow (`locked_stays`). Noise and open external channels can break this lock (`02-MAP.md#which-locks-noise-leaves`).

<a id="12-core-kernel-ii--operational-base-norm-space--unified-periodic-table-operationalspace"></a>
<a id="13-composition-across-scales"></a>
5. **Enriched DPI, Operational Base-Norm Space & Cross-Scale Composition (`Becoming.Kernel.Enriched`, `OperationalSpace`, `CrossScaleUnification`):**
   Directed quasi-metrics (`QuasiDist`), non-expansive contraction (`IsScaleDPI`), and relaxed `VSimulation` carry viability bounds across chains, products, and nested trees via one tree induction (`SealTree.gain_le`). In `OperationalSpace`, positive normalized linear maps contract base-norm distance on classical simplexes (TV) and finite-dimensional quantum channels (trace distance), connecting to KL/Donsker–Varadhan (`ProbabilityCore`), Willems small gain, and multi-observer no-go bounds (`MultiObserverNoGo`). In `Enriched`, four-line `total_refutes_crossed_relations` forbids uniform total survival across crossed contexts, while `BoundedRankChain.stabilizes_within_slack` bounds rank stabilization steps.

6. **Diagonalization, Unfolding & Finite Counting (`Becoming.Kernel.Diagonal`, `Becoming.Kernel.FiniteCounting`):**
   Cartesian diagonalization (`gap_unsaid`, `claims_incomplete`) formalizes self-referential incompleteness across a family; its constructive sequence (`Unfolds`, bridged to `GrammarLaws.«延»`) generates ever-new gaps without closing. Constructive pigeonhole, fuel-bounded Euclid/Bézout theorems (`no_two_three_collision`, `coprime_phase_hits_overlap_from`, `FiniteCycles.hasPredecessors_iff_reached_from_cycle`), and promoted turnaround deadlines (`CutAt`, `NoReturnAt`, `reserve_margin_viable_iff`, `late_margin_breach` in `Kernel.FiniteCounting`) govern finite recurrence, periodic conflicts, and deadline turnarounds—all with `[]` axioms.

<a id="2-dual-core-module-reference"></a>
7. **Seven Constructive Synthesis Pillars (`ConstructiveSynthesis`):**
   Bridges model laws to executable strategy: (1) finite `PartialObsSynthesis`, (2) arbiter-free `APS` folk equilibria, (3) `0`-axiom `AG EF` reflective clocks & switching (`SeamLoop`), (4) continuous anytime `Ville` martingales, (5) `Hoeffding–Azuma` tail bounds, (6) `Wald–Chernoff` sequential sample limits, and (7) non-stationary `SGD` tracking with explicit forget-vs-window trade-offs.

---

## 2. Two Proved Non-Entailments (`⊭`)

<a id="param-indep-not-entails"></a>
1. **Model–World Boundary (`验 ⊭`, `FinitePrefixFirewall`, Rule 2):** Passing finite prefixes never proves eternal satisfaction in reality; sound monitors only refute observed violations or remain `UNDECIDED`. Applying a theorem to real systems is an empirical hypothesis, never automatic.
2. **Is–Ought Boundary (`独 ⊭`, `ParamIndep.cannot_entail`):** Any satisfiable dynamics law invariant under an evaluative parameter—paired with a counter-parameter where a target fails on the same dynamics—never entails that norm (`ParamIndep.not_entails`). Normative orientation (`生生`, [`THEWAY.md`](../../THEWAY.md)) stands openly beside dynamics with zero `lean_anchors`.

---

## 3. Four Sharp Counterexamples & Real Failure Walls

1. **Unmonitored Room Drain (`Optimum` / Two Lakes):** Equal 60-ton fish stocks and 50-ton quotas yield identical boat reports, yet Lake A's mussel bed survives while Lake B's dies at `< 70` tons (`tools/daoli.py diagnose ecological_fishery_mussel_bed`).
2. **Un-gated Flow Rebound (`WhatLasts.renewed_without_gating`):** A replenisher that does not itself require the threshold condition can return a flow to threshold every even step, proving the gating hypothesis in `DrawGate` is sharp and non-removable.
3. **Dual-Clock 6-Unit Witness (`SeamLoop.sharedFacadePlant`):** On a 6-unit stock draining 2/step with floor 1, the reserve-reading monitor switches safely at step 1 while every sound surface-only monitor collapses blindly to 0 at step 3 ([SeamLoop.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L830-L888)).
4. **Empirical Neural & Real-LLM Walls (`WE1-PNG` & `EX2–EX9`):** Guarded alignment prevents capture (`0/30` vs `30/30` in `WE1-PNG`; `AirGapCut` + Ville holds `1.0` vs self-rewarding LoRA collapse in `EX2`), yet `10`-step action lag and `96%` probe aliasing defeat the neural guard `30/30`, and `EX3`/`EX5` expose the **non-linear semantic sandbagging wall** (`EX5` linear gap `0.1292` fails to contain non-linear evasion) — kept openly in [`TESTS.md`](../../TESTS.md).

---

## 4. From Formal Core to Runnable Guard & Full Indexes

- **Executable Runtime & Chinese Compiler:** Deterministic checkers compiled from zero-import `wasm32` (`daoli-kernel` v1.1 `0`-axiom checker, `daoli-smt`, `daoli-cgg` `Op 14`/`Op 15` 4-fate parser preserving `OPEN_LOCUS` unknowns) power [tools/daoli.py](../../tools/daoli.py) and [ALIGNMENT-FOUNDATION.md](ALIGNMENT-FOUNDATION.md).
- **Quick CLI check:** `python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed`
- **Full Ledger & History:**
  - All `Becoming.*` logical layers, hub fan-in counts, and refactoring backlog: **[KERNEL-INDEX.md](results/KERNEL-INDEX.md)**
  - Tiered 798 results register: **[RESULTS.md](../../RESULTS.md)** · Theory Graph: **[THEORY-GRAPH.md](results/THEORY-GRAPH.md)**
  - Verbatim full Nov/Dec 2026 catalog preserved for provenance: **[history/KERNEL-2026-12-07.md](history/KERNEL-2026-12-07.md)**
