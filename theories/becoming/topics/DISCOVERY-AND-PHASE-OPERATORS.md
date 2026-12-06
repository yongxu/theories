# Discovery Loop & Phase-Arrow Operators: Route A (`疑 · 试 · 竟 · 虽/却`), Route B (`未 · 待 · 渐 · 顿 · 兆 · 迹`), and Coupled Synthesis (`Pillar II` · `Row LD2`)

[Home](../../../README.md) · [中文](DISCOVERY-AND-PHASE-OPERATORS.zh.md) · [Endogenous Modeling & Language `WM1–WM2`](ENDOGENOUS-MODELING-AND-LANGUAGE.md) · [Canonical Map `CANONICAL-MAP`](CANONICAL-MAP.md) · [Formal Kernel `KERNEL`](../KERNEL.md) · [Daoli Wen Full Map `DAOLI-WEN`](../daoli/DAOLI-WEN-FULL-MAP.md) · [`THEWAY`](../../../THEWAY.md)

*7 December 2026 (Row `LD2`, anchored to [Ren's 7 December directive on Route A & Route B](../../../sources/15-codex-theory-conversations/2026-12-07-ld2-discovery-and-phase-operators.md)). Every claim distinguishes formal proof (`理 ⊢`), empirical scope (`用 ▷`), finite-log non-certification (`验 ⊭`), and is–ought separation (`独 ⊭`).*

> **Core Engineering Finding:**
> Extending beyond Row `LD1` (`如`), auditing the highest-tension unmapped Chinese operator clusters in `daoli-glyph-dag.json` and `DaoliGrammar` yields two missing kinetic halves: **Route A as the discovery/revision loop** (`疑 · 试 · 竟 · 虽/却`) and **Route B as the non-stationary phase-arrow kinematics** (`未 · 待 · 渐 · 顿 · 兆 · 迹`). Coupling them in `CoupledEngine` uncovers structural dualities invisible to either route alone.

---

## 1. Package Overview: `DiscoveryAndPhaseOperators` (`0`-Axiom `Init` · `48` Theorems)

Root barrel: [`DiscoveryAndPhaseOperators.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/discovery-and-phase-operators/DiscoveryAndPhaseOperators.lean) (`4` modules / `48` theorems / `33` defs / `12` types / `93` authored declarations / `341` kernel constants, strictly `allowed_axioms: []`, `import Init` + `Becoming.Kernel.*`).

| Module | Core Operators & Theorems (`理 ⊢`) | Walls & Non-Entailments (`验 ⊭` / `独 ⊭`) | Lean File |
|---|---|---|---|
| **Route A `DiscoveryLoop`** | 1. **`疑` (`Doubtful`, `SettledSafe`)**: proves suspended doubt is a genuine fiber split distinct from negation (`doubt_is_not_negation`) while `SettledSafe` preserves closure & soundness (`suspension_preserves_settled_safety`).<br>2. **`试` (`informativeProbeStep`)**: resolves ambiguity within headroom while keeping `2 ≤ reserve` forever (`bounded_probe_resolves_doubt_within_headroom`).<br>3. **`虽/却` & `竟` (`DefeasibleRule`, `refineDefeasibleBySurprise`)**: separates concessive overrides from monotonic implication (`monotonic_implication_breaks_under_exception`, `concessive_override_consistent_and_separates`), refines exceptions cleanly (`surprise_triggers_rule_refinement`), and stabilizes within rank (`discovery_cycle_stabilizes_within_rank`). | 1. Premature binary closure wall (`premature_closure_refutes_sound_cert`).<br>2. Probe headroom & blind drain walls (`probe_headroom_wall`, `uninformative_probe_drains_without_resolving`).<br>3. Diagonal self-oracle obstruction (`discovery_self_oracle_diagonal_obstruction`).<br>4. `验 ⊭` (`finite_trials_never_certify_no_surprise`) & `独 ⊭` (`discovery_dynamics_not_entails_normative`). | [`DiscoveryLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/discovery-and-phase-operators/DiscoveryAndPhaseOperators/DiscoveryLoop.lean) |
| **Route B `PhaseArrow`** | 1. **`未` (`NotYetAt`) & `待` (`waitStep`)**: proves temporal `未 ≠ 永无` (`notYet_strictly_weaker_than_never`) and gated wait survival before depletion (`gated_wait_succeeds_before_depletion`).<br>2. **`渐` vs `顿` (`gradualLoad`, `phaseOf`)**: subthreshold invariance (`gradual_accumulation_invariant_below_threshold`) plus exact single-step collapse at threshold (`abrupt_phase_flip_at_threshold`).<br>3. **`兆` (`PrecursorAt`)**: bounded intervention freezes growth strictly below collapse threshold (`precursor_window_enables_intervention`).<br>4. **`迹` (`ScarState`)**: monotonic scar persistence (`scar_monotone_along_reach`). | 1. Competing-clocks wait horizon wall (`late_readiness_breaches_wait_horizon`).<br>2. Insufficient precursor lead wall (`missing_precursor_or_insufficient_lead_collapses`).<br>3. Surface hysteresis wall (`surface_restoration_does_not_erase_trace`).<br>4. `验 ⊭` (`calm_prefix_never_certifies_no_phase_flip`) & `独 ⊭` (`phase_arrow_dynamics_not_entails_normative`). | [`PhaseArrow.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/discovery-and-phase-operators/DiscoveryAndPhaseOperators/PhaseArrow.lean) |
| **Synthesis `CoupledEngine`** | 1. **`兆 → 疑` duality**: rising latent precursors create pre-collapse `Doubtful` fiber splits under coarse macro readouts (`precursor_triggers_doubt_before_flip`).<br>2. **Scar-free proactive vs. scarred reactive learning**: `兆 → 疑 → 试` adapts with `scar = 0` (`proactive_probe_avoids_scar_and_survives`), whereas waiting until `顿 → 竟` adapts with permanent `1 ≤ scar` (`reactive_surprise_refines_with_irreversible_scar`, `proactive_vs_reactive_scar_separation`). | 1. Competing-clocks lead-time wall (`probe_delay_beyond_lead_forces_scar`): if `待 + 试` latency exceeds precursor lead, collapse triggers before adaptation completes.<br>2. `验 ⊭` (`coupled_finite_calm_never_certifies_safety`) & `独 ⊭` (`coupled_engine_not_entails_normative`). | [`CoupledEngine.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/discovery-and-phase-operators/DiscoveryAndPhaseOperators/CoupledEngine.lean) |

---

## 2. Conceptual Insights Surfaced by Coupling Route A × Route B

1. **`兆` and `疑` are dynamical vs. epistemic duals of the same pre-transition split** (`precursor_triggers_doubt_before_flip`): genuine early warning appears first as ambiguity (`FiberSplit`) on coarse macro observables.
2. **Adaptation splits sharply into scar-free proactive vs. scarred reactive trajectories** (`proactive_vs_reactive_scar_separation`): identical late surface adaptation hides irreversible scar hysteresis (`surface_restoration_does_not_erase_trace`).
3. **Discovery timing is governed by a quantitative competing-clocks inequality** (`probe_delay_beyond_lead_forces_scar`): `待 + 试` latency must stay strictly below `thresh - warnThresh` to avoid `顿 → 竟`.
4. **Temporal `未` mirrors modal `如`** (`notYet_strictly_weaker_than_never`): separating "not yet closed in time" from universal impossibility prevents premature fatalism just as `如` prevents premature `K_4` closure.

---

## 3. Honest Rule 2 Limitations

1. **Discrete abstract guarantees only:** Theorems do not prove empirical correspondence with continuous non-convex neural grokking trajectories, historical Chinese philology, or deployed LLM logs.
2. **Strict `验 ⊭` and `独 ⊭` boundaries:** Passing all `11` tamper controls or finite calm prefixes never certifies eternal absence of surprise or collapse, and never entails normative values in [`THEWAY.md`](../../../THEWAY.md).
