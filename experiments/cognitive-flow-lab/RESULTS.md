# Material–Cognitive Flow & Meta-Cognition Lab (`experiments/cognitive-flow-lab/`)

*AI-written pre-registered falsifier & simulation report (27 November 2026) on branch `feat/cognitive-flow-20261127`, paired with `GenerativeViability.CognitiveFlow` (`L1`, `0` axioms) and `GenerativeViability.CognitiveBridges` (`L2`/`L3`). Run deterministically via `python3 -B -O experiments/cognitive-flow-lab/run_cognitive_flow_lab.py` and `python3 -B -O -m unittest experiments/cognitive-flow-lab/test_cognitive_flow_lab.py -v` (`5/5` PASS).*

---

## 1. Purpose & Rule 2 Falsifier Design

Per [AGENTS.md](../../AGENTS.md) Rule 1 & Rule 2, Lean proves what follows **inside** stated hypotheses; whether an actual cognitive, neural, organizational, or AI agent trajectory meets those premises is an empirical recognition that can fail. This suite tests three multi-seed simulation regimes (`120` deterministic seeds across `CF1–CF3`) and **keeps defeated/adverse boundary regimes visible** rather than tuning parameters around them.

---

## 2. Failure-First Headline: Pre-Registered Boundary Walls Kept Visible

1. **`CF2` Chronic Hyper-Vigilant False-Alarm Wall (`DEFEATED_BOUNDARY_WALL` vs. `0.700` survival target):**
   - **Mechanism tested:** In single-hazard encounters inside the tight headroom band (`res0 = 7`, `floor = 1, lag = 3, dFast = 3, dHold = 1, dGate = 1`), early inhibitory hold (`止`) achieves **`1.000`** survival (`40/40`) whereas post-hoc epiphenomenal narrative and unpaused direct steering both crash (**`0.000`**).
   - **Where correspondence breaks:** When an agent faces `6` pre-hazard ticks with high false-positive anomaly triggers (`p_false_alarm = 0.45`) and positive holding draw (`dHold = 1` with zero metabolic renewal while frozen), repeated false-alarm freezes bleed reserve *before* the genuine hazard arrives, dropping survival to **`0.150` (`6/40 < 0.700` target — `DEFEATED_BOUNDARY_WALL`)** even starting with an extra buffer (`res0 = 8`).
   - **Substantive lesson:** Inhibitory hold (`止`) strictly widens single-turn steerable headroom (`inhibitory_hold_strictly_widens_steerable_headroom`), **provided** holding either carries near-zero net drain (`dHold <= renewHold`) or trigger precision prevents chronic hyper-vigilant freezing.

2. **`CF3` Coupled XOR Myopic Meta-Cognition Wall (`0.000` 1-probe escape vs. `1.000` 2-probe lookahead):**
   - **Where 1-step meta-cognition stalls:** When dynamical tension arises from a parity/XOR interaction of two latent cognitive variables, neither single-probe refinement lowers worst-case fiber headroom (`4 -> 4`, **`0.000`** greedy escape), whereas `k = 2` joint refinement drops worst-case headroom `4 -> 0` (**`1.000`**, matching `xor_greedy_single_probe_stalls`).

---

## 3. Summary Table (`seeds 7001..7040`, `7101..7140`, `7201..7240`)

| Regime | Metric / Condition | Observed Rate (`40` seeds) | Lean / Structural Counterpart | Verdict |
|---|---|---:|---|---|
| **`CF1` Inner Ecology** | `(2, 3, 7)` pinwheel metabolic floor survival (`draw = 3 <= renewal = 4`) | `1.000` | `innerMetabolic_viable_of_within_renewal` | **Orthogonal** |
| **`CF1` Inner Ecology** | `(2, 3, 7)` pinwheel joint attentional window satisfaction | `0.000` | `attentional_pinwheel_blocks_abundant_substrate` (`no_two_three`) | **Blocked (Exact)** |
| **`CF1` Inner Ecology** | `(2, 4, 4)` dyadic weave joint metabolic + attentional viability | `1.000` | `constructive_inner_ecology_viable` (`half_suffices`) | **Supported** |
| **`CF1` Sensitization** | Habit `(3, 1)` under standing score `(1, 2)` rival starvation | `1.000` | `sensitized_habit_hijacks_attention_and_starves_rival` | **Locked** |
| **`CF1` De-sensitization** | Two-step posterior-at-choice (`byScore`) unlock across threshold | `1.000` | `desensitized_habit_releases_attention_to_rival` | **Unlocked** |
| **`CF2` Flow Steering** | Clean rescue band (`res0 = 7`): epiphenomenal narrative survival | `0.000` | `epiphenomenal_narrative_trajectory_equivalence_and_crash` | **Crashes** |
| **`CF2` Flow Steering** | Clean rescue band (`res0 = 7`): unpaused direct reflection survival | `0.000` | `direct_flow_steering_viable_iff_headroom` (`7 < 11`) | **Crashes** |
| **`CF2` Flow Steering** | Clean rescue band (`res0 = 7`): early inhibitory hold (`止`) survival | `1.000` | `inhibitory_hold_strictly_widens_steerable_headroom` (`7 >= 7`) | **Rescued** |
| **`CF2` Adverse Noise** | Chronic false-alarm holding (`p = 0.45`, `dHold = 1`, `res0 = 8`) | `0.150` (`< 0.700`) | Rule 2 boundary: hyper-vigilant pre-hazard drain | **`DEFEATED_BOUNDARY_WALL`** |
| **`CF3` Meta-Cognition** | Self-sealing meta-labels (`Refines O_obj O_meta`, `metaOverhead = 1`) | `0.500` (`<= 0.500` coarse) | `self_sealing_metacog_worsens_burden_and_opens_nothing` | **Zero Gain / Worse Margin** |
| **`CF3` Meta-Cognition** | Unbounded diagonal self-reflective tower (`metaTowerDraw = t + 1`) | `0.000` | `metacognitive_diagonal_tower_breaches_cone` | **Breaches Cone** |
| **`CF3` Meta-Cognition** | Headroom-gated tension-triggered concept birth (`splitBy`) | `1.000` | `flow_tension_metacog_births_concept_and_opens_correction` | **Supported** |
