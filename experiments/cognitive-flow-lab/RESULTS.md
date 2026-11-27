# Material–Cognitive Flow & Meta-Cognition Lab (`experiments/cognitive-flow-lab/`, v2.0.0)

*AI-written pre-registered falsifier & simulation report (27 November 2026) on branch `feat/cognitive-flow-20261127`, paired with `GenerativeViability.CognitiveFlow` (`L1`, `0` axioms) and `GenerativeViability.CognitiveBridges` (`L2`/`L3`). Run deterministically via `python3 -B -O experiments/cognitive-flow-lab/run_cognitive_flow_lab.py` and `python3 -B -O -m unittest experiments/cognitive-flow-lab/test_cognitive_flow_lab.py -v` (`8/8` PASS across `240` seeds).*

---

## 1. Purpose & Rule 2 Falsifier Design

Per [AGENTS.md](../../AGENTS.md) Rule 1 & Rule 2, Lean proves what follows **inside** stated hypotheses; whether an actual cognitive, neural, organizational, or AI agent trajectory meets those premises is an empirical recognition that can fail. Version `2.0.0` tests six deterministic multi-seed regimes (`240` seeds across `CF1–CF6`, including an online gradient-trained 2-layer `tanh` MLP representation learner) and **keeps defeated/adverse boundary walls visible** alongside constructive resolutions.

---

## 2. Constructive Mechanisms & Honest Boundary Walls Kept Visible

1. **Frontier 1 — Precision-Calibrated Inhibitory Hold (`止`) Under Chronic False Alarms (`CF2`):**
   - **Wave 1 Failure Wall Kept Intact (`DEFEATED_BOUNDARY_WALL`):** Under `6` pre-hazard ticks with `p_false_alarm = 0.45` and `dHold = 1` (`res0 = 8`), uncalibrated 1-tick holding bleeds reserve *before* the genuine hazard arrives (`0.150 < 0.700` target, matching `chronic_false_alarms_exhaust_rescue_headroom` and `L2`'s `fpr = 9/20 > 1/6` critical threshold in `l2_stochastic_hold_precision_calibration_iff`).
   - **Wave 2 Constructive Resolutions:** Allowance-capped pre-hazard holding (`cap = 1` at `res0 = 8`) achieves **`1.000`** survival, and symmetric 2-tick confirmation holding across a 12-tick vigil (`res0 = 12 < 14` where unpaused direct steering crashes `0.000`, `lag = 4`, `p = 0.45`) recovers survival to **`0.725` (`>= 0.700` target)** (`calibrated_hold_cap_and_two_tick_confirm_rescue`).
   - **Secondary Precision–Agility Wall (`DEFEATED_RAPID_BURST_WALL`):** On ultra-short `lag = 2` bursts at tight `res0 = 6`, 1-tick hold survives (`1.000`), whereas 2-tick confirmation spends both turn ticks in `dFast` and crashes (`0.000`): confirmation filters trade ultra-short burst agility for chronic false-alarm immunity.

2. **Frontier 2 — Endogenous Interoceptive Salience vs. Ungraded Panic Cascade (`CF4`):**
   - Fixed exogenous routine scheduling (`gap = 8`) misses a silently drifting background bodily stock (`0.000`), whereas **graded interoceptive triage** (`warnMargin` compressing the acute stock to window `2` while moderate stocks hold `4, 4`) achieves **`1.000`** joint metabolic and multi-condition survival (`interoceptive_salience_preempts_silent_breach`).
   - Conversely, an **over-broad flat panic threshold** (`warnMargin = 10`) compressing all three conditions to `(2, 3, 7)` jams single-focus attention (`0.000`, `unbounded_salience_panic_vs_graded_triage`).

3. **Frontier 3 — Constructive Feature Synthesis & Online 2-Layer Neural MLP Learner (`CF3`, `CF5`):**
   - Beyond selecting from pre-wired probe lists, `synthesizeResidualProbe` separates lumped states from `(next-class, stepDraw)` alone (`endogenous_residual_synthesis_splits_without_probe_bank`) and `synthesizeInteractionProbe` escapes the 1-probe XOR stall (`interaction_synthesis_escapes_xor_stall_and_opens_correction`).
   - **Online Neural Representation Test (`CF5`, `40` seeds, `2 -> 6 -> 1` `tanh` MLP trained purely on experienced receipts):** Single-layer linear readout fails on coupled XOR (`0.225` survival, `0.113` mean XOR accuracy); **headroom-gated 2-layer MLP** learns hidden parity features online and freezes plasticity once consolidated, achieving **`1.000`** metabolic survival and **`1.000`** XOR accuracy; **unguarded high-LR MLP (`lr = 14.0`)** suffers weight thrashing and continuous plasticity drain (**`0.125 < 0.700` — `DEFEATED_NEURAL_THRASHING_WALL`**).

4. **Frontier 4 — Inter-Mind Co-Regulation & Revocable Scaffolding (`CF6`):**
   - Deeply sensitized habit (`counts = (5, 1)` under standing worth `(1, 2)`): solo internal rule-reading (`K = 0`) never escapes (`0.000` freedom), and **premature helper withdrawal (`K = 1`)** immediately relapses into permanent habit lock (`0.000`).
   - **Calibrated `K = 2` scaffolding followed by complete helper withdrawal** carries counts to `(5, 3)` (`1 * 5 < 2 * 3`), after which the mind's *own* autonomous rule sustains `1.000` rival selection across all `40` post-withdrawal steps, while `strictNonDrainGate` blocks parasitic pseudo-helpers (`1.000` vs. `0.000` unguarded; `dyadic_coregulation_scaffolds_and_withdraws_cleanly`).

---

## 3. Summary Table (`240` seeds: `7001..7540`)

| Regime | Metric / Condition | Rate (`40` seeds) | Lean Counterpart | Verdict |
|---|---|---:|---|---|
| **`CF1` Inner Ecology** | `(2, 3, 7)` pinwheel metabolic floor vs. attentional window | `1.000` / `0.000` | `attentional_pinwheel_blocks_abundant_substrate` | **Orthogonal / Blocked** |
| **`CF1` Inner Ecology** | `(2, 4, 4)` dyadic weave joint viability | `1.000` | `constructive_inner_ecology_viable` | **Supported** |
| **`CF1` Sensitization** | Habit `(3, 1)` starvation vs. 2-step `byScore` unlock | `1.000` / `1.000` | `sensitized_habit_hijacks_attention_and_starves_rival` | **Locked / Unlocked** |
| **`CF2` Flow Steering** | Clean rescue (`res0 = 7`): epiphenomenal / direct / `止` hold | `0.000` / `0.000` / `1.000` | `inhibitory_hold_strictly_widens_steerable_headroom` | **Rescued by `止`** |
| **`CF2` False Alarms** | Uncalibrated 1-tick hold (`p = 0.45`, `res0 = 8`) | `0.150` (`< 0.700`) | `chronic_false_alarms_exhaust_rescue_headroom` | **`DEFEATED_BOUNDARY_WALL`** |
| **`CF2` Calibrated `止`** | Allowance-capped (`1.000`) & 2-tick confirm (`0.725 >= 0.700`) | `1.000` / `0.725` | `calibrated_hold_cap_and_two_tick_confirm_rescue` | **Supported** |
| **`CF2` Rapid Burst** | Ultra-short `lag = 2` burst under 2-tick confirm (`res0 = 6`) | `0.000` (`< 0.700`) | Precision–agility lag tradeoff | **`DEFEATED_RAPID_BURST_WALL`** |
| **`CF3` Meta-Cognition** | Self-sealing (`0.500`) / diagonal tower (`0.000`) / tension split | `0.500` / `0.000` / `1.000` | `flow_tension_metacog_births_concept_and_opens_correction` | **Supported** |
| **`CF4` Interoception** | Exogenous routine (`0.000`) vs. graded triage (`1.000`) vs. panic (`0.000`) | `0.000` / `1.000` / `0.000` | `interoceptive_salience_preempts_silent_breach` | **Supported / Panic Blocked** |
| **`CF5` Neural MLP** | Linear readout (`0.225`, acc `0.113`) vs. headroom-gated MLP (`1.000`, acc `1.000`) | `0.225` vs. `1.000` | `interaction_synthesis_escapes_xor_stall_and_opens_correction` | **Supported** |
| **`CF5` Neural Wall** | Unguarded high-LR (`lr = 14.0`) MLP thrashing + plasticity drain | `0.125` (`< 0.700`) | Rule 2 neural optimization stability boundary | **`DEFEATED_NEURAL_THRASHING_WALL`** |
| **`CF6` Co-Regulation** | Solo `K=0` (`0.000`) / premature `K=1` (`0.000`) / calibrated `K=2` (`1.000`) | `0.000` / `0.000` / `1.000` | `dyadic_coregulation_scaffolds_and_withdraws_cleanly` | **Autonomous Freedom** |
| **`CF6` Non-Drain Gate** | Parasitic co-regulator: unguarded (`0.000`) vs. `strictNonDrainGate` (`1.000`) | `0.000` vs. `1.000` | `strictNonDrainGate_rejects_net_drain` | **Supported** |
