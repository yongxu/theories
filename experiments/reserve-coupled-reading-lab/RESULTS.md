# Reserve-coupled reading & Meta-Cognition Lab (`experiments/reserve-coupled-reading-lab/`, v5.0.0)

*An executable restatement of the Lean witnesses of the five L1 reading modules `GenerativeViability.{ReserveCoupledReading, HoldBeforeSteering, RefinedReadingPartitions, CoRegulationAndNetworks, PlanTransferAndOptions}` (`L1`, `0` axioms; one module until 30 November 2026) and `GenerativeViability.ReserveCoupledReadingBridges` (`L2`/`L3`), with live SQLite WAL / Python AST controller runs (27–28 November 2026). Each version landed in the same commit as its proofs, with no freeze file or earlier prediction commit, and the runner's `59` `require()` checks on outcomes stop the run unless each outcome meets its expected value or bound (one more guards against a hardcoded path, and the live controller adds two), so it is not a pre-registered or held-out test and no outcome below is a prediction that could have been reported as failed. Some regimes are stochastic or measured (the false-alarm wall in `CF2`, the linear readout in `CF5`, the learning-rate sweep in `CF9`, the live SQLite WAL runs in `CF10`), and their numbers are as run. Run via `python3 -B -O experiments/reserve-coupled-reading-lab/run_reserve_coupled_reading_lab.py` and `python3 -B -O -m unittest experiments/reserve-coupled-reading-lab/test_reserve_coupled_reading_lab.py -v` (`13/13` PASS across `440` seeds).*

---

## 1. Purpose & Rule 2 Falsifier Design

Per [AGENTS.md](../../AGENTS.md) Rule 1 & Rule 2, Lean proves what follows **inside** stated hypotheses; whether an actual cognitive, neural, software, or institutional system meets those premises is an empirical recognition that can fail. Version `5.0.0` tests eleven deterministic multi-seed regimes (`440` seeds across `CF1–CF11`, including an online gradient-trained 2-layer `tanh` MLP representation learner, `200` live SQLite `3.54.0` WAL + Python `ast` code-patch controller runs in [prospective_runtime_controller.py](prospective_runtime_controller.py), and counterfactual imagination vs. delusion & macro-option synthesis in `CF11`), covering the complete `習 → 止 → 観 → 習` + imagination/action-synthesis cycle and `1 → 2 → N`-agent co-regulation while **keeping seven explicit failure walls visible**.

---

## 2. Constructive Laws & Honest Boundary Walls Kept Visible

1. **Precision-Calibrated Inhibitory Hold (`止`) Under Chronic False Alarms (`CF2`):**
   - **Uncalibrated False-Alarm Wall (`DEFEATED_BOUNDARY_WALL`):** Under `6` pre-hazard ticks with `p_false_alarm = 0.45` and `dHold = 1` (`res0 = 8`), uncalibrated 1-tick holding bleeds reserve *before* the genuine hazard arrives (`0.150 < 0.700`, matching `chronic_false_alarms_exhaust_rescue_headroom` and `L2`'s `fpr = 9/20 > 1/6` critical rate in `l2_stochastic_hold_precision_calibration_iff`).
   - **Constructive Resolutions & Burst Tradeoff:** Allowance-capped holding (`1.000`) and symmetric 2-tick confirmation (`0.725 >= 0.700`) rescue chronic false-alarm regimes (`calibrated_hold_cap_and_two_tick_confirm_rescue`), while ultra-short `lag = 2` bursts hit the precision–agility wall (`0.000`, `DEFEATED_RAPID_BURST_WALL`).

2. **Endogenous Interoceptive Salience vs. Ungraded Panic Cascade (`CF4`):**
   - Graded interoceptive triage achieves **`1.000`** survival vs. `0.000` under exogenous routine gaps (`interoceptive_salience_preempts_silent_breach`) and `0.000` under ungraded 3-way `(2, 3, 7)` panic cascade (`unbounded_salience_panic_vs_graded_triage`).

3. **1-Step, `k`-Step Delayed-Trajectory & Neural MLP Feature Synthesis (`CF3`, `CF5`, `CF9`):**
   - With zero external probe bank, `synthesizeResidualProbe` resolves 1-step mismatches, `synthesizeInteractionProbe` resolves coupled XOR (`interaction_synthesis_escapes_xor_stall_and_opens_correction`), and 2-step `synthesizeTrajectoryProbe` resolves delayed-consequence traps where 1-step residuals stay completely blind (`1.000` vs. `0.000` in `CF9`, `0.000` when reserve `res0 = 2` falls below 2-step rollout outlay; `multi_step_trajectory_synthesis_resolves_delayed_trap`).
   - **Online 2-Layer `tanh` MLP & `L2` Learning-Rate Sandwich (`CF5`, `CF9`):** Headroom-gated MLP achieves **`1.000`** survival and **`1.000`** XOR accuracy vs. `0.225` / `0.113` linear readout, and traces the exact three-regime `L2` learning-rate sandwich (`0.075` at frozen/tiny `lr = 0.01` → **`0.975`** at interior `lr = 1.60` → `0.175` at oversized `lr = 14.0`, `DEFEATED_NEURAL_THRASHING_WALL`, matching `l2_plasticity_learning_rate_viability_sandwich`).

4. **Downward Skill Compilation (`観 → 習`) vs. Ossification (`CF7`):**
   - Continuous uncompiled conscious deliberation drains reserve (`0.000`), ossified fast compilation without a residual tripwire crashes after regime shift (`0.000`), and **tripwire-guarded compilation** amortizes upkeep across arbitrary stationary horizons and re-enters `止` upon shift (**`1.000`**, `skill_compilation_amortizes_deliberation_and_tripwire_prevents_ossification`), while oversized compilation outlay hits `DEFEATED_COMPILE_OUTLAY_WALL` (`0.000`).

5. **Asymmetric, Guardian-Free Mutual & `N`-Agent Network Co-Regulation on Live SQLite WAL + Python AST Pipelines (`CF6`, `CF8`, `CF10`):**
   - Asymmetric `K = 2` co-regulation (`CF6`) and guardian-free complementary peer bootstrap (`CF8`) both achieve **`1.000`** autonomous post-withdrawal freedom vs. `0.000` solo, premature `K = 1`, or aligned echo chambers (`guardian_free_mutual_coregulation_echo_vs_bootstrap`).
   - **Prospective SQLite `3.54.0` WAL + Python AST Controller (`CF10`, seeds `7901..7940`, `200` live DB episodes):**
     - `unpaused_groove_pipeline` (`0.000`), `flat_majority_3verifier_pool` (`0.000`, where `2` shallow style checkers outvote the `1` domain specialist on subtle 2-step traps — matching `pooledSocietyCounts` in `distributed_wisdom_majority_locks_while_scoped_network_propagates`), and `monoculture_twin_verifiers` (`0.000`) all breach the SQLite WAL / ledger reserve floor.
     - `cognitive_flow_complementary_controller` (combining real WAL-size `interoceptiveSalience` checkpointing, cap-calibrated `止`, 2-step `SAVEPOINT` `trajectorySignature` probing, tripwire-guarded compiled AST fast-paths averaging **`12.0`** zero-overhead hits/episode, and `2`-hop complementary co-regulation) achieves **`1.000`** survival (`40/40`) with **`0`** unguarded corrupt commits!
     - **Diameter-Lag Boundary Wall (`DEFEATED_DIAMETER_LAG_WALL`):** Routing the exact same distributed wisdom across a `5`-hop serial relay (`excess_diameter_5hop_relay`) breaches the reserve floor before unlock arrives (`0.000 < 0.700`, matching `l2_network_propagation_diameter_headroom_iff`).

6. **Counterfactual Imagination, Delusion vs. Reality-Anchored Dreaming ($\hat{P} \neq P$), & Macro-Option Synthesis (`CF11`):**
   - Myopic 1-step greedy action (`0.000`) and unanchored self-consistent delusion (`0.000`) crash into the delayed cliff trap, while over-extended open-loop dreaming at `H = 6` hits `DEFEATED_HALLUCINATION_HORIZON_WALL` (`0.000`, matching `l2_imagination_horizon_error_compounding_iff`); reality-anchored bounded-horizon imagination (`H = 2`, safety slack `2 · ε`) discovers the creative 2-step bridge offline and transfers safely (`1.000`, `offline_imagination_safe_transfer`, `imagination_transfer_creative_leap_and_delusion_wall`).
   - Under perfect state observation where every constant primitive action fails (`0.000`), composing the 2-step macro-option `[prepare, leap]` achieves **`1.000`** viability (`macro_option_synthesis_rescues_perfect_observation_deadlock`), whereas starting inside a depleted reserve valley (`res₀ = 1`) hits `DEFEATED_VALLEY_HEADROOM_WALL` (`0.000`).

---

## 3. Summary Table (`440` seeds: `7001..8040`)

| Regime | Metric / Condition | Rate (`40` seeds) | Lean Counterpart | Verdict |
|---|---|---:|---|---|
| **`CF1` Inner Ecology** | `(2, 3, 7)` pinwheel vs. `(2, 4, 4)` dyadic weave | `0.000` vs. `1.000` | `constructive_inner_ecology_viable` | **Blocked / Supported** |
| **`CF2` Calibrated `止`** | Uncalibrated (`0.150`) vs. capped (`1.000`) & 2-tick confirm (`0.725`) | `0.150` → `1.000` / `0.725` | `calibrated_hold_cap_and_two_tick_confirm_rescue` | **Wall → Rescued** |
| **`CF2` Rapid Burst** | Ultra-short `lag = 2` burst under 2-tick confirm (`res0 = 6`) | `0.000` (`< 0.700`) | Precision–agility lag tradeoff | **`DEFEATED_RAPID_BURST_WALL`** |
| **`CF3` Meta-Cognition** | Self-sealing (`0.500`) / tower (`0.000`) / tension split (`1.000`) | `0.500` / `0.000` / `1.000` | `flow_tension_metacog_births_concept_and_opens_correction` | **Supported** |
| **`CF4` Interoception** | Routine (`0.000`) vs. graded triage (`1.000`) vs. panic (`0.000`) | `0.000` / `1.000` / `0.000` | `unbounded_salience_panic_vs_graded_triage` | **Supported / Panic Blocked** |
| **`CF5` Neural MLP** | Linear (`0.225`) vs. gated MLP (`1.000`, acc `1.000`) vs. high-LR (`0.125`) | `0.225` / `1.000` / `0.125` | `interaction_synthesis_escapes_xor_stall_and_opens_correction` | **Supported / `THRASHING_WALL`** |
| **`CF6` Co-Regulation** | Solo `K=0` (`0.000`) / `K=1` (`0.000`) / `K=2` + `strictNonDrainGate` (`1.000`) | `0.000` / `0.000` / `1.000` | `dyadic_coregulation_scaffolds_and_withdraws_cleanly` | **Autonomous Freedom** |
| **`CF7` `観 → 習` Compile** | Uncompiled (`0.000`) / ossified (`0.000`) / tripwire (`1.000`) / over-outlay (`0.000`) | `0.000` / `0.000` / `1.000` / `0.000` | `skill_compilation_amortizes_deliberation_and_tripwire_prevents_ossification` | **Supported / `OUTLAY_WALL`** |
| **`CF8` Mutual Bootstrap** | Aligned echo chamber (`0.000`) vs. complementary peer bootstrap (`1.000`) | `0.000` vs. `1.000` | `guardian_free_mutual_coregulation_echo_vs_bootstrap` | **Guardian-Free Unlock** |
| **`CF9` Delayed & LR** | 1-step (`0.000`) vs. 2-step (`1.000`); MLP LR `0.01` / `1.60` / `14.0` | `0.075` / `0.975` / `0.175` | `multi_step_trajectory_synthesis_resolves_delayed_trap` & `l2_plasticity_learning_rate_viability_sandwich` | **Exact Sandwich** |
| **`CF10` Live SQLite/AST** | Groove / flat-majority / monoculture (`0.000`) vs. `2`-hop controller (`1.000`, `0` corrupt, `12.0` fast hits) vs. `5`-hop (`0.000`) | `0.000` → `1.000` / `0.000` | `distributed_wisdom_majority_locks_while_scoped_network_propagates` & `l2_network_propagation_diameter_headroom_iff` | **Supported / `DIAMETER_LAG_WALL`** |
| **`CF11` Imagination & Options** | Myopic / delusional / `H=6` (`0.000`) vs. anchored `H=2` (`1.000`); primitive (`0.000`) vs. option (`1.000`) vs. valley (`0.000`) | `0.000` → `1.000` / `0.000` | `imagination_transfer_creative_leap_and_delusion_wall`, `macro_option_synthesis_rescues_perfect_observation_deadlock`, `l2_imagination_horizon_error_compounding_iff` | **Supported / `HORIZON` & `VALLEY` Walls** |
