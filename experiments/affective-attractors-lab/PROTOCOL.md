# `affective-attractors-lab` Pre-Registered Protocol (`EA1`, `v1.0.0`)

1. **Strict Pre-Registration Chronology (`FREEZE-SPEC.json`):**
   - `FREEZE-SPEC.json`, `sim_engine.py`, `run_lab.py`, `test_affective_attractors_lab.py`, and `PROTOCOL.md` are committed in git **before** a single held-out seed (`81001..81080`, `82001..82080`, `83001..83080`, `84001..84080`, `N = 80` CRN seeds per regime) is executed.
   - All unit tests run strictly on disjoint development seeds (`99001..99020`).
   - Any unexpected result on held-out seeds is preserved verbatim without post-hoc tuning (`AGENTS.md` Rule 2).
2. **Unified Non-Rigged Engines & Explicit Failure Walls (4 Regimes + 4 Walls):**
   - **Regime A1 (`81001..81080`, `N = 80`, 60 steps):** Crossed ecological regimes (`solitary_forage`, `threat_evade`, `symmetric_share`, `vulnerable_care`) on a shared CRN tape. Compares `ScalarUtility` (1D threshold), `FullDeliberation` (`iface_cost = 0.95`, `switch_lag = 4`), `AffectiveRouter4Mode` (`iface_cost = 0.20`, `switch_lag = 1`), and explicit failure wall `WALL_A1_StaleAffectLag` (`iface_cost = 0.20`, `switch_lag = 6`).
   - **Regime A2 (`82001..82080`, `N = 80`, 60 steps):** Shared stochastic mismatch-drain plant (`slip_prob = 0.18`, `mismatch_drain = 1.45`, `cue_accuracy = 0.92`). Compares `LiveGuiltPullback`, `ToxicShameImmuneReject`, `ProxyAddictionLoop`, and explicit failure wall `WALL_A2_NoisyCueBlinded` (`LiveGuiltPullback` with `cue_accuracy = 0.50`, exact blind port).
   - **Regime A3 (`83001..83080`, `N = 80`):**
     - *A3a (Trust/Trauma Hysteresis, 80 steps):* Stochastic bistable synergy replicator (`benign x* = 1/3`, `shock x* = 2/3`, `x_init = 0.50`, Gaussian noise `sd = 0.015`). Compares `TrustBenignControl`, `TrustTransientShockHysteresis` (shock `t = 0..21`, full return to benign `t = 22..79`), and `TrustRepairWindowEscape` (same shock + bounded bilateral repair `t = 22..36`).
     - *A3b (Anger Escalation vs. `止戈` Damping, 60 steps):* Coupled dyadic reactivity (`k1 = k2 = 1.25`, `k1 * k2 = 1.5625 > 1`, `noise_sd = 0.05`, `crash_bound = 8.0`). Compares `UndampedAngerSpiral` (`μ = 0`), `ZhigeDampedReopening` (`μ = 0.45`, `τ = 0.20`, `cap = 2.0`), and explicit failure wall `WALL_A3_OneWayPredator` (asymmetric uncoupled predator extracting `1.15/step` against `0.65/step` renewal).
   - **Regime A4 (`84001..84080`, `N = 80`, 60 steps):** Hidden regime shift (`50%` `H1` onset `t ∈ [10, 22]`; passive observation strictly `TV = 0` with `p = 0.30` in both `H0` and `H1`). Compares `PassiveAvoidant`, `PlayfulBudgetedProber` (probes every 2 ticks while `res > 3.0`, online predictable Jeffreys/KT e-process with `p0 = 0.15`, `threshold = 20.0`), and explicit failure wall `WALL_A4_RecklessOverProbing` (`probe_cost = 1.55/step > renewal 1.10`, unbudgeted).
3. **`tools/daoli.py` Trajectory Audit Lock:**
   - Cross-seed collapse streams across all arms pass through `python3 -B -O tools/daoli.py audit-trajectory --json` (`p0 = 1/20`), enforcing `overall_certification = NEVER_CERTIFIED_BY_FINITE_LOGS` (Firewall 1).
4. **Rule 2 Scope Discipline:**
   - This is a synthetic Stratum-2 dynamical mechanism stress lab checking structural consistency and failure walls; it does NOT substitute for biological neuroscience, comparative ethology, or human empirical trials.
