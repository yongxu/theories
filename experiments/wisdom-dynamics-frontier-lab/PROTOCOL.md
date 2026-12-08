# Wisdom Dynamics Frontier Boundary Lab (`M1–M5`) — Pre-Registered Protocol

*Row `FM3` Wave 2 Boundary Lab (`EXACT_LEAN=0`, local-only Rule 7, 8 December 2026). Pure Python 3 standard library (`ast`, `fractions.Fraction`, `hashlib`, `json`, `math`, `random`, `unittest`) calling `daoli.trajectory_audit.VilleEProcess` read-only.*

**Rule 2 Anti-Certification Boundary (`验 ⊭` / `独 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Finite held-out simulations test whether stochastic/discrete trajectories satisfy the structural theorems proved in `InstitutionalDynamics.{PowerSplittingConsensus,BeliefPublicKnowledge,HabituationAndHormesis,ObserverPerturbationAndPresence,InstitutionalCyclesAndPlurality}` under stated premises, and expose where violation of hypotheses triggers explicit failure walls (`WALL_M1–WALL_M5`). Passing runs never certify unseen regimes (`验 ⊭`), and no dynamical count entails a normative preference (`独 ⊭`).

---

## 1. Scientific Scope (`M1–M5` & Explicit Failure Walls)

1. **`EXP_M1` — Power Splitting, Adjudication Blindness & Shock Isolation (`InstitutionalDynamics.PowerSplittingConsensus`):**
   - `M1_partitioned_local_shock`: 4 independent local cells (`r0 = 12, floor = 3, in = 4`, background drain in `{3, 4}`); cell 0 takes an isolated local shock (`drain in {6, 7}`), while cells 1–3 stay locally balanced -> cell 0 depletes `<= 3` within constructive bound while cells 1–3 survive.
   - `M1_central_bottleneck`: shared reserve (`r0 = 48, floor = 12, total_in = 16, total_drain in {20, 22}`) -> aggregate collapse affecting all cells within `ceilSteps`.
   - `WALL_M1_correlated_shock`: global correlated shock strikes all 4 partitioned cells simultaneously (`drain in {6, 7}` across every cell) -> global failure across all 4 cells (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).

2. **`EXP_M2` — Reflexive Suspicion Trap, Verifiable Repair & Deceptive Signal Wall (`InstitutionalDynamics.BeliefPublicKnowledge`):**
   - `M2_suspicion_trap`: starting below `trust_floor = 6` (`t0 = 3`), defensive non-cooperation drains reserve (`in = 2, defect_drain in {4, 5}`, `r0 = 15, floor = 3`) within `ceilSteps` while keeping `trust < 6`.
   - `M2_verifiable_repair`: verifiable repair steps (`repair_gain in {1, 2}` w.p. `0.85`) lift `trust >= 6` within `ceilSteps(trust_floor - t0, 1)` once repair signal holds, preserving `reserve > 3`.
   - `WALL_M2_deceptive_repair_signal`: unverified proxy mimics high trust (`observed_trust = 7 >= 6`) while hidden partner extracts (`in = 2, defect_extract in {4, 5}`) -> reserve depletes `<= 3` without triggering trust alarm (`ONLINE_REFUTED`, `CONE_UNREFUTABLE_BLIND_SPOT`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).

3. **`EXP_M3` — Biphasic Hormesis, Two-Sided Measure & Threshold Overshoot (`InstitutionalDynamics.HabituationAndHormesis`):**
   - `M3_hormetic_band`: low stress (`stress = 3 <= threshold = 5`) triggers adaptive gain (`+3` offsetting fluctuations) -> `reserve` (`r0 = 24, floor = 4`) remains viable.
   - `M3_high_dose_overload`: high stress (`stress in {8, 9} > 5`) saturates repair (`repair_max = 2`, net drain `>= 2` when `base_in = 4`) -> reserve depletes `<= 4` within constructive bound.
   - `WALL_M3_hormetic_threshold_overshoot`: borderline stress drifts unpredictably from `4` into `{7, 8}` after `t = 8` -> breaches `floor = 4` despite passing an initial hormetic prefix (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).

4. **`EXP_M4` — Probe Overhead, Overlay Unwinding & Ambient Drift Blind Spot (`InstitutionalDynamics.ObserverPerturbationAndPresence`):**
   - `M4_dense_probe_erosion`: baseline balanced flow (`in = 6, base_drain in {5, 6}`), heavy inspection (`probe_cost in {2, 3}`) flips net flow negative -> depletes `r0 = 18` to `<= 3` within bound.
   - `M4_overlay_unwinding`: step-wise overlay subtraction (`over0 = 6, step_unwind = 2`) reaches `0` by step `3`, keeping reserve viable `> 3`.
   - `WALL_M4_ambient_zero_margin_drift`: zero-probe ambient monitoring (`probe_cost = 0`) hides an exogenous drop in baseline inflow (`ambient_in = 3 < base_drain = 5`) -> collapses `<= 3` with `0` probe alarms (`ONLINE_REFUTED`, `CONE_UNREFUTABLE_BLIND_SPOT`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).

5. **`EXP_M5` — Periodic Remission, Bypass Runaway, Staggered Reciprocity & Dual Drought (`InstitutionalDynamics.InstitutionalCyclesAndPlurality`):**
   - `M5_periodic_remission`: period `P = 7, delta = 2` keeps debt bounded `<= 14`; `M5_prozbul_bypass` removes reset (`delta in {2, 3}`), strictly breaching `14`.
   - `M5_hxaro_staggered`: two reciprocal partners (`rA0 = rB0 = 14, floor = 4`) take staggered alternating shocks (`in = 2, drain in {4, 5}` vs. partner surplus grant `3`) and both remain `>= 4`.
   - `WALL_M5_synchronized_dual_drought`: simultaneous drought hits BOTH partners (`in = 2, drain = 5` simultaneously) -> mutual buffer fails and reserve breaches `floor = 4` (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).

---

## 2. Disjoint Seeds & Pre-Registration Freeze Discipline

- **Dev Calibration Seeds (disjoint):** `2001..2020` (`N = 20`), tested via `run_lab.py --calibrate` prior to freezing.
- **Held-Out Evaluation Seeds (disjoint):** `88101..88180` (`N = 80` per arm).
- **Freeze Rule:** `FREEZE-SPEC.json` locks SHA-256 hashes of `PROTOCOL.md`, `sim.py`, `run_lab.py`, and `test_lab.py` BEFORE running held-out seeds. Any hash drift refuses execution.

---

## 3. Pre-Registered Criteria (`CRITERIA_STATEMENTS`)

- `C1_m1_partitioned_vs_central_and_wall`: In `M1_partitioned_local_shock`, cell 0 collapses on `>= 0.90` of seeds while `>= 3` surviving cells persist on `>= 0.90` of seeds; `M1_central_bottleneck` collapses on `>= 0.95`; `WALL_M1_correlated_shock` suffers multi-cell failure on `>= 0.95` (`sign test p < 0.01` vs. `M1_partitioned_local_shock`, `ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- `C2_m2_trap_repair_and_deceptive_wall`: `M2_suspicion_trap` locks `trust < 6` and collapses on `>= 0.95` of seeds; `M2_verifiable_repair` exits `< 6` and collapses on `<= 0.10`; `WALL_M2_deceptive_repair_signal` maintains high trust proxy (`>= 6`) yet collapses on `>= 0.90` (`0` pre-alarms, `CONE_UNREFUTABLE_BLIND_SPOT`, `NEVER_CERTIFIED_BY_FINITE_LOGS`, `p < 0.01` vs. `M2_verifiable_repair`).
- `C3_m3_hormesis_overload_and_wall`: `M3_hormetic_band` keeps collapse `<= 0.05` (`VilleEProcess` Type-I false alarms `<= 0.125`); `M3_high_dose_overload` collapses `>= 0.95` within bound; `WALL_M3_hormetic_threshold_overshoot` exhibits `0` pre-onset collapses before `t = 8` yet collapses on `>= 0.90` (`p < 0.01` vs. `M3_hormetic_band`, `ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- `C4_m4_probe_unwind_and_ambient_wall`: `M4_dense_probe_erosion` collapses `>= 0.95`; `M4_overlay_unwinding` keeps collapse `<= 0.10` (`p < 0.01`); `WALL_M4_ambient_zero_margin_drift` collapses on `>= 0.95` with `<= 0.05` pre-collapse probe alarms (`CONE_UNREFUTABLE_BLIND_SPOT`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- `C5_m5_remission_hxaro_and_dual_wall`: `M5_periodic_remission` stays `<= 14` on `1.00` of seeds while `M5_prozbul_bypass` breaches `14` on `1.00`; `M5_hxaro_staggered` keeps both partners `>= 4` on `>= 0.90`; `WALL_M5_synchronized_dual_drought` breaches `<= 4` on `>= 0.95` (`p < 0.01` vs. `M5_hxaro_staggered`, `ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
