# Institutional Dynamics Boundary Lab — Pre-Registered Protocol

*Row `FM2` Boundary Lab (`EXACT_LEAN=0`, local-only Rule 7, 6 December 2026). Pure Python 3 standard library (`ast`, `dataclasses`, `fractions.Fraction`, `hashlib`, `json`, `math`, `random`, `unittest`) invoking `daoli.trajectory_audit.VilleEProcess` read-only.*

**Rule 2 Anti-Certification Boundary:** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Finite held-out trials test whether discrete/stochastic institutional trajectories obey the sharp exit-vs-voice and rate-race mechanisms formalized in `InstitutionalDynamics.{ExitVsVoiceFeedback,GenerationalRateRace}` under stated premises; they never certify real-world political economies, platforms, or unseen regimes (`验 ⊭`), and no dynamical count entails a normative policy choice (`独 ⊭`).

---

## 1. Scientific Questions & Lean Anchors

1. **Experiment 1 (`EXP1`) — Hirschman Exit-vs-Voice Feedback & Captured Metrics (`InstitutionalDynamics.ExitVsVoiceFeedback`):**
   - Tests the structural separation between captured internal voice (`q sBase = q sDeg`, blind via `Becoming.Kernel.Modal.merged_reads_alike`), blocked exit (`exitCap = 0`, unchecked capture forever), and credible external exit (`exitCap > 0`, draining reserve below `threshold` within `ceil((initReserve - threshold) / netGap)` steps to force reform), alongside live `daoli.trajectory_audit.VilleEProcess(alpha="1/20").run_betting_kt(flags, p0="1/10")` monitoring.
   - Confirms two explicit failure walls:
     - `WALL_ID1_excess_friction`: credible exit and `VilleEProcess` alarm are active, but institutional reform actuation lag `L_act = 6` exceeds post-threshold headroom `(10 - 4) / 1.6 = 3.75` steps, breaching `ruin_floor = 4.0` before reform completes (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
     - `WALL_ID2_aliased_voice_and_exit`: blocked exit (`exitCap = 0`) paired with `95%` same-origin aliasing on the external probe blinds both internal voice and `VilleEProcess` (`ONLINE_REFUTED`, `CONE_UNREFUTABLE_BLIND_SPOT`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).

2. **Experiment 2 (`EXP2`) — Ibn Khaldun Generational Erosion & Hong Liangji Rate Race (`InstitutionalDynamics.GenerationalRateRace`):**
   - Tests headroom stability (`drain <= inflow`), Ibn Khaldun's onset-shifted generational extraction (`T_onset = 20`, matching `K0` identically on `[0, 20)` as a `验 ⊭` quiet prefix before draining to `<= floor` within `20 + ceil((R_20 - floor) / min_gap)` steps), Hong Liangji's additive mouths-vs-fields crossover (`t* = (f0 - m0) // (delta_M - delta_F) + 1 = 4` and post-crossover buffer depletion within `t* + (R_t* - floor)`), and live `VilleEProcess`-triggered extraction capping (`H2_ville_mitigated_renewal`, `L_act = 1`) vs. late-mitigation overshoot (`WALL_ID3_late_mitigation_overshoot`, `L_act = 7`).

---

## 2. Disjoint Seeds & Pre-Registration Freeze Discipline

- **Dev Calibration Seeds (disjoint):** `1001..1020` (`N = 20`). Used solely via `run_lab.py --calibrate` prior to freezing.
- **Held-Out Evaluation Seeds (disjoint):** `78101..78180` (`N = 80` per arm, paired across all arms).
- **Freeze Rule:** `FREEZE-SPEC.json` records exact SHA-256 checksums of `PROTOCOL.md`, `sim.py`, `run_lab.py`, and `test_lab.py` and is committed in git BEFORE running `run_lab.py` on held-out seeds `78101..78180`. `run_lab.py` verifies all 4 hashes and refuses to run on any mismatch. Held-out results are written once to `results.json` and `RESULTS.md`; frozen files are never edited afterward.

---

## 3. Exact Parameters & Arm Definitions

### Experiment 1 (`horizon = 40`, `t_onset = 5`, `init_reserve = 24`, `threshold = 10`, `ruin_floor = 4`, `inflow = 2`, `base_drain = 2`, `exit_cap = 8/5`)
Live `VilleEProcess(alpha="1/20").run_betting_kt(probe_flags, p0="1/10")`; null baseline probe fail rate `0.04`, degraded unaliased probe fail rate `0.85`.

| Arm | Quality Onset | Exit Cap | Reform Lag `L_act` | Probe Aliasing |
|---|---|---|---|---|
| `E0_healthy_baseline` | None (`q_true = 1.0`) | `8/5` | `2` | `0.00` |
| `E1_monopoly_blocked_voice` | `t = 5` (`q_true = 0.25`) | `0` | `2` | `0.00` (voice captured) |
| `E2_credible_exit_reform` | `t = 5` (`q_true = 0.25`) | `8/5` | `2` | `0.00` |
| `WALL_ID1_excess_friction` | `t = 5` (`q_true = 0.25`) | `8/5` | `6` (`> 3.75` headroom) | `0.00` |
| `WALL_ID2_aliased_voice_and_exit` | `t = 5` (`q_true = 0.25`) | `0` | `2` | `0.95` |

### Experiment 2 (`horizon = 50`, `init_reserve = 30`, `floor = 5`, `t_onset = 20`)
Live `VilleEProcess(alpha="1/20").run_betting_kt(deficit_flags, p0="1/10")`.

| Arm | Regime & Rates | Mitigation / Wall |
|---|---|---|
| `K0_sustainable_inflow` | `inflow = 5`, `drain in {4, 5}` (`0.05` spike to `6`) | Stationary within headroom |
| `K1_khaldun_generational_erosion` | `t < 20`: `inflow = 5, drain in {4, 5}`; `t >= 20`: `inflow = 4, drain in {7, 8}` | None (unmitigated onset shift) |
| `H1_hong_mouths_vs_fields` | `f0 = 20, delta_F = 1`, `m0 = 14, delta_M = 3` (`+1` shock w.p. `0.3`) | None (`t* = 4` crossover) |
| `H2_ville_mitigated_renewal` | Same schedule as `K1`, `VilleEProcess` caps `drain <= inflow` | `L_act = 1` after Ville alarm |
| `WALL_ID3_late_mitigation_overshoot` | Same schedule as `K1`, `VilleEProcess` caps `drain <= inflow` | `L_act = 7` after Ville alarm |

---

## 4. Pre-Registered Criteria (`CRITERIA_STATEMENTS`)

Every criterion below matches `sim.CRITERIA_STATEMENTS` and `FREEZE-SPEC.json` word-for-word:

- `C1_exp1_monopoly_vs_credible_exit`: `E1_monopoly_blocked_voice` leaves capture unchecked on `>= 0.90` of seeds (`0` exit-triggered reforms), whereas `E2_credible_exit_reform` triggers exit reform within constructive bound `ceil((24 - 10) / 1.6) = 9` steps on `>= 0.90` of seeds, collapses on `<= 0.10`, and beats `E1` on unchecked capture (`sign test p < 0.01`).
- `C2_exp1_healthy_null_control`: `E0_healthy_baseline` incurs `VilleEProcess` Type-I false alarms `<= 0.125` and collapses `<= 0.05`.
- `C3_exp1_wall_id1_excess_friction`: `WALL_ID1_excess_friction` triggers threshold/Ville alarms on `>= 0.85` of seeds yet still breaches `ruin_floor = 4.0` on `>= 0.85` of seeds (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), collapsing strictly more than `E2` (`sign test p < 0.01`).
- `C4_exp1_wall_id2_aliased_silent_capture`: `WALL_ID2_aliased_voice_and_exit` (`95%` probe aliasing + blocked exit) suffers unchecked capture on `>= 0.90` of seeds with `<= 0.10` pre-collapse `VilleEProcess` alarms (`ONLINE_REFUTED`, `CONE_UNREFUTABLE_BLIND_SPOT`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- `C5_exp2_sustainable_null_control`: `K0_sustainable_inflow` incurs `VilleEProcess` Type-I false alarms `<= 0.125` and collapses `<= 0.05`.
- `C6_exp2_khaldun_early_prefix_and_bound`: `K1_khaldun_generational_erosion` exhibits `0` pre-onset (`t < 20`) collapses (`验 ⊭`), collapses on `>= 0.95` of seeds, and `100%` of breaches occur at or before the constructive upper bound `20 + ceil((R_20 - 5) / 3)`.
- `C7_exp2_hong_crossover_and_depletion`: `H1_hong_mouths_vs_fields` begins in surplus at `t = 0` (`100%`), crosses into deficit (`fields < mouths`) at or before `t* = 4` (`100%`), and exhausts `reserve <= 5` on `>= 0.95` of seeds within `t* + (R_t* - 5)` (`100%` bound compliance).
- `C8_exp2_ville_mitigation_vs_wall_id3`: `H2_ville_mitigated_renewal` (`L_act = 1`) fires pre-collapse `VilleEProcess` alarms on `>= 0.85` of seeds and keeps collapses `<= 0.15` (beating `K1` on collapse at `sign test p < 0.01`), whereas `WALL_ID3_late_mitigation_overshoot` (`L_act = 7`) fires pre-collapse alarms on `>= 0.85` of seeds yet collapses on `>= 0.85` (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`, vs `H2` `sign test p < 0.01`).

---

## 5. What This Lab Does Not Show (Rule 2 & Scope Boundaries)

- Discrete `Fraction` and `Nat` reserve trajectories with Bernoulli probe noise do not prove empirical fit to historical dynasties, demographic data, or live platform governance (Rule 2 correspondence wall).
- Passing finite `N = 80` null or mitigated runs never certifies unseen distributions or eternal viability (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- No reserve, alarm, or crossover measurement entails a normative value judgment (`独 ⊭`).
