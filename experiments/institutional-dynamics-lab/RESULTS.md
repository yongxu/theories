# Institutional Dynamics Boundary Lab — Held-Out Empirical Results

Generated once by `run_lab.py` from the SHA-256 frozen engine; do not edit by hand.

- Row: `FM2`; lab: `institutional-dynamics-lab`
- Held-out seeds: `78101..78180` (`N = 80` per arm, paired across arms; disjoint from dev calibration `1001..1020`)
- Frozen `FREEZE-SPEC.json` SHA-256: `b8727cc037037b84ba5bdebd8e5207eb83e6ae0c49d409d787c0b15343518dbc`
- Overall certification (`AGENTS.md` Rule 2): **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- Pre-registered criteria passed: **8 / 8**

Reproduce: `python3 -B -O experiments/institutional-dynamics-lab/run_lab.py`

---

## 1. Confirmed Failure Walls & Rule 2 Boundaries Upfront

1. **`WALL_ID1_excess_friction` (Reform Lag `L_act = 6 > 3.75` Headroom):** Status `ONLINE_REFUTED / NEVER_CERTIFIED_BY_FINITE_LOGS`. Credible exit triggers reform and `VilleEProcess` alarms in `80/80` seeds, yet `WALL_ID1_excess_friction` breaches `ruin_floor = 4.0` in **`80/80`** seeds (vs `E2_credible_exit_reform`: `0/80`, `p = 8.272e-25`).
2. **`WALL_ID2_aliased_voice_and_exit` (Blocked Exit + `95%` Probe Aliasing):** Status `ONLINE_REFUTED / CONE_UNREFUTABLE_BLIND_SPOT / NEVER_CERTIFIED_BY_FINITE_LOGS`. Unchecked capture persists in **`80/80`** seeds with only **`0/80`** pre-collapse `VilleEProcess` alarms.
3. **`WALL_ID3_late_mitigation_overshoot` (Post-Alarm Lag `L_act = 7` Exceeding Headroom):** Status `ONLINE_REFUTED / NEVER_CERTIFIED_BY_FINITE_LOGS`. Despite `78/80` pre-collapse `VilleEProcess` alarms, `WALL_ID3_late_mitigation_overshoot` exhausts `reserve <= 5` in **`80/80`** seeds (vs `H2_ville_mitigated_renewal`: `3/80`, `p = 6.617e-24`).
4. **Rule 2 Scope Boundary (`验 ⊭` / `独 ⊭`):** Finite `N = 80` passing checks never certify eternal safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and dynamic counts entail no normative prescription.

---

## 2. Pre-Registered Criteria Summary

| Criterion | Verdict | Observed |
|---|---|---|
| `C1_exp1_monopoly_vs_credible_exit` | PASS | E1 unchecked=80/80 (reforms=0), E2 reforms=80/80 (bound=80/80, collapse=0/80, p=8.272e-25) |
| `C2_exp1_healthy_null_control` | PASS | E0 false_alarm=0/80 (0.000), collapse=0/80 |
| `C3_exp1_wall_id1_excess_friction` | PASS | WALL_ID1 alarm=80/80, collapse=80/80 (vs E2 p=8.272e-25); status=['ONLINE_REFUTED', 'NEVER_CERTIFIED_BY_FINITE_LOGS'] |
| `C4_exp1_wall_id2_aliased_silent_capture` | PASS | WALL_ID2 unchecked=80/80, pre_alarm=0/80; status=['ONLINE_REFUTED', 'CONE_UNREFUTABLE_BLIND_SPOT', 'NEVER_CERTIFIED_BY_FINITE_LOGS'] |
| `C5_exp2_sustainable_null_control` | PASS | K0 false_alarm=0/80 (0.000), collapse=0/80 |
| `C6_exp2_khaldun_early_prefix_and_bound` | PASS | K1 pre_onset_collapse=0/80, collapse=80/80, bound_respected=80/80 |
| `C7_exp2_hong_crossover_and_depletion` | PASS | H1 surplus=80/80, crossover_ok=80/80, collapse=80/80, bound_respected=80/80 |
| `C8_exp2_ville_mitigation_vs_wall_id3` | PASS | H2 pre_alarm=77/80, collapse=3/80 (vs K1 p=6.617e-24); WALL_ID3 pre_alarm=78/80, collapse=80/80 (vs H2 p=6.617e-24); status=['ONLINE_REFUTED', 'NEVER_CERTIFIED_BY_FINITE_LOGS'] |

---

## 3. Experiment 1 — Hirschman Exit-vs-Voice Feedback (`ExitVsVoiceFeedback`)

| Arm | Ruin (`< 4.0`) | 95% Wilson CI | Unchecked Capture | Reforms Triggered | Pre-Collapse Alarms | Med Min Reserve | Med Max `E_t` |
|---|---:|---|---:|---:|---:|---:|---:|
| `E0_healthy_baseline` | 0/80 (0.000) | [0.000, 0.046] | 0/80 | 0/80 | 0/80 | 24.00 | 1.00 |
| `E1_monopoly_blocked_voice` | 0/80 (0.000) | [0.000, 0.046] | 80/80 | 0/80 | 80/80 | 24.00 | 41665882400000000000.00 |
| `E2_credible_exit_reform` | 0/80 (0.000) | [0.000, 0.046] | 0/80 | 80/80 | 80/80 | 8.00 | 18875.97 |
| `WALL_ID1_excess_friction` | 80/80 (1.000) | [0.954, 1.000] | 0/80 | 80/80 | 80/80 | 1.60 | 9631350.83 |
| `WALL_ID2_aliased_voice_and_exit` | 0/80 (0.000) | [0.000, 0.046] | 80/80 | 0/80 | 0/80 | 24.00 | 1.00 |

---

## 4. Experiment 2 — Ibn Khaldun Erosion & Hong Liangji Rate Race (`GenerationalRateRace`)

| Arm | Exhausted (`<= 5`) | 95% Wilson CI | Bound Respected | Pre-Collapse Alarms | Med Collapse Step | Med Min Reserve | Med Max `E_t` |
|---|---:|---|---:|---:|---:|---:|---:|
| `K0_sustainable_inflow` | 0/80 (0.000) | [0.000, 0.046] | 80/80 | 0/80 | - | 30.00 | 1.00 |
| `K1_khaldun_generational_erosion` | 80/80 (1.000) | [0.954, 1.000] | 80/80 | 79/80 | 30.0 | 0.00 | 5587705750000000.00 |
| `H1_hong_mouths_vs_fields` | 80/80 (1.000) | [0.954, 1.000] | 80/80 | 0/80 | 9.0 | 0.00 | 1501274550000000031758335736214450077696.00 |
| `H2_ville_mitigated_renewal` | 3/80 (0.037) | [0.013, 0.105] | 80/80 | 77/80 | 28.0 | 10.00 | 47.54 |
| `WALL_ID3_late_mitigation_overshoot` | 80/80 (1.000) | [0.954, 1.000] | 80/80 | 78/80 | 30.0 | 0.00 | 114188.22 |

---

## 5. Frozen File SHA-256 Manifest

- `PROTOCOL.md`: `ddace109caa82d60f5836a036ca1641e214f90b33eae3518b386ccd2f3b90faf`
- `sim.py`: `551a081e841486e234c00f56d985823d7695ec3d147a0b209e8d55d299b3b41f`
- `run_lab.py`: `e22f94c7af5bc6237bb48b857ac56bc894a3e607bdf490389e3b792725b0a1c7`
- `test_lab.py`: `1431b39fc1c604e627b9ef7964b115c8bf5c2f2990a0cbf6be066d93dcf05cad`
