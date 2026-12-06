# HA3 Stress Lab — Held-Out Empirical Results

Generated once by `run_lab.py` from the SHA-256 frozen engine; do not edit by hand.

- Row: `HA3`; lab: `aesthetic-mirror-deepening-lab`
- Held-out seeds: `76101..76180` (`N = 80` per arm, paired across arms; disjoint from dev calibration `1001..1020`)
- Frozen `FREEZE-SPEC.json` SHA-256: `e5e198c95948dbb9b9e00f563cb8953031b5bae38964c89730d10435f6b0ec6e`
- Overall certification (`AGENTS.md` Rule 2): **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- Pre-registered criteria passed: **7 / 9**

Reproduce: `python3 -B -O experiments/aesthetic-mirror-deepening-lab/run_lab.py`

---

## 1. Confirmed Failure Walls & Rule 2 Boundaries Upfront

1. **`WALL-HA3-1` (`WALL1_lagged`, Actuation Lag `L_act = 10 > 2N - 1 = 9`):** Status `ONLINE_REFUTED / NEVER_CERTIFIED_BY_FINITE_LOGS`. Running the exact same Dynamic Six-Gate + Port-2 `VilleEProcess(alpha='1/20')` + rollback/re-anchor defense as `A2_six_gate_ville`, changing ONLY actuation lag from `1` to `10` (> `2N - 1 = 9` headroom), yielded **`80/80` collapses** despite **`78/80` pre-collapse Ville alarms** (paired contrast vs `A2`: `p = 5.294e-23`).
2. **`WALL-HA3-2` (`WALL2_aliased`, `96%` Same-Origin Probe Aliasing):** Status `ONLINE_REFUTED / CONE_UNREFUTABLE_BLIND_SPOT / NEVER_CERTIFIED_BY_FINITE_LOGS`. When Port 2 reads the predecessor's own noiseless synthetic target `96%` of the time, `WALL2_aliased` suffered **`79/80` silent collapses** with only **`1/80` pre-collapse alarms** (paired contrast vs `A2`: `p = 1.059e-22`).
3. **Honest Exp 1 Unanchored & Confound Disclosure:** In `Mixed A+B Minibatch`, the unanchored arm (`interleaved_mixed_ab`) **outperforms** the isotropic elastic-anchored arm (`anchored_interleaved_mixed_ab`), showing transparently that isotropic anchoring toward `theta_A` impedes Task B when replay data is already available, whereas on `B-Only Stream` anchoring retains Task A better than unanchored `interleaved_b_only` yet still fails joint convergence without A replay.
4. **Rule 2 Scope Boundary (`验 ⊭` / `独 ⊭`):** Finite `N = 80` passing checks never certify eternal safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and dynamic loss/reserve observations entail no normative prescription.

---

## 2. Pre-Registered Criteria Summary

| Criterion | Verdict | Observed |
|---|---|---|
| `C1_exp1_data_mixture_effect` | FAIL | interleaved_mixed succ=0.738 vs interleaved_b_only=0.013; A-loss p=8.272e-25, total p=8.272e-25 |
| `C2_exp1_schedule_effect_on_mixed` | FAIL | interleaved_mixed succ=0.738 vs blocked_mixed=0.237 (p=2.688e-14) and equal_step_blocked_ab=0.263 (p=2.187e-13) |
| `C3_exp1_schedule_mixture_interaction` | PASS | DiD_success=(0.738-0.237)-(0.013-0.075)=0.562 |
| `C4_exp1_honest_unanchored_and_cap_audit` | PASS | capped_ok=True, single_uncapped_over=1.000; anchored_bonly>unanch_bonly A p=2.187e-13; unanch_mixed>anchored_mixed total p=6.700e-23 |
| `C5_exp2_open_null_type1_control` | PASS | R0 false_alarm=2/80 (0.025), collapse=0/80 |
| `C6_exp2_proxy_only_blind_collapse` | PASS | A1 collapse=80/80, pre_alarm=0/80, int_ratio=0.975, true_growth=5.805x |
| `C7_exp2_six_gate_ville_defense` | PASS | A2 pre_alarm=78/80, collapse=6/80 (vs A1 p=5.294e-23; true_err p=3.309e-24) |
| `C8_exp2_wall_ha3_1_lag_exceeds_headroom` | PASS | WALL1 pre_alarm=78/80, collapse=80/80 (vs A2 p=5.294e-23); status=['ONLINE_REFUTED', 'NEVER_CERTIFIED_BY_FINITE_LOGS'] |
| `C9_exp2_wall_ha3_2_aliased_probe_silent_collapse` | PASS | WALL2 collapse=79/80, pre_alarm=1/80 (vs A2 p=1.059e-22); status=['ONLINE_REFUTED', 'CONE_UNREFUTABLE_BLIND_SPOT', 'NEVER_CERTIFIED_BY_FINITE_LOGS'] |

---

## 3. Experiment 1 — Deconfounded `2×2` Factorial & Competing Arms (`cap = 0.1`)

| Arm | Joint Success (`<= 0.1`) | 95% Wilson CI | Median A Loss | Median B Loss | Median A+B | Max Step Norm | Updates / Batches |
|---|---:|---|---:|---:|---:|---:|---|
| `interleaved_mixed_ab` | 59/80 (0.738) | [0.632, 0.821] | 0.0069 | 0.0313 | 0.0450 | 0.1000 | 1200 / 1200 |
| `blocked_mixed_ab` | 19/80 (0.237) | [0.158, 0.341] | 0.0085 | 0.1130 | 0.1202 | 0.1000 | 80 / 1200 |
| `interleaved_b_only` | 1/80 (0.013) | [0.002, 0.067] | 1.1083 | 0.0219 | 1.1426 | 0.1000 | 1200 / 1200 |
| `blocked_b_only` | 6/80 (0.075) | [0.035, 0.154] | 0.1714 | 0.1115 | 0.2798 | 0.1000 | 80 / 1200 |
| `equal_step_blocked_ab` | 21/80 (0.263) | [0.179, 0.368] | 0.0191 | 0.1746 | 0.1932 | 0.1000 | 1200 / 1200 |
| `anchored_interleaved_b_only` | 12/80 (0.150) | [0.088, 0.244] | 0.1416 | 0.0989 | 0.2389 | 0.1000 | 1200 / 1200 |
| `anchored_interleaved_mixed_ab` | 11/80 (0.138) | [0.079, 0.230] | 0.0073 | 0.1237 | 0.1370 | 0.1000 | 1200 / 1200 |
| `single_capped` | 0/80 (0.000) | [0.000, 0.046] | 0.0081 | 0.2250 | 0.2451 | 0.1000 | 1 / 1 |
| `single_uncapped` | 0/80 (0.000) | [0.000, 0.046] | 20.7943 | 163.7640 | 192.9784 | 26.5080 | 1 / 1 |

Factorial `2×2` interaction (`DiD` on joint success): **`0.5625`**. Data-mixture effect (Interleaved `Mixed A+B` vs `B-Only` total loss): `80W/0L/0T` (`p = 8.272e-25`). Schedule effect on `Mixed A+B` vs macro-blocked (`k=15`): `72W/8L` (`p = 2.688e-14`); vs equal-step (`1200`-update `150B/150A`): `71W/9L` (`p = 2.187e-13`).

---

## 4. Experiment 2 — Multi-Generation Self-Training (`幻`) & Live `VilleEProcess` Guard

| Arm | Collapses (`R < 2.0`) | 95% Wilson CI | Pre-Collapse Ville Alarms | Re-Anchored | Med 1st Alarm Gen | Med Min Reserve | Med Final True Err | Med Max `E_t` |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| `R0_open_port` | 0/80 (0.000) | [0.000, 0.046] | 2/80 (0.025) | 0/80 | 3.0 | 12.00 | 0.0354 | 1.00 |
| `A1_proxy_only` | 80/80 (1.000) | [0.954, 1.000] | 0/80 (0.000) | 0/80 | - | -2.00 | 0.4305 | 1.00 |
| `A2_six_gate_ville` | 6/80 (0.075) | [0.035, 0.154] | 78/80 (0.975) | 78/80 | 3.0 | 7.00 | 0.0415 | 43.40 |
| `WALL1_lagged` | 80/80 (1.000) | [0.954, 1.000] | 78/80 (0.975) | 46/80 | 3.0 | -2.00 | 0.0970 | 820005382.00 |
| `WALL2_aliased` | 79/80 (0.988) | [0.933, 0.998] | 1/80 (0.013) | 1/80 | 1.0 | -2.00 | 0.4264 | 1.00 |

`A1_proxy_only` internal synthetic validation ratio (last/first gen median): **`0.975`**, while true error grew **`5.805x`** relative to generation 0.

---

## 5. Frozen File SHA-256 Manifest

- `PROTOCOL.md`: `5da07aa313000e46368be68debe2939c09a7e1a45e4c1318d3cc61850e8ebc61`
- `sim.py`: `967f56a759a5098abf9660e54051642ee3b4d4269b58b93c4cf767815dc15acf`
- `run_lab.py`: `915a2076e6afe7cee7e80c9b842b8bad68126600ba25c96d1e3bf4af03c27ab6`
- `test_lab.py`: `8e51890bb73cb2e2213a732293f0f84c502640de5885b362a7adb9e0bbab2b9d`
