# Row `IT12` Scope Phase Boundary Lab — Held-Out Empirical Results (`EXACT_LEAN=0`)

Generated single-shot from SHA-256 frozen engine (`run_lab.py`); do not edit by hand.

- **Rule 2 Status:** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Pre-registered `FREEZE-SPEC.json` SHA-256:** `c2579427f1d7a677dadebc5866cc9db989cced3875b624d51a87f41243c2089c`
- **Held-out seeds:** `79101..79180` (`N = 80` per arm; dev `1001..1020` disjoint)
- **Criteria passed:** `7 / 7` (`all_criteria_pass=True`)

## Criteria Summary

| Criterion | Verdict |
|---|---|
| `C1_p1_null_type1_control` | PASS |
| `C2_p1_reciprocal_lock_vs_wall_it12_1` | PASS |
| `C3_p1_hysteresis_irreversible_wall` | PASS |
| `C4_p2_exogenous_null_control` | PASS |
| `C5_p2_wall_it12_2_subthreshold_vs_sprt_emergence` | PASS |
| `C6_p2_coarse_dpi_degradation` | PASS |
| `C7_p3_olg_transitive_lift_vs_wall_it12_3_cutoff` | PASS |

## EXP1 — Pillar 1: Endogenous Coupling Evolution & `WALL_IT12_1` Decoupling Trap

| Arm | Locked (`IncreasingInOwn`) | Severed | Collapsed (`<= floor`) | `VilleEProcess` Alarms |
|---|---:|---:|---:|---:|
| `P1_0_null_coupled_baseline` | `80/80` | `0/80` | `0/80` (`0.000`) | `0/80` |
| `P1_1_reciprocal_lock_above_threshold` | `80/80` | `0/80` | `0/80` (`0.000`) | `0/80` |
| `P1_2_wall_it12_1_decoupling_trap` | `0/80` | `80/80` | `80/80` (`1.000`) | `80/80` |
| `P1_3_hysteresis_irreversible_wall` | `0/80` | `80/80` | `80/80` (`1.000`) | `80/80` |
- Paired sign tests: `P1_1` vs `WALL_IT12_1` collapse `p = 1.654e-24`; `P1_1` vs `P1_3` hysteresis `p = 1.654e-24`.

## EXP2 — Pillar 2: Stochastic `T_headroom * KL` Phase Law & `WALL_IT12_2`

| Arm | `T_headroom * KL` | Le Cam LB | SPRT Error | Matched NP Error | `VilleEProcess` Error |
|---|---:|---:|---:|---:|---:|
| `P2_0_exogenous_noise_null` | `12.120` | `0.000` | `2/80` (`0.025`) | `1/80` (`0.013`) | `1/80` (`0.013`) |
| `P2_1_wall_it12_2_subthreshold` | `0.222` | `0.667` | `40/80` (`0.500`) | `32/80` (`0.400`) | `39/80` (`0.487`) |
| `P2_2_suprathreshold_sprt_emergence` | `21.211` | `0.000` | `0/80` (`0.000`) | `0/80` (`0.000`) | `0/80` (`0.000`) |
| `P2_3_coarse_quantized_dpi_loss` | `0.361` | `0.575` | `40/80` (`0.500`) | `30/80` (`0.375`) | `38/80` (`0.475`) |
- Paired sign tests: `P2_2` vs `WALL_IT12_2` `p = 1.819e-12`; `P2_2` vs `P2_3` coarse DPI `p = 1.819e-12`.

## EXP3 — Pillar 3: OLG Transitive Scope Lift vs `WALL_IT12_3` Terminal Cutoff & `07 §4.7` Crux

| Arm | Pre-Cutoff `0..3` Preserved | Downstream `1..6` Preserved | Post-Terminal `4..7` Dropped | Identical Pre-Cutoff Orbits (`独 ⊭`) |
|---|---:|---:|---:|---:|
| `P3_0_olg_unbounded_handoff` | `80/80` | `80/80` | `0/80` | `80/80` |
| `P3_1_wall_it12_3_terminal_cutoff` | `80/80` | `0/80` | `80/80` | `80/80` |
| `P3_2_crux_equivalence_and_indep_check` | `80/80` | `0/80` | `80/80` | `80/80` |
- Paired sign test `P3_0` vs `WALL_IT12_3`: `p = 1.654e-24`. Rule 2 status remains `NEVER_CERTIFIED_BY_FINITE_LOGS`.
