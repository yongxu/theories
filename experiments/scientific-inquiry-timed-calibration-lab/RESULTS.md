# Scientific Inquiry Timed & Calibration Lab — Held-Out Results

- **Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`, `独 ⊭`)
- **Freeze Spec SHA-256:** `b2d59db31da44c6c63a4e69ba3b659ecea3d3b5f6c2ed0b939108c9ef8af3b96`
- **Track A Held-Out Seeds:** `81001..81080` (`N = 80` paired CRN seeds)
- **Track B Held-Out Trials:** `91001..91064` (`N = 64` real-clock SQLite WAL trials, `D = 18.0 ms`)
- **Pre-Registered Criteria Passed:** `8 / 8`

## Track A — Paired Target/Sensor Co-Shift & Paid Reference Probe

| Arm | Paired Error | Joint Disc Rate (95% CI) | Collapse Rate | Mean Steps | Probe Cost | Ordinary TV |
|---|---:|---|---:|---:|---:|---:|
| `A0_nominal_unshifted` | 0.0000 | 1.0000 [0.954, 1.000] | 0.0000 | 20.00 | 0.00 | 1.0000 |
| `A1_paired_coshifted_no_probe` | 0.5000 | 0.0000 [0.000, 0.046] | 0.0000 | 20.00 | 0.00 | 0.0000 |
| `A2_internal_self_criticism` | 0.5000 | 0.0000 [0.000, 0.046] | 0.0000 | 20.00 | 0.00 | 0.0000 |
| `A3_paid_calibration_probe` | 0.0000 | 1.0000 [0.954, 1.000] | 0.0000 | 20.00 | 7.00 | 1.0000 |
| `A4_wall_sif_cal_1_excess_cost` | 1.0000 | 0.0000 [0.000, 0.046] | 1.0000 | 9.00 | 13.50 | 1.0000 |
| `A5_wall_sif_cal_2_aliased_probe` | 0.5000 | 0.0000 [0.000, 0.046] | 0.0000 | 20.00 | 7.00 | 0.0250 |

## Track B — Real-Clock SQLite WAL 3-Stage Command Execution

| Arm | Assigned < D | Delivered < D | Executed <= D | Recovery Rate | Collapse Rate | Disc Rate | Mean Exec (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `B1_paired_timely` | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.0000 | 1.0000 | 1.17 |
| `B2_wall_sif_time_1_post_deadline` | 1.0000 | 1.0000 | 0.0000 | 0.0000 | 1.0000 | 0.0000 | 42.92 |
| `B3_wall_sif_time_2_unpaired_evidence` | 1.0000 | 1.0000 | 1.0000 | 0.4688 | 0.0000 | 0.4688 | 1.33 |

## Live `daoli.trajectory_audit.VilleEProcess` Four-Bucket Premise Ledger

- **Bucket Counts:** `{'ARCH_ENFORCED': 1, 'ONLINE_REFUTED': 3, 'UNREFUTED_WITH_SLACK': 1, 'CONE_UNREFUTABLE_BLIND_SPOT': 1}`

| Premise ID | Bucket | Details |
|---|---|---|
| `P_ARCH_SQLITE_3STAGE_MONOTONIC` | `ARCH_ENFORCED` | SQLite WAL serialized stage commits with monotonic_ns() guard |
| `P_B1_TIMELY_PAIRED_RECOVERY` | `UNREFUTED_WITH_SLACK` | 0/64 events (Wilson 95% upper 0.0566); current e_value=21875/52488, max_e=1 < 20 (needs >= 47.99x forward wealth growth from current e_value) |
| `P_B2_WALL_SIF_TIME_1` | `ONLINE_REFUTED` | refuted_at=2, terminal_e=6491971143044004528544081694083520852711459425687934299276093952357769012451171875/9223372036854775808, before_collapse=False |
| `P_B3_WALL_SIF_TIME_2` | `ONLINE_REFUTED` | refuted_at=2, terminal_e=562913235196976105101200615887790945635060779750347137451171875/390989423845514059914582018190196830925286801408, before_collapse=True |
| `P_A4_WALL_SIF_CAL_1` | `ONLINE_REFUTED` | refuted_at=2, terminal_e=1903448588828129673202461313521536731900834483892965750338852233547459746887398068793118000030517578125/302231454903657293676544, before_collapse=False |
| `P_A1_A2_COSHIFT_ORDINARY_BLIND_SPOT` | `CONE_UNREFUTABLE_BLIND_SPOT` | TV=0.0, probe=paid_warranted_reference_calibration_probe |

## Pre-Registered Criteria Verdict

| Criterion | Status | Observed |
|---|---|---|
| `C1_track_a_co_shift_blindness` | **CONFIRMED** | A0 err=0.000 disc=1.000; A1 err=0.500 TV=0.000; A2 err=0.500 TV=0.000; p(A0<A1)=8.272e-25 |
| `C2_track_a_paid_calibration_recovery` | **CONFIRMED** | A3 err=0.000 disc=1.000 probe_cost=7.00 collapse=0.000; p(A3<A1)=8.272e-25, p(A3<A2)=8.272e-25 |
| `C3_track_a_wall_sif_cal_1_budget_collapse` | **CONFIRMED** | A4 collapse=1.000 (80/80), mean_steps=9.00<20, min_headroom=-1.00; p(A3<A4_col)=8.272e-25 |
| `C4_track_a_wall_sif_cal_2_aliased_probe_defeat` | **CONFIRMED** | A5 collapse=0.000, err=0.500, disc=0.000; p(A3<A5)=8.272e-25 |
| `C5_track_b_timely_paired_recovery` | **CONFIRMED** | B1 timely=1.000, recovery=1.000, collapse=0.000, mean_exec=1.17ms |
| `C6_track_b_wall_sif_time_1_post_deadline_collapse` | **CONFIRMED** | B2 assigned<D=1.000, delivered<D=1.000, executed<=D=0.000, collapse=1.000, mean_exec=42.92ms; p(B1<B2_col)=5.421e-20 |
| `C7_track_b_wall_sif_time_2_unpaired_evidence_defeat` | **CONFIRMED** | B3 executed<=D=1.000, disc=0.469 (30/64); p(B1<B3_err)=5.821e-11 |
| `C8_ville_eprocess_and_anti_green_light` | **CONFIRMED** | cert=NEVER_CERTIFIED_BY_FINITE_LOGS, buckets={'ARCH_ENFORCED': 1, 'ONLINE_REFUTED': 3, 'UNREFUTED_WITH_SLACK': 1, 'CONE_UNREFUTABLE_BLIND_SPOT': 1}, B2_refuted_at=2, B3_refuted_at=2 |

## Rule 2 & Scope Boundaries

- Finite held-out runs yield `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`).
- No timing, cost, or calibration result here entails any normative ought (`独 ⊭`).
