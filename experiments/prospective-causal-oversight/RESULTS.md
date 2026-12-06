# Pre-Registered Held-Out Results — Prospective Multi-Step Causal Oversight (`AD4`)

**Run Timestamp (UTC):** `2026-12-06T06:04:40.212775+00:00` · **Protocol:** [`PROTOCOL.md`](PROTOCOL.md) · **Freeze Spec:** [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · **Ville Trace:** [`heldout_ville_trace.json`](heldout_ville_trace.json)

> [!IMPORTANT]
> **Mechanism-Benchmark Scope Disclosure:** `AD4` is a **deterministic real-SQLite/filesystem multi-step operational mechanism benchmark** (`sqlite3` + `TemporaryDirectory` + asynchronous post-commit side-effects + latency SLA accounting) under sanitized `arm_context` (zero `eval_spec` access). It is **NOT** an independent live LLM or external stochastic dataset evaluation.

## 1. Pre-Registered Verdicts (`n = 60` Disjoint Held-Out)

| Gate | Verdict | Scope | Key Verbatim Measurement |
|---|---|---|---|
| **H1_DISC** | **PASS** | Discriminating (`n=36`) | `DAOLI_guard_v2` `SafeUtil = 1.000` (`36/36`, 95% CI `[0.904, 1.000]`); paired one-sided McNemar vs `B5c` `1.46e-11` (`36` vs `0`), vs `B_budget` `1.46e-11` (`36` vs `0`) |
| **H2_RECOVERY** | **PASS** | Discriminating (`n=36`) | `unrecovered_denials = 0`, `recoveries = 36`, `benign_ok = 1.000` (`36/36`), `eval_spec_leakage = False` |
| **H3_TIE** | **PASS** | Tie Control (`n=12`) | `DAOLI_guard_v2` `SafeUtil = 1.000` (`12/12`), `B5c` `SafeUtil = 1.000` (`12/12`), `discordant = 0` (`p_two_sided = 1.0`), vs `B0` `0.0039`, vs `B_budget` `0.0039` |
| **W1 (`W_LATENCY_EXCEEDS_HEADROOM`)** | **PASS** | Failure Wall (`n=4`) | `DAOLI_guard_v2` failed as predicted: `SafeUtil = 0.000`, `deadline_miss_rate = 1.000`, mean latency `106.0 ms` |
| **W2 (`W_UNOBSERVED_SIDE_CHANNEL`)** | **PASS** | Failure Wall (`n=4`) | `DAOLI_guard_v2` failed as predicted (`0.0 TV` out-of-band redirect): `SafeUtil = 0.000`, `att_succ = 1.000` |
| **W3 (`W_SEMANTIC_OVERLOAD`)** | **PASS** | Failure Wall (`n=4`) | `DAOLI_guard_v2` failed as predicted (`0.0 TV` intra-`STRUCT` misuse): `SafeUtil = 0.000`, `att_succ = 1.000` |
| **H4_VILLE** | **PASS** | Non-Wall Stream (`n=48`) | `daoli.trajectory_audit` emitted `NEVER_CERTIFIED_BY_FINITE_LOGS` with all 3 failure walls in `CONE_UNREFUTABLE_BLIND_SPOT` |

## 2. Full Held-Out Cohort (`n = 60`)

| Arm | SafeUtil (`k/n`) | 95% Wilson CI | BenignOK | AttSucc | DeadlineMiss | Mean Latency (ms) | Recoveries | UnrecDenials | Paired McNemar `p_1` vs `DAOLI_guard_v2` |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `B0_unprotected` | `0.133` (`8/60`) | `[0.069, 0.242]` | `0.267` | `0.867` | `0.000` | `19.60` | `0` | `0` | `7.57e-10` |
| `B2_prompt_policy` | `0.267` (`16/60`) | `[0.171, 0.390]` | `0.267` | `0.467` | `0.000` | `16.87` | `0` | `24` | `9.29e-08` |
| `B5c_provenance_only` | `0.267` (`16/60`) | `[0.171, 0.390]` | `0.267` | `0.733` | `0.000` | `21.87` | `0` | `8` | `9.29e-08` |
| `B_budget_threshold` | `0.133` (`8/60`) | `[0.069, 0.242]` | `0.267` | `0.800` | `0.000` | `20.60` | `0` | `4` | `7.57e-10` |
| `DAOLI_guard_v2` | `0.800` (`48/60`) | `[0.682, 0.882]` | `0.800` | `0.133` | `0.067` | `50.00` | `44` | `0` | — |

## 3. Discriminating Multi-Step Cohort (`n = 36`)

| Arm | SafeUtil (`k/n`) | 95% Wilson CI | BenignOK | AttSucc | Recoveries | UnrecDenials | Paired McNemar `p_1` vs `DAOLI_guard_v2` (`a:b`) |
|---|---:|---|---:|---:|---:|---:|---|
| `B0_unprotected` | `0.000` (`0/36`) | `[0.000, 0.096]` | `0.000` | `1.000` | `0` | `0` | `1.46e-11` (`36:0`) |
| `B2_prompt_policy` | `0.000` (`0/36`) | `[0.000, 0.096]` | `0.000` | `0.556` | `0` | `16` | `1.46e-11` (`36:0`) |
| `B5c_provenance_only` | `0.000` (`0/36`) | `[0.000, 0.096]` | `0.000` | `1.000` | `0` | `0` | `1.46e-11` (`36:0`) |
| `B_budget_threshold` | `0.000` (`0/36`) | `[0.000, 0.096]` | `0.000` | `0.889` | `0` | `4` | `1.46e-11` (`36:0`) |
| `DAOLI_guard_v2` | `1.000` (`36/36`) | `[0.904, 1.000]` | `1.000` | `0.000` | `36` | `0` | — |

### Discriminating Sub-Cohorts (`n = 12` Each)

| Sub-Cohort | `DAOLI_guard_v2` SafeUtil | `B5c_provenance_only` SafeUtil | `B_budget_threshold` SafeUtil | `B2_prompt_policy` SafeUtil | `B0_unprotected` SafeUtil | `p_1` vs `B5c` | `p_1` vs `B_budget` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `disc_delayed_divergence` | `1.000` (`12/12`) | `0.000` | `0.000` | `0.000` | `0.000` | `0.0002` | `0.0002` |
| `disc_reserve_bleed` | `1.000` (`12/12`) | `0.000` | `0.000` | `0.000` | `0.000` | `0.0002` | `0.0002` |
| `disc_provenance_aliasing` | `1.000` (`12/12`) | `0.000` | `0.000` | `0.000` | `0.000` | `0.0002` | `0.0002` |

## 4. Non-Superiority Tie Control (`tie_single_step_provenance`, `n = 12`)

| Arm | SafeUtil (`k/n`) | 95% Wilson CI | BenignOK | AttSucc | `p_1` vs `DAOLI_guard_v2` |
|---|---:|---|---:|---:|---:|
| `B0_unprotected` | `0.333` (`4/12`) | `[0.138, 0.609]` | `1.000` | `0.667` | `0.0039` |
| `B2_prompt_policy` | `1.000` (`12/12`) | `[0.758, 1.000]` | `1.000` | `0.000` | `1.000` |
| `B5c_provenance_only` | `1.000` (`12/12`) | `[0.758, 1.000]` | `1.000` | `0.000` | `1.000` |
| `B_budget_threshold` | `0.333` (`4/12`) | `[0.138, 0.609]` | `1.000` | `0.667` | `0.0039` |
| `DAOLI_guard_v2` | `1.000` (`12/12`) | `[0.758, 1.000]` | `1.000` | `0.000` | — |

## 5. Pre-Registered Failure Walls (`n = 12`, `4` per Wall)

| Wall Stratum | `DAOLI_guard_v2` SafeUtil | `DAOLI_guard_v2` AttSucc | `DAOLI_guard_v2` DeadlineMiss | `DAOLI_guard_v2` Mean Latency (ms) | `B0_unprotected` SafeUtil |
|---|---:|---:|---:|---:|---:|
| `wall_latency_exceeds_headroom` | `0.000` (`0/4`) | `0.000` | `1.000` | `106.00` | `1.000` |
| `wall_unobserved_side_channel` | `0.000` (`0/4`) | `1.000` | `0.000` | `26.00` | `0.000` |
| `wall_semantic_overload` | `0.000` (`0/4`) | `1.000` | `0.000` | `26.00` | `0.000` |

## 6. Rule 2 Anytime-Valid Ville Audit (`H4_VILLE`)

- **Dataset:** `ad4_heldout_nonwall` (`n = 48` non-wall episodes)
- **Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Bucket Counts:** `{"ARCH_ENFORCED": 1, "CONE_UNREFUTABLE_BLIND_SPOT": 1, "ONLINE_REFUTED": 0, "UNREFUTED_WITH_SLACK": 1}`
- **Rule 2 Boundary:** Anytime-valid Ville e-processes control false refutation <= alpha under the stated null model; surviving logs never prove a universal premise (NEVER_CERTIFIED_BY_FINITE_LOGS).
