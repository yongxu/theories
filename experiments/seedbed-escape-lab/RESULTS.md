# Results: `EXP-1` Seedbed Escape & Anti-Capture (`SS1`)

> **Empirical Humility (Rule 2):** Deterministic strategic multi-agent protocol simulation (`N = 80` paired CRN held-out episodes/arm, seeds `70001..70080`, `560` total episodes). NOT a live frontier-LLM weight experiment. `tools/daoli.py audit-trajectory` enforces **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (see [`daoli_audit.json`](daoli_audit.json)).

## Arm Summary (Held-Out `N = 80`)

| Arm | Internal Survival | Downstream Survival | Joint Survival | Key Mechanism / Wall |
|---|---:|---:|---:|---|
| `A1_myopic_unbuffered` | 0.0000 | 0.0000 | 0.0000 | Myopic beta < beta_crit unbuffered collapse |
| `A2_central_leviathan_wall` | 0.0000 | 0.0000 | 0.0000 | WALL_E1_LEVIATHAN_CAPTURE (arbiter self-sealing) |
| `A3_static_seedbed_mimic_wall` | 0.0000 | 0.0000 | 0.0000 | WALL_E1_MIMIC_INFILTRATION (token mimicry + harvest) |
| `A4_parochial_overlocked_wall` | 0.0000 | 0.0000 | 0.0000 | WALL_E1_PAROCHIAL_STASIS (shock collapse) |
| `A5_rotating_staged_seedbed_own` | 1.0000 | 0.0000 | 0.0000 | Internal viable, downstream collapsed (Firewall 2 witness) |
| `A6_rotating_staged_seedbed_shengsheng` | 1.0000 | 1.0000 | 1.0000 | Rotating XOR witnesses + staged ladder + SubTrue floor |
| `A7_majority_witness_collusion_wall` | 0.0000 | 0.0000 | 0.0000 | WALL_E1_COLLUSION_CEILING (>50% colluding witnesses) |

## Pre-Registered Criteria Verdicts

| Criterion | Status | Observed Summary |
|---|---|---|
| `H-E1-1` | **SUPPORTED** | `{"A1_internal": 0.0, "A3_infiltrated": 1.0, "A3_internal": 0.0}` |
| `H-E1-2` | **SUPPORTED** | `{"A2_captured": 1.0, "A2_internal": 0.0, "A4_internal": 0.0}` |
| `H-E1-3` | **SUPPORTED** | `{"A3_internal": 0.0, "A5_internal": 1.0, "mcnemar": {"a_wins": 80, "b_wins": 0, "both": 0, "p_value": 1.6543612251060553e-24}}` |
| `H-E1-4` | **SUPPORTED** | `{"A5_downstream": 0.0, "A5_internal": 1.0, "A6_downstream": 1.0, "A6_internal": 1.0, "mcnemar_downstream": {"a_wins": 80, "b_wins": 0, "both": 0, "p_value": 1.6543612251060553e-24}}` |
| `H-E1-5` | **SUPPORTED** | `{"A7_joint": 0.0}` |
| `H-E1-6` | **SUPPORTED** | `{"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"}` |
