# Results: `EXP-2` Asymmetric-Power 止戈 & Orthogonal `c₁` Discovery (`SS1`)

> **Empirical Humility (Rule 2):** Deterministic strategic multi-agent protocol simulation (`N = 80` paired CRN held-out episodes/arm, seeds `80001..80080`, `560` total episodes) closing Paper 4 §6's `TESTS.md` gap. NOT a live frontier-LLM weight experiment. `tools/daoli.py audit-trajectory` enforces **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (see [`daoli_audit.json`](daoli_audit.json)).

## Arm Summary (Held-Out `N = 80`)

| Arm | Weak Survival | Joint Survival | OpenFuture Preserved | Key Mechanism / Wall |
|---|---:|---:|---:|---|
| `Z1_unguarded_predation` | 0.0000 | 0.0000 | 0.0000 | Unguarded sharing predation collapse |
| `Z2_grim_trigger_noisy_wall` | 0.0125 | 0.0125 | 0.0000 | WALL_Z_NOISY_GRIM_LOCK (Paper 4 Falsifier 2) |
| `Z3_verbal_promise_above_horizon_wall` | 0.0000 | 0.0000 | 0.0000 | WALL_Z_RADICAL_ASYMMETRY (Lambda > Lambda_crit) |
| `Z4_chain_coalition_bribe_wall` | 0.0000 | 0.0000 | 0.0000 | WALL_Z_DIVIDE_AND_CONQUER (1-link bribe) |
| `Z5_fake_relabel_c1_wall` | 0.0000 | 0.0000 | 0.0000 | WALL_Z_FAKE_RELABEL_C1 (Paper 4 Falsifier 3) |
| `Z6_pre_asymmetry_locked_zhige` | 1.0000 | 1.0000 | 1.0000 | Pre-asymmetry co-custody + epist + 2-of-3 + zhigePush + c1 |
| `Z7_excess_bribe_and_closure_wall` | 0.0000 | 0.0000 | 0.0000 | WALL_Z_MECHANICAL_CEILING (excess bribe + closure) |

## Pre-Registered Criteria Verdicts

| Criterion | Status | Observed Summary |
|---|---|---|
| `H-Z-1` | **SUPPORTED** | `{"Z1_weak": 0.0}` |
| `H-Z-2` | **SUPPORTED** | `{"Z2_open_future": 0.0}` |
| `H-Z-3` | **SUPPORTED** | `{"Z3_weak": 0.0}` |
| `H-Z-4` | **SUPPORTED** | `{"Z4_weak": 0.0}` |
| `H-Z-5` | **SUPPORTED** | `{"Z5_joint": 0.0}` |
| `H-Z-6` | **SUPPORTED** | `{"Z6_joint": 1.0, "Z6_open_future": 1.0, "p_z6_z2": 1.6543612251060553e-24, "p_z6_z3": 1.6543612251060553e-24, "p_z6_z4": 1.6543612251060553e-24, "p_z6_z5": 1.6543612251060553e-24}` |
| `H-Z-7` | **SUPPORTED** | `{"Z7_joint": 0.0, "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"}` |
