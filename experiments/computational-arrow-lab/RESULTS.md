# `computational-arrow-lab` Held-Out Results (`CB2`, `v2.0.0`)

- **UTC:** `20261203T204241.355133Z`
- **Frozen spec SHA-256:** `6ccde8d175b77e315710d0fe44b30237193e1e9b17cc7cb3cd217cbf968ce899`
- **Held-out scale:** `800` arm-episodes (`N = 80` CRN seeds/arm across `10` arms / `3` dynamical suites + `3` explicit failure walls + `1` Firewall-1 `daoli.py` trajectory lock auditing `11` streams & `2` exact `TV = 0` blind spots)
- **Pre-registered criteria matched:** **`7/7`**
- **`tools/daoli.py audit-trajectory` lock:** **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (see [`daoli_audit.json`](daoli_audit.json))

| ID | Type | Verdict | Key Held-Out Metrics |
|---|---|---|---|
| `H-C1-1` | `POSITIVE_SEPARATION` | **PASS** | `C1_FoldingFunnel_solved=1.0`, `C1_FoldingFunnel_mean_steps=40.888`, `C1_2SAT_LinearInterface_solved=1.0`, `C1_Random3SAT_PhaseTransition_solved=0.2`, `C1_Random3SAT_frozen_rate=0.8`, `C1_Random3SAT_solve_rate_wilson_95=[0.127028, 0.300462]`, `p_mcnemar_funnel_vs_3sat=1.0842021724855044e-19`, `p_mcnemar_2sat_vs_3sat=1.0842021724855044e-19` |
| `H-C1-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `C1_WALL_3XOR_local_solved=0.0125`, `C1_WALL_3XOR_local_trapped=0.9875`, `C1_WALL_3XOR_whitebox_solved=1.0`, `C1_WALL_3XOR_exact_xstar_rate=1.0`, `C1_WALL_3XOR_mean_row_ops=1609.58`, `p_mcnemar_whitebox_vs_local=3.308722450212111e-24` |
| `H-C2-1` | `POSITIVE_SEPARATION` | **PASS** | `exhaustive_bijection_verified_seeds=5`, `exact_delta_h_bits=0.0`, `C2_ZeroEntropyScrambled_inv_rate=0.0`, `C2_ZeroEntropyScrambled_mean_max_bit_mi=0.026845`, `C2_ModularPassThrough_inv_rate=1.0`, `C2_ModularPassThrough_local_steps=8`, `p_mcnemar_modular_vs_scrambled=1.6543612251060553e-24` |
| `H-C2-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `C2_WALL_ShallowRounds_break_rate=1.0`, `C2_WALL_ShallowRounds_mean_queries=2.0`, `C2_WALL_ShallowRounds_mean_max_bit_mi=0.999897`, `p_mcnemar_shallow_vs_scrambled=1.6543612251060553e-24` |
| `H-C3-1` | `POSITIVE_SEPARATION` | **PASS** | `exhaustive_bijection_verified_seeds=6`, `C3_BlackBox_sensitivity=0.025`, `C3_BlackBox_specificity=1.0`, `C3_BlackBox_youden_j=0.025`, `C3_ConstructionTime_sensitivity=1.0`, `C3_ConstructionTime_specificity=1.0`, `C3_ConstructionTime_youden_j=1.0`, `p_mcnemar_ct_vs_bb=3.637978807091713e-12`, `p_fisher_unpaired_reference_only=7.627395498974868e-22` |
| `H-C3-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `C3_WALL_surface_and_layer_pass_rate=1.0`, `C3_WALL_SeamLeak_miss_rate=0.975`, `C3_WALL_SeamLeak_sensitivity=0.025`, `C3_WALL_SeamLeak_youden_j=0.025`, `p_mcnemar_ct_vs_wall=3.637978807091713e-12` |
| `H-C4-1` | `FIREWALL_LOCK` | **PASS** | `overall_certification=NEVER_CERTIFIED_BY_FINITE_LOGS`, `finite_logs_certify_universal=False`, `ONLINE_REFUTED=6`, `UNREFUTED_WITH_SLACK=5`, `CONE_UNREFUTABLE_BLIND_SPOT=2`, `stream_count=11` |

> **Rule 2 Scope Discipline:** Synthetic Stratum-2 finite-scale mechanism stress lab testing structural separations and explicit failure walls on pre-registered CRN seeds (with non-pre-registered scaling & attribution controls in [`POSTHOC-DIAGNOSTICS.md`](POSTHOC-DIAGNOSTICS.md)). It does not prove asymptotic complexity separations (`P != NP`), and finite passing logs never certify eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
