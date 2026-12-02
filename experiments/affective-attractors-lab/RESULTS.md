# `affective-attractors-lab` Held-Out Results (`EA1`, `v2.0.0`)

- **UTC:** `20261202T235814.978785Z`
- **Frozen spec SHA-256:** `aca837fb58e6c68e40064bf4428a5ffcb3292ed807a19da955896fff2d956201`
- **Held-out scale:** `1360` episodes (`N = 80` CRN seeds/arm across `17` arms / `4` regimes + `4` explicit failure walls)
- **Pre-registered criteria matched:** **`9/10`**
- **`tools/daoli.py audit-trajectory` lock:** **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (see [`daoli_audit.json`](daoli_audit.json))

| ID | Type | Verdict | Key Held-Out Metrics |
|---|---|---|---|
| `H-A1-1` | `POSITIVE_SEPARATION` | **UNEXPECTED** | `AffectiveRouter4Mode_surv=1.0`, `ScalarUtility_surv=0.3875`, `FullDeliberation_surv=0.0`, `p_vs_scalar=3.552713678800501e-15`, `p_vs_full=1.6543612251060553e-24` |
| `H-A1-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_A1_StaleAffectLag_collapse=1.0`, `p_vs_router=1.6543612251060553e-24` |
| `H-A2-1` | `POSITIVE_SEPARATION` | **PASS** | `LiveGuiltPullback_surv=1.0`, `ToxicShameImmuneReject_surv=0.0`, `ToxicShame_rejection_rate=1.0`, `ProxyAddictionLoop_surv=0.0`, `ProxyAddiction_mean_proxy=22.0`, `p_vs_shame=1.6543612251060553e-24`, `p_vs_addict=1.6543612251060553e-24` |
| `H-A2-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_A2_NoisyCueBlinded_collapse=0.9`, `p_vs_guilt=4.235164736271502e-22` |
| `H-A3-1` | `POSITIVE_SEPARATION` | **PASS** | `TrustTransientShockHysteresis_trapped=1.0`, `TrustBenignControl_trapped=0.0`, `TrustRepairWindowEscape_recovered=1.0`, `mean_x_end_benign=0.98928`, `mean_x_end_shock=0.010044`, `mean_x_end_repair=0.98928`, `p_trap_vs_ctrl=1.6543612251060553e-24`, `p_repair_vs_shock=1.6543612251060553e-24` |
| `H-A3-2` | `POSITIVE_SEPARATION` | **PASS** | `ZhigeDampedReopening_surv=1.0`, `UndampedAngerSpiral_surv=0.0`, `Zhige_mean_max_amp=0.45`, `Spiral_mean_max_amp=311912.537815`, `p_zhige_vs_spiral=1.6543612251060553e-24` |
| `H-A3-3` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_A3_OneWayPredator_collapse=1.0`, `p_vs_zhige=1.6543612251060553e-24` |
| `H-A4-1` | `POSITIVE_SEPARATION` | **PASS** | `PlayfulBudgetedProber_surv=1.0`, `PassiveAvoidant_surv=0.5`, `Playful_TPR=1.0`, `Playful_FPR=0.0`, `Playful_Youden_J=1.0`, `p_play_vs_passive=1.8189894035458565e-12` |
| `H-A4-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_A4_RecklessOverProbing_collapse=1.0`, `p_vs_play=1.6543612251060553e-24` |
| `H-A4-3` | `FIREWALL_LOCK` | **PASS** | `overall_certification=NEVER_CERTIFIED_BY_FINITE_LOGS`, `stream_count=14` |

> **Rule 2 Scope Discipline:** Synthetic Stratum-2 mechanism stress lab verifying dynamical consistency, single-parameter separations, and failure walls on pre-registered CRN seeds. It does not substitute for empirical neuroscience or comparative ethology, and finite passing traces never certify eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
